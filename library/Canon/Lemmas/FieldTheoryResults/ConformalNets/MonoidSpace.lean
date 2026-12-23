/-
A commutative monoid as a 3-fold Segal space with one object.
-/
import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.BarTwoCells
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.ExtensionFoldSegal
import Canon.Lemmas.HigherCat.SegalInverse
import Canon.TensorCat.TC.Presentation
import Mathlib.CategoryTheory.SingleObj

/-!
# A commutative monoid as a 3-fold Segal space with one object

The nerve of a commutative monoid in the first of three directions: one object, the elements as
1-morphisms, composed by multiplication, and only identities above them.

## Main results

* `FieldTheoryResults.ConformalNets.MonoidSpace.value_comp`, `value_id`: composition and identities.
* `FieldTheoryResults.ConformalNets.MonoidSpace.subsingleton_hom`: the homotopy 2-category is thin.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open CobordismLurie.LabelledSimplex MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FieldTheoryResults.ConformalNets.MonoidSpace

variable (M : Type) [CommMonoid M]

/-- The nerve of `M` in the first of three directions. -/
abbrev space : NUpleSimplicialSpace.{0} (1 + 2) :=
  (discreteSpace.obj (nerve (SingleObj M))).extension.extension

/-- It is a 3-fold Segal space. -/
theorem isNFoldSegal : IsNFoldSegal (space M) :=
  isNFoldSegal_extension (fun _ => discrete_kanComplex _)
    (isNFoldSegal_extension (X := discreteSpace.obj (nerve (SingleObj M)))
      (fun _ => discrete_kanComplex _) ((discreteSpace.isNFoldSegal_nerve (C := SingleObj M))))

variable {M}

/-- There is one object. -/
theorem subsingleton_obj : Subsingleton (space M).Obj :=
  ⟨fun x y => ComposableArrows.ext₀ (F := (show ComposableArrows (SingleObj M) 0 from x))
    (G := (show ComposableArrows (SingleObj M) 0 from y)) rfl⟩

/-- The element of a 1-simplex. -/
def element (σ : (nerve (SingleObj M)) _⦋1⦌) : M :=
  (show ComposableArrows (SingleObj M) 1 from σ).hom

/-- The element of an edge. -/
def value {a b : (space M).Obj} (f : ((space M).homSpace a b).Obj) : M :=
  element (objMap (hoPullbackFunctor.fst _ _ : (space M).homSpace a b ⟶ _) f)

/-- An arrow is determined by its element. -/
theorem value_injective (a b : (space M).Obj) :
    Function.Injective (value (a := a) (b := b)) := fun f g h => by
  refine hoPullback.fst_app_injective
    ((hasConstantPaths_discrete _).tensor (hasConstantPaths_discrete _)) _ _ ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Every element is that of an arrow. -/
theorem value_surjective (a b : (space M).Obj) :
    Function.Surjective (value (a := a) (b := b)) := fun x => by
  let c : ((space M).zeroSlice _⦋1⦌) _⦋0⦌ :=
    ComposableArrows.mk₁ (C := SingleObj M) (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) x
  have hs : ∀ s t : ((space M).zeroSlice _⦋0⦌) _⦋0⦌, s = t := fun s t =>
    (subsingleton_obj (M := M)).elim s t
  refine ⟨mapSpace.point (space M).zeroSlice c (hs _ _) (hs _ _), ?_⟩
  have h : objMap (hoPullbackFunctor.fst _ _ : (space M).homSpace a b ⟶ _)
      (mapSpace.point (space M).zeroSlice c (x := (space M).objZero a) (y := (space M).objZero b)
        (hs _ _) (hs _ _)) = c :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const c))
  exact congrArg element h

/-- The arrow of an element. -/
def arrow (a b : (space M).Obj) (x : M) : ((space M).homSpace a b).Obj :=
  (value_surjective a b x).choose

/-- Its element. -/
theorem value_arrow (a b : (space M).Obj) (x : M) : value (arrow a b x) = x :=
  (value_surjective a b x).choose_spec

/-- The identity arrow has the element `1`. -/
theorem value_idHom (a : (space M).Obj) : value ((space M).idHom a) = 1 := by
  let d : ((space M).curry _⦋0⦌).Obj :=
    SSet.yonedaEquiv (((space M).objPoint a).app (op (zeroIndex 2)))
  have h : objMap (hoPullbackFunctor.fst _ _ : (space M).homSpace a a ⟶ _)
      ((space M).idHom a) = objMap ((space M).curry.σ 0) d :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_comp _ _))
  exact (congrArg element h).trans
    ((show ComposableArrows (SingleObj M) 0 from d).map_id _)

/-- A cell between objects of a space over a constant discrete one lies over both their images. -/
theorem cell_over {n : ℕ} {S : Type} {Z : NUpleSimplicialSpace.{0} (n + 1)}
    (ψ : Z ⟶ NUpleSimplicialSpace.const (n + 1) (discrete.obj S)) {p q : Z.Obj}
    (z : (mapSpace Z.zeroSlice (Z.objZero p) (Z.objZero q)) _⦋0⦌) :
    (ψ.app (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))).app (op ⦋0⦌)
        ((hoPullback.fst _ _).app (op ⦋0⦌) z) = objMap ψ p ∧
      (ψ.app (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))).app (op ⦋0⦌)
        ((hoPullback.fst _ _).app (op ⦋0⦌) z) = objMap ψ q := by
  let K : (Fin (n + 1) → SimplexCategory)ᵒᵖ := op ((consFunctor n).obj (⦋0⦌, zeroIndex n))
  let e := (hoPullback.fst _ _).app (op ⦋0⦌) z
  have hk : ∀ j : Fin 2, (ψ.app K).app (op ⦋0⦌)
        ((Z.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) e) =
      (ψ.app (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))).app (op ⦋0⦌) e := fun j =>
    congrArg (fun g => g.app (op ⦋0⦌) e) (ψ.naturality ((consFunctor n).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 _) : ((⦋0⦌, zeroIndex n) :
        SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex n))).op)
  have hcst : ∀ (w : (Z.zeroSlice _⦋0⦌) _⦋0⦌) (v : (Δ[0] : SSet.{0}) _⦋0⦌),
      (SSet.const w : Δ[0] ⟶ Z.zeroSlice _⦋0⦌).app (op ⦋0⦌) v = w := fun w v => by
    simp [SimplexCategory.const_eq_id]
  have hobj : ∀ w : Z.Obj, (ψ.app K).app (op ⦋0⦌) (Z.objZero w) = objMap ψ w := fun w =>
    congrArg (fun g => g.app (op ⦋0⦌) w)
      (ψ.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)
  have key : (SSet.π₀.mk _ :
      SSet.π₀ (MonoidalCategory.tensorObj (Z.zeroSlice _⦋0⦌) (Z.zeroSlice _⦋0⦌))) = _ :=
    hoPullback.π₀_mk_app_fst_eq _ _ z
  refine ⟨(hk 0).symm.trans (Eq.trans ?_ (hobj p)), (hk 1).symm.trans (Eq.trans ?_ (hobj q))⟩
  · refine eq_of_π₀_mk_discrete_eq (((SSet.mapπ₀_mk
      (SemiCartesianMonoidalCategory.fst _ _ ≫ ψ.app K) _).symm.trans
      ((congrArg (SSet.mapπ₀ _) key).trans (SSet.mapπ₀_mk _ _))).trans ?_)
    exact congrArg SSet.π₀.mk (congrArg ((ψ.app K).app (op ⦋0⦌))
      (hcst _ ((hoPullback.snd _ _).app (op ⦋0⦌) z)))
  · refine eq_of_π₀_mk_discrete_eq (((SSet.mapπ₀_mk
      (SemiCartesianMonoidalCategory.snd _ _ ≫ ψ.app K) _).symm.trans
      ((congrArg (SSet.mapπ₀ _) key).trans (SSet.mapπ₀_mk _ _))).trans ?_)
    exact congrArg SSet.π₀.mk (congrArg ((ψ.app K).app (op ⦋0⦌))
      (hcst _ ((hoPullback.snd _ _).app (op ⦋0⦌) z)))

/-- Above the first direction the nerve is constant. -/
def toConst (k : ℕ) : (space M).curry _⦋k⦌ ⟶
    NUpleSimplicialSpace.const (1 + 1) (discrete.obj ((nerve (SingleObj M)) _⦋k⦌)) where
  app _ := 𝟙 _
  naturality K K' φ := by
    have h : ((space M).curry.obj (op ⦋k⦌)).map φ = 𝟙 _ := by
      change (nerve (SingleObj M) ⋙ discrete).map (𝟙 (op ⦋k⦌)) = 𝟙 _
      rw [CategoryTheory.Functor.map_id]
    rw [h]
    rfl

/-- The edges under the arrows between two objects. -/
def arrowEdges (x y : (space M).Obj) : (space M).homSpace x y ⟶
    NUpleSimplicialSpace.const (1 + 1) (discrete.obj ((nerve (SingleObj M)) _⦋1⦌)) :=
  hoPullbackFunctor.fst _ _ ≫ toConst 1

/-- The chains under the simplices over a tuple of objects. -/
def edges {k : ℕ} (v : Fin (k + 1) → (space M).Obj) : simplexSpace (space M) v ⟶
    NUpleSimplicialSpace.const (1 + 1) (discrete.obj ((nerve (SingleObj M)) _⦋k⦌)) :=
  hoPullbackFunctor.fst _ _ ≫ toConst k

section Bicategory

variable {hX : IsNFoldSegal (space M)} {t : LabelledSimplex (space M).Obj}

/-- The chain under an object over a simplex. -/
def chain (w : level (simplexDiagram (n := 1) hX).toFunctor t) :
    (nerve (SingleObj M)) _⦋t.len⦌ :=
  objMap (hoPullbackFunctor.fst _ _ : simplexSpace (space M) t.vert ⟶ _) w.obj

/-- The functor of a map of simplices applies its simplicial operator. -/
theorem chain_pr {s : LabelledSimplex (space M).Obj} (e : s ⟶ t)
    (w : level (simplexDiagram (n := 1) hX).toFunctor t) :
    chain ((pr (simplexDiagram hX).toFunctor e).obj w) =
      (nerve (SingleObj M)).map e.1.op (chain w) := by
  have h : simplexMap (space M) e ≫ hoPullbackFunctor.fst _ _ =
      hoPullbackFunctor.fst _ _ ≫ (space M).curry.map e.1.op :=
    hoPullbackFunctor.map_fst _ _ _ _ _
  exact congrArg (fun ψ : simplexSpace (space M) t.vert ⟶ _ => objMap ψ w.obj) h

/-- Joined objects have one chain. -/
theorem chain_eq_of_hom {p q : level (simplexDiagram (n := 1) hX).toFunctor t} (φ : p ⟶ q) :
    chain p = chain q := by
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective φ
  exact (cell_over (edges t.vert) z).1.symm.trans (cell_over (edges t.vert) z).2

variable {a b c : HomotopyBicategory (n := 1) (space M) hX}

/-- The homotopy 2-category is thin. -/
theorem subsingleton_hom (f g : a ⟶ b) : Subsingleton (f ⟶ g) :=
  ⟨fun u v => by
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨z', rfl⟩ := SSet.π₀.mk_surjective v
    have hW : ∀ K, HasConstantPaths ((space M).obj K) := fun _ => hasConstantPaths_discrete _
    let v := (pair a.obj b.obj).vert
    have hS : HasConstantPaths ((simplexSpace (space M) v).zeroSlice _⦋0⦌) :=
      HasConstantPaths.hoPullback (hW _) hasConstantPaths_point ((hW _).tensor (hW _)) _ _
    refine congrArg SSet.π₀.mk (hoPullback.fst_app_injective (hS.tensor hS) _ _ ?_)
    refine hoPullback.fst_app_injective ((hW _).tensor (hW _)) _ _ ?_
    let ψ := edges (pair a.obj b.obj).vert
    exact (cell_over ψ z).1.trans (cell_over ψ z').1.symm⟩

/-- Joined 1-morphisms have one element. -/
theorem value_eq_of_hom {f g : a ⟶ b} (φ : f ⟶ g) :
    value (HomotopyBicategory.Hom.arrow f) = value (HomotopyBicategory.Hom.arrow g) :=
  congrArg element (chain_eq_of_hom (t := pair a.obj b.obj) φ)

/-- 1-morphisms with one element are equal. -/
theorem eq_of_value_eq {f g : a ⟶ b} (h : value (HomotopyBicategory.Hom.arrow f) =
    value (HomotopyBicategory.Hom.arrow g)) : f = g :=
  congrArg HomotopyBicategory.homMk (value_injective a.obj b.obj h)

/-- Composition multiplies elements. -/
theorem value_comp (f : a ⟶ b) (g : b ⟶ c) :
    value (HomotopyBicategory.Hom.arrow (f ≫ g)) =
      value (HomotopyBicategory.Hom.arrow f) * value (HomotopyBicategory.Hom.arrow g) := by
  have := (isSegalDiagram_simplexDiagram hX).isEquivalence_pairFunctor a.obj b.obj c.obj
  let E :=
    (IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor a.obj b.obj c.obj).asEquivalence
  let t := E.inverse.obj (f, g)
  let σ := chain (t := triple a.obj b.obj c.obj) t
  have hd : (edge₀₁ a.obj b.obj c.obj).1 = SimplexCategory.δ 2 ∧
      (edge₁₂ a.obj b.obj c.obj).1 = SimplexCategory.δ 0 ∧
      (edge₀₂ a.obj b.obj c.obj).1 = SimplexCategory.δ 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  obtain ⟨h₁, h₂, h₃⟩ := hd
  have ef : element ((nerve (SingleObj M)).δ 2 σ) = value (HomotopyBicategory.Hom.arrow f) := by
    refine congrArg element (Eq.trans ?_ (chain_eq_of_hom (E.counitIso.app (f, g)).hom.1))
    rw [SimplicialObject.δ, ← h₁]
    exact (chain_pr (edge₀₁ a.obj b.obj c.obj) t).symm
  have eg : element ((nerve (SingleObj M)).δ 0 σ) = value (HomotopyBicategory.Hom.arrow g) := by
    refine congrArg element (Eq.trans ?_ (chain_eq_of_hom (E.counitIso.app (f, g)).hom.2))
    rw [SimplicialObject.δ, ← h₂]
    exact (chain_pr (edge₁₂ a.obj b.obj c.obj) t).symm
  have efg : element ((nerve (SingleObj M)).δ 1 σ) =
      value (HomotopyBicategory.Hom.arrow (f ≫ g)) := by
    refine congrArg element ?_
    rw [SimplicialObject.δ, ← h₃]
    exact (chain_pr (edge₀₂ a.obj b.obj c.obj) t).symm
  rw [← efg, ← ef, ← eg]
  let τ : ComposableArrows (SingleObj M) 2 := σ
  exact ((τ.map'_comp 0 1 2).trans (mul_comm _ _) :)

/-- The identity has the element `1`. -/
theorem value_id (a : HomotopyBicategory (n := 1) (space M) hX) :
    value (HomotopyBicategory.Hom.arrow (𝟙 a)) = 1 := by
  rw [HomotopyBicategory.arrow_id]
  exact value_idHom a.obj

end Bicategory

/-- Equivalent arrows have one element. -/
theorem value_eq_of_isEquivalentObj {x y : (space M).Obj} {f g : ((space M).homSpace x y).Obj}
    (h : IsEquivalentObj ((space M).homSpace x y) f g) : value f = value g :=
  congrArg element (eq_of_isEquivalentObj_const_discrete
    (isEquivalentObj_objMap (arrowEdges x y) h))

set_option maxHeartbeats 800000 in
/-- The three sides of a triangle multiply. -/
theorem value_witness {x y z : (space M).Obj} (t : ((space M).compSpace x y z).Obj) :
    value (objMap ((space M).compComposite x y z) t) =
      value (objMap ((space M).compFirst x y z) t) *
        value (objMap ((space M).compSecond x y z) t) := by
  let N := nerve (SingleObj M)
  let σ := discreteSpace.compSimplex N x y z t
  have h : element (N.δ 1 σ) = element (N.δ 2 σ) * element (N.δ 0 σ) :=
    let τ : ComposableArrows (SingleObj M) 2 := σ
    ((τ.map'_comp 0 1 2).trans (mul_comm _ _) :)
  exact (congrArg element (discreteSpace.homEdge_compComposite N x y z t)).trans (h.trans
    (congrArg₂ (· * ·) (congrArg element (discreteSpace.homEdge_compFirst N x y z t)).symm
      (congrArg element (discreteSpace.homEdge_compSecond N x y z t)).symm))

/-- Every two elements are the sides of a triangle. -/
theorem exists_witness (x y z : (space M).Obj) (m m' : M) :
    ∃ t : ((space M).compSpace x y z).Obj, value (objMap ((space M).compFirst x y z) t) = m ∧
      value (objMap ((space M).compSecond x y z) t) = m' := by
  let N := nerve (SingleObj M)
  let τ : ComposableArrows (SingleObj M) 2 := ComposableArrows.mk₂
    (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) (X₂ := SingleObj.star M) m m'
  have hs : ∀ s t : N _⦋0⦌, s = t := fun s t => (subsingleton_obj (M := M)).elim s t
  obtain ⟨t, ht⟩ := discreteSpace.exists_compSimplex_eq N x y z τ (hs _ _) (hs _ _) (hs _ _)
  refine ⟨t, (congrArg element ((discreteSpace.homEdge_compFirst N x y z t).trans
    (congrArg (N.δ 2) ht))).trans rfl, (congrArg element
      ((discreteSpace.homEdge_compSecond N x y z t).trans (congrArg (N.δ 0) ht))).trans rfl⟩

/-- A composite has the product of the elements. -/
theorem value_eq_mul_of_isCompositeArrow {x y z : (space M).Obj}
    {f : ((space M).homSpace x y).Obj} {g : ((space M).homSpace y z).Obj}
    {h : ((space M).homSpace x z).Obj} (hc : TensorCat.IsCompositeArrow (space M) f g h) :
    value h = value f * value g := by
  obtain ⟨t, h₁, h₂, h₃⟩ := hc
  rw [← value_eq_of_isEquivalentObj h₁, ← value_eq_of_isEquivalentObj h₂,
    ← value_eq_of_isEquivalentObj h₃]
  exact value_witness t

end FieldTheoryResults.ConformalNets.MonoidSpace

end
