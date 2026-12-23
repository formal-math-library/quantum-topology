/-
Graded lines as the 2-morphisms of a 3-uple simplicial space.
-/
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.LineScalar
import Canon.Lemmas.HigherCat.LoopToRelNatural
import Canon.Lemmas.FieldTheoryResults.ConformalNets.LineLabels
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidSpace
import Canon.TensorCat.TC.Presentation

/-!
# Graded lines in three directions

The double nerve of graded lines, constant in a third direction, has lines as 1-morphisms and
scalars as 2-morphisms. An isomorphism of 2-morphisms keeps the scalar, and identities have the
scalar `1`.

## Main results

* `FieldTheoryResults.ConformalNets.LineExtension.objMap_eq_of_hom`: joined 1-morphisms have one image.
* `FieldTheoryResults.ConformalNets.LineExtension.scalar_idHom`: identities have the scalar `1`.
* `FieldTheoryResults.ConformalNets.LineExtension.exists_scalar_eq_false`: the scalar `0` occurs.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open CobordismLurie.LabelledSimplex MonoidalCategory CartesianMonoidalCategory
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)

noncomputable section

namespace FieldTheoryResults.ConformalNets.LineExtension

variable (A : Type) [Monoid A]

/-- Graded lines, constant in a third direction. -/
abbrev space : NUpleSimplicialSpace.{0} 3 := (lineSpace A).extension

/-- Between the first two directions there are only chains. -/
def toConst : ((space A).curry _⦋1⦌).curry _⦋1⦌ ⟶
    NUpleSimplicialSpace.const (0 + 1) (discrete.obj (LineCell A 1 1)) where
  app _ := 𝟙 _
  naturality K K' φ := by
    have h : (((space A).curry.obj (op ⦋1⦌)).curry.obj (op ⦋1⦌)).map φ = 𝟙 _ := by
      change (lineNerveSet A ⋙ discrete).map (𝟙 _) = 𝟙 _
      rw [CategoryTheory.Functor.map_id]
    rw [h]
    rfl

variable {A}
variable {a b : (space A).Obj} {f g : ((space A).homSpace a b).Obj}

/-- The cell under a 2-morphism. -/
def cells (f g : ((space A).homSpace a b).Obj) : ((space A).homSpace a b).homSpace f g ⟶
    NUpleSimplicialSpace.const (0 + 1) (discrete.obj (LineCell A 1 1)) :=
  doubleArrowMap (space A) f g ≫ toConst A

/-- The scalar of a 2-morphism. -/
def scalar (p : (((space A).homSpace a b).homSpace f g).Obj) : Bool :=
  (show LineCell A 1 1 from objMap (cells f g) p).coeff 0 (Fin.last 1) 0 1

/-- An identity has the scalar `1`. -/
theorem scalar_idHom (f : ((space A).homSpace a b).Obj) :
    scalar (((space A).homSpace a b).idHom f) = true := by
  have h₁ : objMap (homSpaceArrow ((space A).homSpace a b) f f)
      (((space A).homSpace a b).idHom f) = ((space A).homSpace a b).idArrow f :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _))
  have h₂ : objMap (doubleArrowMap (space A) f f) (((space A).homSpace a b).idHom f) =
      ((space A).curry _⦋1⦌).idArrow (objMap (homSpaceArrow (space A) a b) f) :=
    (congrArg (objMap ((curryMap (homSpaceArrow (space A) a b)).app (op ⦋1⦌))) h₁).trans
      (objMap_idArrow _ f)
  let c : LineCell A 1 0 := (((space A).curry _⦋1⦌).map
    (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op).app (op ⦋0⦌)
      (objMap (homSpaceArrow (space A) a b) f)
  have hc : (show LineCell A 1 1 from objMap (cells f f) (((space A).homSpace a b).idHom f)) =
      (show LineCell A 1 1 from ((((space A).curry _⦋1⦌).curry.σ 0).app (op (zeroIndex 1))).app
        (op ⦋0⦌) c) := by
    refine (congrArg (objMap (toConst A)) h₂).trans ?_
    exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (SSet.yonedaEquiv_const _))
  rw [scalar, hc]
  exact c.coeff_of_le_right _ _ _ _ le_rfl

/-- Cells are equal when their degrees and scalars are. -/
theorem lineCell_ext {k l : ℕ} {c c' : LineCell A k l} (h : c.obj = c'.obj)
    (h' : c.coeff = c'.coeff) : c = c' := by
  cases c
  cases c'
  cases h
  cases h'
  rfl

/-- The zero map of a single line. -/
def zeroCell (c : LineCell A 1 0) : LineCell A 1 1 where
  obj p q _ := c.obj p q 0
  coeff p q i j := decide (q ≤ p) || decide (j ≤ i)
  obj_of_le p q _ h := c.obj_of_le p q 0 h
  obj_mul_obj p q r _ h h' := c.obj_mul_obj p q r 0 h h'
  coeff_of_le_left _ _ _ _ h := by rw [decide_eq_true h, Bool.true_or]
  coeff_of_le_right _ _ _ _ h := by rw [decide_eq_true h, Bool.or_true]
  coeff_and_left := by decide
  coeff_and_right := by decide
  obj_eq_of_coeff _ _ _ _ _ _ := rfl

/-- The zero map lies over every arrow. -/
theorem exists_scalar_eq_false (f : ((space A).homSpace a b).Obj) :
    ∃ p : (((space A).homSpace a b).homSpace f f).Obj, scalar p = false := by
  have hW : ∀ K, HasConstantPaths ((space A).obj K) := fun _ => hasConstantPaths_discrete _
  have hpt : Subsingleton (LineCell A 0 1) := ⟨fun c c' => lineCell_ext
    (funext₃ fun p q i => (c.obj_of_le p q i (Subsingleton.elim (α := Fin 1) q p).le).trans
      (c'.obj_of_le p q i (Subsingleton.elim (α := Fin 1) q p).le).symm)
    (funext fun p => funext₃ fun q i j =>
      (c.coeff_of_le_left p q i j (Subsingleton.elim (α := Fin 1) q p).le).trans
        (c'.coeff_of_le_left p q i j (Subsingleton.elim (α := Fin 1) q p).le).symm)⟩
  let c : LineCell A 1 0 := objMap (homSpaceArrow (space A) a b) f
  let K₁ : (Fin 2 → SimplexCategory)ᵒᵖ := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))
  obtain ⟨q, hq⟩ := hoPullback.exists_fst_app_eq
    ((lift ((space A).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((space A).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K₁)
    ((lift ((space A).objPoint a) ((space A).objPoint b)).app K₁) (zeroCell c)
    (Prod.ext (hpt.elim _ _) (hpt.elim _ _))
  let Z := ((space A).homSpace a b).zeroSlice
  have hx : ∀ j : Fin 2, (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) q =
      ((space A).homSpace a b).objZero f := fun j => by
    refine hoPullback.fst_app_injective ((hW _).tensor (hW _)) _ _ ?_
    let ψ := homSpaceArrow (space A) a b
    let d := (consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 _) :
      ((⦋0⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 1))
    refine (congrArg (fun t => t.app (op ⦋0⦌) q) (ψ.naturality d.op)).trans
      ((congrArg ((((space A).curry _⦋1⦌).map d.op).app (op ⦋0⦌)) hq).trans (Eq.trans ?_
        (congrArg (fun t => t.app (op ⦋0⦌) f)
          (ψ.naturality (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op)).symm))
    exact lineCell_ext
      (funext₃ fun p r i => congrArg (c.obj p r) (Subsingleton.elim (α := Fin 1) _ _))
      (funext fun p => funext₃ fun r i i' =>
        ((zeroCell c).coeff_of_le_right _ _ _ _ le_rfl).trans
          (c.coeff_of_le_right _ _ _ _ (Subsingleton.elim (α := Fin 1) _ _).le).symm)
  refine ⟨mapSpace.point Z q (hx 0) (hx 1), ?_⟩
  have h₁ : objMap (homSpaceArrow ((space A).homSpace a b) f f)
      (mapSpace.point Z q (x := ((space A).homSpace a b).objZero f)
        (y := ((space A).homSpace a b).objZero f) (hx 0) (hx 1)) = q :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const q))
  exact congrArg (fun e : LineCell A 1 1 => e.coeff 0 (Fin.last 1) 0 1)
    ((congrArg (objMap ((curryMap (homSpaceArrow (space A) a b)).app (op ⦋1⦌) ≫ toConst A))
      h₁).trans hq)

section Bicategory

/-- Joined 1-morphisms of a 2-fold Segal space have one image in a constant discrete space. -/
theorem objMap_eq_of_hom {W : NUpleSimplicialSpace.{0} 2} {hW : IsNFoldSegal W} {x y : W.Obj}
    {S : Type} (ψ : W.homSpace x y ⟶ NUpleSimplicialSpace.const (0 + 1) (discrete.obj S))
    {f g : (⟨x⟩ : HomotopyBicategory (n := 0) W hW) ⟶ ⟨y⟩} (φ : f ⟶ g) :
    objMap ψ (HomotopyBicategory.Hom.arrow f) = objMap ψ (HomotopyBicategory.Hom.arrow g) := by
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective φ
  exact (MonoidSpace.cell_over ψ z).1.symm.trans (MonoidSpace.cell_over ψ z).2

/-- An arrow isomorphic to an identity has the image of an identity. -/
theorem objMap_idHom_eq_of_hom {W : NUpleSimplicialSpace.{0} 2} {hW : IsNFoldSegal W} {x : W.Obj}
    {S : Type} (ψ : W.homSpace x x ⟶ NUpleSimplicialSpace.const (0 + 1) (discrete.obj S))
    {p : (W.homSpace x x).Obj}
    (φ : 𝟙 (⟨x⟩ : HomotopyBicategory (n := 0) W hW) ⟶ HomotopyBicategory.homMk p) :
    objMap ψ (W.idHom x) = objMap ψ p :=
  (congrArg (objMap ψ) (HomotopyBicategory.arrow_id
    (⟨x⟩ : HomotopyBicategory (n := 0) W hW))).symm.trans (objMap_eq_of_hom ψ φ)

end Bicategory

end FieldTheoryResults.ConformalNets.LineExtension

end
