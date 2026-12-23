import Canon.CobordismProgram.Realisation
import Canon.Lemmas.AlgebraicTopology.KanRealization.Product

/-!
# The realisation of an n-uple simplicial space as a quotient of products with simplices

The geometric realisation of an n-uple simplicial space `m ↦ |X m|` is the quotient of the disjoint
union of the products `|X m| × Δ^{m₁} × ⋯ × Δ^{mₙ}` in which the simplicial operators are moved
from the first factor to the simplices, that is, the coend of these products.  It is the
topological realisation of the diagonal `CobordismProgram.realisation n`, by which the library
defines the realisation.  For `n = 1` this is the comparison of the diagonal of a bisimplicial set
with its horizontal realisation.

## Main definitions

* `Checks.realisationLeg X m`: the map of the product at `m` to the realisation.

## Main results

* `Checks.existsUnique_realisationLeg_comp`: the universal property of the quotient.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  CobordismProgram

namespace Checks

noncomputable section

variable {n : ℕ}

/-- The product of the standard simplices of a multi-index. -/
def simplexBox (m : Fin n → SimplexCategory) : SSet.{u} where
  obj q := ULift (∀ i, q.unop ⟶ m i)
  map f := ↾fun s => ⟨fun i => f.unop ≫ s.down i⟩

/-- The projection of a product of standard simplices to one of them. -/
def simplexBoxProj (m : Fin n → SimplexCategory) (i : Fin n) :
    simplexBox.{u} m ⟶ SSet.stdSimplex.obj (m i) where
  app q := ↾fun s => SSet.stdSimplex.objEquiv.symm (s.down i)

/-- The coordinates of a point of the realisation of a product with standard simplices. -/
def simplexBoxCoords (A : SSet.{u}) (m : Fin n → SimplexCategory)
    (z : SSet.toTop.obj (A ⊗ simplexBox m)) :
    SSet.toTop.obj A × ∀ i, stdSimplex ℝ (Fin ((m i).len + 1)) :=
  (SSet.toTop.map (fst A (simplexBox m)) z, fun i =>
    SimplexCategory.toTopHomeo (m i) (SSet.toTop.map (snd A (simplexBox m) ≫ simplexBoxProj m i) z))

/-- A product of `n + 1` standard simplices is a product of `n` of them with one more. -/
def simplexBoxSucc (A : SSet.{u}) (m : Fin (n + 1) → SimplexCategory) :
    A ⊗ simplexBox m ≅ (A ⊗ simplexBox (fun i => m i.succ)) ⊗ Δ[(m 0).len] where
  hom := { app := fun q => ↾fun x => ((x.1, ⟨fun i => x.2.down i.succ⟩),
    SSet.stdSimplex.objEquiv.symm (x.2.down 0)) }
  inv := { app := fun q => ↾fun x => (x.1.1, ⟨Fin.cons (SSet.stdSimplex.objEquiv x.2)
      x.1.2.down⟩)
           naturality := fun q q' f => by
             ext ⟨⟨a, s⟩, t⟩
             exact Prod.ext rfl (congrArg ULift.up (funext fun i => by
               cases i using Fin.cases <;> rfl)) }
  hom_inv_id := NatTrans.ext (funext fun q => by
    ext ⟨a, ⟨s⟩⟩ : 3
    exact Prod.ext rfl (congrArg ULift.up (Fin.cons_self_tail s)))
  inv_hom_id := NatTrans.ext (funext fun q => by
    ext ⟨⟨a, s⟩, t⟩ : 3
    rfl)

/-- The coordinates of the realisation of a product with one standard simplex. -/
theorem isHomeomorph_prodCoords (A : SSet.{u}) (k : ℕ) : IsHomeomorph (SSet.prodCoords A k) := by
  obtain ⟨R, h₁, h₂⟩ := SSet.exists_prodCoords_inverse A k
  exact (Homeomorph.mk ⟨SSet.prodCoords A k, R, h₁, h₂⟩ (SSet.continuous_prodCoords A k)
    R.continuous).isHomeomorph

/-- The realisation of a product with standard simplices is the product of the realisations. -/
theorem isHomeomorph_simplexBoxCoords (A : SSet.{u}) : ∀ {n : ℕ} (m : Fin n → SimplexCategory),
    IsHomeomorph (simplexBoxCoords A m) := by
  intro n
  induction n with
  | zero =>
    intro m
    let e : A ⊗ simplexBox m ≅ A :=
      { hom := fst _ _
        inv := { app := fun q => ↾fun a => (a, ⟨fun i => i.elim0⟩)
                 naturality := fun q q' f => by
                   ext a : 3
                   exact Prod.ext rfl (congrArg ULift.up (funext fun i => i.elim0)) }
        hom_inv_id := NatTrans.ext (funext fun q => by
          ext ⟨a, ⟨s⟩⟩ : 3
          exact Prod.ext rfl (congrArg ULift.up (funext fun i => i.elim0)))
        inv_hom_id := rfl }
    have h := (Homeomorph.prodUnique (SSet.toTop.obj A)
      (∀ i : Fin 0, stdSimplex ℝ (Fin ((m i).len + 1)))).symm.isHomeomorph.comp
      (TopCat.homeoOfIso (SSet.toTop.mapIso e)).isHomeomorph
    convert h using 1
    exact funext fun z => Prod.ext rfl (Subsingleton.elim _ _)
  | succ n ih =>
    intro m
    let H : (SSet.toTop.obj A × ∀ i : Fin n, stdSimplex ℝ (Fin ((m i.succ).len + 1))) ×
        stdSimplex ℝ (Fin ((m 0).len + 1)) ≃ₜ
          SSet.toTop.obj A × ∀ i : Fin (n + 1), stdSimplex ℝ (Fin ((m i).len + 1)) :=
      { toFun := fun y => (y.1.1, Fin.cons y.2 y.1.2)
        invFun := fun y => ((y.1, fun i => y.2 i.succ), y.2 0)
        left_inv := fun y => rfl
        right_inv := fun y => Prod.ext rfl (Fin.cons_self_tail y.2)
        continuous_toFun := continuous_fst.fst.prodMk (Continuous.finCons
          (A := fun i : Fin (n + 1) => stdSimplex ℝ (Fin ((m i).len + 1)))
          continuous_snd continuous_fst.snd)
        continuous_invFun := by fun_prop }
    have h := H.isHomeomorph.comp (((ih fun i => m i.succ).prodMap
      (Homeomorph.refl (stdSimplex ℝ (Fin ((m 0).len + 1)))).isHomeomorph).comp
        ((isHomeomorph_prodCoords (A ⊗ simplexBox fun i => m i.succ) (m 0).len).comp
          (TopCat.homeoOfIso (SSet.toTop.mapIso (simplexBoxSucc A m))).isHomeomorph))
    convert h using 1
    refine funext fun z => Prod.ext ?_ (funext fun i => ?_)
    · change SSet.toTop.map _ z = SSet.toTop.map _ (SSet.toTop.map _ (SSet.toTop.map _ z))
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      rfl
    · cases i using Fin.cases with
      | zero =>
        change SimplexCategory.toTopHomeo _ (SSet.toTop.map _ z) =
          SimplexCategory.toTopHomeo _ (SSet.toTop.map _ (SSet.toTop.map _ z))
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl
      | succ i =>
        change SimplexCategory.toTopHomeo _ (SSet.toTop.map _ z) =
          SimplexCategory.toTopHomeo _ (SSet.toTop.map _ (SSet.toTop.map _ (SSet.toTop.map _ z)))
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← Functor.map_comp]
        rfl

/-- The map of products of standard simplices given by a map of multi-indices. -/
def simplexBoxMap {m m' : Fin n → SimplexCategory} (f : m ⟶ m') :
    simplexBox.{u} m ⟶ simplexBox m' where
  app q := ↾fun s => ⟨fun i => s.down i ≫ f i⟩

/-- The coordinates are natural in the first factor. -/
theorem simplexBoxCoords_whiskerRight {A B : SSet.{u}} (g : A ⟶ B) (m : Fin n → SimplexCategory)
    (z : SSet.toTop.obj (A ⊗ simplexBox m)) :
    simplexBoxCoords B m (SSet.toTop.map (g ▷ simplexBox m) z) =
      (SSet.toTop.map g (simplexBoxCoords A m z).1, (simplexBoxCoords A m z).2) := by
  refine Prod.ext ?_ (funext fun i => congrArg (SimplexCategory.toTopHomeo (m i)) ?_)
  · change SSet.toTop.map _ (SSet.toTop.map _ z) = SSet.toTop.map _ (SSet.toTop.map _ z)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, whiskerRight_fst]
  · change SSet.toTop.map _ (SSet.toTop.map _ z) = SSet.toTop.map _ z
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, whiskerRight_snd_assoc]

/-- The coordinates are natural in the multi-index. -/
theorem simplexBoxCoords_whiskerLeft (A : SSet.{u}) {m m' : Fin n → SimplexCategory} (f : m ⟶ m')
    (z : SSet.toTop.obj (A ⊗ simplexBox m)) :
    simplexBoxCoords A m' (SSet.toTop.map (A ◁ simplexBoxMap f) z) =
      ((simplexBoxCoords A m z).1,
        fun i => stdSimplex.map (f i) ((simplexBoxCoords A m z).2 i)) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change SSet.toTop.map _ (SSet.toTop.map _ z) = SSet.toTop.map _ z
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, whiskerLeft_fst]
  · refine Eq.trans ?_ (SimplexCategory.toTopHomeo_naturality_apply (f i) _)
    refine congrArg (SimplexCategory.toTopHomeo (m' i)) ?_
    change SSet.toTop.map _ (SSet.toTop.map _ z) = SSet.toTop.map _ (SSet.toTop.map _ z)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, whiskerLeft_snd_assoc]
    rfl

/-- The product of the level at a multi-index with standard simplices, mapped to the diagonal. -/
def simplexLeg (X : NUpleSimplicialSpace.{u} n) (m : Fin n → SimplexCategory) :
    X.obj (op m) ⊗ simplexBox m ⟶ (realisation n).obj X where
  app q := ↾fun x => (X.map (Quiver.Hom.op (show (diagonalIndex n).obj q.unop ⟶ m from
    x.2.down))).app q x.1
  naturality q q' f := by
    ext ⟨x, s⟩
    change (X.map (Quiver.Hom.op ((diagonalIndex n).map f.unop ≫
        show (diagonalIndex n).obj q.unop ⟶ m from s.down))).app q' ((X.obj (op m)).map f x) =
      (X.map ((diagonalIndex n).map f.unop).op).app q' ((X.obj _).map f ((X.map _).app q x))
    rw [op_comp, X.map_comp, ← NatTrans.naturality_apply]
    rfl

/-- The diagonal is the coend of the products of the levels with standard simplices. -/
theorem existsUnique_simplexLeg_comp (X : NUpleSimplicialSpace.{u} n) {Z : SSet.{u}}
    (φ : ∀ m : Fin n → SimplexCategory, X.obj (op m) ⊗ simplexBox m ⟶ Z)
    (hφ : ∀ {m m' : Fin n → SimplexCategory} (f : m ⟶ m'),
      X.map f.op ▷ simplexBox m ≫ φ m = X.obj (op m') ◁ simplexBoxMap f ≫ φ m') :
    ∃! d : (realisation n).obj X ⟶ Z, ∀ m, simplexLeg X m ≫ d = φ m := by
  have key (m : Fin n → SimplexCategory) (q : SimplexCategoryᵒᵖ) (x : (X.obj (op m)).obj q)
      (s : (diagonalIndex n).obj q.unop ⟶ m) :
      (φ ((diagonalIndex n).obj q.unop)).app q ((X.map s.op).app q x, ⟨fun _ => 𝟙 _⟩) =
        (φ m).app q (x, ⟨s⟩) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hφ s) q) ((x, ⟨fun _ => 𝟙 _⟩) :
      (X.obj (op m) ⊗ simplexBox ((diagonalIndex n).obj q.unop)).obj q)).trans ?_
    exact congrArg ((φ m).app q) (Prod.ext rfl (congrArg ULift.up (funext fun i =>
      Category.id_comp (s i))))
  refine ⟨{ app := fun q => ↾fun x => (φ ((diagonalIndex n).obj q.unop)).app q (x, ⟨fun _ => 𝟙 _⟩)
            naturality := fun q q' f => ?_ }, fun m => ?_, fun d hd => ?_⟩
  · ext x
    refine Eq.trans ?_ (NatTrans.naturality_apply (φ ((diagonalIndex n).obj q.unop)) f
      ((x, ⟨fun _ => 𝟙 _⟩) : (X.obj _ ⊗ simplexBox ((diagonalIndex n).obj q.unop)).obj q))
    refine (key _ q' ((X.obj _).map f x) ((diagonalIndex n).map f.unop)).trans ?_
    exact congrArg ((φ _).app q') (Prod.ext rfl (congrArg ULift.up (funext fun i =>
      (Category.comp_id f.unop).symm)))
  · ext q ⟨x, s⟩
    exact key m q x s.down
  · ext q x
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (hd ((diagonalIndex n).obj q.unop)) q) ((x, ⟨fun _ => 𝟙 _⟩) :
        (X.obj _ ⊗ simplexBox ((diagonalIndex n).obj q.unop)).obj q))
    refine congrArg (d.app q) ?_
    change x = (X.map (𝟙 (op ((diagonalIndex n).obj q.unop)))).app q x
    rw [X.map_id]
    rfl

/-- **The map `|X m| × Δ^{m₁} × ⋯ × Δ^{mₙ} → |X|`** of the level at a multi-index `m`, times
standard simplices, to the realisation. -/
def realisationLeg (X : NUpleSimplicialSpace.{u} n) (m : Fin n → SimplexCategory) :
    C(SSet.toTop.obj (X.obj (op m)) × ∀ i, stdSimplex ℝ (Fin ((m i).len + 1)),
      SSet.toTop.obj ((realisation n).obj X)) :=
  (SSet.toTop.map (simplexLeg X m)).hom.comp
    (isHomeomorph_simplexBoxCoords (X.obj (op m)) m).homeomorph.symm

/-- **The geometric realisation of an n-uple simplicial space.**  A continuous map on `|X|` is the
same as a family of continuous maps on the products `|X m| × Δ^{m₁} × ⋯ × Δ^{mₙ}` that take equal
values at `(X f x, t)` and at `(x, f t)` for every map of multi-indices `f`. -/
theorem existsUnique_realisationLeg_comp (X : NUpleSimplicialSpace.{u} n) (Z : TopCat.{u})
    (φ : ∀ m : Fin n → SimplexCategory,
      C(SSet.toTop.obj (X.obj (op m)) × ∀ i, stdSimplex ℝ (Fin ((m i).len + 1)), Z))
    (hφ : ∀ {m m' : Fin n → SimplexCategory} (f : m ⟶ m') (x : SSet.toTop.obj (X.obj (op m')))
      (t : ∀ i, stdSimplex ℝ (Fin ((m i).len + 1))),
      φ m (SSet.toTop.map (X.map f.op) x, t) = φ m' (x, fun i => stdSimplex.map (f i) (t i))) :
    ∃! d : C(SSet.toTop.obj ((realisation n).obj X), Z), ∀ m,
      d.comp (realisationLeg X m) = φ m := by
  let coords (m m' : Fin n → SimplexCategory) :
      C(SSet.toTop.obj (X.obj (op m') ⊗ simplexBox m), _) :=
    ⟨simplexBoxCoords (X.obj (op m')) m, (isHomeomorph_simplexBoxCoords _ m).continuous⟩
  let ψ (m : Fin n → SimplexCategory) : X.obj (op m) ⊗ simplexBox m ⟶ TopCat.toSSet.obj Z :=
    sSetTopAdj.homEquiv _ _ (TopCat.ofHom ((φ m).comp (coords m m)))
  have hψ {m m' : Fin n → SimplexCategory} (f : m ⟶ m') :
      X.map f.op ▷ simplexBox m ≫ ψ m = X.obj (op m') ◁ simplexBoxMap f ≫ ψ m' := by
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
    refine congrArg _ (TopCat.hom_ext (ContinuousMap.ext fun z => ?_))
    refine Eq.trans ?_ ((hφ f (coords m m' z).1 (coords m m' z).2).trans ?_)
    · exact congrArg (φ m) (simplexBoxCoords_whiskerRight (X.map f.op) m z)
    · exact congrArg (φ m') (simplexBoxCoords_whiskerLeft (X.obj (op m')) f z).symm
  have hleg (d : C(SSet.toTop.obj ((realisation n).obj X), Z)) (m : Fin n → SimplexCategory) :
      d.comp (realisationLeg X m) = φ m ↔
        simplexLeg X m ≫ sSetTopAdj.homEquiv _ _ (TopCat.ofHom d) = ψ m := by
    rw [← Adjunction.homEquiv_naturality_left, (sSetTopAdj.homEquiv _ _).apply_eq_iff_eq]
    refine ⟨fun h => TopCat.hom_ext (ContinuousMap.ext fun z => ?_), fun h =>
      ContinuousMap.ext fun y => ?_⟩
    · refine Eq.trans ?_ (DFunLike.congr_fun h (coords m m z))
      exact congrArg (fun z => d (SSet.toTop.map (simplexLeg X m) z))
        ((isHomeomorph_simplexBoxCoords _ m).homeomorph.symm_apply_apply z).symm
    · refine (ConcreteCategory.congr_hom h
        ((isHomeomorph_simplexBoxCoords _ m).homeomorph.symm y)).trans ?_
      exact congrArg (φ m) ((isHomeomorph_simplexBoxCoords _ m).homeomorph.apply_symm_apply y)
  obtain ⟨d, hd, hd'⟩ := existsUnique_simplexLeg_comp X ψ hψ
  refine ⟨((sSetTopAdj.homEquiv _ _).symm d).hom, fun m => (hleg _ m).2 ?_, fun e he => ?_⟩
  · refine Eq.trans (congrArg (simplexLeg X m ≫ ·) ?_) (hd m)
    exact (sSetTopAdj.homEquiv _ _).apply_symm_apply d
  · have h := hd' _ fun m => (hleg e m).1 (he m)
    rw [← h]
    exact (congrArg TopCat.Hom.hom ((sSetTopAdj.homEquiv _ _).symm_apply_apply _)).symm

end

end Checks
