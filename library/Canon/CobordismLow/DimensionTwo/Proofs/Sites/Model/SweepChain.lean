import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Sweep

/-!
# Subcomplexes joined by successive deformations

If successive deformations move the simplices of a subcomplex inside it, each beginning where the
last one ended, end in a smaller subcomplex and keep that one, then the inclusion of the smaller
subcomplex is a weak equivalence.

## Main results

* `CobordismLow.Sites.Sweep.isWeakEquivalence_homOfLE_of_sweeps`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open scoped unitInterval

noncomputable section

namespace CobordismLow.Sites.Sweep

variable {X : SSet.{0}} {A Z : X.Subcomplex}

/-- **Successive deformations into a subcomplex.** The inclusion of a subcomplex is a weak
equivalence when deformations of the larger one within itself, each from the end of the last,
start at the identity, keep the smaller one and end in it. -/
theorem isWeakEquivalence_homOfLE_of_sweeps (hAZ : A ≤ Z) {n : ℕ}
    (H : Fin (n + 1) → Sweep (Z : SSet.{0}) X)
    (hmem : ∀ i (L : SimplexCategoryᵒᵖ) (x : (Z : SSet.{0}).obj L) (b : ℕ)
      (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × I)),
        (H i).value x w ∈ Z.obj _)
    (hkeep : ∀ i (L : SimplexCategoryᵒᵖ) (x : (Z : SSet.{0}).obj L), x.1 ∈ A.obj L →
      ∀ (b : ℕ) (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × I)),
        (H i).value x w ∈ A.obj _)
    (hstart : ∀ (L : SimplexCategoryᵒᵖ) (x : (Z : SSet.{0}).obj L),
      (H 0).value x (b := L.unop.len) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
        x.1)
    (hlink : ∀ (i : Fin n) (L : SimplexCategoryᵒᵖ) (x : (Z : SSet.{0}).obj L),
      (H i.succ).value x (b := L.unop.len)
          ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
        (H i.castSucc).value x (b := L.unop.len)
          ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)))
    (hlast : ∀ (L : SimplexCategoryᵒᵖ) (x : (Z : SSet.{0}).obj L),
      (H (Fin.last n)).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) ∈ A.obj L) :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE hAZ) := by
  let incl : (A : SSet.{0}) ⟶ (Z : SSet.{0}) := SSet.Subcomplex.homOfLE hAZ
  let inZ : ∀ _ : Fin (n + 1), Sweep (Z : SSet.{0}) (Z : SSet.{0}) :=
    fun i ↦ (H i).lift Z (hmem i)
  let inA : ∀ _ : Fin (n + 1), Sweep (A : SSet.{0}) (A : SSet.{0}) :=
    fun i ↦ ((H i).comp incl).lift A fun L x ↦ hkeep i L (incl.app L x) x.2
  have hz : ∀ i, Canon.IsHomotopic (𝟙 (Z : SSet.{0})) (inZ i).finish := fun i ↦ by
    induction i using Fin.induction with
    | zero => exact (inZ 0).isHomotopic_finish fun L x ↦ Subtype.ext (hstart L x)
    | succ i ih =>
      exact ih.trans ((inZ i.succ).isHomotopic_finish fun L x ↦ Subtype.ext (hlink i L x))
  have ha : ∀ i, Canon.IsHomotopic (𝟙 (A : SSet.{0})) (inA i).finish := fun i ↦ by
    induction i using Fin.induction with
    | zero => exact (inA 0).isHomotopic_finish fun L x ↦ Subtype.ext (hstart L _)
    | succ i ih =>
      exact ih.trans ((inA i.succ).isHomotopic_finish fun L x ↦ Subtype.ext (hlink i L _))
  let r : (Z : SSet.{0}) ⟶ (A : SSet.{0}) :=
    { app := fun L ↦ ↾fun x ↦ ⟨(H (Fin.last n)).finish.app L x, hlast L x⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
        (NatTrans.naturality_apply (H (Fin.last n)).finish f x) }
  refine Canon.IsWeakEquivalence.of_isHomotopic (g := r) ?_ ?_
  · exact (Canon.IsHomotopic.of_eq (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _
      fun _ ↦ rfl)).trans (ha (Fin.last n)).symm
  · exact (Canon.IsHomotopic.of_eq (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _
      fun _ ↦ rfl)).trans (hz (Fin.last n)).symm

end CobordismLow.Sites.Sweep
