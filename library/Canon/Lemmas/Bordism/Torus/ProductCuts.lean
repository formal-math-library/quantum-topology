import Canon.Lemmas.Bordism.Torus.StructuredRestrict
import Canon.Lemmas.HigherCat.TwoFold.Tuples

/-!
# Constant intervals and cells without points over the box

## Main definitions

* `HigherBord.IntSimplex.ofEnds`: constant intervals with given monotone families of ends.

## Main results

* `HigherBord.StructuredSubset.invObj_cell_of_forall_not_inBox`,
  `HigherBord.StructuredSubset.invHor_cell_of_forall_not_inBox`: a cell without points over the
  box is the image of a cell of the bordisms at `⟨0⟩` and has an invertible value.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord

/-- Constant intervals with the ends `lo` and `hi`. -/
def IntSimplex.ofEnds {k : ℕ} (lo hi : Fin (k + 1) → ℝ) (hlt : ∀ j, lo j < hi j)
    (hlo : Monotone lo) (hhi : Monotone hi) : IntSimplex k 0 where
  a j _ := lo j
  b j _ := hi j
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := hlt j
  a_mono _ _ h _ := hlo h
  b_mono _ _ h _ := hhi h

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n a b : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

namespace StructuredSubset

/-- A cell without points over the box is the image of the empty tuple. -/
theorem push_tupleCell_of_forall_not_inBox (N : StructuredSubset F E n V)
    {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {I : Cuts a b} (h : N.Fits f I)
    (hI : ∀ v ∈ N.carrier, ¬ I.InBox (f v)) :
    (tupleCell (fun β : Fin 0 => β.elim0) f hf I (fun β => β.elim0) (fun β => β.elim0)).push
      (SegalGamma.unitHom (1 : ℕ)) = N.cell f hf I h :=
  push_tupleCell _ hf _ _ _ N h (fun v hv hv' => absurd hv' (hI v hv)) fun β => β.elim0

/-- An object without points over the box has an invertible value. -/
theorem invObj_cell_of_forall_not_inBox (hC : IsSymmetricMonoidalComplete C)
    (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    {I : Cuts 0 0} (h : N.Fits f I) (hI : ∀ v ∈ N.carrier, ¬ I.InBox (f v)) :
    InvObj C Z (N.cell f hf I h).toObj := by
  rw [← N.push_tupleCell_of_forall_not_inBox hf h hI]
  exact invObj_push hC _ _ fun β => β.elim0

/-- A 1-morphism without points over the box has an invertible value. -/
theorem invHor_cell_of_forall_not_inBox (hC : IsSymmetricMonoidalComplete C)
    (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    {I : Cuts 1 0} (h : N.Fits f I) (hI : ∀ v ∈ N.carrier, ¬ I.InBox (f v)) :
    InvHor C Z (N.cell f hf I h) := by
  rw [← N.push_tupleCell_of_forall_not_inBox hf h hI]
  exact invHor_push hC _ _ fun β => β.elim0

end StructuredSubset

end HigherBord
