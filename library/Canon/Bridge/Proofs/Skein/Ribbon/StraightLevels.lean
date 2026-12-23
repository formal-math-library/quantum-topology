import Canon.Bridge.Proofs.Skein.Ribbon.CouponsShown
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.Faces
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.Recursion

/-!
# The words of a relation shown straight

The graphs of a relation of drawings are isotopic to graphs that are still equal outside the cube
and show their words straight in it, with all coupons that reach the cube: straight rows and slices
with straight ends at the heights at which the expressions of the words are drawn.

## Main results

* `RibbonSkein.OtherBridge.exists_straightWord`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph SlicedTangle ManifoldOrientation CouponColour)
open Canon.Skein (RibbonPicture SpacePicture IsPositiveEmbedding IsDrawing GraphAgreesWith
  columnBox)
open Canon.Skein.RibbonExamples (Space)

universe u v w

variable {V : Type u} [CategoryTheory.Category.{v} V] [CategoryTheory.MonoidalCategory V]
  [CategoryTheory.RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M}
  {K : RibbonPicture V (CouponColour V) I M} {s t : List (TangleEnd V)}

/-- **Straight words.** The graphs of a relation of drawings are isotopic to graphs that are equal
outside a cube and show the words, and the coupons that reach the cube, straight in it. -/
theorem exists_straightWord [T2Space M] (hφ : IsPositiveEmbedding o φ) {n : ℕ}
    {d : Fin n → SlicedTangle V (CouponColour V) s t}
    {P : Fin n → SpacePicture V (CouponColour V)}
    {T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    (h : ∀ i, IsDrawing (P i) (d i) ∧ GraphAgreesWith φ K (P i) (T i)) :
    ∃ φ' : Space → M, IsPositiveEmbedding o φ' ∧
      ∃ T₁ : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) I M,
        (∀ i, (T i).IsIsotopic (T₁ i) ∧ IsStraightWord φ' (T₁ i) (d i).slices s (-1) 1 ∧
          CouponsShown φ' (T₁ i) (columnBox (-1) 1)) ∧
        ∀ i j, (RibbonPicture.ofGraph (T₁ i).1).restrict (φ' '' columnBox (-1) 1)ᶜ =
          (RibbonPicture.ofGraph (T₁ j).1).restrict (φ' '' columnBox (-1) 1)ᶜ := by
  obtain ⟨T₁, h₁, hout⟩ := exists_straightFaces hφ h
  choose T₂ η hη hmv hword using fun i => (h₁ i).2.exists_straightWord hφ
  have hbox : ∀ i, IsMovedIn φ (columnBox (-1) 1) (T₁ i) (T₂ i) := fun i =>
    (hmv i).mono (Canon.Skein.columnBox_subset (by linarith [hη i]) (by linarith [hη i]))
  have hshown : ∀ i, CouponsShown φ (T₁ i) (columnBox (-1) 1) := fun i c p hp hm q hq =>
    image_subset_range φ _ ((h₁ i).2.coupon c ⟨p, hp, hm⟩ q hq)
  exact ⟨φ, hφ, T₂, fun i => ⟨Relation.EqvGen.trans _ _ _ (h₁ i).1 (hbox i).1, hword i,
      (hbox i).couponsShown (hshown i)⟩,
    fun i j => (hbox i).2.trans ((hout i j).trans (hbox j).2.symm)⟩

end RibbonSkein.OtherBridge
