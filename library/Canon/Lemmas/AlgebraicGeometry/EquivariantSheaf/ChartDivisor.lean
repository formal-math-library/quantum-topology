import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.Intersections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Localizing
import Mathlib.Order.Bounds.Image

/-!
# Covers whose charts are complements of divisors

An open `v` of a cover by stable affine opens is the complement of an effective divisor if on every
open `U` one regular homogeneous function cuts out the intersection of `U` with `v`, the functions
of two opens differing by a unit on the smaller one.  Covers in which every open lies in such a
chart are closed under products.

## Main definitions

* `FurtherTheory.ChartDivisor`: functions that cut out a chart.
* `FurtherTheory.IsDivisorial`: every open lies in a chart with such functions.
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram TensorProduct

open scoped nonZeroDivisors

noncomputable section

namespace FurtherTheory

variable {P Q : Type} [Preorder P] [Preorder Q]

instance : HasIntersections PUnit :=
  ⟨fun _ _ => ⟨⟨⟩, by simp [IsLUB, IsLeast, upperBounds, lowerBounds]⟩⟩

instance [HasIntersections P] [HasIntersections Q] : HasIntersections (P × Q) where
  exists_isLUB U V := ⟨(inter U.1 V.1, inter U.2 V.2), isLUB_prod.2 (by
    rw [Set.image_pair, Set.image_pair]
    exact ⟨isLUB_inter _ _, isLUB_inter _ _⟩)⟩

section Finset

variable {ι : Type} [DecidableEq ι] (U V : {S : Finset ι // S.Nonempty})

/-- For sets of charts the intersection is given by the union of the sets. -/
theorem isLUB_union : IsLUB {U, V} ⟨U.1 ∪ V.1, U.2.mono Finset.subset_union_left⟩ :=
  ⟨by simp [upperBounds, ← Subtype.coe_le_coe], fun _ hW =>
    Finset.union_subset (hW (Set.mem_insert _ _)) (hW (Set.mem_insert_of_mem _ rfl))⟩

instance : HasIntersections {S : Finset ι // S.Nonempty} := ⟨fun U V => ⟨_, isLUB_union U V⟩⟩

end Finset

variable (X : GradedRingDiagram P) (Y : GradedRingDiagram Q)

/-- Functions that cut the open `v` out of every open. -/
structure ChartDivisor (v : P) where
  /-- The function on an open. -/
  fn (U : P) : X.ring U
  /-- Its weight. -/
  wt (U : P) : ℤ
  fn_mem (U : P) : fn U ∈ X.piece U (wt U)
  fn_regular (U : P) : fn U ∈ (X.ring U)⁰
  exists_unit {U V : P} (h : U ≤ V) : ∃ u : X.ring V, IsUnit u ∧ X.res h (fn U) = u * fn V
  isLocalization {U V : P} (h : U ≤ V) (hV : IsLUB {U, v} V) :
    letI := (X.res h).toRingHom.toAlgebra; IsLocalization.Away (fn U) (X.ring V)

/-- Every open lies in a chart that is the complement of a divisor. -/
class IsDivisorial : Prop where
  exists_divisor (U : P) : ∃ v ≤ U, Nonempty (ChartDivisor X v)

instance : IsDivisorial point where
  exists_divisor U := ⟨U, le_rfl, ⟨{
    fn := fun _ => (1 : ℂ)
    wt := fun _ => 0
    fn_mem := fun _ => one_mem_piece _
    fn_regular := fun _ => one_mem (point.ring U)⁰
    exists_unit := fun _ => ⟨(1 : ℂ), isUnit_one, (mul_one (1 : ℂ)).symm⟩
    isLocalization := fun _ _ => show IsLocalization.Away (1 : ℂ) ℂ from
      IsLocalization.away_of_isUnit_of_bijective ℂ isUnit_one Function.bijective_id }⟩⟩

variable {X Y} in
/-- The product of two charts that are complements of divisors. -/
def ChartDivisor.prod {v : P} {w : Q} (D : ChartDivisor X v) (E : ChartDivisor Y w) :
    ChartDivisor (X.prod Y) (v, w) where
  fn U := D.fn U.1 ⊗ₜ[ℂ] E.fn U.2
  wt U := D.wt U.1 + E.wt U.2
  fn_mem U := (LaurentCoaction.mem_piece _).2 (prodCoaction_tmul (D.fn_mem U.1) (E.fn_mem U.2))
  fn_regular U := by
    have hinj {R : Type} [CommRing R] [Algebra ℂ R] {r : R} (hr : r ∈ R⁰) :
        Function.Injective (LinearMap.mulLeft ℂ r) :=
      (isRegular_iff_mem_nonZeroDivisors.2 hr).left
    have h : Function.Injective (LinearMap.mulLeft ℂ (D.fn U.1 ⊗ₜ[ℂ] E.fn U.2)) := by
      rw [show LinearMap.mulLeft ℂ (D.fn U.1 ⊗ₜ[ℂ] E.fn U.2) = TensorProduct.map
        (LinearMap.mulLeft ℂ (D.fn U.1)) (LinearMap.mulLeft ℂ (E.fn U.2)) from
          TensorProduct.ext' fun _ _ => Algebra.TensorProduct.tmul_mul_tmul _ _ _ _]
      exact TensorProduct.map_injective_of_flat_flat _ _ (hinj (D.fn_regular _))
        (hinj (E.fn_regular _))
    exact isRegular_iff_mem_nonZeroDivisors.1 ((Commute.isRegular_iff (Commute.all _)).2 h)
  exists_unit {U V} h := by
    obtain ⟨a, ha, hDa⟩ := D.exists_unit h.1
    obtain ⟨b, hb, hEb⟩ := E.exists_unit h.2
    refine ⟨a ⊗ₜ[ℂ] b, ?_, ?_⟩
    · rw [← mul_one a, ← one_mul b, ← Algebra.TensorProduct.tmul_mul_tmul]
      exact (ha.map (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ))).mul
        (hb.map (Algebra.TensorProduct.includeRight (R := ℂ)))
    · show X.res h.1 (D.fn U.1) ⊗ₜ[ℂ] Y.res h.2 (E.fn U.2) = _
      rw [hDa, hEb]
      exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
  isLocalization {U V} h hV := by
    have h' := isLUB_prod.1 hV
    rw [Set.image_pair, Set.image_pair] at h'
    exact Algebra.TensorProduct.isLocalizationAway_map (X.res h.1) (Y.res h.2) _ _
      (D.isLocalization h.1 h'.1) (E.isLocalization h.2 h'.2)

instance [IsDivisorial X] [IsDivisorial Y] : IsDivisorial (X.prod Y) where
  exists_divisor U := by
    obtain ⟨v, hv, ⟨D⟩⟩ := IsDivisorial.exists_divisor (X := X) U.1
    obtain ⟨w, hw, ⟨E⟩⟩ := IsDivisorial.exists_divisor (X := Y) U.2
    exact ⟨(v, w), ⟨hv, hw⟩, ⟨D.prod E⟩⟩

end FurtherTheory

end
