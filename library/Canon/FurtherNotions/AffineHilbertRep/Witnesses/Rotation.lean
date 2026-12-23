import Canon.FurtherNotions.AffineHilbertRep.Witnesses.Restrict
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.Turned

/-!
# Irreducible representations with a given rotation

At every loop value `δ ≥ 2` each scalar of modulus one is the rotation at the lowest weight `k ≥ 1`
of an irreducible Hilbert representation of the affine category.

## Main definitions

* `FurtherNotions.turnedRep`: the representation on the orientations of flux `2k`.

## Main results

* `FurtherNotions.exists_isIrreducible_rotation`.
-/

namespace FurtherNotions

open AnnularTL AnnularTL.Oriented

/-- A loop value of at least two is that of a positive parameter. -/
theorem exists_loopValue_eq_of_two_le {δ : ℝ} (hδ : 2 ≤ δ) : ∃ r : ℝ, 0 < r ∧ loopValue r = δ := by
  rcases hδ.eq_or_lt with rfl | h
  · exact ⟨1, one_pos, by norm_num [loopValue]⟩
  · obtain ⟨r, hr, h⟩ := exists_loopValue_eq h
    exact ⟨r, by linarith, h⟩

/-- A scalar of modulus one is the square of one. -/
theorem exists_sq_eq_of_norm_eq_one {ω : ℂ} (hω : ‖ω‖ = 1) :
    ∃ z : ℂˣ, ‖(z : ℂ)‖ = 1 ∧ (z : ℂ) ^ 2 = ω := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ω two_pos
  have h1 : ‖z‖ = 1 := by
    have := congrArg norm hz
    rw [norm_pow, hω] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  exact ⟨Units.mk0 z (norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)), h1, hz⟩

/-- The Hilbert representation of the affine category on the orientations of flux `2k`. -/
noncomputable def turnedRep (r : ℝ) (hr : 0 < r) (k : ℕ+) (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) :
    AffineHilbertRep.{0} (loopValue r) where
  space x := EuclideanSpace ℂ (Flux (2 * k) x.size)
  map D := turnedMap r z (2 * k) D.1
  map_id _ := turnedMap_id
  map_comp E D := turnedMap_comp hr (Nat.mul_pos two_pos k.pos) E.1 D.1
  inner_map D := inner_turnedMap hz D.1

/-- The invariant of this representation. -/
theorem hasInvariant_turnedRep {r : ℝ} (hr : 0 < r) (k : ℕ+) {z : ℂˣ} (hz : ‖(z : ℂ)‖ = 1) :
    (turnedRep r hr k z hz).HasInvariant (.rotation k ((z : ℂ) ^ 2)) := by
  refine ⟨fun x hx => ?_,
    inferInstanceAs (Nontrivial (EuclideanSpace ℂ (Flux (2 * k) (2 * k)))),
    turnedMap_rotation_two hr (Nat.mul_pos two_pos k.pos)⟩
  have := flux_isEmpty (t := 2 * k) (n := x.size) (by simp only [ShadedObj.size]; omega)
  exact ⟨fun v w => PiLp.ext fun f => isEmptyElim (α := Flux (2 * k) x.size) f⟩

/-- At every loop value `δ ≥ 2` the rotation of an irreducible representation of lowest weight
`k ≥ 1` may be any scalar of modulus one. -/
theorem exists_isIrreducible_rotation {δ : ℝ} (hδ : 2 ≤ δ) (k : ℕ+) {ω : ℂ} (hω : ‖ω‖ = 1) :
    ∃ V : AffineHilbertRep.{0} δ, V.IsIrreducible ∧ V.HasInvariant (.rotation k ω) := by
  obtain ⟨r, hr, rfl⟩ := exists_loopValue_eq_of_two_le hδ
  obtain ⟨z, hz, rfl⟩ := exists_sq_eq_of_norm_eq_one hω
  let V := turnedRep r hr k z hz
  have hfd : ∀ x, FiniteDimensional ℂ (V.space x) := fun x =>
    inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ (Flux (2 * k) x.size)))
  let ξ : EuclideanSpace ℂ (Flux (2 * k) (2 * k)) := EuclideanSpace.single default 1
  have hξ : ∀ v : EuclideanSpace ℂ (Flux (2 * k) (2 * k)), v = v default • ξ := fun v =>
    PiLp.ext fun f => by
      obtain rfl : f = default := Subsingleton.elim _ _
      simp [ξ]
  have hξ0 : (ξ : V.space (.marked k)) ≠ 0 := fun h => by
    simpa [ξ] using congrArg (fun w : EuclideanSpace ℂ (Flux (2 * k) (2 * k)) => w default) h
  refine ⟨V.restrict (V.generated (b := .marked k) ξ)
    (fun _ => Submodule.closed_of_finiteDimensional _) (AffineHilbertRep.map_mem_generated _),
    AffineHilbertRep.isIrreducible_restrict_generated hξ0 fun D => ⟨_, hξ _⟩, fun x hx => ?_,
    nontrivial_of_ne ⟨ξ, AffineHilbertRep.mem_generated _⟩ 0
      fun h => hξ0 (congrArg Subtype.val h), fun v => Subtype.ext ?_⟩
  · have := flux_isEmpty (t := 2 * k) (n := x.size) (by simp only [ShadedObj.size]; omega)
    exact ⟨fun v w => Subtype.ext (PiLp.ext fun f => isEmptyElim (α := Flux (2 * k) x.size) f)⟩
  · exact turnedMap_rotation_two hr (Nat.mul_pos two_pos k.pos) v.1

end FurtherNotions
