/-
Birman's theorem for the sphere with four marked points.
-/
import Canon.Lemmas.Checks.Surface.Proofs.FiniteMarking
import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.Presentation

/-!
# Birman's theorem for four points of a sphere

`Surface.SphereFour.Mod` is a group given by generators and relations.  On every sphere with four
marked points it is the mapping class group: the generators are the half turns about three arcs,
each of which ends where the next begins.

## Main results

* `Checks.SphereFour.exists_mulEquiv_mod`: the isomorphism.
-/

noncomputable section

open Set Function Canon Canon.FourPuncturedSphere
open scoped Manifold ContDiff
open Export.SphereFour

namespace Checks.SphereFour

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {o : Manifold.Orientation (𝓡 2) M} {P : Finset M}

/-- The presentation as the mapping class group of the surface. -/
def RealChart.equivMod (R : RealChart o.toOther P) :
    Surface.SphereFour.Mod ≃* Surface.Mod o (P : Set M) :=
  R.mulEquiv.trans (FiniteMarking.modEquiv o P.finite_toSet).symm

/-- The class of a diffeomorphism is the image of `x` when its older class is. -/
theorem RealChart.equivMod_eq_mk_iff (R : RealChart o.toOther P) {x : Surface.SphereFour.Mod}
    {f : Surface.diffeoGroup o (P : Set M)} :
    R.equivMod x = QuotientGroup.mk f ↔
      R.hom x = MappingClassGroup.mk o.toOther _ (Surface.diffeoGroupEquivOther o _ f) :=
  (FiniteMarking.modEquiv o P.finite_toSet).symm_apply_eq

/-- The half turns are the conjugates of the first by the powers of the quarter turn. -/
theorem RealChart.hom_halfTwist_eq {o : ManifoldOrientation (𝓡 2) M} (R : RealChart o P)
    (i : Fin 3) : R.hom (Surface.SphereFour.halfTwist i) =
      MappingClassGroup.mk o _ (R.quarter ^ (i : ℕ) * R.word (.of false) *
        (R.quarter ^ (i : ℕ))⁻¹) := by
  have h1 := R.mk_quarter_conj (R.word_spec _).1 (R.reads_word_of false) (R.word_spec _).1
    (R.reads_word_of true)
  rw [R.hom_halfTwist]
  fin_cases i
  · simp [half]
  · simpa [half] using h1.symm
  · simp only [map_mul, map_inv] at h1
    simp [half, sq, ← h1, mul_assoc]

omit [CompactSpace M] in
/-- **Birman's theorem** for four points of a sphere.  The group given by generators and relations
is the mapping class group; in a chart with the marked points `-1`, `0`, `1` and infinity the
generators are the half turn `S` about the first two and its conjugates by the powers of
`z ↦ (z + 1) / (1 - z)`, which moves each marked point to the next. -/
theorem exists_mulEquiv_mod (o : Manifold.Orientation (𝓡 2) M) (hM : Surface.IsOfType M 0 0 0)
    {P : Finset M} (hP : P.card = 4) :
    ∃ (Φ : Surface.SphereFour.Mod ≃* Surface.Mod o (P : Set M)) (ψ : ℂ → M)
      (S ρ : Surface.diffeoGroup o (P : Set M)),
      IsPlaneChart ψ P ∧ IsOrientationPreserving Canon.Manifold.planeOrientation o.toOther ψ ∧
      (∀ z, (S : M ≃ₜ M) (ψ z) = ψ ((turn false : ℂ ≃ₜ ℂ) z)) ∧
      (∀ z ≠ 1, (ρ : M ≃ₜ M) (ψ z) = ψ ((z + 1) / (1 - z))) ∧
      ∀ i : Fin 3, Φ (Surface.SphereFour.halfTwist i) =
        QuotientGroup.mk (ρ ^ (i : ℕ) * S * (ρ ^ (i : ℕ))⁻¹) := by
  have := hM.isSurfaceOfType.compactSpace
  obtain ⟨R⟩ := nonempty_realChart o.toOther hM.isSurfaceOfType hP
  let e := Surface.diffeoGroupEquivOther o (P : Set M)
  refine ⟨R.equivMod, R.chart, e.symm (R.word (.of false)), e.symm R.quarter, R.isPlaneChart,
    R.isOrientationPreserving, fun z => (R.reads_word_of false z).symm,
    fun z hz => R.trans_one_chart hz, fun i => R.equivMod_eq_mk_iff.2 ?_⟩
  rw [R.hom_halfTwist_eq]
  simp [e]

end Checks.SphereFour
