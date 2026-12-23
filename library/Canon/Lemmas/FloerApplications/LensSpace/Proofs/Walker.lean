/-
Walker's invariant of a lens space surgery.
-/
import Canon.Lemmas.FloerApplications.LensSpace.UnknotSurgery
import Canon.Lemmas.NumberTheory.DedekindReciprocity
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Surgery.UnknotCharacterisation.Proofs.Gamma

/-!
# `Γ` of a knot with a lens space surgery

Walker's invariant of `S³_p(K)` is `-s(1, p) + Γ / p` and that of the oriented lens space
`L(p, q)`, the surgery with coefficient `p / (-q)` on the great circle, is `s(q, p)`.  So a knot
with `S³_p(K) ≅ L(p, q)` has `Γ = p (s(q, p) + s(1, p))`.

## Main results

* `FarFloer.LensSpace.gamma_eq_of_lensSpace_surgery`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff LaurentPolynomial

namespace FarFloer.LensSpace

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- **`Γ` of a knot with a lens space surgery**: if `S³_p(K)` is orientation-preservingly
homeomorphic to `L(p, q)`, then `Γ = p (s(q, p) + s(1, p))`. -/
theorem gamma_eq_of_lensSpace_surgery
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) {p : ℕ} (hp : 2 ≤ p) {q : ℤ}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L}
    (hL : Manifold3.IsOrientedLensSpace p q oL) (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ) :
    Casson.IsWalkerInvariant.gamma Δ = p * (dedekindSum q p + dedekindSum 1 p) := by
  have e : ∀ x : ℤ, (![x] : Fin 1 → ℤ) = fun _ => x := fun x => funext fun i => by fin_cases i; rfl
  have hU := isOrientedDehnSurgery_tube_zero hL
  have hU0 : (Knot.SphereTube.tube 0).IsZeroFramed :=
    (Knot.SphereTube.tube_isZeroFramed_iff 0).2 rfl
  have hd := Knot.diffeomorphic_of_surgery_homeomorphPreserves hM hU hh
  rw [e, e] at hM hU
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  -- only two clauses of Walker's invariant are needed: the invariance and the surgery formula
  have hinv : ∀ (A B : BordismB.ClosedOrientedManifold 3) (hA hB),
      A.orientation.Diffeomorphic B.orientation →
      Lescop.walkerValue A hA = Lescop.walkerValue B hB :=
    fun _ _ hA hB hd => Lescop.walkerValue_diffeomorphic hA hB hd
  have hsurg := Casson.IsWalkerInvariant.surgeryFormula_of_integral hinv
    Lescop.walkerValue_sub_eq_surgeryJump_of_unit
  have hS : Manifold3.IsRationalHomologySphere (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      haveI := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
        (X := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
      Finite.of_subsingleton⟩
  let S : BordismB.ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery S T hM.2.1
    (p := fun _ => (p : ℤ)) (q := fun _ => (1 : ℤ)) fun _ => isCoprime_one_right
  obtain ⟨N', hN'⟩ := Manifold3.exists_closed_isOrientedDehnSurgery S (Knot.SphereTube.tube 0)
    hU.2.1 (p := fun _ => (p : ℤ)) (q := fun _ => -q) fun i => by
      obtain ⟨-, -, -, -, r, s, -, -, -, -, -, -, hdet, -⟩ := hU
      exact ⟨s i, -r i, by linear_combination hdet i⟩
  obtain ⟨φ, hφ⟩ := hN.exists_diffeomorph hM
  obtain ⟨g, hg⟩ := hd
  obtain ⟨ψ, hψ⟩ := hU.exists_diffeomorph hN'
  have hdd : N.orientation.Diffeomorphic N'.orientation :=
    ⟨(φ.trans g).trans ψ, (hφ.diffeomorph_trans hg).diffeomorph_trans hψ⟩
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have hNQ := hN.isRationalHomologySphere hT hp0
  have hNQ' := hN'.isRationalHomologySphere hU0 hp0
  obtain ⟨χ, hχ, -, hord⟩ := hΔ.forall_basepoint (T.basePoint 0)
  have h1 : Alexander.IsAlexanderPolynomial ↥Knot.SphereTube.greatCircle.complement 1 := by
    rw [Surgery.Unknot.greatCircle_eq_unknot_toSphere]
    exact (Alexander.isAlexanderPolynomial_unknot_complement_iff 1).2 isUnit_one
  obtain ⟨χ', hχ', -, hord'⟩ := h1.forall_basepoint ((Knot.SphereTube.tube 0).basePoint 0)
  have e₁ := hsurg S N hS hNQ K T ((p : ℤ), 1) (1, 0) (0, 1) 1 χ hχ Δ hN
    (Casson.IsWalkerInvariant.isLongitude_of_isZeroFramed hT) hord
  have e₂ := hsurg S N' hS hNQ' _ (Knot.SphereTube.tube 0) ((p : ℤ), -q) (1, 0) (0, 1) 1 χ' hχ' 1
    hN' (Casson.IsWalkerInvariant.isLongitude_of_isZeroFramed hU0) hord'
  have jump : ∀ (a b : ℤ) (Γ : ℚ), Casson.IsWalkerInvariant.surgeryJump (1, 0) (0, 1) (a, b) 1 Γ =
      -Casson.IsWalkerInvariant.signedDedekindSum b a + b / a * Γ := fun a b Γ => by
    simp [Casson.IsWalkerInvariant.surgeryJump, Casson.IsWalkerInvariant.bracket,
      Casson.IsWalkerInvariant.signedDedekindSum, dedekindSum, Int.sign_neg]
    ring
  have key := e₁.symm.trans ((congrArg (· - _) (hinv N N' hNQ hNQ' hdd)).trans e₂)
  rw [jump, jump, Knot.gamma_one] at key
  simp only [Casson.IsWalkerInvariant.signedDedekindSum, Int.natAbs_natCast,
    Int.sign_natCast_of_ne_zero (show p ≠ 0 by omega), Int.cast_one, one_mul, mul_zero, add_zero,
    dedekindSum_neg, neg_neg] at key
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  field_simp at key ⊢
  push_cast at key
  linarith

end FarFloer.LensSpace

end
