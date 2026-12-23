/-
Tests for the vectors of the coloured cores.
-/
import Canon.Export.TQFT.ColouredCore
import Canon.Lemmas.Export.TQFT.CliffordTorusCore
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.Threading
import Canon.Lemmas.Skein.TorusSlopeBand
import Canon.Lemmas.WRT.CliffordVectors
import Canon.Lemmas.WRT.SkeinOperator
import Canon.Skein.TorusGenerators

/-!
# Tests for the vectors of the coloured cores

* The vector of the colour `i` is the operator `S_i` of the longitude at the vector of the empty
  link.
* The colour `0` gives the vector of the empty link, the colour `1` that of the longitude, and
  `e (i + 2) = y e (i + 1) - e i`.
* The core is not zero where `A² + A⁻²` is not.
* At a primitive `4r`-th root of unity the colour `r - 1` gives zero.
* The colour `1` is the band in the half plane `x₃ = 0 < x₂` parallel to the great circle
  `z₂ = 0`.
-/

noncomputable section

namespace Export

open scoped Manifold ContDiff
open Metric Polynomial Skein Set WRT

variable {s : HeegaardSplitting Surface.torusOrientation 1} (hs : IsCliffordSplitting s)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The vector of the colour `i` is the operator `S_i` of the longitude at the vector of the
empty link. -/
theorem colouredCoreVector_eq_aeval (i : ℕ) : colouredCoreVector hs R A i =
    aeval (skeinOperator s R A (Skein.torusY R A) : Module.End R (BHMVSpace s R A))
      (Chebyshev.S R (i : ℕ)) (BHMVSpace.ofLink s R A ∅) := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator R A
  set vb : Fin 1 → ℝ × ℝ → (Circle × Circle) × ℝ :=
    fun _ => verticalBand (Torus.slopeParam 1 0) (fun _ => 0) 1 with hvb
  have hne : (1 : ℤ) ≠ 0 ∨ (0 : ℤ) ≠ 0 := Or.inl one_ne_zero
  have hinj : ∀ t t', Torus.slopeParam 1 0 t = Torus.slopeParam 1 0 t' → ∃ k : ℤ, t' = t + k :=
    fun t t' e => (Torus.slopeParam_eq_iff isCoprime_one_left).1 e
  have hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) vb :=
    (isBandFamily_verticalBand_standard (Torus.contMDiff_slopeParam 1 0)
      (Torus.periodic_slopeParam 1 0) (Torus.mfderiv_slopeParam_ne_zero hne) hinj
      fun _ => BoundarylessManifold.isInteriorPoint).1
  have hβ : (fun _ : Fin 1 => fun p : ℝ × ℝ =>
      s.collar ((Circle.exp (2 * Real.pi * p.1), 1), p.2)) = fun j p => s.collar (vb j p) := by
    funext j p
    simp [hvb, Skein.verticalBand_apply, Torus.slopeParam]
  have hsm := s.isSplittingCollar.contMDiff_collar s.coe_collar
  have hb' : IsBandFamily (𝓡 3) fun j p => s.collar (vb j p) :=
    hb.comp_of_injOn hsm (s.isSplittingCollar.injective_collar s.coe_collar).injOn
      (fun x _ => by
        obtain ⟨B, hB, -⟩ := s.isSplittingCollar.preserves_collar s.preserves_lower s.coe_collar x
        intro v w e
        exact B.injective ((hB v).trans (e.trans (hB w).symm)))
      fun _ _ => BoundarylessManifold.isInteriorPoint
  have key : ∀ k : Fin 1 → ℕ,
      BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A
          (cable (𝓡 3) (fun j p => s.collar (vb j p)) k)) =
        ρ (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A
          (cable (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) vb k)) (BHMVSpace.ofLink s R A ∅) := by
    intro k
    rw [hρ]
    refine congrArg (BHMVSpace.mk s R A) (s.isCollarAction_collarAction R A _ ∅ _
      (by rw [FramedLink.coe_empty]; exact disjoint_empty _) ?_).symm
    rw [FramedLink.coe_empty, union_empty, coe_cable hb', coe_cable hb]
    ext x
    constructor
    · rintro ⟨j, a, b, hab, rfl⟩
      exact ⟨_, ⟨j, a, b, hab, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, a, b, hab, rfl⟩, rfl⟩
      exact ⟨j, a, b, hab, rfl⟩
  rw [colouredCoreVector, Skein.coloredKnot, Skein.thread, hβ, thread_eq_threadSum,
    ← hρ, aeval_algHom_apply, Skein.torusY, ← range_slopeParam_eq_torusCurve,
    ← threadSum_mk_cable_verticalBand Surface.torusOrientation R A
      (Torus.contMDiff_slopeParam 1 0) (Torus.periodic_slopeParam 1 0)
      (Torus.mfderiv_slopeParam_ne_zero hne) hinj fun _ => BoundarylessManifold.isInteriorPoint]
  simp only [threadSum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, key]
  rfl

/-- The colour `0` gives the vector of the empty link. -/
theorem colouredCoreVector_zero : colouredCoreVector hs R A 0 = BHMVSpace.ofLink s R A ∅ := by
  simp [colouredCoreVector_eq_aeval]

/-- The colour `1` gives the longitude pushed into the solid torus. -/
theorem colouredCoreVector_one : colouredCoreVector hs R A 1 =
    skeinOperator s R A (Skein.torusY R A) (BHMVSpace.ofLink s R A ∅) := by
  simp [colouredCoreVector_eq_aeval]

/-- The longitude moves a colour to its two neighbours. -/
theorem colouredCoreVector_add_two (i : ℕ) : colouredCoreVector hs R A (i + 2) =
    skeinOperator s R A (Skein.torusY R A) (colouredCoreVector hs R A (i + 1)) -
      colouredCoreVector hs R A i := by
  simp only [colouredCoreVector_eq_aeval]
  rw [show ((i + 2 : ℕ) : ℤ) = (i : ℤ) + 2 by push_cast; rfl, Chebyshev.S_add_two, map_sub,
    map_mul, aeval_X, LinearMap.sub_apply, Module.End.mul_apply, Nat.cast_succ]

/-- The core does not give zero where `A² + A⁻² ≠ 0`. -/
theorem colouredCoreVector_one_ne_zero
    (hA : (A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) ≠ 0) :
    colouredCoreVector hs R A 1 ≠ 0 := by
  rw [colouredCoreVector_one]
  exact Clifford.skeinOperator_longitude_mk_empty_ne_zero s
    (CliffordTorus.eq_of_isCliffordSplitting hs).2 A hA

/-- At a primitive `4r`-th root of unity the colour `r - 1` gives zero. -/
theorem colouredCoreVector_sub_one_eq_zero {K : Type*} [Field K] {r : ℕ} (hr : 2 ≤ r) (B : Kˣ)
    (hB : IsPrimitiveRoot (B : K) (4 * r)) : colouredCoreVector hs K B (r - 1) = 0 := by
  obtain ⟨hl, hb⟩ := CliffordTorus.eq_of_isCliffordSplitting hs
  rw [CliffordTorus.colouredCoreVector_eq_colour hs B,
    show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega]
  exact CliffordTorus.colour_eq_zero s hl hb hr hB

/-- The colour `1` is the vector of the band of the half plane `x₃ = 0 < x₂` where `x₂²` runs
from `1/5` to `4/13`: it is parallel to the core `x₂ = x₃ = 0` and has linking number zero with
it. -/
theorem colouredCoreVector_one_eq_ofLink :
    ∃ K : FramedLink (𝓡 3) s.lower,
      (∀ x : s.lower, x ∈ K ↔ x.1.1 3 = 0 ∧ 0 < x.1.1 2 ∧
        1 / 5 ≤ x.1.1 2 ^ 2 ∧ x.1.1 2 ^ 2 ≤ 4 / 13) ∧
      colouredCoreVector hs R A 1 = BHMVSpace.ofLink s R A K := by
  obtain ⟨hl, hb⟩ := CliffordTorus.eq_of_isCliffordSplitting hs
  have hab : -Real.log 3 < Real.log (7 / 5) := by
    have h1 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
    have h2 := Real.log_pos (show (1 : ℝ) < 7 / 5 by norm_num)
    linarith
  obtain ⟨K, hK, e⟩ := Clifford.collarAction_curveClass_mk_empty (R := R) s hb A
    (isCoprime_one_left : IsCoprime 1 (0 : ℤ)) hab
  rw [Clifford.image_collar_longitude] at hK
  refine ⟨K, fun x => ?_, ?_⟩
  · have hm : x ∈ K ↔ x.1 ∈ Clifford.longitudeBall '' Skein.standardAnnulus := by
      rw [← hK]
      exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, e⟩ => Subtype.ext e ▸ hy⟩
    have hx : x.1 ∈ Clifford.longitudeBall '' Skein.standardAnnulus ↔
        Clifford.exchange (x.1 : EuclideanSpace ℝ (Fin 4)) ∈
          Clifford.ballFun (7 / 27) (32 / 27) '' Skein.standardAnnulus := by
      constructor
      · rintro ⟨p, hp, hpx⟩
        exact ⟨p, hp, by rw [← hpx]; exact (Clifford.exchange_exchange _).symm⟩
      · rintro ⟨p, hp, hpx⟩
        refine ⟨p, hp, Subtype.ext ?_⟩
        rw [Clifford.coe_longitudeBall, hpx, Clifford.exchange_exchange]
    have hn := Clifford.normSq_add x.1
    rw [hm, hx, Clifford.image_ballFun_standardAnnulus (k := 7 / 27) (m := 32 / 27) (by norm_num)
      (by norm_num)]
    simp only [mem_ofPred_eq, Clifford.normSq₁, Clifford.normSq₂, Clifford.exchange] at hn ⊢
    norm_num [Matrix.cons_val]
    intro h1 _
    have e2 : ∀ a b c d : ℝ, ![a, b, c, d] (2 : Fin 4) = c := fun _ _ _ _ => rfl
    have e3 : ∀ a b c d : ℝ, ![a, b, c, d] (3 : Fin 4) = d := fun _ _ _ _ => rfl
    rw [h1] at hn ⊢
    simp only [e2, e3, zero_pow two_ne_zero, add_zero] at hn ⊢
    constructor
    · rintro ⟨_, hlo, hhi⟩
      constructor <;> linarith
    · rintro ⟨hlo, hhi⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rw [colouredCoreVector_one, Skein.torusY, BHMVSpace.ofLink, BHMVSpace.ofLink,
      s.skeinOperator_mk R A, e]

end Export

end
