/-
The group of a knot that an isotopy carries to a round circle of space is commutative.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RoundTubes
import Canon.Lemmas.Knot.IsotopyExtensionLink
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Topology.HomotopyEquivPathConnected

/-!
# The group of a round circle

The complement in space of a horizontal round circle has commutative fundamental group: adding
the point at infinity does not change it and gives the complement of a great circle.

## Main results

* `FarFloer.HaydenSundberg.fundamentalGroup_roundCircle_compl_comm`.
* `FarFloer.HaydenSundberg.fundamentalGroup_complementOf_comm_of_isotopicB`.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The complement of the plane unit circle of space has commutative group. -/
theorem fundamentalGroup_unknotCurve_compl_comm (x : ↥((range Knot.unknotCurve)ᶜ : Set E3))
    (a b : FundamentalGroup _ x) : a * b = b * a := by
  have hA := Knot.stereoInv_image_range_unknotCurve
  have hAc : IsClosed (Knot.stereoInv '' range Knot.unknotCurve) :=
    ((Knot.periodic_unknotCurve.compact_of_continuous (by positivity)
      Knot.contDiff_unknotCurve.continuous).image Knot.continuous_stereoInv).isClosed
  have hpole : Knot.spherePole ∉ Knot.stereoInv '' range Knot.unknotCurve := by
    rintro ⟨y, -, hy⟩
    have : Knot.spherePole ∈ ({Knot.spherePole}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
      Knot.range_stereoInv_eq_compl_pole ▸ ⟨y, hy⟩
    exact this rfl
  have : PathConnectedSpace ↥(Knot.stereoInv '' range Knot.unknotCurve)ᶜ := by
    have : PathConnectedSpace ↥(Sphere3.greatCircleᶜ) :=
      Sphere3.greatCircleComplHomotopyEquiv.pathConnectedSpace
    rw [hA]
    infer_instance
  let ι : C(↥((range Knot.unknotCurve)ᶜ : Set E3), ↥(Knot.stereoInv '' range Knot.unknotCurve)ᶜ) :=
    ⟨fun y => ⟨Knot.stereoInv y, fun ⟨z, hz, he⟩ =>
      y.2 (Knot.isEmbedding_stereoInv.injective he ▸ hz)⟩,
      (Knot.continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  apply (Knot.map_bijective_of_coe_eq_stereoInv hAc hpole
    (fun y => Knot.isEmbedding_stereoInv.injective.mem_set_image) ι (fun _ => rfl) x).1
  rw [map_mul, map_mul]
  exact Knot.fundamentalGroup_compl_stereoInv_unknotCurve_comm _ _ _

/-- The zero set of the polynomial of a round circle is that circle. -/
theorem torusQ_eq_zero_iff {c p : E3} {ρ : ℝ} (hρ : 0 < ρ) :
    torusQ c ρ p = 0 ↔ ρ⁻¹ • (p - c) ∈ range Knot.unknotCurve := by
  constructor
  · intro h
    rw [torusQ, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
      sq_eq_zero_iff, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero, sub_eq_zero,
      shadowSq] at h
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨t, ht₀, ht₁⟩ : ∃ t : ℝ, Real.cos t = ρ⁻¹ * (p 0 - c 0) ∧
        Real.sin t = ρ⁻¹ * (p 1 - c 1) := by
      have hz : ‖(⟨ρ⁻¹ * (p 0 - c 0), ρ⁻¹ * (p 1 - c 1)⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one, mul_pow, mul_pow, ← mul_add, h₁,
          inv_pow, inv_mul_cancel₀ (by positivity)]
      refine ⟨Complex.arg ⟨ρ⁻¹ * (p 0 - c 0), ρ⁻¹ * (p 1 - c 1)⟩, ?_, ?_⟩
      · rw [Complex.cos_arg (by intro h0; rw [h0] at hz; simp at hz), hz, div_one]
      · rw [Complex.sin_arg, hz, div_one]
    refine ⟨t, ?_⟩
    ext k
    fin_cases k <;> simp [Knot.unknotCurve, ht₀, ht₁, h₂]
  · rintro ⟨t, ht⟩
    have h : ∀ k, p k - c k = ρ * Knot.unknotCurve t k := fun k => by
      rw [ht]
      simp [hρ.ne']
    simp only [torusQ, shadowSq, h]
    simp [Knot.unknotCurve, mul_pow, ← mul_add]

/-- **The group of a round circle is commutative.** -/
theorem fundamentalGroup_roundCircle_compl_comm {c : E3} {ρ : ℝ} (hρ : 0 < ρ)
    (x : ↥({p : E3 | torusQ c ρ p = 0}ᶜ)) (a b : FundamentalGroup _ x) : a * b = b * a := by
  let φ : E3 ≃ₜ E3 :=
    (Homeomorph.subRight c).trans (Homeomorph.smulOfNeZero ρ⁻¹ (inv_ne_zero hρ.ne'))
  have h : φ '' {p | torusQ c ρ p = 0} = range Knot.unknotCurve := by
    ext q
    rw [φ.image_eq_preimage_symm]
    show torusQ c ρ (φ.symm q) = 0 ↔ _
    rw [torusQ_eq_zero_iff hρ]
    exact iff_of_eq (congrArg (· ∈ range Knot.unknotCurve) (φ.apply_symm_apply q))
  obtain ⟨e⟩ := Knot.nonempty_homeomorph_compl_of_image_eq φ h
  exact FundamentalGroup.commute_of_homeomorph e fundamentalGroup_unknotCurve_compl_comm x a b

/-- **A knot isotopic to a round circle has commutative group.** -/
theorem fundamentalGroup_complementOf_comm_of_isotopicB {K K' : Knot.Link (𝓡 3) E3 1} {c : E3}
    {ρ : ℝ} (hρ : 0 < ρ) (h : K.IsotopicB K') (hK' : K'.carrier = {p | torusQ c ρ p = 0})
    (x : K.complementOf Finset.univ) (a b : FundamentalGroup (K.complementOf Finset.univ) x) :
    a * b = b * a := by
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph_image_carrier
  obtain ⟨e⟩ := Knot.nonempty_homeomorph_compl_of_image_eq φ (hφ.trans hK')
  have hset : (K.complementOf Finset.univ : Set E3) = K.carrierᶜ := by
    ext p
    simp [Knot.Link.mem_complementOf, Knot.Link.carrier]
  exact FundamentalGroup.commute_of_homeomorph ((Homeomorph.setCongr hset).trans e)
    (fundamentalGroup_roundCircle_compl_comm hρ) x a b

end FarFloer.HaydenSundberg

end
