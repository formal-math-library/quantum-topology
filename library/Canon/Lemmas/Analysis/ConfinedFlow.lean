import Canon.Lemmas.Analysis.LipschitzFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Flows confined by a barrier and conserved quantities

A time-dependent `C¹` vector field which preserves a quantity `Q` and points strictly inward along
a barrier `Φ = c` can be cut off, without change near the compact confined set, to a bounded
Lipschitz field whose solutions starting in that set stay there. So `LipschitzFlow` gives them for
the whole time interval. This is the existence argument for rescaled parallel transport on
non-proper families.
-/

open Set Filter Topology
open scoped NNReal ContDiff Manifold

namespace ConfinedFlow

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ E]

/-- A `C¹` field that preserves `Q` and points inward along `Φ = c` extends off the compact
confined set to a bounded Lipschitz field whose solutions cannot leave that set forwards in
time. -/
theorem exists_lipschitz_field_confined (v : ℝ × E → E) {U : Set (ℝ × E)} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 1 v U) (Q : ℝ × E → F) (Φ : ℝ × E → ℝ) (q : F) (c a b : ℝ)
    (hK : IsCompact {p : ℝ × E | p.1 ∈ Icc a b ∧ Q p = q ∧ Φ p ≤ c})
    (hKU : {p : ℝ × E | p.1 ∈ Icc a b ∧ Q p = q ∧ Φ p ≤ c} ⊆ U)
    (hQd : ∀ p ∈ U, DifferentiableAt ℝ Q p) (hΦd : ∀ p ∈ U, DifferentiableAt ℝ Φ p)
    (hQ : ∀ p ∈ U, fderiv ℝ Q p (1, v p) = 0)
    (hΦ : ∀ p ∈ U, p.1 ∈ Icc a b → Q p = q → Φ p = c → fderiv ℝ Φ p (1, v p) < 0) :
    ∃ (w : ℝ → E → E) (L C : ℝ≥0), (∀ t, LipschitzWith L (w t)) ∧
      (∀ x, Continuous fun t => w t x) ∧ (∀ t x, ‖w t x‖ ≤ C) ∧
      (∀ᶠ p in 𝓝ˢ {p : ℝ × E | p.1 ∈ Icc a b ∧ Q p = q ∧ Φ p ≤ c}, w p.1 p.2 = v p) ∧
      ∀ γ : ℝ → E, LipschitzFlow.IsSol w γ → ∀ t₀ ∈ Icc a b,
        (Q (t₀, γ t₀) = q ∧ Φ (t₀, γ t₀) ≤ c) →
        ∀ t ∈ Icc t₀ b, Q (t, γ t) = q ∧ Φ (t, γ t) ≤ c := by
  set K := {p : ℝ × E | p.1 ∈ Icc a b ∧ Q p = q ∧ Φ p ≤ c} with hKdef
  obtain ⟨T, hT, hKT, hTU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, ℝ × E)) (n := (⊤ : ℕ∞)) hK.isClosed hKT
  let W : ℝ × E → E := fun p => χ p • v p
  have hχd : ContDiff ℝ 1 (χ : ℝ × E → ℝ) := (χ.contMDiff.contDiff).of_le (by norm_num)
  have hsupp : HasCompactSupport W :=
    HasCompactSupport.intro hT fun p hp => by simp [W, hχ0 p hp]
  have hW : ContDiff ℝ 1 W := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ U
    · exact hχd.contDiffAt.smul (hv.contDiffAt (hU.mem_nhds hp))
    · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
        (eventually_of_mem (hT.isClosed.isOpen_compl.mem_nhds fun h => hp (hTU h))
          fun x hx => by simp [W, hχ0 x hx])
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp hW one_ne_zero
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hW.continuous
  have heq : ∀ᶠ p in 𝓝ˢ K, W p = v p ∧ p ∈ U :=
    (hχ1.and (hU.mem_nhdsSet.2 hKU)).mono fun p hp => ⟨by rw [show W p = χ p • v p from rfl, hp.1, one_smul], hp.2⟩
  refine ⟨fun t x => W (t, x), L, C.toNNReal, fun t => ?_, fun x => ?_, fun t x => ?_,
    heq.mono fun p hp => hp.1, ?_⟩
  · simpa [Function.comp_def] using hL.comp (LipschitzWith.prodMk_left t)
  · exact hW.continuous.comp (continuous_id.prodMk continuous_const)
  · exact (hC _).trans (Real.le_coe_toNNReal C)
  intro γ hγ t₀ ht₀ h₀
  let σ : ℝ → ℝ × E := fun t => (t, γ t)
  have hσc : Continuous σ := continuous_id.prodMk hγ.continuous
  have key : Icc t₀ b ⊆ σ ⁻¹' K := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ((hK.isClosed.preimage hσc).inter
      isClosed_Icc) ⟨ht₀, h₀⟩ fun x hx => ?_
    obtain ⟨hxK, hx0, hxb⟩ := hx
    obtain ⟨d, hd, hdb, hdK⟩ : ∃ d > x, d ≤ b ∧ ∀ t ∈ Icc x d, W (σ t) = v (σ t) ∧ σ t ∈ U := by
      have h1 : ∀ᶠ t in 𝓝[≥] x, W (σ t) = v (σ t) ∧ σ t ∈ U :=
        ((hσc.tendsto x).eventually (heq.filter_mono (nhds_le_nhdsSet (show σ x ∈ K from hxK)))).filter_mono
          nhdsWithin_le_nhds
      obtain ⟨d, hd, hdK⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h1
      exact ⟨min d b, lt_min hd hxb, min_le_right _ _,
        fun t ht => hdK ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩
    have hder : ∀ t ∈ Icc x d, HasDerivAt σ (1, v (σ t)) t := by
      intro t ht
      have h := (hγ t)
      simp only [] at h
      rw [show W (t, γ t) = v (σ t) from (hdK t ht).1] at h
      exact (hasDerivAt_id t).prodMk h
    have hQc : ∀ t ∈ Icc x d, Q (σ t) = q := by
      intro t ht
      have hd' : ∀ s ∈ Icc x d, HasDerivAt (fun s => Q (σ s)) 0 s := fun s hs =>
        ((hQd _ (hdK s hs).2).hasFDerivAt.comp_hasDerivAt s (hder s hs)).congr_deriv
          (hQ _ (hdK s hs).2)
      exact (constant_of_has_deriv_right_zero (fun s hs => (hd' s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd' s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht).trans hxK.2.1
    have hΦc : ∀ t ∈ Icc x d, Φ (σ t) ≤ c := by
      have hd' : ∀ s ∈ Icc x d,
          HasDerivAt (fun s => Φ (σ s)) (fderiv ℝ Φ (σ s) (1, v (σ s))) s := fun s hs =>
        (hΦd _ (hdK s hs).2).hasFDerivAt.comp_hasDerivAt s (hder s hs)
      intro t ht
      exact image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => c) (B' := fun _ => 0)
        (fun s hs => (hd' s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd' s (Ico_subset_Icc_self hs)).hasDerivWithinAt) hxK.2.2
        (fun s => hasDerivAt_const s c)
        (fun s hs hsc => hΦ _ (hdK s (Ico_subset_Icc_self hs)).2
          ⟨hxK.1.1.trans hs.1, hs.2.le.trans hdb⟩ (hQc s (Ico_subset_Icc_self hs)) hsc) ht
    exact mem_nhdsGT_iff_exists_Ioc_subset.2 ⟨d, hd, fun t ht =>
      ⟨⟨hxK.1.1.trans ht.1.le, ht.2.trans hdb⟩, hQc t (Ioc_subset_Icc_self ht),
        hΦc t (Ioc_subset_Icc_self ht)⟩⟩
  exact fun t ht => (key ht).2

end ConfinedFlow
