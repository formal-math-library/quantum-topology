/-
Graphs of small functions over different holomorphic curves are different.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.VerticalCurves
import Canon.Lemmas.EmbeddedContact.IndexLimits.FamilyIndex
import Canon.Lemmas.EmbeddedContact.Nearby.SmallGraphs
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Official
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Graphs over different curves

If translates of one holomorphic curve come as near to another one as we like, then this is a
translate of the first one, or a cylinder over a closed orbit.  So graphs of small functions over
two curves that are no translates of each other are no translates of each other.

## Main results

* `EmbeddedContact.Parametrisation.IsCurve.exists_image_eq_shift`: curves near translates.
* `EmbeddedContact.exists_forall_image_eq_shift`: graphs over different curves.
-/

open Complex Filter Function Manifold3 Set Topology FarFloer.Taubes
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {u u' : Parametrisation M}

/-- **Curves near translates** of another curve are translates of it. -/
theorem Parametrisation.IsCurve.exists_image_eq_shift (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) (hu' : u'.IsCurve α J)
    (h0 : ¬ IsOrbitCylinder α u) {F : Type*} [NormedAddCommGroup F] {ι : M → F}
    (hι : Continuous ι) (hι' : Injective ι) {ε c : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, ∀ z ∈ u.interior, ∃ z' ∈ u'.interior,
      |(u'.map z').1 + c n - (u.map z).1| ≤ ε n ∧ ‖ι (u'.map z').2 - ι (u.map z).2‖ ≤ ε n) :
    ∃ s, u.image = (u'.shift s).image := by
  have := hu'.1
  have := hu'.2.1
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  -- points of `u'` that tend to a given point of `u`
  have h1 (z) (hz : z ∈ u.interior) : ∃ z' : ℕ → u'.Domain, (∀ n, z' n ∈ u'.interior) ∧
      Tendsto (fun n => (u'.map (z' n)).1 + c n) U (𝓝 (u.map z).1) ∧
      Tendsto (fun n => (u'.map (z' n)).2) U (𝓝 (u.map z).2) := by
    choose z' hz' h1 h2 using fun n => h n z hz
    refine ⟨z', hz', ?_, (hι.isClosedEmbedding hι').isInducing.tendsto_nhds_iff.2 ?_⟩
    · exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) h1
        (hε.mono_left hU))
    · exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) h2
        (hε.mono_left hU))
  obtain ⟨z₀, hz₀, -⟩ := hu.2.2.2.2.2.2.2
  by_cases hc : ∃ R, ∀ᶠ n in (U : Filter ℕ), |c n| ≤ R
  · obtain ⟨R, hR⟩ := hc
    obtain ⟨s, -, hs⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map c) (s := Icc (-R) R)
      (le_principal_iff.2 (hR.mono fun n => abs_le.1))
    refine ⟨s, hu.image_eq_of_eventually hα hJ (hu'.shift s) hz₀ ?_⟩
    filter_upwards [hu.isOpen_interior.eventually_mem hz₀] with z hz
    obtain ⟨z', hz', h2, h3⟩ := h1 z hz
    have h4 := ((isStableStructure_of_isContactForm hα hJ).isTamedCurve_iff.2 hu').isClosed_image hα
    have h5 := h4.mem_of_tendsto ((h2.sub hs).prodMk_nhds h3) (.of_forall fun n =>
      ⟨z' n, hz' n, by simp⟩)
    rw [image_shift]
    exact ⟨_, h5, by simp⟩
  · have hc' (R : ℝ) : ∀ᶠ n in (U : Filter ℕ), R < |c n| := by
      simpa using Ultrafilter.eventually_not.2 fun h => hc ⟨R, h⟩
    choose! σ C k hk using hu'.2.2.2.2.2.2.1
    -- the curve `u` lies over the orbits at the ends of `u'`
    have h2 (z) (hz : z ∈ u.interior) : ∃ p ∈ u'.punctures, (u.map z).2 ∈ C p := by
      obtain ⟨z', hz', h2, h3⟩ := h1 z hz
      have h4 : Tendsto z' U (𝓝 (U.map z').lim) := (U.map z').le_nhds_lim
      set p := (U.map z').lim
      have h5 (R : ℝ) : ∀ᶠ n in (U : Filter ℕ), R < |(u'.map (z' n)).1| := by
        filter_upwards [hc' (R + |(u.map z).1| + 1), h2.abs.eventually_lt_const (lt_add_one _)]
          with n h5 h6
        have h7 := abs_sub_abs_le_abs_sub (c n) ((u'.map (z' n)).1 + c n)
        rw [sub_add_cancel_right, abs_neg] at h7
        linarith
      have hp : p ∈ u'.punctures := by
        by_contra hp
        have h6 := ((continuous_fst.tendsto _).comp ((hu'.continuousAt hp).tendsto.comp h4)).abs
        obtain ⟨n, h7, h8⟩ := ((h5 _).and (h6.eventually_lt_const (lt_add_one _))).exists
        exact absurd h7 h8.not_gt
      refine ⟨p, hp, ?_⟩
      have h6 : Tendsto z' U (𝓝[≠] p) := tendsto_nhdsWithin_iff.2 ⟨h4, .of_forall fun n h6 =>
        hz' n (h6 ▸ hp)⟩
      by_contra h7
      rw [← (isCompact_of_mem_reebOrbits hα (hk p hp).mem_reebOrbits).isClosed.closure_eq,
        ← disjoint_nhdsSet_nhds] at h7
      obtain ⟨N, hN, N', hN', h8⟩ := Filter.disjoint_iff.1 h7
      obtain ⟨n, h9, h10⟩ := ((h6.eventually (((hk p hp).tendsToEnd hα).near hN)).and
        (h3.eventually_mem hN')).exists
      exact h8.le_bot ⟨h9 0 (by simp), h10⟩
    obtain ⟨p, hp, hpz⟩ := h2 z₀ hz₀
    have hC := (hk p hp).mem_reebOrbits
    obtain ⟨v, hv, hvi⟩ := exists_isCurve_cylinder hα hJ hC
    refine absurd ⟨C p, hC, (hu.image_eq_of_eventually hα hJ hv hz₀ ?_).trans hvi⟩ h0
    have h3 : ∀ᶠ z in 𝓝 z₀, ∀ q ∈ u'.punctures, (u.map z).2 ∈ C q → (u.map z₀).2 ∈ C q :=
      (eventually_all_finset _).2 fun q hq => by
        by_cases h3 : (u.map z₀).2 ∈ C q
        · exact .of_forall fun _ _ => h3
        · have h4 := (isCompact_of_mem_reebOrbits hα (hk q hq).mem_reebOrbits).isClosed
          filter_upwards [((continuous_snd.tendsto _).comp (hu.continuousAt hz₀)).eventually_mem
            (h4.isOpen_compl.mem_nhds h3)] with z hz hz' using absurd hz' hz
    filter_upwards [hu.isOpen_interior.eventually_mem hz₀, h3] with z hz h3
    obtain ⟨q, hq, hqz⟩ := h2 z hz
    rw [hvi, eq_of_mem_reebOrbits hα hC (hk q hq).mem_reebOrbits hpz (h3 q hq hqz)]
    exact ⟨trivial, hqz⟩

/-- **Graphs of small functions** over different curves are no translates of each other. -/
theorem exists_forall_image_eq_shift {E : TangentBundle (𝓡 3) M → M} {τ : u.Domain → ℤˣ}
    {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ} {T : u.Domain → ℂ →L[ℝ] ℂ}
    {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ} {τ' : u'.Domain → ℤˣ} {l' : u'.Domain → ℤ}
    {f' : u'.Domain → ℝ × Space} {Y' : u'.Domain → ℂ} {T' : u'.Domain → ℂ →L[ℝ] ℂ}
    {A' : u'.Domain → ℝ → ℂ →L[ℝ] ℂ} (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hu : IsFramedCurve α J u τ l f Y T A) (hu' : IsFramedCurve α J u' τ' l' f' Y' T' A')
    (h0 : ¬ IsOrbitCylinder α u) : ∃ r > 0, ∀ (g : u.Domain → ℂ) (g' : u'.Domain → ℂ) (c : ℝ),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g u.interior → (∀ z ∈ u.interior, jetSize Y g z ≤ r) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g' u'.interior → (∀ z ∈ u'.interior, jetSize Y' g' z ≤ r) →
      (moved E u (frameSection α J u f g ())).image ⊆
        ((moved E u' (frameSection α J u' f' g' ())).shift c).image →
        ∃ s, u.image = (u'.shift s).image := by
  obtain ⟨N, ι, hι, hι', hι''⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  by_contra! hc
  choose ρ hρ h1 using fun n : ℕ => exists_forall_isNear_moved hα hn hJ hE hu hι hι''
    (δ := 1 / (n + 1 : ℝ)) Nat.one_div_pos_of_nat
  choose ρ' hρ' h2 using fun n : ℕ => exists_forall_isNear_moved hα hn hJ hE hu' hι hι''
    (δ := 1 / (n + 1 : ℝ)) Nat.one_div_pos_of_nat
  choose g g' c hg hgr hg' hgr' hgc hs using fun n => hc (min (ρ n) (ρ' n))
    (lt_min (hρ n) (hρ' n))
  obtain ⟨s, hs'⟩ := hu.isCurve.exists_image_eq_shift hα hJ hu'.isCurve h0 hι.continuous
    hι'.injective (ε := fun n => 2 * (1 / (n + 1 : ℝ))) (c := c)
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)) fun n z hz => by
      obtain ⟨z', hz', h3⟩ := hgc n (mem_image_of_mem _ hz)
      have h4 := (h1 n (g n) (hg n) fun z hz =>
        (hgr n z hz).trans (min_le_left _ _)).norm_sub_le z hz
      have h5 := (h2 n (g' n) (hg' n) fun z hz =>
        (hgr' n z hz).trans (min_le_right _ _)).norm_sub_le z' hz'
      rw [← h3, norm_prod_le_iff] at h4
      rw [norm_prod_le_iff, norm_sub_rev (ι _)] at h5
      refine ⟨z', hz', ?_, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        ((add_le_add h5.2 h4.2).trans_eq (two_mul _).symm)⟩
      have h6 : |_ + c n - (u.map z).1| ≤ _ := h4.1
      have h7 := abs_le.1 h5.1
      have h8 := abs_le.1 h6
      exact abs_le.2 ⟨by linarith, by linarith⟩
  exact hs 0 s hs'

end EmbeddedContact
