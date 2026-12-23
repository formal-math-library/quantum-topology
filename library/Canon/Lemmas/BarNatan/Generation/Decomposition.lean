/-
Cobordisms that are zero sets of functions are composed of elementary ones.
-/
import Canon.Lemmas.BarNatan.Generation.CriticalPoints
import Canon.Lemmas.BarNatan.Generation.RegularSlab

/-!
# Decomposition into elementary cobordisms

The zero set of a function is isotopic to one on which the height has finitely many non-degenerate
critical points.  The highest one may be moved up and put into normal form, so that it lies in a
slab that is a saddle, a birth or a death.  There are no critical points above this slab, and fewer
of them below it.

## Main results

* `BarNatan.DiskCob3.IsDefining.multiplicativeClosure_elementary`: the decomposition.
-/

open Set Metric Topology Filter CategoryTheory
open scoped ContDiff

noncomputable section

namespace BarNatan.DiskCob3

variable {B : Set ℂ} {r ε : ℝ} {F G : ℂ × ℝ → ℝ} {S S' : DiskCob3 B} {C : Set (ℂ × ℝ)}

/-- An isotopic zero set has the same ends. -/
theorem IsDefining.isCobordism_of_isotopic (hG : IsDefining B r ε G) (hC : IsCobordism S S' C)
    (h : Isotopic C (zeroSurface G)) : IsCobordism S S' (zeroSurface G) := by
  obtain ⟨e, he, hCG⟩ := isotopic_iff.1 h
  have key : ∀ z t, ‖z‖ ≤ 1 → t ∈ Icc (0 : ℝ) 1 → (z, t) ∉ openCylinder →
      (G (z, t) = 0 ↔ (z, t) ∈ C) := fun z t hz ht hp => by
    rw [← e.injective.mem_set_image, hCG, he _ hp]
    exact (and_iff_right (EmbeddedCob3.mem_solidCylinder.2 ⟨hz, ht⟩)).symm
  obtain ⟨δ, hδ, h1⟩ := hC.exists_top
  obtain ⟨δ', hδ', h2⟩ := hC.exists_bottom
  refine hG.isCobordism (fun z hz => ?_) fun z hz => ?_
  · rw [← h1 z 1 (by linarith) le_rfl]
    exact key z 1 hz ⟨zero_le_one, le_rfl⟩ fun h => (mem_openCylinder.1 h).2.2.ne rfl
  · rw [← h2 z 0 le_rfl hδ']
    exact key z 0 hz ⟨le_rfl, zero_le_one⟩ fun h => (mem_openCylinder.1 h).2.1.ne rfl

/-- A cobordism determines its ends. -/
theorem IsCobordism.ends_eq {T T' : DiskCob3 B} (h : IsCobordism S S' C) (h' : IsCobordism T T' C) :
    S = T ∧ S' = T' := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_top
  obtain ⟨δ', hδ', h2⟩ := h'.exists_top
  obtain ⟨κ, hκ, h3⟩ := h.exists_bottom
  obtain ⟨κ', hκ', h4⟩ := h'.exists_bottom
  exact ⟨Subtype.ext (ext fun z =>
    (h1 z 1 (by linarith) le_rfl).symm.trans (h2 z 1 (by linarith) le_rfl)),
    Subtype.ext (ext fun z => (h3 z 0 le_rfl hκ).symm.trans (h4 z 0 le_rfl hκ'))⟩

namespace IsDefining

/-- A cobordism that is a zero set is a slab of its function. -/
theorem closure_homMk (hF : IsDefining B r ε F) (hC : IsCobordism S S' (zeroSurface F))
    (h : (elementary B).multiplicativeClosure
      (hF.slab hF.isRegularLevel_zero hF.isRegularLevel_one zero_lt_one)) :
    (elementary B).multiplicativeClosure (homMk _ hC) := by
  obtain ⟨rfl, rfl⟩ := hC.ends_eq hF.isCobordism_self
  rwa [hF.homMk_eq_slab]

/-- A cobordism that is a zero set and has non-degenerate critical points is composed of elementary
ones. -/
theorem closure_homMk_of_isMorse (n : ℕ) : ∀ {F : ℂ × ℝ → ℝ} {r ε : ℝ}, IsDefining B r ε F →
    IsMorse F → (criticalSet F).encard ≤ n → ∀ {S S' : DiskCob3 B}
    (hC : IsCobordism S S' (zeroSurface F)), (elementary B).multiplicativeClosure (homMk _ hC) := by
  induction n with
  | zero =>
    intro F r ε hF _ hn S S' hC
    have h0 : criticalSet F = ∅ := by simpa using hn
    exact hF.closure_homMk hC (hF.slab_mem_of_regular _ _ _ fun t _ z hz hz' =>
      (h0.le (⟨hz, hz'⟩ : (z, t) ∈ criticalSet F)).elim)
  | succ n ih =>
    intro F r ε hF hM hn S S' hC
    rcases (criticalSet F).eq_empty_or_nonempty with h0 | hne
    · exact ih hF hM (by simp [h0]) hC
    obtain ⟨⟨z₀, t₀⟩, hp₀, hmax⟩ :=
      Set.exists_max_image _ Prod.snd (hF.finite_criticalSet hM) hne
    rw [← Set.encard_sdiff_singleton_add_one hp₀] at hn
    have hcard : (criticalSet F \ {(z₀, t₀)}).encard ≤ n := by simpa using hn
    obtain ⟨G, K, q, c, t₁, hG, hG0, hK, hKU, hGK, hGreg, ht₁, hp₀K, hp₁K, hq, hc, hnear, hcrit⟩ :=
      exists_normalForm hF.contDiff hF.regular hp₀.1 hp₀.2 (hM _ hp₀)
        (isOpen_openCylinder.sdiff ((hF.finite_criticalSet hM).sdiff (t := {(z₀, t₀)})).isClosed)
        ⟨hF.criticalSet_subset_openCylinder hp₀, fun h => h.2 rfl⟩
    have hKO : K ⊆ openCylinder := hKU.trans sdiff_subset
    have hG1 : ContDiff ℝ ∞ (G 1) := hG.comp (contDiff_prodMk_right 1)
    obtain ⟨r₁, ε₁, hF₁⟩ := hF.of_eq hG1 (hGreg 1 ⟨zero_le_one, le_rfl⟩) hK hKO (hGK 1)
    have i1 : Isotopic (zeroSurface F) (zeroSurface (G 1)) := hG0 ▸
      isotopic_zeroSurface hG hK hKO (fun s _ p hp => by rw [hGK s p hp, hGK 0 p hp]) hGreg
    have hoff : ∀ p ∉ K, G 1 =ᶠ[𝓝 p] F := fun p hp => by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp] with x hx using hGK 1 x hx
    -- the other critical points are those of `F`, and they are lower
    have hcrit₁ : ∀ z t, (z, t) ∈ criticalSet (G 1) → t ≠ t₁ →
        (z, t) ∈ criticalSet F \ {(z₀, t₀)} ∧ (z, t) ∉ K := fun z t h ht => by
      have hK' : (z, t) ∉ K := fun h' => ht (hcrit z t h' h.1 h.2).2
      exact ⟨⟨(mem_criticalSet_congr (hoff _ hK')).1 h, fun h' => hK' (h' ▸ hp₀K)⟩, hK'⟩
    have hlow : ∀ z t, (z, t) ∈ criticalSet (G 1) → t ≠ t₁ → t ≤ t₀ := fun z t h ht =>
      hmax _ (hcrit₁ z t h ht).1.1
    have hlevel : ∀ z, (z, t₁) ∈ criticalSet (G 1) → z = z₀ := fun z h => by
      by_cases hK' : (z, t₁) ∈ K
      · exact (hcrit z t₁ hK' h.1 h.2).1
      · exact absurd (hmax _ ((mem_criticalSet_congr (hoff _ hK')).1 h)) ht₁.not_ge
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
    have hN : IsNormalAt (G 1) q c z₀ t₁ δ (min δ (t₁ - t₀)) :=
      { isQuadratic := by
          rcases hq with ⟨μ, hμ, rfl⟩ | ⟨ν, hν, rfl⟩
          exacts [isQuadratic_re hμ, isQuadratic_norm hν]
        ne_zero := hc
        eq := fun z t hz ht => hball (z, t) (by
          rw [← ball_prod_same]
          exact ⟨mem_ball_iff_norm.2 hz, mem_ball_iff_norm.2 (ht.trans_le (min_le_left _ _))⟩)
        fderiv_ne_zero := fun z t ht hz h0 h => by
          by_cases h' : t = t₁
          · subst h'
            exact hz (hlevel z ⟨h0, h⟩)
          · have := hlow z t ⟨h0, h⟩ h'
            have := (abs_lt.1 (ht.trans_le (min_le_right _ _))).1
            linarith }
    obtain ⟨hz₀, h₁, h₁'⟩ := mem_openCylinder.1 (hKO hp₁K)
    obtain ⟨H, e, κ, he, heκ, heκ', heκ'', hH, i2, hHG, hHreg, hmid⟩ :=
      hN.exists_elementary_slab hF₁ hδ (lt_min hδ (sub_pos.2 ht₁)) hz₀ h₁ h₁' hq (sub_pos.2 ht₁)
    have ha : IsRegularLevel H (t₁ - e) := hHreg _ (by rw [abs_lt]; constructor <;> linarith)
      (by linarith)
    have hb : IsRegularLevel H (t₁ + e) := hHreg _ (by rw [abs_lt]; constructor <;> linarith)
      (by linarith)
    have hHG' : ∀ z t, (z, t) ∈ criticalSet H → t ≠ t₁ →
        ((fun w => H (w, t)) = fun w => G 1 (w, t)) ∧ (z, t) ∈ criticalSet (G 1) := by
      intro z t h ht
      have h' : 2 * e ≤ |t - t₁| := not_lt.1 fun h' => hHreg t h' ht z h.1 h.2
      have e' : (fun w => H (w, t)) = fun w => G 1 (w, t) := funext fun w => hHG w t h'
      refine ⟨e', (congrFun e' z).symm.trans h.1, ?_⟩
      have := h.2
      rwa [e'] at this
    have h0a : 0 < t₁ - e := by linarith [hH.pos]
    have hab : t₁ - e < t₁ + e := by linarith
    have hb1 : t₁ + e < 1 := by linarith [hH.pos]
    rw [(homMk_eq_homMk (hC' := hH.isCobordism_of_isotopic hC (i1.trans i2))).2 (i1.trans i2)]
    refine hH.closure_homMk _ ?_
    rw [← hH.slab_comp_slab hH.isRegularLevel_zero ha hH.isRegularLevel_one h0a (hab.trans hb1),
      ← hH.slab_comp_slab ha hb hH.isRegularLevel_one hab hb1]
    -- the critical points below the slab
    have hdown : ∀ z t, (z, t) ∈ criticalSet (fun p => H (p.1, ramp 0 (t₁ - e) p.2)) →
        ((fun w => H (w, ramp 0 (t₁ - e) t)) = fun w => G 1 (w, ramp 0 (t₁ - e) t)) ∧
          (z, ramp 0 (t₁ - e) t) ∈ criticalSet F \ {(z₀, t₀)} ∧ (z, ramp 0 (t₁ - e) t) ∉ K := by
      intro z t hp
      have hle : ramp 0 (t₁ - e) t ≠ t₁ := by
        have := mul_le_of_le_one_left h0a.le (Real.smoothTransition.le_one (3 * t - 1))
        rw [ramp, sub_zero, zero_add]
        linarith
      obtain ⟨h1, h2⟩ := hHG' z _ hp hle
      exact ⟨h1, hcrit₁ _ _ h2 hle⟩
    refine MorphismProperty.comp_mem _ _ _ (MorphismProperty.comp_mem _ _ _
      (hH.slab_mem_of_regular hb _ hb1 fun t ht z hz hz' => ?_) (.of _ (hmid ha hb hab)))
      (ih (hH.isDefining_ramp hH.isRegularLevel_zero ha h0a) (fun ⟨z, t⟩ hp => ?_)
        (le_trans (encard_le_encard_of_injOn (f := fun p => (p.1, ramp 0 (t₁ - e) p.2))
          (fun p hp => (hdown p.1 p.2 hp).2.1) ?_) hcard) _)
    · obtain ⟨-, h⟩ := hHG' z t ⟨hz, hz'⟩ (by linarith [ht.1])
      linarith [hlow z t h (by linarith [ht.1]), ht.1]
    · obtain ⟨h1, h2, h3⟩ := hdown z t hp
      have h4 : (fun w => fderiv ℝ (fun u => H (u, ramp 0 (t₁ - e) t)) w) =ᶠ[𝓝 z]
          fun w => fderiv ℝ (fun u => F (u, ramp 0 (t₁ - e) t)) w := by
        rw [h1]
        exact EventuallyEq.fderiv ((Continuous.prodMk_left _).continuousAt.eventually (hoff _ h3))
      change ∀ v, v ≠ 0 → fderiv ℝ (fun w => fderiv ℝ (fun u => H (u, ramp 0 (t₁ - e) t)) w) z v ≠ 0
      rw [h4.fderiv_eq]
      exact hM _ h2.1
    · rintro ⟨z, t⟩ hp ⟨z', t'⟩ hp' h
      obtain ⟨rfl, h⟩ := Prod.mk.inj h
      have hmem : ∀ s, (z, s) ∈ criticalSet (fun p => H (p.1, ramp 0 (t₁ - e) p.2)) →
          s ∈ Icc (1 / 3 : ℝ) (2 / 3) := fun s hs => by
        have hs' : (z, ramp 0 (t₁ - e) s) ∈ criticalSet H := hs
        refine ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
        · rw [ramp_of_le h.le] at hs'
          exact hH.isRegularLevel_zero z hs'.1 hs'.2
        · rw [ramp_of_ge h.le] at hs'
          exact ha z hs'.1 hs'.2
      refine Prod.ext rfl ((strictMonoOn_of_deriv_pos (convex_Icc (1 / 3 : ℝ) (2 / 3))
        (contDiff_ramp 0 (t₁ - e)).continuous.continuousOn fun s hs => ?_).injOn (hmem t hp)
          (hmem t' hp') h)
      rw [interior_Icc] at hs
      exact deriv_ramp_pos h0a hs.1 hs.2

/-- **A cobordism that is a zero set** is composed of elementary cobordisms. -/
theorem multiplicativeClosure_elementary (hF : IsDefining B r ε F)
    (hC : IsCobordism S S' (zeroSurface F)) :
    (elementary B).multiplicativeClosure (homMk _ hC) := by
  obtain ⟨G, r', ε', hG, hi, hM⟩ := hF.exists_isMorse
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hG.finite_criticalSet hM).encard_lt_top.ne
  rw [(homMk_eq_homMk (hC' := hG.isCobordism_of_isotopic hC hi)).2 hi]
  exact hG.closure_homMk_of_isMorse n hM hn.ge _

end IsDefining

end BarNatan.DiskCob3
