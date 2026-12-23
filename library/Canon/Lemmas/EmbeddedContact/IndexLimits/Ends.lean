/-
Intersections of a surface in the symplectisation with a far end of another one.
-/
import Canon.Lemmas.EmbeddedContact.Index.DiscLog
import Canon.Lemmas.EmbeddedContact.IndexLimits.CylinderEnds
import Canon.Lemmas.Manifold.ShortPath
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Intersections with a far end

Move a surface far up, or down, until a given compact part of another surface sees only an end of
it.  This end can be replaced by a cover of the cylinder over its orbit.

## Main results

* `EmbeddedContact.eventually_mem_of_raise`: common points lie near the puncture.
* `EmbeddedContact.eventually_hasIntersectionNumber_raise`: homotopies of far ends.
* `EmbeddedContact.Parametrisation.IsEnd.eventually_hasIntersectionNumber`: an end at the `k`-fold
  cover of an orbit meets a surface `k` times as often as the cylinder over the orbit.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M D D' : Type*} [TopologicalSpace M] [TopologicalSpace D] [TopologicalSpace D']
  {g : D → ℝ × M} {F : ℝ → D' → ℝ × M} {U K : Set D} {V V' : Set D'} {N : Set M} {p : D'} {σ : ℤˣ}

/-- A common point with a surface that has been moved far down an end lies near the puncture. -/
theorem eventually_mem_of_raise [CompactSpace D'] (hK : IsCompact K) (hgK : ContinuousOn g K)
    (hgN : ∀ z ∈ U, (g z).2 ∈ N → z ∈ K) (hV' : V' ∈ 𝓝 p)
    (hF : ContinuousOn (fun q : ℝ × D' => F q.1 q.2) (Icc 0 1 ×ˢ (closure V \ {p})))
    (hFN : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ V \ {p}, (F t w).2 ∈ N) : ∀ᶠ c : ℝ in atTop,
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ U, ∀ w ∈ V \ {p},
        g z = raise (-((σ : ℤ) * c)) (F t w) → z ∈ K ∧ w ∈ V' := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hgK.fst
  have hL : IsCompact (Icc (0 : ℝ) 1 ×ˢ (closure V \ interior V')) :=
    isCompact_Icc.prod (isClosed_closure.isCompact.diff isOpen_interior)
  obtain ⟨H, hH⟩ := hL.exists_bound_of_continuousOn (hF.fst.mono (prod_mono_right
    (sdiff_subset_sdiff_right (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hV')))))
  filter_upwards [eventually_gt_atTop (R + H)] with c hc t ht z hz w hw he
  have h1 : (g z).2 = (F t w).2 := (congrArg Prod.snd he).trans rfl
  have hzK := hgN z hz (h1 ▸ hFN t ht w hw)
  refine ⟨hzK, by_contra fun hw' => hc.not_ge ?_⟩
  have h2 := hR z hzK
  have h3 := hH (t, w) ⟨ht, subset_closure hw.1, fun h => hw' (interior_subset h)⟩
  have h4 : (g z).1 = (F t w).1 + -((σ : ℤ) * c) := (congrArg Prod.fst he).trans rfl
  have h5 : |((σ : ℤ) * c : ℝ)| ≤ R + H := by
    rw [show ((σ : ℤ) * c : ℝ) = (F t w).1 - (g z).1 by rw [h4]; ring]
    exact (abs_sub _ _).trans (by rw [add_comm]; exact add_le_add h2 h3)
  refine (le_abs_self c).trans ?_
  rwa [abs_mul, show |((σ : ℤ) : ℝ)| = 1 by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp, one_mul] at h5

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {o : Manifold.Orientation (𝓡 3) M}
  [ChartedSpace ℂ D] [T2Space D] [IsManifold 𝓘(ℂ) ω D]

/-- **Homotopies of a far end**: if surfaces near a puncture are moved far down the end there, then
homotopic ones have the same intersection number with a given surface. -/
theorem eventually_hasIntersectionNumber_raise [ChartedSpace ℂ D'] [T2Space D'] [CompactSpace D']
    [IsManifold 𝓘(ℂ) ω D'] (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hg : ContinuousOn g U) (hgN : ∀ z ∈ U, (g z).2 ∈ N → z ∈ K) (hV : IsOpen V) (hpV : p ∈ V)
    (hF : ContinuousOn (fun q : ℝ × D' => F q.1 q.2) (Icc 0 1 ×ˢ (closure V \ {p})))
    (hFN : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ V \ {p}, (F t w).2 ∈ N)
    (hFp : ∀ R : ℝ, ∀ᶠ w in 𝓝[≠] p, ∀ t ∈ Icc (0 : ℝ) 1, R < (σ : ℤ) * (F t w).1) :
    ∀ᶠ c : ℝ in atTop, ∀ n, HasIntersectionNumber α (U ×ˢ (V \ {p})) g
      (fun w => raise (-((σ : ℤ) * c)) (F 0 w)) n → HasIntersectionNumber α (U ×ˢ (V \ {p})) g
        (fun w => raise (-((σ : ℤ) * c)) (F 1 w)) n := by
  obtain ⟨V', hV', hpV', hVV'⟩ := exists_compact_subset hV hpV
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (hg.mono hKU).fst
  filter_upwards [eventually_mem_of_raise (σ := σ) hK (hg.mono hKU) hgN
    (mem_interior_iff_mem_nhds.1 hpV') hF hFN] with c hc n hn
  let S : Set D' := {w | w ≠ p → ∀ t ∈ Icc (0 : ℝ) 1, R + c < (σ : ℤ) * (F t w).1}
  have hS : S ∈ 𝓝 p := eventually_nhdsWithin_iff.1 (hFp (R + c))
  have hVS : V' \ interior S ⊆ V \ {p} := fun w hw => ⟨hVV' hw.1, fun h => hw.2
    (mem_interior_iff_mem_nhds.2 (h ▸ hS))⟩
  have hFc : ContinuousOn (fun q : ℝ × D' => F q.1 q.2) (Icc 0 1 ×ˢ (V \ {p})) :=
    hF.mono (prod_mono_right (sdiff_subset_sdiff_left subset_closure))
  have hFr : ContinuousOn (fun q : ℝ × D' => raise (-((σ : ℤ) * c)) (F q.1 q.2))
      (Icc 0 1 ×ˢ (V \ {p})) := (hFc.fst.add continuousOn_const).prodMk hFc.snd
  refine hn.of_homotopy (G := fun _ => g) (H := fun t w => raise (-((σ : ℤ) * c)) (F t w))
    (hU.prod (hV.sdiff isClosed_singleton)) subset_rfl
    (hg.comp continuousOn_snd fun q hq => hq.2) hFr ?_
  have h1 := isCompact_setOf_eq_of_subset (S := Icc (0 : ℝ) 1 ×ˢ U ×ˢ (V \ {p}))
    (f := fun q : ℝ × D × D' => g q.2.1) (g := fun q => raise (-((σ : ℤ) * c)) (F q.1 q.2.2))
    (isCompact_Icc.prod (hK.prod (hV'.diff isOpen_interior))) (prod_mono_right (prod_mono hKU hVS))
    (hg.comp (by fun_prop) fun q hq => hKU hq.2.1)
    (hFr.comp (f := fun q : ℝ × D × D' => (q.1, q.2.2)) (by fun_prop) fun q hq =>
      ⟨hq.1, hVS hq.2.2⟩) fun q hq he => ?_
  · convert h1 using 1
    exact ext fun q => and_assoc.symm
  · obtain ⟨h2, h3⟩ := hc q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2 he
    refine ⟨hq.1, h2, h3, fun h4 => ?_⟩
    have h5 := interior_subset h4 hq.2.2.2 q.1 hq.1
    have h6 : (g q.2.1).1 = (F q.1 q.2.2).1 + -((σ : ℤ) * c) := (congrArg Prod.fst he).trans rfl
    have h7 := hR _ h2
    rw [h6, Real.norm_eq_abs, abs_le] at h7
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h5 h7 <;> linarith

variable [CompactSpace M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {v : Parametrisation M} {γ : ℝ → M} {T : ℝ} {k : ℕ}
  {Q : M → M} {n : ℤ}

/-- **A surface meets a far end like a cover of a cylinder**: if an end of `v` at the `k`-fold cover
of an orbit is moved far down, then it meets a given surface `k` times as often as the cylinder over
the orbit does. -/
theorem Parametrisation.IsEnd.eventually_hasIntersectionNumber (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hU : IsOpen U)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : IsFramedSurface α ψ v) {p : v.Domain} (hγ : IsReebOrbit α γ T)
    (h : v.IsEnd α p σ (range γ) k)
    (hQ : ContMDiff (𝓡 3) (𝓡 3) ∞ Q) (hN : N ∈ 𝓝ˢ (Q '' range γ))
    (hgN : ∀ z ∈ U, (g z).2 ∈ N → z ∈ K) {V : Set v.Domain} (hV : IsOpen V) (hpV : p ∈ V)
    (hVi : closure V \ {p} ⊆ v.interior) (hVN : ∀ w ∈ V \ {p}, Q (v.map w).2 ∈ N)
    (hn : HasIntersectionNumber α (U ×ˢ (orbitCylinder γ T).interior) g
      ((orbitCylinder γ T).moved Q) n) :
    ∀ᶠ c : ℝ in atTop, HasIntersectionNumber α (U ×ˢ (V \ {p})) g
      (fun w => raise (-((σ : ℤ) * c)) (v.moved Q w)) (k * n) := by
  obtain ⟨hv1, hv2, hv3, hvs, -⟩ := hv
  obtain ⟨W, S, hW, hdW, hS, hS0, hS1, hSd⟩ := Manifold.exists_shortPath (n := 3) (M := M)
  obtain ⟨b, hb, hbW⟩ := h.exists_eventually_mem hα hγ
  have hγc : Continuous γ := (contMDiff_trajectory hα hγ.2.1).continuous
  let χ (w : v.Domain) : ℂ := b * (chartAt ℂ p w - chartAt ℂ p p) ^ (-((σ : ℤ) * k))
  let f (w : v.Domain) : ℝ × M := (orbitCylinder γ T).map (χ w : OnePoint ℂ)
  -- short paths stay near the moved orbit
  let W' : Set (M × M) := W ∩ {q | q.2 ∈ range γ → ∀ t ∈ Icc (0 : ℝ) 1, Q (S t q) ∈ N}
  have hW' : W' ∈ 𝓝ˢ (diagonal M) := by
    refine mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨x, y⟩ (rfl : x = y)
    refine inter_mem (hW.mem_nhds (hdW rfl)) ?_
    by_cases hx : x ∈ range γ
    · have h1 := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (x, x))
        (K := Icc (0 : ℝ) 1) (P := fun q t => Q (S t q) ∈ N) fun t _ => ?_
      · exact h1.mono fun q hq _ => hq
      · have h2 : ContinuousAt (fun q : ℝ × M × M => S q.1 q.2) (t, x, x) :=
          hS.continuousAt ((isOpen_univ.prod hW).mem_nhds ⟨mem_univ t, hdW rfl⟩)
        have h3 : ContinuousAt (fun z : (M × M) × ℝ => Q (S z.2 z.1)) ((x, x), t) :=
          hQ.continuous.continuousAt.comp
            (h2.comp_of_eq (f := Prod.swap) continuous_swap.continuousAt rfl)
        refine h3.preimage_mem_nhds ?_
        rw [hSd]
        exact mem_nhdsSet_iff_forall.1 hN _ (mem_image_of_mem Q hx)
    · have h1 := (isCompact_of_mem_reebOrbits hα ⟨γ, T, hγ, rfl⟩).isClosed.isOpen_compl
      filter_upwards [(h1.preimage continuous_snd).mem_nhds hx] with q hq h
      exact absurd h hq
  have hP : ∀ᶠ w in 𝓝[≠] p, w ∈ V ∧ ((v.map w).2, (f w).2) ∈ W' := by
    filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hpV), hbW _ hW'] with w h1 h2 using ⟨h1, h2⟩
  obtain ⟨R, ⟨hφ, hcl, hnear⟩, hR⟩ := (((eventually_isPuncturedDisc p).and
    ((eventually_isClosed_disc p).and (tendsto_two_mul.eventually
      (eventually_forall_puncturedDisc hP)))).and self_mem_nhdsWithin).exists
  have hR0 : 0 < R := hR
  -- the disc
  let V' : Set v.Domain := insert p (puncturedDisc p R)
  have hpR : p ∉ puncturedDisc p R := fun h => h.2.1 rfl
  have hV'p : V' \ {p} = puncturedDisc p R := insert_sdiff_self_of_notMem hpR
  have hV'n : V' ∈ 𝓝 p := insert_mem_nhds_iff.2 (eventually_mem_puncturedDisc p hR0)
  have hV' : IsOpen V' := isOpen_iff_mem_nhds.2 <| by
    rintro w (rfl | hw)
    exacts [hV'n, mem_of_superset (hφ.isOpen.mem_nhds hw) (subset_insert _ _)]
  have hclo : closure V' \ {p} ⊆ puncturedDisc p (2 * R) := by
    have h1 : closure V' ⊆
        {z | z ∈ (chartAt ℂ p).source ∧ ‖chartAt ℂ p z - chartAt ℂ p p‖ ≤ R} := by
      refine closure_minimal ?_ hcl
      rintro w (rfl | hw)
      exacts [⟨mem_chart_source ℂ w, by simpa using hR0.le⟩, ⟨hw.1, hw.2.2.le⟩]
    exact fun w hw => ⟨(h1 hw.1).1, hw.2, (h1 hw.1).2.trans_lt
        (lt_mul_of_one_lt_left hR one_lt_two)⟩
  have hVV {w : v.Domain} (hw : w ∈ puncturedDisc p (2 * R)) : w ∈ v.interior :=
    hVi ⟨subset_closure (hnear w hw).1, hw.2.1⟩
  have hχ0 {w : v.Domain} (hw : w ∈ puncturedDisc p (2 * R)) : chartAt ℂ p w - chartAt ℂ p p ≠ 0 :=
    sub_ne_zero.2 fun h => hw.2.1 ((chartAt ℂ p).injOn hw.1 (mem_chart_source ℂ p) h)
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by simp [hb])
  have hfc : ContinuousOn f (puncturedDisc p (2 * R)) := fun w hw => by
    have h1 : ContinuousWithinAt χ (puncturedDisc p (2 * R)) w :=
      (((chartAt ℂ p).continuousAt hw.1).continuousWithinAt.sub continuousWithinAt_const).zpow₀ _
        (.inl (hχ0 hw)) |>.const_mul b
    have h2 : ContinuousWithinAt (fun w => (χ w : OnePoint ℂ)) (puncturedDisc p (2 * R)) w :=
      (OnePoint.continuous_coe.continuousAt (x := χ w)).comp_continuousWithinAt h1
    exact (contMDiffAt_orbitCylinder hγ.1 hγ.2.2.1 (contMDiff_trajectory hα hγ.2.1)
      (mul_ne_zero hb0 (zpow_ne_zero _ (hχ0 hw)))).continuousAt.comp_continuousWithinAt
        (f := fun w => (χ w : OnePoint ℂ)) h2
  have hvc : ContinuousOn v.map (puncturedDisc p (2 * R)) :=
    hvs.continuousOn.mono fun w hw => hVV hw
  have hfh (R' : ℝ) : ∀ᶠ w in 𝓝[≠] p, R' < (σ : ℤ) * (f w).1 := by
    have hk : (0 : ℝ) < k := Nat.cast_pos.2 h.1
    have hT : 0 < k * (T / (2 * Real.pi)) := mul_pos hk (div_pos hγ.1 Real.two_pi_pos)
    filter_upwards [eventually_mem_puncturedDisc p (Real.exp_pos (-(R' /
      (k * (T / (2 * Real.pi)))))), eventually_mem_puncturedDisc p
          (mul_pos zero_lt_two hR : 0 < 2 * R)]
      with w hw hw'
    have h1 := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 (hχ0 hw'))).2 hw.2.2
    have h2 : (f w).1 = T / (2 * Real.pi) * (-((σ : ℤ) * k : ℤ) * Real.log
        ‖chartAt ℂ p w - chartAt ℂ p p‖) := by
      change T / (2 * Real.pi) * Real.log ‖χ w‖ = _
      rw [norm_mul, hb, one_mul, norm_zpow, Real.log_zpow, Int.cast_neg]
    have h3 : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have h4 := mul_lt_mul_of_pos_left h1 hT
    rw [mul_neg, mul_div_cancel₀ _ hT.ne'] at h4
    rw [h2]
    push_cast
    linear_combination h4 + (k * (T / (2 * Real.pi)) * Real.log
      ‖chartAt ℂ p w - chartAt ℂ p p‖) * h3
  let F (t : ℝ) (w : v.Domain) : ℝ × M :=
    ((1 - t) * (f w).1 + t * (v.map w).1, Q (S (1 - t) ((v.map w).2, (f w).2)))
  have hFc : ContinuousOn (fun q : ℝ × v.Domain => F q.1 q.2) (Icc 0 1 ×ˢ (closure V' \ {p})) := by
    have h1 := hfc.comp (f := fun q : ℝ × v.Domain => q.2) (s := Icc 0 1 ×ˢ (closure V' \ {p}))
      continuousOn_snd fun q hq => hclo hq.2
    have h2 := hvc.comp (f := fun q : ℝ × v.Domain => q.2) (s := Icc 0 1 ×ˢ (closure V' \ {p}))
      continuousOn_snd fun q hq => hclo hq.2
    exact (((continuousOn_const.sub continuousOn_fst).mul h1.fst).add
      (continuousOn_fst.mul h2.fst)).prodMk (hQ.continuous.comp_continuousOn (hS.comp
        ((continuousOn_const.sub continuousOn_fst).prodMk (h2.snd.prodMk h1.snd)) fun q hq =>
          ⟨mem_univ _, (hnear _ (hclo hq.2)).2.1⟩))
  have hFN (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (w : v.Domain) (hw : w ∈ V' \ {p}) :
      (F t w).2 ∈ N :=
    (hnear w (hclo ⟨subset_closure hw.1, hw.2⟩)).2.2 (mem_range_self _) (1 - t)
      ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have hFp (R' : ℝ) : ∀ᶠ w in 𝓝[≠] p, ∀ t ∈ Icc (0 : ℝ) 1, R' < (σ : ℤ) * (F t w).1 := by
    filter_upwards [hfh R', eventually_nhdsWithin_iff.2 (h.eventually_height R')] with w h1 h2 t ht
    have h3 := (convex_Ioi R') h1 h2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
    rw [smul_eq_mul, smul_eq_mul, mem_Ioi] at h3
    refine h3.trans_eq ?_
    simp only [F]
    ring
  have hgc := hg.continuousOn
  filter_upwards [eventually_hasIntersectionNumber_cylinder (σ := σ) hα he hU hg hK hKU hγ hQ
      (fun z hz h => hgN z hz (subset_of_mem_nhdsSet hN h)) hn hR0 hφ h.1.ne' hb,
    eventually_hasIntersectionNumber_raise (α := α) (σ := σ) hU hK hKU hgc hgN hV'
      (mem_insert p _) hFc hFN hFp,
    eventually_mem_of_raise (σ := σ) (F := fun _ => v.moved Q) hK (hgc.mono hKU) hgN hV'n
      ((continuousOn_moved hvs.continuousOn hQ.continuous).comp continuousOn_snd fun q hq =>
        hVi hq.2) fun t _ w hw => hVN w hw] with c h1 h2 h3
  have h4 := h2 (k * n) (by
    rw [hV'p]
    refine h1.congr (fun _ _ => rfl) fun r hr => ?_
    simp only [F, sub_zero, one_mul, zero_mul, add_zero, hS1]
    rfl)
  rw [hV'p] at h4
  refine (h4.congr (f' := fun w => raise (-((σ : ℤ) * c)) (v.moved Q w)) (fun _ _ => rfl)
    fun r hr => ?_).mono (prod_mono_right fun w hw => ⟨(hnear w ?_).1, hw.2.1⟩) fun r hr h5 => ?_
  · simp only [F, sub_self, one_mul, zero_mul, zero_add, hS0]
    rfl
  · exact hclo ⟨subset_closure (mem_insert_of_mem p hw), hw.2.1⟩
  · exact ⟨hr.1, (h3 0 (left_mem_Icc.2 zero_le_one) r.1 hr.1 r.2 hr.2 h5).2.resolve_left hr.2.2⟩

end EmbeddedContact
