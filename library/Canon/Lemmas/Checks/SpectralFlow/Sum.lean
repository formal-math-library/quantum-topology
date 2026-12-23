/-
The spectral flow as a sum over the crossings of zero.
-/
import Canon.Lemmas.Checks.SpectralFlow.Local
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The spectral flow as a sum over the crossings

A family with finitely many operators that have a kernel, none of them at the ends, has as its
spectral flow the sum of the flows across these parameters.  For a differentiable path of
self-adjoint operators with compact resolvent the flow across a transversal crossing is the
difference of the dimensions on which the derivative is positive and negative.

## Main results

* `Checks.CrossingSum.isSpectralFlow_finsum`: additivity over the crossings.
* `Checks.CrossingSum.isSpectralFlow_sum_crossings`: the flow of a path with transversal crossings.
-/

open Module Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace Checks.CrossingSum

open SpectralFlow SpectralFlow.CompactResolvent

/-- The spectral flow is the sum of the flows across the parameters with a kernel. -/
theorem isSpectralFlow_finsum {V : Type*} [AddCommGroup V] [Module ℝ V] {D : ℝ → (V →ₗ.[ℝ] V)}
    {a b : ℝ} (hab : a ≤ b) (hex : ∃ n, IsSpectralFlow D a b n)
    (hfin : {t | t ∈ Ioo a b ∧ eigenspace (D t) 0 ≠ ⊥}.Finite) (ha : eigenspace (D a) 0 = ⊥)
    (hb : eigenspace (D b) 0 = ⊥) {f : ℝ → ℤ}
    (hloc : ∀ t ∈ Ioo a b, eigenspace (D t) 0 ≠ ⊥ →
      ∀ᶠ x in 𝓝[<] t, ∀ᶠ y in 𝓝[>] t, IsSpectralFlow D x y (f t)) :
    IsSpectralFlow D a b (∑ᶠ t ∈ {t | t ∈ Ioo a b ∧ eigenspace (D t) 0 ≠ ⊥}, f t) := by
  obtain ⟨k, hk⟩ : ∃ k, {t | t ∈ Ioo a b ∧ eigenspace (D t) 0 ≠ ⊥}.ncard = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing a b with
  | _ k ih =>
  rcases Set.eq_empty_or_nonempty {t | t ∈ Ioo a b ∧ eigenspace (D t) 0 ≠ ⊥} with hZ | ⟨t, ht, hkt⟩
  · obtain ⟨n, hn⟩ := hex
    have h0 : n = 0 := hn.eq_zero_of_forall_eigenspace_zero fun t ht => by
      by_contra hne
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · exact hne ha
      rcases eq_or_lt_of_le ht.2 with rfl | h2
      · exact hne hb
      have hmem : t ∈ {t | t ∈ Ioo a b ∧ eigenspace (D t) 0 ≠ ⊥} := ⟨⟨h1, h2⟩, hne⟩
      exact (hZ ▸ hmem : t ∈ (∅ : Set ℝ))
    rw [hZ, finsum_mem_empty, ← h0]
    exact hn
  -- near `t` no other operator has a kernel
  have hoff : ∀ᶠ x in 𝓝 t, ∀ s ∈ uIcc x t, s ≠ t → s ∈ Ioo a b → eigenspace (D s) 0 = ⊥ := by
    have h1 : ({s | s ∈ Ioo a b ∧ eigenspace (D s) 0 ≠ ⊥} \ {t})ᶜ ∈ 𝓝 t :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
    filter_upwards [Metric.ball_mem_nhds t hr] with x hx s hs hst hsI
    have h2 : s ∈ Metric.ball t r := by
      rw [Metric.mem_ball, Real.dist_eq] at hx ⊢
      exact (abs_sub_left_of_mem_uIcc (uIcc_comm x t ▸ hs)).trans_lt hx
    have h3 := hball h2
    simp only [mem_compl_iff, Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff, not_and,
      not_not] at h3
    by_contra hne
    exact hst (h3 ⟨hsI, hne⟩)
  obtain ⟨x, ⟨hx, hxt⟩, hxI⟩ := (((hloc t ht hkt).and (nhdsWithin_le_nhds hoff)).and
    (Ioo_mem_nhdsLT ht.1)).exists
  obtain ⟨y, ⟨hy, hyt⟩, hyI⟩ := ((hx.and (nhdsWithin_le_nhds hoff)).and
    (Ioo_mem_nhdsGT ht.2)).exists
  have hkx : eigenspace (D x) 0 = ⊥ :=
    hxt x left_mem_uIcc hxI.2.ne ⟨hxI.1, hxI.2.trans ht.2⟩
  have hky : eigenspace (D y) 0 = ⊥ :=
    hyt y left_mem_uIcc hyI.1.ne' ⟨ht.1.trans hyI.1, hyI.2⟩
  have hsub1 : Ioo a x ⊆ Ioo a b := Ioo_subset_Ioo_right (hxI.2.trans ht.2).le
  have hsub2 : Ioo y b ⊆ Ioo a b := Ioo_subset_Ioo_left (ht.1.trans hyI.1).le
  have hunion : {t | t ∈ Ioo a b ∧ eigenspace (D t) 0 ≠ ⊥} =
      {t | t ∈ Ioo a x ∧ eigenspace (D t) 0 ≠ ⊥} ∪ ({t} ∪
        {t | t ∈ Ioo y b ∧ eigenspace (D t) 0 ≠ ⊥}) := by
    ext s
    simp only [mem_ofPred_eq, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hs, hks⟩
      rcases lt_or_ge s x with h1 | h1
      · exact Or.inl ⟨⟨hs.1, h1⟩, hks⟩
      rcases lt_or_ge y s with h2 | h2
      · exact Or.inr (Or.inr ⟨⟨h2, hs.2⟩, hks⟩)
      refine Or.inr (Or.inl (by_contra fun hst => hks ?_))
      rcases lt_or_gt_of_ne hst with h3 | h3
      · exact hxt s (mem_uIcc_of_le h1 h3.le) hst hs
      · exact hyt s (mem_uIcc_of_ge h3.le h2) hst hs
    · rintro (⟨hs, hks⟩ | rfl | ⟨hs, hks⟩)
      · exact ⟨hsub1 hs, hks⟩
      · exact ⟨ht, hkt⟩
      · exact ⟨hsub2 hs, hks⟩
  have hfin1 : {t | t ∈ Ioo a x ∧ eigenspace (D t) 0 ≠ ⊥}.Finite :=
    hfin.subset fun s hs => ⟨hsub1 hs.1, hs.2⟩
  have hfin2 : {t | t ∈ Ioo y b ∧ eigenspace (D t) 0 ≠ ⊥}.Finite :=
    hfin.subset fun s hs => ⟨hsub2 hs.1, hs.2⟩
  have hlt1 : {t | t ∈ Ioo a x ∧ eigenspace (D t) 0 ≠ ⊥}.ncard < k := by
    rw [← hk]
    refine Set.ncard_lt_ncard ⟨fun s hs => ⟨hsub1 hs.1, hs.2⟩, fun h => ?_⟩ hfin
    exact absurd (h ⟨ht, hkt⟩).1.2 (not_lt.2 hxI.2.le)
  have hlt2 : {t | t ∈ Ioo y b ∧ eigenspace (D t) 0 ≠ ⊥}.ncard < k := by
    rw [← hk]
    refine Set.ncard_lt_ncard ⟨fun s hs => ⟨hsub2 hs.1, hs.2⟩, fun h => ?_⟩ hfin
    exact absurd (h ⟨ht, hkt⟩).1.1 (not_lt.2 hyI.1.le)
  obtain ⟨n, hn⟩ := hex
  obtain ⟨n1, n2, h1, h2, -⟩ := hn.split hxI.1.le (hxI.2.trans ht.2).le
  obtain ⟨n3, n4, h3, h4, -⟩ := hn.split (ht.1.trans hyI.1).le hyI.2.le
  have hf1 := ih _ hlt1 hxI.1.le ⟨n1, h1⟩ hfin1 ha hkx (fun s hs => hloc s (hsub1 hs)) rfl
  have hf2 := ih _ hlt2 hyI.2.le ⟨n4, h4⟩ hfin2 hky hb (fun s hs => hloc s (hsub2 hs)) rfl
  have hsum := (hf1.append hy).append hf2
  convert hsum using 1
  rw [hunion, finsum_mem_union _ hfin1 ((finite_singleton t).union hfin2),
    finsum_mem_union _ (finite_singleton t) hfin2, finsum_mem_singleton, add_assoc]
  · exact disjoint_singleton_left.2 fun h => absurd h.1.1 (not_lt.2 hyI.1.le)
  · rw [disjoint_union_right, disjoint_singleton_right]
    refine ⟨fun h => absurd h.1.2 (not_lt.2 hxI.2.le), Set.disjoint_left.2 fun s hs hs' => ?_⟩
    exact absurd (hs.1.2.trans (hxI.2.trans (hyI.1.trans hs'.1.1))) (lt_irrefl s)

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j : X →L[ℝ] 𝓗}
  {F F' : ℝ → X →L[ℝ] 𝓗} {a b : ℝ} {P N : ℝ → Submodule ℝ X}

/-- Right of a transversal crossing the operators have no kernel, and the eigenvalues that come
from zero are positive on `P`. -/
theorem eventually_nhdsGT {t : ℝ} {A B : X →L[ℝ] 𝓗} {P N : Submodule ℝ X} (hF : HasDerivAt F B t)
    (hA : F t = A) (h : CompactResolvent j A) (hs : Splits j A B P N)
    (hreg : ∀ᶠ s in 𝓝 t, CompactResolvent j (F s)) {c : ℝ} (hc : 0 < c)
    (hoff : ∀ μ ∈ Icc (-c) c, μ ≠ 0 → Function.Injective (A - μ • j)) :
    ∀ᶠ s in 𝓝[>] t, Function.Injective (F s) ∧
      eigenCount (toPMap j (F s)) (Icc 0 c) = finrank ℝ P := by
  subst hA
  refine hs.eventually_eigenCount_eq h (ε := fun s => s - t)
    (eventually_mem_nhdsWithin.mono fun s hs => sub_pos.2 hs) ?_ ?_
    (nhdsWithin_le_nhds hreg) hc hoff
  · have : Tendsto (fun s => s - t) (𝓝 t) (𝓝 (t - t)) :=
      (continuous_id.sub continuous_const).tendsto t
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · exact (hasDerivAt_iff_tendsto_slope.1 hF).mono_left
      (nhdsWithin_mono t fun s hs => (ne_of_gt hs : s ≠ t))

/-- Left of a transversal crossing the operators have no kernel, and the eigenvalues that move to
zero are positive on `N`. -/
theorem eventually_nhdsLT {t : ℝ} {A B : X →L[ℝ] 𝓗} {P N : Submodule ℝ X} (hF : HasDerivAt F B t)
    (hA : F t = A) (h : CompactResolvent j A) (hs : Splits j A B P N)
    (hreg : ∀ᶠ s in 𝓝 t, CompactResolvent j (F s)) {c : ℝ} (hc : 0 < c)
    (hoff : ∀ μ ∈ Icc (-c) c, μ ≠ 0 → Function.Injective (A - μ • j)) :
    ∀ᶠ s in 𝓝[<] t, Function.Injective (F s) ∧
      eigenCount (toPMap j (F s)) (Icc 0 c) = finrank ℝ N := by
  subst hA
  refine hs.neg.eventually_eigenCount_eq h (ε := fun s => t - s)
    (eventually_mem_nhdsWithin.mono fun s hs => sub_pos.2 hs) ?_ ?_
    (nhdsWithin_le_nhds hreg) hc hoff
  · have : Tendsto (fun s => t - s) (𝓝 t) (𝓝 (t - t)) :=
      (continuous_const.sub continuous_id).tendsto t
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have h1 := ((hasDerivAt_iff_tendsto_slope.1 hF).mono_left
      (nhdsWithin_mono t fun s hs => (ne_of_lt hs : s ≠ t) : 𝓝[<] t ≤ 𝓝[≠] t)).neg
    refine h1.congr fun s => ?_
    rw [slope_def_module, ← neg_smul, ← inv_neg, neg_sub]

/-- **The spectral flow of a path with transversal crossings.**  Let `F` be a differentiable path
of self-adjoint operators with compact resolvent, without kernel at the ends, and let its
derivative split every kernel.  Then finitely many of the operators have a kernel, and the
spectral flow is the sum, over the parameters inside the interval, of the differences of the
dimensions on which the derivative is positive and negative. -/
theorem isSpectralFlow_sum_crossings (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt F (F' t) (Icc a b) t)
    (hreg : ∀ t ∈ Icc a b, CompactResolvent j (F t)) (ha : Function.Injective (F a))
    (hb : Function.Injective (F b)) (hs : ∀ t ∈ Icc a b, Splits j (F t) (F' t) (P t) (N t)) :
    {t | t ∈ Icc a b ∧ ¬ Function.Injective (F t)}.Finite ∧
      IsSpectralFlow (fun t => toPMap j (F t)) a b
        (∑ᶠ t ∈ Ioo a b, ((finrank ℝ (P t) : ℤ) - finrank ℝ (N t))) := by
  have hcont : ContinuousOn F (Icc a b) := fun t ht => (hF t ht).continuousWithinAt
  have hker : ∀ t ∈ Icc a b, (eigenspace (toPMap j (F t)) 0 = ⊥ ↔ Function.Injective (F t)) :=
    fun t ht => by
      rw [eigenspace_toPMap_eq_bot_iff (hreg t ht).injective, zero_smul, sub_zero]
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt F (F' t) t := fun t ht =>
    (hF t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hregn : ∀ t ∈ Ioo a b, ∀ᶠ s in 𝓝 t, CompactResolvent j (F s) := fun t ht =>
    mem_of_superset (Icc_mem_nhds ht.1 ht.2) hreg
  -- a level around the kernel at each parameter
  have hlev : ∀ t ∈ Icc a b, ∃ c : ℝ, 0 < c ∧ ∀ μ ∈ Icc (-c) c, μ ≠ 0 →
      Function.Injective (F t - μ • j) := fun t ht =>
    ((hreg t ht).eventually_forall_injective.and self_mem_nhdsWithin).exists.imp
      fun c hc => ⟨hc.2, hc.1⟩
  -- the crossings are isolated
  have hfin : {t | t ∈ Icc a b ∧ ¬ Function.Injective (F t)}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      fun s hs => hs.1
    rw [accPt_iff_frequently] at hacc
    refine hacc ?_
    by_cases hinj : Function.Injective (F t)
    · have h1 := (hreg t ht).eventually_injective (hcont t ht) (c := 0) (by simpa using hinj)
      filter_upwards [eventually_nhdsWithin_iff.1 h1] with s hs hs'
      exact hs'.2.2 (by simpa using hs hs'.2.1)
    · have htI : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 fun h => hinj (h ▸ ha),
        lt_of_le_of_ne ht.2 fun h => hinj (h ▸ hb)⟩
      obtain ⟨c, hc, hoff⟩ := hlev t ht
      have h1 := eventually_nhdsGT (hderiv t htI) rfl (hreg t ht) (hs t ht) (hregn t htI) hc hoff
      have h2 := eventually_nhdsLT (hderiv t htI) rfl (hreg t ht) (hs t ht) (hregn t htI) hc hoff
      filter_upwards [eventually_nhdsWithin_iff.1 h1, eventually_nhdsWithin_iff.1 h2]
        with s h3 h4 hs'
      rcases lt_or_gt_of_ne hs'.1 with h | h
      · exact hs'.2.2 (h4 h).1
      · exact hs'.2.2 (h3 h).1
  refine ⟨hfin, ?_⟩
  have hset : {t | t ∈ Ioo a b ∧ eigenspace (toPMap j (F t)) 0 ≠ ⊥} =
      {t | t ∈ Ioo a b ∧ ¬ Function.Injective (F t)} := by
    ext t
    exact and_congr_right fun ht => (hker t (Ioo_subset_Icc_self ht)).not
  have hflow := isSpectralFlow_finsum (D := fun t => toPMap j (F t))
    (f := fun t => (finrank ℝ (P t) : ℤ) - finrank ℝ (N t)) hab
    (exists_isSpectralFlow hab hcont hreg LinearMap.id Function.injective_id
      fun t _ μ => (Submodule.map_id _).symm)
    (hset ▸ hfin.subset fun t ht => ⟨Ioo_subset_Icc_self ht.1, ht.2⟩)
    ((hker a ⟨le_rfl, hab⟩).2 ha) ((hker b ⟨hab, le_rfl⟩).2 hb) fun t ht _ => by
      obtain ⟨c, hc, hoff⟩ := hlev t (Ioo_subset_Icc_self ht)
      have hreg' := hreg t (Ioo_subset_Icc_self ht)
      have hs' := hs t (Ioo_subset_Icc_self ht)
      have hct : Tendsto F (𝓝 t) (𝓝 (F t)) := (hderiv t ht).continuousAt
      have hgap : ∀ᶠ s in 𝓝 t, s ∈ Icc a b ∧ Function.Injective (F s - c • j) ∧
          Function.Injective (F s - (-c) • j) :=
        (eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ h => h).and
          ((hreg'.eventually_injective hct (hoff c ⟨by linarith, le_rfl⟩ hc.ne')).and
            (hreg'.eventually_injective hct
              (hoff (-c) ⟨le_rfl, by linarith⟩ (neg_ne_zero.2 hc.ne'))))
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hgap
      filter_upwards [eventually_nhdsLT (hderiv t ht) rfl hreg' hs' (hregn t ht) hc hoff,
        Ioo_mem_nhdsLT (sub_lt_self t hr), self_mem_nhdsWithin] with x hx hxr hxt
      filter_upwards [eventually_nhdsGT (hderiv t ht) rfl hreg' hs' (hregn t ht) hc hoff,
        Ioo_mem_nhdsGT (lt_add_of_pos_right t hr)] with y hy hyr
      have hxy : x ≤ y := (hxr.2.trans hyr.1).le
      have hin : ∀ s ∈ Icc x y, dist s t < r := fun s hs => by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1, hxr.1], by linarith [hs.2, hyr.2]⟩
      have hlvl : IsGapLevel (fun t => toPMap j (F t)) x y c :=
        isGapLevel hc (hcont.mono fun s hs => (hball (hin s hs)).1)
          (fun s hs => hreg s (hball (hin s hs)).1) fun s hs => (hball (hin s hs)).2
      have := hlvl.isSpectralFlow hxy
      rwa [hx.2, hy.2] at this
  rw [hset] at hflow
  convert hflow using 1
  refine finsum_mem_inter_support_eq' _ _ _ fun t hne =>
    ⟨fun ht => ⟨ht, fun hinj => hne ?_⟩, fun ht => ht.1⟩
  have hs' := hs t (Ioo_subset_Icc_self ht)
  have h0 : ∀ Y : Submodule ℝ X, (∀ v ∈ Y, F t v = 0) → finrank ℝ Y = 0 := fun Y hY => by
    rw [(Submodule.eq_bot_iff Y).2 fun v hv => hinj ((hY v hv).trans (map_zero _).symm),
      finrank_bot]
  simp only [h0 _ hs'.apply_pos, h0 _ hs'.apply_neg, sub_self]

end Checks.CrossingSum
