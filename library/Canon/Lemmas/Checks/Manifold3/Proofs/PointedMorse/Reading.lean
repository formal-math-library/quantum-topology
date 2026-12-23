/-
Circles on a level that are read off from the saddles of index one.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.PointedMorse.Split
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.OneMinimum

/-!
# Circles read off from the saddles of index one

The critical points of a function below a level are minima and saddles of index one.  A family of
circles on the level is read off from the saddles if every circle consists of the points of the
level that come from one of them.

## Main definition

* `Checks.MorseDiagrams.IsReading g r f φ γ s`: the circles `γ i`, for `i` in `s`, are read off.

## Main results

* `Checks.MorseDiagrams.IsReading.congr`: only the part below the level matters.
* `Checks.MorseDiagrams.IsReading.exists_insert`: one more circle.
-/

noncomputable section

open Set Function Filter Canon
open Manifold (IsSmoothEmbedding)
open scoped Manifold ContDiff Topology

namespace Checks.MorseDiagrams

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {f f' : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 3)}
  {φ φ' : ℝ → M → M} {γ : ι → Circle → M} {s : Finset ι} {g : ℕ} {r : ℝ}

/-- The circles `γ i`, for `i` in `s`, are read off from the saddles of index one of the function
`f` with the flow `φ`: each circle consists of the points of the level `r` that come from one of the
saddles, one for each circle.  All orbits from the saddles reach the level, which lies above the
minima and the saddles, and there are `s.card + 1 - g` minima. -/
structure IsReading (g : ℕ) (r : ℝ) (f : M → ℝ) (φ : ℝ → M → M) (γ : ι → Circle → M)
    (s : Finset ι) : Prop where
  /-- The minima and the saddles of index one lie below the level. -/
  lt : ∀ p i, HasMorseIndex 3 f p i → i ≤ 1 → f p < r
  /-- The circles are read off. -/
  exists_points : ∃ a : ι → M, InjOn a s ∧ a '' s = {p | HasMorseIndex 3 f p 1} ∧
    ∀ i ∈ s, range (γ i) = {x | f x = r ∧ Tendsto (fun t => φ t x) atBot (𝓝 (a i))}
  /-- The orbits from the saddles reach the level. -/
  reach : ∀ p, HasMorseIndex 3 f p 1 → ∀ x, x ≠ p → Tendsto (fun t => φ t x) atBot (𝓝 p) →
    f x ≤ r → ∃ y, ∃ t ≤ 0, f y = r ∧ φ t y = x
  /-- The number of minima. -/
  ncard_add : {p | HasMorseIndex 3 f p 0}.ncard + g = s.card + 1

/-- Only the part below the level matters. -/
theorem IsReading.congr (h : IsReading g r f φ γ s) (hf : Continuous f)
    (hlt : ∀ p i, HasMorseIndex 3 f' p i → i ≤ 1 → f' p < r) (hle : ∀ x, f x ≤ r → f' x = f x)
    (hgt : ∀ x, r < f x → r < f' x) (hflow : ∀ x, f x ≤ r → ∀ t ≤ 0, φ' t x = φ t x) :
    IsReading g r f' φ' γ s := by
  have hle' : ∀ x, f' x ≤ r → f x ≤ r := fun x hx => not_lt.1 fun h => (hgt x h).not_ge hx
  have heq : ∀ x, f' x = r ↔ f x = r := fun x =>
    ⟨fun hx => (hle x (hle' x hx.le)).symm.trans hx, fun hx => (hle x hx.le).trans hx⟩
  have hind : ∀ p, ∀ i ≤ 1, HasMorseIndex 3 f' p i ↔ HasMorseIndex 3 f p i := fun p i hi => by
    have key : f p < r → (HasMorseIndex 3 f' p i ↔ HasMorseIndex 3 f p i) := fun hp =>
      HandleCalculus.Cerf.hasMorseIndex_congr (by
        filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hp] with x hx
          using hle x hx.le)
    refine ⟨fun hp => (key ?_).1 hp, fun hp => (key (h.lt p i hp hi)).2 hp⟩
    have h1 := hlt p i hp hi
    exact (hle' p h1.le).lt_of_ne fun h2 => h1.ne ((heq p).2 h2)
  have hlim : ∀ x p, f x ≤ r → (Tendsto (fun t => φ' t x) atBot (𝓝 p) ↔
      Tendsto (fun t => φ t x) atBot (𝓝 p)) := fun x p hx =>
    tendsto_congr' ((eventually_le_atBot 0).mono fun t ht => hflow x hx t ht)
  refine ⟨hlt, ?_, fun p hp x hxp hx hxr => ?_, ?_⟩
  · obtain ⟨a, h1, h2, h3⟩ := h.exists_points
    refine ⟨a, h1, by simp only [h2, hind _ 1 le_rfl], fun i hi => (h3 i hi).trans ?_⟩
    ext x
    exact ⟨fun hx => ⟨(heq x).2 hx.1, (hlim x _ hx.1.le).2 hx.2⟩,
      fun hx => ⟨(heq x).1 hx.1, (hlim x _ (hle' x hx.1.le)).1 hx.2⟩⟩
  · obtain ⟨y, t, ht, hy, hyx⟩ := h.reach p ((hind p 1 le_rfl).1 hp) x hxp
      ((hlim x p (hle' x hxr)).1 hx) (hle' x hxr)
    exact ⟨y, t, ht, (heq y).2 hy, (hflow y hy.le t ht).trans hyx⟩
  · simp only [hind _ 0 zero_le_one]
    exact h.ncard_add

/-- A point with an index is critical. -/
theorem isCriticalPoint_of_hasMorseIndex {n i : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {f : N → ℝ} {p : N}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (h : HasMorseIndex n f p i) : IsCriticalPoint (𝓡 n) f p :=
  let ⟨_, _, hχ⟩ := h
  (hχ.isNondegenerateCriticalPoint (hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).2.2.1

/-- The indices of the opposite function. -/
theorem hasMorseIndex_neg_iff {n i : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {f : N → ℝ} {p : N}
    (hi : i ≤ n) : HasMorseIndex n (fun x => -f x) p i ↔ HasMorseIndex n f p (n - i) :=
  ⟨fun h => by simpa using h.neg, fun h => Nat.sub_sub_self hi ▸ h.neg⟩

/-- A smooth function with a gradient-like field is a Morse function. -/
theorem isMorseFunction_of_isGradientLike {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {f : N → ℝ}
    {X : N → EuclideanSpace ℝ (Fin n)} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hX : IsGradientLike f X) : IsMorseFunction (𝓡 n) f :=
  ⟨hf, fun p hp => let ⟨_, _, hχ, _⟩ := hX.2.2 p hp
    hχ.isNondegenerateCriticalPoint (hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))⟩

/-- At a critical point there is a chart for the function and a gradient-like field. -/
theorem exists_charts {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {f : N → ℝ}
    {X : N → EuclideanSpace ℝ (Fin n)} {p : N} (hX : IsGradientLike f X)
    (hp : IsCriticalPoint (𝓡 n) f p) : ∃ i χ, HasMorseIndex n f p i ∧ IsMorseChart f p i χ ∧
      IsLinearChart X p i χ := by
  obtain ⟨i, χ, hχ, hlin⟩ := hX.2.2 p hp
  have h1 : IsMorseChart f p (min i n) χ := ⟨hχ.1, hχ.2.1, hχ.2.2.1, fun x hx => by
    simpa only [morseSign_min] using hχ.2.2.2 x hx⟩
  exact ⟨min i n, χ, ⟨min_le_right _ _, χ, h1⟩, h1, hχ.1, hχ.2.1, hχ.2.2.1,
    fun x hx l => by rw [morseSign_min]; exact hlin x hx l⟩

variable [T2Space M] [CompactSpace M]

/-- A circle on the level off the circles that are read off comes from one minimum. -/
theorem IsReading.exists_minimum (h : IsReading g r f φ γ s) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hX : IsGradientLike f X) (hφ : IsFlowOf φ X)
    (hup : ∀ p i, HasMorseIndex 3 f p i → 2 ≤ i → r < f p) {c : Circle → M} (hc : Continuous c)
    (hcr : ∀ u, f (c u) = r) (hd : ∀ i ∈ s, Disjoint (range (γ i)) (range c)) :
    ∃ p χ, IsMorseChart f p 0 χ ∧ IsLinearChart X p 0 χ ∧
      ∀ u, Tendsto (fun t => φ t (c u)) atBot (𝓝 p) := by
  have key : ∀ u, ∃ p χ, IsMorseChart f p 0 χ ∧ IsLinearChart X p 0 χ ∧
      Tendsto (fun t => φ t (c u)) atBot (𝓝 p) := fun u => by
    obtain ⟨p, hp, hu⟩ := hX.exists_tendsto_atBot hφ (isMorseFunction_of_isGradientLike hf hX) (c u)
    obtain ⟨i, χ, hi, hχ, hχ'⟩ := exists_charts hX hp
    have h1 : f p ≤ r := by
      refine le_of_tendsto ((hf.continuous.tendsto p).comp hu) ?_
      filter_upwards [eventually_le_atBot 0] with t ht
      exact (hX.monotone_height hφ hf (c u) ht).trans_eq (by simp only [hφ.map_zero, hcr])
    have h2 : i ≠ 1 := fun h2 => by
      obtain ⟨a, -, ha, hra⟩ := h.exists_points
      obtain ⟨j, hj, rfl⟩ := ha.ge (h2 ▸ hi)
      exact (hd j hj).le_bot ⟨(hra j hj).ge ⟨hcr u, hu⟩, u, rfl⟩
    obtain rfl : i = 0 := by
      by_contra h3
      exact (hup p i hi (by omega)).not_ge h1
    exact ⟨p, χ, hχ, hχ', hu⟩
  choose p χ hχ hχ' hu using key
  have hloc : IsLocallyConstant p := (IsLocallyConstant.iff_eventually_eq p).2 fun u => by
    obtain ⟨E, hE, -⟩ := (hχ' u).exists_isBasinMap hφ hX.1
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (hE.isOpen_range.mem_nhds (hE.mem_range_iff.2 (hu u)))] with v hv
    exact tendsto_nhds_unique (hu v) (hE.mem_range_iff.1 hv)
  exact ⟨p 1, χ 1, hχ 1, hχ' 1, fun u => hloc.apply_eq_of_preconnectedSpace u 1 ▸ hu u⟩

/-- **One more circle.**  A circle on the level off the circles that are read off is read off after
a change of the function below the level. -/
theorem IsReading.exists_insert [DecidableEq ι] (h : IsReading g r f φ γ s)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hX : IsGradientLike f X) (hφ : IsFlowOf φ X)
    (hup : ∀ p i, HasMorseIndex 3 f p i → 2 ≤ i → r < f p) {j : ι} (hj : j ∉ s)
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (γ j)) (hγr : ∀ u, f (γ j u) = r)
    (hd : ∀ i ∈ s, Disjoint (range (γ i)) (range (γ j))) :
    ∃ (f' : M → ℝ) (X' : M → EuclideanSpace ℝ (Fin 3)) (φ' : ℝ → M → M),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' ∧ IsGradientLike f' X' ∧ IsFlowOf φ' X' ∧
      IsReading g r f' φ' γ (insert j s) ∧ (∀ p i, HasMorseIndex 3 f' p i → 2 ≤ i → r < f' p) ∧
      (∀ x, r ≤ f x → f' x = f x ∧ ∀ t, 0 ≤ t → φ' t x = φ t x) ∧ ∀ x, f x < r → f' x < r := by
  obtain ⟨p, χ, hχ, hχ', hp⟩ := h.exists_minimum hf hX hφ hup hγ.contMDiff.continuous hγr hd
  have hp0 : HasMorseIndex 3 f p 0 := ⟨by norm_num, χ, hχ⟩
  obtain ⟨f', X', φ', U, b, b', hf', hX', hag, hoff, hlow, hpU, hcU, hbU, hbU', hbb, hind, hcirc,
    hreach⟩ := exists_split hf hX hφ hχ hχ' (h.lt p 0 hp0 zero_le_one) hγ hγr hp
  have hindU : ∀ q ∉ U, ∀ i, HasMorseIndex 3 f' q i ↔ HasMorseIndex 3 f q i := fun q hq i =>
    HandleCalculus.Cerf.hasMorseIndex_congr (by
      filter_upwards [hag.isClosed.isOpen_compl.mem_nhds hq] with x hx using hoff x hx)
  have hU1 : ∀ q i, HasMorseIndex 3 f q i → i ≠ 0 → q ∉ U := fun q i hq hi hqU => hi
    ((hcU q hqU (isCriticalPoint_of_hasMorseIndex hf hq) ▸ hq).unique hp0)
  have heq : ∀ x, f' x = r ↔ f x = r := fun x => by
    by_cases hx : x ∈ U
    · exact iff_of_false (hlow x hx).2.ne (hlow x hx).1.ne
    · rw [hoff x hx]
  have hle : ∀ x, f' x ≤ r → f x ≤ r := fun x hxr => by
    by_cases hx : x ∈ U
    · exact (hlow x hx).1.le
    · rwa [← hoff x hx]
  refine ⟨f', X', φ', hf', hX', hag.isFlow', ⟨fun q i hq hi => ?_, ?_, fun q hq x hxq hx hxr => ?_,
    ?_⟩, fun q i hq hi => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hqU : q ∈ U
    · exact (hlow q hqU).2
    · rw [hoff q hqU]
      exact h.lt q i ((hindU q hqU i).1 hq) hi
  · obtain ⟨a, ha, has, hac⟩ := h.exists_points
    have hai : ∀ i ∈ s, update a j p i = a i := fun i hi =>
      update_of_ne (ne_of_mem_of_not_mem hi hj) _ _
    have himg : update a j p '' s = {q | HasMorseIndex 3 f q 1} :=
      (image_congr fun i hi => hai i hi).trans has
    refine ⟨update a j p, ?_, ?_, fun i hi => ?_⟩
    · rw [Finset.coe_insert, injOn_insert (by simpa using hj), himg, update_self]
      exact ⟨ha.congr fun i hi => (hai i hi).symm,
        fun h1 => one_ne_zero (HasMorseIndex.unique h1 hp0)⟩
    · rw [Finset.coe_insert, image_insert_eq, himg, update_self]
      ext q
      by_cases hq : q ∈ U
      · refine Iff.trans ?_ (hind q hq 1).symm
        simpa using fun h1 => absurd hq (hU1 q 1 h1 one_ne_zero)
      · rw [mem_ofPred_eq, hindU q hq]
        exact or_iff_right fun h1 => hq (h1 ▸ hpU)
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [update_self, hcirc]
        simp only [heq]
      · have h1 := hU1 (a i) 1 (has.le ⟨i, hi, rfl⟩) one_ne_zero
        rw [hai i hi, hac i hi]
        simp only [heq, hag.tendsto_atBot_iff h1]
  · by_cases hqU : q ∈ U
    · obtain ⟨rfl, -⟩ := ((hind q hqU 1).1 hq).resolve_right fun h1 => one_ne_zero h1.2
      obtain ⟨y, t, ht, hy, hyx⟩ := hreach x hxq hx hxr
      exact ⟨y, t, ht, (heq y).2 hy, hyx⟩
    · have h1 := (hag.tendsto_atBot_iff hqU).1 hx
      obtain ⟨y, t, ht, hy, hyx⟩ := h.reach q ((hindU q hqU 1).1 hq) x hxq h1 (hle x hxr)
      have h2 := hag.flow_eq_of_tendsto hqU h1 (-t)
      rw [← hyx, hφ.neg_apply, hyx] at h2
      exact ⟨y, t, ht, (heq y).2 hy, by
        rw [← h2, ← hag.isFlow'.map_add, add_neg_cancel, hag.isFlow'.map_zero]⟩
  · have h1 : {q | HasMorseIndex 3 f' q 0} =
        insert b (insert b' ({q | HasMorseIndex 3 f q 0} \ {p})) := by
      ext q
      by_cases hq : q ∈ U
      · refine (hind q hq 0).trans ?_
        have h2 : ¬(HasMorseIndex 3 f q 0 ∧ q ≠ p) := fun h2 =>
          h2.2 (hcU q hq (isCriticalPoint_of_hasMorseIndex hf h2.1))
        simp only [zero_ne_one, and_false, false_or, and_true]
        exact or_congr_right (or_iff_left h2).symm
      · refine (hindU q hq 0).trans ⟨fun h2 => .inr (.inr ⟨h2, fun h3 => hq (h3 ▸ hpU)⟩), ?_⟩
        rintro (h2 | h2 | h2)
        exacts [absurd (h2 ▸ hbU) hq, absurd (h2 ▸ hbU') hq, h2.1]
    have hfin : {q | HasMorseIndex 3 f q 0}.Finite :=
      (isMorseFunction_of_isGradientLike hf hX).finite_setOf_isCriticalPoint.subset fun q hq =>
        isCriticalPoint_of_hasMorseIndex hf hq
    have hnot : ∀ q ∈ U, q ∉ {q | HasMorseIndex 3 f q 0} \ {p} := fun q hq h2 =>
      h2.2 (hcU q hq (isCriticalPoint_of_hasMorseIndex hf h2.1))
    have h3 := ncard_sdiff_singleton_add_one (show p ∈ {q | HasMorseIndex 3 f q 0} from hp0) hfin
    rw [h1, ncard_insert_of_notMem (by simpa [hbb] using hnot b hbU) (hfin.sdiff.insert b'),
      ncard_insert_of_notMem (hnot b' hbU') hfin.sdiff, Finset.card_insert_of_notMem hj]
    have := h.ncard_add
    omega
  · by_cases hqU : q ∈ U
    · rcases (hind q hqU i).1 hq with h1 | h1 <;> omega
    · rw [hoff q hqU]
      exact hup q i ((hindU q hqU i).1 hq) hi
  · have hxU : x ∉ U := fun h1 => (hlow x h1).1.not_ge hx
    exact ⟨hoff x hxU, fun t ht => hag.flow_eq hxU ht⟩
  · by_cases hxU : x ∈ U
    · exact (hlow x hxU).2
    · rwa [hoff x hxU]

end Checks.MorseDiagrams
