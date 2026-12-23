/-
Homotopies of paths rel ends which stay in one set and whose interior misses another.
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Avoiding homotopies of paths

Two paths on the unit interval are homotopic in a set `A` avoiding a set `B` when a homotopy rel
ends between them stays in `A` and meets `B`, away from the two ends of the interval, at most at
the last time.  The last path may thus run in `B`, as an arc of a knot does.

## Main definitions

* `FloerAnalysis.BP.IsAvoidingHomotopic A B γ γ'`: the relation.

## Main results

* `FloerAnalysis.BP.IsAvoidingHomotopic.trans`, `.comp`, `.map`: composites.
* `FloerAnalysis.BP.IsAvoidingHomotopic.exists_cut`: the last part of the first path made into a
  side of the square.
-/

noncomputable section

open Set Filter Function Topology

namespace FloerAnalysis.BP

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set X} {γ γ' γ'' : ℝ → X}

/-- A homotopy rel ends from `γ` to `γ'` on the unit interval stays in `A`, and at interior
parameters it meets `B` at most at time one. -/
def IsAvoidingHomotopic (A B : Set X) (γ γ' : ℝ → X) : Prop :=
  ∃ G : ℝ × ℝ → X, ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, G (s, 0) = γ s ∧ G (s, 1) = γ' s) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = γ 0 ∧ G (1, t) = γ 1) ∧
    (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G p ∈ A) ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, G (s, t) ∉ B

namespace IsAvoidingHomotopic

/-- The ends of homotopic paths agree. -/
theorem ends (h : IsAvoidingHomotopic A B γ γ') : γ' 0 = γ 0 ∧ γ' 1 = γ 1 :=
  let ⟨_, _, he, hc, _⟩ := h
  ⟨(he 0 (left_mem_Icc.2 zero_le_one)).2.symm.trans (hc 1 (right_mem_Icc.2 zero_le_one)).1,
    (he 1 (right_mem_Icc.2 zero_le_one)).2.symm.trans (hc 1 (right_mem_Icc.2 zero_le_one)).2⟩

/-- The first path misses `B` at interior parameters. -/
theorem notMem (h : IsAvoidingHomotopic A B γ γ') {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : γ s ∉ B :=
  let ⟨_, _, he, _, _, hB⟩ := h
  (he s (Ioo_subset_Icc_self hs)).1 ▸ hB s hs 0 (left_mem_Ico.2 one_pos)

/-- The first path lies in `A`. -/
theorem mem (h : IsAvoidingHomotopic A B γ γ') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : γ s ∈ A :=
  let ⟨_, _, he, _, hA, _⟩ := h
  (he s hs).1 ▸ hA (s, 0) ⟨hs, left_mem_Icc.2 zero_le_one⟩

/-- The first path is continuous. -/
theorem continuousOn (h : IsAvoidingHomotopic A B γ γ') : ContinuousOn γ (Icc 0 1) := by
  obtain ⟨G, hG, he, -⟩ := h
  exact (hG.comp (continuous_id.prodMk continuous_const).continuousOn
    fun s hs => ⟨hs, left_mem_Icc.2 zero_le_one⟩).congr fun s hs => (he s hs).1.symm

/-- Paths which agree on the interval may be exchanged. -/
theorem congr (h : IsAvoidingHomotopic A B γ γ') {δ δ' : ℝ → X} (hγ : EqOn δ γ (Icc 0 1))
    (hγ' : EqOn δ' γ' (Icc 0 1)) : IsAvoidingHomotopic A B δ δ' := by
  obtain ⟨G, hG, he, hc, hrest⟩ := h
  refine ⟨G, hG, fun s hs => ⟨(he s hs).1.trans (hγ hs).symm, (he s hs).2.trans (hγ' hs).symm⟩,
    fun t ht => ?_, hrest⟩
  rw [hγ (left_mem_Icc.2 zero_le_one), hγ (right_mem_Icc.2 zero_le_one)]
  exact hc t ht

/-- A path in `A` off `B` is homotopic to itself. -/
theorem refl (hc : ContinuousOn γ (Icc 0 1)) (hA : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ A)
    (hB : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∉ B) : IsAvoidingHomotopic A B γ γ :=
  ⟨fun p => γ p.1, hc.comp continuous_fst.continuousOn fun _ hp => hp.1, fun _ _ => ⟨rfl, rfl⟩,
    fun _ _ => ⟨rfl, rfl⟩, fun _ hp => hA _ hp.1, fun s hs _ _ => hB s hs⟩

/-- Homotopies compose. -/
theorem trans (h : IsAvoidingHomotopic A B γ γ') (h' : IsAvoidingHomotopic A B γ' γ'') :
    IsAvoidingHomotopic A B γ γ'' := by
  obtain ⟨h0, h1⟩ := h.ends
  obtain ⟨H, hH, hHe, hHc, hHA, hHB⟩ := h
  obtain ⟨G, hG, hGe, hGc, hGA, hGB⟩ := h'
  classical
  let F : ℝ × ℝ → X := fun p => if p.2 ≤ 1 / 2 then H (p.1, 2 * p.2) else G (p.1, 2 * p.2 - 1)
  have hfst : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1 :=
    fun ht h => ⟨by linarith [ht.1], by linarith⟩
  have hsnd : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 / 2 ≤ t → 2 * t - 1 ∈ Icc (0 : ℝ) 1 :=
    fun ht h => ⟨by linarith, by linarith [ht.2]⟩
  refine ⟨F, ?_, fun s hs => ⟨?_, ?_⟩, fun t ht => ?_, fun p hp => ?_, fun s hs t ht => ?_⟩
  · have hle : IsClosed {p : ℝ × ℝ | p.2 ≤ 1 / 2} := isClosed_le continuous_snd continuous_const
    have hge : IsClosed {p : ℝ × ℝ | 1 / 2 ≤ p.2} := isClosed_le continuous_const continuous_snd
    refine ContinuousOn.mono (s := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p | p.2 ≤ 1 / 2} ∪
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p | 1 / 2 ≤ p.2}) ?_ fun p hp =>
        (le_total p.2 (1 / 2)).imp (fun h => ⟨hp, h⟩) fun h => ⟨hp, h⟩
    refine ContinuousOn.union_of_isClosed ?_ ?_ ((isClosed_Icc.prod isClosed_Icc).inter hle)
      ((isClosed_Icc.prod isClosed_Icc).inter hge)
    · exact (hH.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn
        fun p hp => ⟨hp.1.1, hfst hp.1.2 hp.2⟩).congr fun p hp => if_pos hp.2
    · refine (hG.comp (continuous_fst.prodMk
        ((continuous_const.mul continuous_snd).sub continuous_const)).continuousOn
        fun p hp => ⟨hp.1.1, hsnd hp.1.2 hp.2⟩).congr fun p hp => ?_
      show F p = G (p.1, 2 * p.2 - 1)
      by_cases hle' : p.2 ≤ 1 / 2
      · refine (if_pos hle').trans ?_
        rw [le_antisymm hle' hp.2, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self]
        exact (hHe _ hp.1.1).2.trans (hGe _ hp.1.1).1.symm
      · exact if_neg hle'
  · show (if (0 : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [if_pos (by norm_num), mul_zero]
    exact (hHe s hs).1
  · show (if (1 : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact (hGe s hs).2
  · by_cases hle : t ≤ 1 / 2
    · exact ⟨(if_pos hle).trans (hHc _ (hfst ht hle)).1,
        (if_pos hle).trans (hHc _ (hfst ht hle)).2⟩
    · exact ⟨(if_neg hle).trans ((hGc _ (hsnd ht (not_le.1 hle).le)).1.trans h0),
        (if_neg hle).trans ((hGc _ (hsnd ht (not_le.1 hle).le)).2.trans h1)⟩
  · by_cases hle : p.2 ≤ 1 / 2
    · rw [show F p = _ from if_pos hle]
      exact hHA _ ⟨hp.1, hfst hp.2 hle⟩
    · rw [show F p = _ from if_neg hle]
      exact hGA _ ⟨hp.1, hsnd hp.2 (not_le.1 hle).le⟩
  · have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    by_cases hle : t ≤ 1 / 2
    · rw [show F (s, t) = _ from if_pos hle]
      rcases (hfst ht' hle).2.lt_or_eq with hlt | heq
      · exact hHB s hs _ ⟨(hfst ht' hle).1, hlt⟩
      · rw [heq, (hHe s (Ioo_subset_Icc_self hs)).2, ← (hGe s (Ioo_subset_Icc_self hs)).1]
        exact hGB s hs 0 (left_mem_Ico.2 one_pos)
    · rw [show F (s, t) = _ from if_neg hle]
      exact hGB s hs _ ⟨(hsnd ht' (not_le.1 hle).le).1, by linarith [ht.2]⟩

/-- A homotopy is carried by a map which respects the two sets. -/
theorem map (h : IsAvoidingHomotopic A B γ γ') {f : X → Y} {A' B' : Set Y}
    (hf : ContinuousOn f A) (hA : MapsTo f A A') (hB : ∀ x ∈ A, x ∉ B → f x ∉ B') :
    IsAvoidingHomotopic A' B' (f ∘ γ) (f ∘ γ') :=
  let ⟨G, hG, he, hc, hGA, hGB⟩ := h
  ⟨f ∘ G, hf.comp hG hGA,
    fun s hs => ⟨congrArg f (he s hs).1, congrArg f (he s hs).2⟩,
    fun t ht => ⟨congrArg f (hc t ht).1, congrArg f (hc t ht).2⟩, fun p hp => hA (hGA p hp),
    fun s hs t ht => hB _ (hGA (s, t) ⟨Ioo_subset_Icc_self hs, Ico_subset_Icc_self ht⟩)
      (hGB s hs t ht)⟩

/-- A change of parameter may be made in both paths at once. -/
theorem comp (h : IsAvoidingHomotopic A B γ γ') {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (hmaps : MapsTo φ (Icc 0 1) (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hinner : MapsTo φ (Ioo 0 1) (Ioo 0 1)) : IsAvoidingHomotopic A B (γ ∘ φ) (γ' ∘ φ) :=
  let ⟨G, hG, he, hc, hGA, hGB⟩ := h
  ⟨fun p => G (φ p.1, p.2),
    hG.comp ((hφ.comp continuous_fst.continuousOn fun _ hp => hp.1).prodMk
      continuous_snd.continuousOn) fun _ hp => ⟨hmaps hp.1, hp.2⟩,
    fun s hs => he _ (hmaps hs), fun t ht => by simpa [hφ0, hφ1] using hc t ht,
    fun p hp => hGA _ ⟨hmaps hp.1, hp.2⟩, fun s hs t ht => hGB _ (hinner hs) t ht⟩

/-- A path is homotopic to its changes of parameter. -/
theorem reparam (h : IsAvoidingHomotopic A B γ γ') {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (hmaps : MapsTo φ (Icc 0 1) (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hinner : MapsTo φ (Ioo 0 1) (Ioo 0 1)) :
    IsAvoidingHomotopic A B γ (γ ∘ φ) ∧ IsAvoidingHomotopic A B (γ ∘ φ) γ := by
  have key : ∀ a b : ℝ → ℝ, ContinuousOn a (Icc 0 1) → ContinuousOn b (Icc 0 1) →
      MapsTo a (Icc 0 1) (Icc 0 1) → MapsTo b (Icc 0 1) (Icc 0 1) →
      a 0 = 0 → b 0 = 0 → a 1 = 1 → b 1 = 1 → MapsTo a (Ioo 0 1) (Ioo 0 1) →
      MapsTo b (Ioo 0 1) (Ioo 0 1) → IsAvoidingHomotopic A B (γ ∘ a) (γ ∘ b) := by
    intro a b ha hb hma hmb ha0 hb0 ha1 hb1 hia hib
    have hmix : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        (1 - p.2) * a p.1 + p.2 * b p.1 ∈ Icc (0 : ℝ) 1 := fun p hp =>
      convex_Icc (0 : ℝ) 1 (hma hp.1) (hmb hp.1) (by linarith [hp.2.2]) hp.2.1 (by ring)
    have hmix' : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) * a s + t * b s ∈ Ioo (0 : ℝ) 1 := fun s hs t ht =>
      convex_Ioo (0 : ℝ) 1 (hia hs) (hib hs) (by linarith [ht.2]) ht.1 (by ring)
    refine ⟨fun p => γ ((1 - p.2) * a p.1 + p.2 * b p.1), h.continuousOn.comp ?_ hmix,
      fun s _ => by simp, fun t _ => ?_, fun p hp => h.mem (hmix p hp),
      fun s hs t ht => h.notMem (hmix' s hs t (Ico_subset_Icc_self ht))⟩
    · exact (((continuous_const.sub continuous_snd).continuousOn).mul
        (ha.comp continuous_fst.continuousOn fun _ hp => hp.1)).add
        (continuous_snd.continuousOn.mul (hb.comp continuous_fst.continuousOn fun _ hp => hp.1))
    · simp [ha0, hb0, ha1, hb1]
  exact ⟨key id φ continuousOn_id hφ (mapsTo_id _) hmaps rfl hφ0 rfl hφ1 (mapsTo_id _) hinner,
    key φ id hφ continuousOn_id hmaps (mapsTo_id _) hφ0 rfl hφ1 rfl hinner (mapsTo_id _)⟩

/-- **Cutting a corner.**  The part of the first path after `s₀` becomes the last side of the
square, run up to time one. -/
theorem exists_cut (h : IsAvoidingHomotopic A B γ γ') {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ G : ℝ × ℝ → X, ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, G (s, 0) = γ (s * s₀) ∧ G (s, 1) = γ' s) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = γ 0 ∧ G (1, t) = γ (s₀ + t * (1 - s₀))) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G p ∈ A) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, G (s, t) ∉ B := by
  obtain ⟨G, hG, he, hc, hGA, hGB⟩ := h
  -- the change of variables, which degenerates at the corner `(1, 1)`
  let q : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1 * (s₀ + (1 - s₀) * p.2), p.2 * (1 - p.1) / (1 - p.1 * p.2))
  have hq1 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (q p).1 ∈ Icc (0 : ℝ) 1 := fun p hp => by
    have h1 : 0 ≤ s₀ + (1 - s₀) * p.2 := add_nonneg hs₀.1.le (mul_nonneg (by linarith [hs₀.2]) hp.2.1)
    have h2 : s₀ + (1 - s₀) * p.2 ≤ 1 := by nlinarith [hp.2.2, hs₀.2]
    exact ⟨mul_nonneg hp.1.1 h1, mul_le_one₀ hp.1.2 h1 h2⟩
  have hden : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p ≠ (1, 1) → 0 < 1 - p.1 * p.2 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hne
    rcases hx.2.lt_or_eq with hx1 | hx1
    · nlinarith [hx.1, hy.1, hy.2]
    · rcases hy.2.lt_or_eq with hy1 | hy1
      · nlinarith [hx.1, hy.1]
      · exact absurd (Prod.ext hx1 hy1) hne
  have hq2 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (q p).2 ∈ Icc (0 : ℝ) 1 := fun p hp => by
    by_cases hne : p = (1, 1)
    · simp [q, hne]
    · have := hden p hp hne
      exact ⟨div_nonneg (mul_nonneg hp.2.1 (by linarith [hp.1.2])) this.le,
        (div_le_one this).2 (by nlinarith [hp.2.2])⟩
  have hqmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, q p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun p hp => ⟨hq1 p hp, hq2 p hp⟩
  have hqc1 : Continuous fun p : ℝ × ℝ => (q p).1 :=
    continuous_fst.mul (continuous_const.add (continuous_const.mul continuous_snd))
  have hcont : ContinuousOn (G ∘ q) (Icc 0 1 ×ˢ Icc 0 1) := by
    intro p hp
    by_cases hne : p = (1, 1)
    · subst hne
      have hval : G (q (1, 1)) = γ 1 := by
        simp [q]
        exact (hc 0 (left_mem_Icc.2 zero_le_one)).2
      show Tendsto (G ∘ q) (𝓝[Icc 0 1 ×ˢ Icc 0 1] (1, 1)) (𝓝 (G (q (1, 1))))
      rw [hval]
      intro V hV
      obtain ⟨W, hWV, hWo, hW⟩ := mem_nhds_iff.1 hV
      let clamp : ℝ → ℝ := fun x => (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
      have hclamp : ∀ x ∈ Icc (0 : ℝ) 1, clamp x = x := fun x hx => by
        simp [clamp, projIcc_of_mem zero_le_one hx]
      have hGc : Continuous fun p : ℝ × ℝ => G (clamp p.1, clamp p.2) :=
        hG.comp_continuous (by fun_prop) fun p => ⟨Subtype.prop _, Subtype.prop _⟩
      obtain ⟨u, v, huo, -, h1u, hv, huv⟩ := generalized_tube_lemma
        (isCompact_singleton (x := (1 : ℝ))) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
        (hWo.preimage hGc) (by
          rintro ⟨x, t⟩ ⟨rfl, ht⟩
          show G (clamp 1, clamp t) ∈ W
          rw [hclamp _ (right_mem_Icc.2 zero_le_one), hclamp _ ht, (hc t ht).2]
          exact hW)
      have h1 : ∀ᶠ p in 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] ((1 : ℝ), (1 : ℝ)), (q p).1 ∈ u := by
        refine nhdsWithin_le_nhds (hqc1.continuousAt.preimage_mem_nhds (huo.mem_nhds ?_))
        simpa [q] using h1u rfl
      refine mem_map.2 ?_
      filter_upwards [h1, self_mem_nhdsWithin] with p hp hps
      have hmem : G (clamp (q p).1, clamp (q p).2) ∈ W :=
        huv (a := q p) ⟨hp, hv (hq2 p hps)⟩
      rw [hclamp _ (hq1 p hps), hclamp _ (hq2 p hps)] at hmem
      exact hWV hmem
    · refine (hG (q p) (hqmem p hp)).comp ?_ hqmem
      exact (hqc1.continuousAt.prodMk (ContinuousAt.div (by fun_prop) (by fun_prop)
        (hden p hp hne).ne')).continuousWithinAt
  refine ⟨G ∘ q, hcont, fun s hs => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩,
    fun p hp => hGA _ (hqmem p hp), fun s hs t ht => ?_⟩
  · have hmem : s * s₀ ∈ Icc (0 : ℝ) 1 := by
      have := hq1 (s, 0) ⟨hs, left_mem_Icc.2 zero_le_one⟩
      simpa [q] using this
    simpa [q] using (he _ hmem).1
  · rcases hs.2.lt_or_eq with hlt | rfl
    · have : (1 - s) / (1 - s) = 1 := div_self (sub_pos.2 hlt).ne'
      simpa [q, this] using (he s hs).2
    · have h1 : γ' 1 = γ 1 :=
        (he 1 (right_mem_Icc.2 zero_le_one)).2.symm.trans (hc 1 (right_mem_Icc.2 zero_le_one)).2
      simpa [q, h1] using (hc 0 (left_mem_Icc.2 zero_le_one)).2
  · simpa [q] using (hc t ht).1
  · have hmem : s₀ + (1 - s₀) * t ∈ Icc (0 : ℝ) 1 := by
      have := hq1 (1, t) ⟨right_mem_Icc.2 zero_le_one, ht⟩
      simpa [q] using this
    simp only [q, comp_apply, one_mul, sub_self, mul_zero, zero_div]
    rw [(he _ hmem).1, mul_comm (1 - s₀) t]
  · have hlt : s₀ + (1 - s₀) * t < 1 := by
      nlinarith [mul_pos (sub_pos.2 hs₀.2) (sub_pos.2 ht.2)]
    have hpos₀ : 0 < s₀ + (1 - s₀) * t :=
      add_pos_of_pos_of_nonneg hs₀.1 (mul_nonneg (sub_nonneg.2 hs₀.2.le) ht.1)
    refine hGB _ ⟨mul_pos hs.1 hpos₀, ?_⟩ _
      ⟨(hq2 (s, t) ⟨Ioc_subset_Icc_self hs, Ico_subset_Icc_self ht⟩).1, ?_⟩
    · exact (mul_le_of_le_one_left hpos₀.le hs.2).trans_lt hlt
    · have hpos := hden (s, t) ⟨Ioc_subset_Icc_self hs, Ico_subset_Icc_self ht⟩
        fun e => ht.2.ne (congrArg Prod.snd e)
      exact (div_lt_one hpos).2 (by linarith [ht.2])

end IsAvoidingHomotopic

end FloerAnalysis.BP
