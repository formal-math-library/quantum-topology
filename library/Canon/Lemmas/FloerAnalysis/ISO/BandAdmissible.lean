/-
Admissibility of a diagram with small translates in bands from a witness outside the bands.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandJump

/-!
# Admissibility in bands

Let a function be split along `A`, along the cores of disjoint bands and along graphs of mean
zero in them, as is a multi-periodic domain of `α`, `β` and translates of `β`.  Suppose that
finitely or infinitely many test points outside the bands detect, by their signs, the functions
split along `A` and the cores alone.  Then the function, if nowhere negative, is zero.  So the
multi-diagrams of a short isotopy are admissible.

## Main results

* `FloerAnalysis.IsBandSystem.eq_zero_of_nonneg`: admissibility in bands.
-/

open Set Topology Filter Function

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [T2Space S] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {G : ι → ℝ × ℝ → S} {A : Set S} {f : ι → κ → ℝ → ℝ} {φ : S → ℤ}

/-- **Admissibility in bands.**  Let the graphs have mean zero and let the points of `b` and `Q`
lie outside the bands.  Assume that a function split along `A` and the cores that is zero on `b`
and non-negative on `Q` vanishes off `A` and the cores.  Then a function split along `A`, the
cores and the graphs that is zero on `b` and non-negative off all of them vanishes there. -/
theorem IsBandSystem.eq_zero_of_nonneg (hG : IsBandSystem G) (hf : ∀ i j, Continuous (f i j))
    (hper : ∀ i j, Periodic (f i j) (2 * Real.pi)) (hbd : ∀ i j θ, f i j θ ∈ Ioo (-1 : ℝ) 1)
    (hmean : ∀ i j, ∫ θ in (0 : ℝ)..2 * Real.pi, f i j θ = 0) (hA : IsClosed A) (hAd : Dense Aᶜ)
    (hd : ∀ i j, Dense (clearAngles G A f i j)) {b Q : Set S}
    (hout : ∀ x ∈ b ∪ Q, x ∉ A ∧ ∀ i, ∀ p ∈ bandStrip, G i p ≠ x)
    (hW : ∀ ψ : S → ℤ, IsSplit A (bandGraph G fun _ _ => 0) ψ → (∀ y ∈ b, ψ y = 0) →
      (∀ q ∈ Q, 0 ≤ ψ q) → ∀ x, x ∉ A → x ∉ (bandGraph G fun _ _ => 0) → ψ x = 0)
    (hφ : IsGraphSplit G A f φ) (hb : ∀ y ∈ b, φ y = 0)
    (hpos : ∀ x, x ∉ A → x ∉ (bandGraph G fun _ _ => 0) →
      (∀ j, x ∉ bandGraph G fun i => f i j) → 0 ≤ φ x)
    {x : S} (hxA : x ∉ A) (hx0 : x ∉ bandGraph G fun _ _ => 0)
    (hxg : ∀ j, x ∉ bandGraph G fun i => f i j) : φ x = 0 := by
  classical
  obtain ⟨c, ψ, hψ, hφψ⟩ := exists_isSplit_sub_bandWeight hG hf hper hbd hA hAd hφ hd
  have hgood : ∀ y ∈ b ∪ Q, y ∉ A ∧ y ∉ (bandGraph G fun _ _ => 0) ∧
      (∀ j, y ∉ bandGraph G fun i => f i j) ∧ φ y = ψ y := by
    intro y hy
    obtain ⟨h1, h2⟩ := hout y hy
    have h3 : ∀ F : ι → ℝ → ℝ, (∀ i t, F i t ∈ Ioo (-1 : ℝ) 1) → y ∉ bandGraph G F := by
      intro F hF hm
      obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
      exact h2 i (t, F i t) ⟨mem_univ _, hF i t⟩ e
    have h0 := h3 (fun _ _ => 0) fun _ _ => by norm_num
    have hj := fun j => h3 (fun i => f i j) fun i => hbd i j
    refine ⟨h1, h0, hj, ?_⟩
    have hw : ∀ i j, bandWeight G i (f i j) y = 0 := fun i j => by
      rw [bandWeight, dif_neg]
      rintro ⟨p, hp, e⟩
      exact h2 i p hp e
    simp [hφψ y h1 h0 hj, hw]
  have hψ0 : ∀ y, y ∉ A → y ∉ (bandGraph G fun _ _ => 0) → ψ y = 0 :=
    hW ψ hψ (fun y hy => (hgood y (Or.inl hy)).2.2.2 ▸ hb y hy) fun q hq => by
      obtain ⟨h1, h2, h3, h4⟩ := hgood q (Or.inr hq)
      exact h4 ▸ hpos q h1 h2 h3
  rw [hφψ x hxA hx0 hxg, hψ0 x hxA hx0, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hxi : ∃ p ∈ bandStrip, G i p = x
  swap
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [bandWeight, dif_neg hxi, mul_zero]
  obtain ⟨⟨θ, y⟩, hp, rfl⟩ := hxi
  rw [Finset.sum_congr rfl fun j _ => by rw [hG.bandWeight_apply (hper i j) hp]]
  refine sum_mul_graphWeight_eq_zero (hf i) (hper i) (hmean i) (hbd i)
    (F := fun t => insert 0 (range fun j => f i j t))
    (fun t => (finite_range _).insert 0) ?_ hp.2
    (fun h => hx0 ((hG.mem_bandGraph_iff (fun _ _ => rfl) (fun _ _ => by norm_num) hp).2 h))
    fun j h => hxg j
      ((hG.mem_bandGraph_iff (fun l => hper l j) (fun l => hbd l j) hp).2 h)
  intro t z hz hzF
  simp only [mem_insert_iff, mem_range, not_or, not_exists] at hzF
  -- a point off `A` near `(t, z)` with the same multiplicities
  have hev : ∀ᶠ q in 𝓝 (t, z), q ∈ bandStrip ∧ q.2 ≠ 0 ∧
      ∀ j, q.2 ≠ f i j q.1 ∧ graphWeight (f i j q.1) q.2 = graphWeight (f i j t) z := by
    have hs : ∀ᶠ q in 𝓝 (t, z), q ∈ bandStrip :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩
    have key : ∀ g : ℝ → ℝ, Continuous g → z ≠ g t →
        ∀ᶠ q : ℝ × ℝ in 𝓝 (t, z), q.2 ≠ g q.1 ∧ (q.2 < g q.1 ↔ z < g t) := by
      intro g hg hne
      rcases hne.lt_or_gt with h | h
      · filter_upwards [(isOpen_lt continuous_snd (hg.comp continuous_fst)).mem_nhds
          (show (t, z) ∈ {q : ℝ × ℝ | q.2 < g q.1} from h)] with q hq
        exact ⟨ne_of_lt hq, iff_of_true hq h⟩
      · filter_upwards [(isOpen_lt (hg.comp continuous_fst) continuous_snd).mem_nhds
          (show (t, z) ∈ {q : ℝ × ℝ | g q.1 < q.2} from h)] with q hq
        have hq' : g q.1 < q.2 := hq
        exact ⟨hq'.ne', iff_of_false hq'.asymm h.asymm⟩
    filter_upwards [hs, key (fun _ => 0) continuous_const hzF.1,
      eventually_all.2 fun j => key (f i j) (hf i j) (Ne.symm (hzF.2 j))] with q h1 h2 h3
    refine ⟨h1, h2.1, fun j => ⟨(h3 j).1, ?_⟩⟩
    simp only [graphWeight, (h3 j).2, h2.2]
  obtain ⟨W, hW', hWo, htz⟩ := eventually_nhds_iff.1 hev
  obtain ⟨_, ⟨q, hq, rfl⟩, hqA⟩ := hAd.inter_open_nonempty _
    (hG.isOpen_image i W hWo fun q hq => (hW' q hq).1) ⟨_, (t, z), htz, rfl⟩
  obtain ⟨hqs, hq0, hqf⟩ := hW' q hq
  have hqc : G i q ∉ bandGraph G fun _ _ => 0 := fun h =>
    hq0 ((hG.mem_bandGraph_iff (fun _ _ => rfl) (fun _ _ => by norm_num) hqs).1 h)
  have hqg : ∀ j, G i q ∉ bandGraph G fun l => f l j := fun j h =>
    (hqf j).1 ((hG.mem_bandGraph_iff (fun l => hper l j) (fun l => hbd l j) hqs).1 h)
  have h := hpos _ hqA hqc hqg
  rw [hφψ _ hqA hqc hqg, hψ0 _ hqA hqc, zero_add, Finset.sum_eq_single i
    (fun l _ hl => Finset.sum_eq_zero fun j _ => by
      rw [hG.bandWeight_apply_of_ne hl hqs, mul_zero])
    fun h => absurd (Finset.mem_univ i) h] at h
  refine h.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [hG.bandWeight_apply (hper i j) hqs, (hqf j).2]

end FloerAnalysis
