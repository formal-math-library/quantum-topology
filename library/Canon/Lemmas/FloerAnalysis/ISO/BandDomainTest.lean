/-
Multi-periodic domains of a band quadruple are tested on a witness and on the thin strips.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandQuadrupleDomains

/-!
# Test points of a band quadruple

Let the second graph of a band quadruple be the thinner one somewhere, with all four combinations
of the signs of the two graphs.  Then a multi-periodic domain that is non-negative on a witness
outside the bands and in the strips between the cores and the second graph vanishes off the
circles: outside the bands it is one of the first two families, and in the bands the four
combinations of signs give both signs to every combination of the chains to the two graphs.

## Main result

* `FloerAnalysis.Isotopy.IsBandFamilies.eq_zero_of_nonneg_thin`: the test.
-/

open Set Topology Filter Function Manifold3

noncomputable section

namespace FloerAnalysis

/-- The weight between zero and `v` has the sign of `v`. -/
theorem graphWeight_of_between {v y : ℝ} (s : Bool) (h0 : 0 < (if s then y else -y))
    (hv : (if s then y else -y) < (if s then v else -v)) :
    graphWeight v y = if s then 1 else -1 := by
  cases s
  · simp only [Bool.false_eq_true, if_false] at *
    rw [graphWeight, if_neg (by linarith), if_pos (by linarith)]
    rfl
  · simp only [if_true] at *
    rw [graphWeight, if_pos hv, if_neg (by linarith)]
    rfl

/-- The weight vanishes on the other side of zero. -/
theorem graphWeight_of_opposite {v y : ℝ} (s : Bool) (h0 : 0 < (if s then y else -y))
    (hv : (if s then v else -v) < 0) : graphWeight v y = 0 := by
  cases s
  · simp only [Bool.false_eq_true, if_false] at *
    rw [graphWeight, if_pos (by linarith), if_pos (by linarith)]
    rfl
  · simp only [if_true] at *
    rw [graphWeight, if_neg (by linarith), if_neg (by linarith)]
    rfl

namespace Isotopy.IsBandFamilies

variable {M : MultiDiagram 4} {G : Fin M.d → ℝ × ℝ → M.Surface} {f : Fin M.d → Fin 2 → ℝ → ℝ}

/-- **Test points.**  A multi-periodic domain that is non-negative on a witness outside the bands
and in the strips between the cores and the second graphs vanishes, when for all four
combinations of signs there are angles at which the second graph is thinner than the first. -/
theorem eq_zero_of_nonneg_thin (h : IsBandFamilies M G f) {Q : Set M.Surface}
    (hQ : ∀ q ∈ Q, ∀ i, ∀ p ∈ bandStrip, G i p ≠ q)
    (hW : IsCircleWitness (range M.w) Q (M.curve 0) (M.curve 1))
    (hquad : ∀ i, ∀ s₀ s₁ : Bool, ∃ t, 0 < (if s₀ then f i 0 t else -f i 0 t) ∧
      0 < (if s₁ then f i 1 t else -f i 1 t) ∧ |f i 1 t| < |f i 0 t|)
    {φ : M.Surface → ℤ} (hφ : M.IsMultiPeriodicDomain φ) (hposQ : ∀ q ∈ Q, 0 ≤ φ q)
    (hthin : ∀ i t y, (0 < y ∧ y < f i 1 t) ∨ (f i 1 t < y ∧ y < 0) →
      G i (t, y) ∉ (⋃ a, ⋃ c, range (M.curve a c)) → 0 ≤ φ (G i (t, y)))
    {p : M.Surface} (hp : p ∉ ⋃ a, ⋃ c, range (M.curve a c)) : φ p = 0 := by
  classical
  have hA := isClosed_familySet M.isCurveFamily_curve 0
  have hAd := dense_compl_iUnion_range (M.isCurveFamily_curve 0)
  obtain ⟨c, ψ, hψ, hφψ⟩ := exists_isSplit_sub_bandWeight h.bands h.continuous h.periodic h.bound
    hA hAd (h.isGraphSplit hφ) h.dense_clearAngles
  have hout : ∀ x, x ∉ (⋃ c, range (M.curve 0 c)) → (∀ i, ∀ p ∈ bandStrip, G i p ≠ x) →
      φ x = ψ x := fun x hxA hx => by
    obtain ⟨h0, hg⟩ := h.notMem_of_outside hx
    have hw : ∀ i j, bandWeight G i (f i j) x = 0 := fun i j => by
      rw [bandWeight, dif_neg]
      rintro ⟨q, hq, e⟩
      exact hx i q hq e
    simp [hφψ x hxA h0 hg, hw]
  have hb0 : (range M.w).Nonempty :=
    let ⟨m, _, _⟩ := M.component 0 p fun hi => hp (mem_iUnion.2 ⟨0, hi⟩)
    ⟨_, mem_range_self m⟩
  -- outside the bands the domain is one of the first two families
  have hψ0 : ∀ x, x ∉ (⋃ c, range (M.curve 0 c)) → x ∉ (bandGraph G fun _ _ => 0) → ψ x = 0 := by
    intro x hxA hx0
    rw [← h.core] at hψ hx0
    refine hW.split_eq_zero hb0 (fun y hy => (M.pair 0 1 (by decide)).exists_isCrossingChart hy)
      hψ ?_ (fun q hq => ?_) fun hm => hm.elim hxA hx0
    · rintro _ ⟨m, rfl⟩
      rw [← hout _ (M.w_notMem m 0) (h.w_outside m)]
      exact (hφ 0).2.1 _ (mem_range_self m)
    · rw [← hout q (fun hm => disjoint_left.1 hW.1 (Or.inr hq) (Or.inl hm)) (hQ q hq)]
      exact hposQ q hq
  -- the coefficients of the chains vanish
  have key : ∀ i (s₀ s₁ : Bool), 0 ≤ (if s₁ then 1 else -1) * c i 1 +
      (if s₀ = s₁ then (if s₁ then 1 else -1) * c i 0 else 0) := by
    intro i s₀ s₁
    obtain ⟨t, ht0, ht1, htlt⟩ := hquad i s₀ s₁
    set U : Set (ℝ × ℝ) := {q | q.2 ∈ Ioo (-1 : ℝ) 1 ∧
      0 < (if s₀ then f i 0 q.1 else -f i 0 q.1) ∧ 0 < (if s₁ then q.2 else -q.2) ∧
      (if s₁ then q.2 else -q.2) < (if s₁ then f i 1 q.1 else -f i 1 q.1) ∧
      |f i 1 q.1| < |f i 0 q.1|} with hU
    have hc0 := (h.continuous i 0).comp (continuous_fst (X := ℝ) (Y := ℝ))
    have hc1 := (h.continuous i 1).comp (continuous_fst (X := ℝ) (Y := ℝ))
    have hUo : IsOpen U := by
      simp only [hU, ofPred_and]
      refine (isOpen_Ioo.preimage continuous_snd).inter ((isOpen_lt continuous_const ?_).inter
        ((isOpen_lt continuous_const ?_).inter ((isOpen_lt ?_ ?_).inter
          (isOpen_lt hc1.abs hc0.abs))))
      · cases s₀
        exacts [hc0.neg, hc0]
      · cases s₁
        exacts [continuous_snd.neg, continuous_snd]
      · cases s₁
        exacts [continuous_snd.neg, continuous_snd]
      · cases s₁
        exacts [hc1.neg, hc1]
    have hUne : (t, f i 1 t / 2) ∈ U := by
      have hb := h.bound i 1 t
      refine ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, ht0, ?_, ?_, htlt⟩ <;>
        cases s₁ <;> simp at ht1 ⊢ <;> linarith
    obtain ⟨_, ⟨q, hq, rfl⟩, hqA⟩ := hAd.inter_open_nonempty _
      (h.bands.isOpen_image i U hUo fun q hq => ⟨mem_univ _, hq.1⟩) ⟨_, _, hUne, rfl⟩
    obtain ⟨hqs, hq0, hy0, hy1, habs⟩ := hq
    have hstrip : q ∈ bandStrip := ⟨mem_univ _, hqs⟩
    have hqne : q.2 ≠ 0 := fun e => by cases s₁ <;> simp [e] at hy0
    have hne : ∀ j, q.2 ≠ f i j q.1 := fun j e => by
      fin_cases j
      · have h1 : |f i 1 q.1| < |q.2| := by rw [e]; exact habs
        cases s₁ <;> simp only [Bool.false_eq_true, if_false, if_true] at hy0 hy1
        · rw [abs_of_neg (by linarith : q.2 < 0), abs_of_neg (by linarith : f i 1 q.1 < 0)] at h1
          linarith
        · rw [abs_of_pos hy0, abs_of_pos (by linarith : 0 < f i 1 q.1)] at h1
          linarith
      · cases s₁ <;> simp [e] at hy1
    have hqc : G i q ∉ bandGraph G fun _ _ => 0 := fun hm =>
      hqne ((h.bands.mem_bandGraph_iff (fun _ _ => rfl) (fun _ _ => by norm_num) hstrip).1 hm)
    have hqg : ∀ j, G i q ∉ bandGraph G fun l => f l j := fun j hm =>
      hne j ((h.bands.mem_bandGraph_iff (fun l => h.periodic l j) (fun l => h.bound l j)
        hstrip).1 hm)
    have hqall : G i q ∉ ⋃ a, ⋃ c, range (M.curve a c) := by
      intro hm
      obtain ⟨a, ha⟩ := mem_iUnion.1 hm
      obtain ⟨o, rfl⟩ := index.surjective a
      match o with
      | none => exact hqA ha
      | some none => exact hqc (h.core ▸ ha)
      | some (some j) => exact hqg j (h.graph j ▸ ha)
    have hbetween : (0 < q.2 ∧ q.2 < f i 1 q.1) ∨ (f i 1 q.1 < q.2 ∧ q.2 < 0) := by
      cases s₁ <;> simp only [Bool.false_eq_true, if_false, if_true] at hy0 hy1
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨hy0, hy1⟩
    have hnn := hthin i q.1 q.2 hbetween hqall
    rw [hφψ _ hqA hqc hqg, hψ0 _ hqA hqc, zero_add, Finset.sum_eq_single i
      (fun l _ hl => Finset.sum_eq_zero fun j _ => by
        rw [h.bands.bandWeight_apply_of_ne hl hstrip, mul_zero])
      fun hi => absurd (Finset.mem_univ i) hi, Fin.sum_univ_two] at hnn
    simp only [h.bands.bandWeight_apply (h.periodic i _) hstrip,
      graphWeight_of_between s₁ hy0 hy1] at hnn
    by_cases hs : s₀ = s₁
    · subst hs
      rw [if_pos rfl]
      have h0 : (if s₀ then q.2 else -q.2) < (if s₀ then f i 0 q.1 else -f i 0 q.1) := by
        cases s₀ <;> simp only [Bool.false_eq_true, if_false, if_true] at hy0 hy1 hq0 ⊢
        · rw [abs_of_neg (by linarith : f i 0 q.1 < 0),
            abs_of_neg (by linarith : f i 1 q.1 < 0)] at habs
          linarith
        · rw [abs_of_pos hq0, abs_of_pos (by linarith : 0 < f i 1 q.1)] at habs
          linarith
      rw [graphWeight_of_between s₀ hy0 h0] at hnn
      linarith
    · rw [if_neg hs, add_zero]
      have h0 : (if s₁ then f i 0 q.1 else -f i 0 q.1) < 0 := by
        cases s₀ <;> cases s₁ <;> simp at hs hq0 ⊢ <;> linarith
      rw [graphWeight_of_opposite s₁ hy0 h0] at hnn
      linarith
  have hzero : ∀ i j, c i j = 0 := fun i => by
    have h1 := key i false true
    have h2 := key i true false
    have h3 := key i true true
    have h4 := key i false false
    simp at h1 h2 h3 h4
    intro j
    fin_cases j <;> simp <;> omega
  have hall : ∀ a, p ∉ ⋃ c, range (M.curve a c) := fun a hi => hp (mem_iUnion.2 ⟨a, hi⟩)
  rw [hφψ p (hall 0) (h.core ▸ hall 1) fun j => h.graph j ▸ hall _,
    hψ0 p (hall 0) (h.core ▸ hall 1)]
  simp [hzero]

end Isotopy.IsBandFamilies

end FloerAnalysis
