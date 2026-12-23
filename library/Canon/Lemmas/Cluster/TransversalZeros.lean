import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.DiscreteSubset
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.List.Chain
import Mathlib.Topology.Algebra.Order.Field

/-!
# Sign changes of a real function at transversal zeros

Let `h : ℝ → ℝ` be continuous on `[a, b]`, nonzero at `a` and at `b`, and suppose that the
derivative of `h` is nonzero at every zero of `h` in `[a, b]` (the zeros are transversal). Then

* `h` has finitely many zeros in `(a, b)` (`TransversalZeros.finite_setOf_zero`), which can be
  listed in increasing order (`TransversalZeros.exists_list_zeros`);
* along the increasing list of zeros, the signs of the derivative alternate
  (`TransversalZeros.isChain_sign_deriv`), each is `1` or `-1`
  (`TransversalZeros.sign_deriv_eq_one_or_neg_one`), the first is opposite to the sign of `h a`
  (`TransversalZeros.head?_sign_deriv`) and the last is the sign of `h b`
  (`TransversalZeros.getLast?_sign_deriv`);
* the sign of `h b` is `(-1) ^ n` times the sign of `h a`, where `n` is the number of zeros
  (`TransversalZeros.sign_eq_neg_one_pow_length_mul_sign`).

The proofs rest on the intermediate value theorem
(`TransversalZeros.sign_eq_of_forall_ne_zero`) and on the sign of `h` on either side of a
transversal zero (`TransversalZeros.eventually_sign_eq_right`,
`TransversalZeros.eventually_sign_eq_left`).
-/

open Set Filter Topology

namespace TransversalZeros

/-- A real function that is continuous and has no zero between `u` and `v` has the same sign at
`u` and at `v`. -/
theorem sign_eq_of_forall_ne_zero {h : ℝ → ℝ} {u v : ℝ} (hc : ContinuousOn h (uIcc u v))
    (h0 : ∀ w ∈ uIcc u v, h w ≠ 0) : SignType.sign (h u) = SignType.sign (h v) := by
  have hu : h u ≠ 0 := h0 u left_mem_uIcc
  have hv : h v ≠ 0 := h0 v right_mem_uIcc
  by_contra hne
  have hmem : (0 : ℝ) ∈ uIcc (h u) (h v) := by
    rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv'
    · exact absurd (by rw [sign_neg hu', sign_neg hv']) hne
    · exact mem_uIcc_of_le hu'.le hv'.le
    · exact mem_uIcc_of_ge hv'.le hu'.le
    · exact absurd (by rw [sign_pos hu', sign_pos hv']) hne
  obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc hc hmem
  exact h0 w hw hw0

/-- At a zero `c` of `h` where `h` has nonzero derivative `s`, the function `h` takes the sign of
`s` at the points just after `c`. -/
theorem eventually_sign_eq_right {h : ℝ → ℝ} {c s : ℝ} (hd : HasDerivAt h s c) (hc : h c = 0)
    (hs : s ≠ 0) : ∀ᶠ u in 𝓝[>] c, SignType.sign (h u) = SignType.sign s := by
  have h1 : Tendsto (slope h c) (𝓝[≠] c) (𝓝 s) := hasDerivAt_iff_tendsto_slope.1 hd
  have h2 : Tendsto (fun u => SignType.sign (slope h c u)) (𝓝[≠] c) (𝓝 (SignType.sign s)) :=
    (continuousAt_sign_of_ne_zero hs).tendsto.comp h1
  rw [nhds_discrete, tendsto_pure] at h2
  have h3 : ∀ᶠ u in 𝓝[>] c, SignType.sign (slope h c u) = SignType.sign s :=
    h2.filter_mono (nhdsWithin_mono c fun u (hu : c < u) => ne_of_gt hu)
  filter_upwards [h3, self_mem_nhdsWithin] with u hu hcu
  have hpos : 0 < (u - c)⁻¹ := inv_pos.2 (sub_pos.2 hcu)
  rw [slope_def_field, hc, sub_zero, div_eq_mul_inv, sign_mul, sign_pos hpos, mul_one] at hu
  exact hu

/-- At a zero `c` of `h` where `h` has nonzero derivative `s`, the function `h` takes the sign
opposite to that of `s` at the points just before `c`. -/
theorem eventually_sign_eq_left {h : ℝ → ℝ} {c s : ℝ} (hd : HasDerivAt h s c) (hc : h c = 0)
    (hs : s ≠ 0) : ∀ᶠ u in 𝓝[<] c, SignType.sign (h u) = -SignType.sign s := by
  have h1 : Tendsto (slope h c) (𝓝[≠] c) (𝓝 s) := hasDerivAt_iff_tendsto_slope.1 hd
  have h2 : Tendsto (fun u => SignType.sign (slope h c u)) (𝓝[≠] c) (𝓝 (SignType.sign s)) :=
    (continuousAt_sign_of_ne_zero hs).tendsto.comp h1
  rw [nhds_discrete, tendsto_pure] at h2
  have h3 : ∀ᶠ u in 𝓝[<] c, SignType.sign (slope h c u) = SignType.sign s :=
    h2.filter_mono (nhdsWithin_mono c fun u (hu : u < c) => ne_of_lt hu)
  filter_upwards [h3, self_mem_nhdsWithin] with u hu hcu
  have hneg : (u - c)⁻¹ < 0 := inv_lt_zero.2 (sub_neg.2 hcu)
  rw [slope_def_field, hc, sub_zero, div_eq_mul_inv, sign_mul, sign_neg hneg] at hu
  rw [← hu]
  simp

/-- The induction behind `isChain_sign_deriv`: on `(c, b]`, where `h` is continuous, nonzero at
`b` and has the sign `ε` just after `c`, let `l` list in increasing order the zeros of `h` in
`(c, b)`, all of them transversal. Then the signs of the derivative of `h` along `l` alternate,
the first one is `-ε`, the last one is the sign of `h b`, and the sign of `h b` is `ε` times
`(-1)` to the number of zeros. -/
theorem signs_of_eventually_sign_eq {h : ℝ → ℝ} {b : ℝ} (hb : h b ≠ 0) (l : List ℝ) :
    ∀ (c : ℝ) (ε : SignType), c < b → ContinuousOn h (Ioc c b) →
      (∀ᶠ u in 𝓝[>] c, SignType.sign (h u) = ε) →
      (∀ t ∈ Ioo c b, h t = 0 → deriv h t ≠ 0) → l.Pairwise (· < ·) →
      (∀ t, t ∈ l ↔ c < t ∧ t < b ∧ h t = 0) →
      (l.map fun t => SignType.sign (deriv h t)).IsChain (fun x y => y = -x) ∧
        (∀ x ∈ (l.map fun t => SignType.sign (deriv h t)).head?, x = -ε) ∧
        (∀ x ∈ (l.map fun t => SignType.sign (deriv h t)).getLast?, x = SignType.sign (h b)) ∧
        SignType.sign (h b) = (-1) ^ l.length * ε := by
  induction l with
  | nil =>
    intro c ε hcb hcont hε _ _ hmem
    refine ⟨List.isChain_nil, by simp, by simp, ?_⟩
    obtain ⟨u, hu, hucb⟩ := (hε.and (Ioo_mem_nhdsGT hcb)).exists
    have hub : uIcc u b = Icc u b := uIcc_of_le hucb.2.le
    have h1 : SignType.sign (h u) = SignType.sign (h b) := by
      refine sign_eq_of_forall_ne_zero (hcont.mono ?_) ?_
      · rw [hub]
        exact fun w hw => ⟨lt_of_lt_of_le hucb.1 hw.1, hw.2⟩
      · rw [hub]
        intro w hw hw0
        rcases eq_or_lt_of_le hw.2 with hwb | hwb
        · exact hb (hwb ▸ hw0)
        · exact List.not_mem_nil ((hmem w).2 ⟨lt_of_lt_of_le hucb.1 hw.1, hwb, hw0⟩)
    simpa [hu] using h1.symm
  | cons t l ih =>
    intro c ε hcb hcont hε htr hsorted hmem
    obtain ⟨hct, htb, ht0⟩ := (hmem t).1 List.mem_cons_self
    have hs : deriv h t ≠ 0 := htr t ⟨hct, htb⟩ ht0
    have hd : HasDerivAt h (deriv h t) t :=
      (differentiableAt_of_deriv_ne_zero hs).hasDerivAt
    have hlt : ∀ u ∈ l, t < u := (List.pairwise_cons.1 hsorted).1
    have hno : ∀ w, c < w → w < t → h w ≠ 0 := by
      intro w hcw hwt hw0
      rcases List.mem_cons.1 ((hmem w).2 ⟨hcw, hwt.trans htb, hw0⟩) with hw | hw
      · exact (ne_of_lt hwt) hw
      · exact lt_asymm hwt (hlt w hw)
    -- the sign of `h` between `c` and `t`
    obtain ⟨u₀, hu₀, hu₀ct⟩ := (hε.and (Ioo_mem_nhdsGT hct)).exists
    obtain ⟨u₁, hu₁, hu₁ct⟩ :=
      ((eventually_sign_eq_left hd ht0 hs).and (Ioo_mem_nhdsLT hu₀ct.2)).exists
    have h01 : uIcc u₀ u₁ = Icc u₀ u₁ := uIcc_of_le hu₁ct.1.le
    have h1 : SignType.sign (h u₀) = SignType.sign (h u₁) := by
      refine sign_eq_of_forall_ne_zero (hcont.mono ?_) ?_
      · rw [h01]
        exact fun w hw => ⟨lt_of_lt_of_le hu₀ct.1 hw.1, (hw.2.trans hu₁ct.2.le).trans htb.le⟩
      · rw [h01]
        exact fun w hw => hno w (lt_of_lt_of_le hu₀ct.1 hw.1) (lt_of_le_of_lt hw.2 hu₁ct.2)
    have hhead : SignType.sign (deriv h t) = -ε := by
      rw [← hu₀, h1, hu₁, neg_neg]
    -- the zeros after `t`
    have hmem' : ∀ u, u ∈ l ↔ t < u ∧ u < b ∧ h u = 0 := by
      intro u
      constructor
      · intro hu
        have := (hmem u).1 (List.mem_cons_of_mem t hu)
        exact ⟨hlt u hu, this.2⟩
      · rintro ⟨htu, hub, hu0⟩
        rcases List.mem_cons.1 ((hmem u).2 ⟨hct.trans htu, hub, hu0⟩) with hu | hu
        · exact absurd hu (ne_of_gt htu)
        · exact hu
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih t (SignType.sign (deriv h t)) htb
      (hcont.mono fun w hw => ⟨hct.trans hw.1, hw.2⟩) (eventually_sign_eq_right hd ht0 hs)
      (fun u hu => htr u ⟨hct.trans hu.1, hu.2⟩) (List.pairwise_cons.1 hsorted).2 hmem'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.isChain_cons]
      exact ⟨ih2, ih1⟩
    · intro x hx
      rw [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      rw [← hx, hhead]
    · intro x hx
      cases l with
      | nil =>
        rw [List.map_cons, List.map_nil, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at hx
        rw [← hx, ih4]
        simp
      | cons t' l' =>
        rw [List.map_cons, List.map_cons, List.getLast?_cons_cons] at hx
        exact ih3 x (by rwa [List.map_cons])
    · rw [ih4, hhead, List.length_cons, pow_succ]
      simp

section Interval

variable {h : ℝ → ℝ} {a b : ℝ}

/-- A function that is continuous on `[a, b]` and has nonzero derivative at each of its zeros
there has finitely many zeros in `(a, b)`. -/
theorem finite_setOf_zero (hc : ContinuousOn h (Icc a b))
    (htr : ∀ t ∈ Icc a b, h t = 0 → deriv h t ≠ 0) : {t | a < t ∧ t < b ∧ h t = 0}.Finite := by
  have hK : IsCompact (Icc a b ∩ h ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hD : IsDiscrete (Icc a b ∩ h ⁻¹' {0}) := by
    rw [isDiscrete_iff_nhdsNE]
    rintro t ⟨ht, ht0⟩
    have hd : HasDerivAt h (deriv h t) t :=
      (differentiableAt_of_deriv_ne_zero (htr t ht ht0)).hasDerivAt
    have hev : ∀ᶠ u in 𝓝[≠] t, h u ≠ 0 := hd.eventually_ne (htr t ht ht0)
    rw [inf_principal_eq_bot]
    filter_upwards [hev] with u hu hu'
    exact hu hu'.2
  refine (hK.finite hD).subset ?_
  rintro t ⟨hat, htb, ht0⟩
  exact ⟨⟨hat.le, htb.le⟩, ht0⟩

/-- The zeros in `(a, b)` of a function that is continuous on `[a, b]` and has nonzero
derivative at each of its zeros there can be listed in increasing order. -/
theorem exists_list_zeros (hc : ContinuousOn h (Icc a b))
    (htr : ∀ t ∈ Icc a b, h t = 0 → deriv h t ≠ 0) :
    ∃ l : List ℝ, l.Pairwise (· < ·) ∧ ∀ t, t ∈ l ↔ a < t ∧ t < b ∧ h t = 0 := by
  refine ⟨(finite_setOf_zero hc htr).toFinset.sort (· ≤ ·), Finset.sortedLT_sort _ |>.pairwise,
    fun t => ?_⟩
  rw [Finset.mem_sort, Finite.mem_toFinset]
  rfl

variable (hab : a < b) (hc : ContinuousOn h (Icc a b)) (ha : h a ≠ 0) (hb : h b ≠ 0)
  (htr : ∀ t ∈ Icc a b, h t = 0 → deriv h t ≠ 0) {l : List ℝ} (hl : l.Pairwise (· < ·))
  (hmem : ∀ t, t ∈ l ↔ a < t ∧ t < b ∧ h t = 0)

include hab hc ha hb htr hl hmem

/-- The combined statement on `[a, b]`, from which the named consequences below are read off. -/
theorem signs_of_list_zeros :
    (l.map fun t => SignType.sign (deriv h t)).IsChain (fun x y => y = -x) ∧
      (∀ x ∈ (l.map fun t => SignType.sign (deriv h t)).head?, x = -SignType.sign (h a)) ∧
      (∀ x ∈ (l.map fun t => SignType.sign (deriv h t)).getLast?, x = SignType.sign (h b)) ∧
      SignType.sign (h b) = (-1) ^ l.length * SignType.sign (h a) := by
  refine signs_of_eventually_sign_eq hb l a (SignType.sign (h a)) hab
    (hc.mono Ioc_subset_Icc_self) ?_ (fun t ht => htr t (Ioo_subset_Icc_self ht)) hl hmem
  have h1 : Tendsto h (𝓝[>] a) (𝓝 (h a)) :=
    ((hc a (left_mem_Icc.2 hab.le)).mono Ioc_subset_Icc_self).tendsto.mono_left
      (nhdsWithin_le_of_mem (Ioc_mem_nhdsGT hab))
  have h2 := (continuousAt_sign_of_ne_zero ha).tendsto.comp h1
  rw [nhds_discrete, tendsto_pure] at h2
  exact h2

/-- Let `h` be continuous on `[a, b]`, nonzero at `a` and `b`, with nonzero derivative at each
of its zeros, and let `l` list its zeros in `(a, b)` in increasing order. Then the signs of the
derivative of `h` at consecutive zeros are opposite. -/
theorem isChain_sign_deriv :
    (l.map fun t => SignType.sign (deriv h t)).IsChain (fun x y => y = -x) :=
  (signs_of_list_zeros hab hc ha hb htr hl hmem).1

/-- In the situation of `isChain_sign_deriv`, the sign of the derivative at the first zero is
opposite to the sign of `h a`. -/
theorem head?_sign_deriv :
    ∀ x ∈ (l.map fun t => SignType.sign (deriv h t)).head?, x = -SignType.sign (h a) :=
  (signs_of_list_zeros hab hc ha hb htr hl hmem).2.1

/-- In the situation of `isChain_sign_deriv`, the sign of the derivative at the last zero is
the sign of `h b`. -/
theorem getLast?_sign_deriv :
    ∀ x ∈ (l.map fun t => SignType.sign (deriv h t)).getLast?, x = SignType.sign (h b) :=
  (signs_of_list_zeros hab hc ha hb htr hl hmem).2.2.1

/-- In the situation of `isChain_sign_deriv`, the sign of `h b` is the sign of `h a` if the
number of zeros in `(a, b)` is even, and the opposite sign if it is odd. -/
theorem sign_eq_neg_one_pow_length_mul_sign :
    SignType.sign (h b) = (-1) ^ l.length * SignType.sign (h a) :=
  (signs_of_list_zeros hab hc ha hb htr hl hmem).2.2.2

/-- In the situation of `isChain_sign_deriv`, if `h` has no zero in `(a, b)` then `h a` and
`h b` have the same sign. -/
theorem sign_eq_sign_of_eq_nil (hnil : l = []) : SignType.sign (h b) = SignType.sign (h a) := by
  have key := sign_eq_neg_one_pow_length_mul_sign hab hc ha hb htr hl hmem
  rw [hnil, List.length_nil, pow_zero, one_mul] at key
  exact key

omit hab hc ha hb hl in
/-- The sign of the derivative of `h` at each zero in `(a, b)` is `1` or `-1`. -/
theorem sign_deriv_eq_one_or_neg_one :
    ∀ x ∈ l.map fun t => SignType.sign (deriv h t), x = 1 ∨ x = -1 := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hat, htb, ht0⟩ := (hmem t).1 ht
  have hs : deriv h t ≠ 0 := htr t ⟨hat.le, htb.le⟩ ht0
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · exact Or.inr (sign_neg hneg)
  · exact Or.inl (sign_pos hpos)

end Interval

end TransversalZeros
