import Canon.Knot.PrimeLink
import Canon.Lemmas.Knot.LinkingNumber
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Linking numbers of a connected sum of links

The linking number of the component of a connected sum that crosses the plane with another one is
the linking number in the summand of that side, and components on different sides of the plane are
not linked.  So the total linking number of a connected sum is the sum of those of its summands.

## Main results

* `ComplementaryLemmas.ConnectedSumLinking.totalLinkingNumber_eq_add`: total linking numbers add up.
* `ComplementaryLemmas.ConnectedSumLinking.not_isConnectedSum_reorient_hopfLink`: the Hopf link with one
  circle reversed is no connected sum of the Hopf link and a knot: the orientations of the summands
  matter.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.ConnectedSumLinking

open Knot Knot.Link Real

/-- The linking integral of two closed curves does not change when the first is replaced by another
one, provided that the segments between their points miss the second curve. -/
theorem linkingIntegral_eq_of_segment {α α' β : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hα : ContDiff ℝ ∞ α) (hα' : ContDiff ℝ ∞ α') (hβ : ContDiff ℝ ∞ β)
    (pα : Function.Periodic α (2 * π)) (pα' : Function.Periodic α' (2 * π))
    (pβ : Function.Periodic β (2 * π))
    (h : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ s t, (1 - v) • α s + v • α' s ≠ β t) :
    linkingIntegral α β = linkingIntegral α' β := by
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have key := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s => (1 - smoothTransition u) • α s + smoothTransition u • α' s)
    (g₂ := fun _ t => β t)
    (((contDiff_const.sub hσ).smul (hα.comp contDiff_snd)).add
      (hσ.smul (hα'.comp contDiff_snd)) |>.of_le ENat.LEInfty.out)
    ((hβ.comp contDiff_snd).of_le ENat.LEInfty.out)
    (fun u s => by simp only [pα s, pα' s]) (fun _ => pβ)
    (fun u s t => h _ ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩ s t) 0 1
  simpa using key

/-- Two closed curves on different sides of the plane `x = 0` are not linked. -/
theorem linkingIntegral_eq_zero_of_sides {α β : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (pα : Function.Periodic α (2 * π))
    (pβ : Function.Periodic β (2 * π)) (h : ∀ t, (α t) 0 < 0) (h' : ∀ t, 0 < (β t) 0) :
    linkingIntegral α β = 0 := by
  rw [linkingIntegral_eq_of_segment (α' := fun _ => α 0) hα contDiff_const hβ pα
    (fun _ => rfl) pβ fun v hv s t e => ?_]
  · simp [linkingIntegral, GaussLinking.gaussLinking, GaussLinking.gaussIntegrand,
      GaussLinking.det3]
  · have e0 : (1 - v) * (α s) 0 + v * (α 0) 0 = (β t) 0 := congrArg (fun p => p 0) e
    nlinarith [h s, h 0, h' t, hv.1, hv.2]

variable {n₁ n₂ n : ℕ}

/-- Two different components that lie on different sides of the plane `x = 0` have linking
number `0`. -/
theorem linkingNumber_eq_zero_of_sides (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {a b : Fin n}
    (h : ∀ t, (L a t) 0 < 0) (h' : ∀ t, 0 < (L b t) 0) : L.linkingNumber a b = 0 :=
  L.linkingNumber_eq_zero_of_linkingIntegral_eq_zero (linkingIntegral_eq_zero_of_sides
    (L.contDiff a) (L.contDiff b) (L.periodic a) (L.periodic b) h h')

/-- Linking numbers depend on the two curves alone. -/
theorem linkingNumber_congr {l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {l₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {a b : Fin n} {a₁ b₁ : Fin n₁}
    (ha : l a = l₁ a₁) (hb : l b = l₁ b₁) : l.linkingNumber a b = l₁.linkingNumber a₁ b₁ := by
  have h : a = b ↔ a₁ = b₁ :=
    ⟨fun h => (l₁.injective (congrFun (ha.symm.trans ((congrArg l h).trans hb)) 0)).1,
      fun h => (l.injective (congrFun (ha.trans ((congrArg l₁ h).trans hb.symm)) 0)).1⟩
  simp only [linkingNumber, h, ha, hb]

/-- The component of a sum that crosses the plane is linked with a component on the left as the
first summand is. -/
theorem linkingNumber_left {l₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {l₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {i : Fin n} (hs : IsSumPosition (l₁ i₁) (l₂ i₂) (l i))
    {a : Fin n₁} (ha : a ≠ i₁) (h : ∀ t, (l₁ a t) 0 < 0) {j : Fin n} (hj : j ≠ i)
    (e : l j = l₁ a) : l.linkingNumber i j = l₁.linkingNumber i₁ a := by
  obtain ⟨⟨c, hc, h1, h1'⟩, ⟨d, hd, h2, h2'⟩, h3, h4⟩ := hs
  rw [l.linkingNumber_of_ne hj.symm, l₁.linkingNumber_of_ne ha.symm, e,
    linkingIntegral_eq_of_segment (l.contDiff i) (l₁.contDiff i₁) (l₁.contDiff a) (l.periodic i)
      (l₁.periodic i₁) (l₁.periodic a) fun v hv s t e' => ?_]
  rcases le_total (cos s) 0 with hs | hs
  · rw [h4 s hs, ← add_smul, sub_add_cancel, one_smul] at e'
    exact l₁.apply_ne_of_ne ha.symm s t e'
  · have e0 : (1 - v) * (l i s) 0 + v * (l₁ i₁ s) 0 = (l₁ a t) 0 := congrArg (fun p => p 0) e'
    have p1 : 0 ≤ (l₁ i₁ s) 0 := by
      rw [h1 s (hc.trans_le hs)]
      simpa using hs
    have p2 : 0 ≤ (l i s) 0 := by
      rw [h3 s hs]
      rcases hs.eq_or_lt with h0 | h0
      · rw [h2 s (h0 ▸ hd)]
        simpa using hs
      · exact (h2' s h0).le
    nlinarith [h t, hv.1, hv.2, mul_nonneg hv.1 p1, mul_nonneg (sub_nonneg.2 hv.2) p2]

/-- The component of a sum that crosses the plane is linked with a component on the right as the
second summand is. -/
theorem linkingNumber_right {l₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {l₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {i : Fin n} (hs : IsSumPosition (l₁ i₁) (l₂ i₂) (l i))
    {b : Fin n₂} (hb : b ≠ i₂) (h : ∀ t, 0 < (l₂ b t) 0) {j : Fin n} (hj : j ≠ i)
    (e : l j = l₂ b) : l.linkingNumber i j = l₂.linkingNumber i₂ b := by
  obtain ⟨⟨c, hc, h1, h1'⟩, ⟨d, hd, h2, h2'⟩, h3, h4⟩ := hs
  rw [l.linkingNumber_of_ne hj.symm, l₂.linkingNumber_of_ne hb.symm, e,
    linkingIntegral_eq_of_segment (l.contDiff i) (l₂.contDiff i₂) (l₂.contDiff b) (l.periodic i)
      (l₂.periodic i₂) (l₂.periodic b) fun v hv s t e' => ?_]
  rcases le_total 0 (cos s) with hs | hs
  · rw [h3 s hs, ← add_smul, sub_add_cancel, one_smul] at e'
    exact l₂.apply_ne_of_ne hb.symm s t e'
  · have e0 : (1 - v) * (l i s) 0 + v * (l₂ i₂ s) 0 = (l₂ b t) 0 := congrArg (fun p => p 0) e'
    have p1 : (l₂ i₂ s) 0 ≤ 0 := by
      rw [h2 s (hs.trans_lt hd)]
      simpa using hs
    have p2 : (l i s) 0 ≤ 0 := by
      rw [h4 s hs]
      rcases hs.eq_or_lt with h0 | h0
      · rw [h1 s (h0 ▸ hc)]
        simpa using hs
      · exact (h1' s h0).le
    nlinarith [h t, hv.1, hv.2, mul_nonneg hv.1 (neg_nonneg.2 p1),
      mul_nonneg (sub_nonneg.2 hv.2) (neg_nonneg.2 p2)]

/-- Twice the total linking number is the sum of the linking numbers of one component with the
others, taken twice, and of the linking numbers of these others. -/
theorem two_mul_totalLinkingNumber_eq (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    2 * L.totalLinkingNumber = 2 * ∑ a : {a // a ≠ i}, L.linkingNumber i a +
      ∑ a : {a // a ≠ i}, ∑ b : {b // b ≠ i}, L.linkingNumber a b := by
  have h : 2 * L.totalLinkingNumber = ∑ a, ∑ b, L.linkingNumber a b := by
    have e (a b : Fin n) : L.linkingNumber a b =
        (if a < b then L.linkingNumber a b else 0) + if b < a then L.linkingNumber b a else 0 := by
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, h.not_gt]
      · simp
      · simp [h, h.not_gt, L.linkingNumber_symm a b]
    rw [two_mul]
    nth_rw 2 [totalLinkingNumber]
    rw [Finset.sum_comm, totalLinkingNumber]
    simp only [← Finset.sum_add_distrib, ← e]
  rw [h, Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [Fintype.sum_eq_add_sum_subtype_ne (L.linkingNumber _) i, linkingNumber_self,
    Finset.sum_add_distrib, L.linkingNumber_symm _ i]
  ring

/-- **Total linking numbers add up under connected sums.** -/
theorem totalLinkingNumber_eq_add {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L₁.IsConnectedSum L₂ L) :
    L.totalLinkingNumber = L₁.totalLinkingNumber + L₂.totalLinkingNumber := by
  obtain ⟨l₁, l₂, l, i₁, i₂, i, g₁, g₂, g, hs, hl, hr, hall⟩ := h
  rw [← g₁.totalLinkingNumber_eq, ← g₂.totalLinkingNumber_eq, ← g.totalLinkingNumber_eq]
  choose hl f hf hf' using hl
  choose hr k hk hk' using hr
  let φ : {a : Fin n₁ // a ≠ i₁} ⊕ {b : Fin n₂ // b ≠ i₂} → {j : Fin n // j ≠ i} :=
    Sum.elim (fun a => ⟨f a a.2, hf a a.2⟩) fun b => ⟨k b b.2, hk b b.2⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro (a | b) (a' | b') h
      · have e : l₁ a = l₁ a' :=
          (hf' a a.2).symm.trans ((congrArg (fun j => l j.1) h).trans (hf' a' a'.2))
        exact congrArg Sum.inl (Subtype.ext (l₁.injective (congrFun e 0)).1)
      · have e : l₁ a = l₂ b' :=
          (hf' a a.2).symm.trans ((congrArg (fun j => l j.1) h).trans (hk' b' b'.2))
        exact absurd (hl a a.2 0) (e ▸ (hr b' b'.2 0).not_gt)
      · have e : l₂ b = l₁ a' :=
          (hk' b b.2).symm.trans ((congrArg (fun j => l j.1) h).trans (hf' a' a'.2))
        exact absurd (hl a' a'.2 0) (e ▸ (hr b b.2 0).not_gt)
      · have e : l₂ b = l₂ b' :=
          (hk' b b.2).symm.trans ((congrArg (fun j => l j.1) h).trans (hk' b' b'.2))
        exact congrArg Sum.inr (Subtype.ext (l₂.injective (congrFun e 0)).1)
    · rintro ⟨j, hj⟩
      rcases hall j hj with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
      · exact ⟨.inl ⟨a, ha⟩, Subtype.ext (l.injective (congrFun ((hf' a ha).trans e) 0)).1⟩
      · exact ⟨.inr ⟨b, hb⟩, Subtype.ext (l.injective (congrFun ((hk' b hb).trans e) 0)).1⟩
  have e12 (a : {a : Fin n₁ // a ≠ i₁}) (b : {b : Fin n₂ // b ≠ i₂}) :
      l.linkingNumber (f a a.2) (k b b.2) = 0 :=
    linkingNumber_eq_zero_of_sides l (by rw [hf']; exact hl a a.2) (by rw [hk']; exact hr b b.2)
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  rw [mul_add, two_mul_totalLinkingNumber_eq l i, two_mul_totalLinkingNumber_eq l₁ i₁,
    two_mul_totalLinkingNumber_eq l₂ i₂]
  simp only [← hφ.sum_comp, Fintype.sum_sum_type, φ, Sum.elim_inl, Sum.elim_inr, e12,
    linkingNumber_symm l (k _ _) (f _ _), Finset.sum_const_zero, add_zero, zero_add,
    linkingNumber_congr (hf' _ _) (hf' _ _), linkingNumber_congr (hk' _ _) (hk' _ _),
    fun a : {a : Fin n₁ // a ≠ i₁} => linkingNumber_left hs a.2 (hl a a.2) (hf a a.2) (hf' a a.2),
    fun b : {b : Fin n₂ // b ≠ i₂} => linkingNumber_right hs b.2 (hr b b.2) (hk b b.2) (hk' b b.2)]
  ring

/-- The Hopf link, whose circles have linking number `-1`, becomes another link when one of its
circles is reversed, and this is no connected sum of the Hopf link and a knot. -/
theorem not_isConnectedSum_reorient_hopfLink {ε : Fin 2 → Bool} (hε : ε 0 ≠ ε 1)
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ hopfLink.IsConnectedSum K (hopfLink.reorient ε) := by
  intro h
  have e := totalLinkingNumber_eq_add h
  simp [totalLinkingNumber, Fin.sum_univ_two, linkingNumber_reorient_of_ne _ hε,
    linkingNumber_hopfLink] at e

end ComplementaryLemmas.ConnectedSumLinking
