/-
Families of surfaces in the symplectisation near their punctures.
-/
import Canon.EmbeddedContact.Index

/-!
# Common points of families of punctured surfaces

Near each puncture the maps of two families of punctured surfaces tend to compact sets at an end of
the line.  If these sets are disjoint for punctures at the same end of the line, then the common
points of the two families form a compact set.

## Main definitions

* `EmbeddedContact.TendsToEnd F p σ C`: near `p` the maps `F t` tend to `C` at the end `σ`.

## Main results

* `EmbeddedContact.isCompact_setOf_mem_and_eq`, `EmbeddedContact.isCompact_setOf_eq`: the common
  points form a compact set.
-/

open Filter Set Topology

namespace EmbeddedContact

variable {M D D' : Type*} [TopologicalSpace M] [TopologicalSpace D] [TopologicalSpace D']
  {F G : ℝ → D → ℝ × M} {H : ℝ → D' → ℝ × M} {p : D} {σ σ' : ℤˣ} {C C' : Set M}

/-- Near the puncture `p` the maps `F t`, for `t` in `[0, 1]`, tend to the set `C` at the end `σ` of
the line, uniformly in `t`. -/
structure TendsToEnd (F : ℝ → D → ℝ × M) (p : D) (σ : ℤˣ) (C : Set M) : Prop where
  height (R : ℝ) : ∀ᶠ z in 𝓝[≠] p, ∀ t ∈ Icc (0 : ℝ) 1, R < ((σ : ℤ) : ℝ) * (F t z).1
  near {N : Set M} (hN : N ∈ 𝓝ˢ C) : ∀ᶠ z in 𝓝[≠] p, ∀ t ∈ Icc (0 : ℝ) 1, (F t z).2 ∈ N

/-- The sign of a number is unique. -/
theorem eq_of_pos_mul {x : ℝ} (h : 0 < ((σ : ℤ) : ℝ) * x) (h' : 0 < ((σ' : ℤ) : ℝ) * x) :
    σ = σ' := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or σ' with rfl | rfl
  all_goals simp at h h' ⊢
  all_goals linarith

/-- Near a puncture and an inner point of another surface there are no common points. -/
theorem TendsToEnd.eventually_ne_of_continuousWithinAt (hF : TendsToEnd F p σ C) {S : Set D'}
    {t₀ : ℝ} {w₀ : D'} (hH : ContinuousWithinAt (fun q : ℝ × D' => H q.1 q.2) (Icc 0 1 ×ˢ S)
      (t₀, w₀)) :
    ∀ᶠ x : ℝ × D × D' in 𝓝 (t₀, p, w₀), x.1 ∈ Icc (0 : ℝ) 1 → x.2.1 ≠ p → x.2.2 ∈ S →
      F x.1 x.2.1 ≠ H x.1 x.2.2 := by
  have h1 : ∀ᶠ q : ℝ × D' in 𝓝[Icc 0 1 ×ˢ S] (t₀, w₀), |(H q.1 q.2).1| < |(H t₀ w₀).1| + 1 :=
    (continuous_fst.abs.continuousAt.comp_continuousWithinAt hH).eventually
      (gt_mem_nhds (lt_add_one _))
  have h2 := (eventually_nhdsWithin_iff.1 (hF.height (|(H t₀ w₀).1| + 1)))
  have h3 : Tendsto (fun x : ℝ × D × D' => (x.1, x.2.2)) (𝓝 (t₀, p, w₀)) (𝓝 (t₀, w₀)) :=
    Continuous.tendsto (by fun_prop) (t₀, p, w₀)
  have h4 : Tendsto (fun x : ℝ × D × D' => x.2.1) (𝓝 (t₀, p, w₀)) (𝓝 p) :=
    Continuous.tendsto (by fun_prop) (t₀, p, w₀)
  filter_upwards [h3.eventually (eventually_nhdsWithin_iff.1 h1), h4.eventually h2]
    with x hx hx' ht hp hS he
  have h5 := hx' hp _ ht
  rw [he] at h5
  have h6 := hx ⟨ht, hS⟩
  have h7 : |((σ : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have h8 := le_abs_self (((σ : ℤ) : ℝ) * (H x.1 x.2.2).1)
  rw [abs_mul, h7, one_mul] at h8
  linarith

/-- Near punctures which tend to disjoint compact sets or to different ends of the line there are no
common points. -/
theorem TendsToEnd.eventually_ne [T2Space M] {p' : D'} (hF : TendsToEnd F p σ C)
    (hH : TendsToEnd H p' σ' C') (hC : IsCompact C) (hC' : IsCompact C')
    (hd : σ = σ' → Disjoint C C') (t₀ : ℝ) :
    ∀ᶠ x : ℝ × D × D' in 𝓝 (t₀, p, p'), x.1 ∈ Icc (0 : ℝ) 1 → x.2.1 ≠ p → x.2.2 ≠ p' →
      F x.1 x.2.1 ≠ H x.1 x.2.2 := by
  have h3 : Tendsto (fun x : ℝ × D × D' => x.2.1) (𝓝 (t₀, p, p')) (𝓝 p) :=
    Continuous.tendsto (by fun_prop) (t₀, p, p')
  have h4 : Tendsto (fun x : ℝ × D × D' => x.2.2) (𝓝 (t₀, p, p')) (𝓝 p') :=
    Continuous.tendsto (by fun_prop) (t₀, p, p')
  by_cases hσ : σ = σ'
  · obtain ⟨N, N', hN, hN', hCN, hCN', hNN⟩ := SeparatedNhds.of_isCompact_isCompact hC hC' (hd hσ)
    filter_upwards [h3.eventually (eventually_nhdsWithin_iff.1 (hF.near (hN.mem_nhdsSet.2 hCN))),
      h4.eventually (eventually_nhdsWithin_iff.1 (hH.near (hN'.mem_nhdsSet.2 hCN')))]
      with x hx hx' ht hp hp' he
    exact disjoint_left.1 hNN (hx hp _ ht) (he ▸ hx' hp' _ ht)
  · filter_upwards [h3.eventually (eventually_nhdsWithin_iff.1 (hF.height 0)),
      h4.eventually (eventually_nhdsWithin_iff.1 (hH.height 0))] with x hx hx' ht hp hp' he
    exact hσ (eq_of_pos_mul (he ▸ hx hp _ ht) (hx' hp' _ ht))

/-- **Common points of two families of punctured surfaces** in a closed set form a compact set, if
there are none near the pairs of punctures. -/
theorem isCompact_setOf_mem_and_eq [T2Space M] [CompactSpace D] [CompactSpace D'] {A : Finset D}
    {A' : Finset D'} (hG : ContinuousOn (fun q : ℝ × D => G q.1 q.2) (Icc 0 1 ×ˢ (A : Set D)ᶜ))
    (hH : ContinuousOn (fun q : ℝ × D' => H q.1 q.2) (Icc 0 1 ×ˢ (A' : Set D')ᶜ))
    {σ : D → ℤˣ} {C : D → Set M} {σ' : D' → ℤˣ} {C' : D' → Set M}
    (hA : ∀ p ∈ A, TendsToEnd G p (σ p) (C p)) (hA' : ∀ p ∈ A', TendsToEnd H p (σ' p) (C' p))
    {S : Set (D × D')} (hS : IsClosed S) (hne : ∀ p ∈ A, ∀ p' ∈ A', ∀ t : ℝ,
      ∀ᶠ x : ℝ × D × D' in 𝓝 (t, p, p'), x.2 ∈ S → x.1 ∈ Icc (0 : ℝ) 1 → x.2.1 ≠ p → x.2.2 ≠ p' →
        G x.1 x.2.1 ≠ H x.1 x.2.2) :
    IsCompact {x : ℝ × D × D' | x.2 ∈ S ∧ x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.1 ∉ A ∧ x.2.2 ∉ A' ∧
      G x.1 x.2.1 = H x.1 x.2.2} := by
  set K := {x : ℝ × D × D' | x.2 ∈ S ∧ x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.1 ∉ A ∧ x.2.2 ∉ A' ∧
    G x.1 x.2.1 = H x.1 x.2.2}
  refine (isCompact_Icc.prod isCompact_univ).of_isClosed_subset (isClosed_of_closure_subset ?_)
    (fun x (hx : x ∈ K) => ⟨hx.2.1, mem_univ _⟩)
  rintro ⟨t, z, w⟩ hq
  have hf : ∃ᶠ x in 𝓝 (t, z, w), x ∈ K := mem_closure_iff_frequently.1 hq
  have ht : t ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_frequently_of_tendsto
    (hf.mono fun x hx => hx.2.1) continuous_fst.continuousAt
  by_cases hz : z ∈ A <;> by_cases hw : w ∈ A'
  · refine absurd ?_ hf
    filter_upwards [hne z hz w hw t] with x hx hxK
    exact hx hxK.1 hxK.2.1 (fun e => hxK.2.2.1 (e ▸ hz)) (fun e => hxK.2.2.2.1 (e ▸ hw))
      hxK.2.2.2.2
  · refine absurd ?_ hf
    filter_upwards [(hA z hz).eventually_ne_of_continuousWithinAt (hH _ ⟨ht, hw⟩)] with x hx hxK
    exact hx hxK.2.1 (fun e => hxK.2.2.1 (e ▸ hz)) hxK.2.2.2.1 hxK.2.2.2.2
  · refine absurd ?_ hf
    have h1 : Tendsto (fun x : ℝ × D × D' => (x.1, x.2.2, x.2.1)) (𝓝 (t, z, w)) (𝓝 (t, w, z)) :=
      Continuous.tendsto (by fun_prop) (t, z, w)
    filter_upwards [h1.eventually
      ((hA' w hw).eventually_ne_of_continuousWithinAt (hG _ ⟨ht, hz⟩))] with x hx hxK
    exact hx hxK.2.1 (fun e => hxK.2.2.2.1 (e ▸ hw)) hxK.2.2.1 hxK.2.2.2.2.symm
  · let Λ : Set (ℝ × D × D') := {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.1 ∉ A ∧ x.2.2 ∉ A'}
    have hG' : ContinuousWithinAt (fun x : ℝ × D × D' => G x.1 x.2.1) Λ (t, z, w) :=
      ContinuousWithinAt.comp (g := fun q : ℝ × D => G q.1 q.2)
        (f := fun x : ℝ × D × D' => (x.1, x.2.1)) (x := (t, z, w)) (hG (t, z) ⟨ht, hz⟩)
        (Continuous.continuousWithinAt (by fun_prop)) fun x hx => ⟨hx.1, hx.2.1⟩
    have hH' : ContinuousWithinAt (fun x : ℝ × D × D' => H x.1 x.2.2) Λ (t, z, w) :=
      ContinuousWithinAt.comp (g := fun q : ℝ × D' => H q.1 q.2)
        (f := fun x : ℝ × D × D' => (x.1, x.2.2)) (x := (t, z, w)) (hH (t, w) ⟨ht, hw⟩)
        (Continuous.continuousWithinAt (by fun_prop)) fun x hx => ⟨hx.1, hx.2.2⟩
    exact ⟨hS.mem_of_frequently_of_tendsto (hf.mono fun x hx => hx.1) continuous_snd.continuousAt,
      ht, hz, hw, tendsto_nhds_unique_of_frequently_eq hG' hH' (frequently_nhdsWithin_iff.2
        (hf.mono fun x hx => ⟨hx.2.2.2.2, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩))⟩

/-- **Common points of two families of punctured surfaces** form a compact set, if the sets to which
the surfaces tend near the punctures are disjoint. -/
theorem isCompact_setOf_eq [T2Space M] [CompactSpace D] [CompactSpace D'] {A : Finset D}
    {A' : Finset D'} (hG : ContinuousOn (fun q : ℝ × D => G q.1 q.2) (Icc 0 1 ×ˢ (A : Set D)ᶜ))
    (hH : ContinuousOn (fun q : ℝ × D' => H q.1 q.2) (Icc 0 1 ×ˢ (A' : Set D')ᶜ))
    {σ : D → ℤˣ} {C : D → Set M} {σ' : D' → ℤˣ} {C' : D' → Set M}
    (hA : ∀ p ∈ A, TendsToEnd G p (σ p) (C p) ∧ IsCompact (C p))
    (hA' : ∀ p ∈ A', TendsToEnd H p (σ' p) (C' p) ∧ IsCompact (C' p))
    (hd : ∀ p ∈ A, ∀ p' ∈ A', σ p = σ' p' → Disjoint (C p) (C' p')) :
    IsCompact {x : ℝ × D × D' | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.1 ∉ A ∧ x.2.2 ∉ A' ∧
      G x.1 x.2.1 = H x.1 x.2.2} := by
  simpa using isCompact_setOf_mem_and_eq hG hH (fun p hp => (hA p hp).1) (fun p hp => (hA' p hp).1)
    isClosed_univ fun p hp p' hp' t => ((hA p hp).1.eventually_ne (hA' p' hp').1 (hA p hp).2
      (hA' p' hp').2 (hd p hp p' hp') t).mono fun x hx _ => hx

end EmbeddedContact
