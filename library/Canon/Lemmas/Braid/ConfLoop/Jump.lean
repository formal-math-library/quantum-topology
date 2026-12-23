/-
The word read by a loop of configurations while one strand jumps over resting strands.
-/
import Canon.Lemmas.Braid.ClosedBraid.OfConfLoop
import Canon.Lemmas.Braid.ClosedBraid.PathLoop

/-!
# Jumps in a loop of configurations

A loop of configurations (`Braid.IsConfLoop`) reads a braid word when its strands keep their
radial order except at isolated crossings (`Braid.ReadsOn`).  This file reads the word of a
*jump*: all strands but one rest at their heights, and the remaining strand rises or descends
monotonically past some of them, being outside a resting strand as long as it is not higher
and inside it once it is higher.

## Main results

* `Braid.slots_eq_of_order`: the numbering of the strands by slots is determined by the radial
  order.
* `Braid.readsOn_singleton_of_pass`: two neighbouring strands that pass each other once read
  one letter.
* `Braid.exists_readsOn_of_jump_up`, `Braid.exists_readsOn_of_jump_down`: a strand in the slot
  `p` that jumps upwards over `k` strands reads `(p, false), …, (p + k - 1, false)`, and one
  that jumps downwards reads `(p - 1, true), …, (p - k, true)`.
* `Braid.ConfHomotopic.shear`: a loop of configurations is homotopic to its image under a
  shear of the half-plane that keeps the heights.
* `Braid.ReadsOn.trans_trans_eq_strandPerm`: a loop homotopic to a loop which reads the word
  `w` over a full turn permutes its strands, numbered by their slots, as `w` does.
* `Braid.ReadsOn.exists_isClosedBraidFrom_isotopic`: a link that winds around the axis along a
  loop homotopic to a loop which reads the word `w` over a full turn is isotopic to a closed
  braid of `w`, and its components start in the slots of the strands on which they start.
-/

open scoped Manifold ContDiff

namespace Braid

variable {A : Type*} {N : ℕ}

/-- Two numberings of the strands by slots that both describe the strict radial order
of the same radii are equal. -/
theorem slots_eq_of_order {f : A → ℝ} {e e' : A ≃ Fin N}
    (h : ∀ a b, e a < e b → f b < f a) (h' : ∀ a b, e' a < e' b → f b < f a) : e = e' := by
  have hmono : StrictMono fun i : Fin N => e' (e.symm i) := by
    intro i j hij
    have h1 : f (e.symm j) < f (e.symm i) := h _ _ (by simpa using hij)
    rcases lt_trichotomy (e' (e.symm i)) (e' (e.symm j)) with hlt | heq | hgt
    · exact hlt
    · rw [e'.injective heq] at h1
      exact absurd h1 (lt_irrefl _)
    · exact absurd (h' _ _ hgt) (not_lt.2 h1.le)
  ext a
  have h2 : (fun i : Fin N => e' (e.symm i)) (e a) = e a :=
    le_antisymm hmono.apply_le hmono.le_apply
  simp only [Equiv.symm_apply_apply] at h2
  rw [h2]

/-- One crossing.  The strands `x`, `y` are in the neighbouring slots `i`, `i + 1`.  Up to
the angle `t` they are in their radial order, from `t` to `s` they are in the vertical order of
the letter `l = (i, b)`, from `s` on they are in the opposite radial order; all other pairs of
strands keep their radial order.  Then the loop reads the one-letter word `[l]`. -/
theorem readsOn_singleton_of_pass {r z : A → ℝ → ℝ} {e : A ≃ Fin N} (l : Fin (N - 1) × Bool)
    (x y : A) (hx : (e x : ℕ) = l.1) (hy : (e y : ℕ) = l.1 + 1) {α t s β : ℝ}
    (hαt : α < t) (hts : t < s) (hsβ : s < β)
    (hother : ∀ θ ∈ Set.Icc α β, ∀ a b, e a < e b → ¬(a = x ∧ b = y) → r b θ < r a θ)
    (hbefore : ∀ θ ∈ Set.Icc α t, r y θ < r x θ)
    (hduring : ∀ θ ∈ Set.Icc t s, if l.2 then z x θ < z y θ else z y θ < z x θ)
    (hafter : ∀ θ ∈ Set.Icc s β, r x θ < r y θ) :
    ReadsOn r z [l] e α β := by
  refine ⟨t, s, hαt, hts, hsβ, fun θ hθ a b hab => ?_, fun θ hθ => ⟨fun a b hab hn => ?_,
    fun a b ha hb => ?_⟩, hsβ, fun θ hθ => ?_⟩
  · by_cases hc : a = x ∧ b = y
    · rw [hc.1, hc.2]
      exact hbefore θ hθ
    · exact hother θ ⟨hθ.1, hθ.2.trans (hts.le.trans hsβ.le)⟩ a b hab hc
  · refine hother θ ⟨hαt.le.trans hθ.1, hθ.2.trans hsβ.le⟩ a b hab fun hc => hn ?_
    rw [hc.1, hc.2]
    exact ⟨hx, hy⟩
  · obtain rfl : a = x := e.injective (Fin.ext (ha.trans hx.symm))
    obtain rfl : b = y := e.injective (Fin.ext (hb.trans hy.symm))
    exact hduring θ hθ
  · exact order_slotSwap (f := fun a => r a θ) l.1 x y hx hy
      (hother θ ⟨(hαt.trans hts).le.trans hθ.1, hθ.2⟩) (hafter θ hθ)

/-! ### Jumps -/

/-- The order of the strands at the start of a jump.  The strands other than `a₀` rest at the
heights `h`, at least `1` apart; each of them is either not lower than the height `z₀` of `a₀`
or lower by at least `1 / 2`; the resting strands are ordered radially by their heights, and
`a₀` is outside the strands of the first kind and inside those of the second kind.  If the
slots `e` describe the radial order, then the resting strands are numbered from the lowest, the
strands after `a₀` are of the first kind and the strands before `a₀` of the second kind. -/
private theorem jump_order {ρ : A → ℝ} {z₀ : ℝ} (a₀ : A) (h : A → ℝ) {e : A ≃ Fin N}
    (hsep : ∀ b b', b ≠ a₀ → b' ≠ a₀ → b ≠ b' → 1 ≤ |h b - h b'|)
    (hstart : ∀ b, b ≠ a₀ → z₀ ≤ h b ∨ h b + 1 / 2 ≤ z₀)
    (hslot : ∀ a b, e a < e b → ρ b < ρ a)
    (hrest : ∀ b b', b ≠ a₀ → b' ≠ a₀ → h b < h b' → ρ b' < ρ b)
    (hlow : ∀ b, b ≠ a₀ → z₀ ≤ h b → ρ b < ρ a₀)
    (hhigh : ∀ b, b ≠ a₀ → h b + 1 / 2 ≤ z₀ → ρ a₀ < ρ b) :
    (∀ b b', b ≠ a₀ → b' ≠ a₀ → e b < e b' → h b < h b') ∧
      (∀ b, b ≠ a₀ → e a₀ < e b → z₀ ≤ h b) ∧ ∀ b, b ≠ a₀ → e b < e a₀ → h b + 1 / 2 ≤ z₀ := by
  refine ⟨fun b b' hb hb' hlt => ?_, fun b hb hlt => ?_, fun b hb hlt => ?_⟩
  · have hne : b ≠ b' := fun hh => by rw [hh] at hlt; exact lt_irrefl _ hlt
    have h1 := hslot b b' hlt
    by_contra hcon
    have h2 := hsep b b' hb hb' hne
    have h3 : h b' < h b := by
      rcases lt_or_eq_of_le (not_lt.1 hcon) with h4 | h4
      · exact h4
      · rw [h4, sub_self, abs_zero] at h2
        linarith
    linarith [hrest b' b hb' hb h3]
  · rcases hstart b hb with h1 | h1
    · exact h1
    · linarith [hhigh b hb h1, hslot a₀ b hlt]
  · rcases hstart b hb with h1 | h1
    · linarith [hlow b hb h1, hslot b a₀ hlt]
    · exact h1

/-- The word read while a strand rises: the inductive statement, in which the strand `a₀` has
already reached an angle `α` at which every resting strand is either not lower than `a₀` or
lower by at least `1 / 2`, and `k` strands remain to be passed. -/
private theorem exists_readsOn_of_jump_up_aux {r z : A → ℝ → ℝ} (a₀ : A) (h : A → ℝ) {β : ℝ}
    (hr : ∀ a, Continuous (r a)) (hz : Continuous (z a₀))
    (hsep : ∀ b b', b ≠ a₀ → b' ≠ a₀ → b ≠ b' → 1 ≤ |h b - h b'|)
    (hend : ∀ b, b ≠ a₀ → z a₀ β ≤ h b ∨ h b + 1 / 2 < z a₀ β) :
    ∀ (k : ℕ) (α : ℝ) (e : A ≃ Fin N), α < β → MonotoneOn (z a₀) (Set.Icc α β) →
      (∀ b, b ≠ a₀ → z a₀ α ≤ h b ∨ h b + 1 / 2 ≤ z a₀ α) →
      (∀ a b, e a < e b → r b α < r a α) →
      (∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → z b θ = h b) →
      (∀ θ ∈ Set.Icc α β, ∀ b b', b ≠ a₀ → b' ≠ a₀ → h b < h b' → r b' θ < r b θ) →
      (∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → z a₀ θ ≤ h b → r b θ < r a₀ θ) →
      (∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → h b + 1 / 2 ≤ z a₀ θ → r a₀ θ < r b θ) →
      Set.ncard {b | b ≠ a₀ ∧ z a₀ α ≤ h b ∧ h b < z a₀ β} = k →
      ∃ w : List (Fin (N - 1) × Bool),
        w.map (fun l => ((l.1 : ℕ), l.2)) =
          (List.range k).map (fun c => ((e a₀ : ℕ) + c, false)) ∧
        ReadsOn r z w e α β := by
  intro k
  induction k with
  | zero =>
    intro α e hαβ hmono hstart hslot hzrest hrest hlow hhigh hcard
    have hfin : Finite A := Finite.of_equiv _ e.symm
    have hαm : α ∈ Set.Icc α β := ⟨le_rfl, hαβ.le⟩
    obtain ⟨F1, F2, F3⟩ := jump_order a₀ h hsep hstart hslot (hrest α hαm) (hlow α hαm)
      (hhigh α hαm)
    have hS : {b | b ≠ a₀ ∧ z a₀ α ≤ h b ∧ h b < z a₀ β} = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).1 hcard
    refine ⟨[], rfl, hαβ, fun θ hθ a b hab => ?_⟩
    have hzθα : z a₀ α ≤ z a₀ θ := hmono hαm hθ hθ.1
    have hzθβ : z a₀ θ ≤ z a₀ β := hmono hθ ⟨hαβ.le, le_rfl⟩ hθ.2
    by_cases ha : a = a₀
    · have hb : b ≠ a₀ := fun hb => by rw [ha, hb] at hab; exact lt_irrefl _ hab
      rw [ha] at hab ⊢
      have h1 := F2 b hb hab
      have h2 : ¬ h b < z a₀ β := fun h3 => by
        have h4 : b ∈ ({b | b ≠ a₀ ∧ z a₀ α ≤ h b ∧ h b < z a₀ β} : Set A) := ⟨hb, h1, h3⟩
        rw [hS] at h4
        exact h4
      exact hlow θ hθ b hb (hzθβ.trans (not_lt.1 h2))
    · by_cases hb : b = a₀
      · rw [hb] at hab ⊢
        exact hhigh θ hθ a ha ((F3 a ha hab).trans hzθα)
      · exact hrest θ hθ a b ha hb (F1 a b ha hb hab)
  | succ k ih =>
    intro α e hαβ hmono hstart hslot hzrest hrest hlow hhigh hcard
    have hfin : Finite A := Finite.of_equiv _ e.symm
    have hαm : α ∈ Set.Icc α β := ⟨le_rfl, hαβ.le⟩
    have hβm : β ∈ Set.Icc α β := ⟨hαβ.le, le_rfl⟩
    obtain ⟨F1, F2, F3⟩ := jump_order a₀ h hsep hstart hslot (hrest α hαm) (hlow α hαm)
      (hhigh α hαm)
    -- the lowest strand that remains to be passed
    have hSne : {b | b ≠ a₀ ∧ z a₀ α ≤ h b ∧ h b < z a₀ β}.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), hcard]
      exact Nat.succ_pos k
    obtain ⟨b₁, hb₁S, hb₁min⟩ := Set.exists_min_image _ h (Set.toFinite _) hSne
    obtain ⟨hb₁, hb₁α, hb₁β⟩ := id hb₁S
    have hb₁β' : h b₁ + 1 / 2 < z a₀ β := by
      rcases hend b₁ hb₁ with h1 | h1
      · exact absurd hb₁β (not_lt.2 h1)
      · exact h1
    -- the other strands that have not been passed are at least `1` above it, or are not passed
    have hhi : ∀ b, b ≠ a₀ → b ≠ b₁ → z a₀ α ≤ h b → h b₁ + 1 ≤ h b ∨ z a₀ β ≤ h b := by
      intro b hb hbb hbα
      by_cases hbβ : h b < z a₀ β
      · left
        have h1 := hb₁min b ⟨hb, hbα, hbβ⟩
        have h2 := hsep b₁ b hb₁ hb (Ne.symm hbb)
        rw [abs_of_nonpos (by linarith)] at h2
        linarith
      · exact Or.inr (not_lt.1 hbβ)
    -- it is in the slot after that of `a₀`
    have hlt : e a₀ < e b₁ := by
      rcases lt_trichotomy (e a₀) (e b₁) with h1 | h1 | h1
      · exact h1
      · exact absurd (e.injective h1).symm hb₁
      · linarith [F3 b₁ hb₁ h1]
    have hsucc : (e a₀ : ℕ) + 1 = e b₁ := by
      by_contra hcon
      have hlt' : (e a₀ : ℕ) + 1 < e b₁ := by
        have := Fin.lt_def.1 hlt
        omega
      obtain ⟨c, hec⟩ : ∃ c, (e c : ℕ) = (e a₀ : ℕ) + 1 :=
        ⟨e.symm ⟨(e a₀ : ℕ) + 1, hlt'.trans (e b₁).isLt⟩, by simp⟩
      have h1 : e a₀ < e c := by rw [Fin.lt_def, hec]; omega
      have h2 : e c < e b₁ := by rw [Fin.lt_def, hec]; exact hlt'
      have hca : c ≠ a₀ := fun hh => by rw [hh] at h1; exact lt_irrefl _ h1
      have h3 := F2 c hca h1
      have h4 := F1 c b₁ hca hb₁ h2
      linarith [hb₁min c ⟨hca, h3, h4.trans hb₁β⟩]
    have hp : (e a₀ : ℕ) < N - 1 := by
      have := (e b₁).isLt
      omega
    -- the last angle at which `a₀` is not higher than `b₁`
    have hTc : IsCompact (Set.Icc α β ∩ {θ | z a₀ θ ≤ h b₁}) :=
      isCompact_Icc.inter_right (isClosed_le hz continuous_const)
    have hθsT := hTc.sSup_mem ⟨α, hαm, hb₁α⟩
    have hθsub : ∀ θ ∈ Set.Icc α β ∩ {θ | z a₀ θ ≤ h b₁},
        θ ≤ sSup (Set.Icc α β ∩ {θ | z a₀ θ ≤ h b₁}) := fun θ hθ => le_csSup hTc.bddAbove hθ
    generalize sSup (Set.Icc α β ∩ {θ | z a₀ θ ≤ h b₁}) = θs at hθsT hθsub
    obtain ⟨hθsm, hθsle⟩ := hθsT
    have hθsle' : z a₀ θs ≤ h b₁ := hθsle
    have hθsβ : θs < β := by
      rcases lt_or_eq_of_le hθsm.2 with h1 | h1
      · exact h1
      · rw [h1] at hθsle'
        linarith
    have hgt : ∀ θ, θs < θ → θ ≤ β → h b₁ < z a₀ θ := by
      intro θ h1 h2
      by_contra hcon
      exact absurd (hθsub θ ⟨⟨hθsm.1.trans h1.le, h2⟩, not_lt.1 hcon⟩) (not_le.2 h1)
    -- an angle at which `a₀` is higher than `b₁` by `1 / 2`
    obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ : h b₁ + 1 / 2 ∈ z a₀ '' Set.Ioo θs β :=
      intermediate_value_Ioo hθsβ.le hz.continuousOn ⟨by linarith, hb₁β'⟩
    -- an angle in between up to which `a₀` is outside `b₁`
    have hrad : r b₁ θs < r a₀ θs := hlow θs hθsm b₁ hb₁ hθsle'
    obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, ∀ θ, |θ - θs| < δ → r b₁ θ < r a₀ θ := by
      have hc : ContinuousAt (fun θ => r a₀ θ - r b₁ θ) θs := ((hr a₀).sub (hr b₁)).continuousAt
      have hev := hc.eventually (lt_mem_nhds (show (0 : ℝ) < r a₀ θs - r b₁ θs by linarith))
      obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
      exact ⟨δ, hδ, fun θ hθ => by
        have := hδ' (show dist θ θs < δ by rwa [Real.dist_eq])
        linarith⟩
    obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t, θs < t ∧ t < s ∧ t - θs < δ :=
      ⟨θs + min δ (s - θs) / 2, by linarith [lt_min hδ (show 0 < s - θs by linarith)],
        by linarith [min_le_right δ (s - θs), lt_min hδ (show 0 < s - θs by linarith)],
        by linarith [min_le_left δ (s - θs), lt_min hδ (show 0 < s - θs by linarith)]⟩
    -- an angle after it at which `a₀` is not yet higher than `b₁` by `1`
    obtain ⟨δ', hδ', hδz⟩ : ∃ δ' > 0, ∀ θ, |θ - s| < δ' → z a₀ θ < h b₁ + 1 := by
      have hev := hz.continuousAt.eventually
        (gt_mem_nhds (show z a₀ s < h b₁ + 1 by linarith))
      obtain ⟨δ', hδ', hδ''⟩ := Metric.eventually_nhds_iff.1 hev
      exact ⟨δ', hδ', fun θ hθ => hδ'' (show dist θ s < δ' by rwa [Real.dist_eq])⟩
    obtain ⟨γ, hγ1, hγ2, hγ3⟩ : ∃ γ, s < γ ∧ γ < β ∧ z a₀ γ < h b₁ + 1 := by
      have hm := lt_min hδ' (show 0 < β - s by linarith)
      refine ⟨s + min δ' (β - s) / 2, by linarith, by linarith [min_le_right δ' (β - s)],
        hδz _ ?_⟩
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith [min_le_left δ' (β - s)]
    have hγm : γ ∈ Set.Icc α β := ⟨by linarith [hθsm.1], hγ2.le⟩
    have hsm : s ∈ Set.Icc α β := ⟨by linarith [hθsm.1], hs2.le⟩
    have hsub : Set.Icc α γ ⊆ Set.Icc α β := Set.Icc_subset_Icc_right hγ2.le
    have hsub' : Set.Icc γ β ⊆ Set.Icc α β := Set.Icc_subset_Icc_left hγm.1
    have hzγ : h b₁ + 1 / 2 ≤ z a₀ γ := by
      rw [← hs]
      exact hmono hsm hγm hγ1.le
    -- all pairs of strands other than `a₀`, `b₁` keep their order up to `γ`
    have hother : ∀ θ ∈ Set.Icc α γ, ∀ a b, e a < e b → ¬(a = a₀ ∧ b = b₁) →
        r b θ < r a θ := by
      intro θ hθ a b hab hn
      have hθ' := hsub hθ
      have hzθα : z a₀ α ≤ z a₀ θ := hmono hαm hθ' hθ.1
      have hzθγ : z a₀ θ ≤ z a₀ γ := hmono hθ' hγm hθ.2
      have hzθβ : z a₀ θ ≤ z a₀ β := hmono hθ' hβm hθ'.2
      by_cases ha : a = a₀
      · have hb : b ≠ a₀ := fun hb => by rw [ha, hb] at hab; exact lt_irrefl _ hab
        have hbb : b ≠ b₁ := fun hbb => hn ⟨ha, hbb⟩
        rw [ha] at hab ⊢
        refine hlow θ hθ' b hb ?_
        rcases hhi b hb hbb (F2 b hb hab) with h1 | h1
        · linarith
        · linarith
      · by_cases hb : b = a₀
        · rw [hb] at hab ⊢
          exact hhigh θ hθ' a ha ((F3 a ha hab).trans hzθα)
        · exact hrest θ hθ' a b ha hb (F1 a b ha hb hab)
    -- the letter of `b₁`
    have hread : ReadsOn r z [((⟨(e a₀ : ℕ), hp⟩ : Fin (N - 1)), false)] e α γ := by
      refine readsOn_singleton_of_pass (⟨(e a₀ : ℕ), hp⟩, false) a₀ b₁ rfl hsucc.symm
        (hθsm.1.trans_lt ht1) ht2 hγ1 hother (fun θ hθ => ?_) (fun θ hθ => ?_)
        (fun θ hθ => ?_)
      · rcases le_or_gt θ θs with h1 | h1
        · have hθm : θ ∈ Set.Icc α β := ⟨hθ.1, by linarith⟩
          exact hlow θ hθm b₁ hb₁ ((hmono hθm hθsm h1).trans hθsle')
        · exact hδr θ (by rw [abs_of_pos (by linarith)]; linarith [hθ.2])
      · have hθm : θ ∈ Set.Icc α β := ⟨by linarith [hθ.1, hθsm.1], by linarith [hθ.2]⟩
        show z b₁ θ < z a₀ θ
        rw [hzrest θ hθm b₁ hb₁]
        exact hgt θ (by linarith [hθ.1]) hθm.2
      · have hθm : θ ∈ Set.Icc α β := ⟨by linarith [hθ.1, hsm.1], by linarith [hθ.2]⟩
        refine hhigh θ hθm b₁ hb₁ ?_
        rw [← hs]
        exact hmono hsm hθm hθ.1
    -- the strands that remain
    have hcard' : Set.ncard {b | b ≠ a₀ ∧ z a₀ γ ≤ h b ∧ h b < z a₀ β} = k := by
      have hset : {b | b ≠ a₀ ∧ z a₀ γ ≤ h b ∧ h b < z a₀ β} =
          {b | b ≠ a₀ ∧ z a₀ α ≤ h b ∧ h b < z a₀ β} \ {b₁} := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hb, h1, h2⟩
          refine ⟨⟨hb, (hmono hαm hγm hγm.1).trans h1, h2⟩, fun hbb => ?_⟩
          rw [hbb] at h1
          linarith
        · rintro ⟨⟨hb, h1, h2⟩, hbb⟩
          refine ⟨hb, ?_, h2⟩
          rcases hhi b hb hbb h1 with h3 | h3
          · linarith
          · linarith
      rw [hset, Set.ncard_sdiff_singleton_of_mem hb₁S, hcard]
      rfl
    have hstart' : ∀ b, b ≠ a₀ → z a₀ γ ≤ h b ∨ h b + 1 / 2 ≤ z a₀ γ := by
      intro b hb
      by_cases hbb : b = b₁
      · rw [hbb]
        exact Or.inr hzγ
      · rcases hstart b hb with h1 | h1
        · left
          rcases hhi b hb hbb h1 with h3 | h3
          · linarith
          · exact (hmono hγm hβm hγm.2).trans h3
        · exact Or.inr (h1.trans (hmono hαm hγm hγm.1))
    have hslot' := order_slotSwap (f := fun a => r a γ) (⟨(e a₀ : ℕ), hp⟩ : Fin (N - 1)) a₀ b₁
      rfl hsucc.symm (hother γ ⟨hγm.1, le_rfl⟩) (hhigh γ hγm b₁ hb₁ hzγ)
    obtain ⟨w', hw', hread'⟩ := ih γ (e.trans (slotSwap ⟨(e a₀ : ℕ), hp⟩)) hγ2
      (hmono.mono hsub') hstart' hslot' (fun θ hθ => hzrest θ (hsub' hθ))
      (fun θ hθ => hrest θ (hsub' hθ)) (fun θ hθ => hlow θ (hsub' hθ))
      (fun θ hθ => hhigh θ (hsub' hθ)) hcard'
    refine ⟨(⟨(e a₀ : ℕ), hp⟩, false) :: w', ?_, hread.append hread'⟩
    have hval : ((e.trans (slotSwap ⟨(e a₀ : ℕ), hp⟩) a₀ : Fin N) : ℕ) = (e a₀ : ℕ) + 1 := by
      rw [slotSwap_trans_val]
      simp
    rw [List.map_cons, hw', hval, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl (List.map_congr_left fun c _ => ?_)
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    omega

/-- A strand jumps upwards.  Over the angles from `α` to `β` every strand `b ≠ a₀` rests at
the height `h b`, and the strand `a₀` rises monotonically from the height `h a₀` to a height
that is at least `1` away from the heights of the other strands; the heights `h` are at least
`1` apart and the slots `e` number the strands from the lowest.  Radially, the resting strands
are ordered by their heights (the lower, the further out); the moving strand is outside a
resting strand as long as it is not higher, and inside it once it is higher by `1 / 2`.  Then
the loop reads the word `(p, false), (p + 1, false), …, (p + k - 1, false)`, where `p` is the
slot of `a₀` and `k` is the number of strands that it passes. -/
theorem exists_readsOn_of_jump_up {r z : A → ℝ → ℝ} {e : A ≃ Fin N} (a₀ : A) (h : A → ℝ)
    {α β : ℝ} (hαβ : α < β) (hr : ∀ a, Continuous (r a)) (hz : Continuous (z a₀))
    (hmono : MonotoneOn (z a₀) (Set.Icc α β)) (hstart : z a₀ α = h a₀)
    (hsep : ∀ a b, a ≠ b → 1 ≤ |h a - h b|) (he : ∀ a b, e a < e b ↔ h a < h b)
    (hend : ∀ b, b ≠ a₀ → 1 ≤ |z a₀ β - h b|)
    (hzrest : ∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → z b θ = h b)
    (hrest : ∀ θ ∈ Set.Icc α β, ∀ b b', b ≠ a₀ → b' ≠ a₀ → h b < h b' → r b' θ < r b θ)
    (hlow : ∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → z a₀ θ ≤ h b → r b θ < r a₀ θ)
    (hhigh : ∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → h b + 1 / 2 ≤ z a₀ θ → r a₀ θ < r b θ) :
    ∃ w : List (Fin (N - 1) × Bool),
      w.map (fun l => ((l.1 : ℕ), l.2)) =
        (List.range (Set.ncard {b | h a₀ < h b ∧ h b < z a₀ β})).map
          (fun c => ((e a₀ : ℕ) + c, false)) ∧
      ReadsOn r z w e α β := by
  have hαm : α ∈ Set.Icc α β := ⟨le_rfl, hαβ.le⟩
  have hset : {b | h a₀ < h b ∧ h b < z a₀ β} =
      {b | b ≠ a₀ ∧ z a₀ α ≤ h b ∧ h b < z a₀ β} := by
    ext b
    simp only [Set.mem_ofPred_eq]
    rw [hstart]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun hb => by rw [hb] at h1; exact lt_irrefl _ h1, h1.le, h2⟩
    · rintro ⟨hb, h1, h2⟩
      refine ⟨lt_of_le_of_ne h1 fun heq => ?_, h2⟩
      have h3 := hsep a₀ b (Ne.symm hb)
      rw [heq, sub_self, abs_zero] at h3
      linarith
  rw [hset]
  refine exists_readsOn_of_jump_up_aux a₀ h hr hz (fun b b' _ _ hbb => hsep b b' hbb)
    (fun b hb => ?_) _ α e hαβ hmono (fun b hb => ?_) (fun a b hab => ?_) hzrest hrest hlow
    hhigh rfl
  · rcases le_abs'.1 (hend b hb) with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rw [hstart]
    rcases le_abs'.1 (hsep a₀ b (Ne.symm hb)) with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · have hh := (he a b).1 hab
    by_cases ha : a = a₀
    · have hb : b ≠ a₀ := fun hb => by rw [ha, hb] at hh; exact lt_irrefl _ hh
      rw [ha] at hh ⊢
      exact hlow α hαm b hb (by rw [hstart]; exact hh.le)
    · by_cases hb : b = a₀
      · rw [hb] at hh ⊢
        refine hhigh α hαm a ha ?_
        rw [hstart]
        rcases le_abs'.1 (hsep a₀ a (Ne.symm ha)) with h1 | h1
        · linarith
        · linarith
      · exact hrest α hαm a b ha hb hh

/-- The word read while a strand descends: the inductive statement, in which the strand `a₀`
has already reached an angle `α` at which every resting strand is either not lower than `a₀`
or lower by at least `1 / 2`, and `k` strands remain to be passed. -/
private theorem exists_readsOn_of_jump_down_aux {r z : A → ℝ → ℝ} (a₀ : A) (h : A → ℝ) {β : ℝ}
    (hr : ∀ a, Continuous (r a)) (hz : Continuous (z a₀))
    (hsep : ∀ b b', b ≠ a₀ → b' ≠ a₀ → b ≠ b' → 1 ≤ |h b - h b'|)
    (hend : ∀ b, b ≠ a₀ → z a₀ β < h b ∨ h b + 1 / 2 ≤ z a₀ β) :
    ∀ (k : ℕ) (α : ℝ) (e : A ≃ Fin N), α < β → AntitoneOn (z a₀) (Set.Icc α β) →
      (∀ b, b ≠ a₀ → z a₀ α ≤ h b ∨ h b + 1 / 2 ≤ z a₀ α) →
      (∀ a b, e a < e b → r b α < r a α) →
      (∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → z b θ = h b) →
      (∀ θ ∈ Set.Icc α β, ∀ b b', b ≠ a₀ → b' ≠ a₀ → h b < h b' → r b' θ < r b θ) →
      (∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → z a₀ θ ≤ h b → r b θ < r a₀ θ) →
      (∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → h b + 1 / 2 ≤ z a₀ θ → r a₀ θ < r b θ) →
      Set.ncard {b | b ≠ a₀ ∧ h b + 1 / 2 ≤ z a₀ α ∧ z a₀ β < h b} = k →
      ∃ w : List (Fin (N - 1) × Bool),
        w.map (fun l => ((l.1 : ℕ), l.2)) =
          (List.range k).map (fun c => ((e a₀ : ℕ) - 1 - c, true)) ∧
        ReadsOn r z w e α β := by
  intro k
  induction k with
  | zero =>
    intro α e hαβ hmono hstart hslot hzrest hrest hlow hhigh hcard
    have hfin : Finite A := Finite.of_equiv _ e.symm
    have hαm : α ∈ Set.Icc α β := ⟨le_rfl, hαβ.le⟩
    obtain ⟨F1, F2, F3⟩ := jump_order a₀ h hsep hstart hslot (hrest α hαm) (hlow α hαm)
      (hhigh α hαm)
    have hS : {b | b ≠ a₀ ∧ h b + 1 / 2 ≤ z a₀ α ∧ z a₀ β < h b} = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).1 hcard
    refine ⟨[], rfl, hαβ, fun θ hθ a b hab => ?_⟩
    have hzθα : z a₀ θ ≤ z a₀ α := hmono hαm hθ hθ.1
    have hzθβ : z a₀ β ≤ z a₀ θ := hmono hθ ⟨hαβ.le, le_rfl⟩ hθ.2
    by_cases ha : a = a₀
    · have hb : b ≠ a₀ := fun hb => by rw [ha, hb] at hab; exact lt_irrefl _ hab
      rw [ha] at hab ⊢
      exact hlow θ hθ b hb (hzθα.trans (F2 b hb hab))
    · by_cases hb : b = a₀
      · rw [hb] at hab ⊢
        have h1 := F3 a ha hab
        refine hhigh θ hθ a ha ?_
        rcases hend a ha with h2 | h2
        · have h4 : a ∈ ({b | b ≠ a₀ ∧ h b + 1 / 2 ≤ z a₀ α ∧ z a₀ β < h b} : Set A) :=
            ⟨ha, h1, h2⟩
          rw [hS] at h4
          exact absurd h4 (Set.notMem_empty a)
        · exact h2.trans hzθβ
      · exact hrest θ hθ a b ha hb (F1 a b ha hb hab)
  | succ k ih =>
    intro α e hαβ hmono hstart hslot hzrest hrest hlow hhigh hcard
    have hfin : Finite A := Finite.of_equiv _ e.symm
    have hαm : α ∈ Set.Icc α β := ⟨le_rfl, hαβ.le⟩
    have hβm : β ∈ Set.Icc α β := ⟨hαβ.le, le_rfl⟩
    obtain ⟨F1, F2, F3⟩ := jump_order a₀ h hsep hstart hslot (hrest α hαm) (hlow α hαm)
      (hhigh α hαm)
    -- the highest strand that remains to be passed
    have hSne : {b | b ≠ a₀ ∧ h b + 1 / 2 ≤ z a₀ α ∧ z a₀ β < h b}.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), hcard]
      exact Nat.succ_pos k
    obtain ⟨b₁, hb₁S, hb₁max⟩ := Set.exists_max_image _ h (Set.toFinite _) hSne
    obtain ⟨hb₁, hb₁α, hb₁β⟩ := id hb₁S
    -- the other strands below `a₀` are at least `1` below it, or are not passed
    have hlo : ∀ b, b ≠ a₀ → b ≠ b₁ → h b + 1 / 2 ≤ z a₀ α →
        h b + 1 ≤ h b₁ ∨ h b + 1 / 2 ≤ z a₀ β := by
      intro b hb hbb hbα
      rcases hend b hb with hbβ | hbβ
      · left
        have h1 := hb₁max b ⟨hb, hbα, hbβ⟩
        have h2 := hsep b₁ b hb₁ hb (Ne.symm hbb)
        rw [abs_of_nonneg (by linarith)] at h2
        linarith
      · exact Or.inr hbβ
    -- it is in the slot before that of `a₀`
    have hlt : e b₁ < e a₀ := by
      rcases lt_trichotomy (e b₁) (e a₀) with h1 | h1 | h1
      · exact h1
      · exact absurd (e.injective h1) hb₁
      · linarith [F2 b₁ hb₁ h1]
    have hsucc : (e b₁ : ℕ) + 1 = e a₀ := by
      by_contra hcon
      have hlt' : (e b₁ : ℕ) + 1 < e a₀ := by
        have := Fin.lt_def.1 hlt
        omega
      obtain ⟨c, hec⟩ : ∃ c, (e c : ℕ) = (e b₁ : ℕ) + 1 :=
        ⟨e.symm ⟨(e b₁ : ℕ) + 1, hlt'.trans (e a₀).isLt⟩, by simp⟩
      have h1 : e b₁ < e c := by rw [Fin.lt_def, hec]; omega
      have h2 : e c < e a₀ := by rw [Fin.lt_def, hec]; exact hlt'
      have hca : c ≠ a₀ := fun hh => by rw [hh] at h2; exact lt_irrefl _ h2
      have h3 := F3 c hca h2
      have h4 := F1 b₁ c hb₁ hca h1
      linarith [hb₁max c ⟨hca, h3, hb₁β.trans h4⟩]
    have hp : (e b₁ : ℕ) < N - 1 := by
      have := (e a₀).isLt
      omega
    -- the first angle at which `a₀` is not higher than `b₁`
    have hTc : IsCompact (Set.Icc α β ∩ {θ | z a₀ θ ≤ h b₁}) :=
      isCompact_Icc.inter_right (isClosed_le hz continuous_const)
    have hθiT := hTc.sInf_mem ⟨β, hβm, hb₁β.le⟩
    have hθilb : ∀ θ ∈ Set.Icc α β ∩ {θ | z a₀ θ ≤ h b₁},
        sInf (Set.Icc α β ∩ {θ | z a₀ θ ≤ h b₁}) ≤ θ := fun θ hθ => csInf_le hTc.bddBelow hθ
    generalize sInf (Set.Icc α β ∩ {θ | z a₀ θ ≤ h b₁}) = θi at hθiT hθilb
    obtain ⟨hθim, hθile⟩ := hθiT
    have hθile' : z a₀ θi ≤ h b₁ := hθile
    have hαθi : α < θi := by
      rcases lt_or_eq_of_le hθim.1 with h1 | h1
      · exact h1
      · rw [← h1] at hθile'
        linarith
    have hgt : ∀ θ, α ≤ θ → θ < θi → h b₁ < z a₀ θ := by
      intro θ h1 h2
      by_contra hcon
      exact absurd (hθilb θ ⟨⟨h1, h2.le.trans hθim.2⟩, not_lt.1 hcon⟩) (not_le.2 h2)
    have hθieq : h b₁ ≤ z a₀ θi := by
      by_contra hcon
      obtain ⟨θ₁, ⟨h1, h2⟩, h3⟩ : h b₁ ∈ z a₀ '' Set.Ioo α θi :=
        intermediate_value_Ioo' hαθi.le hz.continuousOn ⟨not_le.1 hcon, by linarith⟩
      linarith [hgt θ₁ h1.le h2]
    have hθiβ : θi < β := by
      rcases lt_or_eq_of_le hθim.2 with h1 | h1
      · exact h1
      · rw [h1] at hθieq
        linarith
    -- an angle up to which `a₀` is inside `b₁`
    obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, ∀ θ, |θ - α| < δ → r a₀ θ < r b₁ θ := by
      have hc : ContinuousAt (fun θ => r b₁ θ - r a₀ θ) α := ((hr b₁).sub (hr a₀)).continuousAt
      have hev := hc.eventually (lt_mem_nhds (show (0 : ℝ) < r b₁ α - r a₀ α by
        linarith [hhigh α hαm b₁ hb₁ hb₁α]))
      obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
      exact ⟨δ, hδ, fun θ hθ => by
        have := hδ' (show dist θ α < δ by rwa [Real.dist_eq])
        linarith⟩
    obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t, α < t ∧ t < θi ∧ t - α < δ :=
      ⟨α + min δ (θi - α) / 2, by linarith [lt_min hδ (show 0 < θi - α by linarith)],
        by linarith [min_le_right δ (θi - α), lt_min hδ (show 0 < θi - α by linarith)],
        by linarith [min_le_left δ (θi - α), lt_min hδ (show 0 < θi - α by linarith)]⟩
    -- an angle from which `a₀` is outside `b₁`
    obtain ⟨δ₂, hδ₂, hδ₂r⟩ : ∃ δ₂ > 0, ∀ θ, |θ - θi| < δ₂ → r b₁ θ < r a₀ θ := by
      have hc : ContinuousAt (fun θ => r a₀ θ - r b₁ θ) θi := ((hr a₀).sub (hr b₁)).continuousAt
      have hev := hc.eventually (lt_mem_nhds (show (0 : ℝ) < r a₀ θi - r b₁ θi by
        linarith [hlow θi hθim b₁ hb₁ hθile']))
      obtain ⟨δ₂, hδ₂, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
      exact ⟨δ₂, hδ₂, fun θ hθ => by
        have := hδ' (show dist θ θi < δ₂ by rwa [Real.dist_eq])
        linarith⟩
    obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s, t < s ∧ s < θi ∧ θi - s < δ₂ :=
      ⟨θi - min δ₂ (θi - t) / 2,
        by linarith [min_le_right δ₂ (θi - t), lt_min hδ₂ (show 0 < θi - t by linarith)],
        by linarith [lt_min hδ₂ (show 0 < θi - t by linarith)],
        by linarith [min_le_left δ₂ (θi - t), lt_min hδ₂ (show 0 < θi - t by linarith)]⟩
    -- an angle after it at which `a₀` is not yet lower than `b₁` by `1 / 2`
    obtain ⟨δ', hδ', hδz⟩ : ∃ δ' > 0, ∀ θ, |θ - θi| < δ' → h b₁ - 1 / 2 < z a₀ θ := by
      have hev := hz.continuousAt.eventually
        (lt_mem_nhds (show h b₁ - 1 / 2 < z a₀ θi by linarith))
      obtain ⟨δ', hδ', hδ''⟩ := Metric.eventually_nhds_iff.1 hev
      exact ⟨δ', hδ', fun θ hθ => hδ'' (show dist θ θi < δ' by rwa [Real.dist_eq])⟩
    obtain ⟨γ, hγ1, hγ2, hγ3⟩ : ∃ γ, θi < γ ∧ γ < β ∧ h b₁ - 1 / 2 < z a₀ γ := by
      have hm := lt_min hδ' (show 0 < β - θi by linarith)
      refine ⟨θi + min δ' (β - θi) / 2, by linarith, by linarith [min_le_right δ' (β - θi)],
        hδz _ ?_⟩
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith [min_le_left δ' (β - θi)]
    have hγm : γ ∈ Set.Icc α β := ⟨by linarith, hγ2.le⟩
    have hsub : Set.Icc α γ ⊆ Set.Icc α β := Set.Icc_subset_Icc_right hγ2.le
    have hsub' : Set.Icc γ β ⊆ Set.Icc α β := Set.Icc_subset_Icc_left hγm.1
    have hzγ : z a₀ γ ≤ h b₁ := (hmono hθim hγm hγ1.le).trans hθile'
    -- all pairs of strands other than `b₁`, `a₀` keep their order up to `γ`
    have hother : ∀ θ ∈ Set.Icc α γ, ∀ a b, e a < e b → ¬(a = b₁ ∧ b = a₀) →
        r b θ < r a θ := by
      intro θ hθ a b hab hn
      have hθ' := hsub hθ
      have hzθα : z a₀ θ ≤ z a₀ α := hmono hαm hθ' hθ.1
      have hzθγ : z a₀ γ ≤ z a₀ θ := hmono hθ' hγm hθ.2
      have hzθβ : z a₀ β ≤ z a₀ θ := hmono hθ' hβm hθ'.2
      by_cases ha : a = a₀
      · have hb : b ≠ a₀ := fun hb => by rw [ha, hb] at hab; exact lt_irrefl _ hab
        rw [ha] at hab ⊢
        exact hlow θ hθ' b hb (hzθα.trans (F2 b hb hab))
      · by_cases hb : b = a₀
        · have hab₁ : a ≠ b₁ := fun hh => hn ⟨hh, hb⟩
          rw [hb] at hab ⊢
          refine hhigh θ hθ' a ha ?_
          rcases hlo a ha hab₁ (F3 a ha hab) with h1 | h1
          · linarith
          · linarith
        · exact hrest θ hθ' a b ha hb (F1 a b ha hb hab)
    -- the letter of `b₁`
    have hread : ReadsOn r z [((⟨(e b₁ : ℕ), hp⟩ : Fin (N - 1)), true)] e α γ := by
      refine readsOn_singleton_of_pass (⟨(e b₁ : ℕ), hp⟩, true) b₁ a₀ rfl hsucc.symm
        ht1 hs1 (hs2.trans hγ1) hother (fun θ hθ => ?_) (fun θ hθ => ?_) (fun θ hθ => ?_)
      · refine hδr θ ?_
        rw [abs_of_nonneg (by linarith [hθ.1])]
        linarith [hθ.2]
      · have hθm : θ ∈ Set.Icc α β := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        show z b₁ θ < z a₀ θ
        rw [hzrest θ hθm b₁ hb₁]
        exact hgt θ hθm.1 (by linarith [hθ.2])
      · rcases le_or_gt θ θi with h1 | h1
        · refine hδ₂r θ ?_
          rw [abs_of_nonpos (by linarith)]
          linarith [hθ.1]
        · have hθm : θ ∈ Set.Icc α β := ⟨by linarith, by linarith [hθ.2]⟩
          exact hlow θ hθm b₁ hb₁ ((hmono hθim hθm h1.le).trans hθile')
    -- the strands that remain
    have hcard' : Set.ncard {b | b ≠ a₀ ∧ h b + 1 / 2 ≤ z a₀ γ ∧ z a₀ β < h b} = k := by
      have hset : {b | b ≠ a₀ ∧ h b + 1 / 2 ≤ z a₀ γ ∧ z a₀ β < h b} =
          {b | b ≠ a₀ ∧ h b + 1 / 2 ≤ z a₀ α ∧ z a₀ β < h b} \ {b₁} := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hb, h1, h2⟩
          refine ⟨⟨hb, h1.trans (hmono hαm hγm hγm.1), h2⟩, fun hbb => ?_⟩
          rw [hbb] at h1
          linarith
        · rintro ⟨⟨hb, h1, h2⟩, hbb⟩
          refine ⟨hb, ?_, h2⟩
          rcases hlo b hb hbb h1 with h3 | h3
          · linarith
          · linarith
      rw [hset, Set.ncard_sdiff_singleton_of_mem hb₁S, hcard]
      rfl
    have hstart' : ∀ b, b ≠ a₀ → z a₀ γ ≤ h b ∨ h b + 1 / 2 ≤ z a₀ γ := by
      intro b hb
      by_cases hbb : b = b₁
      · rw [hbb]
        exact Or.inl hzγ
      · rcases hstart b hb with h1 | h1
        · exact Or.inl ((hmono hαm hγm hγm.1).trans h1)
        · right
          rcases hlo b hb hbb h1 with h3 | h3
          · linarith
          · exact h3.trans (hmono hγm hβm hγm.2)
    have hslot' := order_slotSwap (f := fun a => r a γ) (⟨(e b₁ : ℕ), hp⟩ : Fin (N - 1)) b₁ a₀
      rfl hsucc.symm (hother γ ⟨hγm.1, le_rfl⟩) (hlow γ hγm b₁ hb₁ hzγ)
    obtain ⟨w', hw', hread'⟩ := ih γ (e.trans (slotSwap ⟨(e b₁ : ℕ), hp⟩)) hγ2
      (hmono.mono hsub') hstart' hslot' (fun θ hθ => hzrest θ (hsub' hθ))
      (fun θ hθ => hrest θ (hsub' hθ)) (fun θ hθ => hlow θ (hsub' hθ))
      (fun θ hθ => hhigh θ (hsub' hθ)) hcard'
    refine ⟨(⟨(e b₁ : ℕ), hp⟩, true) :: w', ?_, hread.append hread'⟩
    have hval : ((e.trans (slotSwap ⟨(e b₁ : ℕ), hp⟩) a₀ : Fin N) : ℕ) = (e b₁ : ℕ) := by
      rw [slotSwap_trans_val]
      simp [← hsucc]
    rw [List.map_cons, hw', hval, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons (Prod.ext ?_ rfl) (List.map_congr_left fun c _ => ?_)
    · show (e b₁ : ℕ) = (e a₀ : ℕ) - 1 - 0
      omega
    · simp only [Function.comp_apply, Prod.mk.injEq, and_true]
      omega

/-- A strand jumps downwards.  As `Braid.exists_readsOn_of_jump_up`, but the strand `a₀`
descends monotonically from the height `h a₀`; it is inside a resting strand as long as it is
higher by at least `1 / 2`, and outside it once it is not higher.  The loop reads the word
`(p - 1, true), (p - 2, true), …, (p - k, true)`. -/
theorem exists_readsOn_of_jump_down {r z : A → ℝ → ℝ} {e : A ≃ Fin N} (a₀ : A) (h : A → ℝ)
    {α β : ℝ} (hαβ : α < β) (hr : ∀ a, Continuous (r a)) (hz : Continuous (z a₀))
    (hmono : AntitoneOn (z a₀) (Set.Icc α β)) (hstart : z a₀ α = h a₀)
    (hsep : ∀ a b, a ≠ b → 1 ≤ |h a - h b|) (he : ∀ a b, e a < e b ↔ h a < h b)
    (hend : ∀ b, b ≠ a₀ → 1 ≤ |z a₀ β - h b|)
    (hzrest : ∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → z b θ = h b)
    (hrest : ∀ θ ∈ Set.Icc α β, ∀ b b', b ≠ a₀ → b' ≠ a₀ → h b < h b' → r b' θ < r b θ)
    (hlow : ∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → z a₀ θ ≤ h b → r b θ < r a₀ θ)
    (hhigh : ∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → h b + 1 / 2 ≤ z a₀ θ → r a₀ θ < r b θ) :
    ∃ w : List (Fin (N - 1) × Bool),
      w.map (fun l => ((l.1 : ℕ), l.2)) =
        (List.range (Set.ncard {b | z a₀ β < h b ∧ h b < h a₀})).map
          (fun c => ((e a₀ : ℕ) - 1 - c, true)) ∧
      ReadsOn r z w e α β := by
  have hαm : α ∈ Set.Icc α β := ⟨le_rfl, hαβ.le⟩
  have hset : {b | z a₀ β < h b ∧ h b < h a₀} =
      {b | b ≠ a₀ ∧ h b + 1 / 2 ≤ z a₀ α ∧ z a₀ β < h b} := by
    ext b
    simp only [Set.mem_ofPred_eq]
    rw [hstart]
    constructor
    · rintro ⟨h1, h2⟩
      have hb : b ≠ a₀ := fun hb => by rw [hb] at h2; exact lt_irrefl _ h2
      refine ⟨hb, ?_, h1⟩
      rcases le_abs'.1 (hsep a₀ b (Ne.symm hb)) with h3 | h3
      · linarith
      · linarith
    · rintro ⟨-, h1, h2⟩
      exact ⟨h2, by linarith⟩
  rw [hset]
  refine exists_readsOn_of_jump_down_aux a₀ h hr hz (fun b b' _ _ hbb => hsep b b' hbb)
    (fun b hb => ?_) _ α e hαβ hmono (fun b hb => ?_) (fun a b hab => ?_) hzrest hrest hlow
    hhigh rfl
  · rcases le_abs'.1 (hend b hb) with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rw [hstart]
    rcases le_abs'.1 (hsep a₀ b (Ne.symm hb)) with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · have hh := (he a b).1 hab
    by_cases ha : a = a₀
    · have hb : b ≠ a₀ := fun hb => by rw [ha, hb] at hh; exact lt_irrefl _ hh
      rw [ha] at hh ⊢
      exact hlow α hαm b hb (by rw [hstart]; exact hh.le)
    · by_cases hb : b = a₀
      · rw [hb] at hh ⊢
        refine hhigh α hαm a ha ?_
        rw [hstart]
        rcases le_abs'.1 (hsep a₀ a (Ne.symm ha)) with h1 | h1
        · linarith
        · linarith
      · exact hrest α hαm a b ha hb hh

/-- Tilting.  A loop of configurations is homotopic to its image under the shear
`(r, z) ↦ (R - z + μ (r - r₀), z)` of the half-plane, as soon as the new radii are positive. -/
theorem ConfHomotopic.shear {π : Equiv.Perm A} {r z : A → ℝ → ℝ} (hc : IsConfLoop π r z)
    (R μ r₀ : ℝ) (hμ : 0 < μ) (hpos : ∀ a θ, 0 < R - z a θ + μ * (r a θ - r₀)) :
    ConfHomotopic π r z (fun a θ => R - z a θ + μ * (r a θ - r₀)) z := by
  refine ConfHomotopic.of_pattern hc (fun a => ?_) hc.contDiff_z hpos (fun a θ => ?_)
    hc.shift_z fun θ a b hab => ?_
  · exact (contDiff_const.sub (hc.contDiff_z a)).add
      (contDiff_const.mul ((hc.contDiff_r a).sub contDiff_const))
  · simp only [hc.shift_r, hc.shift_z]
  · by_cases hz : z a θ = z b θ
    · left
      have hr : r a θ - r b θ ≠ 0 := sub_ne_zero.2 fun h => hab (hc.inj θ a b h hz)
      have h1 : (r a θ - r b θ) * (R - z a θ + μ * (r a θ - r₀) -
          (R - z b θ + μ * (r b θ - r₀))) = μ * (r a θ - r b θ) ^ 2 := by
        rw [hz]
        ring
      rw [h1]
      positivity
    · right
      have hz' : z a θ - z b θ ≠ 0 := sub_ne_zero.2 hz
      have h1 : (z a θ - z b θ) * (z a θ - z b θ) = (z a θ - z b θ) ^ 2 := by ring
      rw [h1]
      positivity

/-- An idle interval may be added behind an interval over which a word is read. -/
theorem ReadsOn.extend_right {r z : A → ℝ → ℝ} :
    ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β γ : ℝ},
      ReadsOn r z w e α β → β ≤ γ → IdleOn r (slotsAfter w e) β γ → ReadsOn r z w e α γ
  | [], _, _, _, _, h, hβγ, hi => ⟨h.1.trans_le hβγ, h.2.union hi⟩
  | _ :: _, _, _, _, _, ⟨t, s, h1, h2, h3, h4, h5, h6⟩, hβγ, hi =>
    ⟨t, s, h1, h2, h3.trans_le hβγ, h4, h5, extend_right h6 hβγ hi⟩

open ClosedBraid in
/-- A loop that is homotopic to a loop which reads the word `w` over a full turn, the strands
starting in the slots `ι`, permutes its strands, numbered by their slots, as the word does. -/
theorem ReadsOn.trans_trans_eq_strandPerm {π : Equiv.Perm A} {r z r' z' : A → ℝ → ℝ}
    (hh : ConfHomotopic π r z r' z') {w : List (Fin (N - 1) × Bool)} {ι : A ≃ Fin N}
    (hread : ReadsOn r' z' w ι 0 (2 * Real.pi)) :
    (ι.symm.trans π).trans ι = strandPerm w := by
  have hread₁ := hread.relabel ι
  rw [Equiv.symm_trans_self] at hread₁
  have hc₁ := hh.isConfLoop_right.relabel ι
  ext a
  have h1 := ReadsOn.monodromy_eq hc₁ hread₁ a
  have h2 := ReadsOn.monodromy_eq (isConfLoop_strandPos w) (readsOn_strandPos w) a
  rw [Equiv.refl_apply] at h1 h2
  rw [h1, h2]

open ClosedBraid in
/-- Closing up, with the slots.  Let a link wind around the axis along a loop of configurations
that is homotopic to a loop which reads the word `w` over a full turn, the strands starting in
the slots `ι`, and let the component `c` of the link start on the strand `f c`.  Then the link
is isotopic to a closed braid of `w` whose component `c` starts in the slot `ι (f c)`. -/
theorem ReadsOn.exists_isClosedBraidFrom_isotopic {π : Equiv.Perm A} {r z r' z' : A → ℝ → ℝ}
    (hh : ConfHomotopic π r z r' z') {w : List (Fin (N - 1) × Bool)} {ι : A ≃ Fin N}
    (hread : ReadsOn r' z' w ι 0 (2 * Real.pi)) {m : ℕ} {f : Fin m → A}
    (hf : ∀ a : A, ∃! c : Fin m, π.SameCycle (f c) a)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod π (f c) * t),
      z (f c) (Function.minimalPeriod π (f c) * t)) (Function.minimalPeriod π (f c) * t)) :
    ∃ C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosedBraidFrom w (fun c => ι (f c)) C ∧ L.IsotopicB C := by
  -- the strands are renumbered by their slots
  have hread₁ := hread.relabel ι
  rw [Equiv.symm_trans_self] at hread₁
  have hc₁ := hh.isConfLoop_right.relabel ι
  have hh₁ := hh.relabel ι
  have hπw : (ι.symm.trans π).trans ι = strandPerm w :=
    ReadsOn.trans_trans_eq_strandPerm hh hread
  have hper : ∀ c, Function.minimalPeriod (strandPerm w) (ι (f c)) =
      Function.minimalPeriod π (f c) := by
    intro c
    rw [← hπw]
    exact minimalPeriod_conj ι π (f c)
  have hf₁ : ∀ k : Fin N, ∃! c : Fin m, (strandPerm w).SameCycle (ι (f c)) k := by
    intro k
    obtain ⟨c, hc1, hc2⟩ := hf (ι.symm k)
    rw [← hπw]
    exact ⟨c, (sameCycle_conj_iff ι π _ _).2 hc1,
      fun c' hc' => hc2 c' ((sameCycle_conj_iff ι π _ _).1 hc')⟩
  rw [hπw] at hc₁ hh₁
  -- the loop that reads the word is homotopic to the loop of the closed braid of the word
  obtain ⟨Φ, hΦ, hΦs, hhom⟩ :=
    ReadsOn.confHomotopic hc₁ (isConfLoop_strandPos w) hread₁ (readsOn_strandPos w)
  have hhom' := hh₁.trans
    (hhom.trans (ConfHomotopic.comp_reparam (isConfLoop_strandPos w) hΦ hΦs).symm)
  refine ⟨closedBraid w (fun c => ι (f c)) hf₁, isClosedBraidFrom_closedBraid w _ hf₁,
    isotopic_of_confHomotopic hhom' (fun c => ι (f c)) hf₁ L _ (fun c t => ?_) fun c t => ?_⟩
  · rw [hL, hper, Equiv.symm_apply_apply]
  · rw [closedBraid_apply]

end Braid
