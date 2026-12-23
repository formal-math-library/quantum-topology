import Canon.Lemmas.Braid.ConfLoop.Jump

/-!
# A strand that passes over the other strands

A loop of configurations (`Braid.IsConfLoop`) reads a braid word when its strands keep their
radial order except at isolated crossings (`Braid.ReadsOn`).  This file reads the word of a
*passage*: one strand is higher than all the others and moves outwards relative to each of
them, while the others keep their radial order.

## Main results

* `Braid.exists_readsOn_of_pass_over`: a strand in the slot `n` that passes over all the strands
  outside it reads the word `(n - 1, true), (n - 2, true), …, (0, true)`.
* `Braid.ReadsOn.shift`: reading is compatible with a shift of the angle.
-/

namespace Braid

variable {A : Type*} {N : ℕ}

/-- A strand passes over the strands outside it.  Over the angles from `α` to `β` the strand
`a₀` is higher than every other strand, its radius minus the radius of any other strand is
strictly increasing, the other strands keep the radial order that they have at `α`, and at `β`
the strand `a₀` is outside all the others.  If at `α` the strands are in the slots `e`, then the
loop reads the word `(n - 1, true), (n - 2, true), …, (0, true)`, where `n` is the slot of
`a₀`. -/
theorem exists_readsOn_of_pass_over {r z : A → ℝ → ℝ} (a₀ : A) {β : ℝ}
    (hr : ∀ a, Continuous (r a)) (hend : ∀ b, b ≠ a₀ → r b β < r a₀ β) :
    ∀ (n : ℕ) (α : ℝ) (e : A ≃ Fin N), α < β → (e a₀ : ℕ) = n →
      (∀ a b, e a < e b → r b α < r a α) →
      (∀ θ ∈ Set.Icc α β, ∀ b b', b ≠ a₀ → b' ≠ a₀ → r b α < r b' α → r b θ < r b' θ) →
      (∀ b, b ≠ a₀ → StrictMonoOn (fun θ => r a₀ θ - r b θ) (Set.Icc α β)) →
      (∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → z b θ < z a₀ θ) →
      ∃ w : List (Fin (N - 1) × Bool),
        w.map (fun l => ((l.1 : ℕ), l.2)) = (List.range n).map (fun c => (n - 1 - c, true)) ∧
          ReadsOn r z w e α β := by
  intro n
  induction n with
  | zero =>
    intro α e hαβ hn hslot hrest hmono _
    have hαm : α ∈ Set.Icc α β := ⟨le_rfl, hαβ.le⟩
    refine ⟨[], rfl, hαβ, fun θ hθ a b hab => ?_⟩
    by_cases ha : a = a₀
    · have hb : b ≠ a₀ := fun hb => by rw [ha, hb] at hab; exact lt_irrefl _ hab
      rw [ha] at hab ⊢
      have h1 := hslot a₀ b hab
      have h2 : r a₀ α - r b α ≤ r a₀ θ - r b θ := (hmono b hb).monotoneOn hαm hθ hθ.1
      linarith
    · by_cases hb : b = a₀
      · rw [hb, Fin.lt_def, hn] at hab
        exact absurd hab (Nat.not_lt_zero _)
      · exact hrest θ hθ b a hb ha (hslot a b hab)
  | succ n ih =>
    intro α e hαβ hn hslot hrest hmono habove
    have hfin : Finite A := Finite.of_equiv _ e.symm
    have hαm : α ∈ Set.Icc α β := ⟨le_rfl, hαβ.le⟩
    have hβm : β ∈ Set.Icc α β := ⟨hαβ.le, le_rfl⟩
    have hnN : n + 1 < N := by
      have := (e a₀).isLt
      omega
    have hp : n < N - 1 := by omega
    -- the strand in the slot before that of `a₀`
    obtain ⟨b₁, hb₁e⟩ : ∃ b₁, e b₁ = ⟨n, by omega⟩ := ⟨e.symm ⟨n, by omega⟩, by simp⟩
    have hb₁n : (e b₁ : ℕ) = n := by rw [hb₁e]
    have hb₁ : b₁ ≠ a₀ := fun hh => by rw [hh, hn] at hb₁n; omega
    have hlt₁ : e b₁ < e a₀ := by rw [Fin.lt_def, hb₁n, hn]; exact Nat.lt_succ_self n
    -- the angle at which `a₀` passes it
    have hcont : Continuous fun θ => r a₀ θ - r b₁ θ := (hr a₀).sub (hr b₁)
    obtain ⟨τ, ⟨hτ1, hτ2⟩, hτ⟩ : (0 : ℝ) ∈ (fun θ => r a₀ θ - r b₁ θ) '' Set.Ioo α β :=
      intermediate_value_Ioo hαβ.le hcont.continuousOn
        ⟨by linarith [hslot b₁ a₀ hlt₁], by linarith [hend b₁ hb₁]⟩
    simp only at hτ
    have hτm : τ ∈ Set.Icc α β := ⟨hτ1.le, hτ2.le⟩
    have hneg : ∀ θ ∈ Set.Icc α β, θ < τ → r a₀ θ < r b₁ θ := by
      intro θ hθ hlt
      have := hmono b₁ hb₁ hθ hτm hlt
      simp only at this
      linarith
    have hpos : ∀ θ ∈ Set.Icc α β, τ < θ → r b₁ θ < r a₀ θ := by
      intro θ hθ hlt
      have := hmono b₁ hb₁ hτm hθ hlt
      simp only at this
      linarith
    -- the strands further out are not yet passed shortly after that angle
    have hout : ∀ b, b ≠ a₀ → e b < e b₁ → r a₀ τ < r b τ := by
      intro b hb hbb
      have h1 := hrest τ hτm b₁ b hb₁ hb (hslot b b₁ hbb)
      linarith
    have hδ : ∀ b : A, ∃ δ : ℝ, 0 < δ ∧
        (b ≠ a₀ → e b < e b₁ → ∀ θ, |θ - τ| < δ → r a₀ θ < r b θ) := by
      intro b
      by_cases hb : b ≠ a₀ ∧ e b < e b₁
      · have hc : ContinuousAt (fun θ => r b θ - r a₀ θ) τ := ((hr b).sub (hr a₀)).continuousAt
        have hev := hc.eventually
          (lt_mem_nhds (show (0 : ℝ) < r b τ - r a₀ τ by linarith [hout b hb.1 hb.2]))
        obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
        exact ⟨δ, hδ, fun _ _ θ hθ => by
          have := hδ' (show dist θ τ < δ by rwa [Real.dist_eq])
          linarith⟩
      · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
    choose δ hδpos hδ using hδ
    obtain ⟨δ₀, hδ₀, hδ₀le⟩ := exists_pos_le_of_finite δ hδpos
    have hm : 0 < min δ₀ (β - τ) := lt_min hδ₀ (by linarith)
    obtain ⟨γ, hγ1, hγ2, hγ3⟩ : ∃ γ, τ < γ ∧ γ < β ∧ γ - τ < δ₀ :=
      ⟨τ + min δ₀ (β - τ) / 2, by linarith, by linarith [min_le_right δ₀ (β - τ)],
        by linarith [min_le_left δ₀ (β - τ)]⟩
    have hγm : γ ∈ Set.Icc α β := ⟨by linarith, hγ2.le⟩
    have hγout : ∀ b, b ≠ a₀ → e b < e b₁ → r a₀ γ < r b γ := fun b hb hbb =>
      hδ b hb hbb γ (by rw [abs_of_pos (by linarith)]; linarith [hδ₀le b])
    have hsub : Set.Icc α γ ⊆ Set.Icc α β := Set.Icc_subset_Icc_right hγ2.le
    have hsub' : Set.Icc γ β ⊆ Set.Icc α β := Set.Icc_subset_Icc_left hγm.1
    -- all pairs of strands other than `b₁`, `a₀` keep their order up to `γ`
    have hother : ∀ θ ∈ Set.Icc α γ, ∀ a b, e a < e b → ¬(a = b₁ ∧ b = a₀) →
        r b θ < r a θ := by
      intro θ hθ a b hab hne
      have hθ' := hsub hθ
      by_cases hb : b = a₀
      · have ha : a ≠ a₀ := fun ha => by rw [ha, hb] at hab; exact lt_irrefl _ hab
        have hab₁ : a ≠ b₁ := fun hh => hne ⟨hh, hb⟩
        rw [hb] at hab ⊢
        have hlt : e a < e b₁ := by
          rw [Fin.lt_def, hn] at hab
          rw [Fin.lt_def, hb₁n]
          have : (e a : ℕ) ≠ n := fun hh => hab₁ (e.injective (Fin.ext (hh.trans hb₁n.symm)))
          omega
        have h1 : r a₀ θ - r a θ ≤ r a₀ γ - r a γ := (hmono a ha).monotoneOn hθ' hγm hθ.2
        linarith [hγout a ha hlt]
      · by_cases ha : a = a₀
        · rw [ha] at hab ⊢
          have h1 : r a₀ α - r b α ≤ r a₀ θ - r b θ := (hmono b hb).monotoneOn hαm hθ' hθ.1
          linarith [hslot a₀ b hab]
        · exact hrest θ hθ' b a hb ha (hslot a b hab)
    -- the letter of `b₁`
    have hread : ReadsOn r z [((⟨n, hp⟩ : Fin (N - 1)), true)] e α γ := by
      refine readsOn_singleton_of_pass (⟨n, hp⟩, true) b₁ a₀ hb₁n hn
        (show α < (α + τ) / 2 by linarith) (show (α + τ) / 2 < (τ + γ) / 2 by linarith)
        (show (τ + γ) / 2 < γ by linarith) hother (fun θ hθ => ?_) (fun θ hθ => ?_)
        (fun θ hθ => ?_)
      · exact hneg θ ⟨hθ.1, by linarith [hθ.2]⟩ (by linarith [hθ.2])
      · exact habove θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ b₁ hb₁
      · exact hpos θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (by linarith [hθ.1])
    have hslot' := order_slotSwap (f := fun a => r a γ) (⟨n, hp⟩ : Fin (N - 1)) b₁ a₀ hb₁n hn
      (hother γ ⟨hγm.1, le_rfl⟩) (hpos γ hγm hγ1)
    have hval : ((e.trans (slotSwap ⟨n, hp⟩) a₀ : Fin N) : ℕ) = n := by
      rw [slotSwap_trans_val]
      simp [hn]
    have hrest' : ∀ θ ∈ Set.Icc γ β, ∀ b b', b ≠ a₀ → b' ≠ a₀ → r b γ < r b' γ →
        r b θ < r b' θ := by
      intro θ hθ b b' hb hb' hlt
      refine hrest θ (hsub' hθ) b b' hb hb' ?_
      rcases lt_trichotomy (e b) (e b') with h1 | h1 | h1
      · linarith [hrest γ hγm b' b hb' hb (hslot b b' h1)]
      · rw [e.injective h1] at hlt
        exact absurd hlt (lt_irrefl _)
      · exact hslot b' b h1
    obtain ⟨w', hw', hread'⟩ := ih γ (e.trans (slotSwap ⟨n, hp⟩)) hγ2 hval hslot' hrest'
      (fun b hb => (hmono b hb).mono hsub') (fun θ hθ => habove θ (hsub' hθ))
    refine ⟨(⟨n, hp⟩, true) :: w', ?_, hread.append hread'⟩
    rw [List.map_cons, hw', List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl (List.map_congr_left fun c _ => ?_)
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    omega

/-- Reading is compatible with a shift of the angle. -/
theorem ReadsOn.shift {r z : A → ℝ → ℝ} (s : ℝ) :
    ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β : ℝ}, ReadsOn r z w e α β →
      ReadsOn (fun a θ => r a (θ - s)) (fun a θ => z a (θ - s)) w e (α + s) (β + s)
  | [], _, _, _, h => ⟨by linarith [h.1], fun θ hθ a b hab =>
      h.2 (θ - s) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ a b hab⟩
  | _ :: _, _, _, _, ⟨t, u, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨t + s, u + s, by linarith, by linarith, by linarith,
      fun θ hθ a b hab => h4 (θ - s) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ a b hab,
      fun θ hθ => h5 (θ - s) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, shift s h6⟩

end Braid
