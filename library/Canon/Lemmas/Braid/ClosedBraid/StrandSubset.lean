/-
A component of a closed braid is the closed braid of the word on its own strands.
-/
import Canon.Lemmas.Braid.ConfLoop.Jump
import Canon.Lemmas.Braid.StrandColours

/-!
# The components of a closed braid as closed braids

If some strands of a braid are deleted, a braid on the other strands is left; on words this is
`Braid.keptLetters`.  A component of the closed braid of a word runs along the strands of one cycle
of the permutation of the word.  So it is the closed braid of the word that is left when all strands
outside this cycle are deleted.

For the proof the closed braid is seen as a loop of configurations of its strands that reads the
word (`Braid.ClosedBraid.readsOn_strandPos`).  A part of the strands that is closed under the
monodromy is again a loop of configurations, and it reads the word that is left
(`Braid.ReadsOn.restrict`).

## Main results

* `Braid.ReadsOn.restrict`: a part of the strands of a loop reads the letters that are left.
* `Braid.IsClosedBraidFrom.exists_isClosedBraid_component`: a component of a closed braid.
-/

open scoped Manifold

namespace Braid

/-! ### Deleting strands of a loop of configurations -/

/-- The exchange of two neighbouring slots, on the numbers of the slots. -/
theorem val_slotSwap_apply {n : ℕ} (i : Fin (n - 1)) (x : Fin n) :
    (slotSwap i x).val = Equiv.swap i.val (i.val + 1) x.val := by
  rw [slotSwap_eq_adjSwap, adjSwap_val, Equiv.swap_apply_def]

/-- A part of the strands of a loop of configurations that is closed under the monodromy forms a
loop of configurations. -/
theorem IsConfLoop.restrict {A B : Type*} {π : Equiv.Perm A} {r z : A → ℝ → ℝ}
    (h : IsConfLoop π r z) {g : B → A} (hg : Function.Injective g) {π' : Equiv.Perm B}
    (hπ : ∀ b, g (π' b) = π (g b)) :
    IsConfLoop π' (fun b => r (g b)) (fun b => z (g b)) where
  contDiff_r b := h.contDiff_r (g b)
  contDiff_z b := h.contDiff_z (g b)
  pos b := h.pos (g b)
  inj θ a b hr hz := hg (h.inj θ _ _ hr hz)
  shift_r b θ := by rw [h.shift_r, hπ]
  shift_z b θ := by rw [h.shift_z, hπ]

/-- If all strands of a loop stay in their slots, so do the strands of a part of them. -/
theorem IdleOn.restrict {A B : Type*} {N s : ℕ} {r : A → ℝ → ℝ} (g : B → A) {e : A ≃ Fin N}
    {ι : B ≃ Fin s} (hι : ∀ a b, ι a < ι b → e (g a) < e (g b)) {α β : ℝ} (h : IdleOn r e α β) :
    IdleOn (fun b => r (g b)) ι α β :=
  fun θ hθ a b hab => h θ hθ _ _ (hι a b hab)

/-- **A part of the strands of a loop reads the letters that are left.**  Let a loop read the word
`w`, and let the strands `g b` of the loop be kept, each in the slot whose number is the number of
kept strands outside of it.  They read the word that is left of `w` when the other strands are
deleted. -/
theorem ReadsOn.restrict {A B : Type*} {N s : ℕ} {r z : A → ℝ → ℝ} (g : B → A) :
    ∀ {w : List (Fin (N - 1) × Bool)} {v : List (Fin (s - 1) × Bool)} {e : A ≃ Fin N}
      {ι : B ≃ Fin s} {keep : ℕ → Bool} {α β : ℝ}, ReadsOn r z w e α β →
      (∀ b, keep (e (g b)) = true) → (∀ b, (ι b : ℕ) = Nat.count (keep · = true) (e (g b))) →
      v.map (fun x => (x.1.val, x.2)) = keptLetters keep (w.map fun x => (x.1.val, x.2)) →
      ReadsOn (fun b => r (g b)) (fun b => z (g b)) v ι α β
  | [], v, e, ι, keep, α, β, h, hk, hι, hv => by
    obtain rfl : v = [] := by simpa [keptLetters] using hv
    refine ⟨h.1, h.2.restrict g fun a b hab => ?_⟩
    rw [Fin.lt_def, hι, hι] at hab
    exact (Nat.count_monotone _).reflect_lt hab
  | l :: w, v, e, ι, keep, α, β, ⟨t, u, h1, h2, h3, h4, h5, h6⟩, hk, hι, hv => by
    have hmono : ∀ a b, ι a < ι b → e (g a) < e (g b) := fun a b hab => by
      rw [Fin.lt_def, hι, hι] at hab
      exact (Nat.count_monotone _).reflect_lt hab
    have hk' : ∀ b, (keep ∘ Equiv.swap l.1.val (l.1.val + 1))
        ((e.trans (slotSwap l.1)) (g b)) = true := fun b => by
      rw [Equiv.trans_apply, val_slotSwap_apply, Function.comp_apply, Equiv.swap_apply_self]
      exact hk b
    rw [List.map_cons, keptLetters] at hv
    by_cases hc : (keep l.1.val && keep (l.1.val + 1)) = true
    · -- both strands of the letter are kept
      rw [if_pos hc, List.singleton_append] at hv
      obtain ⟨l', v', rfl, hl', hv'⟩ := List.map_eq_cons_iff.1 hv
      obtain ⟨hl1, hl2⟩ := Prod.mk.injEq _ _ _ _ ▸ hl'
      rw [Bool.and_eq_true] at hc
      have hc1 : Nat.count (keep · = true) (l.1.val + 1) = l'.1.val + 1 := by
        rw [Nat.count_succ_eq_succ_count hc.1, hl1]
      refine ⟨t, u, h1, h2, h3, h4.restrict g hmono, fun θ hθ => ⟨fun a b hab hn => ?_,
        fun a b ha hb => ?_⟩, ReadsOn.restrict g h6 hk' (fun b => ?_) hv'⟩
      · refine (h5 θ hθ).1 _ _ (hmono a b hab) ?_
        rintro ⟨ha, hb⟩
        exact hn ⟨by rw [hι, ha, hl1], by rw [hι, hb, hc1]⟩
      · rw [hl2]
        refine (h5 θ hθ).2 _ _ (Nat.count_injective (p := (keep · = true)) (hk a) hc.1 ?_)
          (Nat.count_injective (p := (keep · = true)) (hk b) hc.2 ?_)
        · rw [← hι, ha, hl1]
        · rw [← hι, hb, hc1]
      · rw [Equiv.trans_apply, Equiv.trans_apply, val_slotSwap_apply, val_slotSwap_apply,
          count_comp_swap keep _ (hk b), if_pos (by rw [hc.1, hc.2]; rfl), hι, hl1]
    · -- one of the strands is deleted, and the kept strands stay in their slots
      rw [if_neg hc, List.nil_append] at hv
      refine (ReadsOn.restrict g h6 hk' (fun b => ?_) hv).extend_left (h1.trans h2).le ?_
      · rw [Equiv.trans_apply, val_slotSwap_apply, count_comp_swap keep _ (hk b), if_neg hc, hι]
      · refine (h4.restrict g hmono).union fun θ hθ a b hab => (h5 θ hθ).1 _ _ (hmono a b hab) ?_
        rintro ⟨ha, hb⟩
        rw [← hb, ← ha, hk, hk] at hc
        exact hc rfl

/-! ### Components of closed braids -/

open ClosedBraid in
/-- **A component of a closed braid is a closed braid.**  Let `L` be the closed braid of the word
`w` on `n` strands, and let exactly the `s` strands of the component `c` be kept.  If `v` is the
word on `s` strands that is left of `w` when the other strands are deleted, then the component `c`
of `L` is isotopic to the closed braid of `v`. -/
theorem IsClosedBraidFrom.exists_isClosedBraid_component {n m : ℕ}
    {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f L) (c : Fin m) {keep : ℕ → Bool}
    (hkeep : ∀ k : Fin n, keep k = true ↔ (strandPerm w).SameCycle (f c) k) {s : ℕ}
    (hs : Nat.count (keep · = true) n = s) (v : List (Fin (s - 1) × Bool))
    (hv : v.map (fun x => (x.1.val, x.2)) = keptLetters keep (w.map fun x => (x.1.val, x.2))) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosedBraid v K ∧ K.IsotopicB (L.component c) := by
  subst hs
  obtain ⟨ι, hι⟩ := exists_equiv_val_eq_count keep n
  -- the strands of the component, their monodromy and the one on which it starts
  let g : {k : Fin n // keep k = true} → Fin n := Subtype.val
  let π : Equiv.Perm {k : Fin n // keep k = true} := (strandPerm w).subtypePerm fun k => by
    rw [hkeep, hkeep, Equiv.Perm.sameCycle_apply_right]
  let a : {k : Fin n // keep k = true} := ⟨f c, (hkeep _).2 (Equiv.Perm.SameCycle.refl _ _)⟩
  have hread := (readsOn_strandPos w).restrict (ι := ι) g (fun b => b.2) hι hv
  have hloop := (isConfLoop_strandPos w).restrict (g := g) Subtype.val_injective (π' := π)
    fun b => rfl
  have hper : Function.minimalPeriod π a = Function.minimalPeriod (strandPerm w) (f c) := by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
    have hk : g (π^[k] a) = (strandPerm w)^[k] (f c) :=
      (Function.Semiconj.iterate_right (f := g) (fun b => rfl) k) a
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [← hk, Subtype.ext_iff]
  obtain ⟨K, hK, hiso⟩ := ReadsOn.exists_isClosedBraidFrom_isotopic (ConfHomotopic.refl hloop)
    hread (f := fun _ : Fin 1 => a) (L := L.component c)
    (fun b => ⟨0, Equiv.Perm.sameCycle_subtypePerm.2 ((hkeep _).1 b.2),
      fun _ _ => Subsingleton.elim _ _⟩) fun i t => by
      rw [hper]
      exact h.2 c t
  exact ⟨K, ⟨_, hK⟩, hiso.symm⟩

end Braid
