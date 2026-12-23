/-
A time along a smoothed row diagram for which it is climbed down to the first closing component.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Closing
import Canon.Lemmas.BorderedKnot.StateSum.Follow
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# A time along a smoothed row diagram

Every cycle of the walk along a smoothed diagram is cut at the upward point of its lowest line.
The cycle through the last minimum is passed first, and the cycle that closes highest, if it is
another one, last.  Then the time increases along the walk above the row of that closing.

## Main results

* `BorderedKnot.StateSum.exists_time`: the time.
-/

namespace BorderedKnot.StateSum

open Finset Diagram Diagram.Sliced Function

section Perm

variable {α : Type*} [Finite α] (f : Equiv.Perm α) {lev : α → ℕ} {up : α → Prop}

/-- The cycles of a permutation of a finite type can be cut at chosen points and listed, the
cycles in a given order of weights. -/
theorem exists_listing (start : α → α) (hcyc : ∀ g, f.SameCycle (start g) g)
    (hconst : ∀ g h, f.SameCycle g h → start g = start h) (wt : α → ℕ) :
    ∃ T : α → ℕ, Injective T ∧ (∀ g h, wt (start g) < wt (start h) → T g < T h) ∧
      (∀ g, f g ≠ start g → T (f g) = T g + 1) ∧ ∀ g, wt g = 0 → start g = g →
        (∀ h, wt (start h) = 0 → start h = g) → T g = 0 := by
  classical
  have := Fintype.ofFinite α
  have hex : ∀ g, ∃ n, (f^[n]) (start g) = g := fun g => by
    obtain ⟨n, hn⟩ := (hcyc g).exists_nat_pow_eq
    exact ⟨n, by rw [← Equiv.Perm.coe_pow]; exact hn⟩
  let idx : α → ℕ := fun g => Nat.find (hex g)
  have hidx : ∀ g, (f^[idx g]) (start g) = g := fun g => Nat.find_spec (hex g)
  set M := univ.sup idx + 1 with hM
  have hidxM : ∀ g, idx g < M := fun g => Nat.lt_succ_of_le (le_sup (mem_univ g))
  set N := Fintype.card α with hN
  -- the cycles of weight zero come first
  let cls : α → ℕ := fun g => if wt g = 0 ∧ start g = g ∧ (∀ h, wt (start h) = 0 → start h = g)
    then 0 else wt g * (N + 1) + (Fintype.equivFin α g + 1)
  have hlt : ∀ g, (Fintype.equivFin α g : ℕ) < N := fun g => (Fintype.equivFin α g).isLt
  have hcls : ∀ g h, cls g = cls h → g = h := by
    intro g h e
    simp only [cls] at e
    split_ifs at e with h₁ h₂ h₂
    · exact (h₁.2.1.symm.trans (h₂.2.2 g (h₁.2.1.symm ▸ h₁.1)))
    all_goals first
      | omega
      | (have h₃ := congrArg (· % (N + 1)) e
         simp only [Nat.mul_add_mod_self_right] at h₃
         rw [Nat.mod_eq_of_lt (by have := hlt g; omega),
           Nat.mod_eq_of_lt (by have := hlt h; omega)] at h₃
         exact (Fintype.equivFin α).injective (Fin.ext (by omega)))
  have hclswt : ∀ g h, wt g < wt h → cls g < cls h := by
    intro g h hgh
    simp only [cls]
    rw [if_neg (c := wt h = 0 ∧ _) (by omega)]
    have := hlt g
    have h₁ : (wt g + 1) * (N + 1) ≤ wt h * (N + 1) := Nat.mul_le_mul_right _ hgh
    rw [add_one_mul] at h₁
    split_ifs <;> omega
  refine ⟨fun g => cls (start g) * M + idx g, ?_, ?_, ?_, ?_⟩
  · intro g h e
    simp only at e
    have h₁ : cls (start g) = cls (start h) := by
      have := congrArg (· / M) e
      simp only [Nat.add_comm (_ * M), Nat.add_mul_div_right _ _ (show 0 < M by omega),
        Nat.div_eq_of_lt (hidxM _), Nat.zero_add] at this
      exact this
    rw [h₁] at e
    rw [← hidx g, ← hidx h, hcls _ _ h₁, show idx g = idx h by omega]
  · intro g h hgh
    have h₁ : (cls (start g) + 1) * M ≤ cls (start h) * M :=
      Nat.mul_le_mul_right _ (hclswt _ _ hgh)
    rw [add_one_mul] at h₁
    have := hidxM g
    show cls (start g) * M + idx g < cls (start h) * M + idx h
    omega
  · intro g hne
    have hs : start (f g) = start g :=
      (hconst _ _ (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl f g))).symm
    have : idx (f g) = idx g + 1 := by
      refine le_antisymm (Nat.find_le ?_) ?_
      · rw [hs, iterate_succ_apply', hidx]
      · have h₀ : (f^[idx (f g)]) (start g) = f g := hs ▸ hidx (f g)
        obtain ⟨m, hm⟩ : ∃ m, idx (f g) = m + 1 := by
          refine ⟨idx (f g) - 1, ?_⟩
          rcases Nat.eq_zero_or_pos (idx (f g)) with h | h
          · exact absurd (by rw [h] at h₀; exact h₀.symm) hne
          · omega
        rw [hm, iterate_succ_apply'] at h₀
        have : idx g ≤ m := Nat.find_le (f.injective h₀)
        omega
    show cls (start (f g)) * M + idx (f g) = cls (start g) * M + idx g + 1
    rw [hs, this]
    omega
  · intro g h₁ h₂ h₃
    have : idx g = 0 := (Nat.find_eq_zero (hex g)).2 h₂
    simp only [cls, h₂, this]
    rw [if_pos ⟨h₁, trivial, h₃⟩]
    simp

end Perm

variable {w : List (List Elementary)} {o : List (List Bool)} {S : Finset ℕ} {j p q : ℕ}
variable {e : Elementary}

/-- A closed row diagram has at least two rows. -/
theorem IsRowDiagram.two_le (hd : IsRowDiagram w o) : 2 ≤ w.length := by
  have h0 : 0 < w.length := List.length_pos_iff.2 hd.ne_nil
  by_contra h
  obtain ⟨q, hs⟩ := hd.shape h0
  obtain ⟨hp, hq, he⟩ := hs.of_last (by omega)
  have := hs.top
  rw [simpleEnds_layer_zero hd.sliced, hp, hq, he] at this
  simp [Elementary.ends] at this

/-- The lines of the entering ends lie above the last row. -/
theorem IsEntering.levelOf_lt (hd : IsRowDiagram w o) {g : ℕ × Bool × ℕ}
    (hg : IsEntering w o g) : levelOf g < w.length := by
  have h₁ := lt_length_of_lt_simpleEnds hg.1
  have h₂ := hg.1.isOuter hd.sliced
  obtain ⟨j, side, a⟩ := g
  cases side <;> simp [levelOf, isOuter] at h₁ h₂ ⊢ <;> omega

/-- The entering end at the upward point of the last line. -/
theorem IsRowDiagram.exists_last (hd : IsRowDiagram w o) :
    ∃ r, IsEntering w o (w.length - 2, false, r) ∧
      ∀ g, IsEntering w o g → g.2.1 = false → levelOf g = w.length - 1 →
        g = (w.length - 2, false, r) := by
  have h2 := hd.two_le
  obtain ⟨q, hs⟩ := hd.shape (show w.length - 1 < w.length by omega)
  obtain ⟨hp, hq, he⟩ := hs.of_last (by omega)
  have hturn := hs.min_turn he
  rw [hp] at hturn
  obtain ⟨q', hs'⟩ := hd.shape (show w.length - 2 < w.length by omega)
  have hm : simpleEnds (layer w (w.length - 2)) false = 2 := by
    rw [hs'.bottom_eq, show w.length - 2 + 1 = w.length - 1 by omega, hs.top, hp, hq, he]
    rfl
  refine ⟨if dir o (w.length - 1) 0 then 0 else 1, ⟨?_, ?_⟩, ?_⟩
  · show (if dir o (w.length - 1) 0 then 0 else 1) < simpleEnds (layer w (w.length - 2)) false
    rw [hm]
    split_ifs <;> omega
  · show dir o (w.length - 2 + 1) _ = true
    rw [show w.length - 2 + 1 = w.length - 1 by omega]
    cases h : dir o (w.length - 1) 0 <;> simp [h, hturn]
  · rintro ⟨j, side, a⟩ hg (rfl : side = false) hlev
    have hj : j + 1 = w.length - 1 := by simpa [levelOf] using hlev
    obtain rfl : j = w.length - 2 := by omega
    have ha : a < simpleEnds (layer w (w.length - 2)) false := hg.1
    have hup : dir o (w.length - 2 + 1) a = true := hg.2
    rw [hm] at ha
    rw [show w.length - 2 + 1 = w.length - 1 by omega] at hup
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · simp [hup]
    · rw [hturn] at hup
      simp_all

/-- An end beside the piece of a row is not exchanged. -/
theorem RowShape.flipEnd_side (h : RowShape w o j p e q) (side : Bool) {a : ℕ}
    (ha : a ≠ p ∧ a ≠ p + 1) : flipEnd w o S (j, side, a) = (j, side, a) := by
  refine flipEnd_of_ne _ rfl ?_ ?_ <;>
    · rw [h.turnAt_eq]
      intro h₁
      simp only [inLeft, inRight] at h₁
      split_ifs at h₁ <;>
        · simp only [Prod.mk.injEq] at h₁
          omega

/-- A strand beside the piece leaves its row on the other side. -/
theorem RowShape.exit_beside (h : RowShape w o j p e q) {side : Bool} {a : ℕ}
    (ha : a < simpleEnds (layer w j) side) (hne : a < p ∨ p + e.ends side ≤ a) :
    ∃ a', exit w (j, side, a) = (j, !side, a') := by
  have htop := h.top
  have hbot : simpleEnds (layer w j) false = p + e.ends false + q := h.bottom_eq.trans h.bottom
  rcases hne with hne | hne
  · cases side
    · exact ⟨_, (h.exit_side.1 a hne).2⟩
    · exact ⟨_, (h.exit_side.1 a hne).1⟩
  · obtain ⟨i, rfl⟩ : ∃ i, a = p + e.ends side + i := ⟨a - (p + e.ends side), by omega⟩
    cases side
    · exact ⟨_, (h.exit_side.2 i (by omega)).2⟩
    · exact ⟨_, (h.exit_side.2 i (by omega)).1⟩

/-- **A walk that turns back up closes a component** at the turn of the row. -/
theorem closes_of_stepEnd (hd : IsRowDiagram w o) {a r : ℕ} (hg : IsEntering w o (j, true, a))
    (hj : 1 ≤ j) (hstep : stepEnd w o S (j, true, a) = (j - 1, false, r)) :
    Closes w o S j ∧ r = turnUp w o j := by
  obtain ⟨q, h⟩ := hd.shape (lt_length_of_lt_simpleEnds hg.1)
  set p := turnAt (layer w j) with hp
  set e := turnPiece (layer w j) with he
  set z := flipEnd w o S (j, true, a) with hz
  have hzE : IsEntering w o z := hg.flipEnd hd
  have hexit : exit w z = (j, true, r) := by
    have h₂ := hzE.1.exit.cross_cross hd.sliced
    change Sliced.cross (exit w z) = _ at hstep
    rw [hstep] at h₂
    rw [← h₂]
    simp [Sliced.cross]
    omega
  have hrdir : dir o j r = true := by
    have h₀ : IsEntering w o (j - 1, false, r) := hstep ▸ hg.stepEnd hd
    have h₁ : dir o (j - 1 + 1) r = true := h₀.2
    rwa [show j - 1 + 1 = j by omega] at h₁
  have hrend : IsEnd w (j, true, r) := hexit ▸ hzE.1.exit
  have hback : exit w (j, true, r) = z := hexit ▸ hzE.1.exit_exit
  have hadir : dir o j a = false := by simpa [along, dir] using hg.2
  have hturnUp : ∀ x, (x = p ∨ x = p + 1) → dir o j (p + 1) = (!dir o j p) →
      dir o j x = true → x = turnUp w o j := by
    intro x hx hnot hxu
    unfold turnUp
    rw [← hp]
    rcases hx with rfl | rfl
    · rw [if_pos hxu]
    · rw [hnot] at hxu
      rw [if_neg (by simpa using hxu)]
  by_cases hflip : z = (j, true, a)
  · -- only a minimum turns a strand from above back up
    have hin : p ≤ r ∧ r < p + e.ends true := by
      by_contra hne
      obtain ⟨a', ha'⟩ := h.exit_beside (side := true) (a := r) hrend (by omega)
      rw [hback, hflip] at ha'
      simp at ha'
    have hmin : e = Elementary.min := by
      have h₁ := h.exit_turn (side := true) (a := r - p) (by omega)
      rw [show p + (r - p) = r by omega, hback, hflip] at h₁
      clear_value e
      cases e <;> simp [Elementary.through] at h₁ hin ⊢
      all_goals simp [Elementary.ends] at hin
      all_goals omega
    refine ⟨Or.inl hmin, hturnUp r ?_ (h.min_turn hmin) hrdir⟩
    rw [hmin] at hin
    simp [Elementary.ends] at hin
    omega
  · -- the crossing is smoothed
    have hS : j ∈ S ∧ e.isCross = true := by
      by_contra hne
      exact hflip (flipEnd_of_not _ hne)
    obtain ⟨hx₀, hx₁⟩ := h.cross hS.2
    have het : e.ends true = 2 ∧ e.ends false = 2 := by
      clear_value e
      cases e <;> simp_all [Elementary.isCross, Elementary.ends]
    have hap : a = p ∨ a = p + 1 := by
      by_contra hne
      exact hflip (h.flipEnd_side true (by omega))
    have hexp : ∀ sd, exit w (j, sd, p) = (j, !sd, p + 1) ∧
        exit w (j, sd, p + 1) = (j, !sd, p) := by
      intro sd
      have h₀ := h.exit_turn (side := sd) (a := 0) (by cases sd <;> omega)
      have h₁ := h.exit_turn (side := sd) (a := 1) (by cases sd <;> omega)
      clear_value e
      cases e <;> simp_all [Elementary.isCross, Elementary.through]
    have hswap : z = Equiv.swap (inLeft o j p) (inRight o j p) (j, true, a) := by
      rw [hz, flipEnd, if_pos hS]
    rcases hap with rfl | rfl
    · rw [show (j, true, p) = inLeft o j p by simp [inLeft, hadir], Equiv.swap_apply_left,
        inRight] at hswap
      cases hb : dir o j (p + 1)
      · rw [hb] at hswap
        simp only [Bool.false_eq_true, if_false] at hswap
        rw [hswap, (hexp true).2] at hexit
        simp at hexit
      · rw [hb] at hswap
        simp only [if_true] at hswap
        rw [hswap, (hexp false).1] at hexit
        obtain rfl : p + 1 = r := by simpa using hexit
        refine ⟨Or.inr ⟨hS.2, hS.1, ?_⟩, hturnUp _ (Or.inr rfl) ?_ hb⟩
        · rw [hadir, hb]; simp
        · rw [hb, hadir]; rfl
    · rw [show (j, true, p + 1) = inRight o j p by simp [inRight, hadir], Equiv.swap_apply_right,
        inLeft] at hswap
      cases hb : dir o j p
      · rw [hb] at hswap
        simp only [Bool.false_eq_true, if_false] at hswap
        rw [hswap, (hexp true).1] at hexit
        simp at hexit
      · rw [hb] at hswap
        simp only [if_true] at hswap
        rw [hswap, (hexp false).2] at hexit
        obtain rfl : p = r := by simpa using hexit
        refine ⟨Or.inr ⟨hS.2, hS.1, ?_⟩, hturnUp _ (Or.inl rfl) ?_ hb⟩
        · rw [hadir, hb]; simp
        · rw [hb, hadir]; rfl

/-- **A time for which a smoothed diagram is climbed.**  It starts at the last minimum and
increases along the walk above the row `K`; either there is one cycle and `K` is the last row, or
the component that is passed last closes in the row `K`. -/
theorem exists_time (hd : IsRowDiagram w o) (S : Finset ℕ) :
    ∃ (T : ℕ × Bool × ℕ → ℕ) (K : ℕ) (s₀ : Entering w o),
      s₀.1.2.1 = false ∧ levelOf s₀.1 = w.length - 1 ∧ T s₀.1 = 0 ∧
      (∀ g h : Entering w o, T g.1 = T h.1 → g = h) ∧
      (∀ g : Entering w o, (stepPerm hd S).SameCycle s₀ g → stepPerm hd S g ≠ s₀ →
        T (stepPerm hd S g).1 = T g.1 + 1) ∧
      (∀ g h : Entering w o, (stepPerm hd S).SameCycle s₀ g →
        ¬(stepPerm hd S).SameCycle s₀ h → T g.1 < T h.1) ∧
      (∀ g, IsEntering w o g → g.1 < K → T g < T (stepEnd w o S g)) ∧
      ((K = w.length - 1 ∧ ∀ g, (stepPerm hd S).SameCycle s₀ g) ∨
        (K + 1 < w.length ∧ (∃ g, ¬(stepPerm hd S).SameCycle s₀ g) ∧ Closes w o S K ∧
          ∀ r < simpleEnds (layer w K) true, r ≠ turnAt (layer w K) →
            r ≠ turnAt (layer w K) + 1 → dir o K r = false →
            T (entry o K r) < T (entry o K (turnUp w o K)))) := by
  classical
  set f := stepPerm hd S with hf
  obtain ⟨r₀, hs₀, huniq⟩ := hd.exists_last
  set s₀ : Entering w o := ⟨_, hs₀⟩ with hs₀def
  have hlev : ∀ g : Entering w o, levelOf g.1 < w.length := fun g => g.2.levelOf_lt hd
  have h2 := hd.two_le
  have hs₀lev : levelOf s₀.1 = w.length - 1 := by
    show w.length - 2 + 1 = w.length - 1
    omega
  -- the lowest upward point of a cycle
  set IsTop : Entering w o → Entering w o → Prop := fun g h =>
    f.SameCycle g h ∧ h.1.2.1 = false ∧ ∀ h', f.SameCycle g h' → levelOf h'.1 ≤ levelOf h.1
    with hTop
  have hex : ∀ g, ∃ h, IsTop g h := by
    intro g
    obtain ⟨h, hh, hmax⟩ := Finset.exists_max_image (univ.filter fun h => f.SameCycle g h)
      (fun h => levelOf h.1) ⟨g, by simp [Equiv.Perm.SameCycle.refl]⟩
    simp only [mem_filter, mem_univ, true_and] at hh hmax
    cases hup : h.1.2.1
    · exact ⟨h, hh, hup, hmax⟩
    · have hfh : f.SameCycle g (f h) := Equiv.Perm.sameCycle_apply_right.2 hh
      have h₁ : levelOf h.1 = h.1.1 := by simp [levelOf, hup]
      have h₂ := hmax (f h) hfh
      cases hup' : (f h).1.2.1
      · have h₃ := fst_eq_levelOf_stepEnd hd h.2 (S := S) hup'
        refine ⟨f h, hfh, hup', fun h' hh' => (hmax h' hh').trans ?_⟩
        rw [h₁, h₃]
        rfl
      · exfalso
        have h₃ : levelOf (f h).1 = (exit w (flipEnd w o S h.1)).1 + 1 := by
          have h₄ : (f h).1 = Sliced.cross (exit w (flipEnd w o S h.1)) := rfl
          rw [h₄] at hup' ⊢
          revert hup'
          generalize exit w (flipEnd w o S h.1) = z
          obtain ⟨i, sd, b⟩ := z
          cases sd <;> simp [Sliced.cross, levelOf]
        rw [h₁, h₃, show (exit w (flipEnd w o S h.1)).1 = h.1.1 from
          flipEnd_fst (w := w) (o := o) (S := S) h.1] at h₂
        omega
  set start : Entering w o → Entering w o := fun g => @Classical.epsilon _ ⟨g⟩ (IsTop g) with hst
  have hspec : ∀ g, IsTop g (start g) := fun g => Classical.epsilon_spec (hex g)
  have hconst : ∀ g h, f.SameCycle g h → start g = start h := by
    intro g h hgh
    have : IsTop g = IsTop h := funext fun x => propext
      ⟨fun ⟨a, b, c⟩ => ⟨hgh.symm.trans a, b, fun h' hh' => c h' (hgh.trans hh')⟩,
        fun ⟨a, b, c⟩ => ⟨hgh.trans a, b, fun h' hh' => c h' (hgh.symm.trans hh')⟩⟩
    simp only [hst, this]
  have hcyc : ∀ g, f.SameCycle (start g) g := fun g => (hspec g).1.symm
  have hstart₀ : start s₀ = s₀ := by
    obtain ⟨h₁, h₂, h₃⟩ := hspec s₀
    refine Subtype.ext (huniq _ (start s₀).2 h₂ ?_)
    have := h₃ s₀ (Equiv.Perm.SameCycle.refl f s₀)
    have := hlev (start s₀)
    omega
  -- the cycle that closes first
  obtain ⟨g₀, -, hmin⟩ := Finset.exists_min_image univ (fun g => levelOf (start g).1)
    ⟨s₀, mem_univ _⟩
  set K := levelOf (start g₀).1 with hK
  set wt : Entering w o → ℕ := fun g => if g = s₀ then 0 else if g = start g₀ then 2 else 1
    with hwt
  obtain ⟨T', hinj, hord, hsucc, hzero⟩ := exists_listing f start hcyc hconst wt
  set T : ℕ × Bool × ℕ → ℕ := fun g => if h : IsEntering w o g then T' ⟨g, h⟩ else 0 with hT
  have hTval : ∀ g : Entering w o, T g.1 = T' g := fun g => dif_pos g.2
  have hstar : ∀ g, f.SameCycle s₀ g ↔ start g = s₀ := fun g =>
    ⟨fun h => (hconst _ _ h).symm.trans hstart₀, fun h => h ▸ hcyc g⟩
  refine ⟨T, K, s₀, rfl, hs₀lev, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hTval]
    refine hzero s₀ (if_pos rfl) hstart₀ fun h hh => ?_
    by_contra hne
    simp only [hwt, if_neg hne] at hh
    split_ifs at hh
  · intro g h e
    rw [hTval, hTval] at e
    exact hinj e
  · intro g hg hne
    rw [hTval, hTval]
    exact hsucc g (by rwa [(hstar g).1 hg])
  · intro g h hg hh
    rw [hTval, hTval]
    refine hord g h ?_
    rw [hstar] at hg hh
    simp only [hwt, hg, if_true, if_neg hh]
    split_ifs <;> omega
  · intro g hg hlt
    have hval : T (stepEnd w o S g) = T' (f ⟨g, hg⟩) := hTval (f ⟨g, hg⟩)
    rw [hval, show T g = T' ⟨g, hg⟩ from hTval ⟨g, hg⟩, hsucc _ ?_]
    · omega
    intro he
    obtain ⟨-, hup, -⟩ := hspec ⟨g, hg⟩
    rw [← he] at hup
    have h₁ : g.1 = levelOf (f ⟨g, hg⟩).1 := fst_eq_levelOf_stepEnd hd hg hup
    rw [he] at h₁
    have := hmin ⟨g, hg⟩ (mem_univ _)
    omega
  by_cases hall : ∀ g, f.SameCycle s₀ g
  · refine Or.inl ⟨?_, hall⟩
    rw [hK, (hstar g₀).1 (hall g₀), hs₀lev]
  refine Or.inr ?_
  obtain ⟨g₁, hg₁⟩ := not_forall.1 hall
  have hKlt : K + 1 < w.length := by
    have hle := hlev (start g₀)
    by_contra hge
    have heq : ∀ g, start g = s₀ := fun g => by
      obtain ⟨-, h₂, -⟩ := hspec g
      refine Subtype.ext (huniq _ (start g).2 h₂ ?_)
      have := hmin g (mem_univ _)
      have := hlev (start g)
      omega
    exact hg₁ ((hstar g₁).2 (heq g₁))
  have hg₀ : start g₀ ≠ s₀ := fun h => by
    rw [hK, h, hs₀lev] at hKlt
    omega
  refine ⟨hKlt, ⟨g₁, hg₁⟩, ?_⟩
  obtain ⟨-, hup, hmax⟩ := hspec g₀
  obtain ⟨g, hg⟩ := f.surjective (start g₀)
  have hcycg : f.SameCycle g₀ g := by
    rw [← Equiv.Perm.sameCycle_apply_right, hg]
    exact (hspec g₀).1
  have hgfst : g.1.1 = K := by
    rw [hK, ← hg]
    exact fst_eq_levelOf_stepEnd hd g.2 (by rw [← stepPerm_val hd S g, ← hf, hg]; exact hup)
  have hgdown : g.1.2.1 = true := by
    have := hmax g hcycg
    rw [← hK] at this
    cases h : g.1.2.1
    · simp only [levelOf, h, Bool.false_eq_true, if_false] at this
      omega
    · rfl
  have hgval : g.1 = (K, true, g.1.2.2) := by rw [← hgfst, ← hgdown]
  have hsval : (start g₀).1 = (K - 1, false, (start g₀).1.2.2) := by
    refine Prod.ext ?_ (Prod.ext hup rfl)
    show (start g₀).1.1 = K - 1
    simp [hK, levelOf, hup]
  have hK1 : 1 ≤ K := by simp [hK, levelOf, hup]
  obtain ⟨hcl, hr⟩ := closes_of_stepEnd hd (S := S) (a := g.1.2.2) (r := (start g₀).1.2.2)
    (hgval ▸ g.2) hK1 (by rw [← hgval, ← stepPerm_val hd S g, ← hf, hg]; exact hsval)
  refine ⟨hcl, fun r hr' hne₁ hne₂ hdown => ?_⟩
  have hupE : entry o K (turnUp w o K) = (start g₀).1 := by
    have h₁ : dir o (K - 1 + 1) (start g₀).1.2.2 = true := by
      have := (start g₀).2.2
      rw [hsval] at this
      exact this
    rw [show K - 1 + 1 = K by omega] at h₁
    rw [← hr, hsval]
    simp [entry, h₁]
  have hgE : IsEntering w o (K, true, r) := ⟨hr', show (!dir o K r) = true by rw [hdown]; rfl⟩
  rw [hupE, show entry o K r = (K, true, r) by simp [entry, hdown],
    hTval (⟨_, hgE⟩ : Entering w o), hTval]
  refine hord _ _ ?_
  have hne : start ⟨_, hgE⟩ ≠ start g₀ := by
    intro hh
    obtain ⟨q, hs⟩ := hd.shape (show K < w.length by omega)
    have hends : (turnPiece (layer w K)).ends true ≤ 2 := by
      cases turnPiece (layer w K) <;> simp [Elementary.ends]
    obtain ⟨a', ha'⟩ := hs.exit_beside (side := true) (a := r) hr' (by omega)
    have hcy : f.SameCycle g₀ (f ⟨_, hgE⟩) := Equiv.Perm.sameCycle_apply_right.2 <|
      ((hspec g₀).1.trans (hh ▸ hcyc ⟨_, hgE⟩))
    have h₁ := hmax _ hcy
    have h₂ : (f ⟨_, hgE⟩).1 = (K + 1, true, a') := by
      show Sliced.cross (exit w (flipEnd w o S (K, true, r))) = _
      rw [hs.flipEnd_side true ⟨hne₁, hne₂⟩, ha']
      rfl
    rw [h₂, ← hK] at h₁
    simp only [levelOf, if_true] at h₁
    omega
  have hfix : start (start g₀) = start g₀ := hconst _ _ (hcyc g₀)
  show wt (start _) < wt (start (start g₀))
  rw [hfix]
  simp only [hwt, if_neg hg₀, if_true, if_neg hne]
  split_ifs <;> omega

end BorderedKnot.StateSum
