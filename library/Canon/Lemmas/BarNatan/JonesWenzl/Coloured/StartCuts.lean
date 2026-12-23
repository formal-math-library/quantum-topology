/-
Cuts with one box on every arc, placed where the arc sets out.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.ComposeSlots
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BoxChains

/-!
# A box on every arc

In a diagram with a box on every arc and on every closed arc, each named by where the arc sets
out, every arc at a marked point meets a box, the directions run through the boxes from bottom to
top, and a value that the ends of each arc share with its box is the same along the arcs left by
the cuts.

## Main results

* `BarNatan.ArcDiagram.isStartCut_of_equiv`: the boxes named by numbers of the starting ends.
* `BarNatan.ArcDiagram.IsStartCut.pair_oldEnd`,
  `BarNatan.ArcDiagram.IsStartCut.boxedOut_pair`: arcs meet boxes and are directed.
* `BarNatan.ArcDiagram.IsStartCut.cutValue_pair`: values along the arcs left by the cuts.
* `BarNatan.ArcDiagram.exists_joinEnd_pair`: a substituted diagram with its holes named anew.
-/

namespace BarNatan

namespace ArcDiagram

variable {ι κ : Type} {ks : ι → ℕ} {k : ℕ} {A : ArcDiagram ι ks k}
  {start : ArcEnd ι ks k → Bool}

/-- One box for the number of each starting end and one for each closed arc. -/
theorem isStartCut_of_equiv {N : ℕ} (e : ArcEnd ι ks k ≃ Fin N)
    (hstart : ∀ x, start (A.pair x) = !start x) :
    IsStartCut A start (fun j : {i : Fin N // start (e.symm i) = true} ⊕ₗ Fin A.loops =>
      Sum.elim (fun i => some fun _ : Fin 1 => e.symm i.1) (fun _ => none) (ofLex j)) := by
  refine ⟨hstart, ?_, fun x => ⟨fun hx => ?_, ?_⟩, ?_⟩
  · constructor
    · rintro ⟨j, p⟩ ⟨j', p'⟩ x h h'
      obtain ⟨f, hf, rfl⟩ := cutPoint_eq_some_iff.1 h
      obtain ⟨f', hf', e'⟩ := cutPoint_eq_some_iff.1 h'
      rcases j with i | l
      · rcases j' with i' | l'
        · cases hf
          cases hf'
          obtain rfl : i' = i := Subtype.ext (e.symm.injective e')
          rw [Subsingleton.elim p p']
        · cases hf'
      · cases hf
    · rintro ⟨j, p⟩ ⟨j', p'⟩ x h h'
      obtain ⟨f, hf, rfl⟩ := cutPoint_eq_some_iff.1 h
      obtain ⟨f', hf', e'⟩ := cutPoint_eq_some_iff.1 h'
      rcases j with i | l
      · rcases j' with i' | l'
        · cases hf
          cases hf'
          have h2 := hstart (e.symm i.1)
          rw [← e', i.2, i'.2] at h2
          cases h2
        · cases hf'
      · cases hf
  · exact ⟨toLex (Sum.inl ⟨e x, by rw [Equiv.symm_apply_apply]; exact hx⟩), fun _ => x,
      congrArg some (funext fun _ => e.symm_apply_apply x), rfl⟩
  · rintro ⟨j, f, hf, rfl⟩
    rcases j with i | l
    · cases hf
      exact i.2
    · cases hf
  · refine (Nat.card_congr ?_).trans (Nat.card_fin _)
    exact
      { toFun := fun
          | ⟨Sum.inl _, h⟩ => absurd h (Option.some_ne_none _)
          | ⟨Sum.inr l, _⟩ => l
        invFun := fun l => ⟨toLex (Sum.inr l), rfl⟩
        left_inv := fun
          | ⟨Sum.inl _, h⟩ => absurd h (Option.some_ne_none _)
          | ⟨Sum.inr _, _⟩ => rfl
        right_inv := fun _ => rfl }

/-- A value on the marked points and one on the boxes, on the marked points after the cuts. -/
def cutValue {L : Type*} (g : ArcEnd ι ks k → L) (h : κ → L) : BoxedEnd ι κ ks k → L
  | Sum.inl q => g (Sum.inl q)
  | Sum.inr ⟨Sum.inl i, p⟩ => g (Sum.inr ⟨i, p⟩)
  | Sum.inr ⟨Sum.inr j, _⟩ => h j

/-- The value at a marked point. -/
theorem cutValue_oldEnd {L : Type*} (g : ArcEnd ι ks k → L) (h : κ → L)
    (x : ArcEnd ι ks k) : cutValue g h (oldEnd x) = g x := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- Going straight through a box keeps the value. -/
theorem cutValue_boxSwap {L : Type*} (g : ArcEnd ι ks k → L) (h : κ → L) :
    ∀ y, cutValue g h (boxSwap y) = cutValue g h y
  | Sum.inl _ => rfl
  | Sum.inr ⟨Sum.inl _, _⟩ => rfl
  | Sum.inr ⟨Sum.inr _, _⟩ => rfl

/-- What stays in place straight through the boxes is a marked point. -/
theorem exists_oldEnd_of_boxSwap_eq : ∀ {y : BoxedEnd ι κ ks k}, boxSwap y = y →
    ∃ x, oldEnd x = y
  | Sum.inl q, _ => ⟨Sum.inl q, rfl⟩
  | Sum.inr ⟨Sum.inl i, p⟩, _ => ⟨Sum.inr ⟨i, p⟩, rfl⟩
  | Sum.inr ⟨Sum.inr j, q⟩, h => by
    have e : (q : Fin (1 + 1)).rev = q :=
      eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2
    exact absurd e ((by decide : ∀ r : Fin (1 + 1), r.rev ≠ r) q)

/-- The value at the given end of a band, or the value of a box without one. -/
def bandValue {α L : Type*} (g : α → L) : ∀ o : Option (Fin 1 → α), (o = none → L) → L
  | some f, _ => g (f 0)
  | none, v => v rfl

/-- A box with a band takes the value at the given end. -/
theorem bandValue_of_some {α L : Type*} (g : α → L) {o : Option (Fin 1 → α)}
    (v : o = none → L) {f : Fin 1 → α} (h : o = some f) : bandValue g o v = g (f 0) := by
  subst h
  rfl

/-- A box without a band has its own value. -/
theorem bandValue_of_none {α L : Type*} (g : α → L) {o : Option (Fin 1 → α)}
    (v : o = none → L) (h : o = none) : bandValue g o v = v h := by
  subst h
  rfl

/-- A box of one strand has a bottom and a top. -/
theorem eq_zero_or_eq_one (q : Fin (1 + 1)) : q = (0 : Fin 2) ∨ q = (1 : Fin 2) := by
  fin_cases q
  · exact Or.inl rfl
  · exact Or.inr rfl

namespace IsStartCut

variable {b : κ → Option (Fin 1 → ArcEnd ι ks k)}

/-- Every marked point is the given end of a box or the other end of its arc. -/
theorem exists_box (h : IsStartCut A start b) (x : ArcEnd ι ks k) :
    ∃ j f, b j = some f ∧ (f 0 = x ∨ A.pair (f 0) = x) := by
  cases hx : start x
  · obtain ⟨j, f, hf, e⟩ := (h.given_iff (A.pair x)).1 (by rw [h.start_pair, hx]; rfl)
    exact ⟨j, f, hf, Or.inr (by rw [e, A.pair_pair])⟩
  · obtain ⟨j, f, hf, e⟩ := (h.given_iff x).1 hx
    exact ⟨j, f, hf, Or.inl e⟩

/-- The given end of a box sets out. -/
theorem start_given (h : IsStartCut A start b) {j : κ} {f : Fin 1 → ArcEnd ι ks k}
    (hf : b j = some f) : start (f 0) = true :=
  (h.given_iff _).2 ⟨j, f, hf, rfl⟩

variable [DecidableEq ι] [Fintype κ]

/-- The given end is joined to the bottom of its box. -/
theorem pair_given (h : IsStartCut A start b) {j : κ} {f : Fin 1 → ArcEnd ι ks k}
    (hf : b j = some f) :
    (cutBands A b h.isCut).pair (oldEnd (f 0)) = botEnd ks k j :=
  cutPair_of_given h.isCut hf 0

/-- The other end is joined to the top of the box. -/
theorem pair_pair_given (h : IsStartCut A start b) {j : κ} {f : Fin 1 → ArcEnd ι ks k}
    (hf : b j = some f) :
    (cutBands A b h.isCut).pair (oldEnd (A.pair (f 0))) = topEnd ks k j :=
  cutPair_of_pair_given h.isCut hf 0

/-- The bottom of a box with a band is joined to its given end. -/
theorem pair_botEnd (h : IsStartCut A start b) {j : κ} {f : Fin 1 → ArcEnd ι ks k}
    (hf : b j = some f) :
    (cutBands A b h.isCut).pair (botEnd ks k j) = oldEnd (f 0) :=
  cutPair_boxBottom h.isCut hf 0

/-- The top of a box with a band is joined to the other end. -/
theorem pair_topEnd (h : IsStartCut A start b) {j : κ} {f : Fin 1 → ArcEnd ι ks k}
    (hf : b j = some f) :
    (cutBands A b h.isCut).pair (topEnd ks k j) = oldEnd (A.pair (f 0)) :=
  cutPair_boxTop h.isCut hf 0

/-- Every arc at a marked point leads to a box. -/
theorem pair_oldEnd (h : IsStartCut A start b) (x : ArcEnd ι ks k) :
    ∃ j q, (cutBands A b h.isCut).pair (oldEnd x) = cutBox (fun _ => 1) ks k j q := by
  obtain ⟨j, f, hf, rfl | rfl⟩ := h.exists_box x
  · exact ⟨j, _, h.pair_given hf⟩
  · exact ⟨j, _, h.pair_pair_given hf⟩

/-- The directions run along the arcs left by the cuts. -/
theorem boxedOut_pair (h : IsStartCut A start b) (y : BoxedEnd ι κ ks k) :
    boxedOut start ((cutBands A b h.isCut).pair y) = !boxedOut start y := by
  induction y using cut_cases with
  | old x =>
    rw [boxedOut_oldEnd]
    obtain ⟨j, f, hf, rfl | rfl⟩ := h.exists_box x
    · rw [h.pair_given hf, h.start_given hf]
      rfl
    · rw [h.pair_pair_given hf, h.start_pair, h.start_given hf]
      rfl
  | box j q =>
    rcases hj : b j with - | f
    · rw [show (cutBands A b h.isCut).pair (cutBox (fun _ => 1) ks k j q) = _ from
        cutPair_cutBox_none h.isCut hj q]
      rcases eq_zero_or_eq_one q with rfl | rfl <;> rfl
    · rcases eq_zero_or_eq_one q with rfl | rfl
      · rw [h.pair_botEnd hj, boxedOut_oldEnd, h.start_given hj]
        rfl
      · rw [h.pair_topEnd hj, boxedOut_oldEnd, h.start_pair, h.start_given hj]
        rfl

/-- **Values along the arcs left by the cuts.**  A value that the two ends of each arc share with
its box is the same at both ends of every arc after the cuts. -/
theorem cutValue_pair (h : IsStartCut A start b) {L : Type*} {g : ArcEnd ι ks k → L}
    {v : κ → L} (hg : ∀ j f, b j = some f → g (f 0) = v j ∧ g (A.pair (f 0)) = v j)
    (y : BoxedEnd ι κ ks k) :
    cutValue g v ((cutBands A b h.isCut).pair y) = cutValue g v y := by
  induction y using cut_cases with
  | old x =>
    rw [cutValue_oldEnd]
    obtain ⟨j, f, hf, rfl | rfl⟩ := h.exists_box x
    · rw [h.pair_given hf, (hg j f hf).1]
      rfl
    · rw [h.pair_pair_given hf, (hg j f hf).2]
      rfl
  | box j q =>
    rcases hj : b j with - | f
    · rw [show (cutBands A b h.isCut).pair (cutBox (fun _ => 1) ks k j q) = _ from
        cutPair_cutBox_none h.isCut hj q]
      rfl
    · rcases eq_zero_or_eq_one q with rfl | rfl
      · rw [h.pair_botEnd hj, cutValue_oldEnd, (hg j f hj).1]
        rfl
      · rw [h.pair_topEnd hj, cutValue_oldEnd, (hg j f hj).2]
        rfl

end IsStartCut

/-- A substituted diagram with its holes named anew. -/
theorem exists_joinEnd_pair {ι : Type} {μ : ι → Type} {ls : ∀ i, μ i → ℕ} {ι' : Type}
    {ks' : ι' → ℕ} (S : ArcDiagram (Σ i, μ i) (fun x => ls x.1 x.2) k)
    (e : (Σ i, μ i) ≃ ι')
    (h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c) :
    ∃ G : ArcDiagram ι' ks' k,
      (∀ x, G.pair (joinEnd e h x) = joinEnd e h (S.pair x)) ∧ G.loops = S.loops := by
  obtain rfl : (fun c => ls (e.symm c).1 (e.symm c).2) = ks' := funext h
  exact ⟨S.reindex e, fun x => congrArg (fun y => reindexEnd e (S.pair y))
    (reindexEndSymm_reindexEnd e x), rfl⟩

end ArcDiagram

end BarNatan
