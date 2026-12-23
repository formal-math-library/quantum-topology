/-
The chains of far squares that leave a face through its edges.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Complexity
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Pivot

/-!
# Chains of far squares

From an edge of a face go on through opposite edges while the faces met are unmarked squares at
least a given distance from the marked faces.  These chains are those of the same map with all
other faces marked, so they end, pass no square twice and can be walked backwards.

## Main definitions

* `Sutured.Nice.IsFar`, `Sutured.Nice.IsStrip`: the squares and the chains.
* `Sutured.Nice.Along`, `Sutured.Nice.OnRoute`: the faces passed and the darts on crossed edges.

## Main results

* `Sutured.Nice.exists_isStrip`, `Sutured.Nice.IsStrip.reverse`, `Sutured.Nice.IsStrip.eq_or`.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

namespace Sutured.Nice

variable {L : LineMap} {d : ℕ} {q : L.toMap.Dart} {N : ℕ}

/-- An unmarked square at distance at least `d`. -/
def IsFar (L : LineMap) (d : ℕ) (x : L.toMap.Dart) : Prop :=
  ¬ L.toMap.marked x ∧ L.toMap.half x = 2 ∧ d ≤ L.distAcross x

/-- The dart beyond the `i`-th edge of the path from `q`. -/
abbrev across (L : LineMap) (q : L.toMap.Dart) (i : ℕ) : L.toMap.Dart :=
  L.toMap.fA (L.toMap.next^[i] q)

/-- The path from `q` passes `N` far squares and then a face that is none. -/
structure IsStrip (L : LineMap) (d : ℕ) (q : L.toMap.Dart) (N : ℕ) : Prop where
  /-- It passes far squares. -/
  square : ∀ i < N, IsFar L d (across L q i)
  /-- It stops. -/
  stop : ¬ IsFar L d (across L q N)

/-- The dart lies in one of the squares passed. -/
def Along (L : LineMap) (q : L.toMap.Dart) (N : ℕ) (x : L.toMap.Dart) : Prop :=
  ∃ i < N, L.toMap.SameFace (across L q i) x

/-- The dart is at an end of one of the edges crossed. -/
def OnRoute (L : LineMap) (q : L.toMap.Dart) (N : ℕ) (x : L.toMap.Dart) : Prop :=
  ∃ i ≤ N, ∃ e f, alphaEnd (fun _ : Fin 1 => L.toMap.next^[i] q) (0, e, f) = x

/-- Being a far square belongs to the face. -/
theorem IsFar.congr {x y : L.toMap.Dart} (h : L.toMap.SameFace x y) (hx : IsFar L d x) :
    IsFar L d y :=
  ⟨mt h.marked_iff.2 hx.1, h.half_eq.trans hx.2.1, hx.2.2.trans (LineMap.distAcross_congr h).le⟩

/-- The same map in which all but the far squares are marked. -/
@[reducible]
def farMap (L : LineMap) (d : ℕ) : SquareMap :=
  { L.toMap with
    marked := fun x => ¬ IsFar L d x
    marked_sA := fun x => not_congr
      ⟨IsFar.congr (sameFace_sA x).symm, IsFar.congr (sameFace_sA x)⟩
    marked_sB := fun x => not_congr
      ⟨IsFar.congr (sameFace_sB x).symm, IsFar.congr (sameFace_sB x)⟩ }

/-- The passable faces of the remarked map are the far squares. -/
theorem isPassable_farMap {x : L.toMap.Dart} :
    (farMap L d).IsPassable 0 x ↔ IsFar L d x :=
  ⟨fun h => not_not.1 h.1, fun h => ⟨not_not.2 h, h.2.1, Nat.zero_le _⟩⟩

/-- The strips are the chains of the remarked map. -/
theorem IsStrip.isChain (h : IsStrip L d q N) : (farMap L d).IsChain 0 q N :=
  ⟨fun i hi => isPassable_farMap.2 (h.square i hi), fun hs => h.stop (isPassable_farMap.1 hs)⟩

/-- A chain of the remarked map is a strip. -/
theorem isStrip_of_isChain (h : (farMap L d).IsChain 0 q N) : IsStrip L d q N :=
  ⟨fun i hi => isPassable_farMap.1 (h.passable i hi), fun hs => h.stop (isPassable_farMap.2 hs)⟩

/-- A path that starts off the far squares has a strip. -/
theorem exists_isStrip (hq : ¬ IsFar L d q) : ∃ N, IsStrip L d q N :=
  (exists_isChain (M := farMap L d) (mt isPassable_farMap.1 hq)).imp fun _ => isStrip_of_isChain

/-- The length is determined. -/
theorem IsStrip.unique (h : IsStrip L d q N) {N' : ℕ} (h' : IsStrip L d q N') : N = N' :=
  h.isChain.unique h'.isChain

/-- Going on from the other end of the edge. -/
theorem IsStrip.next_sA (h : IsStrip L d q N) :
    ∀ i ≤ N, L.toMap.next^[i] (L.toMap.sA q) = L.toMap.sA (L.toMap.next^[i] q) := by
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro hi
    rw [iterate_succ_apply', iterate_succ_apply', ih (by omega), SquareMap.next, SquareMap.next,
      ← L.toMap.sA_fA, sA_sB_comm (h.square i (by omega)).2.1]

/-- The faces beyond the edges seen from the other end. -/
theorem IsStrip.across_sA (h : IsStrip L d q N) {i : ℕ} (hi : i ≤ N) :
    across L (L.toMap.sA q) i = L.toMap.sA (across L q i) := by
  rw [across, h.next_sA i hi, ← L.toMap.sA_fA]

/-- The strip from the other end. -/
theorem IsStrip.sA (h : IsStrip L d q N) : IsStrip L d (L.toMap.sA q) N where
  square i hi := h.across_sA hi.le ▸ (h.square i hi).congr (sameFace_sA _)
  stop hs := h.stop ((h.across_sA le_rfl ▸ hs).congr (sameFace_sA _).symm)

/-- The squares passed do not depend on the end. -/
theorem IsStrip.along_sA (h : IsStrip L d q N) {x : L.toMap.Dart} :
    Along L (L.toMap.sA q) N x ↔ Along L q N x :=
  exists_congr fun i => and_congr_right fun hi => by rw [h.across_sA hi.le, sameFace_sA_left]

/-- The squares passed are far. -/
theorem IsStrip.isFar_of_along (h : IsStrip L d q N) {x : L.toMap.Dart} (hx : Along L q N x) :
    IsFar L d x := by
  obtain ⟨i, hi, hs⟩ := hx
  exact (h.square i hi).congr hs

/-- The face at the end is none of those passed, and none is passed twice. -/
theorem IsStrip.distinct (h : IsStrip L d q N) (hq : ¬ IsFar L d q) {i l : ℕ} (hil : i < l)
    (hl : l ≤ N) : ¬ L.toMap.SameFace (across L q i) (across L q l) := by
  intro hs
  rcases hl.lt_or_eq with hl | rfl
  · refine h.isChain.not_sameFace (mt isPassable_farMap.1 hq) (i := i + 1) (j := l + 1)
      (by omega) (by omega) ?_
    show L.toMap.SameFace (L.toMap.next^[i + 1] q) (L.toMap.next^[l + 1] q)
    rw [iterate_succ_apply', iterate_succ_apply']
    exact (sameFace_next _).symm.trans (hs.trans (sameFace_next _))
  · exact h.stop ((h.square i hil).congr hs)

/-- The strip does not come back to the edge it started from. -/
theorem IsStrip.across_ne (h : IsStrip L d q N) :
    across L q N ≠ q ∧ across L q N ≠ L.toMap.sA q := by
  refine ⟨fun e => ?_, fun e => h.isChain.ne_reverse le_rfl (Nat.zero_le N) ?_⟩
  · have := congrArg L.toMap.parity e
    simp [across] at this
  · show L.toMap.next^[N] q = L.toMap.fA (L.toMap.sA q)
    rw [← e, across, L.toMap.fA_fA]

/-- The strip backwards. -/
theorem IsStrip.reverse (h : IsStrip L d q N) (hq : ¬ IsFar L d q) :
    IsStrip L d (L.toMap.sA (across L q N)) N :=
  isStrip_of_isChain <| by
    have := h.isChain.reverse (mt isPassable_farMap.1 hq)
    rwa [show (farMap L d).fA ((farMap L d).sA ((farMap L d).next^[N] q)) =
      L.toMap.sA (across L q N) from (L.toMap.sA_fA _).symm] at this

/-- The strip backwards ends where it started. -/
theorem IsStrip.across_reverse (h : IsStrip L d q N) :
    across L (L.toMap.sA (across L q N)) N = L.toMap.sA q := by
  have := h.isChain.next_iterate_reverse le_rfl
  rw [Nat.sub_self, iterate_zero_apply] at this
  show L.toMap.fA _ = _
  rw [show L.toMap.sA (across L q N) = L.toMap.fA (L.toMap.sA (L.toMap.next^[N] q)) from
    L.toMap.sA_fA _]
  exact (congrArg L.toMap.fA this).trans (L.toMap.fA_fA _)

/-- Two strips with a common square are the same, backwards or forwards. -/
theorem IsStrip.eq_or (h : IsStrip L d q N) {q' : L.toMap.Dart} {N' : ℕ}
    (h' : IsStrip L d q' N') (hq : ¬ IsFar L d q) (hq' : ¬ IsFar L d q')
    (hp : L.toMap.parity q' = L.toMap.parity q) {x : L.toMap.Dart} (hx : Along L q N x)
    (hx' : Along L q' N' x) : q' = q ∨ q' = L.toMap.sA (across L q N) := by
  have key : ∀ {p p' : L.toMap.Dart} {n n' : ℕ}, IsStrip L d p n → IsStrip L d p' n' →
      ¬ IsFar L d p → ¬ IsFar L d p' → ∀ a b, a ≤ n → b ≤ n' → a ≤ b →
      L.toMap.next^[a] p = L.toMap.next^[b] p' → p = p' := by
    intro p p' n n' _ g hp _ a b _ hb hab e
    rw [show b = a + (b - a) by omega, iterate_add_apply] at e
    have e' := (next_injective (M := L.toMap)).iterate a e
    rcases hc : b - a with - | c <;> rw [hc] at e'
    · exact e'
    · rw [iterate_succ_apply'] at e'
      exact absurd ((g.square c (by omega)).congr (e' ▸ sameFace_next _)) hp
  obtain ⟨i, hi, hx⟩ := hx
  obtain ⟨l, hl, hx'⟩ := hx'
  have hs : L.toMap.SameFace (L.toMap.next^[i + 1] q) (L.toMap.next^[l + 1] q') := by
    rw [iterate_succ_apply', iterate_succ_apply']
    exact (sameFace_next _).symm.trans ((hx.trans hx'.symm).trans (sameFace_next _))
  obtain ⟨k, hk, e | e⟩ := sameFace_iff_exists.1 hs
  swap
  · have := congrArg L.toMap.parity e
    rw [L.toMap.parity_sA, parity_rot_iterate, parity_next_iterate, parity_next_iterate, hp] at this
    simp at this
  have h2 : L.toMap.half (L.toMap.next^[i + 1] q) = 2 := by
    rw [iterate_succ_apply']
    exact ((h.square i hi).congr (sameFace_next _)).2.1
  rw [h2] at hk
  interval_cases k
  · rw [iterate_zero_apply] at e
    rcases le_total (l + 1) (i + 1) with hle | hle
    · exact Or.inl (key h' h hq' hq _ _ (by omega) (by omega) hle e)
    · exact Or.inl (key h h' hq hq' _ _ (by omega) (by omega) hle e.symm).symm
  · right
    rw [iterate_one, SquareMap.rot, iterate_succ_apply' L.toMap.next i, SquareMap.next,
      sA_sB_comm (h.square i hi).2.1, L.toMap.sB_sB, L.toMap.sA_fA] at e
    have hrev := h.isChain.next_iterate_reverse (m := N - i) (by omega)
    rw [show N - (N - i) = i by omega] at hrev
    have hq'' : ¬ IsFar L d (L.toMap.sA (across L q N)) := fun hf =>
      h.stop (hf.congr (sameFace_sA _).symm)
    have e₂ : L.toMap.next^[N - i] (L.toMap.sA (across L q N)) = L.toMap.next^[l + 1] q' := by
      rw [e, show L.toMap.sA (across L q N) = L.toMap.fA (L.toMap.sA (L.toMap.next^[N] q)) from
        L.toMap.sA_fA _]
      exact hrev
    rcases le_total (l + 1) (N - i) with hle | hle
    · exact key h' (h.reverse hq) hq' hq'' _ _ (by omega) (by omega) hle e₂.symm
    · exact (key (h.reverse hq) h' hq'' hq' _ _ (by omega) (by omega) hle e₂).symm

/-- A crossed edge lies in a square, at the start or at the end. -/
theorem IsStrip.onRoute_cases (h : IsStrip L d q N) {x : L.toMap.Dart} (hx : OnRoute L q N x) :
    (x = q ∨ x = L.toMap.sA q) ∨ IsFar L d x ∧ Along L q N x ∨
      (x = across L q N ∨ x = L.toMap.sA (across L q N)) := by
  obtain ⟨i, hi, e, f, rfl⟩ := hx
  cases f
  · rcases i with - | i
    · exact Or.inl (by cases e <;> simp [alphaEnd])
    have hal : Along L q N (alphaEnd (fun _ : Fin 1 => L.toMap.next^[i + 1] q) (0, e, false)) := by
      refine ⟨i, by omega, ?_⟩
      rw [iterate_succ_apply']
      cases e
      · exact sameFace_next _
      · exact sameFace_sA_right.2 (sameFace_next _)
    exact Or.inr (Or.inl ⟨h.isFar_of_along hal, hal⟩)
  · rcases hi.lt_or_eq with hi | rfl
    · have hal : Along L q N (alphaEnd (fun _ : Fin 1 => L.toMap.next^[i] q) (0, e, true)) := by
        refine ⟨i, hi, ?_⟩
        cases e
        · exact .refl _
        · show L.toMap.SameFace _ (L.toMap.fA (L.toMap.sA _))
          rw [← L.toMap.sA_fA]
          exact sameFace_sA _
      exact Or.inr (Or.inl ⟨h.isFar_of_along hal, hal⟩)
    · refine Or.inr (Or.inr ?_)
      cases e
      · exact Or.inl rfl
      · exact Or.inr (L.toMap.sA_fA _).symm

end Sutured.Nice
