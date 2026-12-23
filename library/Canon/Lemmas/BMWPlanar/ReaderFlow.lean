/-
Flows on the arcs read off a list of slices labelled by `R` and `Q` have face potentials.
-/
import Canon.Lemmas.BMWPlanar.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flows on the arcs of a list of named slices

A diagram code is planar when every integer flow on it has a face potential
(`Diagram.PD.isPlanar_of_flows_coboundaries`).  This file provides the potential for arcs that
are read off a list of named slices, without a code: the arcs are a map `edge` of the darts of
`n` crossings such that the pairing of the state read off the list pairs the point of each dart
with the point of its image.  The slices themselves provide the potential: the points that hang
below a slice cut the horizontal line into gaps, and the values of two neighbouring gaps differ
by the flow through the point between them.

The proof has two passes over the list of slices.

* Backwards (`PlanarAlgebraB.BMW.Model.exists_isFlowRun`): a flow on the darts extends to a
  function on all points that changes sign along the pairing of every state that occurs while
  the list is read.  Each cut of a pair determines the values at the two points of the pair.
* Forwards (`PlanarAlgebraB.BMW.Model.IsPotential.runWord`): a function `l` on the points with
  `l (e x) = l x + W x` for the pairing `e` of the state, and with the values around each box and
  along the row of hanging points fitting together, is carried from each state to the next one.
  Here `l x` stands for the value of the region on the left of the string that leaves `x`, for
  someone who walks along the string away from `x`.

## Main result

* `PlanarAlgebraB.BMW.Model.exists_flow_potential`: every integer flow on arcs that are the arcs
  of the state read off an admissible list of named slices has a rational face potential.
-/

namespace PlanarAlgebraB

namespace BMW

namespace Model

open Diagram

/-! ### Flows through the points -/

/-- The function `W` on the points is a flow along the pairing `e`: it changes sign from each
point to its partner.  Think of `W x` as the amount that enters the string that ends at `x`
through `x`; the same amount leaves the string through its other end. -/
def IsFlow (W : Pt → ℤ) (e : Pt → Pt) : Prop :=
  ∀ x, W (e x) = -W x

/-- The function `W` on the points is a flow along the pairing of every state that occurs while
a list of named slices is read, starting from the state `S`. -/
def IsFlowRun (W : Pt → ℤ) : List (ℕ × Slice Label) → St → Prop
  | [], S => IsFlow W S.e
  | ng :: nw, S => IsFlow W S.e ∧ IsFlowRun W nw (step S ng)

/-- A flow along the pairings of the states that occur while a list of named slices is read is a
flow along the pairing of the first state. -/
theorem IsFlowRun.isFlow {W : Pt → ℤ} {nw : List (ℕ × Slice Label)} {S : St}
    (h : IsFlowRun W nw S) : IsFlow W S.e := by
  cases nw with
  | nil => exact h
  | cons ng nw => exact h.1

/-- A flow along a pairing with a pair cut out becomes a flow along the pairing itself when its
values at the two points of the pair are changed; the new values at the two points are
opposite. -/
theorem exists_isFlow_of_detach {e : Pt → Pt} (he : IsPairing e) {a b : Pt} (hab : a ≠ b)
    {W₁ : Pt → ℤ} (h : IsFlow W₁ (detach e a b)) :
    ∃ W : Pt → ℤ, IsFlow W e ∧ (∀ x, x ≠ a → x ≠ b → W x = W₁ x) ∧ W a = -W b := by
  by_cases hq : e a = b
  · refine ⟨W₁, ?_, fun _ _ _ => rfl, ?_⟩
    · rwa [detach_of_eq he.1 hq] at h
    · have h1 := h a
      rw [detach_left he.1 he.2 hab] at h1
      rw [h1, neg_neg]
  · have hba : e b ≠ a := fun hh => hq (by rw [← hh, he.1])
    have h1 := h (e a)
    rw [detach_partner he.1 he.2 hab] at h1
    obtain ⟨W, hWa, hWb, hW⟩ : ∃ W : Pt → ℤ, W a = -W₁ (e a) ∧ W b = -W₁ (e b) ∧
        ∀ x, x ≠ a → x ≠ b → W x = W₁ x :=
      ⟨fun x => if x = a then -W₁ (e a) else if x = b then -W₁ (e b) else W₁ x, by simp,
        by simp [hab.symm], fun x hxa hxb => by simp [hxa, hxb]⟩
    refine ⟨W, fun x => ?_, hW, by rw [hWa, hWb, h1, neg_neg]⟩
    by_cases hxa : x = a
    · rw [hxa, hWa, hW _ (he.2 a) hq, neg_neg]
    · by_cases hxb : x = b
      · rw [hxb, hWb, hW _ hba (he.2 b), neg_neg]
      · by_cases hexa : e x = a
        · have hx : x = e a := by rw [← hexa, he.1]
          rw [hexa, hWa, hW x hxa hxb, hx]
        · by_cases hexb : e x = b
          · have hx : x = e b := by rw [← hexb, he.1]
            rw [hexb, hWb, hW x hxa hxb, hx]
          · have h2 := h x
            rw [detach_of_apply_ne he.1 hxa hxb hexa hexb] at h2
            rw [hW _ hexa hexb, hW x hxa hxb, h2]

/-- A flow along a pairing may be changed at two partners, if the new values at the two partners
are opposite. -/
theorem IsFlow.congr {W₁ W : Pt → ℤ} {e : Pt → Pt} (h : IsFlow W₁ e) (he : IsPairing e) {p q : Pt}
    (hW : ∀ x, x ≠ p → x ≠ q → W x = W₁ x) (hpq : e p = q) (hWpq : W p = -W q) : IsFlow W e := by
  have hqp : e q = p := by rw [← hpq, he.1]
  intro x
  by_cases hxp : x = p
  · rw [hxp, hpq, hWpq, neg_neg]
  · by_cases hxq : x = q
    · rw [hxq, hqp, hWpq]
    · have h1 : e x ≠ p := fun hh => hxq (by rw [← he.1 x, hh, hpq])
      have h2 : e x ≠ q := fun hh => hxp (by rw [← he.1 x, hh, hqp])
      rw [hW _ h1 h2, hW x hxp hxq, h x]

/-- A flow along the pairings of the states that occur while a list of named slices is read may
be changed at two partners that neither hang nor carry the name of a slice of the list, if the
new values at the two partners are opposite. -/
theorem IsFlowRun.congr {W₁ W : Pt → ℤ} {nw : List (ℕ × Slice Label)} {S : St}
    (h : IsFlowRun W₁ nw S) (hS : WF S) (hadm : Admissible nw) (hf : ∀ ng ∈ nw, Fresh S ng)
    {p q : Pt} (hW : ∀ x, x ≠ p → x ≠ q → W x = W₁ x) (hpq : S.e p = q) (hWpq : W p = -W q)
    (hp : p ∉ S.row) (hq : q ∉ S.row) (hn : ∀ ng ∈ nw, p ∉ named ng ∧ q ∉ named ng) :
    IsFlowRun W nw S := by
  induction nw generalizing S with
  | nil => exact IsFlow.congr h hS.pairing hW hpq hWpq
  | cons ng nw ih =>
    rw [Admissible, List.pairwise_cons] at hadm
    have hn₀ := hn ng List.mem_cons_self
    refine ⟨IsFlow.congr h.1 hS.pairing hW hpq hWpq, ?_⟩
    refine ih h.2 (hS.step fun x hx => (hf ng List.mem_cons_self x hx).2) hadm.2
      (fun ng' h' => Fresh.step hS (hf ng' (List.mem_cons_of_mem _ h')) (hadm.1 ng' h')) ?_ ?_ ?_
      fun ng' h' => hn ng' (List.mem_cons_of_mem _ h')
    · rw [step_e_of hS hp hn₀.1 (hpq ▸ hq) (hpq ▸ hn₀.2), hpq]
    · intro hh
      rcases mem_row_step hh with hh | hh
      · exact hp hh
      · exact hn₀.1 hh
    · intro hh
      rcases mem_row_step hh with hh | hh
      · exact hq hh
      · exact hn₀.2 hh

/-- The two points in the middle of a list without repetitions are different and occur nowhere
else in the list. -/
theorem ne_and_notMem_of_nodup_pair {l r : List Pt} {p q : Pt} (h : (l ++ p :: q :: r).Nodup) :
    p ≠ q ∧ p ∉ l ∧ p ∉ r ∧ q ∉ l ∧ q ∉ r := by
  grind

/-- **Flows through the points.**  A flow along the pairing read off a list of named slices can
be changed, at points that hang or carry the name of a slice of the list, to a flow along the
pairing of every state that occurs while the list is read. -/
theorem exists_isFlowRun {nw : List (ℕ × Slice Label)} {S : St} (hS : WF S) (hadm : Admissible nw)
    (hf : ∀ ng ∈ nw, Fresh S ng) {W₀ : Pt → ℤ} (h₀ : IsFlow W₀ (runWord nw S).e) :
    ∃ W : Pt → ℤ, IsFlowRun W nw S ∧
      ∀ x, x ∉ S.row → (∀ ng ∈ nw, x ∉ named ng) → W x = W₀ x := by
  induction nw generalizing S with
  | nil => exact ⟨W₀, h₀, fun _ _ _ => rfl⟩
  | cons ng nw ih =>
    rw [Admissible, List.pairwise_cons] at hadm
    have hfng := hf ng List.mem_cons_self
    have hS₁ : WF (step S ng) := hS.step fun x hx => (hfng x hx).2
    have hf₁ : ∀ ng' ∈ nw, Fresh (step S ng) ng' := fun ng' h' =>
      Fresh.step hS (hf ng' (List.mem_cons_of_mem _ h')) (hadm.1 ng' h')
    obtain ⟨W₁, hW₁, hd₁⟩ := ih hS₁ hadm.2 hf₁ h₀
    have hd : ∀ x, x ∉ S.row → (∀ ng' ∈ ng :: nw, x ∉ named ng') → W₁ x = W₀ x := by
      intro x hx hn
      refine hd₁ x (fun hh => ?_) fun ng' h' => hn ng' (List.mem_cons_of_mem _ h')
      rcases mem_row_step hh with hh | hh
      · exact hx hh
      · exact hn ng List.mem_cons_self hh
    have halt := hW₁.isFlow
    have hrown : ∀ y ∈ S.row, ∀ ng' ∈ nw, y ∉ named ng' := fun y hy ng' h' hh =>
      (hf ng' (List.mem_cons_of_mem _ h') y hh).2 hy
    have he := hS.pairing.1
    have hne := hS.pairing.2
    obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
    · have e : step S (ν, i, Sum.inl false) = cupStep i S := rfl
      by_cases hi : i + 2 ≤ S.row.length
      · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
        have hp : p ∈ S.row := by rw [hrow]; simp
        have hq : q ∈ S.row := by rw [hrow]; simp
        have hnd := hS.nodup
        rw [hrow] at hnd
        obtain ⟨hpq, hpl, hpr, hql, hqr⟩ := ne_and_notMem_of_nodup_pair hnd
        rw [e, cupStep_of_row hrow hl] at hW₁ halt hS₁ hf₁
        obtain ⟨W, hW, hWeq, hWpq⟩ := exists_isFlow_of_detach hS.pairing hpq halt
        refine ⟨W, ⟨hW, ?_⟩, fun x hx hn => ?_⟩
        · rw [e, cupStep_of_row hrow hl]
          exact hW₁.congr hS₁ hadm.2 hf₁ hWeq (detach_left he hne hpq) hWpq
            (fun hh => by rcases List.mem_append.1 hh with hh | hh <;> contradiction)
            (fun hh => by rcases List.mem_append.1 hh with hh | hh <;> contradiction)
            fun ng' h' => ⟨hrown p hp ng' h', hrown q hq ng' h'⟩
        · rw [hWeq x (fun hh => hx (hh ▸ hp)) (fun hh => hx (hh ▸ hq))]
          exact hd x hx hn
      · rw [e, cupStep_of_length_lt (by omega)] at hW₁ halt
        exact ⟨W₁, ⟨halt, by rw [e, cupStep_of_length_lt (by omega)]; exact hW₁⟩, hd⟩
    · exact ⟨W₁, ⟨halt, hW₁⟩, hd⟩
    · have e : step S (ν, i, Sum.inr ⟨k, lab⟩) = boxStep ν i S := rfl
      by_cases hi : i + 2 ≤ S.row.length
      · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
        have hp : p ∈ S.row := by rw [hrow]; simp
        have hq : q ∈ S.row := by rw [hrow]; simp
        have hnd := hS.nodup
        rw [hrow] at hnd
        obtain ⟨hpq, hpl, hpr, hql, hqr⟩ := ne_and_notMem_of_nodup_pair hnd
        have hm : ∀ t, Pt.mark ν t ∉ S.row := fun t => (hfng _ ⟨t, rfl⟩).2
        have hmn : ∀ t, ∀ ng' ∈ nw, Pt.mark ν t ∉ named ng' := fun t ng' h' hh =>
          Set.disjoint_left.1 (hadm.1 ng' h') ⟨t, rfl⟩ hh
        have hpm : ∀ t, p ≠ Pt.mark ν t := fun t hh => hm t (hh ▸ hp)
        have hqm : ∀ t, q ≠ Pt.mark ν t := fun t hh => hm t (hh ▸ hq)
        have h03 : Pt.mark ν 0 ≠ Pt.mark ν 3 := by simp; decide
        have hml : ∀ t, Pt.mark ν t ∉ l := fun t hh => hm t (by rw [hrow]; simp [hh])
        have hmr : ∀ t, Pt.mark ν t ∉ r := fun t hh => hm t (by rw [hrow]; simp [hh])
        have P1 := hS.pairing.detach p (Pt.mark ν 0)
        rw [e, boxStep_of_row ν hrow hl] at hW₁ halt hS₁ hf₁
        obtain ⟨W₂, hW₂, hWeq₂, hWpq₂⟩ := exists_isFlow_of_detach P1 (hqm 3) halt
        obtain ⟨W, hW, hWeq, hWpq⟩ := exists_isFlow_of_detach hS.pairing (hpm 0) hW₂
        have hrow₁ : ∀ y, y ∈ l ++ Pt.mark ν 1 :: Pt.mark ν 2 :: r →
            y ∈ l ∨ y = Pt.mark ν 1 ∨ y = Pt.mark ν 2 ∨ y ∈ r := fun y hy => by
          simpa only [List.mem_append, List.mem_cons] using hy
        have h12 : ∀ t : ZMod 4, (t = 0 ∨ t = 3) → Pt.mark ν t ≠ Pt.mark ν 1 ∧
            Pt.mark ν t ≠ Pt.mark ν 2 := by
          intro t ht
          rcases ht with rfl | rfl <;> constructor <;> (simp; decide)
        refine ⟨W, ⟨hW, ?_⟩, fun x hx hn => ?_⟩
        · rw [e, boxStep_of_row ν hrow hl]
          have hrun₂ : IsFlowRun W₂ nw ⟨detach (detach S.e p (Pt.mark ν 0)) q (Pt.mark ν 3),
              l ++ Pt.mark ν 1 :: Pt.mark ν 2 :: r, S.loops⟩ := by
            refine hW₁.congr hS₁ hadm.2 hf₁ hWeq₂ (detach_left P1.1 P1.2 (hqm 3)) hWpq₂ ?_ ?_
              fun ng' h' => ⟨hrown q hq ng' h', hmn 3 ng' h'⟩
            · intro hh
              rcases hrow₁ _ hh with hh | hh | hh | hh
              · exact hql hh
              · exact hqm 1 hh
              · exact hqm 2 hh
              · exact hqr hh
            · intro hh
              rcases hrow₁ _ hh with hh | hh | hh | hh
              · exact hml 3 hh
              · exact (h12 3 (Or.inr rfl)).1 hh
              · exact (h12 3 (Or.inr rfl)).2 hh
              · exact hmr 3 hh
          refine hrun₂.congr hS₁ hadm.2 hf₁ hWeq ?_ hWpq ?_ ?_
            fun ng' h' => ⟨hrown p hp ng' h', hmn 0 ng' h'⟩
          · exact detach_of_pair P1.1 (detach_left he hne (hpm 0)) hpq (fun hh => hqm 0 hh.symm)
              (hpm 3) h03
          · intro hh
            rcases hrow₁ _ hh with hh | hh | hh | hh
            · exact hpl hh
            · exact hpm 1 hh
            · exact hpm 2 hh
            · exact hpr hh
          · intro hh
            rcases hrow₁ _ hh with hh | hh | hh | hh
            · exact hml 0 hh
            · exact (h12 0 (Or.inl rfl)).1 hh
            · exact (h12 0 (Or.inl rfl)).2 hh
            · exact hmr 0 hh
        · have hxm : ∀ t, x ≠ Pt.mark ν t := fun t hh =>
            hn _ List.mem_cons_self ⟨t, hh⟩
          rw [hWeq x (fun hh => hx (hh ▸ hp)) (hxm 0),
            hWeq₂ x (fun hh => hx (hh ▸ hq)) (hxm 3)]
          exact hd x hx hn
      · rw [e, boxStep_of_length_lt ν (by omega)] at hW₁ halt
        exact ⟨W₁, ⟨halt, by rw [e, boxStep_of_length_lt ν (by omega)]; exact hW₁⟩, hd⟩

/-! ### Potentials -/

/-- The function `l` is a potential of the flow `W` for the state `S`.  Think of `l x` as the
value of the region on the left of the string that leaves the point `x`, and of `l x + W x` as
the value of the region on its right, for someone who walks along the string away from `x`.  The
value on the right of one end of a string is the value on the left of its other end, both before
anything is read and in the state `S`; the values around a box fit together; and the value on the
right of a point that hangs is the value on the left of the next point that hangs. -/
structure IsPotential (W : Pt → ℤ) (S : St) (l : Pt → ℤ) : Prop where
  /-- Before anything is read, the value on the right of a point is the value on the left of
  its partner. -/
  init : ∀ x, l (base x) = l x + W x
  /-- The value on the left of a dart of a box is the value on the left of the mark of the next
  dart. -/
  corner : ∀ c k, l (Pt.dart c k) = l (Pt.mark c (k + 1))
  /-- In the state, the value on the right of a point is the value on the left of its partner. -/
  pair : ∀ x, l (S.e x) = l x + W x
  /-- The value on the right of a point that hangs is the value on the left of the next one. -/
  chain : S.row.IsChain fun p q => l q = l p + W p

/-- A potential for a pairing is a potential for the pairing with a pair cut out, if the value on
the right of each point of the pair is the value on the left of the other one. -/
theorem potential_detach {W l : Pt → ℤ} {e : Pt → Pt} (he : IsPairing e)
    (h : ∀ x, l (e x) = l x + W x) {a b : Pt} (hab : a ≠ b) (h1 : l b = l a + W a)
    (h2 : l a = l b + W b) (x : Pt) : l (detach e a b x) = l x + W x := by
  rw [detach_apply_eq_ite he.1 he.2 hab]
  split_ifs with hxa hxb hexa hexb
  · rw [hxa]
    exact h1
  · rw [hxb]
    exact h2
  · rw [h b, ← h2, ← hexa, h x]
  · rw [h a, ← h1, ← hexb, h x]
  · exact h x

/-- Between two parts of a row of points along which a potential fits together there is a value
that fits on both sides. -/
theorem exists_gap_potential {W l : Pt → ℤ} {A B : List Pt}
    (h : (A ++ B).IsChain fun p q => l q = l p + W p) :
    ∃ v : ℤ, (∀ x ∈ A.getLast?, v = l x + W x) ∧ ∀ y ∈ B.head?, l y = v := by
  rw [List.isChain_append] at h
  rcases hA : A.getLast? with _ | x
  · rcases hB : B.head? with _ | y
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨l y, by simp, by simp⟩
  · refine ⟨l x + W x, by simp, fun y hy => ?_⟩
    exact h.2.2 x (by rw [hA]; simp) y hy

/-- Whether a point is a dart or a mark of the box named `c`. -/
def onBox (c : ℕ) : Pt → Bool
  | .dart c' _ => c' == c
  | .mark c' _ => c' == c
  | .leg _ _ => false

/-- The partner of a point before anything is read lies at the same box. -/
theorem onBox_base (c : ℕ) (x : Pt) : onBox c (base x) = onBox c x := by
  cases x <;> rfl

/-- The points at the box named `c` are its marks and its darts. -/
theorem onBox_eq_true_iff (c : ℕ) (x : Pt) :
    onBox c x = true ↔ ∃ t, x = Pt.mark c t ∨ x = Pt.dart c t := by
  cases x <;> simp [onBox]

/-- The pairing of a state does not lead out of the darts and marks of a box whose name is
fresh. -/
theorem onBox_apply {S : St} (hS : WF S) {c i : ℕ} {g : Sigma Label}
    (hf : Fresh S (c, i, Sum.inr g)) (x : Pt) : onBox c (S.e x) = onBox c x := by
  have key : ∀ y, onBox c y = true → S.e y = base y := by
    intro y hy
    obtain ⟨t, rfl | rfl⟩ := (onBox_eq_true_iff c y).1 hy
    · exact (hf _ ⟨t, rfl⟩).1
    · exact (hS.pairing.apply_eq_iff).2 (hf _ ⟨t, rfl⟩).1.symm
  by_cases hx : onBox c x = true
  · rw [key x hx, onBox_base]
  · by_cases hex : onBox c (S.e x) = true
    · have h1 := key _ hex
      rw [hS.pairing.1] at h1
      rw [h1, onBox_base] at hx
      exact absurd hex hx
    · rw [Bool.not_eq_true] at hx hex
      rw [hx, hex]

/-- Reading a slice of a fresh name: a potential for the state before gives a potential for the
state after, for a flow along the pairing before anything is read and along the new pairing.  A
cap takes the value of the gap in which it is placed, a cup changes nothing, and the values at a
box are shifted so that they fit the strings that hang at its place. -/
theorem IsPotential.step {W : Pt → ℤ} (hb : IsFlow W base) {S : St} (hS : WF S)
    {ng : ℕ × Slice Label} (hf : Fresh S ng) (hW : IsFlow W (Model.step S ng).e) {l : Pt → ℤ}
    (h : IsPotential W S l) : ∃ l' : Pt → ℤ, IsPotential W (Model.step S ng) l' := by
  have he := hS.pairing.1
  have hne := hS.pairing.2
  obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
  · have e : Model.step S (ν, i, Sum.inl false) = cupStep i S := rfl
    by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨A, B, p, q, hrow, hl⟩ := exists_row_eq hi
      have hnd := hS.nodup
      rw [hrow] at hnd
      obtain ⟨hpq, -⟩ := ne_and_notMem_of_nodup_pair hnd
      rw [e, cupStep_of_row hrow hl] at hW ⊢
      have hch := h.chain
      rw [hrow, List.isChain_append, List.isChain_cons_cons, List.isChain_cons] at hch
      obtain ⟨hA, ⟨hpq', hqB, hB⟩, hAp⟩ := hch
      have hWpq : W q = -W p := by
        have h1 : W (detach S.e p q p) = -W p := hW p
        rwa [detach_left he hne hpq] at h1
      refine ⟨l, h.init, h.corner, potential_detach hS.pairing h.pair hpq hpq'
        (by rw [hpq', hWpq]; ring), ?_⟩
      show (A ++ B).IsChain _
      refine List.IsChain.append hA hB fun x hx y hy => ?_
      have h1 : l p = l x + W x := hAp x hx p (by simp)
      have h2 : l y = l q + W q := hqB y hy
      show l y = l x + W x
      rw [h2, hpq', hWpq, h1]
      ring
    · rw [e, cupStep_of_length_lt (by omega)]
      exact ⟨l, h⟩
  · have hrow : S.row = S.row.take i ++ S.row.drop i := (List.take_append_drop i S.row).symm
    have hch := h.chain
    rw [hrow] at hch
    obtain ⟨v, hvA, hvB⟩ := exists_gap_potential hch
    have hleg : ∀ b, S.e (Pt.leg ν b) = Pt.leg ν (!b) ∧ Pt.leg ν b ∉ S.row :=
      fun b => hf _ ⟨b, rfl⟩
    have hWt : W (Pt.leg ν true) = -W (Pt.leg ν false) := hb (Pt.leg ν false)
    obtain ⟨l', hl'f, hl't, hl'⟩ : ∃ l' : Pt → ℤ, l' (Pt.leg ν false) = v ∧
        l' (Pt.leg ν true) = v + W (Pt.leg ν false) ∧ ∀ x, (∀ b, x ≠ Pt.leg ν b) → l' x = l x :=
      ⟨fun x => if x = Pt.leg ν false then v else if x = Pt.leg ν true then
        v + W (Pt.leg ν false) else l x, by simp, by simp, fun x hx => by simp [hx false, hx true]⟩
    have hinit : ∀ x, l' (base x) = l' x + W x := by
      intro x
      by_cases hx : ∃ b, x = Pt.leg ν b
      · obtain ⟨b, rfl⟩ := hx
        cases b
        · show l' (Pt.leg ν true) = _
          rw [hl't, hl'f]
        · show l' (Pt.leg ν false) = _
          rw [hl't, hl'f, hWt]
          ring
      · have hx' : ∀ b, x ≠ Pt.leg ν b := fun b hh => hx ⟨b, hh⟩
        have hbx : ∀ b, base x ≠ Pt.leg ν b := by
          intro b hh
          apply hx' (!b)
          rw [← base_base x, hh]
          rfl
        rw [hl' _ hbx, hl' x hx', h.init]
    have hrowl : ∀ y ∈ S.row, l' y = l y := fun y hy =>
      hl' y fun b hh => (hleg b).2 (hh ▸ hy)
    have hAmem : ∀ y ∈ S.row.take i, l' y = l y := fun y hy =>
      hrowl y (List.mem_of_mem_take hy)
    have hBmem : ∀ y ∈ S.row.drop i, l' y = l y := fun y hy =>
      hrowl y (List.mem_of_mem_drop hy)
    rw [List.isChain_append] at hch
    refine ⟨l', hinit, fun c k => ?_, fun x => ?_, ?_⟩
    · rw [hl' (Pt.dart c k) (fun b hh => nomatch hh),
        hl' (Pt.mark c (k + 1)) (fun b hh => nomatch hh), h.corner]
    · show l' (S.e x) = l' x + W x
      by_cases hx : ∃ b, x = Pt.leg ν b
      · obtain ⟨b, rfl⟩ := hx
        rw [(hleg b).1]
        exact hinit (Pt.leg ν b)
      · have hx' : ∀ b, x ≠ Pt.leg ν b := fun b hh => hx ⟨b, hh⟩
        have hex : ∀ b, S.e x ≠ Pt.leg ν b := by
          intro b hh
          apply hx' (!b)
          rw [← he x, hh, (hleg b).1]
        rw [hl' _ hex, hl' x hx', h.pair]
    · show (S.row.take i ++ Pt.leg ν false :: Pt.leg ν true :: S.row.drop i).IsChain _
      refine List.IsChain.append ?_ ?_ ?_
      · refine hch.1.imp_of_mem_imp fun a b ha hb hab => ?_
        show l' b = l' a + W a
        rw [hAmem a ha, hAmem b hb]
        exact hab
      · rw [List.isChain_cons_cons, List.isChain_cons]
        refine ⟨by rw [hl't, hl'f], fun y hy => ?_, ?_⟩
        · rw [hBmem y (List.mem_of_mem_head? hy), hvB y hy, hl't, hWt]
          ring
        · refine hch.2.1.imp_of_mem_imp fun a b ha hb hab => ?_
          show l' b = l' a + W a
          rw [hBmem a ha, hBmem b hb]
          exact hab
      · intro x hx y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        show l' (Pt.leg ν false) = l' x + W x
        rw [hl'f, hAmem x (List.mem_of_mem_getLast? hx)]
        exact hvA x hx
  · have e : Model.step S (ν, i, Sum.inr ⟨k, lab⟩) = boxStep ν i S := rfl
    by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨A, B, p, q, hrow, hl⟩ := exists_row_eq hi
      have hp : p ∈ S.row := by rw [hrow]; simp
      have hq : q ∈ S.row := by rw [hrow]; simp
      have hnd := hS.nodup
      rw [hrow] at hnd
      obtain ⟨hpq, -⟩ := ne_and_notMem_of_nodup_pair hnd
      have hm : ∀ t, Pt.mark ν t ∉ S.row := fun t => (hf _ ⟨t, rfl⟩).2
      have hpm : ∀ t, p ≠ Pt.mark ν t := fun t hh => hm t (hh ▸ hp)
      have hqm : ∀ t, q ≠ Pt.mark ν t := fun t hh => hm t (hh ▸ hq)
      have h03 : Pt.mark ν 0 ≠ Pt.mark ν 3 := by simp; decide
      have P1 := hS.pairing.detach p (Pt.mark ν 0)
      rw [e, boxStep_of_row ν hrow hl] at hW ⊢
      have hW0 : W (Pt.mark ν 0) = -W p := by
        have h1 : W (detach (detach S.e p (Pt.mark ν 0)) q (Pt.mark ν 3) p) = -W p := hW p
        rwa [detach_of_pair P1.1 (detach_left he hne (hpm 0)) hpq (fun hh => hqm 0 hh.symm)
          (hpm 3) h03] at h1
      have hW3 : W (Pt.mark ν 3) = -W q := by
        have h1 : W (detach (detach S.e p (Pt.mark ν 0)) q (Pt.mark ν 3) q) = -W q := hW q
        rwa [detach_left P1.1 P1.2 (hqm 3)] at h1
      have hch := h.chain
      rw [hrow, List.isChain_append, List.isChain_cons_cons, List.isChain_cons] at hch
      obtain ⟨hA, ⟨hpq', hqB, hB⟩, hAp⟩ := hch
      obtain ⟨l', hl'⟩ : ∃ l' : Pt → ℤ, ∀ x, l' x =
          l x + bif onBox ν x then l p + W p - l (Pt.mark ν 0) else 0 := ⟨_, fun _ => rfl⟩
      have hrowl : ∀ y ∈ S.row, l' y = l y := by
        intro y hy
        have hy' : onBox ν y = false := by
          rw [← Bool.not_eq_true, onBox_eq_true_iff]
          rintro ⟨t, rfl | rfl⟩
          · exact hm t hy
          · exact hS.marker _ hy ν t rfl
        rw [hl', hy', cond_false, add_zero]
      have hinit : ∀ x, l' (base x) = l' x + W x := by
        intro x
        rw [hl', hl', onBox_base, h.init]
        ring
      have hcorner : ∀ c t, l' (Pt.dart c t) = l' (Pt.mark c (t + 1)) := by
        intro c t
        rw [hl', hl', h.corner]
        rfl
      have hpair : ∀ x, l' (S.e x) = l' x + W x := by
        intro x
        rw [hl', hl', onBox_apply hS hf, h.pair]
        ring
      have hmark : ∀ t, l' (Pt.mark ν (t + 1)) = l' (Pt.mark ν t) + W (Pt.mark ν t) := by
        intro t
        rw [← hcorner, ← hinit (Pt.mark ν t)]
        rfl
      have hl'0 : l' (Pt.mark ν 0) = l p + W p := by
        have h0 : onBox ν (Pt.mark ν 0) = true := (onBox_eq_true_iff _ _).2 ⟨0, Or.inl rfl⟩
        rw [hl', h0, cond_true]
        ring
      have hl'p : l' p = l p := hrowl p hp
      have hl'q : l' q = l q := hrowl q hq
      have hm3 : l' (Pt.mark ν 3) + W (Pt.mark ν 3) = l' (Pt.mark ν 0) := (hmark 3).symm
      have hm1 : l' (Pt.mark ν 1) = l' (Pt.mark ν 0) + W (Pt.mark ν 0) := hmark 0
      have hm2 : l' (Pt.mark ν 2) = l' (Pt.mark ν 1) + W (Pt.mark ν 1) := hmark 1
      have hm23 : l' (Pt.mark ν 3) = l' (Pt.mark ν 2) + W (Pt.mark ν 2) := hmark 2
      have hpair₁ := potential_detach hS.pairing hpair (hpm 0) (by rw [hl'0, hl'p])
        (by rw [hl'0, hl'p, hW0]; ring)
      have hpair₂ := potential_detach P1 hpair₁ (hqm 3) (by rw [hl'q, hpq']; linarith)
        (by rw [hl'q, hpq']; linarith)
      refine ⟨l', hinit, hcorner, hpair₂, ?_⟩
      show (A ++ Pt.mark ν 1 :: Pt.mark ν 2 :: B).IsChain _
      have hAmem : ∀ y ∈ A, l' y = l y := fun y hy => hrowl y (by rw [hrow]; simp [hy])
      have hBmem : ∀ y ∈ B, l' y = l y := fun y hy => hrowl y (by rw [hrow]; simp [hy])
      refine List.IsChain.append ?_ ?_ ?_
      · refine hA.imp_of_mem_imp fun a b ha hb hab => ?_
        show l' b = l' a + W a
        rw [hAmem a ha, hAmem b hb]
        exact hab
      · rw [List.isChain_cons_cons, List.isChain_cons]
        refine ⟨hm2, fun y hy => ?_, ?_⟩
        · have h2 : l y = l q + W q := hqB y hy
          rw [hBmem y (List.mem_of_mem_head? hy), h2]
          linarith
        · refine hB.imp_of_mem_imp fun a b ha hb hab => ?_
          show l' b = l' a + W a
          rw [hBmem a ha, hBmem b hb]
          exact hab
      · intro x hx y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        have h1 : l p = l x + W x := hAp x hx p (by simp)
        show l' (Pt.mark ν 1) = l' x + W x
        rw [hAmem x (List.mem_of_mem_getLast? hx)]
        linarith
    · rw [e, boxStep_of_length_lt ν (by omega)]
      exact ⟨l, h⟩

/-- **Potentials.**  For a flow along the pairing of every state that occurs while a list of
named slices is read, a potential for the state before gives a potential for the state after. -/
theorem IsPotential.runWord {W : Pt → ℤ} (hb : IsFlow W base) {nw : List (ℕ × Slice Label)}
    {S : St} (hS : WF S) (hadm : Admissible nw) (hf : ∀ ng ∈ nw, Fresh S ng)
    (hW : IsFlowRun W nw S) {l : Pt → ℤ} (h : IsPotential W S l) :
    ∃ l' : Pt → ℤ, IsPotential W (Model.runWord nw S) l' := by
  induction nw generalizing S l with
  | nil => exact ⟨l, h⟩
  | cons ng nw ih =>
    rw [Admissible, List.pairwise_cons] at hadm
    have hfng := hf ng List.mem_cons_self
    obtain ⟨l₁, h₁⟩ := h.step hb hS hfng hW.2.isFlow
    exact ih (hS.step fun x hx => (hfng x hx).2) hadm.2
      (fun ng' h' => Fresh.step hS (hf ng' (List.mem_cons_of_mem _ h')) (hadm.1 ng' h')) hW.2 h₁

/-- Four integers with sum zero are the differences of four integers in a cycle. -/
theorem exists_cyclic_sum (w : ZMod 4 → ℤ) (hw : ∑ k, w k = 0) :
    ∃ P : ZMod 4 → ℤ, ∀ k, P (k + 1) = P k - w k := by
  have h4 : ∑ k, w k = w 0 + w 1 + w 2 + w 3 := Fin.sum_univ_four _
  rw [h4] at hw
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  obtain ⟨P, h0, h1, h2, h3⟩ : ∃ P : ZMod 4 → ℤ, P 0 = 0 ∧ P 1 = -w 0 ∧ P 2 = -w 0 - w 1 ∧
      P 3 = w 3 :=
    ⟨fun k => if k = 0 then 0 else if k = 1 then -w 0 else if k = 2 then -w 0 - w 1 else w 3,
      if_pos rfl, (if_neg (by decide)).trans (if_pos rfl),
      (if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos rfl)),
      (if_neg (by decide)).trans ((if_neg (by decide)).trans (if_neg (by decide)))⟩
  refine ⟨P, fun k => ?_⟩
  have e01 : (0 : ZMod 4) + 1 = 1 := by decide
  have e12 : (1 : ZMod 4) + 1 = 2 := by decide
  have e23 : (2 : ZMod 4) + 1 = 3 := by decide
  have e30 : (3 : ZMod 4) + 1 = 0 := by decide
  rcases hk k with rfl | rfl | rfl | rfl
  · rw [e01, h1, h0]; ring
  · rw [e12, h2, h1]
  · rw [e23, h3, h2]; linarith
  · rw [e30, h0, h3]; ring

/-! ### Flows on the arcs of a state -/

/-- **Every flow on the arcs read off a list of named slices has a face potential.**  Let `edge`
be a map of the darts of `n` crossings that has the arcs of the state read off an admissible list
of named slices: the partner of the point of a dart is the point of its image.  Then every
integer function `z` on the darts that changes sign along `edge` and whose four values at each
crossing add up to zero is of the form `z d = g d - g (edge d)` for a function `g` that takes the
same value at a dart and at the dart that follows the other end of its arc around the crossing
there.  The function `z` extends to a flow through the points that hang while the list is read,
and values of the gaps between the hanging points that change by this flow from each gap to the
next one give `g`.  By the criterion of planarity in terms of flows, this says that the code with
the arcs `edge` is planar. -/
theorem exists_flow_potential {nw : List (ℕ × Slice Label)} (hadm : Admissible nw) {n : ℕ}
    (hn : n = (boxNames nw).length) {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
    (hedge : ∀ d, (runWord nw init).e (pt (boxNames nw) d) = pt (boxNames nw) (edge d))
    (z : Fin n × ZMod 4 → ℤ) (hz : ∀ d, z (edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : Fin n × ZMod 4 → ℚ, (∀ d, g ((edge d).1, (edge d).2 + 1) = g d) ∧
      ∀ d, (z d : ℚ) = g d - g (edge d) := by
  classical
  have hnd : (boxNames nw).Nodup := nodup_boxNames hadm
  have hinj := pt_injective hnd (le_of_eq hn)
  have hFp : IsPairing (runWord nw init).e := (wf_runWord_init hadm).pairing
  obtain ⟨W₀, hW₀, hW₀'⟩ : ∃ W₀ : Pt → ℤ, (∀ d : Fin n × ZMod 4, W₀ (pt (boxNames nw) d) = z d) ∧
      ∀ x, (∀ d : Fin n × ZMod 4, x ≠ pt (boxNames nw) d) → W₀ x = 0 := by
    refine ⟨fun x => if h : ∃ d : Fin n × ZMod 4, pt (boxNames nw) d = x then z h.choose else 0,
      fun d => ?_, fun x hx => dif_neg fun ⟨d, hd⟩ => hx d hd.symm⟩
    have h : ∃ d' : Fin n × ZMod 4, pt (boxNames nw) d' = pt (boxNames nw) d := ⟨d, rfl⟩
    show (if h : ∃ d' : Fin n × ZMod 4, pt (boxNames nw) d' = pt (boxNames nw) d then z h.choose
      else 0) = z d
    rw [dif_pos h, hinj h.choose_spec]
  have h₀ : IsFlow W₀ (runWord nw init).e := by
    intro x
    by_cases hx : ∃ d : Fin n × ZMod 4, x = pt (boxNames nw) d
    · obtain ⟨d, rfl⟩ := hx
      rw [hedge d, hW₀, hW₀, hz]
    · have hx' : ∀ d : Fin n × ZMod 4, x ≠ pt (boxNames nw) d := fun d hh => hx ⟨d, hh⟩
      have hex : ∀ d : Fin n × ZMod 4, (runWord nw init).e x ≠ pt (boxNames nw) d := by
        intro d hh
        apply hx' (edge d)
        rw [← hedge d, ← hh, hFp.1]
      rw [hW₀' _ hex, hW₀' x hx', neg_zero]
  obtain ⟨W, hWrun, hWeq⟩ := exists_isFlowRun wf_init hadm (fun ng _ => fresh_init ng) h₀
  have hWd : ∀ c k, W (Pt.dart c k) = W₀ (Pt.dart c k) := by
    intro c k
    refine hWeq _ (fun hh => nomatch hh) fun ng _ hh => ?_
    obtain ⟨ν, i, (_ | _) | ⟨k', lab⟩⟩ := ng
    · exact hh
    · obtain ⟨b, hb⟩ := hh
      exact nomatch hb
    · obtain ⟨j, hj⟩ := hh
      exact nomatch hj
  have hb : IsFlow W base := hWrun.isFlow
  have hsum : ∀ c, ∑ k : ZMod 4, W (Pt.dart c k) = 0 := by
    intro c
    by_cases hcx : ∃ j : Fin n, (boxNames nw).getD j 0 = c
    · obtain ⟨j, rfl⟩ := hcx
      rw [← hc j]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hWd]
      exact hW₀ (j, k)
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [hWd]
      refine hW₀' _ fun d hh => hcx ⟨d.1, ?_⟩
      injection hh with h1 h2
      exact h1.symm
  choose P hP using fun c => exists_cyclic_sum (fun k => W (Pt.dart c k)) (hsum c)
  obtain ⟨l₀, hl₀m, hl₀d, hl₀f, hl₀t⟩ : ∃ l₀ : Pt → ℤ, (∀ c k, l₀ (Pt.mark c k) = P c k) ∧
      (∀ c k, l₀ (Pt.dart c k) = P c (k + 1)) ∧ (∀ m, l₀ (Pt.leg m false) = 0) ∧
      ∀ m, l₀ (Pt.leg m true) = W (Pt.leg m false) :=
    ⟨fun x => match x with
      | Pt.mark c k => P c k
      | Pt.dart c k => P c (k + 1)
      | Pt.leg m b => if b then W (Pt.leg m false) else 0,
      fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hinit : ∀ x, l₀ (base x) = l₀ x + W x := by
    intro x
    cases x with
    | dart c k =>
      show l₀ (Pt.mark c k) = l₀ (Pt.dart c k) + W (Pt.dart c k)
      rw [hl₀m, hl₀d, hP]
      ring
    | mark c k =>
      have h1 : W (Pt.mark c k) = -W (Pt.dart c k) := hb (Pt.dart c k)
      show l₀ (Pt.dart c k) = l₀ (Pt.mark c k) + W (Pt.mark c k)
      rw [hl₀m, hl₀d, hP, h1]
      ring
    | leg m b =>
      have h1 : W (Pt.leg m true) = -W (Pt.leg m false) := hb (Pt.leg m false)
      cases b
      · show l₀ (Pt.leg m true) = l₀ (Pt.leg m false) + W (Pt.leg m false)
        rw [hl₀t, hl₀f, zero_add]
      · show l₀ (Pt.leg m false) = l₀ (Pt.leg m true) + W (Pt.leg m true)
        rw [hl₀t, hl₀f, h1]
        ring
  have hpot : IsPotential W init l₀ :=
    ⟨hinit, fun c k => by rw [hl₀m, hl₀d], hinit, List.isChain_nil⟩
  obtain ⟨l, hl⟩ := hpot.runWord hb wf_init hadm (fun ng _ => fresh_init ng) hWrun
  have hpair : ∀ d : Fin n × ZMod 4, l (pt (boxNames nw) (edge d)) =
      l (pt (boxNames nw) d) + W (pt (boxNames nw) d) := by
    intro d
    have h1 := hl.pair (pt (boxNames nw) d)
    rwa [hedge d] at h1
  have hmark : ∀ d : Fin n × ZMod 4, l (Pt.mark ((boxNames nw).getD d.1 0) d.2) =
      l (pt (boxNames nw) d) + W (pt (boxNames nw) d) := fun d => hl.init (pt (boxNames nw) d)
  have hWz : ∀ d : Fin n × ZMod 4, W (pt (boxNames nw) d) = z d := fun d => (hWd _ _).trans (hW₀ d)
  refine ⟨fun d => (l (Pt.mark ((boxNames nw).getD d.1 0) d.2) : ℚ), fun d => ?_, fun d => ?_⟩
  · have h3 : l (pt (boxNames nw) (edge d)) =
        l (Pt.mark ((boxNames nw).getD (((edge d).1, (edge d).2 + 1)).1 0) (((edge d).1, (edge d).2 + 1)).2) :=
      hl.corner _ _
    show ((l (Pt.mark ((boxNames nw).getD (((edge d).1, (edge d).2 + 1)).1 0) (((edge d).1, (edge d).2 + 1)).2) : ℤ) : ℚ) =
      (l (Pt.mark ((boxNames nw).getD d.1 0) d.2) : ℚ)
    rw [← h3, hpair, ← hmark]
  · show (z d : ℚ) = ((l (Pt.mark ((boxNames nw).getD d.1 0) d.2) : ℤ) : ℚ) -
      (l (Pt.mark ((boxNames nw).getD (edge d).1 0) (edge d).2) : ℚ)
    rw [hmark d, hmark (edge d), hpair, hWz, hWz, hz]
    push_cast
    ring

end Model

end BMW

end PlanarAlgebraB
