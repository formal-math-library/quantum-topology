import Canon.Bridge.Proofs.Diagram.SlicedSegments
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Trace

/-!
# The numbered pieces of strand and their segments

Below a line the slices of a bottom tangle word have numbered pieces of strand, each with one
start and one stop among the points of the line and of the bottom line. Each piece is given the
segment of the directed strand between them. A crossing or a vertical strand extends a segment,
a minimum starts one and a maximum joins two.

## Main definitions

* `Diagram.Sliced.Strand`: the start, the stop and the entrances of one piece of strand.
* `Diagram.Sliced.Strands`: pieces of strand with their ends at given points.

## Main results

* `Diagram.Sliced.Strands.extend`, `Diagram.Sliced.Strands.swap`, `Diagram.Sliced.Strands.cup`,
  `Diagram.Sliced.Strands.join`: the steps.
-/

namespace Diagram

namespace Sliced

open Canon Canon.SlicedTangle Canon.SlicedTangle.StrandTrace

/-- A piece of strand: the entrance at which it starts, the entrances on it and the one at which
it goes on. -/
structure Strand where
  /-- The entrance at which the piece starts. -/
  start : ℕ × Bool × ℕ
  /-- The entrance at which the strand goes on after the piece. -/
  stop : ℕ × Bool × ℕ
  /-- The entrances on the piece. -/
  seg : List (ℕ × Bool × ℕ)

namespace Strand

/-- The end at which the strand arrives (`true`) or at which it starts. -/
def endAt (s : Strand) (arrive : Bool) : ℕ × Bool × ℕ := if arrive then s.stop else s.start

/-- A piece extended by the entrance `x` at one of its ends, which moves to `e`. -/
def extend (s : Strand) (arrive : Bool) (x e : ℕ × Bool × ℕ) : Strand :=
  if arrive then ⟨s.start, e, s.seg ++ [x]⟩ else ⟨e, s.stop, x :: s.seg⟩

/-- Two pieces joined through the entrance `x`. -/
def join (s t : Strand) (x : ℕ × Bool × ℕ) : Strand := ⟨s.start, t.stop, s.seg ++ x :: t.seg⟩

/-- Extending at one end keeps the other end. -/
theorem endAt_extend (s : Strand) (d d' : Bool) (x e : ℕ × Bool × ℕ) :
    (s.extend d x e).endAt d' = if d' = d then e else s.endAt d' := by
  cases d <;> cases d' <;> rfl

end Strand

/-- Pieces of strand with their `2 n` ends, listed with flags for arrival, at the given points. -/
structure Strands (T : List (List Elementary)) (m : ℕ) {n : ℕ} (E : List (Fin n × Bool))
    (pts : List (ℕ × ℕ)) (σ : Fin n → Strand) : Prop where
  /-- Every piece has two ends. -/
  length : E.length = 2 * n
  /-- Both ends of every piece are listed. -/
  mem : ∀ e, e ∈ E
  /-- The ends lie at the points. -/
  ends : List.Forall₂ (fun e pt => (σ e.1).endAt e.2 = pointEnt T m pt) E pts
  /-- Every piece follows the strand. -/
  segs : ∀ i, IsSegment T (σ i).start (σ i).seg (σ i).stop

/-- Entrywise related concatenations are entrywise related part by part. -/
theorem forall₂_append_iff_and {α β : Type*} {R : α → β → Prop} :
    ∀ {A B : List α} {A' B' : List β}, A.length = A'.length →
      (List.Forall₂ R (A ++ B) (A' ++ B') ↔ List.Forall₂ R A A' ∧ List.Forall₂ R B B')
  | [], _, [], _, _ => by simp
  | a :: A, B, a' :: A', B', h => by
    simp [forall₂_append_iff_and (A := A) (A' := A') (by simpa using h), and_assoc]

namespace Strands

variable {T : List (List Elementary)} {m n : ℕ} {E : List (Fin n × Bool)} {pts : List (ℕ × ℕ)}
  {σ : Fin n → Strand}

/-- The ends are listed once. -/
theorem nodup (h : Strands T m E pts σ) : E.Nodup := by
  have h1 : E.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun e => by simp [h.mem e]
  have h2 := congrArg Finset.card h1
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    List.card_toFinset] at h2
  have h3 := h.length
  rw [← List.dedup_eq_self]
  exact List.Sublist.eq_of_length (List.dedup_sublist E) (by omega)

/-- A piece is extended at one of its ends. -/
theorem extend {A B : List (Fin n × Bool)} {A' B' : List (ℕ × ℕ)} {i : Fin n} {d : Bool}
    {pt pt' : ℕ × ℕ} {x : ℕ × Bool × ℕ} (h : Strands T m (A ++ (i, d) :: B) (A' ++ pt :: B') σ)
    (hlen : A.length = A'.length)
    (hx : if d then IsSegment T (pointEnt T m pt) [x] (pointEnt T m pt')
      else IsSegment T (pointEnt T m pt') [x] (pointEnt T m pt)) :
    Strands T m (A ++ (i, d) :: B) (A' ++ pt' :: B')
      (Function.update σ i ((σ i).extend d x (pointEnt T m pt'))) := by
  have hnd := h.nodup
  have hne : ∀ e ∈ A ++ B, e ≠ (i, d) := fun e he he' => by
    subst he'
    rw [List.nodup_middle, List.nodup_cons] at hnd
    exact hnd.1 he
  have hkeep : ∀ e ∈ A ++ B,
      ((Function.update σ i ((σ i).extend d x (pointEnt T m pt'))) e.1).endAt e.2 =
        (σ e.1).endAt e.2 := by
    intro e he
    by_cases hi : e.1 = i
    · have hd : e.2 ≠ d := fun hd => hne e he (Prod.ext hi hd)
      rw [hi, Function.update_self, Strand.endAt_extend, if_neg hd]
    · rw [Function.update_of_ne hi]
  obtain ⟨hA, hB⟩ := forall₂_append_iff_and hlen |>.1 h.ends
  cases hB with
  | cons hpt hB =>
    refine ⟨h.length, h.mem, forall₂_append_iff_and hlen |>.2 ⟨?_, .cons ?_ ?_⟩, ?_⟩
    · refine List.forall₂_iff_get.2 ⟨hlen, fun a ha hb => ?_⟩
      rw [hkeep _ (List.mem_append_left _ (List.get_mem _ _))]
      exact (List.forall₂_iff_get.1 hA).2 a ha hb
    · simp [Strand.endAt_extend]
    · refine List.forall₂_iff_get.2 ⟨hB.length_eq, fun a ha hb => ?_⟩
      rw [hkeep _ (List.mem_append_right _ (List.get_mem _ _))]
      exact (List.forall₂_iff_get.1 hB).2 a ha hb
    · intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        cases d <;>
          simp only [Strand.endAt, if_true, Bool.false_eq_true, if_false] at hpt hx <;>
          simp only [Strand.extend, if_true, Bool.false_eq_true, if_false]
        · exact IsSegment.append hx (hpt ▸ h.segs j)
        · exact IsSegment.append (h.segs j) (hpt ▸ hx)
      · rw [Function.update_of_ne hj]
        exact h.segs j

/-- Two neighbouring points change places. -/
theorem swap {A B : List (Fin n × Bool)} {A' B' : List (ℕ × ℕ)} {e e' : Fin n × Bool}
    {pt pt' : ℕ × ℕ} (h : Strands T m (A ++ e :: e' :: B) (A' ++ pt :: pt' :: B') σ)
    (hlen : A.length = A'.length) :
    Strands T m (A ++ e' :: e :: B) (A' ++ pt' :: pt :: B') σ := by
  obtain ⟨hA, hB⟩ := forall₂_append_iff_and hlen |>.1 h.ends
  cases hB with
  | cons h₁ hB =>
    cases hB with
    | cons h₂ hB =>
      exact ⟨by simpa using h.length,
        fun x => ((List.Perm.swap e' e B).append_left A).mem_iff.1 (h.mem x),
        forall₂_append_iff_and hlen |>.2 ⟨hA, .cons h₂ (.cons h₁ hB)⟩, h.segs⟩

/-- A minimum starts a piece. -/
theorem cup {A B : List (Fin n × Bool)} {A' B' : List (ℕ × ℕ)}
    (h : Strands T m (A ++ B) (A' ++ B') σ) (hlen : A.length = A'.length) (a : Bool)
    {p q : ℕ × ℕ} (s : Strand) (hp : s.endAt a = pointEnt T m p)
    (hq : s.endAt (!a) = pointEnt T m q) (hs : IsSegment T s.start s.seg s.stop) :
    Strands T m
      (A.map (Prod.map Fin.castSucc id) ++ (Fin.last n, a) :: (Fin.last n, !a) ::
        B.map (Prod.map Fin.castSucc id))
      (A' ++ p :: q :: B') (Fin.snoc σ s : Fin (n + 1) → Strand) := by
  obtain ⟨hA, hB⟩ := forall₂_append_iff_and hlen |>.1 h.ends
  refine ⟨?_, fun e => ?_, forall₂_append_iff_and (by simpa using hlen) |>.2
    ⟨List.forall₂_map_left_iff.2 (hA.imp fun e pt he => by simpa using he),
      .cons (by simpa using hp) (.cons (by simpa using hq)
        (List.forall₂_map_left_iff.2 (hB.imp fun e pt he => by simpa using he)))⟩, fun i => ?_⟩
  · have := h.length
    simp only [List.length_append, List.length_map, List.length_cons] at this ⊢
    omega
  · obtain ⟨i, b⟩ := e
    induction i using Fin.lastCases with
    | last => cases a <;> cases b <;> simp
    | cast i =>
      rcases List.mem_append.1 (h.mem (i, b)) with he | he
      · exact List.mem_append_left _ (List.mem_map.2 ⟨_, he, rfl⟩)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.2 ⟨_, he, rfl⟩)))
  · induction i using Fin.lastCases with
    | last => simpa using hs
    | cast i => simpa using h.segs i

/-- The first of two pieces joined by a maximum whose left end has the flag `a`. -/
def joinFst {n : ℕ} (i j : Fin n) (a : Bool) : Fin n := if a then i else j

/-- The second of two pieces joined by a maximum whose left end has the flag `a`. -/
def joinSnd {n : ℕ} (i j : Fin n) (a : Bool) : Fin n := if a then j else i

/-- A maximum on two pieces joins them. -/
theorem join {n : ℕ} {σ : Fin (n + 1) → Strand} {A B : List (Fin (n + 1) × Bool)}
    {A' B' : List (ℕ × ℕ)} {i j : Fin (n + 1)} {a : Bool} {p q : ℕ × ℕ} {x : ℕ × Bool × ℕ}
    (h : Strands T m (A ++ (i, a) :: (j, !a) :: B) (A' ++ p :: q :: B') σ)
    (hlen : A.length = A'.length) (hij : i ≠ j)
    (hx : if a then IsSegment T (pointEnt T m p) [x] (pointEnt T m q)
      else IsSegment T (pointEnt T m q) [x] (pointEnt T m p)) :
    Strands T m ((A ++ B).map (Prod.map (absorb i j hij) id)) (A' ++ B')
      (Function.update (σ ∘ j.succAbove) (absorb i j hij i)
        ((σ (joinFst i j a)).join (σ (joinSnd i j a)) x)) := by
  have hnd := h.nodup
  have hperm : (A ++ (i, a) :: (j, !a) :: B).Perm ((i, a) :: (j, !a) :: (A ++ B)) :=
    List.perm_middle.trans (List.perm_middle.cons _)
  have hnd' := hperm.nodup_iff.1 hnd
  rw [List.nodup_cons, List.mem_cons, List.nodup_cons] at hnd'
  have hne : ∀ e ∈ A ++ B, e ≠ (i, a) ∧ e ≠ (j, !a) := fun e he =>
    ⟨fun e' => hnd'.1 (.inr (e' ▸ he)), fun e' => hnd'.2.1 (e' ▸ he)⟩
  have hback : ∀ e, e ≠ (i, a) → e ≠ (j, !a) → e ∈ A ++ B := fun e h₁ h₂ => by
    simpa [h₁, h₂] using hperm.mem_iff.1 (h.mem e)
  have hkeep : ∀ e ∈ A ++ B,
      ((Function.update (σ ∘ j.succAbove) (absorb i j hij i)
        ((σ (joinFst i j a)).join (σ (joinSnd i j a)) x)) (absorb i j hij e.1)).endAt e.2 =
        (σ e.1).endAt e.2 := by
    intro e he
    obtain ⟨h₁, h₂⟩ := hne e he
    obtain ⟨y, d⟩ := e
    by_cases hyi : y = i
    · subst hyi
      have : d = !a := Bool.eq_not_of_ne fun e => h₁ (e ▸ rfl)
      subst this
      cases a <;> simp [Strand.endAt, Strand.join, joinFst, joinSnd]
    by_cases hyj : y = j
    · subst hyj
      have : d = a := by
        rcases Bool.eq_or_eq_not d a with e | e
        exacts [e, absurd (e ▸ rfl) h₂]
      subst this
      cases d <;> simp [BeadCalculus.absorb_self, Strand.endAt, Strand.join, joinFst, joinSnd]
    have : absorb i j hij y ≠ absorb i j hij i := fun e => by
      rcases (BeadCalculus.absorb_eq_iff i j hij y i).1 e with e | ⟨e, -⟩ | ⟨e, -⟩
      exacts [hyi e, hyi e, hyj e]
    simp [Function.update_of_ne this, BeadCalculus.absorb_of_ne i j hij hyj]
  obtain ⟨hA, hB⟩ := forall₂_append_iff_and hlen |>.1 h.ends
  cases hB with
  | cons hp hB =>
    cases hB with
    | cons hq hB =>
      refine ⟨?_, ?_, ?_, fun y => ?_⟩
      · have := h.length
        simp only [List.length_append, List.length_map, List.length_cons] at this ⊢
        omega
      · rintro ⟨y, d⟩
        by_cases hy : y = absorb i j hij i
        · subst hy
          rcases Bool.eq_or_eq_not d a with rfl | rfl
          · exact List.mem_map.2 ⟨(j, d), hback _ (by simp [hij.symm]) (by simp),
              by simp [BeadCalculus.absorb_self]⟩
          · exact List.mem_map.2 ⟨(i, !a), hback _ (by simp) (by simp [hij]), rfl⟩
        · refine List.mem_map.2 ⟨(j.succAbove y, d), hback _ (fun e => hy ?_)
            (fun e => Fin.succAbove_ne j y (congrArg Prod.fst e)),
            by simp [BeadCalculus.absorb_succAbove]⟩
          exact (BeadCalculus.absorb_succAbove i j hij y).symm.trans
            (congrArg (absorb i j hij) (congrArg Prod.fst e))
      · rw [List.forall₂_map_left_iff]
        refine forall₂_append_iff_and hlen |>.2 ⟨?_, ?_⟩ <;>
          refine List.forall₂_iff_get.2 ⟨?_, fun c hc hd => ?_⟩
        · exact hlen
        · simp only [Prod.map, id_eq]
          rw [hkeep _ (List.mem_append_left _ (List.get_mem _ _))]
          exact (List.forall₂_iff_get.1 hA).2 c hc hd
        · exact hB.length_eq
        · simp only [Prod.map, id_eq]
          rw [hkeep _ (List.mem_append_right _ (List.get_mem _ _))]
          exact (List.forall₂_iff_get.1 hB).2 c hc hd
      · by_cases hy : y = absorb i j hij i
        · subst hy
          rw [Function.update_self]
          cases a <;>
            simp only [Strand.endAt, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true,
              if_false] at hp hq hx <;>
            simp only [Strand.join, joinFst, joinSnd, Bool.false_eq_true, if_true, if_false]
          · exact (h.segs j).append (hq ▸ IsSegment.append hx (hp ▸ h.segs i))
          · exact (h.segs i).append (hp ▸ IsSegment.append hx (hq ▸ h.segs j))
        · rw [Function.update_of_ne hy]
          exact h.segs _

/-- The ends listed along a renumbering of the pieces. -/
theorem cast {n' : ℕ} (e : n' = n) {E' : List (Fin n' × Bool)}
    (hE : E'.map (Prod.map (Fin.cast e) id) = E) (h : Strands T m E pts σ) :
    Strands T m E' pts (σ ∘ Fin.cast e) := by
  subst e hE
  simpa using h

end Strands

end Sliced

end Diagram
