/-
Adequacy and the reduced state graph of Montesinos diagrams with enough positive tangles.
-/
import Canon.Lemmas.Diagram.Montesinos.Bands
import Canon.Lemmas.Diagram.Montesinos.StateColouring
import Canon.Lemmas.Diagram.TangleSumTwist

/-!
# Montesinos diagrams with several tangles of positive slope

The positive tangles separate the all-`A` state of a reduced Montesinos diagram into as many
outer circles as there are such tangles, in a cyclic order.  With at least two the diagram is
`A`-adequate; with at least three the edges inside one tangle are parallel to none inside
another, and going round the cycle shows that the reduced state graph is no tree.

## Main results

* `FurtherTheory.IsReducedMontesinos.isAAdequate`, `FurtherTheory.IsReducedMontesinos.isConnected`
* `FurtherTheory.IsReducedMontesinos.not_isTree`
-/

namespace Diagram.Montesinos

open Sum (inl inr)

/-- The colours of the circles: the outer circle at a place, or a colour inside a tangle with the
mark of the first positive one. -/
abbrev RowColour : Type := ℕ ⊕ Bool × ℕ

/-- The colours of the positive tangle at the place `i` of `p`. -/
def posRename (p i : ℕ) : ℕ → RowColour
  | 0 => inl (i % p)
  | 1 => inl ((i + 1) % p)
  | m + 2 => inr (decide (i = 0), m)

/-- The colours of a negative tangle at the place `i` of `p`. -/
def negRename (p i : ℕ) : ℕ → RowColour
  | 0 => inl (i % p)
  | m + 1 => inr (false, m)

/-- Two neighbouring places are different when there are two or more. -/
theorem succ_mod_ne {p i : ℕ} (hp : 2 ≤ p) : (i + 1) % p ≠ i % p := by
  intro h
  have h1 := Nat.ModEq.add_left_cancel' i (show i + 1 ≡ i + 0 [MOD p] from h)
  rw [Nat.ModEq, Nat.one_mod_eq_one.2 (by omega), Nat.zero_mod] at h1
  exact one_ne_zero h1

/-- The colours of a positive tangle are all different. -/
theorem posRename_injective {p : ℕ} (hp : 2 ≤ p) (i : ℕ) :
    Function.Injective (posRename p i) := by
  intro m n h
  have h1 := succ_mod_ne (i := i) hp
  rcases m with - | - | m <;> rcases n with - | - | n <;>
    simp_all [posRename, eq_comm]

/-- The colours of a negative tangle are all different. -/
theorem negRename_injective (p i : ℕ) : Function.Injective (negRename p i) := by
  intro m n h
  rcases m with - | m <;> rcases n with - | n <;> simp_all [negRename]

/-- The marked colours: the two outer circles of the first positive tangle and what is inside. -/
def isMarked : RowColour → Bool
  | inl a => decide (a ≤ 1)
  | inr (b, _) => b

/-- The height of a colour: `1` on the second outer circle. -/
def height : RowColour → ℤ
  | inl 1 => 1
  | _ => 0

/-- The weight of a pair of colours: the rise of the height inside the first positive tangle. -/
def weight (a b : RowColour) : ℤ :=
  if isMarked a && isMarked b then height b - height a else 0

/-- The weight is antisymmetric. -/
theorem weight_swap (a b : RowColour) : weight b a = -weight a b := by
  unfold weight
  cases isMarked a <;> cases isMarked b <;> simp

/-- The height of a place before the turn round the row is complete. -/
def rise (i : ℕ) : ℤ := if i = 0 then 0 else 1

/-- On the colours of one positive tangle the weight is a difference. -/
theorem weight_posRename {p i : ℕ} (hp : 3 ≤ p) (hi : i < p) {m n : ℕ} (hmn : m ≠ n) :
    weight (posRename p i m) (posRename p i n) =
      (if n = 1 then rise (i + 1) else rise i) - (if m = 1 then rise (i + 1) else rise i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have h1 : 1 % p = 1 := Nat.one_mod_eq_one.2 (by omega)
    rcases m with - | - | m <;> rcases n with - | - | n <;>
      simp_all [posRename, weight, isMarked, height, rise]
  · have hi' : i % p = i := Nat.mod_eq_of_lt hi
    have hrise : rise (i + 1) = rise i := by simp [rise, hi0.ne']
    have hmark : ∀ k, 2 ≤ k → isMarked (posRename p i k) = false := by
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      simp [posRename, isMarked, hi0.ne']
    have hone : isMarked (posRename p i 0) = false ∨ isMarked (posRename p i 1) = false := by
      by_cases h2 : 2 ≤ i
      · left; simp [posRename, isMarked, hi']; omega
      · right
        obtain rfl : i = 1 := by omega
        have h22 : 2 % p = 2 := Nat.mod_eq_of_lt (by omega)
        simp [posRename, isMarked, h22]
    have hz : (isMarked (posRename p i m) && isMarked (posRename p i n)) = false := by
      rcases m with - | - | m <;> rcases n with - | - | n
      all_goals
        first
          | exact absurd rfl hmn
          | (simp [hmark _ (Nat.le_add_left 2 _)]; done)
          | (rcases hone with h | h <;> simp [h])
    rw [weight, if_neg (by simp [hz]), hrise]
    simp

/-- On the colours of one negative tangle the weight vanishes. -/
theorem weight_negRename {p i : ℕ} {m n : ℕ} (hmn : m ≠ n) :
    weight (negRename p i m) (negRename p i n) = 0 := by
  rcases m with - | m <;> rcases n with - | n <;>
    simp_all [negRename, weight, isMarked]

/-- A sum of sides is the outer sides. -/
theorem sumEnds_sideEnds {β : Type*} (a b c : β) :
    sumEnds (sideEnds a b) (sideEnds b c) = sideEnds a c := by
  funext z
  rcases z with k | k <;> fin_cases k <;> rfl

/-- The facts about one tangle of a row that the row needs. -/
def RowPiece (X : Bool × TangleB.PD 2 2) : Prop :=
  IsLinked X.2 ∧ if X.1 then HasColouring X.2 (sideEnds 0 1) else HasColouring X.2 (capEnds 0 0)

/-- One piece at a place of the row, with a weight that is a difference on it. -/
theorem RowPiece.hasFlow {X : Bool × TangleB.PD 2 2} (hX : RowPiece X) {p i : ℕ} (hp : 2 ≤ p)
    (ω : RowColour → RowColour → ℤ) (V : ℕ → ℤ)
    (hωp : X.1 = true → ∀ m n, m ≠ n → ω (posRename p i m) (posRename p i n) =
      (if n = 1 then V (i + 1) else V i) - (if m = 1 then V (i + 1) else V i))
    (hωn : ∀ m n, m ≠ n → ω (negRename p i m) (negRename p i n) = 0) :
    HasFlow X.2 (sideEnds (inl (i % p)) (inl ((i + cond X.1 1 0) % p))) ω
      (sideEnds (V i) (V (i + cond X.1 1 0))) := by
  obtain ⟨b, T⟩ := X
  obtain ⟨hT, hc⟩ := hX
  cases b
  · have h := (show HasColouring T (capEnds 0 0) from hc).hasFlow hT (negRename_injective p i)
      (ω := ω) (fun _ => V i) fun m n hmn => by rw [hωn m n hmn, sub_self]
    rw [comp_capEnds, comp_capEnds] at h
    have e : ∀ {β : Type} (a : β), capEnds a a = sideEnds a a := fun a => by
      funext z
      rcases z with k | k <;> fin_cases k <;> rfl
    rw [e, e] at h
    exact h
  · have h := (show HasColouring T (sideEnds 0 1) from hc).hasFlow hT (posRename_injective hp i)
      (fun m => if m = 1 then V (i + 1) else V i) (hωp rfl)
    rw [comp_sideEnds, comp_sideEnds] at h
    exact h

/-- A row of pieces, starting at the place `i`. -/
theorem row_hasFlow {p : ℕ} (hp : 2 ≤ p) (ω : RowColour → RowColour → ℤ) (V : ℕ → ℤ)
    (hωp : ∀ i < p, ∀ m n, m ≠ n → ω (posRename p i m) (posRename p i n) =
      (if n = 1 then V (i + 1) else V i) - (if m = 1 then V (i + 1) else V i))
    (hωn : ∀ i m n, m ≠ n → ω (negRename p i m) (negRename p i n) = 0) :
    ∀ (L : List (Bool × TangleB.PD 2 2)) (i : ℕ), L ≠ [] → (∀ X ∈ L, RowPiece X) →
      i + L.countP (·.1) ≤ p →
      IsLinked ((L.map Prod.snd).foldr tangleSum zeroTangle) ∧
        HasFlow ((L.map Prod.snd).foldr tangleSum zeroTangle)
          (sideEnds (inl (i % p)) (inl ((i + L.countP (·.1)) % p))) ω
          (sideEnds (V i) (V (i + L.countP (·.1))))
  | [], _, h, _, _ => absurd rfl h
  | X :: L, i, _, hL, hi => by
    have hX := hL X (List.mem_cons_self ..)
    have hcount : (X :: L).countP (·.1) = cond X.1 1 0 + L.countP (·.1) := by
      rw [List.countP_cons]
      cases X.1 <;> simp [Nat.add_comm]
    rw [hcount, ← Nat.add_assoc]
    rw [hcount] at hi
    have hflow := hX.hasFlow hp ω V (i := i)
      (fun h => hωp i (by rw [h] at hi; simp only [cond_true] at hi; omega)) (hωn i)
    rw [List.map_cons, List.foldr_cons]
    by_cases hnil : L = []
    · subst hnil
      rw [List.map_nil, List.foldr_nil, tangleSum_rightUnit]
      exact ⟨hX.1, hflow⟩
    obtain ⟨h₁, h₂⟩ := row_hasFlow hp ω V hωp hωn L (i + cond X.1 1 0) hnil
      (fun Y hY => hL Y (List.mem_cons_of_mem _ hY)) (by omega)
    refine ⟨hX.1.tangleSum h₁, ?_⟩
    rw [← sumEnds_sideEnds (inl (i % p)) (inl ((i + cond X.1 1 0) % p)),
      ← sumEnds_sideEnds (V i) (V (i + cond X.1 1 0))]
    exact hflow.tangleSum h₂ rfl rfl rfl

variable {T : TangleB.PD 2 2}

/-- The arcs of a numerator closure. -/
theorem inl_edge_numerator (T : TangleB.PD 2 2) (d : (numerator T).Dart) :
    (inl ((numerator T).edge d) : T.Dart) =
      detach (detach T.edge (inr endNW) (inr endNE)) (inr endSW) (inr endSE) (inl d) :=
  (detach_detach_inl T (e₁ := endNW) (e₁' := endNE) (e₂ := endSW) (e₂' := endSE) (by decide)
    d).symm

/-- The strand on top at a crossing of a numerator closure. -/
theorem oddOver_numerator (T : TangleB.PD 2 2) (c : Fin T.numCrossings) :
    (numerator T).oddOver c = T.oddOver c := by
  simp [numerator, closeUp, PD.oddOver, PD.overOfOdd]

/-- The all-`A` smoothing of a numerator closure. -/
theorem smooth_numerator (T : TangleB.PD 2 2) (d : (numerator T).Dart) :
    (numerator T).smooth (fun _ => false) d = (d.1, aPartner (T.oddOver d.1) d.2) :=
  (smooth_false_eq (numerator T) d.1 d.2).trans
    (congrArg (fun b => (d.1, aPartner b d.2)) (oddOver_numerator T d.1))

/-- A function on a closure constant along the arcs extends to the tangle so that it agrees at
the ends that are joined. -/
theorem exists_extend_numerator {β : Type*} (T : TangleB.PD 2 2) (x₀ : β)
    (g : (numerator T).Dart → β) (hg : ∀ d, g ((numerator T).edge d) = g d) :
    ∃ g' : T.Dart → β, (∀ x, g' (T.edge x) = g' x) ∧ g' (inr endNW) = g' (inr endNE) ∧
      g' (inr endSW) = g' (inr endSE) ∧ ∀ d, g' (inl d) = g d := by
  set e₁ := detach T.edge (inr endNW) (inr endNE)
  have h21 := detach_detach T.edge_edge (inr endNW) (inr endNE)
  have hne1 := detach_ne T.edge_ne (inr endNW) (inr endNE)
  let g₀ : T.Dart → β := Sum.elim g fun _ => x₀
  have hfour := detach_detach_apply (e := T.edge) T.edge_edge T.edge_ne (a := inr endNW)
    (b := inr endNE) (a' := inr endSW) (b' := inr endSE) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  have hinv : ∀ x, g₀ (detach e₁ (inr endSW) (inr endSE) x) = g₀ x := by
    rintro (d | k | k)
    · exact (congrArg g₀ (inl_edge_numerator T d).symm).trans (hg d)
    all_goals
      fin_cases k
      first
        | exact (congrArg g₀ hfour.1).trans rfl
        | exact (congrArg g₀ hfour.2.2.1).trans rfl
    · exact (congrArg g₀ hfour.2.2.2).trans rfl
    · exact (congrArg g₀ hfour.2.1).trans rfl
  obtain ⟨g₁, hg₁, hS, ho₁⟩ := exists_extend_detach h21 hne1 (by simp) hinv
  obtain ⟨g₂, hg₂, hN, ho₂⟩ := exists_extend_detach T.edge_edge T.edge_ne (by simp) hg₁
  refine ⟨g₂, hg₂, hN, ?_, fun d => ?_⟩
  · rw [ho₂ _ (by simp) (by simp), ho₂ _ (by simp) (by simp), hS]
  · rw [ho₂ _ (by simp) (by simp), ho₁ _ (by simp) (by simp)]
    rfl

/-- The closure of a linked tangle is connected and has a crossing. -/
theorem IsLinked.isConnected_numerator (hT : IsLinked T) : (numerator T).IsConnected := by
  have hcr : ∀ z, ∃ p, T.edge (inr z) = inl p := fun z => by
    rcases h : T.edge (inr z) with p | p
    exacts [⟨p, rfl⟩, absurd h (hT.edge_ne_inr z p)]
  obtain ⟨p, hp⟩ := hcr endNW
  have : Nonempty (numerator T).Crossing := ⟨p.1⟩
  refine PD.isConnected_of_forall_eq ?_ fun g hg c c' => ?_
  · obtain ⟨q, hq⟩ := hcr endSW
    have h1 : detach T.edge (inr endNW) (inr endNE) (inr endSW) = inl q :=
      detach_of_pair T.edge_edge hq (by simp) (by simp) (by simp) (by simp)
    show T.loops + _ + _ = 0
    rw [hT.loops_eq, if_neg (hT.edge_ne_inr _ _), if_neg (by rw [h1]; simp)]
  · obtain ⟨g', h₁, -, -, h₄⟩ :=
      exists_extend_numerator T True (fun d => g d.1) fun d => hg d.1 d.2
    have := hT.eq_of_invariant g' h₁ (fun c i => (h₄ (c, i)).trans (h₄ (c, 0)).symm)
      (inl (c, 0)) (inl (c', 0))
    exact ((h₄ (c, 0)).symm.trans this).trans (h₄ (c', 0))

/-- A flow of a tangle whose joined ends have one colour, read on the closure. -/
theorem HasFlow.numerator {e : Fin 2 ⊕ Fin 2 → RowColour} {ω : RowColour → RowColour → ℤ}
    {u : Fin 2 ⊕ Fin 2 → ℤ} (h : HasFlow T e ω u) (hN : e endNW = e endNE)
    (hS : e endSW = e endSE) :
    ∃ f : (Diagram.numerator T).Dart → RowColour,
      (∀ d, f ((Diagram.numerator T).edge d) = f d) ∧
      (∀ d, f ((Diagram.numerator T).smooth (fun _ => false) d) = f d) ∧
      (∀ d, f ((Diagram.numerator T).opp d) ≠ f d) ∧
      ∀ g : (Diagram.numerator T).Dart → ℤ, (∀ d, g ((Diagram.numerator T).edge d) = g d) →
        (∀ d, g ((Diagram.numerator T).smooth (fun _ => false) d) = g d) →
        (∀ d, g ((Diagram.numerator T).opp d) =
          g d + ω (f d) (f ((Diagram.numerator T).opp d))) →
        u endNW = u endNE := by
  obtain ⟨f, ⟨hf, hz⟩, hfl⟩ := h
  refine ⟨fun d => f (inl d), fun d => ?_, fun d => ?_, fun d => hf.ne d.1 d.2,
    fun g hg hs ho => ?_⟩
  · refine (congrArg f (inl_edge_numerator T d)).trans ?_
    refine apply_detach (fun y => apply_detach hf.edge ?_ y) ?_ _
    · rw [hz, hz, hN]
    · rw [hz, hz, hS]
  · obtain ⟨c, i⟩ := d
    exact (congrArg (fun x => f (inl x)) (smooth_numerator T (c, i))).trans (hf.smooth c i)
  · obtain ⟨g', h₁, h₂, -, h₄⟩ := exists_extend_numerator T 0 g hg
    have := hfl g' h₁
      (fun c i => by
        rw [h₄, h₄]
        exact (congrArg g (smooth_numerator T (c, i))).symm.trans (hs (c, i)))
      (fun c i => by rw [h₄, h₄]; exact ho (c, i)) endNW endNE
    rw [h₂] at this
    omega

/-- The pieces of a Montesinos drawing have the colourings that the row needs. -/
theorem rowPieces {r : List ℚ} {bs : List (List (ℕ × ℕ))}
    (hbs : List.Forall₂ IsConstantSignBands r bs) (hden : ∀ q ∈ r, q.den ≠ 1)
    (habs : ∀ q ∈ r, ¬ 0 < q → |q| < 1) :
    ∃ L : List (Bool × TangleB.PD 2 2), L.length = r.length ∧ (∀ X ∈ L, RowPiece X) ∧
      L.countP (·.1) = r.countP (fun q => 0 < q) ∧
      montesinosDrawing r bs = numerator ((L.map Prod.snd).foldr tangleSum zeroTangle) := by
  refine ⟨List.zipWith
    (fun q l => (decide (0 < q), bandDrawing (decide (0 < q)) true l)) r bs, ?_, ?_, ?_, ?_⟩
  · simp [hbs.length_eq]
  · induction hbs with
    | nil => simp
    | @cons q l r bs hq hrest ih =>
      intro X hX
      rw [List.zipWith_cons_cons, List.mem_cons] at hX
      rcases hX with rfl | hX
      · have hd := hden q (List.mem_cons_self ..)
        by_cases hpos : 0 < q
        · have h := bandDrawing_pos hq hd hpos
          exact ⟨h.1, by simpa [decide_eq_true hpos] using h.2⟩
        · have h := bandDrawing_neg hq hd hpos (habs q (List.mem_cons_self ..) hpos)
          exact ⟨h.1, by simpa [decide_eq_false hpos] using h.2⟩
      · exact ih (fun q hq => hden q (List.mem_cons_of_mem _ hq))
          (fun q hq => habs q (List.mem_cons_of_mem _ hq)) X hX
  · clear * - hbs
    induction hbs with
    | nil => rfl
    | @cons q l r bs hq hrest ih =>
      rw [List.zipWith_cons_cons, List.countP_cons, List.countP_cons, ih]
  · show numerator _ = _
    rw [List.map_zipWith]

/-- The colouring of a Montesinos drawing, with what a potential of the weights would say. -/
theorem exists_drawing_colouring {r : List ℚ} {bs : List (List (ℕ × ℕ))}
    (hbs : List.Forall₂ IsConstantSignBands r bs) (hden : ∀ q ∈ r, q.den ≠ 1)
    (habs : ∀ q ∈ r, ¬ 0 < q → |q| < 1) (hp : 2 ≤ r.countP (fun q => 0 < q))
    (ω : RowColour → RowColour → ℤ) (V : ℕ → ℤ)
    (hωp : ∀ i < r.countP (fun q => 0 < q), ∀ m n, m ≠ n →
      ω (posRename (r.countP (fun q => 0 < q)) i m) (posRename (r.countP (fun q => 0 < q)) i n) =
        (if n = 1 then V (i + 1) else V i) - (if m = 1 then V (i + 1) else V i))
    (hωn : ∀ i m n, m ≠ n → ω (negRename (r.countP (fun q => 0 < q)) i m)
      (negRename (r.countP (fun q => 0 < q)) i n) = 0) :
    (montesinosDrawing r bs).IsConnected ∧
      ∃ f : (montesinosDrawing r bs).Dart → RowColour,
        (∀ d, f ((montesinosDrawing r bs).edge d) = f d) ∧
        (∀ d, f ((montesinosDrawing r bs).smooth (fun _ => false) d) = f d) ∧
        (∀ d, f ((montesinosDrawing r bs).opp d) ≠ f d) ∧
        ∀ g : (montesinosDrawing r bs).Dart → ℤ,
          (∀ d, g ((montesinosDrawing r bs).edge d) = g d) →
          (∀ d, g ((montesinosDrawing r bs).smooth (fun _ => false) d) = g d) →
          (∀ d, g ((montesinosDrawing r bs).opp d) =
            g d + ω (f d) (f ((montesinosDrawing r bs).opp d))) →
          V 0 = V (r.countP (fun q => 0 < q)) := by
  obtain ⟨L, hlen, hL, hcount, hM⟩ := rowPieces hbs hden habs
  have hne : L ≠ [] := fun h => by
    have := (List.countP_le_length (p := fun q : ℚ => decide (0 < q)) (l := r))
    rw [h, List.length_nil] at hlen
    omega
  obtain ⟨hlink, hflow⟩ := row_hasFlow hp ω V hωp hωn L 0 hne hL (by rw [hcount, Nat.zero_add])
  rw [hcount, Nat.zero_add] at hflow
  rw [hM]
  exact ⟨hlink.isConnected_numerator,
    hflow.numerator (by simp [sideEnds]) (by simp [sideEnds])⟩

end Diagram.Montesinos

namespace FurtherTheory

open Diagram Diagram.Montesinos

variable {P : PD} {r : List ℚ}

/-- The tangles of non-positive slope of a reduced Montesinos diagram with a positive one have
slopes of absolute value below one. -/
theorem IsReducedMontesinos.abs_lt_one (h : IsReducedMontesinos P r)
    (hp : 0 < r.countP (fun q => 0 < q)) : ∀ q ∈ r, ¬ 0 < q → |q| < 1 := by
  intro q hq hneg
  rcases h.slopes with hs | hs | hs
  · exact absurd (hs q hq) hneg
  · obtain ⟨q', hq', hpos⟩ := List.countP_pos_iff.1 hp
    exact absurd (of_decide_eq_true hpos) (not_lt.2 (hs q' hq').le)
  · exact hs q hq

/-- **A reduced Montesinos diagram with two tangles of positive slope is `A`-adequate.** -/
theorem IsReducedMontesinos.isAAdequate (h : IsReducedMontesinos P r)
    (hp : 2 ≤ r.countP (fun q => 0 < q)) : P.IsAAdequate := by
  have habs := h.abs_lt_one (by omega)
  have hden := h.den_ne_one
  obtain ⟨bs, hbs, hiso⟩ := h.exists_drawing
  obtain ⟨e, rot, hvia⟩ := (PD.iso_iff _ _).1 hiso
  obtain ⟨-, f, he, hs, ho, -⟩ := exists_drawing_colouring hbs hden habs hp (fun _ _ => 0)
    (fun _ => 0) (fun _ _ m n _ => by simp) fun _ _ _ _ => rfl
  refine PD.isAAdequate_of_colouring (fun d => f (hvia.dartEquiv.symm d)) ?_ ?_ ?_ <;>
    intro d <;> obtain ⟨d, rfl⟩ := hvia.dartEquiv.surjective d <;>
    simp only [hvia.edge_dartEquiv, hvia.smooth_dartEquiv, hvia.opp_dartEquiv,
      Equiv.symm_apply_apply]
  exacts [he d, hs d, ho d]

/-- **A reduced Montesinos diagram with two tangles of positive slope is connected.** -/
theorem IsReducedMontesinos.isConnected (h : IsReducedMontesinos P r)
    (hp : 2 ≤ r.countP (fun q => 0 < q)) : P.IsConnected := by
  have habs := h.abs_lt_one (by omega)
  have hden := h.den_ne_one
  obtain ⟨bs, hbs, hiso⟩ := h.exists_drawing
  obtain ⟨e, rot, hvia⟩ := (PD.iso_iff _ _).1 hiso
  obtain ⟨hc, -⟩ := exists_drawing_colouring hbs hden habs hp (fun _ _ => 0)
    (fun _ => 0) (fun _ _ m n _ => by simp) fun _ _ _ _ => rfl
  rw [PD.isConnected_iff_numPieces_add_loops] at hc ⊢
  rwa [← hvia.numPieces_eq, ← hvia.loops_eq]

/-- **The reduced all-`A` state graph of a reduced Montesinos diagram with three tangles of
positive slope is no tree.** -/
theorem IsReducedMontesinos.not_isTree (h : IsReducedMontesinos P r)
    (hp : 3 ≤ r.countP (fun q => 0 < q)) :
    ¬ (P.reducedStateGraph fun _ : Fin P.numCrossings => false).toSimpleGraph.IsTree := by
  have habs := h.abs_lt_one (by omega)
  have hden := h.den_ne_one
  obtain ⟨bs, hbs, hiso⟩ := h.exists_drawing
  obtain ⟨e, rot, hvia⟩ := (PD.iso_iff _ _).1 hiso
  obtain ⟨-, f, he, hs, ho, hno⟩ := exists_drawing_colouring hbs hden habs (by omega) weight rise
    (fun i hi m n hmn => weight_posRename hp hi hmn) fun i m n hmn => weight_negRename hmn
  refine PD.not_isTree_of_weights (fun d => f (hvia.dartEquiv.symm d)) ?_ ?_ ?_ weight weight_swap
    fun g hg1 hg2 hg3 => ?_
  iterate 3
    intro d
    obtain ⟨d, rfl⟩ := hvia.dartEquiv.surjective d
    simp only [hvia.edge_dartEquiv, hvia.smooth_dartEquiv, hvia.opp_dartEquiv,
      Equiv.symm_apply_apply]
    first
      | exact he d
      | exact hs d
      | exact ho d
  have hV := hno (fun d => g (hvia.dartEquiv d))
    (fun d => by have := hg1 (hvia.dartEquiv d); rwa [hvia.edge_dartEquiv] at this)
    (fun d => by have := hg2 (hvia.dartEquiv d); rwa [hvia.smooth_dartEquiv] at this)
    (fun d => by
      have := hg3 (hvia.dartEquiv d)
      rwa [hvia.opp_dartEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this)
  rw [rise, rise, if_pos rfl, if_neg (by omega)] at hV
  omega

end FurtherTheory
