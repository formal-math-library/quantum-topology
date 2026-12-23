/-
Diagrams of the band graph of a chain that cross a curve of the chain oddly.
-/
import Canon.Bridge.Proofs.Skein.ChainGraph.Basic
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.FiniteType
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Realisation
import Mathlib.Data.ZMod.Basic

/-!
# Crossings with the curves of a chain

In the band graph of a chain the middle line of a curve, above a diagram, crosses it as often as
the diagram passes the sides beside that line; modulo two this is the sum of its passages along
the two neighbouring curves.  On an odd number of bands these sums vanish only if the diagram
passes every band evenly.

## Main results

* `Canon.Skein.ChainGraph.Plumbing.exists_odd_crossings`: a diagram odd in some band crosses some
  diagram beside it oddly.
-/

noncomputable section

open Canon.ChordCalculus Canon.Skein.BandModel
open scoped Manifold ContDiff

namespace Canon

section Lists

variable {α γ : Type*}

/-- A count over pairs is a sum of counts over the second entry. -/
private lemma countP_product (p : α × γ → Bool) (k : List γ) :
    ∀ s : List α, (s ×ˢ k).countP p = (k.map fun c => s.countP fun z => p (z, c)).sum
  | [] => by simp
  | z :: s => by
    rw [List.product_cons, List.countP_append, countP_product p k s, List.countP_map]
    induction k with
    | nil => simp
    | cons c k ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
      omega

end Lists

namespace ChordCalculus

variable {β : Type*} {pos disc : β × Bool → ℕ}

open Classical in
/-- The crossings with one chord have the parity of the ends between its ends. -/
lemma countP_cross_eq_between (hpos : Function.Injective pos) (c : Port β × Port β) :
    ∀ s : List (Port β × Port β), (ends (s ++ [c])).Nodup →
      ((s.countP fun z => Cross pos z c : ℕ) : ZMod 2) =
        (ends s).countP fun u => Between (key pos c.1, key pos c.2) (key pos u)
  | [], _ => by simp
  | z :: s, h => by
    have h' : (ends (s ++ [c])).Nodup := h.sublist (by simp [ends])
    have hnd : [key pos z.1, key pos z.2, key pos c.1, key pos c.2].Nodup :=
      (h.sublist (by simp [ends] : [z.1, z.2, c.1, c.2].Sublist _)).map (key_injective hpos)
    have hx : Cross pos z c ↔ ¬(Between (key pos c.1, key pos c.2) (key pos z.1) ↔
        Between (key pos c.1, key pos c.2) (key pos z.2)) := crosses_comm hnd
    simp only [ends_cons, List.countP_cons, decide_eq_true_eq]
    push_cast
    rw [countP_cross_eq_between hpos c s h']
    by_cases h1 : Between (key pos c.1, key pos c.2) (key pos z.1) <;>
      by_cases h2 : Between (key pos c.1, key pos c.2) (key pos z.2) <;>
      simp [hx, h1, h2] <;> grind

/-- A disc holds an even number of ends. -/
lemma count_disc_eq_zero (v : ℕ) : ∀ s : List (Port β × Port β),
    (∀ c ∈ s, disc (side c.1) = disc (side c.2)) →
      ((((ends s).map fun u => disc (side u)).count v : ℕ) : ZMod 2) = 0
  | [], _ => by simp
  | z :: s, h => by
    simp only [ends_cons, List.map_cons, List.count_cons, beq_iff_eq]
    push_cast
    rw [count_disc_eq_zero v s fun c hc => h c (List.mem_cons_of_mem _ hc),
      ← h z List.mem_cons_self]
    split_ifs <;> simp [show (1 : ZMod 2) + 1 = 0 from rfl]

/-- States with no common strand are beside one another. -/
lemma IsState.append_of_disjoint {s k : List (Port β × Port β)} (hs : IsState disc s)
    (hk : IsState disc k) (h : ∀ p ∈ ends s, ∀ q ∈ ends k, p.1.2 ≠ q.1.2) :
    IsState disc (s ++ k) where
  nodup := by
    rw [ends_append]
    exact List.nodup_append.2 ⟨hs.nodup, hk.nodup, fun p hp q hq e => h p hp q hq (by rw [e])⟩
  partner_mem p hp := by
    rw [ends_append, List.mem_append] at hp ⊢
    exact hp.imp (hs.partner_mem p) (hk.partner_mem p)
  disc_eq c hc := (List.mem_append.1 hc).elim (hs.disc_eq c) (hk.disc_eq c)

end ChordCalculus

namespace Skein.ChainGraph.Plumbing

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F} {n : ℕ} (P : Plumbing o n)

/-- Where the two ends of an edge leave the squares. -/
lemma sidePos_false (e : Fin P.graph.numEdges) : P.graph.sidePos (e, false) =
    if (e : ℕ) % 2 = 1 then 4 * ((e : ℕ) / 2) else 4 * ((e : ℕ) / 2) + 3 := by
  simp only [BandData.sidePos, BandData.sideSquare, BandData.sideDir, cond_false]
  split_ifs <;> simp

/-- Where the last ends of the edges are. -/
lemma sidePos_true (e : Fin P.graph.numEdges) : P.graph.sidePos (e, true) =
    if (e : ℕ) % 2 = 1 then
      (if ((e : ℕ) + 1) / 2 < n then 4 * (((e : ℕ) + 1) / 2) + 1 else 4 * ((e : ℕ) / 2) + 2)
    else if (e : ℕ) = 0 then 1 else 4 * ((e : ℕ) / 2 - 1) + 2 := by
  have he : (e : ℕ) < 2 * n := e.isLt
  simp only [BandData.sidePos, BandData.sideSquare, BandData.sideDir, cond_true]
  split_ifs <;> simp <;> omega

/-- The passages of a diagram at a place, modulo two. -/
private def endsAt (s : List (Port (Fin P.graph.numEdges) × Port (Fin P.graph.numEdges))) (p : ℕ) : ZMod 2 :=
  (((ends s).map fun u => P.graph.sidePos (side u)).count p : ℕ)

open Classical in
private lemma endsAt_sidePos {s : List (Port (Fin P.graph.numEdges) × Port (Fin P.graph.numEdges))} (hturn : ∀ c ∈ s, side c.1 ≠ side c.2)
    (hs : IsState P.graph.sideDisc s) (e : Fin P.graph.numEdges) (b : Bool) :
    endsAt P s (P.graph.sidePos (e, b)) = sideDegree (sidePairs s) (e, false) := by
  have hb : sideDegree (sidePairs s) (e, b) = sideDegree (sidePairs s) (e, false) := by
    cases b
    exacts [rfl, (hs.isBalanced hturn e).symm]
  rw [← hb, endsAt, ← countP_side hturn, List.count_eq_countP, List.countP_map]
  congr 1
  refine List.countP_congr fun u _ => ?_
  simp [(P.isBandGraph.sidePos_injective).eq_iff]

/-- The four places of a square hold an even number of ends. -/
private lemma endsAt_square {s : List (Port (Fin P.graph.numEdges) × Port (Fin P.graph.numEdges))} (hs : IsState P.graph.sideDisc s) (v : ℕ) :
    endsAt P s (4 * v) + endsAt P s (4 * v + 1) + endsAt P s (4 * v + 2) +
      endsAt P s (4 * v + 3) = 0 := by
  have hsplit : ∀ l : List ℕ, l.count (4 * v) + l.count (4 * v + 1) + l.count (4 * v + 2) +
      l.count (4 * v + 3) = (l.map (· / 4)).count v := by
    intro l
    induction l with
    | nil => rfl
    | cons w l ih =>
      simp only [List.map_cons, List.count_cons, beq_iff_eq]
      split_ifs <;> omega
  have hdiv : ∀ u : Port (Fin P.graph.numEdges),
      P.graph.sidePos (side u) / 4 = P.graph.sideDisc (side u) := fun u => by
    have := (P.graph.sideDir (side u)).isLt
    simp only [BandData.sidePos, BandData.sideDisc]
    omega
  simp only [endsAt, ← Nat.cast_add, hsplit, List.map_map, Function.comp_def, hdiv]
  exact count_disc_eq_zero v s hs.disc_eq

open Classical in
/-- A chord across a square, above a diagram, has between its ends the passages of one place. -/
private lemma countP_between {s : List (Port (Fin P.graph.numEdges) × Port (Fin P.graph.numEdges))} (hs : IsState P.graph.sideDisc s) {v M : ℕ}
    (hM : ∀ u ∈ ends s, u.1.2 < M) (b c : Fin P.graph.numEdges) :
    (P.graph.sidePos (b, false) = 4 * v → P.graph.sidePos (c, true) = 4 * v + 2 →
      (((ends s).countP fun u => Between (key P.graph.sidePos ((b, M), false),
          key P.graph.sidePos ((c, M), true)) (key P.graph.sidePos u) : ℕ) : ZMod 2) =
        endsAt P s (4 * v + 1)) ∧
    (P.graph.sidePos (b, true) = 4 * v + 1 → P.graph.sidePos (c, false) = 4 * v + 3 →
      (((ends s).countP fun u => Between (key P.graph.sidePos ((b, M), true),
          key P.graph.sidePos ((c, M), false)) (key P.graph.sidePos u) : ℕ) : ZMod 2) =
        endsAt P s (4 * v)) := by
  have hinj := P.isBandGraph.sidePos_injective
  constructor <;> intro h0 h2
  · rw [endsAt, List.count_eq_countP, List.countP_map]
    congr 1
    refine List.countP_congr fun u hu => ?_
    have := hM u hu
    obtain ⟨⟨d, i⟩, e⟩ := u
    simp only [Between, key, side, Prod.Lex.toLex_lt_toLex, decide_eq_true_eq, h0, h2,
      Function.comp_apply, beq_iff_eq, if_true, Bool.false_eq_true,
      if_false] at this ⊢
    by_cases h4 : P.graph.sidePos (d, e) = 4 * v
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj (h0.trans h4.symm))
      simp only [Bool.false_eq_true, if_false]
      omega
    by_cases h6 : P.graph.sidePos (d, e) = 4 * v + 2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj (h2.trans h6.symm))
      simp only [if_true]
      omega
    omega
  · have hfour := endsAt_square P hs v
    have h : (((ends s).countP fun u => Between (key P.graph.sidePos ((b, M), true),
          key P.graph.sidePos ((c, M), false)) (key P.graph.sidePos u) : ℕ) : ZMod 2) =
        endsAt P s (4 * v + 1) + endsAt P s (4 * v + 2) + endsAt P s (4 * v + 3) := by
      simp only [endsAt, ← Nat.cast_add, List.count_eq_countP, List.countP_map]
      congr 1
      clear hfour hs
      revert hM
      generalize ends s = l
      intro hM
      induction l with
      | nil => rfl
      | cons u l ih =>
        have := hM u List.mem_cons_self
        have ih := ih fun w hw => hM w (List.mem_cons_of_mem _ hw)
        obtain ⟨⟨d, i⟩, e⟩ := u
        simp only [List.countP_cons, decide_eq_true_eq, Between, key, side,
          Function.comp_def, beq_iff_eq, Prod.Lex.toLex_lt_toLex, h0, h2, if_true,
          Bool.false_eq_true, if_false] at this ih ⊢
        by_cases h5 : P.graph.sidePos (d, e) = 4 * v + 1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj (h0.trans h5.symm))
          simp only [if_true]
          split_ifs <;> omega
        by_cases h7 : P.graph.sidePos (d, e) = 4 * v + 3
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj (h2.trans h7.symm))
          simp only [Bool.false_eq_true, if_false]
          split_ifs <;> omega
        split_ifs <;> omega
    rw [h, ← sub_eq_zero, CharTwo.sub_eq_add]
    linear_combination hfour

open Classical in
/-- **Odd diagrams cross a curve of the chain oddly.** For an odd number of squares, a diagram
without turns passing some band an odd number of times crosses some diagram beside it an odd
number of times. -/
theorem exists_odd_crossings (hn : Odd n) {s : List (Port (Fin P.graph.numEdges) × Port (Fin P.graph.numEdges))} (hs : IsState P.graph.sideDisc s)
    (hturn : ¬HasTurn s) {b : Fin P.graph.numEdges}
    (hb : Odd (sideDegree (sidePairs s) (b, false))) :
    ∃ m : List (Port (Fin P.graph.numEdges) × Port (Fin P.graph.numEdges)), IsState P.graph.sideDisc m ∧ IsState P.graph.sideDisc (s ++ m) ∧
      Odd ((s ×ˢ m).countP fun z => Cross P.graph.sidePos z.1 z.2) := by
  have hturn' : ∀ c ∈ s, side c.1 ≠ side c.2 := fun c hc e => hturn ⟨c, hc, e⟩
  have hinj := P.isBandGraph.sidePos_injective
  by_contra hno
  set M := ((ends s).map fun u => u.1.2).sum + 1 with hMdef
  have hM : ∀ u ∈ ends s, u.1.2 < M := fun u hu => by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun u => u.1.2) hu)
    omega
  -- the passages of each edge
  let x : ℕ → ZMod 2 := fun e =>
    if h : e < 2 * n then (sideDegree (sidePairs s) ((⟨e, h⟩ : Fin P.graph.numEdges), false) : ℕ)
    else 0
  have hx : ∀ e (h : e < 2 * n) (i : Bool) {p : ℕ}, P.graph.sidePos (⟨e, h⟩, i) = p →
      endsAt P s p = x e := fun e h i p hp => by
    rw [← hp, endsAt_sidePos P hturn' hs]
    simp only [x, dif_pos h]
  -- a curve of the chain crosses the diagram evenly
  have hcurve : ∀ m : List (Port (Fin P.graph.numEdges) × Port (Fin P.graph.numEdges)), IsState P.graph.sideDisc m → (∀ u ∈ ends m, u.1.2 = M) →
      (m.map fun c => (((ends s).countP fun u => Between (key P.graph.sidePos c.1,
        key P.graph.sidePos c.2) (key P.graph.sidePos u) : ℕ) : ZMod 2)).sum = 0 := by
    intro m hm hmM
    have hsm := hs.append_of_disjoint hm fun p hp q hq => by
      rw [hmM q hq]; exact (hM p hp).ne
    have heven : ¬Odd ((s ×ˢ m).countP fun z => Cross P.graph.sidePos z.1 z.2) :=
      fun h => hno ⟨m, hm, hsm, h⟩
    rw [Nat.not_odd_iff_even, ← ZMod.natCast_eq_zero_iff_even, countP_product,
      Nat.cast_list_sum, List.map_map] at heven
    rw [← heven]
    refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
    refine (countP_cross_eq_between hinj c s (hsm.nodup.sublist ?_)).symm
    exact ((List.singleton_sublist.2 hc).append_left s).flatMap _
  have hstate₁ : ∀ e, P.graph.sideDisc (e, true) = P.graph.sideDisc (e, false) →
      IsState P.graph.sideDisc [(((e, M), false), ((e, M), true))] ∧
      IsState P.graph.sideDisc [(((e, M), true), ((e, M), false))] := by
    intro e he
    constructor <;> refine ⟨by simp [ends], fun p hp => ?_, fun c hc => ?_⟩
    all_goals first
      | (simp [ends] at hp ⊢; rcases hp with rfl | rfl <;> simp [partner])
      | (simp at hc; subst hc; simpa [side] using he)
      | (simp at hc; subst hc; simpa [side] using he.symm)
  have hfirst : x 1 = 0 := by
    rcases Nat.lt_or_ge 1 (2 * n) with h1 | h1
    swap
    · simp [x, Nat.not_lt.2 h1]
    let e : Fin P.graph.numEdges := ⟨0, show 0 < 2 * n by omega⟩
    have ht : P.graph.sidePos (e, true) = 4 * 0 + 1 := by rw [sidePos_true]; simp [e]
    have hf : P.graph.sidePos (e, false) = 4 * 0 + 3 := by rw [sidePos_false]; simp [e]
    have h := hcurve _ (hstate₁ e (by
      simp only [BandData.sidePos] at ht hf
      simp only [BandData.sideDisc]
      omega)).2 (by simp [ends])
    rw [List.map_singleton, List.sum_singleton, (countP_between P hs hM e e).2 ht hf] at h
    rwa [← hx 1 h1 false (p := 4 * 0) (by rw [sidePos_false]; simp)]
  have hlast : ∀ k, k + 1 = n → endsAt P s (4 * k + 1) = 0 := by
    intro k hk
    let e : Fin P.graph.numEdges := ⟨2 * k + 1, show 2 * k + 1 < 2 * n by omega⟩
    have hf : P.graph.sidePos (e, false) = 4 * k := by
      rw [sidePos_false, if_pos (show (e : ℕ) % 2 = 1 by simp [e])]
      simp [e]; omega
    have ht : P.graph.sidePos (e, true) = 4 * k + 2 := by
      rw [sidePos_true, if_pos (show (e : ℕ) % 2 = 1 by simp [e]),
        if_neg (by simp [e]; omega)]
      simp [e]; omega
    have h := hcurve _ (hstate₁ e (by
      simp only [BandData.sidePos] at ht hf
      simp only [BandData.sideDisc]
      omega)).1 (by simp [ends])
    rwa [List.map_singleton, List.sum_singleton, (countP_between P hs hM e e).1 hf ht] at h
  have hpos₁ : ∀ k, k + 1 < n → ∀ (h₁ : 2 * k + 1 < 2 * n) (h₂ : 2 * k + 2 < 2 * n),
      P.graph.sidePos (⟨2 * k + 1, h₁⟩, false) = 4 * k ∧
      P.graph.sidePos (⟨2 * k + 1, h₁⟩, true) = 4 * (k + 1) + 1 ∧
      P.graph.sidePos (⟨2 * k + 2, h₂⟩, false) = 4 * (k + 1) + 3 ∧
      P.graph.sidePos (⟨2 * k + 2, h₂⟩, true) = 4 * k + 2 := by
    intro k hk h₁ h₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sidePos_false]; simp; omega
    · rw [sidePos_true]; simp; split_ifs <;> omega
    · rw [sidePos_false]; simp
    · rw [sidePos_true]; simp
  have hmid : ∀ k, k + 1 < n → endsAt P s (4 * k + 1) + endsAt P s (4 * (k + 1)) = 0 := by
    intro k hk
    let f : Fin P.graph.numEdges := ⟨2 * k + 1, show 2 * k + 1 < 2 * n by omega⟩
    let g : Fin P.graph.numEdges := ⟨2 * k + 2, show 2 * k + 2 < 2 * n by omega⟩
    obtain ⟨p₁, p₂, p₃, p₄⟩ := hpos₁ k hk f.isLt g.isLt
    have hm : IsState P.graph.sideDisc
        [(((f, M), false), ((g, M), true)), (((f, M), true), ((g, M), false))] := by
      refine ⟨?_, fun p hp => ?_, fun c hc => ?_⟩
      · simp [ends, f, g]
      · simp [ends] at hp ⊢
        rcases hp with rfl | rfl | rfl | rfl <;> simp [partner]
      · simp only [BandData.sidePos] at p₁ p₂ p₃ p₄
        simp at hc
        rcases hc with rfl | rfl <;> simp only [side, BandData.sideDisc] <;>
          simp only [f, g] at * <;> omega
    have h := hcurve _ hm (by simp [ends])
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    rwa [(countP_between P hs hM f g).1 p₁ p₄, (countP_between P hs hM f g).2 p₂ p₃] at h
  -- the two halves of a curve are passed alike
  have hzero : ∀ k, k + 1 < n → x (2 * k + 1) = x (2 * k + 2) := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨p₁, -, -, p₄⟩ := hpos₁ 0 hk (by omega) (by omega)
      have h := endsAt_square P hs 0
      rw [hx 1 (by omega) false p₁, hx 2 (by omega) true p₄,
        hx 0 (by omega) true (p := 4 * 0 + 1) (by rw [sidePos_true]; simp),
        hx 0 (by omega) false (p := 4 * 0 + 3) (by rw [sidePos_false]; simp)] at h
      rw [← sub_eq_zero, CharTwo.sub_eq_add]
      linear_combination h - (CharTwo.add_self_eq_zero (x 0))
    | succ k ih =>
      intro hk
      obtain ⟨-, p₂, p₃, -⟩ := hpos₁ k (by omega) (by omega) (by omega)
      obtain ⟨q₁, -, -, q₄⟩ := hpos₁ (k + 1) hk (by omega) (by omega)
      have h := endsAt_square P hs (k + 1)
      rw [hx _ (by omega) false q₁, hx _ (by omega) true p₂, hx _ (by omega) true q₄,
        hx _ (by omega) false p₃, ← ih (by omega)] at h
      rw [← sub_eq_zero, CharTwo.sub_eq_add]
      linear_combination h - (CharTwo.add_self_eq_zero (x (2 * k + 1)))
  -- the first half of every curve is passed evenly
  let a : ℕ → ZMod 2 := fun i => if i = 0 then x 0 else x (2 * i - 1)
  have haL : ∀ k < n, endsAt P s (4 * k + 1) = a k := by
    rintro (- | k) hk
    · exact hx 0 (by omega) true (p := 4 * 0 + 1) (by rw [sidePos_true]; simp)
    · rw [hx _ (by omega) true (hpos₁ k hk (by omega) (by omega)).2.1]
      simp [a, Nat.mul_succ]
  have haR : ∀ k < n, endsAt P s (4 * k) = a (k + 1) := by
    intro k hk
    rw [hx (2 * k + 1) (by omega) false (by rw [sidePos_false]; simp; omega)]
    simp [a, Nat.mul_succ]
  have hrec : ∀ k, k + 1 < n → a (k + 2) = a k := fun k hk => by
    have h := hmid k hk
    rw [haL k (by omega), haR (k + 1) hk] at h
    rw [← sub_eq_zero, CharTwo.sub_eq_add, add_comm]
    exact h
  have ha : ∀ i ≤ n, a i = 0 := by
    obtain ⟨d, rfl⟩ := hn
    have hodd : ∀ j, 2 * j + 1 ≤ 2 * d + 1 → a (2 * j + 1) = 0 := fun j => by
      induction j with
      | zero => exact fun _ => by simpa [a] using hfirst
      | succ j ih => exact fun h => (hrec (2 * j + 1) (by omega)).trans (ih (by omega))
    have heven : ∀ j ≤ d, a (2 * (d - j)) = 0 := fun j => by
      induction j with
      | zero => exact fun _ => (haL (2 * d) (by omega)).symm.trans (hlast (2 * d) rfl)
      | succ j ih =>
        intro h
        rw [← hrec _ (by omega), show 2 * (d - (j + 1)) + 2 = 2 * (d - j) by omega]
        exact ih (by omega)
    intro i hi
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · simpa [show d - (d - j) = j by omega] using heven (d - j) (by omega)
    · exact hodd j hi
  -- so every band is passed evenly
  have hxb : x b = 0 := by
    have hb' : (b : ℕ) < 2 * n := b.isLt
    rcases Nat.even_or_odd' (b : ℕ) with ⟨k, hk | hk⟩
    · rcases k with - | k
      · simpa [a, hk] using ha 0 (Nat.zero_le n)
      · rw [hk, show 2 * (k + 1) = 2 * k + 2 by ring, ← hzero k (by omega)]
        simpa [a, Nat.mul_succ] using ha (k + 1) (by omega)
    · rw [hk]
      simpa [a, Nat.mul_succ] using ha (k + 1) (by omega)
  refine absurd hb (Nat.not_odd_iff_even.2 ((ZMod.natCast_eq_zero_iff_even).1 ?_))
  simpa [x, dif_pos b.isLt] using hxb

end Skein.ChainGraph.Plumbing

end Canon
