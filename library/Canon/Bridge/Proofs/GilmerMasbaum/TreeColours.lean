/-
Coloured binary trees are as many as coloured paths.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalPaths

/-!
# Colourings of the trees of a bracketing

At level `k` the truncated Clebsch–Gordan rule is associative, so for given colours of the leaves
the admissible colourings of every bracketing with a given colour at the root are as many as the
paths of the leaves from `0` to that colour: binary trees may replace combs.

## Main definitions

* `Canon.Bracketing`, `Canon.ColourTree`: bracketings and their colourings.
* `Canon.Bracketing.colourings`: the admissible colourings with given leaves and root.

## Main results

* `Canon.Bracketing.mem_colourings`
* `Canon.TL.sum_truncatedCG_assoc`
* `Canon.Bracketing.card_colourings`
-/

noncomputable section

open Finset
open Canon.TL (truncatedCG colourPaths)

namespace Canon

/-- A bracketing of a row: binary trees with the row as their leaves. -/
inductive Bracketing where
  | leaf
  | node (l r : Bracketing)
  deriving DecidableEq

/-- A bracketing with a colour on every leaf and at every vertex. -/
inductive ColourTree where
  | leaf (s : ℕ)
  | node (c : ℕ) (l r : ColourTree)
  deriving DecidableEq

/-- The number of leaves. -/
def Bracketing.size : Bracketing → ℕ
  | .leaf => 1
  | .node l r => l.size + r.size

namespace ColourTree

/-- The colour at the root. -/
def root : ColourTree → ℕ
  | .leaf s => s
  | .node c _ _ => c

/-- The bracketing under the colours. -/
def shape : ColourTree → Bracketing
  | .leaf _ => .leaf
  | .node _ l r => .node l.shape r.shape

/-- The colours of the leaves from the left, continued by zeros. -/
def leafColour : ColourTree → ℕ → ℕ
  | .leaf s, t => if t = 0 then s else 0
  | .node _ l r, t =>
    if t < l.shape.size then l.leafColour t else r.leafColour (t - l.shape.size)

/-- Every vertex is admissible at level `k`, and so is every colour. -/
def IsAdmissible (k : ℕ) : ColourTree → Prop
  | .leaf s => s ≤ k
  | .node c l r => truncatedCG k l.root r.root c = 1 ∧ l.IsAdmissible k ∧ r.IsAdmissible k

theorem IsAdmissible.root_le {k : ℕ} : ∀ {T : ColourTree}, T.IsAdmissible k → T.root ≤ k
  | .leaf _, h => h
  | .node c l r, h => by
    have := h.1
    rw [truncatedCG] at this
    split_ifs at this with h'
    show c ≤ k
    omega

end ColourTree

namespace TL

variable {k : ℕ}

/-- A truncated Clebsch–Gordan coefficient is `1` for the triples which satisfy the triangle
inequalities and whose sum is even and at most `2 k`. -/
theorem truncatedCG_eq_one_iff {a b c : ℕ} :
    truncatedCG k a b c = 1 ↔
      a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k ∧ (a + b + c) % 2 = 0 := by
  rw [truncatedCG, ite_eq_left_iff]
  simp

/-- A common colour of `d, a` and of `b, c`, moved by the least of them to one of `b, a` and
of `d, c`. -/
private theorem translate_bounds {d a b c e u v : ℕ}
    (hu : d ≤ u + a ∧ a ≤ u + d ∧ c ≤ u + b ∧ b ≤ u + c)
    (hu' : u + a = d ∨ u + d = a ∨ u + b = c ∨ u + c = b)
    (hv : b ≤ v + a ∧ a ≤ v + b ∧ c ≤ v + d ∧ d ≤ v + c)
    (hv' : v + a = b ∨ v + b = a ∨ v + d = c ∨ v + c = d)
    (h₁ : d ≤ a + e ∧ a ≤ d + e ∧ e ≤ d + a ∧ d + a + e ≤ 2 * k ∧ (d + a + e) % 2 = 0)
    (h₂ : e ≤ b + c ∧ b ≤ e + c ∧ c ≤ e + b ∧ e + b + c ≤ 2 * k ∧ (e + b + c) % 2 = 0) :
    u ≤ e ∧ e + v - u ≤ k ∧ ∀ f, f = e + v - u →
      (a ≤ b + f ∧ b ≤ a + f ∧ f ≤ a + b ∧ a + b + f ≤ 2 * k ∧ (a + b + f) % 2 = 0) ∧
      (d ≤ f + c ∧ f ≤ d + c ∧ c ≤ d + f ∧ d + f + c ≤ 2 * k ∧ (d + f + c) % 2 = 0) := by
  obtain ⟨u1, u2, u3, u4⟩ := hu
  obtain ⟨v1, v2, v3, v4⟩ := hv
  obtain ⟨p1, p2, p3, p4, p5⟩ := h₁
  obtain ⟨q1, q2, q3, q4, q5⟩ := h₂
  have hue : u ≤ e := by
    rcases hu' with h | h | h | h
    · clear * - h p1; omega
    · clear * - h p2; omega
    · clear * - h q3; omega
    · clear * - h q2; omega
  -- the upper bounds, by the position of the lower bound `v`
  obtain ⟨f, hf⟩ : ∃ f, f = e + v - u := ⟨_, rfl⟩
  have hfu : f + u = e + v := by clear * - hf hue; omega
  have hu2 : (u + d + a) % 2 = 0 := by
    rcases hu' with h | h | h | h
    · clear * - h; omega
    · clear * - h; omega
    · clear * - h p5 q5; omega
    · clear * - h p5 q5; omega
  have hv2 : (v + a + b) % 2 = 0 := by
    rcases hv' with h | h | h | h
    · clear * - h; omega
    · clear * - h; omega
    · clear * - h p5 q5; omega
    · clear * - h p5 q5; omega
  have f1 : f ≤ a + b := by
    rcases hv' with h | h | h | h
    · clear * - h hfu p3 u1; omega
    · clear * - h hfu q1 u3; omega
    · clear * - h hfu p3 u3; omega
    · clear * - h hfu q1 u1; omega
  have f2 : f ≤ d + c := by
    rcases hv' with h | h | h | h
    · clear * - h hfu p3 u4; omega
    · clear * - h hfu q1 u2; omega
    · clear * - h hfu p3 u2; omega
    · clear * - h hfu q1 u4; omega
  have f3 : a + b + f ≤ 2 * k := by
    rcases hv' with h | h | h | h
    · clear * - h hfu q4 u4; omega
    · clear * - h hfu p4 u2; omega
    · clear * - h hfu q4 u2; omega
    · clear * - h hfu p4 u4; omega
  have f4 : d + f + c ≤ 2 * k := by
    rcases hv' with h | h | h | h
    · clear * - h hfu q4 u1; omega
    · clear * - h hfu p4 u3; omega
    · clear * - h hfu q4 u3; omega
    · clear * - h hfu p4 u1; omega
  subst hf
  have hve : v ≤ e + v - u := by clear * - hue; omega
  refine ⟨hue, by clear * - f1 f3; omega, ?_⟩
  rintro f rfl
  refine ⟨⟨?_, ?_, f1, f3, by clear * - hfu p5 hu2 hv2; omega⟩, ?_, f2, ?_, f4,
    by clear * - hfu p5 q5 hu2 hv2; omega⟩
  · clear * - hve v2; omega
  · clear * - hve v1; omega
  · clear * - hve v4; omega
  · clear * - hve v3; omega

/-- The truncated Clebsch–Gordan rule is associative. -/
theorem sum_truncatedCG_assoc {d a b c : ℕ} :
    ∑ e ∈ range (k + 1), truncatedCG k d a e * truncatedCG k e b c =
      ∑ s ∈ range (k + 1), truncatedCG k a b s * truncatedCG k d s c := by
  simp only [truncatedCG, ite_zero_mul_ite_zero, one_mul, sum_boole, Nat.cast_id]
  -- two intervals of the same parity and length: translate by the difference of their bottoms
  obtain ⟨u, hu, hu'⟩ : ∃ u, (d ≤ u + a ∧ a ≤ u + d ∧ c ≤ u + b ∧ b ≤ u + c) ∧
      (u + a = d ∨ u + d = a ∨ u + b = c ∨ u + c = b) :=
    ⟨max (max (d - a) (a - d)) (max (c - b) (b - c)), ⟨by omega, by omega, by omega, by omega⟩,
      by omega⟩
  obtain ⟨v, hv, hv'⟩ : ∃ v, (b ≤ v + a ∧ a ≤ v + b ∧ c ≤ v + d ∧ d ≤ v + c) ∧
      (v + a = b ∨ v + b = a ∨ v + d = c ∨ v + c = d) :=
    ⟨max (max (a - b) (b - a)) (max (d - c) (c - d)), ⟨by omega, by omega, by omega, by omega⟩,
      by omega⟩
  have hL : ∀ e, _ → _ → _ := fun e => translate_bounds (k := k) (e := e) hu hu' hv hv'
  have hR : ∀ s, _ → _ → _ := fun s => translate_bounds (k := k) (e := s) hv hv' hu hu'
  clear hu hu' hv hv'
  refine card_bij' (fun e _ => e + v - u) (fun s _ => s + u - v) ?_ ?_ ?_ ?_ <;> intro e h <;>
    simp only [mem_filter, mem_range] at h ⊢
  · obtain ⟨-, h'', h'⟩ := hL e (by clear * - h; omega) (by clear * - h; omega)
    obtain ⟨h₁, h₂⟩ := h' _ rfl
    exact ⟨Nat.lt_succ_of_le h'', by clear * - h₁; omega, by clear * - h₂; omega⟩
  · obtain ⟨-, h'', h'⟩ := hR e (by clear * - h; omega) (by clear * - h; omega)
    obtain ⟨h₁, h₂⟩ := h' _ rfl
    exact ⟨Nat.lt_succ_of_le h'', by clear * - h₁; omega, by clear * - h₂; omega⟩
  · have := (hL e (by clear * - h; omega) (by clear * - h; omega)).1
    clear * - this
    omega
  · have := (hR e (by clear * - h; omega) (by clear * - h; omega)).1
    clear * - this
    omega

/-- The number of ways from the colour `d` to the colour `c` through bundles of colours `b`. -/
def pathCount (k : ℕ) (b : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, d, c => if d = c then 1 else 0
  | N + 1, d, c => ∑ e ∈ range (k + 1), pathCount k b N d e * truncatedCG k e (b N) c

theorem pathCount_congr {b b' : ℕ → ℕ} : ∀ {N : ℕ}, (∀ t < N, b t = b' t) → ∀ d c : ℕ,
    pathCount k b N d c = pathCount k b' N d c
  | 0, _, _, _ => rfl
  | N + 1, h, d, c => sum_congr rfl fun e _ => by
      rw [pathCount_congr (fun t ht => h t (by omega)) d e, h N (by omega)]

theorem pathCount_zero_eq_card : ∀ {N : ℕ} (b : ℕ → ℕ) {c : ℕ}, c ≤ k →
    pathCount k b N 0 c = (colourPaths k (fun t : Fin N => b t) c).card
  | 0, b, c, _ => by rw [card_colourPaths_zero, pathCount]; simp only [eq_comm]
  | N + 1, b, c, hc => by
    rw [pathCount, card_colourPaths_succ _ hc, sum_range]
    exact sum_congr rfl fun e _ => by
      rw [pathCount_zero_eq_card b (Nat.le_of_lt_succ e.isLt)]
      rfl

theorem pathCount_add (b : ℕ → ℕ) {d : ℕ} (N : ℕ) : ∀ (M : ℕ) {c : ℕ}, c ≤ k →
    pathCount k b (N + M) d c =
      ∑ f ∈ range (k + 1), pathCount k b N d f * pathCount k (fun t => b (N + t)) M f c
  | 0, c, hc => by
    simp [pathCount, mul_ite, Nat.lt_succ_of_le hc]
  | M + 1, c, hc => by
    rw [← Nat.add_assoc, pathCount]
    calc _ = ∑ e ∈ range (k + 1), ∑ f ∈ range (k + 1), pathCount k b N d f *
          (pathCount k (fun t => b (N + t)) M f e * truncatedCG k e (b (N + M)) c) :=
        sum_congr rfl fun e he => by
          rw [pathCount_add b N M (Nat.le_of_lt_succ (mem_range.1 he)), sum_mul]
          exact sum_congr rfl fun f _ => mul_assoc _ _ _
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun f _ => (mul_sum _ _ _).symm

end TL

namespace Bracketing

/-- The admissible colourings with given colours of the leaves and of the root. -/
def colourings (k : ℕ) : Bracketing → (ℕ → ℕ) → ℕ → Finset ColourTree
  | .leaf, s, c => if c = s 0 ∧ c ≤ k then {.leaf c} else ∅
  | .node l r, s, c =>
    ((range (k + 1) ×ˢ range (k + 1)).filter fun de => truncatedCG k de.1 de.2 c = 1).biUnion
      fun de => (l.colourings k s de.1 ×ˢ r.colourings k (fun t => s (l.size + t)) de.2).image
        fun LR => .node c LR.1 LR.2

theorem mem_colourings {k : ℕ} : ∀ {τ : Bracketing} {s : ℕ → ℕ} {c : ℕ} {T : ColourTree},
    T ∈ τ.colourings k s c ↔ T.shape = τ ∧ T.root = c ∧ T.IsAdmissible k ∧
      ∀ t < τ.size, T.leafColour t = s t
  | .leaf, s, c, T => by
    cases T with
    | node c' l r => rw [colourings]; split_ifs <;> simp [ColourTree.shape]
    | leaf c' =>
      rw [colourings]
      simp only [ColourTree.shape, ColourTree.root, ColourTree.IsAdmissible, size, true_and]
      constructor
      · intro h
        split_ifs at h with h'
        · obtain rfl : c' = c := by simpa using h
          exact ⟨rfl, h'.2, fun t ht => by simp [ColourTree.leafColour, h'.1,
            show t = 0 by omega]⟩
        · simp at h
      · rintro ⟨rfl, hk, ht⟩
        have := ht 0 one_pos
        simp only [ColourTree.leafColour] at this
        simp [← this, hk]
  | .node l r, s, c, T => by
    cases T with
    | leaf c' => simp [colourings, ColourTree.shape]
    | node c' L R =>
      simp only [colourings, mem_biUnion, mem_filter, mem_product, mem_range, mem_image,
        Prod.exists, ColourTree.shape, ColourTree.root, ColourTree.IsAdmissible, size,
        ColourTree.node.injEq, Bracketing.node.injEq, mem_colourings (τ := l),
        mem_colourings (τ := r)]
      constructor
      · rintro ⟨d, e, ⟨-, hde⟩, L', R', ⟨⟨hl, rfl, hLa, hLs⟩, hr, rfl, hRa, hRs⟩, rfl, rfl, rfl⟩
        refine ⟨⟨hl, hr⟩, rfl, ⟨hde, hLa, hRa⟩, fun t ht => ?_⟩
        rw [ColourTree.leafColour, hl]
        split_ifs with h
        · exact hLs t h
        · rw [hRs (t - l.size) (by omega)]
          congr 1
          omega
      · rintro ⟨⟨hl, hr⟩, rfl, ⟨hde, hLa, hRa⟩, hs⟩
        refine ⟨L.root, R.root, ⟨⟨Nat.lt_succ_of_le hLa.root_le, Nat.lt_succ_of_le hRa.root_le⟩,
          hde⟩, L, R, ⟨⟨hl, rfl, hLa, fun t ht => ?_⟩, hr, rfl, hRa, fun t ht => ?_⟩,
          rfl, rfl, rfl⟩
        · have := hs t (by omega)
          rwa [ColourTree.leafColour, hl, if_pos ht] at this
        · have := hs (l.size + t) (by omega)
          rwa [ColourTree.leafColour, hl, if_neg (by omega), Nat.add_sub_cancel_left] at this

theorem card_colourings_node {k : ℕ} (l r : Bracketing) (s : ℕ → ℕ) (c : ℕ) :
    ((Bracketing.node l r).colourings k s c).card =
      ∑ d ∈ range (k + 1), ∑ e ∈ range (k + 1), (l.colourings k s d).card *
        (r.colourings k (fun t => s (l.size + t)) e).card * truncatedCG k d e c := by
  rw [colourings, card_biUnion, sum_filter, sum_product]
  · refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    rw [card_image_of_injective _ fun x y h => Prod.ext (ColourTree.node.inj h).2.1
      (ColourTree.node.inj h).2.2, card_product]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (TL.truncatedCG_le_one k d e c) with h | h <;>
      simp [h]
  · intro x _ y _ hxy
    simp only [disjoint_left, mem_image, mem_product, not_exists, not_and]
    rintro _ ⟨⟨L, R⟩, ⟨hL, hR⟩, rfl⟩ ⟨L', R'⟩ ⟨hL', hR'⟩ h
    obtain ⟨-, rfl, rfl⟩ := ColourTree.node.inj h
    exact hxy (Prod.ext ((mem_colourings.1 hL).2.1.symm.trans (mem_colourings.1 hL').2.1)
      ((mem_colourings.1 hR).2.1.symm.trans (mem_colourings.1 hR').2.1))

/-- Joined to a colour, the colourings of a bracketing count the paths of its leaves. -/
theorem sum_card_colourings_mul {k : ℕ} : ∀ (τ : Bracketing) (s : ℕ → ℕ) {d c : ℕ}, d ≤ k →
    c ≤ k → ∑ e ∈ range (k + 1), (τ.colourings k s e).card * truncatedCG k d e c =
      TL.pathCount k s τ.size d c
  | .leaf, s, d, c, hd, hc => by
    have hl : ∀ e ∈ range (k + 1),
        (Bracketing.leaf.colourings k s e).card = if e = s 0 then 1 else 0 := fun e he => by
      rw [colourings]
      by_cases h : e = s 0
      · rw [if_pos h, if_pos ⟨h, Nat.le_of_lt_succ (mem_range.1 he)⟩, card_singleton]
      · rw [if_neg h, if_neg fun h' => h h'.1, card_empty]
    rw [sum_congr rfl fun e he => by rw [hl e he]]
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, size, TL.pathCount,
      eq_comm (a := d), Nat.lt_succ_of_le hd, if_true]
    split_ifs with h
    · rfl
    · rw [truncatedCG, if_neg (by omega)]
  | .node l r, s, d, c, hd, hc => by
    rw [size, TL.pathCount_add s l.size r.size hc]
    simp only [card_colourings_node, sum_mul]
    calc _ = ∑ x ∈ range (k + 1), ∑ y ∈ range (k + 1), (l.colourings k s x).card *
          (r.colourings k (fun t => s (l.size + t)) y).card *
            ∑ e ∈ range (k + 1), truncatedCG k x y e * truncatedCG k d e c := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun y _ => sum_congr rfl fun e _ => by ring
      _ = ∑ x ∈ range (k + 1), ∑ y ∈ range (k + 1), (l.colourings k s x).card *
          (r.colourings k (fun t => s (l.size + t)) y).card *
            ∑ f ∈ range (k + 1), truncatedCG k d x f * truncatedCG k f y c :=
          sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
            rw [TL.sum_truncatedCG_assoc]
      _ = ∑ f ∈ range (k + 1), (∑ x ∈ range (k + 1), (l.colourings k s x).card *
          truncatedCG k d x f) * ∑ y ∈ range (k + 1),
            (r.colourings k (fun t => s (l.size + t)) y).card * truncatedCG k f y c := by
          simp only [mul_sum, sum_mul]
          rw [sum_comm]
          refine (sum_congr rfl fun y _ => sum_comm).trans (sum_comm.trans ?_)
          exact sum_congr rfl fun f _ => sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
      _ = _ := sum_congr rfl fun f hf => by
          rw [sum_card_colourings_mul l s hd (Nat.le_of_lt_succ (mem_range.1 hf)),
            sum_card_colourings_mul r _ (Nat.le_of_lt_succ (mem_range.1 hf)) hc]

/-- The colourings of a bracketing with a given root are as many as the paths to it. -/
theorem card_colourings {k : ℕ} (τ : Bracketing) (s : ℕ → ℕ) {c : ℕ} (hc : c ≤ k) :
    (τ.colourings k s c).card = (colourPaths k (fun t : Fin τ.size => s t) c).card := by
  rw [← TL.pathCount_zero_eq_card s hc, ← sum_card_colourings_mul τ s k.zero_le hc,
    sum_eq_single c]
  · rw [truncatedCG, if_pos (by omega), mul_one]
  · intro e _ he
    rw [truncatedCG, if_neg (by omega), mul_zero]
  · exact fun h => absurd (mem_range.2 (Nat.lt_succ_of_le hc)) h

end Bracketing

end Canon

end
