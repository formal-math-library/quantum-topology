/-
Polygonal strings whose vertices are nearly in general position.
-/
import Canon.Lemmas.Checks.LinkHomotopyMoves.VertexMove
import Canon.Lemmas.Checks.StringLinkMoves.Motion

/-!
# Polygonal strings in general position

The vertices of polygonal strings, except the ends, are in general position, and one of them moves
along a straight line to a good new place.  Then the strings are disjoint and without double points
at all times except finitely many, when one string crosses itself once.

## Main definitions and results

* `Checks.StringLinkMoves.vertices`, `Checks.StringLinkMoves.AreTall`
* `Checks.StringLinkMoves.AreTall.embedded_or_passing`
-/

open Set Filter AffineMap DiscStringLink LinkHomotopy Checks.LinkHomotopyMoves
open scoped Topology

namespace Checks.StringLinkMoves

variable {n M : ℕ}

/-- The vertices of lines from `a i` to `b i` through the points `u (i, 1), …, u (i, M - 1)`. -/
def vertices {E : Type*} (a b : Fin n → E) (M : ℕ) (u : Fin n × ZMod M → E) (i : Fin n) (k : ℕ) :
    E :=
  if k = 0 then a i else if k = M then b i else u (i, k)

/-- A vertex that is not an end. -/
theorem vertices_of_mem {E : Type*} (a b : Fin n → E) (u : Fin n × ZMod M → E) (i : Fin n) {k : ℕ}
    (h0 : 0 < k) (h1 : k < M) : vertices a b M u i k = u (i, k) := by
  rw [vertices, if_neg h0.ne', if_neg h1.ne]

/-- When the points move, so do the lines. -/
theorem moved_vertices (a b : Fin n → ℂ × ℝ) (u z : Fin n × ZMod M → ℂ × ℝ) (t : ℝ) :
    moved (vertices a b M u) (vertices 0 0 M z) t = vertices a b M fun x => u x + t • z x := by
  funext i k
  simp only [moved, vertices]
  split_ifs <;> simp

/-- Every time lies on an edge. -/
theorem exists_edge {s : ℝ} (hM : 0 < M) (hs : s ∈ Icc (0 : ℝ) M) :
    ∃ (k : ℕ) (r : ℝ), k < M ∧ 0 ≤ r ∧ r ≤ 1 ∧ (r = 1 → k + 1 = M) ∧ s = k + r := by
  rcases hs.2.eq_or_lt with rfl | h
  · exact ⟨M - 1, 1, by omega, zero_le_one, le_rfl, fun _ => by omega, by
      rw [Nat.cast_sub hM]
      simp⟩
  · have h1 := Nat.lt_floor_add_one s
    have h2 := Nat.floor_le hs.1
    exact ⟨⌊s⌋₊, s - ⌊s⌋₊, (Nat.floor_lt hs.1).2 h, by linarith, by linarith, fun h => by linarith,
      by ring⟩

/-- If a polygonal line has no double points near its vertices, then no edge turns back on the
previous one. -/
theorem turn_ne_zero {w D : Fin n → ℕ → ℂ × ℝ} (h : AreEmbedded M w ∨ HasPassing M w D) (i : Fin n)
    {k : ℕ} (hk : k + 2 ≤ M) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    lineMap (w i (k + 1) - w i k) (w i (k + 2) - w i (k + 1)) r ≠ 0 := fun h0 => by
  obtain ⟨ρ, hρ, hρ1, hinj⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ ∀ u ∈ Icc (0 : ℝ) M, ∀ u' ∈ Icc (0 : ℝ) M,
      |u - u'| ≤ ρ → bend 0 M (w i) u = bend 0 M (w i) u' → u = u' := by
    rcases h with h | ⟨j, l, l', x, x', v, hp, h⟩
    · exact ⟨1, one_pos, le_rfl, fun u hu u' hu' _ e => (h i i u hu u' hu' e).2⟩
    · have hpos : 0 < |(l : ℝ) + x - (l' + x')| := abs_pos.2 (sub_ne_zero.2 hp.ne)
      refine ⟨min 1 (|(l : ℝ) + x - (l' + x')| / 2), by positivity, min_le_left _ _,
        fun u hu u' hu' hd e => ?_⟩
      have hd := hd.trans (min_le_right _ _)
      rcases h i i u hu u' hu' e with h | ⟨-, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h.2
      · linarith
      · rw [abs_sub_comm] at hd
        linarith
  have hk' : (k : ℝ) + 2 ≤ M := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have g1 : 0 ≤ ρ * (1 - r) := mul_nonneg hρ.le (sub_nonneg.2 hr.2)
  have g2 : 0 ≤ ρ * r := mul_nonneg hρ.le hr.1
  have g3 : ρ * (1 - r) + ρ * r = ρ := by ring
  have := hinj (k + 1 - ρ * (1 - r)) ⟨by linarith, by linarith⟩ (k + 1 + ρ * r)
    ⟨by linarith, by linarith⟩ (by rw [abs_le]; constructor <;> linarith) (by
      rw [bend_eq_corner le_rfl (by norm_num) hk (Or.inr (by linarith)) (Or.inr (by linarith)),
        bend_eq_corner le_rfl (by norm_num) hk (Or.inr (by linarith)) (Or.inr (by linarith)),
        corner, corner, soft_of_le le_rfl (by linarith), soft_of_ge le_rfl (by linarith)]
      refine sub_eq_zero.1 (Eq.trans ?_ ((congrArg (fun z => -ρ • z) h0).trans (smul_zero _)))
      rw [lineMap_apply_module]
      module)
  linarith

/-- The points `u` are the vertices of disjoint strings over the points `q`, the first vertex of
each string lies lower than the later ones, and the last one lies higher than the earlier ones. -/
structure AreTall (q : Fin n → ℂ) (u : Fin n × ZMod M → ℂ × ℝ) : Prop where
  inner : ∀ (i : Fin n) (k : ℕ), 0 < k → k < M → u (i, k) ∈ innerCylinder
  low : ∀ (i : Fin n) (k : ℕ), 1 < k → k < M → (u (i, 1)).2 < (u (i, k)).2
  high : ∀ (i : Fin n) (k : ℕ), 0 < k → k + 1 < M → (u (i, k)).2 < (u (i, (M - 1 : ℕ))).2
  disjoint : ∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) M, ∀ s' ∈ Icc (0 : ℝ) M,
    bend 0 M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M u i) s ≠
      bend 0 M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M u j) s'

namespace AreTall

variable {q : Fin n → ℂ} {u : Fin n × ZMod M → ℂ × ℝ} {x : Fin n × ZMod M}

/-- **How a string meets itself.**  Two times at which a string is at the same point are equal, or
they belong to crossing edges between inner vertices. -/
theorem eq_or_edgesCross (h : AreTall q u) (hu : IsNearlyGeneral u x) (hM : 5 ≤ M) (i : Fin n)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) M) (hs' : s' ∈ Icc (0 : ℝ) M)
    (he : bend 0 M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M u i) s =
      bend 0 M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M u i) s') :
    s = s' ∨ ∃ (k l : ℕ) (r r' : ℝ), (0 < k ∧ k + 1 < M) ∧ (0 < l ∧ l + 1 < M) ∧ s = k + r ∧
      s' = l + r' ∧ EdgesCross u (i, (k : ZMod M)) (i, (l : ZMod M)) r r' ∧
        ((x = (i, (k : ZMod M)) ∨ x = next (i, (k : ZMod M))) ∨
          (x = (i, (l : ZMod M)) ∨ x = next (i, (l : ZMod M)))) := by
  obtain ⟨k, r, hk, h0, h1, hr, rfl⟩ := exists_edge (by omega) hs
  obtain ⟨l, r', hl, h0', h1', hr', rfl⟩ := exists_edge (by omega) hs'
  set w := vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M u i with hw
  have hin : ∀ m : ℕ, 0 < m → m < M → w m = u (i, m) := fun m => vertices_of_mem _ _ u i
  rw [bend_edge le_rfl (by norm_num) (by omega) hk (Or.inr h0) (Or.inr (by linarith)),
    bend_edge le_rfl (by norm_num) (by omega) hl (Or.inr h0') (Or.inr (by linarith))] at he
  -- the heights of the vertices
  have w0 : (w 0).2 = 0 := rfl
  have wM : (w M).2 = 1 := by
    rw [hw, vertices, if_neg (by omega), if_pos rfl]
  have w1 : (w 1).2 ∈ Ioo (0 : ℝ) 1 := by
    rw [hin 1 one_pos (by omega)]
    exact (h.inner i 1 one_pos (by omega)).2
  have w2 : (w (M - 1)).2 ∈ Ioo (0 : ℝ) 1 := by
    rw [hin (M - 1) (by omega) (by omega)]
    exact (h.inner i (M - 1) (by omega) (by omega)).2
  have hlow : ∀ m, 0 < m → m ≤ M → (w 1).2 ≤ (w m).2 := fun m hm hm' => by
    rcases hm'.eq_or_lt with rfl | hm'
    · rw [wM]
      exact w1.2.le
    rcases (Nat.succ_le_of_lt hm).eq_or_lt with rfl | hm1
    · rfl
    · rw [hin 1 one_pos (by omega), hin m hm hm', Nat.cast_one]
      exact (h.low i m hm1 hm').le
  have hhigh : ∀ m, m + 1 < M → (w m).2 < (w (M - 1)).2 := fun m hm => by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [w0]
      exact w2.1
    · rw [hin m hm0 (by omega), hin (M - 1) (by omega) (by omega)]
      exact h.high i m hm0 hm
  have hheight : ∀ (a b : ℂ × ℝ) (r : ℝ), (lineMap a b r).2 = (1 - r) * a.2 + r * b.2 :=
    fun a b r => by
      rw [lineMap_apply_module]
      rfl
  have he2 := congrArg (fun z => z.2) he
  simp only [hheight] at he2
  -- the first edge
  have hfirst : ∀ (l : ℕ) (r r' : ℝ), 0 < l → l < M → 0 ≤ r → r < 1 → 0 ≤ r' → r' ≤ 1 →
      (1 - r) * (w 0).2 + r * (w 1).2 < (1 - r') * (w l).2 + r' * (w (l + 1)).2 := by
    intro l r r' hl hl' h0 h1 h0' h1'
    have g1 := mul_le_mul_of_nonneg_left (hlow l hl hl'.le) (sub_nonneg.2 h1')
    have g2 := mul_le_mul_of_nonneg_left (hlow (l + 1) (by omega) (by omega)) h0'
    have g3 := mul_lt_mul_of_pos_right h1 w1.1
    rw [w0]
    linarith
  -- the last edge
  have hlast : ∀ (l : ℕ) (r r' : ℝ), l + 1 < M → 0 ≤ r → 0 ≤ r' → r' < 1 →
      (1 - r') * (w l).2 + r' * (w (l + 1)).2 < (1 - r) * (w (M - 1)).2 + r * (w M).2 ∨ 1 < r := by
    intro l r r' hl h0 h0' h1'
    by_cases hr : r ≤ 1
    · left
      have g1 := mul_lt_mul_of_pos_left (hhigh l hl) (sub_pos.2 h1')
      have g2 : (w (l + 1)).2 ≤ (w (M - 1)).2 := by
        by_cases hl2 : l + 1 + 1 < M
        · exact (hhigh (l + 1) hl2).le
        · rw [show M - 1 = l + 1 by omega]
      have g3 := mul_le_mul_of_nonneg_left g2 h0'
      have g4 := mul_le_mul_of_nonneg_left w2.2.le h0
      rw [wM]
      linarith
    · exact Or.inr (not_le.1 hr)
  have hsame : ∀ (a b : ℂ × ℝ) (r r' : ℝ), a.2 < b.2 →
      (1 - r) * a.2 + r * b.2 = (1 - r') * a.2 + r' * b.2 → r = r' := fun a b r r' hab e => by
    have : (r - r') * (b.2 - a.2) = 0 := by linear_combination e
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_pos.2 hab).ne')
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h1 : r < 1 := lt_of_le_of_ne h1 fun e => by
      have := hr e
      omega
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · left
      rw [hsame (w 0) (w 1) r r' (by rw [w0]; exact w1.1) he2]
    · exact absurd he2 (hfirst l r r' hl0 hl h0 h1 h0' h1').ne
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · have h1' : r' < 1 := lt_of_le_of_ne h1' fun e => by
      have := hr' e
      omega
    exact absurd he2.symm (hfirst k r' r hk0 hk h0' h1' h0 h1).ne
  by_cases hkM : k + 1 = M
  · have e1 : k = M - 1 := by omega
    rw [hkM, e1] at he2
    by_cases hlM : l + 1 = M
    · have e2 : l = M - 1 := by omega
      rw [hlM, e2] at he2
      left
      rw [hsame (w (M - 1)) (w M) r r' (by rw [wM]; exact w2.2) he2, e1, e2]
    · have h1' : r' < 1 := lt_of_le_of_ne h1' fun e => hlM (hr' e)
      exact absurd he2.symm ((hlast l r r' (by omega) h0 h0' h1').resolve_right (not_lt.2 h1)).ne
  have h1 : r < 1 := lt_of_le_of_ne h1 fun e => hkM (hr e)
  by_cases hlM : l + 1 = M
  · have e2 : l = M - 1 := by omega
    rw [hlM, e2] at he2
    exact absurd he2 ((hlast k r' r (by omega) h0' h0 h1).resolve_right (not_lt.2 h1')).ne
  have h1' : r' < 1 := lt_of_le_of_ne h1' fun e => hlM (hr' e)
  -- both edges are between inner vertices
  have hnext : ∀ m : ℕ, m + 1 < M → w (m + 1) = u (next (i, (m : ZMod M))) := fun m hm => by
    rw [hin (m + 1) (by omega) hm, next, Nat.cast_succ]
  rw [hin k hk0 hk, hin l hl0 hl, hnext k (by omega), hnext l (by omega)] at he
  rcases hu.meet_cases hM h0 h1 h0' h1' he with ⟨e, rfl⟩ | ⟨hc, hx⟩
  · left
    have e1 := (ZMod.natCast_eq_natCast_iff' k l M).1 (Prod.mk.inj e).2
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at e1
    rw [e1]
  · exact Or.inr ⟨k, l, r, r', ⟨hk0, by omega⟩, ⟨hl0, by omega⟩, rfl, rfl, hc, hx⟩

/-- Strings whose inner vertices are in general position have no double points. -/
theorem areEmbedded (h : AreTall q u) (hu : InGeneralPosition u) (hM : 5 ≤ M) :
    AreEmbedded M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M u) := by
  intro i j s hs s' hs' he
  by_cases hij : i = j
  · subst hij
    have hx : IsNearlyGeneral u (i, 0) :=
      ⟨fun a b c d _ _ _ _ => hu a b c d, fun a b c _ _ _ ha hb hc _ _ _ hab hac hbc _ _ _ h0 =>
        absurd h0 (hu a b c _ hab hac ha hbc hb hc)⟩
    rcases h.eq_or_edgesCross hx hM i hs hs' he with h1 | ⟨k, l, r, r', -, -, -, -, hc, -⟩
    · exact ⟨rfl, h1⟩
    · exact absurd hc.vol_eq_zero.1 (hu _ _ _ _ hc.next_ne hc.next_ne_next
        (next_ne hM _).1.symm (next_ne hM _).1 hc.ne.symm hc.ne_next.symm)
  · exact absurd he (h.disjoint i j hij s hs s' hs')

/-- **Strings with a moving vertex.**  If the inner vertices are in general position except for `x`,
then the strings have no double points, or one string crosses itself once and the strands pass each
other when `x` moves out of its plane. -/
theorem embedded_or_passing (h : AreTall q u) (hu : IsNearlyGeneral u x) (hM : 5 ≤ M) {v : ℂ × ℝ}
    (hv : ∀ a b c, a ≠ x → b ≠ x → c ≠ x → a ≠ b → a ≠ c → b ≠ c →
      vol (u a) (u b) (u c) (u x) = 0 → vol (u a) (u b) (u c) (u x + v) ≠ 0) :
    AreEmbedded M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M u) ∨
      HasPassing M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M u)
        (vertices 0 0 M (Pi.single x v)) := by
  have hcast : ∀ {k l : ℕ}, k < M → l < M → (k : ZMod M) = l → k = l := fun {k l} hk hl e => by
    have := (ZMod.natCast_eq_natCast_iff' k l M).1 e
    rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at this
  have hin : ∀ (a b : Fin n → ℂ × ℝ) (z : Fin n × ZMod M → ℂ × ℝ) (i : Fin n) (k : ℕ),
      0 < k → k + 1 < M → vertices a b M z i k = z (i, (k : ZMod M)) ∧
        vertices a b M z i (k + 1) = z (next (i, (k : ZMod M))) := fun a b z i k h0 h1 =>
    ⟨vertices_of_mem a b z i h0 (by omega), by
      rw [vertices_of_mem a b z i (Nat.succ_pos k) h1, next, Nat.cast_succ]⟩
  have key : ∀ {i : Fin n} {k l : ℕ} {r r' : ℝ}, 0 < k ∧ k + 1 < M → 0 < l ∧ l + 1 < M →
      EdgesCross u (i, (k : ZMod M)) (i, (l : ZMod M)) r r' →
      (x = (i, (k : ZMod M)) ∨ x = next (i, (k : ZMod M))) →
      HasPassing M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M u)
        (vertices 0 0 M (Pi.single x v)) := by
    intro i k l r r' hk hl hc hx
    have hli := hu.linearIndependent hM hc hx hv
    have hen := (next_ne hM (i, (k : ZMod M))).1
    refine ⟨i, k, l, r, r', v, ⟨by omega, by omega, ⟨hc.pos, hc.lt_one⟩, ⟨hc.pos', hc.lt_one'⟩, ?_,
      fun y hy => ?_, ?_, ?_⟩, fun j j' s hs s' hs' he => ?_⟩
    · rw [(hin _ _ u i k hk.1 hk.2).1, (hin _ _ u i k hk.1 hk.2).2, (hin _ _ u i l hl.1 hl.2).1,
        (hin _ _ u i l hl.1 hl.2).2]
      exact hc.eq
    · rw [(hin _ _ _ i k hk.1 hk.2).1, (hin _ _ _ i k hk.1 hk.2).2]
      rcases hx with rfl | rfl
      · refine ⟨1 - y, (sub_pos.2 hy.2).ne', ?_⟩
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hen.symm, lineMap_apply_module, smul_zero,
          add_zero]
      · refine ⟨y, hy.1.ne', ?_⟩
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hen, lineMap_apply_module, smul_zero, zero_add]
    · rw [(hin _ _ _ i l hl.1 hl.2).1, (hin _ _ _ i l hl.1 hl.2).2]
      rcases hx with rfl | rfl
      · exact ⟨Pi.single_eq_of_ne hc.ne.symm _, Pi.single_eq_of_ne hc.ne_next.symm _⟩
      · exact ⟨Pi.single_eq_of_ne hc.next_ne.symm _, Pi.single_eq_of_ne hc.next_ne_next.symm _⟩
    · rw [(hin _ _ u i k hk.1 hk.2).1, (hin _ _ u i k hk.1 hk.2).2, (hin _ _ u i l hl.1 hl.2).1,
        (hin _ _ u i l hl.1 hl.2).2]
      exact hli
    · by_cases hj : j = j'
      · subst hj
        rcases h.eq_or_edgesCross hu hM j hs hs' he with
          h1 | ⟨k₁, l₁, r₁, r₁', hk₁, hl₁, rfl, rfl, hc₁, hx₁ | hx₁⟩
        · exact Or.inl ⟨rfl, h1⟩
        · obtain ⟨e1, e2⟩ := hu.edgesCross_unique hM hc hx hc₁ hx₁
          rw [← e1, ← e2] at hc₁
          obtain ⟨rfl, rfl⟩ := hc.param_unique hc₁ hli
          obtain rfl := hcast (by omega) (by omega) (Prod.mk.inj e1).2
          obtain rfl := hcast (by omega) (by omega) (Prod.mk.inj e2).2
          exact Or.inr ⟨(Prod.mk.inj e1).1.symm, (Prod.mk.inj e1).1.symm, Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨e1, e2⟩ := hu.edgesCross_unique hM hc hx hc₁.symm hx₁
          rw [← e1, ← e2] at hc₁
          obtain ⟨rfl, rfl⟩ := hc.param_unique hc₁.symm hli
          obtain rfl := hcast (by omega) (by omega) (Prod.mk.inj e1).2
          obtain rfl := hcast (by omega) (by omega) (Prod.mk.inj e2).2
          exact Or.inr ⟨(Prod.mk.inj e1).1.symm, (Prod.mk.inj e1).1.symm, Or.inr ⟨rfl, rfl⟩⟩
      · exact absurd he (h.disjoint j j' hj s hs s' hs')
  by_cases hE : AreEmbedded M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M u)
  · exact Or.inl hE
  · rw [AreEmbedded] at hE
    push Not at hE
    obtain ⟨i, j, s, hs, s', hs', he, hne⟩ := hE
    by_cases hij : i = j
    · subst hij
      rcases h.eq_or_edgesCross hu hM i hs hs' he with
        h1 | ⟨k, l, r, r', hk, hl, -, -, hc, hx | hx⟩
      · exact absurd h1 (hne rfl)
      · exact Or.inr (key hk hl hc hx)
      · exact Or.inr (key hl hk hc.symm hx)
    · exact absurd he (h.disjoint i j hij s hs s' hs')

end AreTall

/-- **Moving one vertex.**  If a vertex of strings in general position moves straight to a good new
place and the strings stay disjoint, then the string links before and after the move are related. -/
theorem eventually_areRelated_update {q : Fin n → ℂ} (hq : ∀ i, q i ∈ openDisc) (hM : 5 ≤ M)
    {w : Fin n × ZMod M → ℂ × ℝ} (hw : InGeneralPosition w) {x : Fin n × ZMod M} {y : ℂ × ℝ}
    (hy : InGeneralPosition (Function.update w x y))
    (hgood : ∀ t ∈ Icc (0 : ℝ) 1,
      IsNearlyGeneral (Function.update w x ((1 - t) • w x + t • y)) x)
    (htall : ∀ t ∈ Icc (0 : ℝ) 1, AreTall q (Function.update w x ((1 - t) • w x + t • y))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AreRelated q (strings ε M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M w))
        (strings ε M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M
          (Function.update w x y))) := by
  have hpath : ∀ t : ℝ, moved (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M w)
      (vertices 0 0 M (Pi.single x (y - w x))) t =
        vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M
          (Function.update w x ((1 - t) • w x + t • y)) := fun t => by
    rw [moved_vertices]
    congr 1
    funext z
    by_cases hz : z = x
    · subst hz
      rw [Function.update_self, Pi.single_eq_same]
      module
    · rw [Function.update_of_ne hz, Pi.single_eq_of_ne hz, smul_zero, add_zero]
  have hp0 := hpath 0
  have hp1 := hpath 1
  have ht0 := htall 0 (by simp)
  have ht1 := htall 1 (by simp)
  simp only [sub_zero, one_smul, zero_smul, add_zero, Function.update_eq_self] at hp0 ht0
  simp only [sub_self, one_smul, zero_smul, zero_add] at hp1 ht1
  have hmeet : ∀ t ∈ Icc (0 : ℝ) 1,
      AreEmbedded M (moved (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M w)
        (vertices 0 0 M (Pi.single x (y - w x))) t) ∨
      HasPassing M (moved (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M w)
        (vertices 0 0 M (Pi.single x (y - w x))) t) (vertices 0 0 M (Pi.single x (y - w x))) := by
    intro t ht
    rw [hpath]
    refine (htall t ht).embedded_or_passing (hgood t ht) hM ?_
    intro a b c ha hb hc hab hac hbc h0
    rw [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc,
      Function.update_self] at h0 ⊢
    have h2 := hw a b c x hab hac ha hbc hb hc
    have e : (1 - t) • w x + t • y + (y - w x) = (-t) • w x + (t + 1) • y := by module
    rw [vol_combo _ _ _ _ _ (by ring)] at h0
    rw [e, vol_combo _ _ _ _ _ (by ring)]
    intro h3
    exact h2 (by linear_combination (t + 1) * h0 - t * h3)
  have := eventually_areRelated (w := vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M w)
    (D := vertices 0 0 M (Pi.single x (y - w x))) (by omega) hq (fun i => ⟨rfl, by
      rw [vertices, if_neg (by omega), if_pos rfl, Pi.zero_apply]⟩) (fun t ht => ?_) hmeet
    (by rw [hp0]; exact ht0.areEmbedded hw hM) (by rw [hp1]; exact ht1.areEmbedded hy hM)
  · rwa [hp0, hp1] at this
  · refine ⟨fun i => ?_, fun i => ?_, fun i k h0 h1 => ?_,
      fun i k hk r hr => turn_ne_zero (hmeet t ht) i hk hr⟩
    · rw [hpath]
      rfl
    · rw [hpath, vertices, if_neg (by omega), if_pos rfl]
    · rw [hpath, vertices_of_mem _ _ _ i h0 h1]
      exact (htall t ht).inner i k h0 h1

end Checks.StringLinkMoves
