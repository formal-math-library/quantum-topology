/-
Temperley–Lieb diagrams are the pairings which disjoint arcs in the square can draw.
-/
import Canon.TemperleyLieb.Diagram
import Canon.TemperleyLieb.SmoothDiagram
import Canon.Lemmas.Skein.Punctured.Planar
import Canon.Lemmas.TemperleyLieb.Ops
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Temperley–Lieb diagrams drawn by arcs

A Temperley–Lieb diagram is recorded by its pairing of the boundary points, subject to the
condition that no two pairs interlace along the boundary.  Here this condition is compared with a
drawing: a function on the boundary points is the pairing of a diagram exactly when smooth arcs in
the square, pairwise disjoint and without self-intersections, join every boundary point to the
value of the function there.  So `TemperleyLiebB.Diagram` records the embedded 1-manifolds without
circles of `TemperleyLieb.SmoothDiagram`.

That disjoint arcs do not interlace is the theorem that linked paths in the square meet
(`Skein.Punctured.exists_eq_of_linked`).  For the converse two points of one edge are joined by
a parabola near this edge, and two points of different edges by a curve which is vertical near both
edges.

## Main results

* `Checks.DrawnArcs.isDiagram_iff`: the combinatorial condition holds exactly when there is a
  drawing.
* `Checks.DrawnArcs.existsUnique_diagram`: every embedded 1-manifold, with circles or without, has
  the pairing of one diagram.
* `Checks.DrawnArcs.exists_surjective`: the diagrams are a quotient of the isotopy classes of
  embedded 1-manifolds.
-/

open Set Sum
open scoped ContDiff

namespace Checks.DrawnArcs

open TemperleyLiebB TemperleyLieb

variable {m n : ℕ}

/-! ### The boundary points -/

/-- The chosen point of the boundary of the square for a boundary point of a diagram. -/
noncomputable def mark : Fin m ⊕ Fin n → ℝ × ℝ
  | inl i => (((i : ℝ) + 1) / (m + 1), 0)
  | inr j => (((j : ℝ) + 1) / (n + 1), 1)

/-- The parameter of a chosen point on the boundary of the square, run through
counterclockwise. -/
noncomputable def perimParam : Fin m ⊕ Fin n → ℝ
  | inl i => ((i : ℝ) + 1) / (m + 1)
  | inr j => 3 - ((j : ℝ) + 1) / (n + 1)

/-- The chosen points of an edge lie in its interior. -/
theorem div_mem_Ioo (i : Fin m) : ((i : ℝ) + 1) / (m + 1) ∈ Ioo (0 : ℝ) 1 := by
  have hi : ((i : ℕ) : ℝ) + 1 < m + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
  exact ⟨by positivity, (div_lt_one (by positivity)).2 hi⟩

/-- The chosen points of an edge are in the order of their numbers. -/
theorem div_lt_div_of_lt {i j : Fin m} (h : (i : ℕ) < j) :
    ((i : ℝ) + 1) / (m + 1) < ((j : ℝ) + 1) / (m + 1) := by
  have hi : ((i : ℕ) : ℝ) < j := by exact_mod_cast h
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- The point of the boundary of the square with the parameter of `x` is the chosen point of `x`. -/
theorem perimPoint_perimParam (x : Fin m ⊕ Fin n) :
    Skein.Punctured.perimPoint (perimParam x) = mark x := by
  rcases x with i | j
  · exact Skein.Punctured.perimPoint_bottom ⟨(div_mem_Ioo i).1.le, (div_mem_Ioo i).2.le⟩
  · exact Skein.Punctured.perimPoint_top ⟨(div_mem_Ioo j).1.le, (div_mem_Ioo j).2.le⟩

/-- The parameters of the chosen points lie between `0` and `3`. -/
theorem perimParam_mem (x : Fin m ⊕ Fin n) : perimParam x ∈ Ioo (0 : ℝ) 3 := by
  rcases x with i | j
  · exact ⟨(div_mem_Ioo i).1, (div_mem_Ioo i).2.trans (by norm_num)⟩
  · have := div_mem_Ioo j
    simp only [perimParam, mem_Ioo] at this ⊢
    constructor <;> linarith

/-- The order of the boundary points along the boundary is that of their parameters. -/
theorem perimParam_lt {x y : Fin m ⊕ Fin n} (h : boundaryPos x < boundaryPos y) :
    perimParam x < perimParam y := by
  rcases x with i | i <;> rcases y with j | j <;> simp only [boundaryPos] at h
  · exact div_lt_div_of_lt h
  · have h1 := div_mem_Ioo i
    have h2 := div_mem_Ioo j
    simp only [perimParam, mem_Ioo] at h1 h2 ⊢
    linarith
  · omega
  · have h1 := div_lt_div_of_lt (show (j : ℕ) < i by omega)
    simp only [perimParam]
    linarith

/-- Different boundary points have different chosen points. -/
theorem mark_injective : Function.Injective (mark : Fin m ⊕ Fin n → ℝ × ℝ) := by
  intro x y h
  have key : ∀ {k : ℕ} (i j : Fin k),
      ((i : ℝ) + 1) / (k + 1) = ((j : ℝ) + 1) / (k + 1) → i = j := by
    intro k i j h
    rcases lt_trichotomy (i : ℕ) j with h' | h' | h'
    · exact absurd h (div_lt_div_of_lt h').ne
    · exact Fin.ext h'
    · exact absurd h (div_lt_div_of_lt h').ne'
  rcases x with i | i <;> rcases y with j | j <;> simp only [mark, Prod.mk.injEq] at h
  · rw [key i j h.1]
  · exact absurd h.2 zero_ne_one
  · exact absurd h.2 one_ne_zero
  · rw [key i j h.1]

/-- The chosen points are the boundary of a diagram. -/
theorem range_mark : range (mark : Fin m ⊕ Fin n → ℝ × ℝ) = diagramBoundary m n := by
  ext ⟨p, q⟩
  simp only [mem_range, Sum.exists, mark, diagramBoundary, endPoints, mem_union, mem_prod,
    mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨i, h, rfl⟩ | ⟨i, h, rfl⟩)
    · exact Or.inl ⟨⟨i, h⟩, rfl⟩
    · exact Or.inr ⟨⟨i, h⟩, rfl⟩
  · rintro (⟨⟨i, h⟩, rfl⟩ | ⟨⟨i, h⟩, rfl⟩)
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr ⟨i, h, rfl⟩

/-! ### The pairing of a drawing -/

/-- Some arc has the boundary points `x` and `f x` as its ends, for every `x`. -/
def Joins {a : ℕ} (arc : Fin a → ℝ → ℝ × ℝ) (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) : Prop :=
  ∀ x, ∃ i, ({arc i 0, arc i 1} : Set (ℝ × ℝ)) = {mark x, mark (f x)}

/-- An arc with the ends `x` and `f x`, run through from `x` to `f x`: the reparametrisation `e` is
the identity or the reversal of the unit interval. -/
theorem Joins.exists_run {a : ℕ} {arc : Fin a → ℝ → ℝ × ℝ} {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    (h : Joins arc f) (x : Fin m ⊕ Fin n) :
    ∃ i, ∃ e : ℝ → ℝ, Continuous e ∧ (∀ t ∈ Icc (0 : ℝ) 1, e t ∈ Icc (0 : ℝ) 1) ∧
      (e 0 = 0 ∧ e 1 = 1 ∨ e 0 = 1 ∧ e 1 = 0) ∧ arc i (e 0) = mark x ∧
      arc i (e 1) = mark (f x) := by
  obtain ⟨i, hi⟩ := h x
  rcases Set.pair_eq_pair_iff.1 hi with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨i, id, continuous_id, fun t ht => ht, Or.inl ⟨rfl, rfl⟩, h0, h1⟩
  · refine ⟨i, fun t => 1 - t, by fun_prop, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      Or.inr ⟨sub_zero 1, sub_self 1⟩, ?_, ?_⟩
    · dsimp only; rw [sub_zero]; exact h1
    · dsimp only; rw [sub_self]; exact h0

/-- **Disjoint arcs draw a crossingless pairing.** -/
theorem isDiagram_of_joins {a c : ℕ} {arc : Fin a → ℝ → ℝ × ℝ} {circle : Fin c → ℝ → ℝ × ℝ}
    (h : IsParametrisation m n arc circle) {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    (hf : Joins arc f) : IsDiagram f := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hinj := h.2.2.1
  -- the arcs run in the closed square
  have hsq : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arc i t ∈ Icc (0 : ℝ × ℝ) 1 := by
    intro i t ht
    have hend : ∀ p ∈ ({arc i 0, arc i 1} : Set (ℝ × ℝ)), p ∈ Icc (0 : ℝ × ℝ) 1 := by
      intro p hp
      have hp' : p ∈ diagramBoundary m n := h.2.2.2.2.2 ▸ mem_iUnion.2 ⟨i, hp⟩
      rw [← range_mark] at hp'
      obtain ⟨x, rfl⟩ := hp'
      rcases x with j | j <;> have := div_mem_Ioo j <;>
        exact ⟨⟨this.1.le, by simp [mark]⟩, ⟨this.2.le, by simp [mark]⟩⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hend _ (Or.inl rfl)
    rcases ht.2.eq_or_lt with rfl | h1
    · exact hend _ (Or.inr rfl)
    · have := (h.1 i).2.2 t ⟨h0, h1⟩
      exact ⟨⟨this.1.1.le, this.2.1.le⟩, ⟨this.1.2.le, this.2.2.le⟩⟩
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y hxy hyx hxx => ?_⟩
  · obtain ⟨i, e, -, he, he', h0, h1⟩ := hf.exists_run x
    obtain ⟨i', e', -, hE, hE', h0', h1'⟩ := hf.exists_run (f x)
    obtain ⟨rfl, h2⟩ := hinj i i' _ (he 1 m1) _ (hE 0 m0) (h1.trans h0'.symm)
    have h3 : e' 1 = e 0 := by
      rcases he' with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases hE' with ⟨b0, b1⟩ | ⟨b0, b1⟩ <;> linarith
    exact mark_injective (by rw [← h1', h3, h0])
  · obtain ⟨i, e, -, he, he', h0, h1⟩ := hf.exists_run x
    rw [hx] at h1
    have h2 := (hinj i i _ (he 0 m0) _ (he 1 m1) (h0.trans h1.symm)).2
    rcases he' with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> linarith
  · obtain ⟨i, e, hec, he, he', h0, h1⟩ := hf.exists_run x
    obtain ⟨i', e', hec', hE, hE', h0', h1'⟩ := hf.exists_run y
    obtain ⟨t, ht, t', ht', h2⟩ := Skein.Punctured.exists_eq_of_linked
      (P := fun t => arc i (e t)) (Q := fun t => arc i' (e' t))
      ((h.1 i).1.continuous.comp hec).continuousOn ((h.1 i').1.continuous.comp hec').continuousOn
      (fun t ht => hsq i _ (he t ht)) (fun t ht => hsq i' _ (hE t ht))
      (h0.trans (perimPoint_perimParam x).symm) (h1.trans (perimPoint_perimParam (f x)).symm)
      (h0'.trans (perimPoint_perimParam y).symm) (h1'.trans (perimPoint_perimParam (f y)).symm)
      (perimParam_lt hxy) (perimParam_lt hyx) (perimParam_lt hxx)
      (by linarith [(perimParam_mem x).1, (perimParam_mem (f y)).2])
    obtain ⟨rfl, -⟩ := hinj i i' _ (he t ht) _ (hE t' ht') h2
    -- one arc has only two ends
    have h3 : mark y = mark x ∨ mark y = mark (f x) := by
      rw [← h0', ← h0, ← h1]
      rcases he' with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases hE' with ⟨b0, b1⟩ | ⟨b0, b1⟩ <;>
        simp [a0, a1, b0]
    rcases h3 with h3 | h3
    · exact hxy.ne (by rw [mark_injective h3])
    · exact hyx.ne (by rw [mark_injective h3])

/-! ### Drawing a crossingless pairing -/

/-- The curve from `p` to `q`, for two points of the edges of the square: a parabola when both lie
on one edge, and otherwise a curve which runs straight up near both edges. -/
noncomputable def link (p q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if p.2 = q.2 then
    (p.1 + t * (q.1 - p.1), p.2 + (1 - 2 * p.2) * (t * (1 - t) * (q.1 - p.1) ^ 2))
  else (p.1 + Real.smoothTransition (2 * t - 1 / 2) * (q.1 - p.1), p.2 + t * (q.2 - p.2))

/-- The curve from `p` to `q` is smooth. -/
theorem contDiff_link (p q : ℝ × ℝ) : ContDiff ℝ ∞ (link p q) := by
  unfold link
  by_cases h : p.2 = q.2
  · simp only [if_pos h]
    fun_prop
  · simp only [if_neg h]
    refine ContDiff.prodMk (contDiff_const.add ?_) (by fun_prop)
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_const

/-- The curve from `p` to `q` begins at `p`. -/
theorem link_zero (p q : ℝ × ℝ) : link p q 0 = p := by
  unfold link
  split_ifs
  · ext <;> simp
  · rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
    ext <;> simp

/-- The curve from `p` to `q` ends at `q`. -/
theorem link_one (p q : ℝ × ℝ) : link p q 1 = q := by
  unfold link
  split_ifs with h
  · ext
    · simp
    · simp [h]
  · rw [Real.smoothTransition.one_of_one_le (by norm_num)]
    ext <;> simp

/-- The velocity of the curve between two different points is nowhere zero. -/
theorem deriv_link_ne {p q : ℝ × ℝ} (h : p ≠ q) (t : ℝ) : deriv (link p q) t ≠ 0 := by
  have hd : HasDerivAt (link p q) (deriv (link p q) t) t :=
    ((contDiff_link p q).differentiable (by simp) t).hasDerivAt
  intro h0
  rw [h0] at hd
  by_cases hpq : p.2 = q.2
  · have h1 : HasDerivAt (fun t => p.1 + t * (q.1 - p.1)) 0 t := by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (p := link p q t)).comp_hasDerivAt t hd
      simpa [link, hpq, Function.comp_def] using this
    have h2 := ((hasDerivAt_id t).mul_const (q.1 - p.1)).const_add p.1
    have h3 := h1.unique h2
    rw [one_mul] at h3
    exact h (Prod.ext (by linarith) hpq)
  · have h1 : HasDerivAt (fun t => p.2 + t * (q.2 - p.2)) 0 t := by
      have := (hasFDerivAt_snd (𝕜 := ℝ) (p := link p q t)).comp_hasDerivAt t hd
      simpa [link, hpq, Function.comp_def] using this
    have h2 := ((hasDerivAt_id t).mul_const (q.2 - p.2)).const_add p.2
    have h3 := h1.unique h2
    rw [one_mul] at h3
    exact hpq (by linarith)

/-- A parabola over an interval does not meet one over an interval to its right, nor one over an
interval inside. -/
theorem bend_ne {a b a' b' s t : ℝ} (hab : a < b) (hab' : a' < b')
    (h : b < a' ∨ a < a' ∧ b' < b) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h1 : a + s * (b - a) = a' + t * (b' - a')) :
    s * (1 - s) * (b - a) ^ 2 ≠ t * (1 - t) * (b' - a') ^ 2 := by
  obtain ⟨X, hX⟩ : ∃ X, X = a + s * (b - a) := ⟨_, rfl⟩
  have e1 : s * (1 - s) * (b - a) ^ 2 = (X - a) * (b - X) := by rw [hX]; ring
  have e2 : t * (1 - t) * (b' - a') ^ 2 = (X - a') * (b' - X) := by rw [hX, h1]; ring
  have l1 : X ≤ b := by nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hab.le)]
  have l2 : a' ≤ X := by nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hab'.le)]
  have l3 : X ≤ b' := by nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hab'.le)]
  rw [e1, e2]
  rcases h with h | ⟨h2, h3⟩
  · linarith
  · exact (mul_lt_mul'' (show X - a' < X - a by linarith) (show b' - X < b - X by linarith)
      (by linarith) (by linarith)).ne'

/-- The parabolas stay in the quarter of the square next to their edge. -/
theorem bend_le {a b s : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : s * (1 - s) * (b - a) ^ 2 ≤ 1 / 4 := by
  have h1 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have h2 : (b - a) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
  have h3 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.2 hs.2)
  nlinarith [sq_nonneg (b - a)]

/-- The order of the boundary of the square on points of the bottom and the top edge: the bottom
edge comes first, from left to right, and then the top edge, from right to left. -/
def Before (p q : ℝ × ℝ) : Prop :=
  p.2 = 0 ∧ q.2 = 1 ∨ p.2 = 0 ∧ q.2 = 0 ∧ p.1 < q.1 ∨ p.2 = 1 ∧ q.2 = 1 ∧ q.1 < p.1

/-- The chosen points come along the boundary of the square in the order of the boundary points. -/
theorem before_mark {x y : Fin m ⊕ Fin n} (h : boundaryPos x < boundaryPos y) :
    Before (mark x) (mark y) := by
  rcases x with i | i <;> rcases y with j | j <;> simp only [boundaryPos] at h
  · exact Or.inr (Or.inl ⟨rfl, rfl, div_lt_div_of_lt h⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · omega
  · exact Or.inr (Or.inr ⟨rfl, rfl, div_lt_div_of_lt (show (j : ℕ) < i by omega)⟩)

/-- **Curves whose ends do not interlace are disjoint**: the second one lies behind the first one
along the boundary, or between its ends. -/
theorem link_ne {p p' q q' : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) (hp' : p'.1 ∈ Ioo (0 : ℝ) 1)
    (hq : q.1 ∈ Ioo (0 : ℝ) 1) (hq' : q'.1 ∈ Ioo (0 : ℝ) 1) (h1 : Before p p') (h2 : Before q q')
    (h : Before p' q ∨ Before p q ∧ Before q' p') {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : link p p' s ≠ link q q' t := by
  intro e
  obtain ⟨a, a₂⟩ := p
  obtain ⟨b, b₂⟩ := p'
  obtain ⟨c, c₂⟩ := q
  obtain ⟨d, d₂⟩ := q'
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Before] at h1 h2 h
  dsimp only at hp hp' hq hq'
  -- near the edges the curves between different edges are vertical
  have low : ∀ {u : ℝ}, u ≤ 1 / 4 → Real.smoothTransition (2 * u - 2⁻¹) = 0 := fun hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have high : ∀ {u : ℝ}, 3 / 4 ≤ u → Real.smoothTransition (2 * u - 2⁻¹) = 1 := fun hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hab⟩ | ⟨rfl, rfl, hab⟩ <;>
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hcd⟩ | ⟨rfl, rfl, hcd⟩ <;>
    simp [link] at e1 e2 h
  · -- two curves between different edges
    rw [← e2] at e1
    have l0 := Real.smoothTransition.nonneg (2 * s - 2⁻¹)
    have l1 := Real.smoothTransition.le_one (2 * s - 2⁻¹)
    set φ := Real.smoothTransition (2 * s - 2⁻¹)
    have e3 : (1 - φ) * (c - a) + φ * (d - b) = 0 := by linarith
    have l2 := mul_nonneg (sub_nonneg.2 l1) (sub_pos.2 h.1).le
    have l3 := mul_nonneg l0 (sub_pos.2 h.2).le
    have l4 : (1 - φ) * (c - a) = 0 := by linarith
    have l5 : φ * (d - b) = 0 := by linarith
    have l6 : 1 - φ = 0 := (mul_eq_zero.1 l4).resolve_right (sub_pos.2 h.1).ne'
    have l7 : φ = 0 := (mul_eq_zero.1 l5).resolve_right (sub_pos.2 h.2).ne'
    linarith
  · -- a parabola at the bottom to the right of the curve
    rw [low (e2 ▸ bend_le hq hq' ht)] at e1
    linarith [mul_nonneg ht.1 (sub_pos.2 hcd).le]
  · -- a parabola at the top on one side of the curve
    rw [high (by linarith [bend_le hq hq' ht])] at e1
    have l1 := mul_nonneg ht.1 (sub_pos.2 hcd).le
    have l2 := mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 hcd).le
    rcases h with h | h <;> linarith
  · -- a parabola at the bottom to the left of the curve
    rw [low (e2 ▸ bend_le hp hp' hs)] at e1
    linarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 hab).le]
  · -- two parabolas at the bottom
    exact bend_ne hab hcd h hs ht e1 e2
  · -- a parabola at the bottom and one at the top
    linarith [bend_le hp hp' hs, bend_le hq hq' ht]
  · -- two parabolas at the top
    have e3 : s * (1 - s) * (b - a) ^ 2 = t * (1 - t) * (d - c) ^ 2 :=
      e2.resolve_right (by norm_num)
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rcases h with h | h
    · exact bend_ne hcd hab (Or.inl h) ht' hs' (by linarith) (by linarith)
    · exact bend_ne hab hcd (Or.inr h.symm) hs' ht' (by linarith) (by linarith)

/-- The curve between two different boundary points has no self-intersection, and its interior
lies in the interior of the square. -/
theorem link_inj {p q : ℝ × ℝ} (h : Before p q) {s t : ℝ} (e : link p q s = link p q t) :
    s = t := by
  obtain ⟨a, a₂⟩ := p
  obtain ⟨b, b₂⟩ := q
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Before] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;> simp [link] at e1 e2
  · exact e2
  · exact e1.resolve_right (sub_pos.2 h).ne'
  · exact e1.resolve_right (sub_neg.2 h).ne

/-- Between its ends the curve runs in the open square. -/
theorem link_mem {p q : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) (hq : q.1 ∈ Ioo (0 : ℝ) 1)
    (h : Before p q) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    link p q t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  obtain ⟨a, a₂⟩ := p
  obtain ⟨b, b₂⟩ := q
  dsimp only at hp hq
  -- a point between two points of the open interval
  have key : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → a + u * (b - a) ∈ Ioo (0 : ℝ) 1 := fun {u} hu => by
    have := (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem hp hq hu
    simpa using this
  have l1 : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.2 ht.2)
  have l2 := bend_le hp hq (Ioo_subset_Icc_self ht)
  simp only [Before] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · have h1 := key ⟨Real.smoothTransition.nonneg (2 * t - 1 / 2), Real.smoothTransition.le_one _⟩
    simpa [link] using And.intro h1 ht
  · have l3 : 0 < t * (1 - t) * (b - a) ^ 2 := mul_pos l1 (pow_pos (sub_pos.2 h) 2)
    have h1 := key (Ioo_subset_Icc_self ht)
    refine ⟨by simpa [link] using h1, ?_⟩
    simp only [link, if_true]
    constructor <;> linarith
  · have l3 : 0 < t * (1 - t) * (b - a) ^ 2 := mul_pos l1 (sq_pos_of_neg (sub_neg.2 h))
    have h1 := key (Ioo_subset_Icc_self ht)
    refine ⟨by simpa [link] using h1, ?_⟩
    simp only [link, if_true]
    constructor <;> linarith

/-- The chosen points lie strictly between the left and the right edge of the square. -/
theorem mark_fst_mem (x : Fin m ⊕ Fin n) : (mark x).1 ∈ Ioo (0 : ℝ) 1 := by
  rcases x with i | i <;> exact div_mem_Ioo i

/-- **Every crossingless pairing is drawn by disjoint arcs.** -/
theorem exists_joins {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsDiagram f) :
    ∃ (a : ℕ) (arc : Fin a → ℝ → ℝ × ℝ),
      IsParametrisation m n arc (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) ∧ Joins arc f := by
  classical
  obtain ⟨hinv, hfix, hcross⟩ := hf
  -- one curve for each pair, from the point that comes first
  let S := {x : Fin m ⊕ Fin n // boundaryPos x < boundaryPos (f x)}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have hpair : ∀ x, ∃ i, ((e i).1 = x ∧ f (e i).1 = f x) ∨ ((e i).1 = f x ∧ f (e i).1 = x) := by
    intro x
    rcases lt_trichotomy (boundaryPos x) (boundaryPos (f x)) with h | h | h
    · exact ⟨e.symm ⟨x, h⟩, Or.inl (by simp)⟩
    · exact absurd (boundaryPos_injective h).symm (hfix x)
    · exact ⟨e.symm ⟨f x, by rwa [hinv]⟩, Or.inr (by simp [hinv])⟩
  have hb : ∀ i, Before (mark (e i).1) (mark (f (e i).1)) := fun i => before_mark (e i).2
  have hends : ∀ i, link (mark (e i).1) (mark (f (e i).1)) 0 = mark (e i).1 ∧
      link (mark (e i).1) (mark (f (e i).1)) 1 = mark (f (e i).1) := fun i =>
    ⟨link_zero _ _, link_one _ _⟩
  refine ⟨Fintype.card S, fun i => link (mark (e i).1) (mark (f (e i).1)),
    ⟨fun i => ⟨contDiff_link _ _, fun t _ => deriv_link_ne (fun h => ?_) t,
      fun t ht => link_mem (mark_fst_mem _) (mark_fst_mem _) (hb i) ht⟩, fun j => j.elim0, ?_,
      fun j => j.elim0, fun _ j => j.elim0, ?_⟩, fun x => ?_⟩
  · exact hfix _ (mark_injective h).symm
  · intro i j s hs t ht h
    have hij : i = j := by
      by_contra hne
      have h1 : (e i).1 ≠ (e j).1 := fun h => hne (e.injective (Subtype.ext h))
      have hi := (e i).2
      have hj := (e j).2
      have n1 := mt (@boundaryPos_injective m n _ _) h1
      have n2 : boundaryPos (f (e i).1) ≠ boundaryPos (f (e j).1) := fun h => h1 <| by
        rw [← hinv (e i).1, boundaryPos_injective h, hinv]
      have n3 : boundaryPos (e i).1 ≠ boundaryPos (f (e j).1) := fun h => by
        rw [boundaryPos_injective h, hinv] at hi
        omega
      have n4 : boundaryPos (f (e i).1) ≠ boundaryPos (e j).1 := fun h => by
        rw [← boundaryPos_injective h, hinv] at hj
        omega
      have c1 : ¬ (boundaryPos (e i).1 < boundaryPos (e j).1 ∧
          boundaryPos (e j).1 < boundaryPos (f (e i).1) ∧
          boundaryPos (f (e i).1) < boundaryPos (f (e j).1)) := fun h =>
        hcross _ _ h.1 h.2.1 h.2.2
      have c2 : ¬ (boundaryPos (e j).1 < boundaryPos (e i).1 ∧
          boundaryPos (e i).1 < boundaryPos (f (e j).1) ∧
          boundaryPos (f (e j).1) < boundaryPos (f (e i).1)) := fun h =>
        hcross _ _ h.1 h.2.1 h.2.2
      rcases (by omega : (boundaryPos (f (e i).1) < boundaryPos (e j).1 ∨
          boundaryPos (e i).1 < boundaryPos (e j).1 ∧
            boundaryPos (f (e j).1) < boundaryPos (f (e i).1)) ∨
          (boundaryPos (f (e j).1) < boundaryPos (e i).1 ∨
          boundaryPos (e j).1 < boundaryPos (e i).1 ∧
            boundaryPos (f (e i).1) < boundaryPos (f (e j).1))) with h2 | h2
      · exact link_ne (mark_fst_mem _) (mark_fst_mem _) (mark_fst_mem _) (mark_fst_mem _) (hb i)
          (hb j) (h2.imp before_mark (And.imp before_mark before_mark)) hs ht h
      · exact link_ne (mark_fst_mem _) (mark_fst_mem _) (mark_fst_mem _) (mark_fst_mem _) (hb j)
          (hb i) (h2.imp before_mark (And.imp before_mark before_mark)) ht hs h.symm
    subst hij
    exact ⟨rfl, link_inj (hb i) h⟩
  · rw [← range_mark]
    ext p
    simp only [mem_iUnion, hends, mem_range]
    constructor
    · rintro ⟨i, rfl | rfl⟩
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
    · rintro ⟨x, rfl⟩
      obtain ⟨i, ⟨h1, -⟩ | ⟨-, h1⟩⟩ := hpair x
      · exact ⟨i, Or.inl (by rw [h1])⟩
      · exact ⟨i, Or.inr (by rw [h1]; rfl)⟩
  · obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hpair x
    · exact ⟨i, by dsimp only; rw [(hends i).1, (hends i).2, h2, h1]⟩
    · exact ⟨i, by dsimp only; rw [(hends i).1, (hends i).2, h2, h1, pair_comm]⟩

/-- **The diagrams are the pairings that can be drawn**: a function on the boundary points is the
pairing of a Temperley–Lieb diagram exactly when a 1-manifold embedded in the square, without
circles, joins each boundary point to its value. -/
theorem isDiagram_iff (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) :
    IsDiagram f ↔ ∃ (a : ℕ) (arc : Fin a → ℝ → ℝ × ℝ),
      IsParametrisation m n arc (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) ∧ Joins arc f :=
  ⟨exists_joins, fun ⟨_, _, h, hf⟩ => isDiagram_of_joins h hf⟩

/-! ### The diagram of an embedded 1-manifold -/

variable {a c : ℕ} {arc : Fin a → ℝ → ℝ × ℝ} {circle : Fin c → ℝ → ℝ × ℝ}

/-- The component of a point of an arc is contained in that arc. -/
theorem connectedComponentIn_arc_subset (h : IsParametrisation m n arc circle) (i : Fin a) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    connectedComponentIn (picture arc circle) (arc i s) ⊆ arc i '' Icc 0 1 := by
  -- the other curves form a closed set which does not meet the arc
  set rest : Set (ℝ × ℝ) := (⋃ j ∈ {j | j ≠ i}, arc j '' Icc 0 1) ∪ ⋃ j, range (circle j)
  have hclosed : IsClosed rest :=
    (((toFinite _).isCompact_biUnion fun j _ => isCompact_Icc.image (h.1 j).1.continuous).union
      (isCompact_iUnion fun j => h.isCompact_range j)).isClosed
  have hdisj : Disjoint (arc i '' Icc 0 1) rest := by
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ (hz | hz)
    · obtain ⟨j, hj, u, hu, he⟩ := mem_iUnion₂.1 hz
      exact hj (h.2.2.1 j i u hu t ht he).1
    · obtain ⟨j, u, he⟩ := mem_iUnion.1 hz
      exact h.2.2.2.2.1 i j t ht u he.symm
  have hcover : connectedComponentIn (picture arc circle) (arc i s) ⊆
      arc i '' Icc 0 1 ∪ rest := by
    refine (connectedComponentIn_subset _ _).trans (union_subset (iUnion_subset fun j => ?_)
      (subset_union_right.trans subset_union_right))
    by_cases hj : j = i
    · exact hj ▸ subset_union_left
    · exact (subset_biUnion_of_mem (u := fun j => arc j '' Icc 0 1) hj).trans
        (subset_union_left.trans subset_union_right)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (isCompact_Icc.image (h.1 i).1.continuous).isClosed hclosed hcover
    (by rw [hdisj.inter_eq, inter_empty])).resolve_right fun hr => ?_
  exact disjoint_left.1 hdisj ⟨s, hs, rfl⟩
    (hr (mem_connectedComponentIn (Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl⟩))))

/-- The ends of the arcs are the only boundary points on them. -/
theorem eq_or_eq_of_arc_eq_mark (h : IsParametrisation m n arc circle) {i : Fin a} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {x : Fin m ⊕ Fin n} (hx : arc i s = mark x) : s = 0 ∨ s = 1 := by
  have hx' : mark x ∈ ⋃ j, ({arc j 0, arc j 1} : Set (ℝ × ℝ)) := by
    rw [h.2.2.2.2.2, ← range_mark]
    exact mem_range_self x
  obtain ⟨j, hj | hj⟩ := mem_iUnion.1 hx'
  · exact Or.inl (h.2.2.1 i j s hs 0 ⟨le_rfl, zero_le_one⟩ (hx.trans hj)).2
  · exact Or.inr (h.2.2.1 i j s hs 1 ⟨zero_le_one, le_rfl⟩ (hx.trans hj)).2

/-- The two boundary points in one component of a drawing are those joined by its pairing. -/
theorem mark_mem_component_iff (h : IsParametrisation m n arc circle)
    {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : Joins arc f) (x y : Fin m ⊕ Fin n) :
    mark y ∈ connectedComponentIn (picture arc circle) (mark x) ↔ y = x ∨ y = f x := by
  obtain ⟨i, hi⟩ := hf x
  have hends : ∀ p : ℝ × ℝ, p = arc i 0 ∨ p = arc i 1 ↔ p = mark x ∨ p = mark (f x) := fun p => by
    simpa using Set.ext_iff.1 hi p
  obtain ⟨s, hs, hsx⟩ : ∃ s ∈ Icc (0 : ℝ) 1, arc i s = mark x := by
    rcases (hends (mark x)).2 (Or.inl rfl) with h | h
    exacts [⟨0, by simp, h.symm⟩, ⟨1, by simp, h.symm⟩]
  constructor
  · intro hy
    rw [← hsx] at hy
    obtain ⟨t, ht, hty⟩ := connectedComponentIn_arc_subset h i hs hy
    have h1 := (hends (mark y)).1 (by
      rcases eq_or_eq_of_arc_eq_mark h ht hty with rfl | rfl
      exacts [Or.inl hty.symm, Or.inr hty.symm])
    exact h1.imp (fun e => mark_injective e) fun e => mark_injective e
  · intro hy
    obtain ⟨t, ht, hty⟩ : ∃ t ∈ Icc (0 : ℝ) 1, arc i t = mark y := by
      rcases (hends (mark y)).2 (hy.imp (congrArg mark) (congrArg mark)) with h | h
      exacts [⟨0, by simp, h.symm⟩, ⟨1, by simp, h.symm⟩]
    rw [← hsx, ← hty]
    exact (isPreconnected_Icc.image _ (h.1 i).1.continuous.continuousOn).subset_connectedComponentIn
      ⟨s, hs, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact Or.inl (mem_iUnion.2 ⟨i, u, hu, rfl⟩))
      ⟨t, ht, rfl⟩

/-- The arcs of a parametrised diagram join the boundary points in pairs. -/
theorem exists_joins_of_isParametrisation (h : IsParametrisation m n arc circle) :
    ∃ f : Fin m ⊕ Fin n → Fin m ⊕ Fin n, Joins arc f := by
  suffices H : ∀ x : Fin m ⊕ Fin n, ∃ y : Fin m ⊕ Fin n, ∃ i,
      ({arc i 0, arc i 1} : Set (ℝ × ℝ)) = {mark x, mark y} from Classical.skolem.1 H
  intro x
  have hmem : ∀ p : ℝ × ℝ, p ∈ range (mark : Fin m ⊕ Fin n → ℝ × ℝ) ↔
      ∃ i, p = arc i 0 ∨ p = arc i 1 := fun p => by
    rw [range_mark, ← h.2.2.2.2.2]
    simp
  obtain ⟨i, hi | hi⟩ := (hmem (mark x)).1 (mem_range_self x)
  · obtain ⟨y, hy⟩ := (hmem (arc i 1)).2 ⟨i, Or.inr rfl⟩
    exact ⟨y, i, by rw [hi, hy]⟩
  · obtain ⟨y, hy⟩ := (hmem (arc i 0)).2 ⟨i, Or.inl rfl⟩
    exact ⟨y, i, by rw [hi, hy, pair_comm]⟩

/-- **Every embedded 1-manifold draws one diagram**: there is exactly one Temperley–Lieb diagram
which joins the boundary points that lie in one component. -/
theorem existsUnique_diagram {C : Set (ℝ × ℝ)} (hC : IsEmbeddedDiagram m n C) :
    ∃! D : Diagram m n, ∀ x y, mark y ∈ connectedComponentIn C (mark x) ↔ y = x ∨ y = D.1 x := by
  obtain ⟨a, c, arc, circle, h, rfl⟩ := hC
  obtain ⟨f, hf⟩ := exists_joins_of_isParametrisation h
  refine ⟨⟨f, isDiagram_of_joins h hf⟩, mark_mem_component_iff h hf, fun D hD =>
    Subtype.ext (funext fun x => ?_)⟩
  exact ((mark_mem_component_iff h hf x (D.1 x)).1 ((hD x (D.1 x)).2 (Or.inr rfl))).resolve_left
    (D.2.2.1 x)

/-- The ends of the curves stay in place under an isotopy. -/
theorem isotopy_end {H : Fin a → ℝ × ℝ → ℝ × ℝ} {G : Fin c → ℝ × ℝ → ℝ × ℝ}
    (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (hp : ∀ s ∈ Icc (0 : ℝ) 1,
      IsParametrisation m n (fun i t => H i (s, t)) (fun j t => G j (s, t)))
    (i : Fin a) {t : ℝ} (ht : t = 0 ∨ t = 1) : H i (0, t) = H i (1, t) := by
  have hsub : (fun s => H i (s, t)) '' Icc 0 1 ⊆ diagramBoundary m n := by
    rintro _ ⟨s, hs, rfl⟩
    refine (hp s hs).2.2.2.2.2 ▸ mem_iUnion.2 ⟨i, ?_⟩
    rcases ht with rfl | rfl <;> simp
  refine (range_mark (m := m) (n := n) ▸ finite_range mark :
    (diagramBoundary m n).Finite).countable.isTotallyDisconnected _ hsub
    (isPreconnected_Icc.image _ ?_) ⟨0, by simp, rfl⟩ ⟨1, by simp, rfl⟩
  exact ((hH i).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn

/-- **The diagrams are a quotient of the isotopy classes of embedded 1-manifolds**: there is a
map from the isotopy classes onto the Temperley–Lieb diagrams such that the diagram of a class joins
the boundary points that lie in one component of a representing 1-manifold. -/
theorem exists_surjective (m n : ℕ) :
    ∃ P : SmoothDiagram m n → Diagram m n, Function.Surjective P ∧
      ∀ (C : Set (ℝ × ℝ)) (hC : IsEmbeddedDiagram m n C) (x y : Fin m ⊕ Fin n),
        mark y ∈ connectedComponentIn C (mark x) ↔ y = x ∨ y = (P (SmoothDiagram.mk C hC)).1 x := by
  refine ⟨Quot.lift (fun C => (existsUnique_diagram C.2).choose) ?_, fun D => ?_, fun C hC =>
    (existsUnique_diagram hC).choose_spec.1⟩
  · rintro ⟨C, hC⟩ ⟨C', hC'⟩ ⟨a, c, H, G, hH, -, hp, h0, h1⟩
    dsimp only at h0 h1
    subst h0 h1
    obtain ⟨f, hf⟩ := exists_joins_of_isParametrisation (hp 0 (by simp))
    have hf' : Joins (fun i t => H i (1, t)) f := fun x => by
      obtain ⟨i, hi⟩ := hf x
      refine ⟨i, hi ▸ ?_⟩
      dsimp only
      rw [isotopy_end hH hp i (Or.inl rfl), isotopy_end hH hp i (Or.inr rfl)]
    have e0 := (existsUnique_diagram hC).choose_spec.2 ⟨f, isDiagram_of_joins (hp 0 (by simp)) hf⟩
      (mark_mem_component_iff (hp 0 (by simp)) hf)
    have e1 := (existsUnique_diagram hC').choose_spec.2 ⟨f, isDiagram_of_joins (hp 0 (by simp)) hf⟩
      (mark_mem_component_iff (hp 1 (by simp)) hf')
    exact e0.symm.trans e1
  · obtain ⟨a, arc, h, hf⟩ := exists_joins D.2
    have hC : IsEmbeddedDiagram m n (picture arc (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ)) :=
      ⟨a, 0, arc, _, h, rfl⟩
    exact ⟨SmoothDiagram.mk _ hC,
      ((existsUnique_diagram hC).choose_spec.2 D (mark_mem_component_iff h hf)).symm⟩

end Checks.DrawnArcs
