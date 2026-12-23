/-
The honeycomb lattice behind the golden string nets.
-/
import Canon.YangLee.StringNet

/-!
# The honeycomb lattice of the golden string nets

The labellings of the golden string nets are written on triples `(k, i, j)` of a direction and two
residues modulo `L`. Here these triples are identified with the edges of the honeycomb lattice in
the plane, modulo translations: the lattice consists of the points `x + y ω`, with `ω` a third
root of unity, that are not centres of hexagons, and its edges are the pairs of points at distance
one. A labelling is admissible exactly when at no point of the lattice exactly one of the three
edges carries `τ`, and the sides of a plaquette are the edges around the centre of a hexagon.

## Main definitions

* `Checks.YangLee.honeycomb`: the honeycomb lattice in the complex plane.
* `Checks.YangLee.edgeEnds`: the two end points of the edge `(k, i, j)`.
* `Checks.YangLee.edgeMod`: the edge on the torus of `L × L` hexagons.

## Main results

* `Checks.YangLee.bijOn_edgeEnds`: the triples are the pairs of lattice points at distance one.
* `Checks.YangLee.edgeMod_eq_iff`: two edges agree on the torus when one is a translate of the
  other by a period.
* `Checks.YangLee.isAdmissible_iff`: the source's condition on the labels.
* `Checks.YangLee.exists_plaquette`: the sides and legs of a plaquette.
-/

noncomputable section

namespace Checks.YangLee

open _root_.YangLee.StringNet

/-- The third root of unity in the upper half plane. -/
def thirdRoot : ℂ := ⟨-1 / 2, √3 / 2⟩

/-- The point `x + y ω` of the triangular lattice. -/
def gridPoint (v : ℤ × ℤ) : ℂ := v.1 + v.2 * thirdRoot

/-- The **honeycomb lattice**: the points `x + y ω` with `x + y` not congruent to `2` modulo `3`;
the remaining points of the triangular lattice are the centres of the hexagons. -/
def honeycomb : Set ℂ := gridPoint '' {v | ¬ v.1 + v.2 ≡ 2 [ZMOD 3]}

/-- The steps `1`, `ω` and `ω²` from a point of the first kind to its neighbours. -/
def step : Fin 3 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, -1)]

/-- The coordinates of the vertex `A(i, j) = i (1 - ω) + j (1 - ω²)`. -/
def vertexA (i j : ℤ) : ℤ × ℤ := (i + 2 * j, j - i)

/-- The two end points of the edge `(k, i, j)`: the vertex `A(i, j)` and its neighbour in the
direction `ω ^ k`. -/
def edgeEnds (e : Fin 3 × ℤ × ℤ) : Sym2 ℂ :=
  s(gridPoint (vertexA e.2.1 e.2.2), gridPoint (vertexA e.2.1 e.2.2 + step e.1))

/-- The edge of the torus of `L × L` hexagons under an edge of the plane. -/
def edgeMod (L : ℕ) (e : Fin 3 × ℤ × ℤ) : Edge L := (e.1, (e.2.1 : ZMod L), (e.2.2 : ZMod L))

/-- The square of `ω` is `-1 - ω`. -/
theorem thirdRoot_sq : thirdRoot ^ 2 = -1 - thirdRoot := by
  have h : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [pow_two]
  apply Complex.ext
  · simp only [thirdRoot, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.one_re]
    nlinarith
  · simp only [thirdRoot, Complex.mul_im, Complex.sub_im, Complex.neg_im, Complex.one_im]
    ring

/-- The point of a sum of coordinates is the sum of the points. -/
theorem gridPoint_add (v w : ℤ × ℤ) : gridPoint (v + w) = gridPoint v + gridPoint w := by
  simp only [gridPoint, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

/-- The vertex `A(i, j)` is the point `i (1 - ω) + j (1 - ω²)`. -/
theorem gridPoint_vertexA (i j : ℤ) :
    gridPoint (vertexA i j) = i * (1 - thirdRoot) + j * (1 - thirdRoot ^ 2) := by
  rw [thirdRoot_sq]
  simp only [gridPoint, vertexA]
  push_cast
  ring

/-- The square of the distance of two points of the triangular lattice. -/
theorem dist_gridPoint_sq (v w : ℤ × ℤ) :
    dist (gridPoint v) (gridPoint w) ^ 2 =
      (((v.1 - w.1) ^ 2 - (v.1 - w.1) * (v.2 - w.2) + (v.2 - w.2) ^ 2 : ℤ) : ℝ) := by
  have h : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [gridPoint, thirdRoot, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  push_cast
  linear_combination (((v.2 : ℝ) - w.2) ^ 2 / 4) * h

/-- Two points of the triangular lattice have distance one exactly when the norm form of their
difference is one. -/
theorem dist_gridPoint_eq_one {v w : ℤ × ℤ} :
    dist (gridPoint v) (gridPoint w) = 1 ↔
      (v.1 - w.1) ^ 2 - (v.1 - w.1) * (v.2 - w.2) + (v.2 - w.2) ^ 2 = 1 := by
  rw [← pow_left_inj₀ dist_nonneg zero_le_one two_ne_zero, dist_gridPoint_sq, one_pow]
  exact_mod_cast Iff.rfl

/-- Different coordinates give different points. -/
theorem gridPoint_injective : Function.Injective gridPoint := fun v w h => by
  have h0 := dist_gridPoint_sq v w
  rw [h, dist_self] at h0
  have h1 : (v.1 - w.1) ^ 2 - (v.1 - w.1) * (v.2 - w.2) + (v.2 - w.2) ^ 2 = 0 := by
    exact_mod_cast (by simpa using h0.symm :
      (((v.1 - w.1) ^ 2 - (v.1 - w.1) * (v.2 - w.2) + (v.2 - w.2) ^ 2 : ℤ) : ℝ) = 0)
  have h2 : v.1 - w.1 = 0 := by
    nlinarith [sq_nonneg (v.1 - w.1 - 2 * (v.2 - w.2)), sq_nonneg (v.1 - w.1)]
  have h3 : v.2 - w.2 = 0 := by
    nlinarith [sq_nonneg (v.2 - w.2 - 2 * (v.1 - w.1)), sq_nonneg (v.2 - w.2)]
  exact Prod.ext (by linarith) (by linarith)

/-- The six lattice vectors of length one. -/
theorem eq_step_of_norm {x y : ℤ} (h : x ^ 2 - x * y + y ^ 2 = 1) :
    ∃ k, (x, y) = step k ∨ (x, y) = -step k := by
  have hx : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x - 2 * y)]
  have hy : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y - 2 * x)]
  have hx1 : -1 ≤ x := by nlinarith
  have hx2 : x ≤ 1 := by nlinarith
  have hy1 : -1 ≤ y := by nlinarith
  have hy2 : y ≤ 1 := by nlinarith
  interval_cases x <;> interval_cases y <;> simp_all [step, Fin.exists_fin_succ]

/-- The steps have norm one. -/
theorem norm_step (k : Fin 3) :
    (step k).1 ^ 2 - (step k).1 * (step k).2 + (step k).2 ^ 2 = 1 := by
  fin_cases k <;> simp [step]

/-- The sum of the coordinates of a step is `1` modulo `3`. -/
theorem sum_step (k : Fin 3) : (step k).1 + (step k).2 = 1 ∨ (step k).1 + (step k).2 = -2 := by
  fin_cases k <;> simp [step]

/-- The three steps are different. -/
theorem step_injective : Function.Injective step := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp_all [step]

/-- The coordinates of the vertex `A(i, j)` add up to `3 j`. -/
theorem sum_vertexA (i j : ℤ) : (vertexA i j).1 + (vertexA i j).2 = 3 * j := by
  simp only [vertexA]
  ring

/-- The points with `x + y` divisible by `3` are the vertices `A(i, j)`. -/
theorem exists_vertexA {v : ℤ × ℤ} (h : 3 ∣ v.1 + v.2) : ∃ i j, vertexA i j = v := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j - v.2, j, Prod.ext ?_ ?_⟩ <;> simp only [vertexA] <;> linarith

/-- The vertex `A(i, j)` determines `i` and `j`. -/
theorem vertexA_injective {i j i' j' : ℤ} (h : vertexA i j = vertexA i' j') : i = i' ∧ j = j' := by
  simp only [vertexA, Prod.mk.injEq] at h
  omega

/-- No vertex `A(i, j)` is a neighbour of another one of the same kind. -/
theorem vertexA_ne_add_step (i j i' j' : ℤ) (k : Fin 3) :
    vertexA i j ≠ vertexA i' j' + step k := fun h => by
  have h1 := congrArg (fun v : ℤ × ℤ => v.1 + v.2) h
  have h2 := sum_vertexA i j
  have h3 := sum_vertexA i' j'
  have h4 := sum_step k
  simp only [Prod.fst_add, Prod.snd_add] at h1
  omega

/-- The edges at the vertex `A(i, j)`. -/
theorem gridPoint_vertexA_mem {i j : ℤ} {e : Fin 3 × ℤ × ℤ} :
    gridPoint (vertexA i j) ∈ edgeEnds e ↔ e.2 = (i, j) := by
  rw [edgeEnds, Sym2.mem_iff, gridPoint_injective.eq_iff, gridPoint_injective.eq_iff,
    or_iff_left (vertexA_ne_add_step _ _ _ _ _)]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  obtain ⟨h1, h2⟩ := vertexA_injective h
  exact (Prod.ext h1 h2).symm

/-- The edges with the coordinates `i` and `j` are those of the three directions. -/
theorem snd_eq_iff {e : Fin 3 × ℤ × ℤ} {i j : ℤ} :
    e.2 = (i, j) ↔ e = (0, i, j) ∨ e = (1, i, j) ∨ e = (2, i, j) := by
  obtain ⟨k, e⟩ := e
  fin_cases k <;> simp

/-- The edges at the vertex `B(i, j) = A(i, j) + 1`. -/
theorem gridPoint_vertexB_mem {i j : ℤ} {e : Fin 3 × ℤ × ℤ} :
    gridPoint (vertexA i j + (1, 0)) ∈ edgeEnds e ↔
      e = (0, i, j) ∨ e = (1, i + 1, j) ∨ e = (2, i, j + 1) := by
  obtain ⟨k, i', j'⟩ := e
  rw [edgeEnds, Sym2.mem_iff, gridPoint_injective.eq_iff, gridPoint_injective.eq_iff,
    or_iff_right (fun h => vertexA_ne_add_step i' j' i j 0 h.symm)]
  fin_cases k <;> simp [step, vertexA, Prod.ext_iff] <;> omega

/-- A step between two lattice points starts at a vertex `A(i, j)`. -/
theorem exists_edgeEnds_eq {v : ℤ × ℤ} {k : Fin 3} (hv : ¬ v.1 + v.2 ≡ 2 [ZMOD 3])
    (hw : ¬ (v + step k).1 + (v + step k).2 ≡ 2 [ZMOD 3]) :
    ∃ e, edgeEnds e = s(gridPoint v, gridPoint (v + step k)) := by
  have h := sum_step k
  simp only [Int.ModEq, Prod.fst_add, Prod.snd_add] at hv hw
  obtain ⟨i, j, rfl⟩ := exists_vertexA (v := v) (by omega)
  exact ⟨(k, i, j), rfl⟩

/-- **The edges of the honeycomb lattice**: the triples `(k, i, j)` are in bijection with the
pairs of lattice points at distance one. -/
theorem bijOn_edgeEnds :
    Set.BijOn edgeEnds Set.univ
      {e | ∃ z ∈ honeycomb, ∃ w ∈ honeycomb, dist z w = 1 ∧ e = s(z, w)} := by
  refine ⟨fun e _ => ?_, fun e _ e' _ h => ?_, ?_⟩
  · have h := sum_vertexA e.2.1 e.2.2
    refine ⟨_, ⟨vertexA e.2.1 e.2.2, ?_, rfl⟩, _, ⟨vertexA e.2.1 e.2.2 + step e.1, ?_, rfl⟩, ?_,
      rfl⟩
    · simp only [Set.mem_ofPred_eq, Int.ModEq]
      omega
    · have h' := sum_step e.1
      simp only [Set.mem_ofPred_eq, Int.ModEq, Prod.fst_add, Prod.snd_add]
      omega
    · rw [dist_comm, dist_gridPoint_eq_one]
      simpa using norm_step e.1
  · have h1 : gridPoint (vertexA e.2.1 e.2.2) ∈ edgeEnds e' := h ▸ Sym2.mem_mk_left _ _
    have h2 : e'.2 = e.2 := gridPoint_vertexA_mem.1 h1
    rw [edgeEnds, edgeEnds, h2, Sym2.congr_right, gridPoint_injective.eq_iff,
      add_right_inj] at h
    exact Prod.ext (step_injective h) h2.symm
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, hd, rfl⟩
    rw [dist_comm, dist_gridPoint_eq_one] at hd
    obtain ⟨k, hk | hk⟩ := eq_step_of_norm hd
    · obtain rfl : w = v + step k := by rw [← hk]; ext <;> simp
      obtain ⟨e, he⟩ := exists_edgeEnds_eq hv hw
      exact ⟨e, trivial, he⟩
    · obtain rfl : v = w + step k := by rw [← neg_neg (step k), ← hk]; ext <;> simp
      obtain ⟨e, he⟩ := exists_edgeEnds_eq hw hv
      exact ⟨e, trivial, he.trans Sym2.eq_swap⟩

/-- Translating an edge by a period. -/
theorem map_edgeEnds (e : Fin 3 × ℤ × ℤ) (m n : ℤ) :
    (edgeEnds e).map (· + (m * (1 - thirdRoot) + n * (1 - thirdRoot ^ 2))) =
      edgeEnds (e.1, e.2.1 + m, e.2.2 + n) := by
  simp only [edgeEnds, Sym2.map_mk, gridPoint_add, gridPoint_vertexA]
  push_cast
  exact congrArg₂ (fun z w => s(z, w)) (by ring) (by ring)

/-- Two edges of the plane agree on the torus of `L × L` hexagons exactly when one is the translate
of the other by a period `L m (1 - ω) + L n (1 - ω²)`. -/
theorem edgeMod_eq_iff {L : ℕ} {e e' : Fin 3 × ℤ × ℤ} :
    edgeMod L e = edgeMod L e' ↔
      ∃ m n : ℤ, edgeEnds e' = (edgeEnds e).map
        (· + ((L * m : ℤ) * (1 - thirdRoot) + (L * n : ℤ) * (1 - thirdRoot ^ 2))) := by
  have hinj : Function.Injective edgeEnds := Set.injOn_univ.1 bijOn_edgeEnds.injOn
  simp only [map_edgeEnds, hinj.eq_iff, edgeMod, Prod.ext_iff,
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨fun ⟨h0, ⟨m, hm⟩, n, hn⟩ => ⟨m, n, h0.symm, by linarith, by linarith⟩,
    fun ⟨m, n, h0, hm, hn⟩ => ⟨h0.symm, ⟨m, by linarith⟩, n, by linarith⟩⟩

/-- The number of labels `τ` at three edges. -/
theorem ncard_three {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : α → Bool) :
    {e | (e = a ∨ e = b ∨ e = c) ∧ f e = true}.ncard =
      (f a).toNat + (f b).toNat + (f c).toNat := by
  classical
  have h : {e | (e = a ∨ e = b ∨ e = c) ∧ f e = true} =
      (({a, b, c} : Finset α).filter (f · = true) : Set α) := by
    ext e
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_insert (by simpa using hbc), Finset.sum_singleton, add_assoc]
  cases f a <;> cases f b <;> cases f c <;> rfl

/-- **The condition on the labels**: a labelling of the torus is admissible exactly when at no
point of the honeycomb lattice exactly one of the edges carries `τ`. -/
theorem isAdmissible_iff {L : ℕ} (c : Edge L → Bool) :
    IsAdmissible c ↔
      ∀ z ∈ honeycomb, {e | z ∈ edgeEnds e ∧ c (edgeMod L e) = true}.ncard ≠ 1 := by
  have hA (i j : ℤ) : {e | gridPoint (vertexA i j) ∈ edgeEnds e ∧ c (edgeMod L e) = true}.ncard =
      (c (0, i, j)).toNat + (c (1, i, j)).toNat + (c (2, i, j)).toNat := by
    simp only [gridPoint_vertexA_mem, snd_eq_iff]
    rw [ncard_three (by simp) (by simp) (by simp) fun e => c (edgeMod L e)]
    rfl
  have hB (i j : ℤ) :
      {e | gridPoint (vertexA i j + (1, 0)) ∈ edgeEnds e ∧ c (edgeMod L e) = true}.ncard =
        (c (0, i, j)).toNat + (c (1, i + 1, j)).toNat + (c (2, i, j + 1)).toNat := by
    simp only [gridPoint_vertexB_mem]
    rw [ncard_three (by simp) (by simp) (by simp) fun e => c (edgeMod L e)]
    simp [edgeMod]
  constructor
  · rintro h _ ⟨v, hv, rfl⟩
    simp only [Set.mem_ofPred_eq, Int.ModEq] at hv
    rcases (by omega : 3 ∣ v.1 + v.2 ∨ 3 ∣ (v.1 - 1) + v.2) with h0 | h0
    · obtain ⟨i, j, rfl⟩ := exists_vertexA h0
      rw [hA]
      exact of_decide_eq_true (h i j).1
    · obtain ⟨i, j, hij⟩ := exists_vertexA (v := (v.1 - 1, v.2)) h0
      obtain rfl : v = vertexA i j + (1, 0) := by rw [hij]; ext <;> simp
      rw [hB]
      exact of_decide_eq_true (h i j).2
  · intro h i j
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective j
    have h0 := sum_vertexA i j
    refine ⟨decide_eq_true ?_, decide_eq_true ?_⟩
    · rw [← hA]
      exact h _ ⟨_, by simp only [Set.mem_ofPred_eq, Int.ModEq]; omega, rfl⟩
    · have h1 := h _ ⟨vertexA i j + (1, 0), by
        simp only [Set.mem_ofPred_eq, Int.ModEq, Prod.fst_add, Prod.snd_add]; omega, rfl⟩
      rw [hB] at h1
      exact_mod_cast h1

/-- The centre `A(i, j) - ω` of the hexagon `(i, j)`. -/
def hexagonCentre (i j : ℤ) : ℂ := gridPoint (vertexA i j - (0, 1))

/-- The centres of the hexagons are the points of the triangular lattice outside the honeycomb. -/
theorem range_hexagonCentre :
    {z | ∃ i j, hexagonCentre i j = z} = Set.range gridPoint \ honeycomb := by
  ext z
  constructor
  · rintro ⟨i, j, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro ⟨v, hv, h⟩
    rw [hexagonCentre, gridPoint_injective.eq_iff] at h
    have h0 := sum_vertexA i j
    subst h
    simp only [Set.mem_ofPred_eq, Int.ModEq, Prod.fst_sub, Prod.snd_sub] at hv
    omega
  · rintro ⟨⟨v, rfl⟩, hv⟩
    have h : v.1 + v.2 ≡ 2 [ZMOD 3] := by
      by_contra h
      exact hv ⟨v, h, rfl⟩
    simp only [Int.ModEq] at h
    obtain ⟨i, j, hij⟩ := exists_vertexA (v := v + (0, 1)) (by
      simp only [Prod.fst_add, Prod.snd_add]; omega)
    exact ⟨i, j, by rw [hexagonCentre, hij, add_sub_cancel_right]⟩

/-- The edges around the centre of a hexagon. -/
theorem forall_dist_hexagonCentre_iff {i j : ℤ} {e : Fin 3 × ℤ × ℤ} :
    (∀ z ∈ edgeEnds e, dist z (hexagonCentre i j) = 1) ↔
      e = (0, i, j) ∨ e = (1, i + 1, j) ∨ e = (2, i + 1, j) ∨ e = (0, i + 1, j - 1) ∨
        e = (1, i + 1, j - 1) ∨ e = (2, i, j) := by
  obtain ⟨k, i', j'⟩ := e
  simp only [edgeEnds, Sym2.mem_iff, forall_eq_or_imp, forall_eq, hexagonCentre,
    dist_gridPoint_eq_one]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (i' = i + 1 ∧ j' = j) ∨ (i' = i ∧ j' = j) ∨ (i' = i + 1 ∧ j' = j - 1) := by
      obtain ⟨m, hm⟩ := eq_step_of_norm h1
      fin_cases m <;> simp [step, vertexA] at hm <;> omega
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h3 <;> fin_cases k <;>
      simp [step, vertexA] at h2 ⊢ <;> ring_nf at h2 <;> omega
  · rintro (h | h | h | h | h | h) <;> obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
    all_goals constructor <;> simp [step, vertexA] <;> ring

/-- **The plaquettes**: the six sides of the plaquette `(i, j)` are the edges around the centre of
a hexagon, and its `k`-th leg is the third edge at the corner between the sides `k` and
`k + 1`. -/
theorem exists_plaquette (L : ℕ) (i j : ℤ) :
    ∃ side leg : Fin 6 → Fin 3 × ℤ × ℤ,
      (∀ k, edgeMod L (side k) = plaquetteSide (i, j) k) ∧
      (∀ k, edgeMod L (leg k) = plaquetteLeg (i, j) k) ∧
      Set.BijOn side Set.univ {e | ∀ z ∈ edgeEnds e, dist z (hexagonCentre i j) = 1} ∧
      ∀ k, ∃ z, {e | z ∈ edgeEnds e} = {side k, side (k + 1), leg k} := by
  refine ⟨![(0, i, j), (1, i + 1, j), (2, i + 1, j), (0, i + 1, j - 1), (1, i + 1, j - 1),
    (2, i, j)], ![(2, i, j + 1), (0, i + 1, j), (1, i + 2, j - 1), (2, i + 1, j - 1),
    (0, i, j - 1), (1, i, j)], fun k => ?_, fun k => ?_, ⟨fun k _ => ?_, fun k _ l _ h => ?_,
    fun e he => ?_⟩, fun k => ?_⟩
  · fin_cases k <;> simp [edgeMod, plaquetteSide]
  · fin_cases k <;> simp [edgeMod, plaquetteLeg]
  · rw [Set.mem_ofPred_eq, forall_dist_hexagonCentre_iff]
    fin_cases k <;> simp
  · have hj : j ≠ j - 1 := by omega
    fin_cases k <;> fin_cases l <;> simp_all
  · rw [Set.mem_ofPred_eq, forall_dist_hexagonCentre_iff] at he
    obtain rfl | rfl | rfl | rfl | rfl | rfl := he
    exacts [⟨0, trivial, rfl⟩, ⟨1, trivial, rfl⟩, ⟨2, trivial, rfl⟩, ⟨3, trivial, rfl⟩,
      ⟨4, trivial, rfl⟩, ⟨5, trivial, rfl⟩]
  · refine ⟨![gridPoint (vertexA i j + (1, 0)), gridPoint (vertexA (i + 1) j),
      gridPoint (vertexA (i + 1) (j - 1) + (1, 0)), gridPoint (vertexA (i + 1) (j - 1)),
      gridPoint (vertexA i (j - 1) + (1, 0)), gridPoint (vertexA i j)] k, ?_⟩
    ext e
    fin_cases k <;>
      simp [gridPoint_vertexA_mem, gridPoint_vertexB_mem, snd_eq_iff, add_assoc,
        one_add_one_eq_two] <;> tauto

end Checks.YangLee
