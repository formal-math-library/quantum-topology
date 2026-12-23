/-
The 3-sphere triangulated as the boundary of a tetrahedron times an interval.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.RadialSphere

/-!
# The boundary of a tetrahedron times an interval

The vertices `2a` and `2a + 1` are the vertex `a` of a tetrahedron around the origin of `ℝ³`, at
the heights `-1` and `1`.  The sides of the prism are cut by the staircase: a simplex joins lower
vertices to upper ones of no smaller number.  Radial projection triangulates the round 3-sphere
by this complex, with both ends as tetrahedra.

## Main definitions

* `DefectTQFT.RTDefect.SlabSphere.complex`, `DefectTQFT.RTDefect.SlabSphere.vertex`.
-/

open AbstractSimplicialComplex

noncomputable section

namespace DefectTQFT.RTDefect.SlabSphere

open RadialSphere

/-- The coordinates of the vertices. -/
def coord : Fin 4 → Fin 8 → ℤ :=
  ![![-1, -1, 1, 1, 0, 0, 0, 0], ![-1, -1, 0, 0, 1, 1, 0, 0], ![-1, -1, 0, 0, 0, 0, 1, 1],
    ![-1, 1, -1, 1, -1, 1, -1, 1]]

/-- The vertices. -/
def vertex (j : Fin 8) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i => (coord i j : ℝ)

/-- The determinant of the vertices of an ordered tetrahedron, as an integer. -/
def coordDet (s : Fin 4 → Fin 8) : ℤ :=
  (Matrix.of fun i j : Fin 4 => coord i (s j)).det

/-- It is the determinant of the vectors. -/
theorem det_vertex_comp (s : Fin 4 → Fin 8) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (vertex ∘ s) = (coordDet s : ℝ) := by
  rw [coordDet, ← eq_intCast (Int.castRingHom ℝ), RingHom.map_det, Module.Basis.det_apply]
  congr 1

/-- The coordinates of the point with given weights. -/
theorem point_coord (y : Fin 8 → ℝ) :
    point vertex y 0 = y 2 + y 3 - y 0 - y 1 ∧ point vertex y 1 = y 4 + y 5 - y 0 - y 1 ∧
      point vertex y 2 = y 6 + y 7 - y 0 - y 1 ∧
      point vertex y 3 = y 1 + y 3 + y 5 + y 7 - y 0 - y 2 - y 4 - y 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [point_apply, Fin.sum_univ_eight, vertex, PiLp.add_apply, PiLp.smul_apply] <;>
    simp [coord] <;> ring

/-- The conditions on the support of a weight: the staircase, and a missing vertex of the
tetrahedron or one end only. -/
def IsSupported (p : Fin 8 → Prop) : Prop :=
  (¬ (p 2 ∧ p 1) ∧ ¬ (p 4 ∧ p 1) ∧ ¬ (p 6 ∧ p 1) ∧ ¬ (p 4 ∧ p 3) ∧ ¬ (p 6 ∧ p 3) ∧
      ¬ (p 6 ∧ p 5)) ∧
    ((¬ p 0 ∧ ¬ p 1) ∨ (¬ p 2 ∧ ¬ p 3) ∨ (¬ p 4 ∧ ¬ p 5) ∨ (¬ p 6 ∧ ¬ p 7) ∨
      (¬ p 0 ∧ ¬ p 2 ∧ ¬ p 4 ∧ ¬ p 6) ∨ (¬ p 1 ∧ ¬ p 3 ∧ ¬ p 5 ∧ ¬ p 7))

theorem IsSupported.mono {p q : Fin 8 → Prop} (h : IsSupported p) (hpq : ∀ i, q i → p i) :
    IsSupported q := by
  obtain ⟨⟨a, b, c, d, e, f⟩, g⟩ := h
  refine ⟨⟨fun h => a ⟨hpq _ h.1, hpq _ h.2⟩, fun h => b ⟨hpq _ h.1, hpq _ h.2⟩,
    fun h => c ⟨hpq _ h.1, hpq _ h.2⟩, fun h => d ⟨hpq _ h.1, hpq _ h.2⟩,
    fun h => e ⟨hpq _ h.1, hpq _ h.2⟩, fun h => f ⟨hpq _ h.1, hpq _ h.2⟩⟩, ?_⟩
  have n : ∀ i, ¬ p i → ¬ q i := fun i hi h => hi (hpq i h)
  rcases g with g | g | g | g | g | g
  · exact Or.inl ⟨n _ g.1, n _ g.2⟩
  · exact Or.inr (Or.inl ⟨n _ g.1, n _ g.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨n _ g.1, n _ g.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n _ g.1, n _ g.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n _ g.1, n _ g.2.1, n _ g.2.2.1, n _ g.2.2.2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n _ g.1, n _ g.2.1, n _ g.2.2.1, n _ g.2.2.2⟩))))

/-- The complex. -/
def complex : AbstractSimplicialComplex (Fin 8) where
  faces := {s | s.Nonempty ∧ IsSupported (· ∈ s)}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.mono fun _ h => hts h⟩⟩
  singleton_mem := by
    intro v
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    revert v
    unfold IsSupported
    decide

/-- The points of the realisation. -/
theorem mem_stdRealization_iff {y : Fin 8 → ℝ} :
    y ∈ complex.stdRealization ↔ y ∈ stdSimplex ℝ (Fin 8) ∧ IsSupported fun i => y i ≠ 0 := by
  classical
  constructor
  · intro hy
    obtain ⟨s, ⟨-, hs⟩, hy1, hy2⟩ := Set.mem_iUnion₂.1 hy
    exact ⟨hy1, hs.mono fun i hi => not_not.1 fun his => hi (hy2 i his)⟩
  · rintro ⟨hy, hs⟩
    refine Set.mem_iUnion₂.2 ⟨Finset.univ.filter fun i => y i ≠ 0, ⟨?_, ?_⟩, hy, fun i hi => ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
        by_contra h
        simp only [not_exists, not_not] at h
        simpa [h] using hy.2
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    · exact hs.mono fun i hi => (Finset.mem_filter.1 hi).2
    · simpa using hi

/-- A weight on one simplex with vanishing point vanishes. -/
theorem eq_zero_of_point_eq_zero {w : Fin 8 → ℝ} (hw : IsSupported fun i => w i ≠ 0)
    (h : point vertex w = 0) : w = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := point_coord w
  rw [h] at h0 h1 h2 h3
  simp only [PiLp.zero_apply] at h0 h1 h2 h3
  obtain ⟨⟨a, b, c, d, e, f⟩, g⟩ := hw
  simp only [not_and_or, not_not] at a b c d e f g
  have hb : w 0 + w 1 = 0 := by
    rcases g with g | g | g | g | g | g
    iterate 4 linarith [g.1, g.2]
    all_goals linarith [g.1, g.2.1, g.2.2.1, g.2.2.2]
  have e1 : w 1 = 0 := by
    rcases a with a | a <;> [skip; exact a]
    rcases b with b | b <;> [skip; exact b]
    rcases c with c | c <;> [skip; exact c]
    linarith
  have e3 : w 3 = 0 := by
    rcases d with d | d <;> [skip; exact d]
    rcases e with e | e <;> [skip; exact e]
    linarith
  have e5 : w 5 = 0 := by
    rcases f with f | f <;> [skip; exact f]
    linarith
  funext j
  fin_cases j <;> simp <;> linarith

/-- The prism is radial. -/
theorem isRadial : IsRadial vertex complex where
  kernel s hs w hw := eq_zero_of_point_eq_zero
    (hs.2.mono fun i hi => not_not.1 fun his => hi (hw i his))
  injective y hy z hz c hc h := by
    obtain ⟨⟨p, -⟩, ⟨a, b, c', d, e, f⟩, g⟩ := mem_stdRealization_iff.1 hy
    obtain ⟨⟨q, -⟩, hz'⟩ := mem_stdRealization_iff.1 hz
    obtain ⟨⟨a', b', c'', d', e', f'⟩, g'⟩ :=
      hz'.mono (q := fun i => (c • z) i ≠ 0) fun i hi h0 => hi (by simp [h0])
    obtain ⟨u0, u1, u2, u3⟩ := point_coord y
    obtain ⟨v0, v1, v2, v3⟩ := point_coord (c • z)
    rw [h, v0] at u0
    rw [h, v1] at u1
    rw [h, v2] at u2
    rw [h, v3] at u3
    have r : ∀ i, 0 ≤ (c • z) i := fun i => by simpa using mul_nonneg hc.le (q i)
    generalize c • z = x at *
    clear h v0 v1 v2 v3 hz'
    simp only [not_and_or, not_not] at a b c' d e f g a' b' c'' d' e' f' g'
    have hb : y 0 + y 1 = x 0 + x 1 := by
      apply le_antisymm
      · rcases g with g | g | g | g | g | g
        iterate 4 linarith [g.1, g.2, r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7]
        all_goals linarith [g.1, g.2.1, g.2.2.1, g.2.2.2, r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7]
      · rcases g' with g | g | g | g | g | g
        iterate 4 linarith [g.1, g.2, p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7]
        all_goals linarith [g.1, g.2.1, g.2.2.1, g.2.2.2, p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7]
    have e1 : y 1 = x 1 := by
      apply le_antisymm
      · rcases a with a | a <;> [skip; linarith [r 1]]
        rcases b with b | b <;> [skip; linarith [r 1]]
        rcases c' with c' | c' <;> [skip; linarith [r 1]]
        linarith [r 2, r 4, r 6]
      · rcases a' with a | a <;> [skip; linarith [p 1]]
        rcases b' with b | b <;> [skip; linarith [p 1]]
        rcases c'' with c' | c' <;> [skip; linarith [p 1]]
        linarith [p 2, p 4, p 6]
    have e3 : y 3 = x 3 := by
      apply le_antisymm
      · rcases d with d | d <;> [skip; linarith [r 3]]
        rcases e with e | e <;> [skip; linarith [r 3]]
        linarith [r 4, r 6]
      · rcases d' with d | d <;> [skip; linarith [p 3]]
        rcases e' with e | e <;> [skip; linarith [p 3]]
        linarith [p 4, p 6]
    have e5 : y 5 = x 5 := by
      apply le_antisymm
      · rcases f with f | f <;> [skip; linarith [r 5]]
        linarith [r 6]
      · rcases f' with f | f <;> [skip; linarith [p 5]]
        linarith [p 6]
    funext j
    fin_cases j <;> simp <;> linarith
  surjective u hu := by
    set m : ℝ := min (min (u 0) (u 1)) (min (u 2) 0) with hm
    have m0 : m ≤ u 0 := (min_le_left _ _).trans (min_le_left _ _)
    have m1 : m ≤ u 1 := (min_le_left _ _).trans (min_le_right _ _)
    have m2 : m ≤ u 2 := (min_le_right _ _).trans (min_le_left _ _)
    have m3 : m ≤ 0 := (min_le_right _ _).trans (min_le_right _ _)
    set k : ℝ := max 0 ((|u 3| - (u 0 + u 1 + u 2 - 4 * m)) / 4) with hk
    have k0 : 0 ≤ k := le_max_left _ _
    have k1 : |u 3| - (u 0 + u 1 + u 2 - 4 * m) ≤ 4 * k := by
      linarith [le_max_right 0 ((|u 3| - (u 0 + u 1 + u 2 - 4 * m)) / 4)]
    set b0 := k - m with hb0
    set b1 := u 0 - m + k with hb1
    set b2 := u 1 - m + k with hb2
    set b3 := u 2 - m + k with hb3
    set τ := (u 3 + (b0 + b1 + b2 + b3)) / 2 with hτ
    have t0 : 0 ≤ τ := by linarith [neg_abs_le (u 3)]
    have t1 : τ ≤ b0 + b1 + b2 + b3 := by linarith [le_abs_self (u 3)]
    set w3 := min b3 τ with hw3
    set w2 := min b2 (τ - w3) with hw2
    set w1 := min b1 (τ - w3 - w2) with hw1
    set w0 := τ - w3 - w2 - w1 with hw0
    set d : Fin 8 → ℝ := ![b0 - w0, w0, b1 - w1, w1, b2 - w2, w2, b3 - w3, w3]
    have l3 : 0 ≤ w3 := le_min (by linarith) t0
    have l2 : 0 ≤ w2 := le_min (by linarith) (by linarith [min_le_right b3 τ])
    have l1 : 0 ≤ w1 := le_min (by linarith) (by linarith [min_le_right b2 (τ - w3)])
    have l0 : 0 ≤ w0 := by linarith [min_le_right b1 (τ - w3 - w2)]
    have r3 : w3 ≤ b3 := min_le_left _ _
    have r2 : w2 ≤ b2 := min_le_left _ _
    have r1 : w1 ≤ b1 := min_le_left _ _
    have c3 : w3 = b3 ∨ w3 = τ := min_choice _ _
    have c2 : w2 = b2 ∨ w2 = τ - w3 := min_choice _ _
    have c1 : w1 = b1 ∨ w1 = τ - w3 - w2 := min_choice _ _
    have r0 : w0 ≤ b0 := by rcases c3 with c3 | c3 <;> rcases c2 with c2 | c2 <;>
      rcases c1 with c1 | c1 <;> linarith
    have hd : ∀ j, 0 ≤ d j := by
      intro j
      fin_cases j <;> simp [d] <;> linarith
    have hs : IsSupported fun i => d i ≠ 0 := by
      simp only [IsSupported, not_and_or, not_not]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rcases c1 with c | c
        · exact Or.inl (by simp [d]; linarith)
        · exact Or.inr (by simp [d]; linarith)
      · rcases c2 with c | c
        · exact Or.inl (by simp [d]; linarith)
        · exact Or.inr (by simp [d]; linarith)
      · rcases c3 with c | c
        · exact Or.inl (by simp [d]; linarith)
        · exact Or.inr (by simp [d]; linarith)
      · rcases c2 with c | c
        · exact Or.inl (by simp [d]; linarith)
        · exact Or.inr (by simp [d]; linarith)
      · rcases c3 with c | c
        · exact Or.inl (by simp [d]; linarith)
        · exact Or.inr (by simp [d]; linarith)
      · rcases c3 with c | c
        · exact Or.inl (by simp [d]; linarith)
        · exact Or.inr (by simp [d]; linarith)
      · rcases max_choice 0 ((|u 3| - (u 0 + u 1 + u 2 - 4 * m)) / 4) with hk' | hk' <;>
          rw [← hk] at hk'
        · rcases min_choice (min (u 0) (u 1)) (min (u 2) 0) with h | h <;> rw [← hm] at h
          · rcases min_choice (u 0) (u 1) with h' | h' <;> rw [h'] at h
            · exact Or.inr (Or.inl ⟨by simp [d]; linarith, by simp [d]; linarith⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by simp [d]; linarith, by simp [d]; linarith⟩))
          · rcases min_choice (u 2) 0 with h' | h' <;> rw [h'] at h
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [d]; linarith, by simp [d]; linarith⟩)))
            · exact Or.inl ⟨by simp [d]; linarith, by simp [d]; linarith⟩
        · rcases abs_choice (u 3) with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [d]; linarith,
              by simp [d]; linarith, by simp [d]; linarith, by simp [d]; linarith⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [d]; linarith,
              by simp [d]; linarith, by simp [d]; linarith, by simp [d]; linarith⟩))))
    have hp : point vertex d = u := by
      obtain ⟨h0, h1, h2, h3⟩ := point_coord d
      ext i
      fin_cases i
      · exact h0.trans (by simp [d]; linarith)
      · exact h1.trans (by simp [d]; linarith)
      · exact h2.trans (by simp [d]; linarith)
      · exact h3.trans (by simp [d]; linarith)
    set S := ∑ j, d j
    have hS : 0 < S := by
      refine (Finset.sum_nonneg fun j _ => hd j).lt_of_ne fun h => hu ?_
      rw [← hp, show d = 0 from funext fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hd j).1 h.symm j (Finset.mem_univ j), map_zero]
    refine ⟨S⁻¹ • d, mem_stdRealization_iff.2 ⟨⟨fun j => ?_, ?_⟩, hs.mono fun i hi h0 => hi ?_⟩,
      S, hS, ?_⟩
    · simpa using mul_nonneg (inv_nonneg.2 hS.le) (hd j)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hS.ne'
    · simp [h0]
    · rw [map_smul, hp, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]

/-- The triangulation of the sphere charted over the half-space. -/
def triangulation : TriangulationB (Manifold.OverHalfSpace 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  isRadial.triangulation

end DefectTQFT.RTDefect.SlabSphere

end
