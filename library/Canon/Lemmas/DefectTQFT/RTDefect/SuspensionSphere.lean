/-
The 3-sphere triangulated as the suspension of a tetrahedral 2-sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.RadialSphere

/-!
# The suspended tetrahedron as a triangulation of the round 3-sphere

The vertices `0, 1, 2, 3` are those of the tetrahedron around the origin of `ℝ³ × 0` and `4`, `5`
the poles `(0, ±1)`.  The radial projection triangulates the round 3-sphere, of class `C¹`, with
the equator as a subcomplex, and a tetrahedron is positive when its vectors have positive
determinant.

## Main definitions

* `DefectTQFT.RTDefect.SuspensionSphere.triangulation`: this triangulation.
* `DefectTQFT.RTDefect.SuspensionSphere.coordDet s`: the determinant of four of the vertices.
-/

open Module AbstractSimplicialComplex

noncomputable section

namespace DefectTQFT.RTDefect.SuspensionSphere

open RadialSphere

/-- The coordinates of the vertices. -/
def coord : Fin 4 → Fin 6 → ℤ :=
  ![![-1, 1, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0], ![-1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, -1]]

/-- The vertices. -/
def vertex (j : Fin 6) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i => (coord i j : ℝ)

/-- The determinant of the vertices of an ordered tetrahedron, as an integer. -/
def coordDet (s : Fin 4 → Fin 6) : ℤ :=
  (Matrix.of fun i j : Fin 4 => coord i (s j)).det

/-- It is the determinant of the vectors. -/
theorem det_vertex_comp (s : Fin 4 → Fin 6) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (vertex ∘ s) = (coordDet s : ℝ) := by
  rw [coordDet, ← eq_intCast (Int.castRingHom ℝ), RingHom.map_det, Basis.det_apply]
  congr 1

/-- The coordinates of the point with given weights. -/
theorem point_coord (y : Fin 6 → ℝ) :
    point vertex y 0 = y 1 - y 0 ∧ point vertex y 1 = y 2 - y 0 ∧
      point vertex y 2 = y 3 - y 0 ∧ point vertex y 3 = y 4 - y 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [point_apply, Fin.sum_univ_six, vertex, PiLp.add_apply, PiLp.smul_apply] <;>
    simp [coord] <;> ring

/-- A combination that vanishes, with a vanishing coefficient on the equator and at a pole, has
all its coefficients zero. -/
theorem eq_zero_of_point_eq_zero {w : Fin 6 → ℝ} (h : point vertex w = 0)
    (he : w 0 = 0 ∨ w 1 = 0 ∨ w 2 = 0 ∨ w 3 = 0) (hp : w 4 = 0 ∨ w 5 = 0) : w = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := point_coord w
  rw [h] at h0 h1 h2 h3
  simp only [PiLp.zero_apply] at h0 h1 h2 h3
  have e0 : w 0 = 0 := by rcases he with e | e | e | e <;> linarith
  have e4 : w 4 = 0 := by rcases hp with e | e <;> linarith
  funext j
  fin_cases j <;> simp <;> linarith

/-- The suspension of the boundary of the tetrahedron. -/
def complex : AbstractSimplicialComplex (Fin 6) where
  faces := {s | s.Nonempty ∧ ¬ ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ s ∧
    ¬ ({4, 5} : Finset (Fin 6)) ⊆ s}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, fun h => hs.2.1 (h.trans hts), fun h => hs.2.2 (h.trans hts)⟩⟩
  singleton_mem := by decide

/-- The points of the realisation. -/
theorem mem_stdRealization_iff {y : Fin 6 → ℝ} :
    y ∈ complex.stdRealization ↔ y ∈ stdSimplex ℝ (Fin 6) ∧
      (y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0 ∨ y 3 = 0) ∧ (y 4 = 0 ∨ y 5 = 0) := by
  constructor
  · intro hy
    obtain ⟨s, ⟨-, he, hp⟩, hy1, hy2⟩ := Set.mem_iUnion₂.1 hy
    refine ⟨hy1, ?_, ?_⟩
    · by_contra h
      simp only [not_or] at h
      exact he (by
        intro i hi
        by_contra his
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        exacts [h.1 (hy2 _ his), h.2.1 (hy2 _ his), h.2.2.1 (hy2 _ his), h.2.2.2 (hy2 _ his)])
    · by_contra h
      simp only [not_or] at h
      exact hp (by
        intro i hi
        by_contra his
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        exacts [h.1 (hy2 _ his), h.2 (hy2 _ his)])
  · rintro ⟨hy, he, hp⟩
    obtain ⟨a, ha, hya⟩ : ∃ a ∈ ({0, 1, 2, 3} : Finset (Fin 6)), y a = 0 := by
      rcases he with h | h | h | h <;> exact ⟨_, by decide, h⟩
    obtain ⟨b, hb, hyb⟩ : ∃ b ∈ ({4, 5} : Finset (Fin 6)), y b = 0 := by
      rcases hp with h | h <;> exact ⟨_, by decide, h⟩
    refine Set.mem_iUnion₂.2 ⟨Finset.univ \ {a, b}, ⟨?_, ?_, ?_⟩, hy, fun i hi => ?_⟩
    · exact Finset.sdiff_nonempty.2 fun h => absurd (Finset.card_le_card h)
        (by simpa using Nat.lt_of_le_of_lt Finset.card_le_two (by norm_num : 2 < 6))
    · exact fun h => by simpa using h ha
    · exact fun h => by simpa using h hb
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_insert,
        Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption

/-- The suspension is radial. -/
theorem isRadial : IsRadial vertex complex where
  kernel s hs w hz hw := by
    refine eq_zero_of_point_eq_zero hw ?_ ?_
    · by_contra h
      simp only [not_or] at h
      exact hs.2.1 (by
        intro i hi
        by_contra his
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        exacts [h.1 (hz _ his), h.2.1 (hz _ his), h.2.2.1 (hz _ his), h.2.2.2 (hz _ his)])
    · by_contra h
      simp only [not_or] at h
      exact hs.2.2 (by
        intro i hi
        by_contra his
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        exacts [h.1 (hz _ his), h.2 (hz _ his)])
  injective y hy z hz c hc h := by
    obtain ⟨hy1, he, hp⟩ := mem_stdRealization_iff.1 hy
    obtain ⟨hz1, he', hp'⟩ := mem_stdRealization_iff.1 hz
    obtain ⟨a0, a1, a2, a3⟩ := point_coord y
    obtain ⟨b0, b1, b2, b3⟩ := point_coord z
    simp only [h, map_smul, PiLp.smul_apply, smul_eq_mul, b0, b1, b2, b3] at a0 a1 a2 a3
    have p := hy1.1
    have q : ∀ i, 0 ≤ c * z i := fun i => mul_nonneg hc.le (hz1.1 i)
    have he'' : c * z 0 = 0 ∨ c * z 1 = 0 ∨ c * z 2 = 0 ∨ c * z 3 = 0 := by
      rcases he' with e | e | e | e <;> simp [e]
    have hp'' : c * z 4 = 0 ∨ c * z 5 = 0 := by rcases hp' with e | e <;> simp [e]
    have e0 : y 0 = c * z 0 := by
      apply le_antisymm
      · rcases he with e | e | e | e <;> linarith [q 0, q 1, q 2, q 3]
      · rcases he'' with e | e | e | e <;> linarith [p 0, p 1, p 2, p 3]
    have e4 : y 4 = c * z 4 := by
      apply le_antisymm
      · rcases hp with e | e <;> linarith [q 4, q 5]
      · rcases hp'' with e | e <;> linarith [p 4, p 5]
    funext j
    fin_cases j <;> simp <;> linarith
  surjective u hu := by
    set m : ℝ := min (min (u 0) (u 1)) (min (u 2) 0) with hm
    set d : Fin 6 → ℝ := ![-m, u 0 - m, u 1 - m, u 2 - m, max (u 3) 0, max (-u 3) 0]
    have m0 : m ≤ u 0 := (min_le_left _ _).trans (min_le_left _ _)
    have m1 : m ≤ u 1 := (min_le_left _ _).trans (min_le_right _ _)
    have m2 : m ≤ u 2 := (min_le_right _ _).trans (min_le_left _ _)
    have m3 : m ≤ 0 := (min_le_right _ _).trans (min_le_right _ _)
    have hd : ∀ j, 0 ≤ d j := by
      intro j
      fin_cases j <;> simp [d] <;> linarith
    have he : d 0 = 0 ∨ d 1 = 0 ∨ d 2 = 0 ∨ d 3 = 0 := by
      rcases min_choice (min (u 0) (u 1)) (min (u 2) 0) with h | h <;>
        rw [h] at hm
      · rcases min_choice (u 0) (u 1) with h' | h' <;> rw [h'] at hm <;>
          simp [d, hm]
      · rcases min_choice (u 2) 0 with h' | h' <;> rw [h'] at hm <;>
          simp [d, hm]
    have hp : d 4 = 0 ∨ d 5 = 0 := by
      rcases le_total (u 3) 0 with h | h <;> simp [d, h]
    have hpu : point vertex d = u := by
      obtain ⟨h0, h1, h2, h3⟩ := point_coord d
      ext i
      fin_cases i
      · exact h0.trans (by simp [d])
      · exact h1.trans (by simp [d])
      · exact h2.trans (by simp [d])
      · exact h3.trans (by simp [d, max_zero_sub_max_neg_zero_eq_self])
    set S := ∑ j, d j
    have hS : 0 < S := by
      refine (Finset.sum_nonneg fun j _ => hd j).lt_of_ne fun h => hu ?_
      rw [← hpu, show d = 0 from funext fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hd j).1 h.symm j (Finset.mem_univ j), map_zero]
    refine ⟨S⁻¹ • d, mem_stdRealization_iff.2 ⟨⟨fun j => ?_, ?_⟩, ?_, ?_⟩, S, hS, ?_⟩
    · simpa using mul_nonneg (inv_nonneg.2 hS.le) (hd j)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hS.ne'
    · simpa [hS.ne'] using he
    · simpa [hS.ne'] using hp
    · rw [map_smul, hpu, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]

/-- The triangulation of the sphere charted over the half-space. -/
def triangulation : TriangulationB (Manifold.OverHalfSpace 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  isRadial.triangulation

end DefectTQFT.RTDefect.SuspensionSphere

end
