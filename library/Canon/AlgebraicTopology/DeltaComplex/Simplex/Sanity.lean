import Canon.AlgebraicTopology.DeltaComplex.Simplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Canon.Aliases.AlgebraA

open Finset Affine

namespace SimplexSanity

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The corner points `0, e₀, …, e_{m-1}` of `ℝᵐ`. -/
noncomputable def corner (m : ℕ) : Fin (m + 1) → Fin m → ℝ :=
  Fin.cons 0 fun i ↦ Pi.single i 1

/-- The corner points of `ℝᵐ` are affinely independent. -/
theorem affineIndependent_corner (m : ℕ) : AffineIndependent ℝ (corner m) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
  have h : (fun i : {x : Fin (m + 1) // x ≠ 0} ↦ corner m i -ᵥ corner m 0) =
      (Pi.basisFun ℝ (Fin m)) ∘ fun i ↦ i.1.pred i.2 := by
    funext ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    simp [corner]
  rw [h]
  exact (Pi.basisFun ℝ (Fin m)).linearIndependent.comp _
    fun a b hab ↦ Subtype.ext (Fin.pred_inj.1 hab)

/-- Test (`ht-def-simplex`): the triangle `0, e₀, e₁` of `ℝ²` is a 2-simplex and the tetrahedron
`0, e₀, e₁, e₂` of `ℝ³` is a 3-simplex; the collinear points `0, e₀, 2e₀` are not the vertices of
a 2-simplex. -/
theorem simplex_oracle :
    (∃ s : Simplex ℝ (Fin 2 → ℝ) 2, s.points = corner 2) ∧
      (∃ s : Simplex ℝ (Fin 3 → ℝ) 3, s.points = corner 3) ∧
      ¬∃ s : Simplex ℝ (Fin 2 → ℝ) 2, s.points = ![0, Pi.single 0 1, Pi.single 0 2] := by
  refine ⟨⟨⟨_, affineIndependent_corner 2⟩, rfl⟩, ⟨⟨_, affineIndependent_corner 3⟩, rfl⟩, ?_⟩
  rintro ⟨s, hs⟩
  have hi := s.independent
  rw [hs, affineIndependent_iff_not_collinear_set] at hi
  apply hi
  rw [collinear_iff_of_mem (p₀ := (0 : Fin 2 → ℝ)) (by simp)]
  refine ⟨Pi.single 0 1, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, ?_⟩⟩
  ext i
  fin_cases i <;> simp

/-- Degenerate case (`ht-def-simplex`): a `0`-simplex `[v₀]` is its single vertex, i.e. the
smallest convex set containing `v₀` is `{v₀}`. -/
theorem closedInterior_zero (s : Simplex ℝ P 0) : s.closedInterior = {s.points 0} :=
  s.closedInterior_eq_singleton

/-- Test (`ht-def-face-of-a-simplex`): the faces of a 2-simplex `[v₀, v₁, v₂]` are the edges
`[v₁, v₂]`, `[v₀, v₂]` and `[v₀, v₁]`, each with the vertex order of `[v₀, v₁, v₂]`. -/
theorem faceOpposite_oracle (s : Simplex ℝ P 2) :
    (s.faceOpposite 0).points = ![s.points 1, s.points 2] ∧
      (s.faceOpposite 1).points = ![s.points 0, s.points 2] ∧
      (s.faceOpposite 2).points = ![s.points 0, s.points 1] := by
  have key : ∀ (i : Fin 3) (j : Fin 2), (s.faceOpposite i).points j = s.points (i.succAbove j) :=
    fun i j ↦ s.faceOpposite_point_eq_point_succAbove i j
  refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_, funext fun j ↦ ?_⟩ <;>
    refine (key _ j).trans ?_ <;> fin_cases j <;> rfl

/-- Degenerate case (`ht-def-face-of-a-simplex`): a `0`-simplex `[v₀]` has no face, since the
index condition `n ≠ 0` of `faceOpposite` fails for `n = 0`, and every subsimplex of `[v₀]`
spanned by a nonempty set of vertices is the `0`-simplex `[v₀]` itself. -/
theorem face_zero (s : Simplex ℝ P 0) :
    ¬NeZero (0 : ℕ) ∧ ∀ (fs : Finset (Fin 1)) (m : ℕ) (h : #fs = m + 1),
      m = 0 ∧ Set.range (s.face h).points = {s.points 0} := by
  refine ⟨fun h ↦ h.out rfl, fun fs m h ↦ ⟨?_, ?_⟩⟩
  · have := Finset.card_le_univ fs
    simp at this
    omega
  · ext p
    simp only [Set.mem_range, Set.mem_singleton_iff, Simplex.face_points]
    constructor
    · rintro ⟨j, rfl⟩
      rw [Subsingleton.elim (fs.orderEmbOfFin h j) 0]
    · rintro rfl
      exact ⟨⟨0, by omega⟩, by rw [Subsingleton.elim (fs.orderEmbOfFin h _) 0]⟩

/-- Non-instance (`ht-def-face-of-a-simplex`): the deleted vertex `vᵢ` is not a vertex of the
face `[v₀, …, v̂ᵢ, …, vₙ]` opposite it. -/
theorem point_notMem_range_faceOpposite {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (i : Fin (n + 1)) : s.points i ∉ Set.range (s.faceOpposite i).points := by
  rw [Simplex.range_faceOpposite_points]
  rintro ⟨j, hj, h⟩
  exact hj (s.independent.injective h)

/-- The standard `n`-simplex as an `n`-simplex of `ℝⁿ⁺¹`, with vertices the standard
basis vectors `e₀, …, eₙ` in their order. -/
noncomputable def standard (n : ℕ) : Simplex ℝ (Fin (n + 1) → ℝ) n :=
  ⟨Pi.basisFun ℝ (Fin (n + 1)), (Pi.basisFun ℝ (Fin (n + 1))).linearIndependent.affineIndependent⟩

/-- Characterisation: the canonical homeomorphism `Δⁿ → [v₀, …, vₙ]` sends the `i`-th vertex `eᵢ`
of `Δⁿ` to the `i`-th vertex `vᵢ` (it preserves the order of the vertices). -/
theorem stdSimplexHomeomorph_vertex {n : ℕ} (s : Simplex ℝ P n) (i : Fin (n + 1)) :
    (s.stdSimplexHomeomorph (stdSimplex.vertex i) : P) = s.points i :=
  univ.affineCombination_piSingle (k := ℝ) s.points (mem_univ i)

/-- Characterisation: the barycentric coordinates of the vertex `vᵢ` are `eᵢ = (0, …, 1, …, 0)`,
with the `1` in place `i`. -/
theorem barycentricCoords_vertex {n : ℕ} (s : Simplex ℝ P n) (i : Fin (n + 1)) :
    s.barycentricCoords ⟨s.points i, s.point_mem_closedInterior i⟩ = stdSimplex.vertex i := by
  rw [Simplex.barycentricCoords, Homeomorph.symm_apply_eq]
  exact Subtype.ext (stdSimplexHomeomorph_vertex s i).symm

/-- Test (`ht-con-barycentric-coordinates`): the midpoint of the edge `[v₀, v₁]` lies on it and
has barycentric coordinates `(1/2, 1/2)`. -/
theorem barycentricCoords_midpoint (s : Simplex ℝ P 1) :
    ∃ h : midpoint ℝ (s.points 0) (s.points 1) ∈ s.closedInterior,
      ⇑(s.barycentricCoords ⟨_, h⟩) = ![1 / 2, 1 / 2] := by
  have ht : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ stdSimplex ℝ (Fin 2) := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]
      norm_num
  have hm : (s.stdSimplexHomeomorph ⟨_, ht⟩ : P) = midpoint ℝ (s.points 0) (s.points 1) := by
    show univ.affineCombination ℝ s.points ![1 / 2, 1 / 2] = _
    rw [univ.affineCombination_apply_eq_lineMap_sum (k := ℝ) _ _ (s.points 0) (s.points 1) {1}
      ht.2 (by simp) (by intro i hi; fin_cases i <;> simp_all)]
    simp [midpoint]
  have hmem : midpoint ℝ (s.points 0) (s.points 1) ∈ s.closedInterior :=
    hm ▸ (s.stdSimplexHomeomorph ⟨_, ht⟩).2
  refine ⟨hmem, ?_⟩
  have hc : s.barycentricCoords ⟨_, hmem⟩ = ⟨_, ht⟩ := by
    rw [Simplex.barycentricCoords, Homeomorph.symm_apply_eq]
    exact Subtype.ext hm.symm
  rw [hc]
  rfl

/-- Agreement: for the standard simplex `[e₀, …, eₙ]` of `ℝⁿ⁺¹` the canonical homeomorphism is the
inclusion `Δⁿ ⊆ ℝⁿ⁺¹`, so the barycentric coordinates of a point of `Δⁿ` are its coordinates. -/
theorem stdSimplexHomeomorph_standard (n : ℕ) (t : stdSimplex ℝ (Fin (n + 1))) :
    ((standard n).stdSimplexHomeomorph t : Fin (n + 1) → ℝ) = t := by
  show univ.affineCombination ℝ (Pi.basisFun ℝ (Fin (n + 1))) t.1 = t.1
  rw [univ.affineCombination_eq_linear_combination _ _ t.2.2]
  simpa using (Pi.basisFun ℝ (Fin (n + 1))).sum_repr t.1

/-- Characterisation (`ht-def-boundary-of-a-simplex`): a point of `Δⁿ` lies on `∂Δⁿ`, the union of
the faces, iff one of its barycentric coordinates vanishes. -/
theorem mem_boundary_iff {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) :
    t ∈ stdSimplex.boundary n ↔ ∃ i, t i = 0 := by
  rw [stdSimplex.boundary, Set.mem_iUnion]
  constructor
  · rintro ⟨i, u, rfl⟩
    refine ⟨i, ?_⟩
    simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  · rintro ⟨i, hi⟩
    have hsum : ∑ j, t (i.succAbove j) = 1 := by
      have h := Fin.sum_univ_succAbove (⇑t) i
      rw [stdSimplex.sum_eq_one, hi, zero_add] at h
      exact h.symm
    refine ⟨i, ⟨fun j ↦ t (i.succAbove j), fun j ↦ stdSimplex.zero_le t _, hsum⟩, ?_⟩
    ext k
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    by_cases hk : k = i
    · subst hk
      simp [Fin.succAbove_ne, hi]
    · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hk
      rw [Finset.sum_eq_single_of_mem z (by simp) fun b hb hbz ↦
        absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hb).2) hbz]
      rfl

/-- Degenerate case: `Δ⁰` has no faces, so `∂Δ⁰ = ∅` and the open `0`-simplex is the point `Δ⁰`
itself. -/
theorem boundary_zero : stdSimplex.boundary 0 = ∅ ∧ stdSimplex.openSimplex 0 = Set.univ := by
  have h : stdSimplex.boundary 0 = ∅ := by
    ext t
    simp only [stdSimplex.boundary, Set.mem_iUnion, Set.mem_range, Set.mem_empty_iff_false,
      iff_false, not_exists]
    intro i u
    simpa using u.2.2
  exact ⟨h, by rw [stdSimplex.openSimplex, h, Set.compl_empty]⟩

/-- Test (`ht-def-boundary-of-a-simplex`): `∂Δ¹ = {e₀, e₁}`, and the open `1`-simplex is the open
segment between them: the points whose first coordinate lies in `(0, 1)`. -/
theorem boundary_one :
    stdSimplex.boundary 1 = {stdSimplex.vertex 0, stdSimplex.vertex 1} ∧
      ∀ t, t ∈ stdSimplex.openSimplex 1 ↔ t 0 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hb (t : stdSimplex ℝ (Fin 2)) : t ∈ stdSimplex.boundary 1 ↔ t 0 = 0 ∨ t 1 = 0 := by
    rw [mem_boundary_iff, Fin.exists_fin_two]
  refine ⟨?_, fun t ↦ ?_⟩
  · ext t
    have hs := stdSimplex.add_eq_one t
    rw [hb, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · right
        ext j
        fin_cases j <;> simp [h]
        linarith
      · left
        ext j
        fin_cases j <;> simp [h]
        linarith
    · rintro (rfl | rfl) <;> simp
  · rw [stdSimplex.openSimplex, Set.mem_compl_iff, hb, Set.mem_Ioo]
    have h0 := stdSimplex.zero_le t 0
    have h1 := stdSimplex.zero_le t 1
    have hs := stdSimplex.add_eq_one t
    constructor
    · intro h
      rw [not_or] at h
      exact ⟨lt_of_le_of_ne h0 (Ne.symm h.1), by linarith [lt_of_le_of_ne h1 (Ne.symm h.2)]⟩
    · rintro ⟨ha, ha'⟩ (h | h) <;> linarith

end SimplexSanity

namespace AliasAgreement.AlgebraA
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TensorProduct

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-simplex. -/
theorem simplex_agreement {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (v : Fin (n + 1) → E) :
    ((∃ s : Affine.Simplex ℝ E n, s.points = v) ↔
      LinearIndependent ℝ fun i : {x // x ≠ (0 : Fin (n + 1))} => v i - v 0) ∧
    ∀ s : Affine.Simplex ℝ E n, s.points = v →
      s.closedInterior = convexHull ℝ (Set.range v) ∧
      ∀ C : Set E, Convex ℝ C → Set.range v ⊆ C → s.closedInterior ⊆ C := by
  first
  | exact Aliases.AlgebraA.simplex_agreement
      (v := v)
  | exact Aliases.AlgebraA.simplex_agreement
      (v := v) ..
  | (apply Aliases.AlgebraA.simplex_agreement <;> assumption)

end AliasAgreement.AlgebraA
