/-
The complex and collar of a polyhedral manifold for the coned gluing, with the count for flat tori.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Collar.Bounded
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedWeights
import Canon.Lemmas.NormalSurface.Gluing.Indecomposable
import Canon.Lemmas.Port.Manifold.PL.Polyhedron
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# The input of the torus kind

A connected polyhedral three-manifold of size `u` in space is the path connected space of a complex
whose coned gluing has boundedly many tetrahedra and vertices, and has a bounded collar.  With
flat numbers below the double bound on indecomposable solutions the polyhedron of a flat surface
costs sixty storeys.

* `LowDimensionalTopology.Tower.isPLManifoldSet_of_isTopologicalManifold`: the complex of a manifold.
* `LowDimensionalTopology.Tower.exists_conedInput`: the complex and the collar.
* `LowDimensionalTopology.Tower.flatSize_le`: the count.
-/

open Set TopManifold Diagram
open Port (IsPLManifoldSet topFaces mem_topFaces)
open NormalSurface (solutionBound)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {u : ℕ} {P : Set (EuclideanSpace ℝ (Fin 3))}

/-- A finite complex on a topological three-manifold with boundary, possibly empty, is a
piecewise-linear three-manifold, which is what the coned gluing takes: the theorem of
`Canon.Other`, chart by chart. -/
theorem isPLManifoldSet_of_isTopologicalManifold {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (h : IsTopologicalManifold 3 K.space) :
    IsPLManifoldSet 3 K.space := fun x hx =>
  let ⟨U, f, hf, hxU⟩ := Canon.isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK
    ⟨h.t2Space, h.secondCountableTopology, h.exists_halfSpace_chart⟩ x hx
  ⟨U, f, ⟨hf.isOpen, hf.isPiecewiseAffineOn, hf.isEmbedding, hf.exists_isOpen⟩, hxU⟩

/-- **The complex and the collar.** -/
theorem exists_conedInput (hP : IsPolyhedronWith u P) (hc : IsConnected P)
    (hman : IsTopologicalManifold 3 P) :
    ∃ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hK : K.faces.Finite),
      K.space = P ∧ IsPLManifoldSet 3 K.space ∧ PathConnectedSpace K.space ∧
      (conedTets hK).card ≤ 5 * (128 * u + 4) ^ 12 ∧
      (complexVertices hK).card ≤ 4 * (128 * u + 4) ^ 12 ∧
      ∃ (c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
        (ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ),
        ContinuousOn c (frontier K.space ×ˢ Icc (0 : ℝ) 1) ∧
        MapsTo c (frontier K.space ×ˢ Icc (0 : ℝ) 1) K.space ∧
        LeftInvOn ci c (frontier K.space ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ y ∈ frontier K.space, c (y, 0) = y) ∧
        frontier (K.space \ c '' (frontier K.space ×ˢ Ico (0 : ℝ) 1)) =
          c '' (frontier K.space ×ˢ {1}) ∧
        HasPiecesOn (iteratedExp 30 (u + 30)) c (frontier K.space ×ˢ Icc (0 : ℝ) 1) ∧
        HasPiecesOn (iteratedExp 30 (u + 30)) ci
          (c '' (frontier K.space ×ˢ Icc (0 : ℝ) 1)) := by
  classical
  obtain ⟨c, ci, h1, h2, h3, -, h4, -, h5, h6, h7⟩ := exists_collar hP hman
  obtain ⟨K, hK, hn, rfl⟩ := hP.exists_simplicialComplex
  have hn4 : ∀ q ∈ topFaces hK 3, q.card = 4 := fun q hq => ((mem_topFaces hK).1 hq).2
  have htop : (topFaces hK 3).card ≤ (128 * u + 4) ^ 12 :=
    (Finset.card_le_card fun q hq => hK.mem_toFinset.2 ((mem_topFaces hK).1 hq).1).trans hn
  have : LocallyPathConnectedSpace K.space := IsTopologicalManifold.locallyPathConnectedSpace hman
  have : ConnectedSpace K.space := Subtype.connectedSpace hc
  refine ⟨K, hK, rfl, isPLManifoldSet_of_isTopologicalManifold hK hman,
    pathConnectedSpace_iff_connectedSpace.2 inferInstance, ?_, ?_,
    c, ci, h1, h2, h3.left, h4, h5, h6, h7⟩
  · exact (card_coneFamily_le hn4).trans (Nat.mul_le_mul_left 5 htop)
  · refine (Finset.card_biUnion_le_card_mul _ _ 4 fun q hq => (hn4 q hq).le).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left 4 htop

/-- The bound on indecomposable solutions of equations with signs as coefficients. -/
theorem two_mul_solutionBound_le (r : ℕ) : 2 * solutionBound 1 r ≤ 2 ^ 2 ^ r := by
  induction r with
  | zero => simp [solutionBound]
  | succ r ih =>
    have h1 : 1 ≤ 2 ^ 2 ^ r := Nat.one_le_two_pow
    rw [solutionBound, pow_succ, pow_mul, ← Nat.mul_max_mul_left, max_le_iff]
    exact ⟨ih.trans (le_self_pow₀ h1 two_ne_zero),
      (le_of_eq (by ring)).trans (Nat.pow_le_pow_left ih 2)⟩

/-- **The count.**  The bound of the flat polyhedron costs sixty storeys. -/
theorem flatSize_le {T V : ℕ} (hT : T ≤ 5 * (128 * u + 4) ^ 12)
    (hV : V ≤ 4 * (128 * u + 4) ^ 12) :
    T * (7 * (2 * solutionBound 1 (16 * T)) * (6 * ((iteratedExp 30 (u + 30) *
        iteratedExp 30 (u + 30) + 1 + iteratedExp 30 (u + 30)) * (V + 2)) ^ 2 +
          128 * 200 ^ 12 + 2) ^ 12) ≤ iteratedExp 60 (u + 10) := by
  set y := u + 30
  have hy : 0 < y := by omega
  have hexp : ∀ {i j}, i ≤ j → iteratedExp i y ≤ iteratedExp j y := fun h =>
    iteratedExp_le_iteratedExp h le_rfl
  have hconst : ∀ {a j : ℕ}, a ≤ 30 → a ≤ iteratedExp j y :=
    fun h => (h.trans (by omega)).trans (self_le_iteratedExp _ _)
  have hbig : (200 : ℕ) ^ 12 ≤ iteratedExp 5 y := by
    refine le_trans ?_ (hexp (show 2 ≤ 5 by norm_num))
    rw [iteratedExp_succ, iteratedExp_succ, iteratedExp_zero]
    exact le_trans (by norm_num : (200 : ℕ) ^ 12 ≤ 2 ^ 2 ^ 7) (Nat.pow_le_pow_right two_pos
      (Nat.pow_le_pow_right two_pos (by omega)))
  have hu : 128 * u + 4 ≤ iteratedExp 1 y := by
    rw [iteratedExp_succ, iteratedExp_zero]
    have := (Nat.lt_two_pow_self : u < 2 ^ u)
    calc 128 * u + 4 ≤ 2 ^ 30 * 2 ^ u := by omega
      _ = 2 ^ y := by rw [← pow_add, add_comm]
  have hn : (128 * u + 4) ^ 12 ≤ iteratedExp 4 y :=
    iteratedExp_pow_le hy hu (hconst (by norm_num))
  have hT6 : T ≤ iteratedExp 6 y := hT.trans (iteratedExp_mul_le hy (hconst (by norm_num)) hn)
  have hV9 : V + 2 ≤ iteratedExp 9 y :=
    le_trans (by omega) (iteratedExp_linear_le hy (k := 6) (hconst (a := 1) (by norm_num))
      (hV.trans (iteratedExp_mul_le hy (hconst (by norm_num)) hn)) (hconst (a := 2) (by norm_num)))
  have hW : 2 * solutionBound 1 (16 * T) ≤ iteratedExp 10 y := by
    refine (two_mul_solutionBound_le _).trans ?_
    rw [iteratedExp_succ 9, iteratedExp_succ 8]
    exact Nat.pow_le_pow_right two_pos
      (Nat.pow_le_pow_right two_pos (iteratedExp_mul_le hy (hconst (by norm_num)) hT6))
  set E := iteratedExp 30 y
  have hP : E * E + 1 + E ≤ iteratedExp 37 y := by
    have h1 : E * E + 1 ≤ iteratedExp 33 y :=
      iteratedExp_linear_le hy le_rfl le_rfl (hconst (by norm_num))
    exact le_trans (by omega) (iteratedExp_linear_le hy (k := 33) (hconst (a := 1) (by norm_num))
      h1 (hexp (by norm_num : 30 ≤ 33)) |>.trans (hexp (by norm_num : 36 ≤ 37)))
  have h2 : ((E * E + 1 + E) * (V + 2)) ^ 2 ≤ iteratedExp 42 y :=
    iteratedExp_pow_le hy (iteratedExp_mul_le hy hP (hV9.trans (hexp (by norm_num))))
      (hconst (by norm_num))
  have h3 : 6 * ((E * E + 1 + E) * (V + 2)) ^ 2 + 128 * 200 ^ 12 + 2 ≤ iteratedExp 50 y := by
    have a1 : 6 * ((E * E + 1 + E) * (V + 2)) ^ 2 ≤ iteratedExp 44 y :=
      iteratedExp_mul_le hy (hconst (by norm_num)) h2
    have a2 : 128 * 200 ^ 12 + 2 ≤ iteratedExp 44 y := by
      have h128 : 128 ≤ iteratedExp 5 y := le_trans (by norm_num) hbig
      exact (iteratedExp_linear_le hy h128 hbig (hconst (by norm_num))).trans
        (hexp (by norm_num))
    have a3 := iteratedExp_linear_le hy (hconst (a := 1) (by norm_num)) a1 a2
    exact le_trans (by omega) (a3.trans (hexp (by norm_num : 47 ≤ 50)))
  have h4 : 7 * (2 * solutionBound 1 (16 * T)) *
      (6 * ((E * E + 1 + E) * (V + 2)) ^ 2 + 128 * 200 ^ 12 + 2) ^ 12 ≤ iteratedExp 55 y :=
    iteratedExp_mul_le hy
      ((iteratedExp_mul_le hy (hconst (by norm_num)) hW).trans (hexp (by norm_num)))
      (iteratedExp_pow_le hy h3 (hconst (by norm_num)))
  refine (iteratedExp_mul_le hy (hT6.trans (hexp (by norm_num))) h4).trans ?_
  refine (iteratedExp_mono_right 57 (show y ≤ iteratedExp 1 (u + 10) from ?_)).trans
    ((iteratedExp_add 57 1 _).ge.trans (iteratedExp_le_iteratedExp (by norm_num) le_rfl))
  rw [iteratedExp_succ, iteratedExp_zero]
  have := (Nat.lt_two_pow_self : u < 2 ^ u)
  calc y ≤ 2 ^ 10 * 2 ^ u := by omega
    _ = 2 ^ (u + 10) := by rw [← pow_add, add_comm]

end LowDimensionalTopology.Tower
