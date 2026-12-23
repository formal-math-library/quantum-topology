import Canon.AlgebraicTopology.TQFT.TwoDim.VertexModel

open Finset PreAbstractSimplicialComplex
open scoped TensorProduct

noncomputable section

namespace VertexModel.Sanity

/-- The full simplex on `Fin k`, every nonempty subset a face. -/
def fullSimplex (k : ℕ) : PreAbstractSimplicialComplex (Fin k) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩

/-- The boundary of the tetrahedron on `Fin 4`, the faces with at most three vertices. -/
def sphere : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ s.card ≤ 3}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, (card_le_card hts).trans hs.2⟩⟩

/-- The empty complex. -/
def emptyComplex : PreAbstractSimplicialComplex (Fin 1) where
  faces := ∅
  isRelLowerSet_faces := fun _ h => by simp only [Set.mem_empty_iff_false] at h

/-- One colour, `N = 4`. -/
def w4 : Weights 1 := ⟨fun _ => 4, fun _ => by norm_num⟩

/-- Two colours, `N = (1, 4)`. -/
def w14 : Weights 2 := ⟨![1, 4], Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩⟩

/-- The faces of the full simplex, as a decidable filter. -/
theorem fullSimplex_toFinset (k : ℕ) (hK : (fullSimplex k).faces.Finite) :
    hK.toFinset = univ.filter Finset.Nonempty := by
  ext s; simp only [Set.Finite.mem_toFinset, mem_filter, mem_univ, true_and]; exact Iff.rfl

/-- The faces of the tetrahedron boundary, as a decidable filter. -/
theorem sphere_toFinset (hK : sphere.faces.Finite) :
    hK.toFinset = univ.filter fun s => s.Nonempty ∧ s.card ≤ 3 := by
  ext s; simp only [Set.Finite.mem_toFinset, mem_filter, mem_univ, true_and]; exact Iff.rfl

/-- `√4 = 2`. -/
theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

/-- Characterisation: a triangle all of whose corners have colour `i` weighs `N_i^{-1/2}`.
Catalogue: qt-def-colouring-of-a-triangulated-surface-and-vertex-triangle-weig. -/
theorem triangleWeight_eq_inv_sqrt_of_forall_eq {ι : Type*} [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite) {n : ℕ} (w : Weights n)
    (φ : K.Coloring hK n) (Δ : Finset ι) (i : Fin n)
    (hne : ∃ v : K.vertexFinset hK, (v : ι) ∈ Δ)
    (h : ∀ v : K.vertexFinset hK, (v : ι) ∈ Δ → φ v = i) :
    K.triangleWeight hK w φ Δ = (Real.sqrt (w.N i))⁻¹ := by
  rw [triangleWeight, sum_eq_single i]
  · exact if_pos h
  · intro j _ hj
    obtain ⟨v, hv⟩ := hne
    exact if_neg fun h' => hj ((h' v hv).symm.trans (h v hv))
  · intro hi; exact absurd (mem_univ i) hi

/-- Non-instance: a triangle with two corners of different colours weighs `0`.
Catalogue: qt-def-colouring-of-a-triangulated-surface-and-vertex-triangle-weig. -/
theorem triangleWeight_eq_zero_of_ne {ι : Type*} [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite) {n : ℕ} (w : Weights n)
    (φ : K.Coloring hK n) (Δ : Finset ι) (u v : K.vertexFinset hK) (hu : (u : ι) ∈ Δ)
    (hv : (v : ι) ∈ Δ) (huv : φ u ≠ φ v) : K.triangleWeight hK w φ Δ = 0 := by
  rw [triangleWeight]
  exact sum_eq_zero fun i _ => if_neg fun h => huv ((h u hu).trans (h v hv).symm)

/-- Degenerate case: a lone vertex (no triangle) still carries a colour: `n` colourings.
Catalogue: qt-def-colouring-of-a-triangulated-surface-and-vertex-triangle-weig. -/
theorem card_coloring_point (n : ℕ) (hK : (fullSimplex 1).faces.Finite) :
    Fintype.card ((fullSimplex 1).Coloring hK n) = n := by
  have hV : ((fullSimplex 1).vertexFinset hK).card = 1 := by
    simp only [vertexFinset, fullSimplex_toFinset]; decide +kernel
  simp only [Fintype.card_fun, Fintype.card_coe, hV, Fintype.card_fin, pow_one]

/-- Test (38): on the tetrahedron boundary (`V = T = 4`, `χ = 2`) with one colour `N = 4`,
`Z = 4⁴ · (4^{-1/2})⁴ = 16 = N^χ`.
Catalogue: qt-def-partition-function-of-the-vertex-model-on-a-closed-triangula. -/
theorem vertexModelPartitionFunction_sphere (hK : sphere.faces.Finite) :
    sphere.vertexModelPartitionFunction hK w4 = 16 := by
  have hV : (sphere.vertexFinset hK).card = 4 := by
    simp only [vertexFinset, sphere_toFinset]; decide +kernel
  have hT : (sphere.triangleFinset hK).card = 4 := by
    simp only [triangleFinset, sphere_toFinset]; decide +kernel
  have hw : ∀ φ : sphere.Coloring hK 1, ∀ Δ ∈ sphere.triangleFinset hK,
      sphere.triangleWeight hK w4 φ Δ = 1 / 2 := fun φ Δ _ => by
    rw [triangleWeight, Fintype.sum_unique, if_pos fun v _ => Subsingleton.elim (φ v) _]
    show (Real.sqrt 4)⁻¹ = 1 / 2
    rw [sqrt_four]; norm_num
  rw [vertexModelPartitionFunction, Fintype.sum_unique, coloringWeight, prod_congr rfl (hw _)]
  simp only [w4, prod_const, card_univ, Fintype.card_coe, hV, hT]
  norm_num

/-- Degenerate case: the empty complex has exactly one (empty) colouring and `Z(∅) = 1`.
Catalogue: qt-def-partition-function-of-the-vertex-model-on-a-closed-triangula. -/
theorem vertexModelPartitionFunction_empty {n : ℕ} (w : Weights n)
    (hK : emptyComplex.faces.Finite) : emptyComplex.vertexModelPartitionFunction hK w = 1 := by
  have h0 : hK.toFinset = ∅ := Set.Finite.toFinset_eq_empty.2 rfl
  have hV : emptyComplex.vertexFinset hK = ∅ := by rw [vertexFinset, h0, biUnion_empty]
  have hT : emptyComplex.triangleFinset hK = ∅ := by rw [triangleFinset, h0, filter_empty]
  have : IsEmpty (emptyComplex.vertexFinset hK) := ⟨fun v => by simpa [hV] using v.2⟩
  rw [vertexModelPartitionFunction, Fintype.sum_unique, coloringWeight, hT, prod_empty, mul_one,
    Fintype.prod_empty]

/-- Test (39): on the disc `Δ²` (all three vertices on the boundary, `χ = 1`) with one colour
`N = 4`, `ζ = 4^{-3/2} · 4³ · 4^{-1/2} = 4 = N^χ`.
Catalogue: qt-def-zeta-i-s-the-vertex-model-sum-with-boundary-colour-i. -/
theorem vertexModelZeta_disc (hK : (fullSimplex 3).faces.Finite) :
    (fullSimplex 3).vertexModelZeta hK w4 0 = 4 := by
  have hV : ((fullSimplex 3).vertexFinset hK).card = 3 := by
    simp only [vertexFinset, fullSimplex_toFinset]; decide +kernel
  have hT : (fullSimplex 3).triangleFinset hK = {univ} := by
    simp only [triangleFinset, fullSimplex_toFinset]; decide +kernel
  have hB : ((fullSimplex 3).boundaryVertexFinset hK).card = 3 := by
    simp only [boundaryVertexFinset, boundaryEdgeFinset, triangleFinset, fullSimplex_toFinset]
    decide +kernel
  have h0 : (0 : Fin 3) ∈ (fullSimplex 3).vertexFinset hK := by
    simp only [vertexFinset, fullSimplex_toFinset]; decide +kernel
  have hc : ∀ φ : (fullSimplex 3).Coloring hK 1, ∀ v : (fullSimplex 3).vertexFinset hK,
      (v : Fin 3) ∈ (fullSimplex 3).boundaryVertexFinset hK → φ v = 0 :=
    fun φ v _ => Subsingleton.elim _ _
  rw [vertexModelZeta, sum_filter, Fintype.sum_unique, if_pos (hc _), coloringWeight, hT,
    prod_singleton, triangleWeight_eq_inv_sqrt_of_forall_eq _ hK w4 _ univ 0
      ⟨⟨0, h0⟩, mem_univ _⟩ fun v _ => Subsingleton.elim _ _, hB]
  simp only [w4, prod_const, card_univ, Fintype.card_coe, hV, sqrt_four]
  norm_num

/-- Test (39) with two colours `N = (1, 4)`: on the disc only the colouring constant `1` is `1`
on the boundary, so `ζ_1 = 4 = N_1^χ` (without the boundary condition the sum would be
`4^{-3/2} (1 + 4) = 5/8`).
Catalogue: qt-def-zeta-i-s-the-vertex-model-sum-with-boundary-colour-i. -/
theorem vertexModelZeta_disc_two (hK : (fullSimplex 3).faces.Finite) :
    (fullSimplex 3).vertexModelZeta hK w14 1 = 4 := by
  have hV : ((fullSimplex 3).vertexFinset hK).card = 3 := by
    simp only [vertexFinset, fullSimplex_toFinset]; decide +kernel
  have hT : (fullSimplex 3).triangleFinset hK = {univ} := by
    simp only [triangleFinset, fullSimplex_toFinset]; decide +kernel
  have hBV : (fullSimplex 3).boundaryVertexFinset hK = univ := by
    simp only [boundaryVertexFinset, boundaryEdgeFinset, triangleFinset, fullSimplex_toFinset]
    decide +kernel
  have h0 : (0 : Fin 3) ∈ (fullSimplex 3).vertexFinset hK := by
    simp only [vertexFinset, fullSimplex_toFinset]; decide +kernel
  have hc : ∀ v : (fullSimplex 3).vertexFinset hK,
      (v : Fin 3) ∈ (fullSimplex 3).boundaryVertexFinset hK → (1 : Fin 2) = 1 := fun _ _ => rfl
  rw [vertexModelZeta, sum_filter,
    sum_eq_single (fun _ => 1 : (fullSimplex 3).Coloring hK 2)]
  · rw [if_pos hc, coloringWeight, hT, prod_singleton,
      triangleWeight_eq_inv_sqrt_of_forall_eq _ hK w14 _ univ 1 ⟨⟨0, h0⟩, mem_univ _⟩
        fun _ _ => rfl, hBV]
    simp only [w14]
    norm_num [sqrt_four, hV]
  · intro φ _ hφ
    rw [if_neg]
    intro h
    exact hφ (funext fun v => h v (hBV ▸ mem_univ _))
  · intro h; exact absurd (mem_univ _) h

/-- Degenerate case: on a closed surface (the tetrahedron boundary, `∂S = ∅`) the boundary
condition and the normalisation are empty, so `ζ_i(S) = Z(S)` for every colour.
Catalogue: qt-def-zeta-i-s-the-vertex-model-sum-with-boundary-colour-i. -/
theorem vertexModelZeta_sphere {n : ℕ} (w : Weights n) (i : Fin n) (hK : sphere.faces.Finite) :
    sphere.vertexModelZeta hK w i = sphere.vertexModelPartitionFunction hK w := by
  have hB : sphere.boundaryVertexFinset hK = ∅ := by
    simp only [boundaryVertexFinset, boundaryEdgeFinset, triangleFinset, sphere_toFinset]
    decide +kernel
  rw [vertexModelZeta, hB, card_empty, pow_zero, one_mul, filter_true_of_mem]
  · rfl
  · intro φ _ v hv; simp only [notMem_empty] at hv

/-- Degenerate case: the tetrahedron boundary has no boundary components, `b = 0`.
Catalogue: qt-def-vertex-model-hilbert-space-and-partition-function-with-bound. -/
theorem boundaryComponentCount_sphere (hK : sphere.faces.Finite) :
    sphere.boundaryComponentCount hK = 0 := by
  have hB : sphere.boundaryVertexFinset hK = ∅ := by
    simp only [boundaryVertexFinset, boundaryEdgeFinset, triangleFinset, sphere_toFinset]
    decide +kernel
  rw [boundaryComponentCount, Nat.card_eq_zero]
  refine Or.inl ⟨fun c => ?_⟩
  exact SimpleGraph.ConnectedComponent.ind (β := fun _ => False)
    (fun v => by simpa only [hB, notMem_empty] using v.2) c

/-- The disc `Δ²` has one boundary circle (three boundary vertices and edges, one component).
Catalogue: qt-def-vertex-model-hilbert-space-and-partition-function-with-bound. -/
theorem boundaryComponentCount_disc (hK : (fullSimplex 3).faces.Finite) :
    (fullSimplex 3).boundaryComponentCount hK = 1 := by
  have hBV : (fullSimplex 3).boundaryVertexFinset hK = univ := by
    simp only [boundaryVertexFinset, boundaryEdgeFinset, triangleFinset, fullSimplex_toFinset]
    decide +kernel
  have hBE : ∀ a b : Fin 3, a ≠ b →
      ({a, b} : Finset (Fin 3)) ∈ (fullSimplex 3).boundaryEdgeFinset hK := by
    simp only [boundaryEdgeFinset, triangleFinset, fullSimplex_toFinset]; decide +kernel
  have h0 : (0 : Fin 3) ∈ (fullSimplex 3).boundaryVertexFinset hK := hBV ▸ mem_univ _
  rw [boundaryComponentCount, Nat.card_eq_one_iff_exists]
  refine ⟨SimpleGraph.connectedComponentMk _ ⟨0, h0⟩, fun c => ?_⟩
  refine SimpleGraph.ConnectedComponent.ind (fun v => ?_) c
  by_cases hv : v = ⟨0, h0⟩
  · rw [hv]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      ((SimpleGraph.fromRel_adj _ _ _).2
        ⟨hv, Or.inl (hBE _ _ fun h => hv (Subtype.ext h))⟩)

/-- A finite complex with a vertex in which any two distinct vertices span a face is
connected: its graph of two-point faces is complete. -/
theorem connected_of_pair_mem_faces {ι : Type*} [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite) (v₀ : K.vertexFinset hK)
    (h : ∀ u v : K.vertexFinset hK, u ≠ v → ({(u : ι), (v : ι)} : Finset ι) ∈ K.faces) :
    (SimpleGraph.fromRel fun u v : K.vertexFinset hK =>
      ({(u : ι), (v : ι)} : Finset ι) ∈ K.faces).Connected := by
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v => ?_, ⟨v₀⟩⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨huv, Or.inl (h u v huv)⟩)

/-- The disc `Δ²` is connected, in the sense `vertexModelBoundaryState` asks: any two of its
three vertices span an edge.
Catalogue: qt-def-vertex-model-hilbert-space-and-partition-function-with-bound. -/
theorem connected_disc (hK : (fullSimplex 3).faces.Finite) :
    (SimpleGraph.fromRel fun u v : (fullSimplex 3).vertexFinset hK =>
      ({(u : Fin 3), (v : Fin 3)} : Finset (Fin 3)) ∈ (fullSimplex 3).faces).Connected :=
  connected_of_pair_mem_faces _ hK
    ⟨0, by simp only [vertexFinset, fullSimplex_toFinset]; decide +kernel⟩
    fun _ _ _ => Finset.insert_nonempty _ _

/-- The tetrahedron boundary is connected, in the sense `vertexModelBoundaryState` asks: any two
of its four vertices span an edge.
Catalogue: qt-def-vertex-model-hilbert-space-and-partition-function-with-bound. -/
theorem connected_sphere (hK : sphere.faces.Finite) :
    (SimpleGraph.fromRel fun u v : sphere.vertexFinset hK =>
      ({(u : Fin 4), (v : Fin 4)} : Finset (Fin 4)) ∈ sphere.faces).Connected :=
  connected_of_pair_mem_faces _ hK
    ⟨0, by simp only [vertexFinset, sphere_toFinset]; decide +kernel⟩
    fun _ _ _ => ⟨Finset.insert_nonempty _ _, (Finset.card_insert_le _ _).trans (by simp)⟩

/-- Non-instance: the empty complex is not connected (its graph has no vertex), so the state
`vertexModelBoundaryState` is not declared on it.
Catalogue: qt-def-vertex-model-hilbert-space-and-partition-function-with-bound. -/
theorem not_connected_emptyComplex (hK : emptyComplex.faces.Finite) :
    ¬ (SimpleGraph.fromRel fun u v : emptyComplex.vertexFinset hK =>
      ({(u : Fin 1), (v : Fin 1)} : Finset (Fin 1)) ∈ emptyComplex.faces).Connected := by
  intro hc
  have h0 : hK.toFinset = ∅ := Set.Finite.toFinset_eq_empty.2 rfl
  have hV : emptyComplex.vertexFinset hK = ∅ := by rw [vertexFinset, h0, biUnion_empty]
  obtain ⟨v⟩ := ((SimpleGraph.connected_iff _).1 hc).2
  simpa [hV] using v.2

/-- Degenerate case decided by the definition: with no boundary (`b = 0`) the state in
`H^{⊗0} ≅ ℂ` is the closed partition function `Z(S)` (eq. (37)), not `∑_i ζ_i(S) = n Z(S)`.
Catalogue: qt-def-vertex-model-hilbert-space-and-partition-function-with-bound. -/
theorem vertexModelBoundaryState_sphere {n : ℕ} (w : Weights n) (hK : sphere.faces.Finite) :
    haveI : IsEmpty (Fin (sphere.boundaryComponentCount hK)) := by
      rw [boundaryComponentCount_sphere]; infer_instance
    PiTensorProduct.isEmptyEquiv (Fin (sphere.boundaryComponentCount hK))
      (sphere.vertexModelBoundaryState hK w (connected_sphere hK)) =
        (sphere.vertexModelPartitionFunction hK w : ℂ) := by
  rw [vertexModelBoundaryState, dif_pos (boundaryComponentCount_sphere hK), map_smul,
    PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one]

/-- On the disc `Δ²` with two colours `N = (1, 4)`, `ζ_i = N_i^χ = N_i` for both colours
(`χ = 1`). -/
theorem vertexModelZeta_disc_w14 (hK : (fullSimplex 3).faces.Finite) (i : Fin 2) :
    (fullSimplex 3).vertexModelZeta hK w14 i = ![1, 4] i := by
  have hV : ((fullSimplex 3).vertexFinset hK).card = 3 := by
    simp only [vertexFinset, fullSimplex_toFinset]; decide +kernel
  have hT : (fullSimplex 3).triangleFinset hK = {univ} := by
    simp only [triangleFinset, fullSimplex_toFinset]; decide +kernel
  have hBV : (fullSimplex 3).boundaryVertexFinset hK = univ := by
    simp only [boundaryVertexFinset, boundaryEdgeFinset, triangleFinset, fullSimplex_toFinset]
    decide +kernel
  have h0 : (0 : Fin 3) ∈ (fullSimplex 3).vertexFinset hK := by
    simp only [vertexFinset, fullSimplex_toFinset]; decide +kernel
  have hc : ∀ v : (fullSimplex 3).vertexFinset hK,
      (v : Fin 3) ∈ (fullSimplex 3).boundaryVertexFinset hK → i = i := fun _ _ => rfl
  rw [vertexModelZeta, sum_filter,
    sum_eq_single (fun _ => i : (fullSimplex 3).Coloring hK 2)]
  · rw [if_pos hc, coloringWeight, hT, prod_singleton,
      triangleWeight_eq_inv_sqrt_of_forall_eq _ hK w14 _ univ i ⟨⟨0, h0⟩, mem_univ _⟩
        fun _ _ => rfl, hBV]
    simp only [w14, prod_const, card_univ, Fintype.card_coe, hV, Fintype.card_fin]
    fin_cases i
    · norm_num
    · norm_num [sqrt_four]
  · intro φ _ hφ
    rw [if_neg]
    intro h
    exact hφ (funext fun v => h v (hBV ▸ mem_univ _))
  · intro h; exact absurd (mem_univ _) h

/-- Test (40), `b ≥ 1`: on the disc `Δ²` (`b = 1`, `χ = 1`) with two colours `N = (1, 4)` the
state is `∑_i ζ_i(S) x_i^{⊗b} = ∑_i N_i^χ x_i = x_0 + 4 x_1` (with the coefficient `Z(S) = 33`
in place of `ζ_i(S)` it would be `33 (x_0 + x_1)`).
Catalogue: qt-def-vertex-model-hilbert-space-and-partition-function-with-bound. -/
theorem vertexModelBoundaryState_disc (hK : (fullSimplex 3).faces.Finite) :
    (fullSimplex 3).vertexModelBoundaryState hK w14 (connected_disc hK) =
      ∑ i : Fin 2, ((![1, 4] i : ℝ) : ℂ) • ⨂ₜ[ℂ] _, EuclideanSpace.basisFun (Fin 2) ℂ i := by
  have hb : (fullSimplex 3).boundaryComponentCount hK ≠ 0 := by
    rw [boundaryComponentCount_disc]; exact one_ne_zero
  rw [vertexModelBoundaryState, dif_neg hb]
  simp only [vertexModelZeta_disc_w14]

/-- Three colours, `N = (1, 2, 3)`: the number of colours `n` is free.
Catalogue: qt-def-colouring-of-a-triangulated-surface-and-vertex-triangle-weig. -/
def w123 : Weights 3 := ⟨![1, 2, 3], fun i => by fin_cases i <;> norm_num⟩

/-- The two colours of `w14` carry different weights, `N_0 = 1 ≠ 4 = N_1`. -/
theorem w14_N_zero_ne_one : w14.N 0 ≠ w14.N 1 := by norm_num [w14]

/-- The cone over the triangle boundary on `Fin 4`, a disc with interior vertex `3`. -/
def cone : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ (s ⊆ {0, 1, 3} ∨ s ⊆ {1, 2, 3} ∨ s ⊆ {0, 2, 3})}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp (fun h => subset_trans hts h)
      (Or.imp (fun h => subset_trans hts h) fun h => subset_trans hts h)⟩⟩

/-- The faces of the cone, as a decidable filter. -/
theorem cone_toFinset (hK : cone.faces.Finite) :
    hK.toFinset = univ.filter fun s : Finset (Fin 4) =>
      s.Nonempty ∧ (s ⊆ {0, 1, 3} ∨ s ⊆ {1, 2, 3} ∨ s ⊆ {0, 2, 3}) := by
  ext s; simp only [Set.Finite.mem_toFinset, mem_filter, mem_univ, true_and]; exact Iff.rfl

/-- The boundary `∂S` of the cone is the circle `{0, 1, 2}`: the interior vertex `3` lies on no
boundary edge (its three edges each lie in two triangles), although it lies in a face that is
contained in exactly one triangle — the triangles themselves. A boundary edge is a face with two
vertices contained in exactly one triangle; without the two-vertex condition every triangle would
count as a boundary face of itself and `3` would be a boundary vertex.
Catalogue: qt-def-zeta-i-s-the-vertex-model-sum-with-boundary-colour-i. -/
theorem boundaryVertexFinset_cone (hK : cone.faces.Finite) :
    cone.boundaryVertexFinset hK = {0, 1, 2} := by
  simp only [boundaryVertexFinset, boundaryEdgeFinset, triangleFinset, cone_toFinset]
  decide +kernel

/-- Test (38)/(39) on a disc with an interior vertex: on the cone (`V = 4`, `T = 3`, `χ = 1`,
`|∂S| = 3`) with one colour `N = 4`, `ζ = 4^{-3/2} · 4⁴ · (4^{-1/2})³ = 4 = N^χ`. Catches a
boundary that also contains the interior vertex (`|∂S| = 4` gives `ζ = 4^{-2} · 4⁴ · 4^{-3/2} = 2`).
Catalogue: qt-def-zeta-i-s-the-vertex-model-sum-with-boundary-colour-i. -/
theorem vertexModelZeta_cone (hK : cone.faces.Finite) : cone.vertexModelZeta hK w4 0 = 4 := by
  have hV : (cone.vertexFinset hK).card = 4 := by
    simp only [vertexFinset, cone_toFinset]; decide +kernel
  have hT : (cone.triangleFinset hK).card = 3 := by
    simp only [triangleFinset, cone_toFinset]; decide +kernel
  have hB : (cone.boundaryVertexFinset hK).card = 3 := by
    rw [boundaryVertexFinset_cone]; rfl
  have hw : ∀ φ : cone.Coloring hK 1, ∀ Δ ∈ cone.triangleFinset hK,
      cone.triangleWeight hK w4 φ Δ = 1 / 2 := fun φ Δ _ => by
    rw [triangleWeight, Fintype.sum_unique, if_pos fun v _ => Subsingleton.elim (φ v) _]
    show (Real.sqrt 4)⁻¹ = 1 / 2
    rw [sqrt_four]; norm_num
  have hc : ∀ φ : cone.Coloring hK 1, ∀ v : cone.vertexFinset hK,
      (v : Fin 4) ∈ cone.boundaryVertexFinset hK → φ v = 0 :=
    fun φ v _ => Subsingleton.elim _ _
  rw [vertexModelZeta, sum_filter, Fintype.sum_unique, if_pos (hc _), coloringWeight,
    prod_congr rfl (hw _), hB]
  simp only [w4, prod_const, card_univ, Fintype.card_coe, hV, hT, sqrt_four]
  norm_num

/-- The complex on `Fin k` generated by a set `T` of triangles: its faces are the nonempty
subsets of the members of `T`. -/
def ofTriangles {k : ℕ} (T : Finset (Finset (Fin k))) : PreAbstractSimplicialComplex (Fin k) where
  faces := {s | s.Nonempty ∧ ∃ t ∈ T, s ⊆ t}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ h => ⟨h.1, subset_trans hts h.2⟩⟩⟩

/-- The faces of `ofTriangles T`, as a decidable filter. -/
lemma toFinset_ofTriangles {k : ℕ} (T : Finset (Finset (Fin k)))
    (hK : (ofTriangles T).faces.Finite) :
    hK.toFinset = univ.filter fun s => s.Nonempty ∧ ∃ t ∈ T, s ⊆ t := by
  ext s; simp only [Set.Finite.mem_toFinset, mem_filter, mem_univ, true_and]; exact Iff.rfl

/-- The fourteen triangles `{i, i+1, i+3}` and `{i, i+2, i+3}` (`i` mod `7`) of the
seven-vertex triangulation of the torus. -/
def torusTriangles : Finset (Finset (Fin 7)) :=
  {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {0, 4, 5}, {1, 5, 6}, {0, 2, 6},
    {0, 2, 3}, {1, 3, 4}, {2, 4, 5}, {3, 5, 6}, {0, 4, 6}, {0, 1, 5}, {1, 2, 6}}

/-- The seven-vertex triangulation of the torus (Möbius' torus): `V = 7`, `E = 21`,
`T = 14`, `χ = 0`; any two points span an edge and every edge lies in two triangles. -/
def torus : PreAbstractSimplicialComplex (Fin 7) := ofTriangles torusTriangles

/-- The six triangles of the annulus: the three squares `0 1 4 3`, `1 2 5 4`, `2 0 3 5`
of a prism over the circle `0 – 1 – 2`, each cut by a diagonal. -/
def annulusTriangles : Finset (Finset (Fin 6)) :=
  {{0, 1, 3}, {1, 3, 4}, {1, 2, 4}, {2, 4, 5}, {0, 2, 5}, {0, 3, 5}}

/-- A triangulated annulus (cylinder): `V = 6`, `E = 12`, `T = 6`, `χ = 0`, with the two
boundary circles `0 – 1 – 2` and `3 – 4 – 5` (neither `{0, 1, 2}` nor `{3, 4, 5}` is a face). -/
def annulus : PreAbstractSimplicialComplex (Fin 6) := ofTriangles annulusTriangles

/-- The two triangles of two disjoint discs. -/
def twoDiscsTriangles : Finset (Finset (Fin 6)) := {{0, 1, 2}, {3, 4, 5}}

/-- Two disjoint discs, the triangles `{0, 1, 2}` and `{3, 4, 5}` with their faces (two
copies of the disc `Δ²`). -/
def twoDiscs : PreAbstractSimplicialComplex (Fin 6) := ofTriangles twoDiscsTriangles

/-- The six edges of the two circles `0 – 1 – 2` and `3 – 4 – 5` on `Fin 6`. -/
def twoCircles : Finset (Finset (Fin 6)) := {{0, 1}, {1, 2}, {0, 2}, {3, 4}, {4, 5}, {3, 5}}

/-- Helper (graphs only): on a set `B` of points of `Fin 6` that contains `0` and `3`, the graph
whose edges are the edges of the two circles `0 – 1 – 2` and `3 – 4 – 5` has two connected
components, the points below `3` and the others. -/
lemma card_connectedComponent_twoCircles (B : Finset (Fin 6)) (h0 : (0 : Fin 6) ∈ B)
    (h3 : (3 : Fin 6) ∈ B) :
    Nat.card (SimpleGraph.fromRel fun v w : B =>
      ({(v : Fin 6), (w : Fin 6)} : Finset (Fin 6)) ∈ twoCircles).ConnectedComponent = 2 := by
  have key : ∀ a b : Fin 6, a ≠ b →
      ((({a, b} : Finset (Fin 6)) ∈ twoCircles ∨ ({b, a} : Finset (Fin 6)) ∈ twoCircles) ↔
        (a.val < 3 ↔ b.val < 3)) := by decide +kernel
  have hadj : ∀ v w : B,
      (SimpleGraph.fromRel fun v w : B =>
        ({(v : Fin 6), (w : Fin 6)} : Finset (Fin 6)) ∈ twoCircles).Adj v w ↔
      v ≠ w ∧ ((v : Fin 6).val < 3 ↔ (w : Fin 6).val < 3) := by
    intro v w
    rw [SimpleGraph.fromRel_adj]
    exact and_congr_right fun hne => key v w fun h' => hne (Subtype.ext h')
  have hreach : ∀ v w : B,
      (SimpleGraph.fromRel fun v w : B =>
        ({(v : Fin 6), (w : Fin 6)} : Finset (Fin 6)) ∈ twoCircles).Reachable v w →
      ((v : Fin 6).val < 3 ↔ (w : Fin 6).val < 3) := by
    rintro v w ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | cons h _ ih => exact ((hadj _ _).1 h).2.trans ih
  rw [Nat.card_eq_two_iff]
  refine ⟨SimpleGraph.connectedComponentMk _ ⟨0, h0⟩, SimpleGraph.connectedComponentMk _ ⟨3, h3⟩,
    fun h => ?_, Set.eq_univ_of_forall fun c => ?_⟩
  · exact absurd ((hreach _ _ (SimpleGraph.ConnectedComponent.exact h)).1
      (show (0 : Fin 6).val < 3 by decide)) (show ¬(3 : Fin 6).val < 3 by decide)
  · refine SimpleGraph.ConnectedComponent.ind (fun v => ?_) c
    by_cases hv : (v : Fin 6).val < 3
    · refine Or.inl ?_
      by_cases hv0 : v = ⟨0, h0⟩
      · rw [hv0]
      · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          ((hadj _ _).2 ⟨hv0, iff_of_true hv (show (0 : Fin 6).val < 3 by decide)⟩)
    · refine Or.inr ?_
      by_cases hv3 : v = ⟨3, h3⟩
      · rw [hv3]; rfl
      · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          ((hadj _ _).2 ⟨hv3, iff_of_false hv (show ¬(3 : Fin 6).val < 3 by decide)⟩)

/-- Closed form (38) in genus one: on the seven-vertex triangulation of the torus (`V = 7`,
`E = 21`, `T = 14`, `χ = 0`) the closed partition function `vertexModelPartitionFunction` is
`Z = ∑_i N_i^χ = n`, the number of colours (the dimension of `H`, as for the torus in any
two-dimensional topological field theory), whatever the weights `N_i` are: each of the `n`
constant colourings weighs `N_i^7 · (N_i^{-1/2})^14 = 1`, and every other colouring has a
two-coloured triangle (any two vertices span an edge) and weighs `0`.
Catalogue: qt-def-partition-function-of-the-vertex-model-on-a-closed-triangula. -/
theorem vertexModelPartitionFunction_torus {n : ℕ} (w : VertexModel.Weights n)
    (hK : torus.faces.Finite) : torus.vertexModelPartitionFunction hK w = (n : ℝ) := by
  have hF : hK.toFinset = univ.filter fun s => s.Nonempty ∧ ∃ t ∈ torusTriangles, s ⊆ t :=
    toFinset_ofTriangles torusTriangles hK
  have hV : torus.vertexFinset hK = univ := by
    rw [vertexFinset, hF]; decide +kernel
  have hT : torus.triangleFinset hK = torusTriangles := by
    rw [triangleFinset, hF]; decide +kernel
  have hT14 : torusTriangles.card = 14 := by decide +kernel
  have hne : ∀ t ∈ torusTriangles, t.Nonempty := by decide +kernel
  have hnb : ∀ a b : Fin 7, ∃ t ∈ torusTriangles, a ∈ t ∧ b ∈ t := by decide +kernel
  have hmem : ∀ x : Fin 7, x ∈ torus.vertexFinset hK := fun x => hV ▸ mem_univ x
  have hconst : ∀ i : Fin n, torus.coloringWeight hK w (fun _ => i) = 1 := by
    intro i
    have hw : ∀ Δ ∈ torus.triangleFinset hK,
        torus.triangleWeight hK w (fun _ => i) Δ = (Real.sqrt (w.N i))⁻¹ := by
      intro Δ hΔ
      obtain ⟨x, hx⟩ := hne Δ (hT ▸ hΔ)
      rw [triangleWeight, sum_eq_single i]
      · exact if_pos fun _ _ => rfl
      · intro j _ hj
        exact if_neg fun h => hj (h ⟨x, hmem x⟩ hx).symm
      · intro hi; exact absurd (mem_univ i) hi
    obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ w.N i = s ^ 2 :=
      ⟨Real.sqrt (w.N i), Real.sqrt_pos.2 (w.pos i), (Real.sq_sqrt (w.pos i).le).symm⟩
    rw [coloringWeight, prod_congr rfl hw, prod_const, prod_const, card_univ, Fintype.card_coe,
      hV, hT, hs, Real.sqrt_sq hs0.le, card_fin, hT14]
    field_simp
  have hzero : ∀ φ : torus.Coloring hK n,
      φ ∉ univ.image (fun (i : Fin n) (_ : torus.vertexFinset hK) => i) →
        torus.coloringWeight hK w φ = 0 := by
    intro φ hφ
    by_contra hφ0
    apply hφ
    rw [mem_image]
    refine ⟨φ ⟨0, hmem 0⟩, mem_univ _, funext fun v => ?_⟩
    by_contra hv
    obtain ⟨t, ht, h0t, hvt⟩ := hnb 0 v
    apply hφ0
    rw [coloringWeight, prod_eq_zero (hT ▸ ht : t ∈ torus.triangleFinset hK), mul_zero]
    rw [triangleWeight]
    exact sum_eq_zero fun j _ => if_neg fun h => hv ((h ⟨0, hmem 0⟩ h0t).trans (h v hvt).symm)
  rw [vertexModelPartitionFunction, ← sum_subset (subset_univ _) (fun φ _ hφ => hzero φ hφ),
    sum_image (fun i _ j _ hij => congrFun hij ⟨0, hmem 0⟩)]
  simp only [hconst, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The annulus is connected, in the sense `vertexModelBoundaryState` asks, without being a
complete graph (`{0, 4}` is no face): among its twelve edges, `0` is joined to `1`, `2`, `3` and
`5`, and `1` to `4`.
Catalogue: qt-def-vertex-model-hilbert-space-and-partition-function-with-bound. -/
theorem connected_annulus (hK : annulus.faces.Finite) :
    (SimpleGraph.fromRel fun u v : annulus.vertexFinset hK =>
      ({(u : Fin 6), (v : Fin 6)} : Finset (Fin 6)) ∈ annulus.faces).Connected := by
  have hF : hK.toFinset = univ.filter fun s => s.Nonempty ∧ ∃ t ∈ annulusTriangles, s ⊆ t :=
    toFinset_ofTriangles annulusTriangles hK
  have hV : annulus.vertexFinset hK = univ := by
    rw [vertexFinset, hF]; decide +kernel
  have hmem : ∀ x : Fin 6, x ∈ annulus.vertexFinset hK := fun x => hV ▸ mem_univ x
  have h01 : (0 : Fin 6) ≠ 1 := by decide
  have h14 : (1 : Fin 6) ≠ 4 := by decide
  have h0 : ∀ b : Fin 6, b ≠ 4 → ∃ t ∈ annulusTriangles, ({0, b} : Finset (Fin 6)) ⊆ t := by
    decide +kernel
  have he14 : ∃ t ∈ annulusTriangles, ({1, 4} : Finset (Fin 6)) ⊆ t := by decide +kernel
  have adj : ∀ u v : annulus.vertexFinset hK, u ≠ v →
      (∃ t ∈ annulusTriangles, ({(u : Fin 6), (v : Fin 6)} : Finset (Fin 6)) ⊆ t) →
      (SimpleGraph.fromRel fun u v : annulus.vertexFinset hK =>
        ({(u : Fin 6), (v : Fin 6)} : Finset (Fin 6)) ∈ annulus.faces).Reachable u v :=
    fun u v huv h => SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨huv, Or.inl ⟨Finset.insert_nonempty _ _, h⟩⟩)
  have hr : ∀ v : annulus.vertexFinset hK,
      (SimpleGraph.fromRel fun u v : annulus.vertexFinset hK =>
        ({(u : Fin 6), (v : Fin 6)} : Finset (Fin 6)) ∈ annulus.faces).Reachable
          ⟨0, hmem 0⟩ v := by
    intro v
    by_cases hv0 : v = ⟨0, hmem 0⟩
    · subst hv0
      exact SimpleGraph.Reachable.refl _
    · by_cases hv4 : (v : Fin 6) = 4
      · exact (adj ⟨0, hmem 0⟩ ⟨1, hmem 1⟩ (fun h => h01 (congrArg Subtype.val h))
          (h0 1 h14)).trans
          (adj ⟨1, hmem 1⟩ v (fun h => h14 ((congrArg Subtype.val h).trans hv4))
            (by rw [hv4]; exact he14))
      · exact adj ⟨0, hmem 0⟩ v (fun h => hv0 h.symm) (h0 v hv4)
  exact (SimpleGraph.connected_iff _).2 ⟨fun u v => (hr u).symm.trans (hr v), ⟨⟨0, hmem 0⟩⟩⟩

/-- Non-instance: two disjoint discs are not connected, in the sense `vertexModelBoundaryState`
asks (no two-point face joins `{0, 1, 2}` to `{3, 4, 5}`), so the state
`vertexModelBoundaryState` is not declared on them.
Catalogue: qt-def-vertex-model-hilbert-space-and-partition-function-with-bound. -/
theorem not_connected_twoDiscs (hK : twoDiscs.faces.Finite) :
    ¬ (SimpleGraph.fromRel fun u v : twoDiscs.vertexFinset hK =>
      ({(u : Fin 6), (v : Fin 6)} : Finset (Fin 6)) ∈ twoDiscs.faces).Connected := by
  intro hc
  have hF : hK.toFinset = univ.filter fun s => s.Nonempty ∧ ∃ t ∈ twoDiscsTriangles, s ⊆ t :=
    toFinset_ofTriangles twoDiscsTriangles hK
  have hV : twoDiscs.vertexFinset hK = univ := by
    rw [vertexFinset, hF]; decide +kernel
  have hmem : ∀ x : Fin 6, x ∈ twoDiscs.vertexFinset hK := fun x => hV ▸ mem_univ x
  have key : ∀ a b : Fin 6, a ≠ b →
      ((∃ t ∈ twoDiscsTriangles, ({a, b} : Finset (Fin 6)) ⊆ t) ∨
        ∃ t ∈ twoDiscsTriangles, ({b, a} : Finset (Fin 6)) ⊆ t) →
      (a.val < 3 ↔ b.val < 3) := by decide +kernel
  have hadj : ∀ u v : twoDiscs.vertexFinset hK,
      (SimpleGraph.fromRel fun u v : twoDiscs.vertexFinset hK =>
        ({(u : Fin 6), (v : Fin 6)} : Finset (Fin 6)) ∈ twoDiscs.faces).Adj u v →
      ((u : Fin 6).val < 3 ↔ (v : Fin 6).val < 3) := by
    intro u v h
    obtain ⟨hne, hf⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
    exact key u v (fun h' => hne (Subtype.ext h')) (hf.imp (fun h1 => h1.2) fun h1 => h1.2)
  have hreach : ∀ u v : twoDiscs.vertexFinset hK,
      (SimpleGraph.fromRel fun u v : twoDiscs.vertexFinset hK =>
        ({(u : Fin 6), (v : Fin 6)} : Finset (Fin 6)) ∈ twoDiscs.faces).Reachable u v →
      ((u : Fin 6).val < 3 ↔ (v : Fin 6).val < 3) := by
    rintro u v ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  exact absurd ((hreach ⟨0, hmem 0⟩ ⟨3, hmem 3⟩
    (((SimpleGraph.connected_iff _).1 hc).1 ⟨0, hmem 0⟩ ⟨3, hmem 3⟩)).1
      (show (0 : Fin 6).val < 3 by decide)) (show ¬(3 : Fin 6).val < 3 by decide)

/-- The cylinder is the identity of `H` (eq. (40) with `b = 2`): the annulus with six triangles
(`V = 6`, `E = 12`, `T = 6`, `χ = 0`, every vertex on one of the two boundary circles `0 – 1 – 2`
and `3 – 4 – 5`, which the six interior edges join) has `boundaryComponentCount = 2`, and its
`vertexModelBoundaryState` is `∑_i ζ_i x_i ⊗ x_i = ∑_i x_i ⊗ x_i`, because
`ζ_i = N_i^{-6/2} · N_i^6 · (N_i^{-1/2})^6 = 1 = N_i^χ` whatever the weights `N_i` are.
Catalogue: qt-def-vertex-model-hilbert-space-and-partition-function-with-bound. -/
theorem vertexModelBoundaryState_annulus {n : ℕ} (w : VertexModel.Weights n)
    (hK : annulus.faces.Finite) :
    annulus.boundaryComponentCount hK = 2 ∧
      annulus.vertexModelBoundaryState hK w (connected_annulus hK) =
        ∑ i, ⨂ₜ[ℂ] _, EuclideanSpace.basisFun (Fin n) ℂ i := by
  have hF : hK.toFinset = univ.filter fun s => s.Nonempty ∧ ∃ t ∈ annulusTriangles, s ⊆ t :=
    toFinset_ofTriangles annulusTriangles hK
  have hV : annulus.vertexFinset hK = univ := by
    rw [vertexFinset, hF]; decide +kernel
  have hT : annulus.triangleFinset hK = annulusTriangles := by
    rw [triangleFinset, hF]; decide +kernel
  have hE : annulus.boundaryEdgeFinset hK = twoCircles := by
    rw [boundaryEdgeFinset, hT, hF]; decide +kernel
  have hBV : annulus.boundaryVertexFinset hK = univ := by
    rw [boundaryVertexFinset, hE]; decide +kernel
  have hb : annulus.boundaryComponentCount hK = 2 := by
    rw [boundaryComponentCount, hE]
    exact card_connectedComponent_twoCircles _ (hBV ▸ mem_univ _) (hBV ▸ mem_univ _)
  have hT6 : annulusTriangles.card = 6 := by decide +kernel
  have hne : ∀ t ∈ annulusTriangles, t.Nonempty := by decide +kernel
  have hζ : ∀ i, annulus.vertexModelZeta hK w i = 1 := by
    intro i
    have hw : ∀ Δ ∈ annulus.triangleFinset hK,
        annulus.triangleWeight hK w (fun _ => i) Δ = (Real.sqrt (w.N i))⁻¹ := by
      intro Δ hΔ
      obtain ⟨x, hx⟩ := hne Δ (hT ▸ hΔ)
      rw [triangleWeight, sum_eq_single i]
      · exact if_pos fun _ _ => rfl
      · intro j _ hj
        exact if_neg fun h => hj (h ⟨x, hV ▸ mem_univ x⟩ hx).symm
      · intro hi; exact absurd (mem_univ i) hi
    obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ w.N i = s ^ 2 :=
      ⟨Real.sqrt (w.N i), Real.sqrt_pos.2 (w.pos i), (Real.sq_sqrt (w.pos i).le).symm⟩
    rw [vertexModelZeta, sum_filter, sum_eq_single (fun _ => i : annulus.Coloring hK n)]
    · rw [if_pos fun _ _ => rfl, coloringWeight, prod_congr rfl hw, prod_const, prod_const,
        card_univ, Fintype.card_coe, hBV, hV, hT, hs, Real.sqrt_sq hs0.le, card_fin, hT6]
      field_simp
    · intro φ _ hφ
      exact if_neg fun h => hφ (funext fun v => h v (hBV ▸ mem_univ _))
    · intro h; exact absurd (mem_univ _) h
  refine ⟨hb, ?_⟩
  rw [vertexModelBoundaryState, dif_neg (by rw [hb]; norm_num)]
  simp only [hζ, Complex.ofReal_one, one_smul]

end VertexModel.Sanity
