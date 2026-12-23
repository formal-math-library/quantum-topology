/-
Exactness of the finite chains of a lifted piece in the lowest degrees.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Connected

/-!
# Exactness in the lowest degrees

The finite chains of lifted cells of a lifted piece are exact at vertices and at edges: a
functional that kills the boundaries is there a constant, or a cocycle on the edges and so the
difference of a function of the vertices.

## Main definitions

* `TorusTheorem.cochain`: a functional on chains as a function of sets of vertices.

## Main results

* `TorusTheorem.IsLiftedPiece.exact_zero`, `exact_one`: the fields of
  `TorusTheorem.Incidence.IsGood`.
-/

open Set Topology Geometry
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

attribute [local instance] pointOrder

open Canon.SphereTheorem (IsCoveredPolyhedron liftedFaces)

section Cochain

variable {M T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E} {k : ℕ}

/-- The value of a functional on the cell with given vertices, zero if there is none. -/
def cochain (φ : (LiftedCell p K ρ k →₀ ℚ) →ₗ[ℚ] ℚ) (s : Finset T) : ℚ :=
  if hs : s ∈ liftedFaces p K ρ ∧ s.card = k + 1 then φ (Finsupp.single ⟨s, hs⟩ 1) else 0

/-- The cochain at a cell. -/
theorem cochain_val (φ : (LiftedCell p K ρ k →₀ ℚ) →ₗ[ℚ] ℚ) (x : LiftedCell p K ρ k) :
    cochain φ x.1 = φ (Finsupp.single x 1) :=
  dif_pos x.2

/-- A functional at a chain, by its cochain. -/
theorem eq_linearCombination_cochain (φ : (LiftedCell p K ρ k →₀ ℚ) →ₗ[ℚ] ℚ) :
    φ = Finsupp.linearCombination ℚ fun x => cochain φ x.1 := by
  ext x
  simp [cochain_val]

/-- A functional at the boundary of a cell. -/
theorem map_cellFace (φ : (LiftedCell p K ρ k →₀ ℚ) →ₗ[ℚ] ℚ) (x : LiftedCell p K ρ (k + 1)) :
    φ (cellFace p K ρ coord k x) =
      ∑ v ∈ x.1, vertexSign (coord ∘ p) x.1 v * cochain φ (x.1.erase v) := by
  conv_lhs => rw [eq_linearCombination_cochain φ]
  rw [linearCombination_cellFace, ← Finset.sum_attach x.1]
  exact Finset.sum_congr rfl fun v _ => rfl

/-- A functional at the boundary of an edge. -/
theorem map_cellFace_edge (φ : (LiftedCell p K ρ 0 →₀ ℚ) →ₗ[ℚ] ℚ) (e : LiftedCell p K ρ 1)
    {u v : T} (hne : (coord ∘ p) u ≠ (coord ∘ p) v) (he : e.1 = {u, v}) :
    φ (cellFace p K ρ coord 0 e) =
      vertexSign (coord ∘ p) e.1 u * (cochain φ {v} - cochain φ {u}) := by
  have huv : u ≠ v := fun h => hne (h ▸ rfl)
  have e₁ : ({u, v} : Finset T).erase u = {v} := Finset.erase_insert (by simpa using huv)
  have e₂ : ({u, v} : Finset T).erase v = {u} := by
    rw [Finset.pair_comm, Finset.erase_insert (by simpa using huv.symm)]
  rw [map_cellFace, he, Finset.sum_pair huv, vertexSign_pair hne, e₁, e₂]
  ring

end Cochain

variable {M T E : Type} [TopologicalSpace M] [TopologicalSpace T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

namespace IsLiftedPiece

variable (h : IsLiftedPiece p K ρ coord) (w₀ : T)

/-- A chain of vertices of total zero bounds. -/
theorem exact_zero (f : LiftedCell p K ρ 0 →₀ ℚ)
    (hf : Finsupp.linearCombination ℚ (fun _ : LiftedCell p K ρ 0 => (1 : ℚ)) f = 0) :
    ∃ u, (h.incidence w₀).d 0 u = f := by
  by_contra hn
  have := h.universal.simplyConnectedSpace
  obtain ⟨φ, hφf, hker⟩ := Submodule.exists_le_ker_of_notMem
    (p := LinearMap.range (Finsupp.linearCombination ℚ (cellFace p K ρ coord 0))) (v := f) hn
  have hedge : ∀ a ∈ liftedFaces p K ρ, ∀ u ∈ a, ∀ v ∈ a,
      cochain φ {u} = cochain φ {v} := by
    intro a ha u hu v hv
    rcases eq_or_ne u v with rfl | huv
    · rfl
    let e : LiftedCell p K ρ 1 := ⟨{u, v}, IsCoveredPolyhedron.down_closed ha
      (by simp [Finset.insert_subset_iff, hu, hv]) (Finset.insert_nonempty _ _),
      Finset.card_pair huv⟩
    have h0 : φ (cellFace p K ρ coord 0 e) = 0 := hker ⟨Finsupp.single e 1, by simp⟩
    rw [map_cellFace_edge φ e (fun e' => huv (h.covered.injOn_coord ha hu hv e')) rfl] at h0
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (vertexSign_ne_zero _ _ _))).symm
  obtain ⟨w⟩ := nonempty_piece h w₀
  obtain ⟨t, -, v, hv, -⟩ := exists_vertex_pieceAt h w₀ w
  have hconst : φ = cochain φ {v} •
      Finsupp.linearCombination ℚ (fun _ : LiftedCell p K ρ 0 => (1 : ℚ)) := by
    ext x
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 x.2.2
    have hc := eq_of_forall_edge h.covered h.image_space (fun y => cochain φ {y}) hedge x.2.1
      t.2.1 (show u ∈ x.1 by simp [hu]) hv
    simp only [← hu, cochain_val] at hc
    simpa using hc
  exact hφf (by rw [hconst, LinearMap.smul_apply, hf, smul_zero])

/-- A cycle of edges bounds. -/
theorem exact_one (f : LiftedCell p K ρ 1 →₀ ℚ) (hf : (h.incidence w₀).d 0 f = 0) :
    ∃ u, (h.incidence w₀).d 1 u = f := by
  by_contra hn
  have := h.universal.simplyConnectedSpace
  obtain ⟨φ, hφf, hker⟩ := Submodule.exists_le_ker_of_notMem
    (p := LinearMap.range (Finsupp.linearCombination ℚ (cellFace p K ρ coord 1))) (v := f) hn
  set c := coord ∘ p with hc
  let ω : T → T → ℚ := fun u v => vertexSign c {u, v} u * cochain φ {u, v}
  have hω0 : ∀ u, ω u u = 0 := fun u => by simp [ω, cochain]
  have hanti : ∀ {a : Finset T} {u v : T}, a ∈ liftedFaces p K ρ → u ∈ a → v ∈ a →
      ω v u = -ω u v := by
    intro a u v ha hu hv
    rcases eq_or_ne u v with rfl | huv
    · simp [hω0]
    simp only [ω, Finset.pair_comm v u]
    rw [vertexSign_pair (c := c) fun e => huv (h.covered.injOn_coord ha hu hv e), neg_mul]
  obtain ⟨ψ, hψ⟩ := exists_vertexPotential h.covered h.image_space ω fun a ha u hu v hv x hx => by
    rcases eq_or_ne u v with rfl | huv
    · rw [hω0, zero_add]
    rcases eq_or_ne v x with rfl | hvx
    · rw [hω0, add_zero]
    rcases eq_or_ne u x with rfl | hux
    · rw [hω0, hanti ha hu hv, add_neg_cancel]
    have hsub : ({u, v, x} : Finset T) ⊆ a := by simp [Finset.insert_subset_iff, hu, hv, hx]
    let t : LiftedCell p K ρ 2 := ⟨{u, v, x}, IsCoveredPolyhedron.down_closed ha hsub
      (Finset.insert_nonempty _ _), by simp [huv, hvx, hux]⟩
    have h0 : φ (cellFace p K ρ coord 1 t) = 0 := hker ⟨Finsupp.single t 1, by simp⟩
    have e₁ : ({u, v, x} : Finset T).erase u = {v, x} := Finset.erase_insert (by simp [huv, hux])
    have e₂ : ({u, v, x} : Finset T).erase v = {u, x} := by
      rw [Finset.insert_comm, Finset.erase_insert (by simp [huv.symm, hvx])]
    have e₃ : ({u, v, x} : Finset T).erase x = {u, v} := by
      rw [Finset.pair_comm v x, Finset.insert_comm, Finset.erase_insert
        (by simp [hux.symm, hvx.symm])]
    rw [map_cellFace, Finset.sum_insert (by simp [huv, hux]), Finset.sum_pair hvx] at h0
    simp only [t, e₁, e₂, e₃] at h0
    have hinj := (h.covered.injOn_coord ha).mono (Finset.coe_subset.2 hsub)
    have s₁ := vertexSign_mul_erase (c := c) hinj (v := u) (u := v) (by simp) (by simp) huv
    have s₂ := vertexSign_mul_erase (c := c) hinj (v := x) (u := u) (by simp) (by simp) hux.symm
    rw [e₁, e₂] at s₁
    rw [e₁, e₃, vertexSign_pair (c := c) fun e => hvx (h.covered.injOn_coord ha hv hx e)] at s₂
    refine mul_left_cancel₀ (mul_ne_zero (vertexSign_ne_zero c {u, v, x} u)
      (vertexSign_ne_zero c {v, x} v)) ?_
    simp only [ω]
    linear_combination h0 +
      cochain φ {v, x} * vertexSign c {u, v, x} u * vertexSign_mul_self c {v, x} v +
      cochain φ {u, v} * (-vertexSign c {u, v} u * s₂ +
        vertexSign c {u, v, x} x * vertexSign_mul_self c {u, v} u) -
      cochain φ {u, x} * (vertexSign c {u, x} u * s₁ -
        vertexSign c {u, v, x} v * vertexSign_mul_self c {u, x} u)
  let L : (LiftedCell p K ρ 1 →₀ ℚ) →ₗ[ℚ] ℚ :=
    (Finsupp.linearCombination ℚ fun x : LiftedCell p K ρ 0 => ∑ y ∈ x.1, ψ y).comp
      (Finsupp.linearCombination ℚ (cellFace p K ρ coord 0))
  have hL : φ = L := by
    ext e
    obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.1 e.2.2
    have hu : u ∈ e.1 := by simp [he]
    have hv : v ∈ e.1 := by simp [he]
    have hpt : ∀ {y}, y ∈ e.1 → cochain (Finsupp.linearCombination ℚ
        fun x : LiftedCell p K ρ 0 => ∑ y ∈ x.1, ψ y) {y} = ψ y := fun {y} hy => by
      refine (cochain_val _ (⟨{y}, IsCoveredPolyhedron.down_closed e.2.1
        (Finset.singleton_subset_iff.2 hy) (Finset.singleton_nonempty y),
        Finset.card_singleton y⟩ : LiftedCell p K ρ 0)).trans ?_
      simp
    simp only [L, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      Finsupp.linearCombination_single, one_smul]
    rw [map_cellFace_edge _ e (fun e' => huv (h.covered.injOn_coord e.2.1 hu hv e')) he, hpt hu,
      hpt hv, ← cochain_val φ e, ← hψ e.1 e.2.1 u hu v hv, he]
    simp only [ω, ← hc]
    rw [← mul_assoc, vertexSign_mul_self, one_mul]
  exact hφf (by
    rw [hL]
    show Finsupp.linearCombination ℚ _ ((h.incidence w₀).d 0 f) = 0
    rw [hf, map_zero])

end IsLiftedPiece

end TorusTheorem
