import Canon.Geometry.Manifold.Instances.Stiefel.Frames
import Canon.Geometry.Manifold.Instances.Grassmannian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tests for the Stiefel manifold of frames

Examples and non-examples of frames, the values `V_0(F)`, `V_1(F) = F ∖ 0`, `V_n(F) = ∅` for
`n > dim F`, `V_n(ℝⁿ) = GL_n(ℝ)`, the characterisation by the dimension of the span, and the link
with the bare type `StiefelManifold ℝ F n`.
-/

namespace StiefelManifold

open TopologicalSpace Module

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Membership in `V_n(F)` is linear independence. -/
theorem mem_opens {v : Fin n → F} : v ∈ opens F n ↔ LinearIndependent ℝ v :=
  Iff.rfl

/-! ### Examples and non-examples -/

/-- The first `n` standard basis vectors `e₁, …, eₙ` form an `n`-frame of `ℝ^{n+k}`: the source's
`V_n(ℝ^{n+k})` is never empty. -/
theorem standardFrame_mem (n k : ℕ) :
    (fun i : Fin n => EuclideanSpace.single (Fin.castAdd k i) (1 : ℝ)) ∈
      opens (EuclideanSpace ℝ (Fin (n + k))) n := by
  have e : (fun i : Fin n => EuclideanSpace.single (Fin.castAdd k i) (1 : ℝ)) =
      ⇑(EuclideanSpace.basisFun (Fin (n + k)) ℝ).toBasis ∘ Fin.castAdd k := by
    funext i
    simp
  rw [mem_opens, e]
  exact (EuclideanSpace.basisFun (Fin (n + k)) ℝ).toBasis.linearIndependent.comp _
    (Fin.castAdd_injective n k)

/-- `((1, 0), (1, 1))` is a `2`-frame of `ℝ²`; it is not orthonormal: frames need not be. -/
theorem shear_mem :
    ![!₂[(1 : ℝ), 0], !₂[1, 1]] ∈ opens (EuclideanSpace ℝ (Fin 2)) 2 := by
  refine linearIndependent_fin2.2 ⟨fun h => ?_, fun a h => ?_⟩
  · have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    simp at this
  · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
    simp at h0 h1
    rw [h1] at h0
    exact zero_ne_one h0

/-- `((1, 0), (2, 0))` is not a `2`-frame of `ℝ²`, although its two vectors are nonzero and
distinct. -/
theorem parallel_not_mem :
    ![!₂[(1 : ℝ), 0], !₂[2, 0]] ∉ opens (EuclideanSpace ℝ (Fin 2)) 2 := by
  intro h
  refine (linearIndependent_fin2.1 h).2 (1 / 2) ?_
  ext i
  fin_cases i <;> simp

/-- `((1, 0), (0, 1), (1, 1))` is not a `3`-frame of `ℝ²`, although any two of its vectors are
linearly independent. -/
theorem coplanar_not_mem :
    ![!₂[(1 : ℝ), 0], !₂[0, 1], !₂[1, 1]] ∉ opens (EuclideanSpace ℝ (Fin 2)) 3 := by
  intro h
  have h1 := Fintype.linearIndependent_iff.1 h ![1, 1, -1] (by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three]) 0
  simp at h1

/-- A tuple with a repeated vector is not a frame. -/
theorem not_mem_of_eq {v : Fin n → F} {i j : Fin n} (hij : i ≠ j) (h : v i = v j) :
    v ∉ opens F n :=
  fun hv => hij (hv.injective h)

/-- A tuple containing the zero vector is not a frame. -/
theorem not_mem_of_eq_zero {v : Fin n → F} {i : Fin n} (h : v i = 0) : v ∉ opens F n :=
  fun hv => hv.ne_zero i h

/-- Orthonormal frames are frames. -/
theorem mem_of_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : Fin n → E} (hv : Orthonormal ℝ v) : v ∈ opens E n :=
  hv.linearIndependent

/-! ### Values -/

/-- `V_0(F)` is the whole (one-point) product `F⁰`: the empty tuple is a frame. -/
theorem opens_zero : opens F 0 = ⊤ :=
  Opens.ext <| Set.eq_univ_of_forall fun _ => linearIndependent_empty_type

/-- A `1`-frame is a nonzero vector. -/
theorem mem_opens_one {v : Fin 1 → F} : v ∈ opens F 1 ↔ v 0 ≠ 0 := by
  rw [mem_opens, linearIndependent_unique_iff]; rfl

/-- The source's example `V_1(F) = F ∖ 0`: under the identification `F¹ = F`, the Stiefel manifold
of `1`-frames is the complement of the origin. -/
theorem coe_opens_one :
    (opens F 1 : Set (Fin 1 → F)) = Homeomorph.funUnique (Fin 1) F ⁻¹' {0}ᶜ := by
  ext v
  exact mem_opens_one

/-- The source's example `V_1(F) = F ∖ 0`, as a homeomorphism of spaces. -/
def oneHomeomorph : opens F 1 ≃ₜ {x : F // x ≠ 0} :=
  (Homeomorph.funUnique (Fin 1) F).subtype fun _ => mem_opens_one

@[simp]
theorem oneHomeomorph_apply (v : opens F 1) : (oneHomeomorph v : F) = (v : Fin 1 → F) 0 :=
  rfl

/-- There are no `n`-frames in a space of dimension less than `n`. -/
theorem opens_eq_bot [FiniteDimensional ℝ F] (h : finrank ℝ F < n) : opens F n = ⊥ := by
  refine Opens.ext (Set.eq_empty_of_forall_notMem fun v hv => ?_)
  have := (mem_opens.1 hv).fintype_card_le_finrank
  simp only [Fintype.card_fin] at this
  omega

/-- There are no `2`-frames in the real line. -/
theorem opens_real_two : opens ℝ 2 = ⊥ :=
  opens_eq_bot (by simp)

/-! ### Characterisations -/

/-- A tuple is an `n`-frame exactly when it spans an `n`-plane: this is what makes the map
`V_n(F) → G_n(F)`, `v ↦ span v`, land in the Grassmannian. -/
theorem mem_opens_iff_finrank_span {v : Fin n → F} :
    v ∈ opens F n ↔ finrank ℝ (Submodule.span ℝ (Set.range v)) = n := by
  rw [mem_opens, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, eq_comm]
  rfl

/-- For `F = ℝᵐ`: an `n`-tuple is a frame exactly when the `n × m` matrix of its coordinates has
rank `n`. -/
theorem mem_opens_pi_iff_rank {m : ℕ} {v : Fin n → Fin m → ℝ} :
    v ∈ opens (Fin m → ℝ) n ↔ (Matrix.of v).rank = n := by
  rw [mem_opens_iff_finrank_span, Matrix.rank_eq_finrank_span_row]
  rfl

/-- `V_n(ℝⁿ) = GL_n(ℝ)`: the `n`-frames of `ℝⁿ` are the invertible `n × n` matrices. -/
theorem mem_opens_pi_iff_isUnit_det {v : Fin n → Fin n → ℝ} :
    v ∈ opens (Fin n → ℝ) n ↔ IsUnit (Matrix.of v).det := by
  rw [mem_opens, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  rfl

/-! ### Properties -/

/-- A subtuple of a frame is a frame (e.g. forgetting the last vector, `V_{n+1}(F) → V_n(F)`). -/
theorem comp_mem {m : ℕ} {v : Fin n → F} (hv : v ∈ opens F n) {f : Fin m → Fin n}
    (hf : Function.Injective f) : v ∘ f ∈ opens F m :=
  hv.comp f hf

/-- An injective linear map carries frames to frames, and only frames. -/
theorem map_mem_iff {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (g : F →ₗ[ℝ] F')
    (hg : Function.Injective g) {v : Fin n → F} : g ∘ v ∈ opens F' n ↔ v ∈ opens F n :=
  g.linearIndependent_iff_of_injOn hg.injOn

/-- The source's `V_n(ℝ^{n+k})`, in coordinates: an `n`-tuple of vectors of `ℝ^{n+k}` is an
`n`-frame exactly when the `n × (n + k)` matrix of its coordinates has rank `n`. -/
theorem mem_opens_euclidean_iff_rank {k : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin (n + k))} :
    v ∈ opens (EuclideanSpace ℝ (Fin (n + k))) n ↔
      (Matrix.of fun i j => v i j : Matrix (Fin n) (Fin (n + k)) ℝ).rank = n := by
  rw [← map_mem_iff (WithLp.linearEquiv 2 ℝ (Fin (n + k) → ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin (n + k) → ℝ)).injective, mem_opens_pi_iff_rank]
  rfl

/-- `V_n(F)` is an open subset of the product `Fⁿ`. -/
theorem isOpen_coe : IsOpen (opens F n : Set (Fin n → F)) :=
  (opens F n).isOpen

/-- `V_n(F)` has the subspace topology of the product: the inclusion is an open embedding. -/
theorem isOpenEmbedding_val : Topology.IsOpenEmbedding (Subtype.val : opens F n → Fin n → F) :=
  (opens F n).isOpenEmbedding'

/-- `V_1(F)` is not closed in `F` (for `F ≠ 0`): the Stiefel manifold of all frames is open and not
compact, unlike the manifold of orthonormal frames. -/
theorem not_isClosed_opens_one [Nontrivial F] : ¬ IsClosed (opens F 1 : Set (Fin 1 → F)) := by
  intro hc
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  rcases isClopen_iff.1 ⟨hc, isOpen_coe⟩ with h | h
  · have : (fun _ => x) ∈ (opens F 1 : Set (Fin 1 → F)) := mem_opens_one.2 hx
    rw [h] at this
    exact this
  · have : (fun _ => (0 : F)) ∈ (opens F 1 : Set (Fin 1 → F)) := h ▸ Set.mem_univ _
    exact mem_opens_one.1 this rfl

/-! ### Link with the bare type of frames -/

/-- The space underlying `StiefelManifold.opens F n` is the type `StiefelManifold ℝ F n` of
linearly independent `n`-tuples used for the Grassmannian. -/
theorem coeSort_opens : ↥(opens F n) = StiefelManifold ℝ F n :=
  rfl

/-- ... and its subspace topology is the one that `StiefelManifold ℝ F n` carries as a subtype of
the product. -/
theorem topologicalSpace_eq :
    (inferInstance : TopologicalSpace (opens F n)) =
      (inferInstance : TopologicalSpace (StiefelManifold ℝ F n)) :=
  rfl

end StiefelManifold
