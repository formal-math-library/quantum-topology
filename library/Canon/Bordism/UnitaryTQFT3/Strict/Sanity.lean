/-
Tests for unitary theories with exact values.
-/
import Canon.Bordism.UnitaryTQFT3.Strict
import Canon.Bordism.UnitaryTQFT3.Sanity
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Tests for `BordismB.UnitaryTQFT3.IsStrict`

* Example: the colouring theories, with `n` colours the number `n` for the 3-sphere.
* Non-example: the colouring theory with every vector replaced by its negative, the same theory up
  to phases.
* Properties: the identity diffeomorphism gives the identity map, the empty 3-manifold has the
  number `1`, the number of a double is the square of the norm of the half, exchanging the halves
  conjugates the number, the doubled cylinder has as number exactly the dimension of the space,
  gluing two disjoint unions along a common part is exact, and the number of the mapping torus of a
  diffeomorphism `f`, the cylinder with its ends glued through `f`, is exactly the trace of `U f`.
-/

namespace BordismB.UnitaryTQFT3StrictSanity

noncomputable section

open CategoryTheory MonoidalCategory ClosedOrientedManifold Colouring ColouringSurface
open ColouringTQFT3 UnitaryTQFT3Sanity
open scoped Manifold ContDiff TensorProduct ComplexConjugate

variable {T : UnitaryTQFT3}

/-- **Example.**  The colouring theories are strict. -/
theorem isStrict_colouring (n : ℕ) : (UnitaryTQFT3.colouring n).IsStrict where
  inner_tensor_eq M N x x' y y' := inner_tensorEquiv M N x x' y y'
  U_trans_eq f _ g _ x := reindex_trans f g x
  U_sumCongr_eq f _ g _ x y := reindex_sumCongr f g x y
  U_sumComm_eq M N x y := reindex_sumComm M N x y
  U_sumAssoc_eq M N P x y z := reindex_sumAssoc M N P x y z
  U_sumEmpty_eq M x y := reindex_sumEmpty M x y
  conj_U_eq _ _ _ := rfl
  conj_conj_eq M x := conjVector_conjVector M x
  conj_tensor_eq M N x y := conjVector_tensorEquiv M N x y
  U_vec_eq f _ S₁ S₂ ψ _ h := reindex_vector_mk f S₁ S₂ ψ h
  vec_empty_eq := unitIso_vector_id
  vec_sum_eq s t := vector_sum s t
  vec_opposite_eq s := vector_opposite s
  vec_glue_eq s₁ s₂ := unitIso_vector_comp_reverse s₁ s₂
  vec_cylinder_eq _ x y := inner_vector_bendIn x y
  vec_glueAlong_eq {M₁ M₂ M₃} s₁ s₂ := by
    have h := vector_glueAlong (n := n) s₁ s₂
    rw [← innerₛₗ_comp_conjIso] at h
    exact h

/-- **Example.**  For every `n` a strict theory has a space of dimension `n` for the 2-sphere and
the number `n`, exactly, for the 3-sphere. -/
theorem exists_isStrict (n : ℕ) : ∃ T : UnitaryTQFT3, T.IsStrict ∧
    Module.finrank ℂ (T.H sphereTwo) = n ∧ T.closedValue sphereThree = n :=
  ⟨_, isStrict_colouring n, finrank_colouring_sphereTwo n, closedValue_colouring_sphere n⟩

/-- **Example.**  A strict theory exists. -/
theorem exists_strict_theory : ∃ T : UnitaryTQFT3, T.IsStrict :=
  ⟨_, isStrict_colouring 1⟩

/-- The identity diffeomorphism gives the identity map, not only up to a phase, by the composition
law alone. -/
theorem U_refl (h : T.IsStrict) (M : ClosedOrientedManifold 2)
    (hf : M.orientation.Preserves M.orientation (Diffeomorph.refl (𝓡 2) M.carrier ∞)) (x : T.H M) :
    T.U (Diffeomorph.refl (𝓡 2) M.carrier ∞) hf x = x :=
  ((T.U (Diffeomorph.refl (𝓡 2) M.carrier ∞) hf).injective
    (h.U_trans_eq _ hf _ hf x)).symm

/-- The empty 3-manifold has the number `1`. -/
theorem unit_vec_empty (h : T.IsStrict) : T.unit (T.vec (Hom.id (empty 2))) = 1 :=
  h.vec_empty_eq

/-- The number of a double is the square of the norm of the half, a real number `≥ 0`. -/
theorem unit_double (h : T.IsStrict) {M : ClosedOrientedManifold 2} (s : Hom (empty 2) M) :
    T.unit (T.vec (s.comp s.reverse)) = ((‖T.vec s‖ ^ 2 : ℝ) : ℂ) := by
  rw [h.vec_glue_eq, inner_self_eq_norm_sq_to_K]
  simp

/-- Exchanging the halves of a closed manifold conjugates its number. -/
theorem unit_swap (h : T.IsStrict) {M : ClosedOrientedManifold 2} (s t : Hom (empty 2) M) :
    T.unit (T.vec (t.comp s.reverse)) = conj (T.unit (T.vec (s.comp t.reverse))) := by
  rw [h.vec_glue_eq, h.vec_glue_eq, inner_conj_symm]

/-- The doubled cylinder over a surface has as number exactly the dimension of its space. -/
theorem unit_doubled_cylinder (h : T.IsStrict) (M : ClosedOrientedManifold 2) :
    T.unit (T.vec ((Hom.mk (cylinder M).bendIn).comp (Hom.mk (cylinder M).bendIn).reverse)) =
      (Module.finrank ℂ (T.H M) : ℂ) := by
  have h' := norm_double T (Hom.mk (cylinder M).bendIn)
  rw [norm_doubled_cylinder T M] at h'
  rw [unit_double h, ← h']
  simp

/-- Gluing `a ⊔ c` and `b ⊔ c̄` along the boundary of `c` gives exactly `‖c‖²` times the tensor
product of `a` and `b`. -/
theorem vec_glueAlong_sum (h : T.IsStrict) {M₁ M₂ M₃ : ClosedOrientedManifold 2}
    (a : Hom (empty 2) M₁) (b : Hom (empty 2) M₂) (c : Hom (empty 2) M₃) :
    T.vec (Hom.glueAlong
      (CategoryStruct.comp (λ_ (𝟙_ (ClosedOrientedManifold 2))).inv
        ((a : 𝟙_ (ClosedOrientedManifold 2) ⟶ M₁) ⊗ₘ (c : 𝟙_ (ClosedOrientedManifold 2) ⟶ M₃)))
      (CategoryStruct.comp (λ_ (𝟙_ (ClosedOrientedManifold 2))).inv
        ((b : 𝟙_ (ClosedOrientedManifold 2) ⟶ M₂) ⊗ₘ
          (c.opposite : 𝟙_ (ClosedOrientedManifold 2) ⟶ M₃.reverse)))) =
      ((‖T.vec c‖ ^ 2 : ℝ) : ℂ) • T.tensor M₁ M₂ (T.vec a ⊗ₜ[ℂ] T.vec b) := by
  rw [h.vec_glueAlong_eq, h.vec_sum_eq, h.vec_sum_eq, h.vec_opposite_eq]
  simp only [LinearEquiv.symm_apply_apply, tensorContract, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, LinearMap.id_apply, TensorProduct.rid_tmul, map_smul]
  congr 1
  change inner ℂ (T.conj M₃ (T.vec c)) (T.conj M₃ (T.vec c)) = _
  rw [inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map]
  simp

/-- The vector of the cylinder is the identity map: the sum of `bᵢ ⊗ b̄ᵢ` over an orthonormal
basis `b`. -/
theorem vec_cylinder_eq_sum (h : T.IsStrict) (M : ClosedOrientedManifold 2) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (T.H M)) :
    T.vec (Hom.mk (cylinder M).bendIn) =
      ∑ i, T.tensor M M.reverse (b i ⊗ₜ[ℂ] T.conj M (b i)) := by
  refine ext_inner_left ℂ fun z => ?_
  obtain ⟨z, rfl⟩ := (T.tensor M M.reverse).surjective z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x w =>
    obtain ⟨y, rfl⟩ := (T.conj M).surjective w
    rw [h.vec_cylinder_eq, inner_sum]
    simp only [h.inner_tensor_eq, inner_conj_conj, OrthonormalBasis.sum_inner_mul_inner]
  | add u v hu hv => rw [map_add, inner_add_left, inner_add_left, hu, hv]

/-- **Property.**  The number of the mapping torus of a diffeomorphism `f` of a surface `Σ`, the
cylinder over `Σ` with its two ends glued through `f`, is exactly the trace of `U f`. -/
theorem unit_mappingTorus_eq_trace (h : T.IsStrict) (M : ClosedOrientedManifold 2)
    (f : SurfaceDiffeo M M) (hf : M.orientation.Preserves M.orientation f)
    (hr : M.reverse.orientation.Preserves M.reverse.orientation
      (Diffeomorph.refl (𝓡 2) M.reverse.carrier ∞)) :
    T.unit (T.vec ((Hom.mk ((cylinder M).bendIn.relabelOut
        (sumCongr (M' := M.reverse) (N' := M.reverse) f
          (Diffeomorph.refl (𝓡 2) M.reverse.carrier ∞)) (preserves_sumCongr hf hr))).comp
      (Hom.mk (cylinder M).bendIn).reverse)) =
      LinearMap.trace ℂ (T.H M) (T.U f hf).toLinearEquiv.toLinearMap := by
  have hU : T.U (sumCongr (M' := M.reverse) (N' := M.reverse) f
      (Diffeomorph.refl (𝓡 2) M.reverse.carrier ∞)) (preserves_sumCongr hf hr)
      (T.vec (Hom.mk (cylinder M).bendIn)) = T.vec (Hom.mk ((cylinder M).bendIn.relabelOut
        (sumCongr (M' := M.reverse) (N' := M.reverse) f
          (Diffeomorph.refl (𝓡 2) M.reverse.carrier ∞)) (preserves_sumCongr hf hr))) :=
    h.U_vec_eq _ _ _ _ (Diffeomorph.refl _ _ _)
      (fun x => Manifold.Orientation.preservesAt_id _ x) fun x => by
        rw [relabelOut_outCollar, Diffeomorph.symm_apply_apply]; rfl
  have hv : ∀ x y : T.H M, inner ℂ (T.vec (Hom.mk (cylinder M).bendIn))
      (T.tensor M M.reverse (x ⊗ₜ[ℂ] T.conj M y)) = inner ℂ y x := fun x y => by
    rw [← inner_conj_symm, h.vec_cylinder_eq, inner_conj_symm]
  let b := stdOrthonormalBasis ℂ (T.H M)
  have hsum := congrArg (T.U (sumCongr (M' := M.reverse) (N' := M.reverse) f
      (Diffeomorph.refl (𝓡 2) M.reverse.carrier ∞)) (preserves_sumCongr hf hr))
    (vec_cylinder_eq_sum h M b)
  rw [h.vec_glue_eq, ← hU, hsum, map_sum, inner_sum, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.U_sumCongr_eq (M' := M.reverse) (N' := M.reverse) f hf _ hr, U_refl h M.reverse hr, hv]
  rfl

/-- **Property.**  The identity gives the doubled cylinder back: its mapping torus, `Σ × S¹`, has
the trace of the identity as number, the dimension of `H Σ`. -/
theorem trace_U_refl (h : T.IsStrict) (M : ClosedOrientedManifold 2)
    (hf : M.orientation.Preserves M.orientation (Diffeomorph.refl (𝓡 2) M.carrier ∞)) :
    LinearMap.trace ℂ (T.H M)
        (T.U (Diffeomorph.refl (𝓡 2) M.carrier ∞) hf).toLinearEquiv.toLinearMap =
      (Module.finrank ℂ (T.H M) : ℂ) := by
  rw [show (T.U (Diffeomorph.refl (𝓡 2) M.carrier ∞) hf).toLinearEquiv.toLinearMap =
      LinearMap.id from LinearMap.ext fun x => U_refl h M hf x]
  exact LinearMap.trace_id ℂ (T.H M)

/-- **Non-example.**  The colouring theory with every vector replaced by its negative has the same
numbers up to phases and is not strict: its empty 3-manifold has the number `-1`. -/
theorem not_isStrict_neg (n : ℕ) :
    ¬ (rephase (UnitaryTQFT3.colouring n) (fun _ _ => -1) fun _ _ => by simp).IsStrict := by
  intro h
  have h0 := h.vec_empty_eq
  change (UnitaryTQFT3.colouring n).unit
    ((-1 : ℂ) • (UnitaryTQFT3.colouring n).vec (Hom.id (empty 2))) = 1 at h0
  rw [map_smul, (isStrict_colouring n).vec_empty_eq] at h0
  norm_num at h0

/-- **Non-example.**  So the laws up to phases do not imply the exact ones. -/
theorem exists_not_isStrict : ∃ T : UnitaryTQFT3, ¬ T.IsStrict :=
  ⟨_, not_isStrict_neg 1⟩

end

end BordismB.UnitaryTQFT3StrictSanity
