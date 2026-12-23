import Canon.AlgebraicTopology.Spectrum.Diagram.LinearIsometryEquivCat
import Canon.AlgebraicTopology.Spectrum.Diagram.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Isometry
import Mathlib.CategoryTheory.Iso
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for the category `I`

Every object is isomorphic to exactly one `ℝⁿ`, there are no morphisms between different
dimensions, composition is composition of maps, evaluation is continuous on the morphism spaces,
the rotations give a path in `I(ℝ², ℝ²)` from the identity to the antipodal map, morphisms keep
norms, and `I(ℝⁿ, ℝⁿ)` is `O(n)` as a space.

There is an object of every dimension, the zero space included, and every norm satisfies the
parallelogram law. Direct sum makes `I` symmetric monoidal with unit `{0}`, and the permutation
matrices give a faithful strong symmetric monoidal functor `ι : Σ → I` through which `S_Σ`
factors.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace LinearIsometryEquivCat.Sanity

/-- Every object is isomorphic to some `ℝⁿ`: the skeleton of `I`. -/
theorem exists_iso_euclidean (V : LinearIsometryEquivCat.{0}) :
    ∃ n : ℕ, Nonempty (V ≅ LinearIsometryEquivCat.mk (EuclideanSpace ℝ (Fin n))) :=
  ⟨_, ⟨⟨(stdOrthonormalBasis ℝ V.carrier).repr, (stdOrthonormalBasis ℝ V.carrier).repr.symm,
    LinearIsometryEquiv.self_trans_symm _, LinearIsometryEquiv.symm_trans_self _⟩⟩⟩

/-- There is no morphism to a space of larger dimension. -/
theorem isEmpty_hom_of_finrank_lt (V W : LinearIsometryEquivCat.{0})
    (h : Module.finrank ℝ V.carrier < Module.finrank ℝ W.carrier) : IsEmpty (V ⟶ W) :=
  ⟨fun e => h.ne (show V.carrier ≃ₗᵢ[ℝ] W.carrier from e).toLinearEquiv.finrank_eq⟩

/-- The composite applies the first morphism first. -/
theorem comp_apply {U V W : LinearIsometryEquivCat.{0}} (e : U ⟶ V) (f : V ⟶ W) (u : U.carrier) :
    (show U.carrier ≃ₗᵢ[ℝ] W.carrier from e ≫ f) u =
      (show V.carrier ≃ₗᵢ[ℝ] W.carrier from f) ((show U.carrier ≃ₗᵢ[ℝ] V.carrier from e) u) :=
  rfl

/-- Evaluation at a vector is continuous on the morphism space. -/
theorem continuous_eval {V W : LinearIsometryEquivCat.{0}} (v : V.carrier) :
    Continuous fun e : V ⟶ W => (show V.carrier ≃ₗᵢ[ℝ] W.carrier from e) v :=
  ((ContinuousLinearMap.apply ℝ W.carrier v).continuous.comp continuous_induced_dom).congr
    fun _ => rfl

/-- The plane: the complex numbers as a real inner product space. -/
abbrev plane : LinearIsometryEquivCat.{0} := ⟨ℂ⟩

/-- The rotations form a path in `I(ℝ², ℝ²)` from the identity to `v ↦ -v`. -/
theorem exists_path_id_neg :
    ∃ γ : ℝ → (plane ⟶ plane), Continuous γ ∧ γ 0 = 𝟙 plane ∧
      ∀ v : ℂ, (show ℂ ≃ₗᵢ[ℝ] ℂ from γ Real.pi) v = -v := by
  refine ⟨fun t => rotation (Circle.exp t), continuous_induced_rng.2 ?_, ?_, fun v => ?_⟩
  · exact ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp
      (continuous_subtype_val.comp Circle.exp.continuous)).congr fun t =>
        ContinuousLinearMap.ext fun v => by
          change ((Circle.exp t : Circle) : ℂ) * v = rotation (Circle.exp t) v
          simp [rotation_apply]
  · exact LinearIsometryEquiv.ext fun v => by
      change rotation (Circle.exp 0) v = v
      simp
  · change rotation (Circle.exp Real.pi) v = -v
    simp [rotation_apply, Complex.exp_pi_mul_I]

/-- Morphisms keep norms. -/
theorem norm_hom {V W : LinearIsometryEquivCat.{0}} (e : V ⟶ W) (v : V.carrier) :
    ‖(show V.carrier ≃ₗᵢ[ℝ] W.carrier from e) v‖ = ‖v‖ :=
  LinearIsometryEquiv.norm_map _ v

/-- Scaling by `2` is an invertible linear map of the line and no morphism of `I`. -/
theorem not_exists_hom_scale_two :
    ¬ ∃ e : LinearIsometryEquivCat.mk ℝ ⟶ LinearIsometryEquivCat.mk ℝ,
      ∀ v : ℝ, (show ℝ ≃ₗᵢ[ℝ] ℝ from e) v = 2 * v := by
  rintro ⟨e, he⟩
  have h : ‖(show ℝ ≃ₗᵢ[ℝ] ℝ from e) 1‖ = ‖(1 : ℝ)‖ := LinearIsometryEquiv.norm_map _ 1
  rw [he] at h
  norm_num at h

open Matrix in
/-- `I(ℝⁿ, ℝⁿ)` is homeomorphic to the group of orthogonal matrices. -/
theorem nonempty_hom_homeomorph_orthogonalGroup (n : ℕ) :
    Nonempty ((LinearIsometryEquivCat.mk.{0} (EuclideanSpace ℝ (Fin n)) ⟶
        LinearIsometryEquivCat.mk.{0} (EuclideanSpace ℝ (Fin n))) ≃ₜ
      Matrix.orthogonalGroup (Fin n) ℝ) := by
  let Φ := toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  have hc : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ.toAlgEquiv.toLinearMap
  have hc' : Continuous Φ.symm :=
    LinearMap.continuous_of_finiteDimensional Φ.symm.toAlgEquiv.toLinearMap
  exact ⟨{
    toFun := fun e => ⟨Φ.symm (Unitary.linearIsometryEquiv.symm e).1,
      Unitary.map_mem Φ.symm (Unitary.linearIsometryEquiv.symm e).2⟩
    invFun := fun A => Unitary.linearIsometryEquiv ⟨Φ A.1, Unitary.map_mem Φ A.2⟩
    left_inv := fun e => LinearIsometryEquiv.ext fun v => by simp; rfl
    right_inv := fun A => Subtype.ext (by simp)
    continuous_toFun := (hc'.comp ((continuous_induced_dom).congr fun _ => rfl)).subtype_mk _
    continuous_invFun := continuous_induced_rng.2
      ((hc.comp continuous_subtype_val).congr fun _ => rfl) }⟩

/-- `I(ℝ, ℝ)` is finite: its morphisms are determined by the image of `1`, which is `1` or `-1`. -/
theorem finite_hom_line :
    Finite (LinearIsometryEquivCat.mk ℝ ⟶ LinearIsometryEquivCat.mk ℝ) := by
  classical
  refine Finite.of_injective
    (fun e => decide ((show ℝ ≃ₗᵢ[ℝ] ℝ from e) 1 = 1)) fun e f h => ?_
  have key : ∀ g : ℝ ≃ₗᵢ[ℝ] ℝ, g 1 = 1 ∨ g 1 = -1 := fun g =>
    (abs_eq zero_le_one).1 ((g.norm_map (1 : ℝ)).trans norm_one)
  have h1 : (show ℝ ≃ₗᵢ[ℝ] ℝ from e) 1 = (show ℝ ≃ₗᵢ[ℝ] ℝ from f) 1 := by
    rcases key e with he | he <;> rcases key f with hf | hf <;>
      simp_all only [decide_eq_decide] <;> norm_num at h
  exact LinearIsometryEquiv.ext fun v => by
    rw [← mul_one v, ← smul_eq_mul, map_smul, map_smul, h1]

/-- There is an object of every dimension, zero included. -/
theorem exists_finrank_eq (n : ℕ) :
    ∃ V : LinearIsometryEquivCat.{0}, Module.finrank ℝ V.carrier = n :=
  ⟨LinearIsometryEquivCat.mk (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace_fin⟩

/-- The norm of an object comes from an inner product: it satisfies the parallelogram law. -/
theorem parallelogram_law (V : LinearIsometryEquivCat.{0}) (v w : V.carrier) :
    ‖v + w‖ * ‖v + w‖ + ‖v - w‖ * ‖v - w‖ = 2 * (‖v‖ * ‖v‖ + ‖w‖ * ‖w‖) :=
  by simpa only [pow_two] using parallelogram_law_with_norm ℝ v w

/-- The symmetry of the direct sum exchanges the summands. -/
theorem braiding_apply (V W : LinearIsometryEquivCat.{0}) (v : V.carrier) (w : W.carrier) :
    (show WithLp 2 (V.carrier × W.carrier) ≃ₗᵢ[ℝ] WithLp 2 (W.carrier × V.carrier) from
      (β_ V W).hom) (WithLp.toLp 2 (v, w)) = WithLp.toLp 2 (w, v) :=
  rfl

/-- Direct sum makes `I` symmetric monoidal: exchanging twice is the identity. -/
theorem braiding_braiding (V W : LinearIsometryEquivCat.{0}) :
    (β_ V W).hom ≫ (β_ W V).hom = 𝟙 (V ⊗ W) :=
  SymmetricCategory.symmetry V W

/-- The summands of a direct sum are orthogonal. -/
theorem inner_tensor_summands (V W : LinearIsometryEquivCat.{0}) (v : V.carrier) (w : W.carrier) :
    inner ℝ (show (V ⊗ W).carrier from WithLp.toLp 2 (v, (0 : W.carrier)))
      (show (V ⊗ W).carrier from WithLp.toLp 2 ((0 : V.carrier), w)) = 0 := by
  change inner ℝ (WithLp.toLp 2 (v, (0 : W.carrier))) (WithLp.toLp 2 ((0 : V.carrier), w)) = 0
  simp [WithLp.prod_inner_apply]

/-- The unit is the zero space, and `ℝᵐ ⊕ ℝⁿ ≅ ℝᵐ⁺ⁿ`. -/
theorem tensor_euclidean (m n : ℕ) :
    Subsingleton (𝟙_ LinearIsometryEquivCat.{0}).carrier ∧
      Nonempty (LinearIsometryEquivCat.mk.{0} (EuclideanSpace ℝ (Fin m)) ⊗
          LinearIsometryEquivCat.mk.{0} (EuclideanSpace ℝ (Fin n)) ≅
        LinearIsometryEquivCat.mk.{0} (EuclideanSpace ℝ (Fin (m + n)))) :=
  ⟨inferInstanceAs (Subsingleton PUnit.{1}),
    ⟨⟨PermutationCategory.finAddIsometry m n, (PermutationCategory.finAddIsometry m n).symm,
      LinearIsometryEquiv.self_trans_symm _, LinearIsometryEquiv.symm_trans_self _⟩⟩⟩

/-- `ι : Σ → I` sends `n` to `ℝⁿ` and is faithful and strong symmetric monoidal. -/
theorem iota_faithful_braided :
    (∀ n : PermutationCategory, (PermutationCategory.toLinearIsometryEquivCat.obj n) =
        LinearIsometryEquivCat.mk (EuclideanSpace ℝ (Fin n.len))) ∧
      PermutationCategory.toLinearIsometryEquivCat.Faithful ∧
        Nonempty PermutationCategory.toLinearIsometryEquivCat.Braided :=
  ⟨fun _ => rfl, inferInstance, ⟨inferInstance⟩⟩

/-- Value. A permutation acts through `ι` by moving coordinate `i` to place `σ i`: the standard
inclusion `Σₙ → O(n)`. -/
theorem iota_map_single (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (show EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) from
      PermutationCategory.toLinearIsometryEquivCat.map
        (show (⟨n⟩ : PermutationCategory) ⟶ ⟨n⟩ from σ))
      (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single (σ i) 1 :=
  LinearIsometryEquiv.piLpCongrLeft_single σ i 1

/-- `S_Σ = S_I ∘ ι`. -/
theorem sphereFunctor_factors :
    Nonempty (PermutationCategory.toLinearIsometryEquivCat ⋙
      LinearIsometryEquivCat.sphereFunctor ≅ PermutationCategory.sphereFunctor) :=
  ⟨NatIso.ofComponents
    (fun n => TopCat.isoOfHomeo (EuclideanSpace.equiv (Fin n.len) ℝ).toHomeomorph.onePointCongr)
    fun _ => ConcreteCategory.hom_ext _ _ fun p => by cases p <;> rfl⟩

end LinearIsometryEquivCat.Sanity

end
