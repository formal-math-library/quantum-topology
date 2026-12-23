/-
Tests for unitary topological quantum field theories in two dimensions.
-/
import Canon.Bordism.UnitarySurfaceTheory
import Canon.Lemmas.Bordism.ColouringSurfaceTheory
import Canon.Lemmas.Bordism.EulerCharExamples
import Canon.Lemmas.Bordism.EulerSurfaceTheory
import Canon.Lemmas.Bordism.SurfaceTheory
import Canon.Lemmas.Bordism.SurfaceWeightDisc

/-!
# Tests for `BordismB.UnitarySurfaceTheory`
-/

namespace BordismB

open CategoryTheory MonoidalCategory ClosedOrientedManifold
open scoped Manifold ContDiff TensorProduct ComplexConjugate

namespace UnitarySurfaceTheory

/-- **Value.**  The rank-one theory with parameter `κ` gives the disc, whose Euler
characteristic is `1`, the number `exp κ`. -/
theorem euler_Z_disc (κ : ℝ) : (euler κ).Z (Hom.mk disc) = Complex.exp κ :=
  eulerWeight_disc

/-- **Value.**  The sphere is the gluing of the disc and of the disc with the opposite
orientation along the circle; the rank-one theory gives it `exp (2 * κ)`, the product of the
numbers of the two discs, as the gluing axiom asks: its Euler characteristic is `2`. -/
theorem euler_Z_sphere (κ : ℝ) :
    (euler κ).Z (discEnd.glueAlong discEndOpposite) = Complex.exp (2 * κ) :=
  eulerWeight_discEnd_glueAlong

/-- **Value.**  The rank-one theory gives the cylinder over any `Σ` the number `1`, the identity
of the complex line. -/
theorem euler_Z_cylinder (κ : ℝ) (M : ClosedOrientedManifold 1) :
    (euler κ).Z (Hom.mk (cylinder M).bendIn) = (1 : ℂ) :=
  eulerWeight_bendIn_cylinder M

/-- **Example.**  For every real `κ` there is a theory of rank one whose partition function of
the disc is `exp κ`. -/
theorem exists_finrank_eq_one (κ : ℝ) :
    ∃ T : UnitarySurfaceTheory, (∀ M, Module.finrank ℂ (T.H M) = 1) ∧
      ∃ e : T.H circle ≃ₗᵢ[ℂ] ℂ, e (T.Z (Hom.mk disc)) = Complex.exp κ :=
  ⟨euler κ, fun _ => Module.finrank_self ℂ, LinearIsometryEquiv.refl ℂ ℂ, euler_Z_disc κ⟩

/-- **Example.**  For every `n` there is a theory whose space of the circle has dimension `n`:
the colouring theory with `n` colours, which counts the colourings of a surface; its partition
function of the disc is the sum of an orthonormal basis of the space of the circle. -/
theorem exists_finrank_circle_eq (n : ℕ) :
    ∃ T : UnitarySurfaceTheory, Module.finrank ℂ (T.H circle) = n ∧
      ∃ b : OrthonormalBasis (Fin n) ℂ (T.H circle), T.Z (Hom.mk disc) = ∑ i, b i :=
  ⟨colouring n, finrank_colouring_circle n, colouringBasis n, colouring_Z_disc n⟩

variable (T : UnitarySurfaceTheory)

/-- **Property.**  The map of the identity diffeomorphism is the identity. -/
theorem U_id (M : ClosedOrientedManifold 1) (x : T.H M) :
    T.U (Diffeomorph.refl (𝓡 1) M.carrier ∞) (preserves_refl M) x = x :=
  T.U_refl M x

/-- **Property.**  The map `y ↦ y*` is conjugate-linear. -/
theorem star_conj_linear (M : ClosedOrientedManifold 1) (c : ℂ) (x y : T.H M) :
    T.star M (c • x + y) = conj c • T.star M x + T.star M y := by
  rw [T.star_add, T.star_smul]

/-- **Property.**  The map `y ↦ y*` is a bijection from the space of `Σ` to the space of `Σ`
with the opposite orientation. -/
theorem star_bijective (M : ClosedOrientedManifold 1) : Function.Bijective (T.star M) :=
  ⟨T.star_injective M, T.star_surjective M⟩

/-- **Property.**  The map `y ↦ y*` is anti-unitary: `⟨x*, y*⟩ = ⟨y, x⟩`. -/
theorem star_antiunitary (M : ClosedOrientedManifold 1) (x y : T.H M) :
    inner ℂ (T.star M x) (T.star M y) = inner ℂ y x :=
  T.inner_star_star M x y

/-- **Property.**  The map `U f` depends on `f` only through the class of its cylinder in the
bordism category, hence only on the isotopy class of `f`. -/
theorem U_eq_of_class_eq {M N : ClosedOrientedManifold 1}
    {f g : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier} (hf : M.orientation.Preserves N.orientation f)
    (hg : M.orientation.Preserves N.orientation g)
    (h : Hom.ofDiffeo f hf = Hom.ofDiffeo g hg) (x : T.H M) : T.U f hf x = T.U g hg x :=
  T.U_eq_of_ofDiffeo_eq hf hg h x

/-- **Property.**  Every orientation-preserving diffeomorphism of the standard circle has the
identity as its map. -/
theorem U_circle_eq_id (f : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hf : circle.orientation.Preserves circle.orientation f) (x : T.H circle) :
    T.U f hf x = x :=
  T.U_circle f hf x

/-- **Property.**  A surface and the surface with the opposite orientation have partition
functions of the same norm. -/
theorem norm_Z_opposite {M : ClosedOrientedManifold 1} (s : Hom (empty 1) M) :
    ‖T.Z s.opposite‖ = ‖T.Z s‖ := by
  have h := T.inner_star_star M (T.Z s) (T.Z s)
  rw [← T.Z_opposite, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖T.Z s.opposite‖ ^ 2 = ‖T.Z s‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- **Property.**  The form identifies the space of `Σ` reversed with the dual of the space of
`Σ`: the two spaces have the same dimension. -/
theorem finrank_reverse (M : ClosedOrientedManifold 1) :
    Module.finrank ℂ (T.H M.reverse) = Module.finrank ℂ (T.H M) := by
  have h₁ : Function.Injective (T.pairing M) :=
    (injective_iff_map_eq_zero _).2 fun x hx =>
      T.pairing_left_injective M x fun y => by rw [hx]; rfl
  have h₂ : Function.Injective (T.pairing M).flip :=
    (injective_iff_map_eq_zero _).2 fun y hy =>
      T.pairing_right_injective M y fun x => by
        rw [← LinearMap.flip_apply, hy]; rfl
  have e₁ := LinearMap.finrank_le_finrank_of_injective h₁
  have e₂ := LinearMap.finrank_le_finrank_of_injective h₂
  rw [Subspace.dual_finrank_eq] at e₁ e₂
  exact le_antisymm e₂ e₁

/-- **Property.**  The partition function is an invariant of the surface with its boundary
identified with `Σ`: two surfaces related by an orientation-preserving diffeomorphism that
respects the identifications of the boundaries have the same partition function. -/
theorem Z_eq_of_boundary_diffeomorph {M : ClosedOrientedManifold 1}
    (S₁ S₂ : BordismB (empty 1) M)
    (ψ : S₁.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ S₂.carrier)
    (hψ : S₁.orientation.Preserves S₂.orientation ψ)
    (h : ∀ x : M.carrier, ψ (S₁.outCollar (Manifold.halfLineMk 0, x)) =
      S₂.outCollar (Manifold.halfLineMk 0, x)) :
    T.Z (Hom.mk S₁) = T.Z (Hom.mk S₂) :=
  T.Z_eq_of_diffeomorph S₁ S₂ ψ hψ h

/-- **Property.**  Naturality for classes of surfaces: `U f` carries the partition function of
a surface to that of the same surface with its boundary read through `f`, the composite of its
class with the class of the diffeomorphism `f` in the bordism category. -/
theorem U_Z_class {M N : ClosedOrientedManifold 1}
    (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (s : Hom (empty 1) M) : T.U f hf (T.Z s) = T.Z (s.comp (Hom.ofDiffeo f hf)) :=
  T.U_Z_comp_ofDiffeo f hf s

/-- **Value.**  The contraction of a fourfold tensor product on pure tensors. -/
theorem tensorContract_tmul {A B C D : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    (b : C →ₗ[ℂ] D →ₗ[ℂ] ℂ) (x : A) (z : C) (y : B) (w : D) :
    tensorContract b ((x ⊗ₜ[ℂ] z) ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] w)) = b z w • (x ⊗ₜ[ℂ] y) := by
  simp [tensorContract]

/-- **Property.**  Gluing on pure tensors: if the partition functions of `S₁` and `S₂` are
`x ⊗ z` and `y ⊗ w`, that of the gluing along `Σ₃` is `(z, w) x ⊗ y`. -/
theorem Z_glueAlong_tmul {M₁ M₂ M₃ : ClosedOrientedManifold 1}
    (s₁ : Hom (empty 1) (M₁.sum M₃)) (s₂ : Hom (empty 1) (M₂.sum M₃.reverse))
    (x : T.H M₁) (z : T.H M₃) (y : T.H M₂) (w : T.H M₃.reverse)
    (h₁ : T.Z s₁ = T.tensor M₁ M₃ (x ⊗ₜ[ℂ] z))
    (h₂ : T.Z s₂ = T.tensor M₂ M₃.reverse (y ⊗ₜ[ℂ] w)) :
    T.Z (s₁.glueAlong s₂) = T.pairing M₃ z w • T.tensor M₁ M₂ (x ⊗ₜ[ℂ] y) := by
  rw [T.Z_glueAlong, h₁, h₂, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    tensorContract_tmul, map_smul]

/-- **Property.**  Gluing in coordinates, as in the source: if `Z(S₁) = ∑ c i k • x i ⊗ z k` and
`Z(S₂) = ∑ d j l • y j ⊗ w l`, where the families `z` and `w` are dual for the form of `Σ₃`, then
`Z(S) = ∑ c i k * d j k • x i ⊗ y j`. -/
theorem Z_glueAlong_sum {M₁ M₂ M₃ : ClosedOrientedManifold 1}
    (s₁ : Hom (empty 1) (M₁.sum M₃)) (s₂ : Hom (empty 1) (M₂.sum M₃.reverse))
    {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ν]
    (x : ι → T.H M₁) (y : κ → T.H M₂) (z : ν → T.H M₃) (w : ν → T.H M₃.reverse)
    (hzw : ∀ k l, T.pairing M₃ (z k) (w l) = if k = l then 1 else 0)
    (c : ι → ν → ℂ) (d : κ → ν → ℂ)
    (h₁ : T.Z s₁ = ∑ i, ∑ k, c i k • T.tensor M₁ M₃ (x i ⊗ₜ[ℂ] z k))
    (h₂ : T.Z s₂ = ∑ j, ∑ l, d j l • T.tensor M₂ M₃.reverse (y j ⊗ₜ[ℂ] w l)) :
    T.Z (s₁.glueAlong s₂) =
      ∑ i, ∑ j, ∑ k, (c i k * d j k) • T.tensor M₁ M₂ (x i ⊗ₜ[ℂ] y j) := by
  rw [T.Z_glueAlong, h₁, h₂]
  simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    tensorContract_tmul, hzw, ite_smul, one_smul, zero_smul, smul_smul]
  have key : ∀ (j : κ) (l : ν) (i : ι),
      (∑ k, T.tensor M₁ M₂ (if k = l then ((d j l * c i k) • x i) ⊗ₜ[ℂ] y j else 0)) =
        (c i l * d j l) • T.tensor M₁ M₂ (x i ⊗ₜ[ℂ] y j) := by
    intro j l i
    rw [Finset.sum_eq_single l]
    · rw [if_pos rfl, ← TensorProduct.smul_tmul', map_smul, mul_comm]
    · intro k _ hk
      rw [if_neg hk, map_zero]
    · intro h
      exact absurd (Finset.mem_univ l) h
  simp only [key]
  exact (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm

/-- **Property.**  The partition function of the cylinder over `Σ` is not zero when the space
of `Σ` is not zero. -/
theorem Z_bendIn_cylinder_ne_zero (M : ClosedOrientedManifold 1) [Nontrivial (T.H M)] :
    T.Z (Hom.mk (cylinder M).bendIn) ≠ 0 := fun h => by
  obtain ⟨x, hx⟩ := exists_ne (0 : T.H M)
  have hc := T.Z_cylinder M x
  rw [h, map_zero, map_zero] at hc
  exact hx hc.symm

/-- **Non-example.**  The partition functions of a theory do not all vanish: the assignment of
the zero vector to every surface satisfies no cylinder axiom. -/
theorem not_forall_Z_eq_zero :
    ¬ ∀ (M : ClosedOrientedManifold 1) (s : Hom (empty 1) M), T.Z s = 0 := fun h => by
  have : Nontrivial (T.H (empty 1)) := T.unit.toEquiv.nontrivial
  exact T.Z_bendIn_cylinder_ne_zero (empty 1) (h _ _)

/-- **Property.**  A surface and its mirror image: the form of `Σ` pairs the partition function
of `S` with that of `S` with the opposite orientation to the squared norm of `Z(S)`. -/
theorem pairing_Z_opposite {M : ClosedOrientedManifold 1} (s : Hom (empty 1) M) :
    T.pairing M (T.Z s) (T.Z s.opposite) = (‖T.Z s‖ : ℂ) ^ 2 := by
  rw [T.Z_opposite, T.pairing_star, inner_self_eq_norm_sq_to_K]
  rfl

/-- **Property.**  The left unit diffeomorphism `∅ ⊔ Σ ≃ Σ` is the exchange of the two parts
followed by the right unit diffeomorphism. -/
theorem emptySum_eq_sumComm_trans_sumEmpty (M : ClosedOrientedManifold 1) :
    emptySum M = (sumComm (empty 1) M).trans (sumEmpty M) := by
  ext x
  rcases x with e | x
  · exact e.elim
  · rfl

/-- **Property.**  The map of the left unit diffeomorphism `∅ ⊔ Σ ≃ Σ` multiplies by the number
in the space of the empty manifold. -/
theorem U_emptySum_tensor (M : ClosedOrientedManifold 1) (c : T.H (empty 1)) (x : T.H M) :
    T.U (emptySum M) (preserves_emptySum M) (T.tensor (empty 1) M (c ⊗ₜ[ℂ] x)) =
      T.unit c • x := by
  rw [T.U_congr (preserves_emptySum M)
    (preserves_trans (preserves_sumComm (empty 1) M) (preserves_sumEmpty M))
    (emptySum_eq_sumComm_trans_sumEmpty M),
    T.U_trans _ (preserves_sumComm (empty 1) M) _ (preserves_sumEmpty M), T.U_sumComm,
    T.U_sumEmpty]

/-- **Property.**  The map of the inverse of the left unit diffeomorphism sends `x` to
`1 ⊗ x`, where `1` is the vector of the empty manifold that corresponds to the number `1`. -/
theorem U_emptySum_symm (M : ClosedOrientedManifold 1) (x : T.H M) :
    T.U (emptySum M).symm (preserves_symm _ (preserves_emptySum M)) x =
      T.tensor (empty 1) M (T.unit.symm 1 ⊗ₜ[ℂ] x) := by
  have h := T.U_emptySum_tensor M (T.unit.symm 1) x
  rw [LinearIsometryEquiv.apply_symm_apply, one_smul] at h
  conv_lhs => rw [← h]
  exact T.U_symm_apply _ _ _

/-- **Value.**  The disc, seen as a surface with boundary `∅ ⊔ S¹`, has the partition function
`1 ⊗ Z(disc)`. -/
theorem Z_discEnd : T.Z discEnd =
    T.tensor (empty 1) circle (T.unit.symm 1 ⊗ₜ[ℂ] T.Z (Hom.mk disc)) := by
  rw [← T.U_emptySum_symm, T.U_Z_comp_ofDiffeo]
  rfl

/-- **Value.**  The disc with the opposite orientation, seen as a surface with boundary
`∅ ⊔ S̄¹`, has the partition function `1 ⊗ Z(disc)*`. -/
theorem Z_discEndOpposite : T.Z discEndOpposite =
    T.tensor (empty 1) circle.reverse
      (T.unit.symm 1 ⊗ₜ[ℂ] T.star circle (T.Z (Hom.mk disc))) := by
  rw [← T.Z_opposite, ← T.U_emptySum_symm, T.U_Z_comp_ofDiffeo]
  rfl

/-- **Value.**  In every theory the partition function of the sphere, the double of the disc,
is the squared norm of the partition function of the disc, a non-negative real number, times
the vector `1 ⊗ 1` of the space of `∅ ⊔ ∅`: the gluing axiom contracts `Z(disc)` with
`Z(disc)*`. -/
theorem Z_sphere_eq_norm_sq :
    T.Z (discEnd.glueAlong discEndOpposite) =
      ((‖T.Z (Hom.mk disc)‖ : ℂ) ^ 2) •
        T.tensor (empty 1) (empty 1) (T.unit.symm 1 ⊗ₜ[ℂ] T.unit.symm 1) := by
  rw [T.Z_glueAlong_tmul discEnd discEndOpposite _ _ _ _ T.Z_discEnd T.Z_discEndOpposite,
    T.pairing_star, inner_self_eq_norm_sq_to_K]
  rfl

end UnitarySurfaceTheory

end BordismB
