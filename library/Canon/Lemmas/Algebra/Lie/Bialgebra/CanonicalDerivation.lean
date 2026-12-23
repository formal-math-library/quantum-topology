import Canon.Algebra.Lie.Bialgebra.Defs

/-!
# The bracket after the cobracket is a derivation and a coderivation

For a Lie bialgebra `(L, δ)` over a commutative ring, `D = [ , ] ∘ δ` satisfies
`D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆` (from the cocycle condition and the Jacobi identity) and
`δ (D x) = (D ⊗ 1 + 1 ⊗ D) (δ x)` (from the cocycle condition, skew-symmetry and co-Jacobi).
The map `D` is written out here as `LieModule.toModuleHom R L L ∘ₗ B.cobracket`: this file lies
beneath `Canon.Algebra.Lie.Bialgebra.Deformation`, which names it, so that the tests of that
module can use it.

For the second identity write `T = (1 ⊗ δ) δ x` and let `μ₁₂`, `μ₁₃`, `μ₂₃` bracket the named pair
of factors of `L ⊗ (L ⊗ L)`. The cocycle condition and skew-symmetry give
`δ (D x) = 2 (μ₁₂ + μ₁₃) T`, co-Jacobi gives `(D ⊗ 1) δ x = 2 μ₁₂ T`, and co-Jacobi with
skew-symmetry gives `2 μ₁₃ T = μ₂₃ T = (1 ⊗ D) δ x`.
-/

open TensorProduct

namespace LieBialgebra

variable {R : Type*} {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The flip negates the cobracket. -/
theorem comm_cobracket_eq_neg (B : LieBialgebra R L) (z : L) :
    TensorProduct.comm R L L (B.cobracket z) = -B.cobracket z := by
  suffices ∀ t ∈ Submodule.span R {t | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a},
      TensorProduct.comm R L L t = -t from this _ (B.cobracket_mem_span z)
  intro t ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, b, rfl⟩ := ht
    simp
  | zero => simp
  | add s t _ _ hs ht => simp only [map_add, hs, ht, neg_add]
  | smul c t _ ht => simp only [map_smul, ht, smul_neg]

/-- The cocycle condition: `δ ⁅x, y⁆ = x · δ y - y · δ x`. -/
theorem cobracket_lie_eq_sub (B : LieBialgebra R L) (x y : L) :
    B.cobracket ⁅x, y⁆ = ⁅x, B.cobracket y⁆ - ⁅y, B.cobracket x⁆ := by
  have hc := LieModule.Cohomology.d₁₂_apply_apply R L (L ⊗[R] L) B.cobracket x y
  rw [B.cocycle] at hc
  have h0 : (0 : L ⊗[R] L) = ⁅x, B.cobracket y⁆ - ⁅y, B.cobracket x⁆ - B.cobracket ⁅x, y⁆ := hc
  exact (sub_eq_zero.1 h0.symm).symm

/-- The bracket after the cobracket is a derivation of the Lie bracket. -/
theorem toModuleHom_cobracket_lie (B : LieBialgebra R L) (x y : L) :
    LieModule.toModuleHom R L L (B.cobracket ⁅x, y⁆) =
      ⁅LieModule.toModuleHom R L L (B.cobracket x), y⁆ +
        ⁅x, LieModule.toModuleHom R L L (B.cobracket y)⁆ := by
  rw [cobracket_lie_eq_sub, map_sub, LieModuleHom.map_lie, LieModuleHom.map_lie, ← lie_skew _ y]
  abel

variable (R L) in
/-- `a ⊗ (b ⊗ c) ↦ ⁅a, b⁆ ⊗ c`. -/
def bracket₁₂ : L ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] L :=
  (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor L ∘ₗ
    (TensorProduct.assoc R L L L).symm.toLinearMap

variable (R L) in
/-- `a ⊗ (b ⊗ c) ↦ a ⊗ ⁅b, c⁆`. -/
def bracket₂₃ : L ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] L :=
  (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).lTensor L

variable (R L) in
/-- `a ⊗ (b ⊗ c) ↦ b ⊗ (a ⊗ c)`. -/
def tensorSwap₁₂ : L ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  (TensorProduct.assoc R L L L).toLinearMap ∘ₗ
    (TensorProduct.comm R L L).toLinearMap.rTensor L ∘ₗ
      (TensorProduct.assoc R L L L).symm.toLinearMap

variable (R L) in
/-- `a ⊗ (b ⊗ c) ↦ b ⊗ ⁅a, c⁆`. -/
def bracket₁₃ : L ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] L :=
  bracket₂₃ R L ∘ₗ tensorSwap₁₂ R L

variable (R L) in
/-- `a ⊗ (b ⊗ c) ↦ b ⊗ (c ⊗ a)`. -/
def tensorRotate : L ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  (TensorProduct.assoc R L L L).toLinearMap ∘ₗ
    (TensorProduct.comm R L (L ⊗[R] L)).toLinearMap

/-- On pure tensors, `bracket₁₂` sends `a ⊗ (b ⊗ c)` to `⁅a, b⁆ ⊗ c`. -/
@[simp]
theorem bracket₁₂_tmul (a b c : L) : bracket₁₂ R L (a ⊗ₜ (b ⊗ₜ c)) = ⁅a, b⁆ ⊗ₜ c := by
  simp [bracket₁₂]

/-- On pure tensors, `bracket₂₃` sends `a ⊗ (b ⊗ c)` to `a ⊗ ⁅b, c⁆`. -/
@[simp]
theorem bracket₂₃_tmul (a b c : L) : bracket₂₃ R L (a ⊗ₜ (b ⊗ₜ c)) = a ⊗ₜ ⁅b, c⁆ := by
  simp [bracket₂₃]

/-- On pure tensors, `tensorSwap₁₂` sends `a ⊗ (b ⊗ c)` to `b ⊗ (a ⊗ c)`. -/
@[simp]
theorem tensorSwap₁₂_tmul (a b c : L) :
    tensorSwap₁₂ R L (a ⊗ₜ (b ⊗ₜ c)) = b ⊗ₜ (a ⊗ₜ c) := by
  simp [tensorSwap₁₂]

/-- On pure tensors, `bracket₁₃` sends `a ⊗ (b ⊗ c)` to `b ⊗ ⁅a, c⁆`. -/
@[simp]
theorem bracket₁₃_tmul (a b c : L) : bracket₁₃ R L (a ⊗ₜ (b ⊗ₜ c)) = b ⊗ₜ ⁅a, c⁆ := by
  simp [bracket₁₃]

/-- On pure tensors, `tensorRotate` sends `a ⊗ (b ⊗ c)` to `b ⊗ (c ⊗ a)`. -/
@[simp]
theorem tensorRotate_tmul (a b c : L) :
    tensorRotate R L (a ⊗ₜ (b ⊗ₜ c)) = b ⊗ₜ (c ⊗ₜ a) := by
  simp [tensorRotate]

/-- The adjoint action on `L ⊗ L` through the two partial brackets. -/
theorem lie_tensor_eq_bracket (a : L) (u : L ⊗[R] L) :
    ⁅a, u⁆ = bracket₁₂ R L (a ⊗ₜ u) + bracket₁₃ R L (a ⊗ₜ u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp [LieModule.lie_tmul_right]
  | add s t hs ht =>
    simp only [lie_add, hs, ht, TensorProduct.tmul_add, map_add]
    abel

/-- Cocycle condition and skew-symmetry: `δ (D x) = 2 (μ₁₂ + μ₁₃) T`. -/
theorem cobracket_toModuleHom_cobracket_eq_smul (B : LieBialgebra R L) (x : L) :
    B.cobracket (LieModule.toModuleHom R L L (B.cobracket x)) =
      (2 : R) • (bracket₁₂ R L (B.cobracket.lTensor L (B.cobracket x)) +
        bracket₁₃ R L (B.cobracket.lTensor L (B.cobracket x))) := by
  have key : ∀ t : L ⊗[R] L,
      B.cobracket (LieModule.toModuleHom R L L t) =
        (bracket₁₂ R L + bracket₁₃ R L) (B.cobracket.lTensor L t) -
          (bracket₁₂ R L + bracket₁₃ R L)
            (B.cobracket.lTensor L (TensorProduct.comm R L L t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [LieModule.toModuleHom_apply, cobracket_lie_eq_sub,
        lie_tensor_eq_bracket, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
        LinearMap.add_apply]
    | add s t hs ht =>
      simp only [map_add, hs, ht]
      abel
  rw [key, comm_cobracket_eq_neg, map_neg, map_neg, sub_neg_eq_add, ← two_smul R,
    LinearMap.add_apply]

/-- The co-Jacobi identity at `x`, on `T = (1 ⊗ δ) δ x`. -/
theorem lTensor_cobracket_eq_add (B : LieBialgebra R L) (x : L) :
    B.cobracket.lTensor L (B.cobracket x) =
      TensorProduct.assoc R L L L (B.cobracket.rTensor L (B.cobracket x)) +
        tensorSwap₁₂ R L (B.cobracket.lTensor L (B.cobracket x)) :=
  LinearMap.congr_fun B.coJacobi x

/-- `(δ ⊗ 1) δ x`, reassociated, is minus the rotation of `(1 ⊗ δ) δ x`. -/
theorem assoc_rTensor_cobracket_eq_neg (B : LieBialgebra R L) (x : L) :
    TensorProduct.assoc R L L L (B.cobracket.rTensor L (B.cobracket x)) =
      -tensorRotate R L (B.cobracket.lTensor L (B.cobracket x)) := by
  have key : ∀ t : L ⊗[R] L,
      TensorProduct.assoc R L L L (B.cobracket.rTensor L (TensorProduct.comm R L L t)) =
        tensorRotate R L (B.cobracket.lTensor L t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [tensorRotate]
    | add s t hs ht => simp only [map_add, hs, ht]
  have h := key (B.cobracket x)
  rw [comm_cobracket_eq_neg, map_neg, map_neg] at h
  rw [← h, neg_neg]

/-- `(1 ⊗ δ) δ x` is skew in its last two factors. -/
theorem lTensor_comm_lTensor_cobracket_eq_neg (B : LieBialgebra R L) (x : L) :
    (TensorProduct.comm R L L).toLinearMap.lTensor L (B.cobracket.lTensor L (B.cobracket x)) =
      -B.cobracket.lTensor L (B.cobracket x) := by
  have key : ∀ t : L ⊗[R] L,
      (TensorProduct.comm R L L).toLinearMap.lTensor L (B.cobracket.lTensor L t) =
        -B.cobracket.lTensor L t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [comm_cobracket_eq_neg, TensorProduct.tmul_neg]
    | add s t hs ht => simp only [map_add, hs, ht, neg_add]
  exact key _

/-- Swapping the first two factors negates the bracket of the first two factors. -/
theorem bracket₁₂_comp_tensorSwap₁₂ : bracket₁₂ R L ∘ₗ tensorSwap₁₂ R L = -bracket₁₂ R L := by
  refine TensorProduct.ext_threefold' fun a b c => ?_
  simp only [LinearMap.comp_apply, tensorSwap₁₂_tmul, bracket₁₂_tmul, LinearMap.neg_apply]
  rw [← lie_skew a b, TensorProduct.neg_tmul, neg_neg]

/-- Swapping the first two factors turns the bracket of the first and third factors into the bracket
of the last two factors. -/
theorem bracket₁₃_comp_tensorSwap₁₂ : bracket₁₃ R L ∘ₗ tensorSwap₁₂ R L = bracket₂₃ R L := by
  refine TensorProduct.ext_threefold' fun a b c => ?_
  simp only [LinearMap.comp_apply, tensorSwap₁₂_tmul, bracket₁₃_tmul, bracket₂₃_tmul]

/-- Flipping the last two factors and then rotating the three factors negates the bracket of the
first and third factors. -/
theorem bracket₁₃_comp_tensorRotate_comp_lTensor_comm :
    bracket₁₃ R L ∘ₗ tensorRotate R L ∘ₗ (TensorProduct.comm R L L).toLinearMap.lTensor L =
      -bracket₁₃ R L := by
  refine TensorProduct.ext_threefold' fun a b c => ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, tensorRotate_tmul, bracket₁₃_tmul, LinearMap.neg_apply]
  rw [← lie_skew a c, TensorProduct.tmul_neg, neg_neg]

/-- Co-Jacobi: `μ₁₂` of `(δ ⊗ 1) δ x` is `2 μ₁₂ T`. -/
theorem bracket₁₂_assoc_rTensor_cobracket (B : LieBialgebra R L) (x : L) :
    bracket₁₂ R L (TensorProduct.assoc R L L L (B.cobracket.rTensor L (B.cobracket x))) =
      (2 : R) • bracket₁₂ R L (B.cobracket.lTensor L (B.cobracket x)) := by
  have h := congrArg (bracket₁₂ R L) (lTensor_cobracket_eq_add B x)
  rw [map_add, ← LinearMap.comp_apply (bracket₁₂ R L) (tensorSwap₁₂ R L),
    bracket₁₂_comp_tensorSwap₁₂, LinearMap.neg_apply] at h
  rw [two_smul]
  exact (eq_sub_of_add_eq h.symm).trans (sub_neg_eq_add _ _)

/-- Co-Jacobi and skew-symmetry: `2 μ₁₃ T = μ₂₃ T`. -/
theorem two_smul_bracket₁₃_lTensor_cobracket (B : LieBialgebra R L) (x : L) :
    (2 : R) • bracket₁₃ R L (B.cobracket.lTensor L (B.cobracket x)) =
      bracket₂₃ R L (B.cobracket.lTensor L (B.cobracket x)) := by
  have h := congrArg (bracket₁₃ R L) (lTensor_cobracket_eq_add B x)
  rw [map_add, assoc_rTensor_cobracket_eq_neg, map_neg,
    ← LinearMap.comp_apply (bracket₁₃ R L) (tensorSwap₁₂ R L), bracket₁₃_comp_tensorSwap₁₂] at h
  have h2 := LinearMap.congr_fun (bracket₁₃_comp_tensorRotate_comp_lTensor_comm (R := R) (L := L))
    (B.cobracket.lTensor L (B.cobracket x))
  simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h2
  rw [lTensor_comm_lTensor_cobracket_eq_neg, map_neg, map_neg, neg_inj] at h2
  rw [h2] at h
  rw [two_smul]
  exact eq_neg_add_iff_add_eq.1 h

/-- The bracket after the cobracket is a coderivation of the cobracket. -/
theorem cobracket_toModuleHom_cobracket (B : LieBialgebra R L) (x : L) :
    B.cobracket (LieModule.toModuleHom R L L (B.cobracket x)) =
      ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L) ∘ₗ B.cobracket).rTensor L
          (B.cobracket x) +
        ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L) ∘ₗ B.cobracket).lTensor L
          (B.cobracket x) := by
  have h1 : ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L) ∘ₗ B.cobracket).rTensor L
        (B.cobracket x) =
      bracket₁₂ R L (TensorProduct.assoc R L L L (B.cobracket.rTensor L (B.cobracket x))) := by
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply, bracket₁₂, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have h2 : ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L) ∘ₗ B.cobracket).lTensor L
        (B.cobracket x) =
      bracket₂₃ R L (B.cobracket.lTensor L (B.cobracket x)) := by
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply, bracket₂₃]
  rw [cobracket_toModuleHom_cobracket_eq_smul, h1, h2, bracket₁₂_assoc_rTensor_cobracket,
    ← two_smul_bracket₁₃_lTensor_cobracket, smul_add]

end LieBialgebra
