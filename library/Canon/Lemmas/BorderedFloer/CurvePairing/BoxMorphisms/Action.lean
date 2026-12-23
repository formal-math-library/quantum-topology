/-
Maps out of free modules.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Free

/-!
# Maps out of a free module

A map from the free module of a type D structure `U` to a module is fixed by the images of the
generators of `U`; it commutes with the differentials as soon as it does so on them.

## Main definitions

* `BorderedFloer.CurvePairing.TorusModule.action`: the action of an element of the algebra.
* `BorderedFloer.CurvePairing.TorusModule.homOfGenerators`: the map with given images.
-/

namespace BorderedFloer.CurvePairing

open Matrix TorusAlgebra CurveClassification CurveTwist

namespace TorusModule

variable {G H : Type*} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] (C : TorusModule H)

/-- The projection to one idempotent. -/
def proj (i : ZMod 2) : Matrix H H (ZMod 2) :=
  Matrix.diagonal fun x => if C.idem x = i then 1 else 0

/-- The projection is supported on its idempotent. -/
theorem isSupported_proj (i : ZMod 2) : IsSupported C.idem C.idem i i (C.proj i) := fun x y h => by
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : C.idem x = i
    · exact ⟨hx, hx⟩
    · simp [proj, hx] at h
  · simp [proj, hxy] at h

/-- Projection in front of a matrix from that idempotent. -/
theorem proj_mul {n : Type*} {i e : ZMod 2} {j : n → ZMod 2} {M : Matrix H n (ZMod 2)}
    (hM : IsSupported C.idem j i e M) : C.proj i * M = M := by
  ext x y
  rw [proj, Matrix.diagonal_mul]
  by_cases h : M x y = 0
  · simp [h]
  · simp [(hM x y h).1]

/-- Projection behind a matrix to that idempotent. -/
theorem mul_proj {m : Type*} {i e : ZMod 2} {j : m → ZMod 2} {M : Matrix m H (ZMod 2)}
    (hM : IsSupported j C.idem e i M) : M * C.proj i = M := by
  ext x y
  rw [proj, Matrix.mul_diagonal]
  by_cases h : M x y = 0
  · simp [h]
  · simp [(hM x y h).2]

/-- Matrices through different idempotents compose to zero. -/
theorem mul_eq_zero_of_ne {a b b' c : ZMod 2} {M M' : Matrix H H (ZMod 2)}
    (hM : IsSupported C.idem C.idem a b M) (hM' : IsSupported C.idem C.idem b' c M') (h : b ≠ b') :
    M * M' = 0 := by
  ext x y
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_contra hne
  exact h ((hM x z (left_ne_zero_of_mul hne)).2.symm.trans (hM' z y (right_ne_zero_of_mul hne)).1)

/-- The action of an element of the algebra. -/
def action : TorusAlgebra →ₗ[ZMod 2] Matrix H H (ZMod 2) where
  toFun a := e₀ a • C.proj 0 + e₁ a • C.proj 1 + r₁ a • C.act₁ + r₂ a • C.act₂ + r₃ a • C.act₃ +
    r₁₂ a • (C.act₁ * C.act₂) + r₂₃ a • (C.act₂ * C.act₃) +
    r₁₂₃ a • (C.act₁ * (C.act₂ * C.act₃))
  map_add' a b := by
    simp only [add_def, e₀_ofCoeffs, e₁_ofCoeffs, r₁_ofCoeffs, r₂_ofCoeffs, r₃_ofCoeffs,
      r₁₂_ofCoeffs, r₂₃_ofCoeffs, r₁₂₃_ofCoeffs, add_smul]
    abel
  map_smul' c a := by
    simp only [e₀, e₁, r₁, r₂, r₃, r₁₂, r₂₃, r₁₂₃, SetLike.val_smul, Matrix.smul_apply,
      smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

/-- The action on coefficients. -/
theorem action_apply (a : TorusAlgebra) : C.action a = e₀ a • C.proj 0 + e₁ a • C.proj 1 +
    r₁ a • C.act₁ + r₂ a • C.act₂ + r₃ a • C.act₃ + r₁₂ a • (C.act₁ * C.act₂) +
    r₂₃ a • (C.act₂ * C.act₃) + r₁₂₃ a • (C.act₁ * (C.act₂ * C.act₃)) :=
  rfl

/-- The action is multiplicative. -/
theorem action_mul (a b : TorusAlgebra) : C.action (a * b) = C.action a * C.action b := by
  have p₀ := C.isSupported_proj 0
  have p₁ := C.isSupported_proj 1
  have s₁ := C.isSupported₁
  have s₂ := C.isSupported₂
  have s₃ := C.isSupported₃
  have s₁₂ := s₁.mul s₂
  have s₂₃ := s₂.mul s₃
  have s₁₂₃ := s₁.mul (s₂.mul s₃)
  have z₂₁ := fun Z : Matrix H H (ZMod 2) => congrArg (· * Z) C.act₂_mul_act₁
  have z₃₂ := fun Z : Matrix H H (ZMod 2) => congrArg (· * Z) C.act₃_mul_act₂
  have z₁₁ := fun Z : Matrix H H (ZMod 2) => congrArg (· * Z) (C.mul_eq_zero_of_ne s₁ s₁ (by decide))
  have z₂₂ := fun Z : Matrix H H (ZMod 2) => congrArg (· * Z) (C.mul_eq_zero_of_ne s₂ s₂ (by decide))
  have z₃₁' := fun Z : Matrix H H (ZMod 2) => congrArg (· * Z) (C.mul_eq_zero_of_ne s₃ s₁ (by decide))
  simp only [Matrix.mul_assoc, Matrix.zero_mul] at z₂₁ z₃₂ z₁₁ z₂₂ z₃₁'
  simp (disch := decide) only [action_apply, mul_def, e₀_ofCoeffs,
    e₁_ofCoeffs, r₁_ofCoeffs, r₂_ofCoeffs, r₃_ofCoeffs, r₁₂_ofCoeffs, r₂₃_ofCoeffs, r₁₂₃_ofCoeffs,
    Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_smul,
    C.proj_mul p₀, C.proj_mul p₁, C.proj_mul s₁, C.proj_mul s₂, C.proj_mul s₃, C.proj_mul s₁₂,
    C.proj_mul s₂₃, C.proj_mul s₁₂₃, C.mul_proj s₁, C.mul_proj s₂, C.mul_proj s₃, C.mul_proj s₁₂,
    C.mul_proj s₂₃, C.mul_proj s₁₂₃, C.mul_eq_zero_of_ne p₀ p₁, C.mul_eq_zero_of_ne p₁ p₀,
    C.mul_eq_zero_of_ne p₀ s₂, C.mul_eq_zero_of_ne p₀ s₂₃, C.mul_eq_zero_of_ne p₁ s₁,
    C.mul_eq_zero_of_ne p₁ s₃, C.mul_eq_zero_of_ne p₁ s₁₂, C.mul_eq_zero_of_ne p₁ s₁₂₃,
    C.mul_eq_zero_of_ne s₁ p₀, C.mul_eq_zero_of_ne s₂ p₁, C.mul_eq_zero_of_ne s₃ p₀,
    C.mul_eq_zero_of_ne s₁₂ p₁, C.mul_eq_zero_of_ne s₂₃ p₀, C.mul_eq_zero_of_ne s₁₂₃ p₀,
    C.mul_eq_zero_of_ne s₁ s₁, C.mul_eq_zero_of_ne s₁ s₃, C.mul_eq_zero_of_ne s₂ s₂,
    C.mul_eq_zero_of_ne s₃ s₁, C.mul_eq_zero_of_ne s₃ s₃, C.act₂_mul_act₁, C.act₃_mul_act₂,
    Matrix.mul_assoc, z₂₁, z₃₂, z₁₁, z₂₂, z₃₁', Matrix.mul_zero, smul_zero, add_zero, zero_add]
  module

/-- The action commutes with the differential. -/
theorem action_mul_d (a : TorusAlgebra) : C.action a * C.d = C.d * C.action a := by
  have hp : ∀ i, C.proj i * C.d = C.d * C.proj i := fun i => by
    ext x y
    rw [proj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : C.d x y = 0
    · simp [h]
    · simp [C.idem_d x y h, mul_comm]
  have c₁ := fun Z : Matrix H H (ZMod 2) => congrArg (· * Z) C.d_mul_act₁
  have c₂ := fun Z : Matrix H H (ZMod 2) => congrArg (· * Z) C.d_mul_act₂
  simp only [Matrix.mul_assoc] at c₁ c₂
  simp only [action_apply, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hp,
    Matrix.mul_assoc, C.d_mul_act₁, C.d_mul_act₂, C.d_mul_act₃, c₁, c₂]

/-- The action of a short path. -/
theorem action_elem :
    C.action (Path.elem ⟨(0, 1), by decide⟩) = C.act₁ ∧
      C.action (Path.elem ⟨(1, 2), by decide⟩) = C.act₂ ∧
      C.action (Path.elem ⟨(2, 3), by decide⟩) = C.act₃ := by
  simp [action_apply, Path.elem]

variable {U : TypeD G}

/-- The action of a path ends at its idempotent. -/
theorem idem_of_action_elem_ne_zero (p : Path) {x y : H} (h : C.action p.elem x y ≠ 0) :
    C.idem y = p.stop := by
  have s₁₂ := C.isSupported₁.mul C.isSupported₂
  have s₂₃ := C.isSupported₂.mul C.isSupported₃
  have s₁₂₃ := C.isSupported₁.mul (C.isSupported₂.mul C.isSupported₃)
  obtain ⟨⟨a, b⟩, hab⟩ := p
  fin_cases a <;> fin_cases b <;> first
    | exact absurd hab (by decide)
    | (simp [action_apply, Path.elem] at h
       simp [Path.stop, sideIdem]
       first
       | exact (C.isSupported_proj _ x y h).2
       | exact (C.isSupported₁ x y h).2
       | exact (C.isSupported₂ x y h).2
       | exact (C.isSupported₃ x y h).2
       | exact (s₁₂ x y h).2
       | exact (s₂₃ x y h).2
       | exact (s₁₂₃ x y h).2)

/-- The matrix of the map with given images of the generators. -/
def generatorsMatrix (U : TypeD G) (θ : Matrix G H (ZMod 2)) :
    Matrix (FreeGen U) H (ZMod 2) :=
  Matrix.of fun z y => (θ * C.action z.1.2.elem) z.1.1 y

/-- The images of the generators carry to sums over the basis. -/
theorem sum_generatorsMatrix (θ : Matrix G H (ZMod 2))
    (a : G → TorusAlgebra)
    (ha : ∀ x, ι (U.idem x) * a x = a x) (y : H) :
    ∑ z : FreeGen U, z.1.2.coeff (a z.1.1) * C.generatorsMatrix U θ z y =
      ∑ x, (θ * C.action (a x)) x y := by
  refine (sum_freeGen U a ha fun x p => (θ * C.action p.elem) x y).trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [← Path.sum_elem (a x)]
  simp [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_apply]

/-- Multiplication on the right in the free module becomes the action. -/
theorem freeRight_mul_generatorsMatrix (θ : Matrix G H (ZMod 2))
    (c : TorusAlgebra) :
    freeRight U c * C.generatorsMatrix U θ = C.generatorsMatrix U θ * C.action c := by
  ext z y
  rw [Matrix.mul_apply]
  have e := C.sum_generatorsMatrix θ (fun x => if z.1.1 = x then z.1.2.elem * c else 0)
    (fun x => by
      split_ifs with h
      · exact h ▸ ι_mul_elem_mul U z c
      · rw [mul_zero]) y
  refine ((Finset.sum_congr rfl fun z' _ => ?_).trans e).trans ?_
  · by_cases h : z.1.1 = z'.1.1 <;> simp [freeRight, h, Path.coeff]
  · rw [Finset.sum_eq_single z.1.1 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp only [if_true, C.action_mul, ← Matrix.mul_assoc]
    simp [generatorsMatrix, Matrix.mul_apply]

/-- **The map of modules with given images of the generators.** -/
def homOfGenerators (θ : Matrix G H (ZMod 2))
    (hd : ∀ y η, (θ * C.d) y η = ∑ x, (θ * C.action (U.δ x y)) x η) :
    Hom (freeModule U) C where
  mat := C.generatorsMatrix U θ
  idem_mat z y h := by
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (C.idem_of_action_elem_ne_zero _ (right_ne_zero_of_mul hx)).symm
  act₁_mul := by
    rw [← C.action_elem.1]
    exact C.freeRight_mul_generatorsMatrix θ _
  act₂_mul := by
    rw [← C.action_elem.2.1]
    exact C.freeRight_mul_generatorsMatrix θ _
  act₃_mul := by
    rw [← C.action_elem.2.2]
    exact C.freeRight_mul_generatorsMatrix θ _
  d_mul := by
    ext z η
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine (C.sum_generatorsMatrix θ (fun x => U.δ x z.1.1 * z.1.2.elem)
      (fun x => ι_mul_δ_mul U x _ _) η).trans ?_
    simp only [C.action_mul, ← Matrix.mul_assoc]
    rw [show ∑ y, C.generatorsMatrix U θ z y * C.d y η =
      ((θ * C.d) * C.action z.1.2.elem) z.1.1 η by
        rw [Matrix.mul_assoc, ← C.action_mul_d, ← Matrix.mul_assoc, Matrix.mul_apply]; rfl,
      Matrix.mul_apply]
    simp only [hd, Finset.sum_mul, Matrix.mul_apply]
    exact Finset.sum_comm

end TorusModule

end BorderedFloer.CurvePairing
