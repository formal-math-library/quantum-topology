import Canon.Algebra.Lie.Duflo

namespace DufloWideningBilin

open Module

/-- The alternating form `ω(x, y) = x₀ y₁ - x₁ y₀` on `ℚ²`.


See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.7, unnumbered.
Catalogue: qt-con-the-differential-operator-a-associated-to-a-in-s-g-for-metri. -/
noncomputable def omega : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 1 - x 1 * y 0)
    (fun x x' y => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The value of `ω`.


See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.7, unnumbered.
Catalogue: qt-con-the-differential-operator-a-associated-to-a-in-s-g-for-metri. -/
theorem omega_apply (x y : Fin 2 → ℚ) : omega x y = x 0 * y 1 - x 1 * y 0 :=
  rfl

/-- The derivation extending `f` takes the value `f m` on the generator `m`.


See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.7, unnumbered.
Catalogue: qt-con-the-differential-operator-a-associated-to-a-in-s-g-for-metri. -/
theorem mkDerivationEquiv_apply_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] SymmetricAlgebra R M) (m : M) :
    SymmetricAlgebra.mkDerivationEquiv f (SymmetricAlgebra.ι R M m) = f m :=
  LinearMap.congr_fun (SymmetricAlgebra.mkDerivationEquiv.symm_apply_apply f) m

/-- The operator `∂_x` of a generator `x` sends the generator `y` to `B(x, y)`.


See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.7, unnumbered.
Catalogue: qt-con-the-differential-operator-a-associated-to-a-in-s-g-for-metri. -/
theorem bilinForm_diffOp_ι_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : LinearMap.BilinForm R M) (x y : M) :
    B.diffOp (SymmetricAlgebra.ι R M x) (SymmetricAlgebra.ι R M y) =
      algebraMap R (SymmetricAlgebra R M) (B x y) := by
  simp only [LinearMap.BilinForm.diffOp, AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply,
    LinearMap.coe_comp, Function.comp_apply]
  show (RingCon.liftₐ _ (TensorAlgebra.lift R _) _ :
      SymmetricAlgebra R (Dual R M) →ₐ[R] Module.End R (SymmetricAlgebra R M))
    ((TensorAlgebra.ι R (B x) : TensorAlgebra R (Dual R M)) : SymmetricAlgebra R (Dual R M))
      (SymmetricAlgebra.ι R M y) = _
  simp only [RingCon.liftₐ_mk, TensorAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Derivation.coeFn_coe, mkDerivationEquiv_apply_ι, LinearMap.coe_comp, Function.comp_apply,
    Algebra.linearMap_apply]

/-- For the alternating form `ω` on `ℚ²`, `∂_{e₀}` sends `e₁` to `ω(e₀, e₁) = 1` and `∂_{e₁}` sends
`e₀` to `ω(e₁, e₀) = -1`.

See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.7, unnumbered.
Catalogue: qt-con-the-differential-operator-a-associated-to-a-in-s-g-for-metri. -/
theorem omega_diffOp_e₀_e₁ :
    omega.diffOp (SymmetricAlgebra.ι ℚ _ (Pi.single 0 1)) (SymmetricAlgebra.ι ℚ _ (Pi.single 1 1))
        = 1 ∧
      omega.diffOp (SymmetricAlgebra.ι ℚ _ (Pi.single 1 1))
        (SymmetricAlgebra.ι ℚ _ (Pi.single 0 1)) = -1 := by
  rw [bilinForm_diffOp_ι_ι, bilinForm_diffOp_ι_ι, omega_apply, omega_apply]
  simp

/-- The form `ω` above is not symmetric, so it is not the form of a metrized Lie
algebra: the source's assumption that the form is symmetric fails of it.

See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.2, unnumbered.
Catalogue: qt-con-the-differential-operator-a-associated-to-a-in-s-g-for-metri. -/
theorem omega_not_isSymm : ¬ omega.IsSymm := by
  intro h
  have h01 := h.eq (Pi.single 0 1) (Pi.single 1 1)
  rw [omega_apply, omega_apply] at h01
  norm_num at h01

/-- The form `ω` is nondegenerate: `ω(x, e₁) = x₀` and `ω(x, e₀) = -x₁`, and likewise on the left.
So of the three words of ⸤metrized⸥ it keeps nondegeneracy and drops symmetry;
invariance is not treated, as no bracket enters.

See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.2, unnumbered.
Catalogue: qt-con-the-differential-operator-a-associated-to-a-in-s-g-for-metri. -/
theorem omega_nondegenerate : omega.Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have h1 := hx (Pi.single 1 1)
    have h0 := hx (Pi.single 0 1)
    rw [omega_apply] at h0 h1
    simp at h0 h1
    ext i
    fin_cases i
    · simpa using h1
    · simpa using h0
  · have h1 := hy (Pi.single 1 1)
    have h0 := hy (Pi.single 0 1)
    rw [omega_apply] at h0 h1
    simp at h0 h1
    ext i
    fin_cases i
    · simpa using h1
    · simpa using h0

/-- A symmetric case over `ℚ` (the source's field is `ℂ`; nondegeneracy and invariance are not
proved here): the multiplication form `B(x, y) = xy` on `ℚ` is symmetric, and `∂_1` sends
the generator `1` to `B(1, 1) = 1`.

See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, §A.1.7, unnumbered.
Catalogue: qt-con-the-differential-operator-a-associated-to-a-in-s-g-for-metri. -/
theorem mul_isSymm_and_diffOp_one :
    (LinearMap.mul ℚ ℚ : LinearMap.BilinForm ℚ ℚ).IsSymm ∧
      LinearMap.BilinForm.diffOp (LinearMap.mul ℚ ℚ) (SymmetricAlgebra.ι ℚ ℚ 1)
        (SymmetricAlgebra.ι ℚ ℚ 1) = 1 := by
  refine ⟨⟨fun x y => mul_comm x y⟩, ?_⟩
  rw [bilinForm_diffOp_ι_ι]
  simp

end DufloWideningBilin
