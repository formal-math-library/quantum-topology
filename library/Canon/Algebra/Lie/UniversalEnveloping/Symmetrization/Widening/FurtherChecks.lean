import Canon.Algebra.Lie.UniversalEnveloping.Symmetrization

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra.FurtherChecks

open UniversalEnvelopingAlgebra

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [Algebra ℚ R]

/-- The symmetrization `T(g) → U(g)` on a pure tensor `x₁ ⊗ ⋯ ⊗ xₙ` is the symmetrized product
of `x₁, …, xₙ`.
Module: Canon.Algebra.Lie.UniversalEnveloping.Symmetrization.
See more: Bar-Natan–Lê–Thurston, *Wheels*, §1.1, unnumbered.
Catalogue: qt-con-poincar-birkhoff-witt-isomorphism. -/
theorem symmetrizationTensor_tprod (n : ℕ) (v : Fin n → L) :
    symmetrizationTensor R L (TensorAlgebra.tprod R L n v) = symmetrizedProduct R L n v := by
  simp only [symmetrizationTensor, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, TensorAlgebra.toDirectSum_tensorPower_tprod]
  exact (DirectSum.toModule_lof R n _).trans (PiTensorProduct.lift.tprod _)

/-- `symmetrizationTensor` factors through `S(g)`: the PBW map `χ : S(g) → U(g)` on the class of
`a ∈ T(g)` is the symmetrization of `a`.
Module: Canon.Algebra.Lie.UniversalEnveloping.Symmetrization.
See more: Bar-Natan–Lê–Thurston, *Wheels*, §1.1, unnumbered.
Catalogue: qt-con-poincar-birkhoff-witt-isomorphism. -/
theorem symmetrization_algHom (a : TensorAlgebra R L) :
    symmetrization R L (SymmetricAlgebra.algHom R L a) = symmetrizationTensor R L a := by
  have h : (SymmetricAlgebra.lift ((RingCon.mkₐ R (symmetrizationCon R L)).toLinearMap ∘ₗ
      TensorAlgebra.ι R)).comp (SymmetricAlgebra.algHom R L) = RingCon.mkₐ R _ :=
    TensorAlgebra.hom_ext (LinearMap.ext fun x ↦ SymmetricAlgebra.lift_ι_apply
      ((RingCon.mkₐ R (symmetrizationCon R L)).toLinearMap ∘ₗ TensorAlgebra.ι R) x)
  simp only [symmetrization, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, h]
  rfl

/-- The PBW map on a product of generators of `S(g)`:
`χ(x₁ ⋯ xₙ) = 1/n! ∑_{σ ∈ Sₙ} x_{σ 1} ⋯ x_{σ n}`, the product in `U(g)` taken left to right.
Module: Canon.Algebra.Lie.UniversalEnveloping.Symmetrization.
See more: Bar-Natan–Lê–Thurston, *Wheels*, §1.1, unnumbered.
Catalogue: qt-con-poincar-birkhoff-witt-isomorphism. -/
theorem symmetrization_prod_ι (n : ℕ) (v : Fin n → L) :
    symmetrization R L (∏ i, SymmetricAlgebra.ι R L (v i)) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin n), (List.ofFn fun i ↦ ι R (v (σ i))).prod := by
  have h : ∏ i, SymmetricAlgebra.ι R L (v i) =
      SymmetricAlgebra.algHom R L (TensorAlgebra.tprod R L n v) := by
    rw [TensorAlgebra.tprod_apply, map_list_prod, List.map_ofFn, ← List.prod_ofFn]
    rfl
  rw [h, symmetrization_algHom, symmetrizationTensor_tprod]
  simp only [symmetrizedProduct, _root_.smul_apply, _root_.sum_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, LieHom.coe_toLinearMap]

/-- The relation `symmetrizationCon`, unfolded: `a ~ b` iff `χ(p a q) = χ(p b q)` for all
`p, q ∈ T(g)`, `χ = symmetrizationTensor`.
Module: Canon.Algebra.Lie.UniversalEnveloping.Symmetrization.
See more: Bar-Natan–Lê–Thurston, *Wheels*, §1.1, unnumbered.
Catalogue: qt-con-poincar-birkhoff-witt-isomorphism. -/
theorem symmetrizationCon_iff (a b : TensorAlgebra R L) :
    symmetrizationCon R L a b ↔ ∀ p q,
      symmetrizationTensor R L (p * a * q) = symmetrizationTensor R L (p * b * q) :=
  Iff.rfl

/-- Related elements have equal symmetrizations (`p = q = 1`).
Module: Canon.Algebra.Lie.UniversalEnveloping.Symmetrization.
See more: Bar-Natan–Lê–Thurston, *Wheels*, §1.1, unnumbered.
Catalogue: qt-con-poincar-birkhoff-witt-isomorphism. -/
theorem symmetrizationTensor_eq_of_symmetrizationCon {a b : TensorAlgebra R L}
    (h : symmetrizationCon R L a b) : symmetrizationTensor R L a = symmetrizationTensor R L b := by
  simpa only [one_mul, mul_one] using h 1 1

/-- The symmetric-algebra relation lies in `symmetrizationCon`: `x y ~ y x` for `x, y ∈ g`.
Module: Canon.Algebra.Lie.UniversalEnveloping.Symmetrization.
See more: Bar-Natan–Lê–Thurston, *Wheels*, §1.1, unnumbered.
Catalogue: qt-con-poincar-birkhoff-witt-isomorphism. -/
theorem symmetrizationCon_ι_mul_ι (x y : L) :
    symmetrizationCon R L (TensorAlgebra.ι R x * TensorAlgebra.ι R y)
      (TensorAlgebra.ι R y * TensorAlgebra.ι R x) := by
  refine (RingCon.eq _).mp ?_
  rw [RingCon.coe_mul, RingCon.coe_mul]
  exact mul_comm _ _

/-- The algebra map `S(g) → T(g)/~` through which `χ` is built sends `x ∈ g` to the class of
`x`.
Module: Canon.Algebra.Lie.UniversalEnveloping.Symmetrization.
See more: Bar-Natan–Lê–Thurston, *Wheels*, §1.1, unnumbered.
Catalogue: qt-con-poincar-birkhoff-witt-isomorphism. -/
theorem lift_ι_symmetrizationCon (x : L) :
    SymmetricAlgebra.lift ((RingCon.mkₐ R (symmetrizationCon R L)).toLinearMap ∘ₗ
      TensorAlgebra.ι R) (SymmetricAlgebra.ι R L x) =
      RingCon.mkₐ R (symmetrizationCon R L) (TensorAlgebra.ι R x) :=
  SymmetricAlgebra.lift_ι_apply _ x

end UniversalEnvelopingAlgebra.FurtherChecks
