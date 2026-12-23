import Canon.CategoryTheory.Monoidal.SquareRoot
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

universe u
universe v

namespace CategoryTheory.MonoidalCategory.SquareRoot.Sanity

open CategoryTheory MonoidalCategory TensorProduct

/-- The degree group `ℤ` of line bundles, as a discrete monoidal category (tensor = addition). -/
abbrev Deg : Type := Discrete (Multiplicative ℤ)

/-- In the discrete monoidal category of a group, `X` and `X⁻¹` form an exact pairing. -/
instance exactPairingDiscrete {G : Type u} [Group G] (X : Discrete G) :
    ExactPairing X (Discrete.mk X.as⁻¹) where
  coevaluation' := Discrete.eqToHom (mul_inv_cancel X.as).symm
  evaluation' := Discrete.eqToHom (inv_mul_cancel X.as)
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- In the discrete monoidal category of a group, the right dual of `X` is `X⁻¹`. -/
instance hasRightDualDiscrete {G : Type u} [Group G] (X : Discrete G) : HasRightDual X :=
  ⟨Discrete.mk X.as⁻¹⟩

/-- The order-three automorphism `(a, b) ↦ (b, a xor b)` of `Bool × Bool` in `Type`. -/
def cycle3 : (Bool × Bool : Type) ≅ (Bool × Bool) :=
  Equiv.toIso
    { toFun := fun p => (p.2, xor p.1 p.2)
      invFun := fun p => (xor p.1 p.2, p.1)
      left_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
      right_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl }

/-- The degree shadow of a theta characteristic of a genus-two curve: `1 + 1 = 2`. -/
def thetaDeg : SquareRoot (C := Deg) ⟨Multiplicative.ofAdd 2⟩ where
  root := ⟨Multiplicative.ofAdd 1⟩
  iso := Discrete.eqToIso rfl

/-- `Bool` is a square root of `Bool × Bool` in `Type`. -/
def boolSq : SquareRoot (C := Type) (Bool × Bool) where
  root := Bool
  iso := Iso.refl _

/-- Non-instance: `Bool` has no square root in `Type`, since `n * n = 2` has no solution. Fails if
the field `iso` does not force the tensor SQUARE of `root` to be `K` (with `root ⊗ 𝟙 ≅ K`, the
object `Bool` itself would qualify).
Catalogue: qt-def-square-root-of-an-object-in-a-monoidal-category. -/
theorem isEmpty_bool : IsEmpty (SquareRoot (C := Type) Bool) := by
  refine ⟨fun θ => ?_⟩
  have h := Nat.card_congr θ.iso.toEquiv
  rw [types_tensorObj_def, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at h
  have : Nat.card θ.root ≤ 2 := by nlinarith
  interval_cases (Nat.card θ.root) <;> omega

/-- Non-instance: a line bundle of odd degree has no square root, in the degree model.
Fails under a definition that drops the squaring.
Catalogue: qt-def-square-root-of-an-object-in-a-monoidal-category. -/
theorem isEmpty_odd_degree : IsEmpty (SquareRoot (C := Deg) ⟨Multiplicative.ofAdd 1⟩) := by
  refine ⟨fun θ => ?_⟩
  have h := congrArg Multiplicative.toAdd (Discrete.eq_of_hom θ.iso.hom)
  simp only [Discrete.monoidal_tensorObj_as, toAdd_mul, toAdd_ofAdd] at h
  omega

/-- The square root `𝟙^{1/2} = 𝟙` of `ℚ` in `ModuleCat ℚ` has `2 ⊗ 3 ↦ 6`, i.e. its
isomorphism is the left unitor (multiplication). Fails if `unit` is not a square root of `𝟙` itself
or uses an isomorphism other than the unitor.
Catalogue: qt-def-square-root-of-an-object-in-a-monoidal-category. -/
theorem unit_iso_hom_moduleCat :
    (SquareRoot.unit : SquareRoot (𝟙_ (ModuleCat.{0} ℚ))).iso.hom
      ((2 : ℚ) ⊗ₜ[ℚ] (3 : ℚ)) = (6 : ℚ) := by
  exact (ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := 𝟙_ (ModuleCat.{0} ℚ))
    (2 : ℚ) (3 : ℚ)).trans (by norm_num)

/-- Characterisation: in every monoidal category `C` (objects in `Type u`, morphisms in `Type v`),
`unit` is a square root of `𝟙` itself, with root `𝟙` and isomorphism the right unitor `ρ_ 𝟙`,
which equals its left unitor (Mathlib's `unitors_equal`): the device involves no choice of
unitor. The statement compares pairs (object, square root of it), so it pins the object whose
square root `unit` is, its root and its isomorphism.
Catalogue: qt-def-square-root-of-an-object-in-a-monoidal-category. -/
theorem unit_eq_mk_rightUnitor {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    (⟨_, SquareRoot.unit⟩ : Σ K : C, SquareRoot K) =
      ⟨𝟙_ C, SquareRoot.mk (𝟙_ C) (ρ_ (𝟙_ C))⟩ := by
  change (⟨𝟙_ C, SquareRoot.mk (𝟙_ C) (λ_ (𝟙_ C))⟩ : Σ K : C, SquareRoot K) = _
  rw [Iso.ext unitors_equal]

/-- Transporting `Bool` along the order-three automorphism `cycle3` of `Bool × Bool` sends
`(true, false)` to `cycle3 (true, false) = (false, true)`. Fails if `ofIso` composes with `e⁻¹`
instead of `e` (which gives `(true, true)`).
Catalogue: qt-def-square-root-of-an-object-in-a-monoidal-category. -/
theorem ofIso_boolSq_cycle3 :
    (boolSq.ofIso cycle3).iso.hom (show Bool ⊗ Bool from (true, false)) = (false, true) :=
  rfl

/-- For a genus-two theta characteristic (degree `1`), `Ω^{3/2}` has degree `3`. Fails if
the power is taken with the wrong exponent (degree `2`, the square).
Catalogue: qt-not-powers-of-a-chosen-square-root. -/
theorem threeHalves_thetaDeg : thetaDeg.threeHalves = ⟨Multiplicative.ofAdd 3⟩ :=
  rfl

/-- Characterisation: `Ω^{3/2} ≅ Ω^{1/2} ⊗ Ω`, via the chosen isomorphism. Fails if
`threeHalves` is not the third power of the root.
Catalogue: qt-not-powers-of-a-chosen-square-root. -/
theorem threeHalves_iso_root_tensor {C : Type u} [Category.{u} C] [MonoidalCategory C] {K : C}
    (θ : SquareRoot K) : Nonempty (θ.threeHalves ≅ θ.root ⊗ K) :=
  ⟨whiskerLeftIso θ.root θ.iso⟩

/-- For a genus-two theta characteristic (degree `1`), `Ω^{-1/2}` has degree `-1`. Fails
if `negHalf` forgets the inversion.
Catalogue: qt-not-powers-of-a-chosen-square-root. -/
theorem negHalf_thetaDeg : thetaDeg.negHalf = ⟨Multiplicative.ofAdd (-1)⟩ :=
  rfl

/-- Characterisation: `Ω^{1/2}` and `Ω^{-1/2}` form an exact pairing (so `Ω^{-1/2}` is an inverse
of `Ω^{1/2}` when the latter is invertible). Fails if `negHalf` is not the dual of the root.
Catalogue: qt-not-powers-of-a-chosen-square-root. -/
theorem exactPairing_root_negHalf {C : Type u} [Category.{u} C] [MonoidalCategory C] {K : C}
    (θ : SquareRoot K) [HasRightDual θ.root] : Nonempty (ExactPairing θ.root θ.negHalf) :=
  ⟨inferInstanceAs (ExactPairing θ.root (θ.root)ᘁ)⟩

/-- Characterisation: in a braided category (objects in `Type u`, morphisms in `Type v`),
`Ω^{-1/2}` agrees with the left dual of `Ω^{1/2}`, by uniqueness of left duals (Mathlib's
`leftDualIso`) applied to the braided swap (`exactPairing_swap`) of the right exact pairing. It
does not tell the right dual from the left one: in a braided category they agree.
Catalogue: qt-not-powers-of-a-chosen-square-root. -/
theorem negHalf_iso_leftDual {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {K : C} (θ : SquareRoot K) [HasRightDual θ.root] [HasLeftDual θ.root] :
    Nonempty (θ.negHalf ≅ ᘁθ.root) :=
  ⟨leftDualIso (BraidedCategory.exactPairing_swap θ.root (θ.root)ᘁ)
    (HasLeftDual.exact : ExactPairing (ᘁθ.root) θ.root)⟩

/-- Characterisation (objects in `Type u`, morphisms in `Type v`): if `K` is invertible (an
object `K'` with `K ⊗ K' ≅ 𝟙` and `K' ⊗ K ≅ 𝟙`), then so is the root (`root ⊗ (root ⊗ K') ≅ 𝟙`,
and `root ⊗ K'` is also a left inverse), so tensoring on the left with the root is an equivalence;
it is right adjoint to tensoring with the right dual (Mathlib's `tensorLeftAdjunction`), so the
unit and counit of that adjunction are isomorphisms, and with them the coevaluation
`𝟙 ⟶ Ω^{1/2} ⊗ Ω^{-1/2}` and the evaluation `Ω^{-1/2} ⊗ Ω^{1/2} ⟶ 𝟙`: `Ω^{-1/2}` is a
two-sided tensor inverse of `Ω^{1/2}`.
Catalogue: qt-not-powers-of-a-chosen-square-root. -/
theorem negHalf_tensor_inverse_of_invertible {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {K : C} (θ : SquareRoot K) [HasRightDual θ.root]
    (hK : ∃ K' : C, Nonempty (K ⊗ K' ≅ 𝟙_ C) ∧ Nonempty (K' ⊗ K ≅ 𝟙_ C)) :
    IsIso (ε_ θ.root (θ.root)ᘁ) ∧ IsIso (η_ θ.root (θ.root)ᘁ) ∧
      Nonempty (θ.negHalf ⊗ θ.root ≅ 𝟙_ C) ∧ Nonempty (θ.root ⊗ θ.negHalf ≅ 𝟙_ C) := by
  obtain ⟨K', ⟨e₁⟩, ⟨e₂⟩⟩ := hK
  have r : θ.root ⊗ (θ.root ⊗ K') ≅ 𝟙_ C :=
    (α_ θ.root θ.root K').symm ≪≫ whiskerRightIso θ.iso K' ≪≫ e₁
  have l : (K' ⊗ θ.root) ⊗ θ.root ≅ 𝟙_ C :=
    α_ K' θ.root θ.root ≪≫ whiskerLeftIso K' θ.iso ≪≫ e₂
  have lr : K' ⊗ θ.root ≅ θ.root ⊗ K' :=
    (ρ_ _).symm ≪≫ whiskerLeftIso _ r.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso l _ ≪≫ λ_ _
  have rl : (θ.root ⊗ K') ⊗ θ.root ≅ 𝟙_ C := whiskerRightIso lr.symm θ.root ≪≫ l
  have hX : (tensorLeft θ.root).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (tensorLeft θ.root) (tensorLeft (θ.root ⊗ K'))
      ((leftUnitorNatIso C).symm ≪≫ (tensoringLeft C).mapIso rl.symm ≪≫
        tensorLeftTensor (θ.root ⊗ K') θ.root)
      ((tensorLeftTensor θ.root (θ.root ⊗ K')).symm ≪≫ (tensoringLeft C).mapIso r ≪≫
        leftUnitorNatIso C)).isEquivalence_functor
  let adj := tensorLeftAdjunction θ.root (θ.root)ᘁ
  have hD : (tensorLeft (θ.root)ᘁ).IsEquivalence := adj.isEquivalence_left_of_isEquivalence_right
  have hc : IsIso (adj.counit.app (𝟙_ C)) := inferInstance
  have hu : IsIso (adj.unit.app (𝟙_ C)) := inferInstance
  have hc' : adj.counit.app (𝟙_ C) =
      (θ.root)ᘁ ◁ 𝟙 _ ≫ (α_ _ _ _).inv ≫ ε_ θ.root (θ.root)ᘁ ▷ _ ≫ (λ_ _).hom := rfl
  have hu' : adj.unit.app (𝟙_ C) =
      (λ_ _).inv ≫ η_ θ.root (θ.root)ᘁ ▷ _ ≫ (α_ _ _ _).hom ≫ θ.root ◁ 𝟙 _ := rfl
  rw [hc', MonoidalCategory.whiskerLeft_id, Category.id_comp] at hc
  rw [hu', MonoidalCategory.whiskerLeft_id, Category.comp_id] at hu
  have hε1 : IsIso (ε_ θ.root (θ.root)ᘁ ▷ 𝟙_ C) := by
    have := IsIso.of_isIso_comp_left (α_ _ _ _).inv (ε_ θ.root (θ.root)ᘁ ▷ 𝟙_ C ≫ (λ_ _).hom)
    exact IsIso.of_isIso_comp_right _ (λ_ _).hom
  have hη1 : IsIso (η_ θ.root (θ.root)ᘁ ▷ 𝟙_ C) := by
    have := @IsIso.of_isIso_comp_left _ _ _ _ _ (λ_ _).inv
      (η_ θ.root (θ.root)ᘁ ▷ 𝟙_ C ≫ (α_ _ _ _).hom) _ hu
    exact IsIso.of_isIso_comp_right _ (α_ _ _ _).hom
  rw [whiskerRight_id] at hε1 hη1
  have hε : IsIso (ε_ θ.root (θ.root)ᘁ) := by
    have := IsIso.of_isIso_comp_left (ρ_ _).hom (ε_ θ.root (θ.root)ᘁ ≫ (ρ_ _).inv)
    exact IsIso.of_isIso_comp_right _ (ρ_ _).inv
  have hη : IsIso (η_ θ.root (θ.root)ᘁ) := by
    have := IsIso.of_isIso_comp_left (ρ_ _).hom (η_ θ.root (θ.root)ᘁ ≫ (ρ_ _).inv)
    exact IsIso.of_isIso_comp_right _ (ρ_ _).inv
  exact ⟨hε, hη, ⟨@asIso _ _ _ _ (ε_ θ.root (θ.root)ᘁ) hε⟩,
    ⟨(@asIso _ _ _ _ (η_ θ.root (θ.root)ᘁ) hη).symm⟩⟩

/-- At the degree model (the square roots of degree `2`): `Ω^{-1/2} ⊗ Ω^{1/2}` and
`Ω^{1/2} ⊗ Ω^{-1/2}` are the unit (degree
`0`), whichever right dual of the root is taken. False if `negHalf` is the root itself
(degree `1 + 1 = 2 ≠ 0`).
Catalogue: qt-not-powers-of-a-chosen-square-root. -/
theorem negHalf_tensor_inverse_degree_two :
    ∀ (θ : SquareRoot (C := Discrete (Multiplicative ℤ)) ⟨Multiplicative.ofAdd 2⟩)
      [HasRightDual θ.root],
      Nonempty (θ.negHalf ⊗ θ.root ≅ 𝟙_ (Discrete (Multiplicative ℤ))) ∧
        Nonempty (θ.root ⊗ θ.negHalf ≅ 𝟙_ (Discrete (Multiplicative ℤ))) := by
  intro θ _
  exact ⟨⟨Discrete.eqToIso (Discrete.eq_of_hom (ε_ θ.root (θ.root)ᘁ))⟩,
    ⟨Discrete.eqToIso (Discrete.eq_of_hom (η_ θ.root (θ.root)ᘁ)).symm⟩⟩

/-- At the degree model, braided (Mathlib's braiding on a discrete commutative monoid):
for the square roots of degree `2`, `Ω^{-1/2}` is isomorphic to the left
dual of `Ω^{1/2}`, of degree `-1`. False if `negHalf` is the root itself (degree `1 ≠ -1`).
Catalogue: qt-not-powers-of-a-chosen-square-root. -/
theorem negHalf_iso_leftDual_degree_two :
    ∀ (θ : SquareRoot (C := Discrete (Multiplicative ℤ)) ⟨Multiplicative.ofAdd 2⟩)
      [HasRightDual θ.root] [HasLeftDual θ.root], Nonempty (θ.negHalf ≅ ᘁθ.root) := by
  intro θ _ _
  exact ⟨leftDualIso (BraidedCategory.exactPairing_swap θ.root (θ.root)ᘁ)
    (HasLeftDual.exact : ExactPairing (ᘁθ.root) θ.root)⟩

/-- Test, test object written out: for the degree-one square root of a degree-two object in the
degree model, `Ω^{3/2}` has degree `3`. Fails if the power is taken with the wrong exponent
(degree `2`, the square).
Catalogue: qt-not-powers-of-a-chosen-square-root. -/
theorem threeHalves_degree_one :
    (SquareRoot.mk (C := Discrete (Multiplicative ℤ)) (K := ⟨Multiplicative.ofAdd 2⟩)
      ⟨Multiplicative.ofAdd 1⟩ (Discrete.eqToIso rfl)).threeHalves =
      ⟨Multiplicative.ofAdd 3⟩ :=
  rfl

/-- Test, test object written out: for the degree-one square root of a degree-two object in the
degree model, `Ω^{-1/2}` has degree `-1` whichever right dual of the root is chosen. Fails if
`negHalf` forgets the inversion (degree `1`).
Catalogue: qt-not-powers-of-a-chosen-square-root. -/
theorem negHalf_degree_one (d : HasRightDual (Discrete.mk (Multiplicative.ofAdd (1 : ℤ)))) :
    @SquareRoot.negHalf (Discrete (Multiplicative ℤ)) _ _ ⟨Multiplicative.ofAdd 2⟩
      (SquareRoot.mk ⟨Multiplicative.ofAdd 1⟩ (Discrete.eqToIso rfl)) d =
      ⟨Multiplicative.ofAdd (-1)⟩ := by
  have h := congrArg Multiplicative.toAdd
    (Discrete.eq_of_hom (@ExactPairing.coevaluation' _ _ _ _ _ d.exact))
  simp only [Discrete.monoidal_tensorObj_as, Discrete.monoidal_tensorUnit_as, toAdd_mul,
    toAdd_ofAdd, toAdd_one] at h
  change d.rightDual = _
  ext
  simp only [toAdd_ofAdd]
  omega

/-- Test, test object written out: transporting the square root `Fin 3` of `Fin 3 × Fin 3` along
`finRotate 3` on the first factor sends `(0, 0)` to `(1, 0)`. Fails if `ofIso` composes with
`e⁻¹` instead of `e` (which gives `(2, 0)`).
Catalogue: qt-def-square-root-of-an-object-in-a-monoidal-category. -/
theorem ofIso_finRotate :
    (SquareRoot.ofIso (SquareRoot.mk (C := Type) (Fin 3) (Iso.refl (Fin 3 ⊗ Fin 3)))
      (Equiv.toIso ((finRotate 3).prodCongr (Equiv.refl (Fin 3))))).iso.hom
        (show Fin 3 ⊗ Fin 3 from ((0 : Fin 3), (0 : Fin 3))) = ((1 : Fin 3), (0 : Fin 3)) := by
  decide

end CategoryTheory.MonoidalCategory.SquareRoot.Sanity
