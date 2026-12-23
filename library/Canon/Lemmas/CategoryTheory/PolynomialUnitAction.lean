import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Monoidal.Linear
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Canon.CategoryTheory.Monoidal.Action.Linear

/-!
# A monoidal category with one object acting through scalars

The monoidal category `PolyUnit` has one object, the unit, whose endomorphisms are the
polynomials in one variable over `ℚ`; composition and tensor product of morphisms are both the
product of polynomials. It acts on every `ℚ`-linear category `D`: the object acts as the
identity functor, and a polynomial `p` acts on an object of `D` as the scalar `p(0)`.

The action is bilinear and, for the object of `PolyUnit`, exact in the variable from `D`. It is
not exact in the variable from `PolyUnit` unless `D` is zero: the variable `X` is a
monomorphism of `PolyUnit` and acts as zero.

The file also records that finite-dimensional rational vector spaces form a locally finite
abelian category, a category on which this action can be tested.
-/

open CategoryTheory MonoidalCategory Polynomial

noncomputable section

/-- The one object of the monoidal category whose endomorphisms are the polynomials over `ℚ`. -/
inductive PolyUnit : Type
  /-- The only object, the unit of the monoidal structure. -/
  | pt

namespace PolyUnit

instance category : Category PolyUnit where
  Hom _ _ := ℚ[X]
  id _ := (1 : ℚ[X])
  comp f g := (f * g : ℚ[X])
  id_comp f := one_mul (f : ℚ[X])
  comp_id f := mul_one (f : ℚ[X])
  assoc f g h := mul_assoc (f : ℚ[X]) g h

/-- A morphism of `PolyUnit`, read as a polynomial. -/
abbrev toPoly {a b : PolyUnit} (f : a ⟶ b) : ℚ[X] := f

/-- The variable `X`, as an endomorphism of the object of `PolyUnit`. -/
def varX : pt ⟶ pt := (X : ℚ[X])

instance preadditive : Preadditive PolyUnit where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℚ[X])
  add_comp _ _ _ f f' g := add_mul (toPoly f) (toPoly f') (toPoly g)
  comp_add _ _ _ f g g' := mul_add (toPoly f) (toPoly g) (toPoly g')

instance linear : Linear ℚ PolyUnit where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ[X])
  smul_comp _ _ _ r f g := smul_mul_assoc r (toPoly f) (toPoly g)
  comp_smul _ _ _ f r g := mul_smul_comm r (toPoly f) (toPoly g)

instance monoidalCategory : MonoidalCategory PolyUnit where
  tensorObj _ _ := pt
  whiskerLeft _ _ _ f := toPoly f
  whiskerRight f _ := toPoly f
  tensorHom f g := toPoly f * toPoly g
  tensorUnit := pt
  associator _ _ _ := Iso.refl pt
  leftUnitor _ := Iso.refl pt
  rightUnitor _ := Iso.refl pt
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := one_mul (1 : ℚ[X])
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    mul_mul_mul_comm (toPoly f₁) (toPoly f₂) (toPoly g₁) (toPoly g₂)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ :=
    (mul_one (toPoly f₁ * toPoly f₂ * toPoly f₃)).trans
      ((mul_assoc (toPoly f₁) (toPoly f₂) (toPoly f₃)).trans
        (one_mul (toPoly f₁ * (toPoly f₂ * toPoly f₃))).symm)
  leftUnitor_naturality f := (mul_one (toPoly f)).trans (one_mul (toPoly f)).symm
  rightUnitor_naturality f := (mul_one (toPoly f)).trans (one_mul (toPoly f)).symm
  pentagon _ _ _ _ := congrArg (fun p : ℚ[X] => (1 : ℚ[X]) * p) (one_mul (1 : ℚ[X]))
  triangle _ _ := one_mul (1 : ℚ[X])

instance monoidalPreadditive : MonoidalPreadditive PolyUnit where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

instance monoidalLinear : MonoidalLinear ℚ PolyUnit where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

/-- The variable `X` is a monomorphism of `PolyUnit`: polynomials over a field can be cancelled
by `X`. -/
theorem mono_varX : Mono varX :=
  ⟨fun g h e =>
    mul_right_cancel₀ (M₀ := ℚ[X]) (b := X) X_ne_zero (show toPoly g * X = toPoly h * X from e)⟩

section Action

variable (D : Type*) [Category D] [Preadditive D] [Linear ℚ D]

open MonoidalLeftAction

/-- The action of `PolyUnit` on a `ℚ`-linear category: the object acts as the identity functor
and a polynomial `p` acts on every object as the scalar `p(0)`. -/
instance leftAction : MonoidalLeftAction PolyUnit D where
  actionObj _ d := d
  actionHomLeft f d := (toPoly f).eval 0 • 𝟙 d
  actionHomRight _ _ _ g := g
  actionHom f g := (toPoly f).eval 0 • g
  actionAssocIso _ _ d := Iso.refl d
  actionUnitIso d := Iso.refl d
  actionHom_def f g := by simp [Linear.smul_comp]
  actionHomRight_id _ _ := rfl
  id_actionHomLeft _ d := by
    show (1 : ℚ[X]).eval 0 • 𝟙 d = 𝟙 d
    simp
  actionHom_comp f₁ f₂ g₁ g₂ := by
    show (toPoly f₁ * toPoly f₂).eval 0 • (g₁ ≫ g₂) =
      ((toPoly f₁).eval 0 • g₁) ≫ ((toPoly f₂).eval 0 • g₂)
    rw [eval_mul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  actionAssocIso_hom_naturality f g h := by
    show ((toPoly f * toPoly g).eval 0 • h) ≫ 𝟙 _ =
      𝟙 _ ≫ ((toPoly f).eval 0 • ((toPoly g).eval 0 • h))
    simp [mul_smul]
  actionUnitIso_hom_naturality f := by simp
  whiskerLeft_actionHomLeft _ _ _ f d := by
    show (toPoly f).eval 0 • 𝟙 d = 𝟙 _ ≫ ((toPoly f).eval 0 • 𝟙 d) ≫ 𝟙 _
    simp
  whiskerRight_actionHomLeft _ f d := by
    show (toPoly f).eval 0 • 𝟙 d = 𝟙 _ ≫ ((toPoly f).eval 0 • 𝟙 d) ≫ 𝟙 _
    simp
  associator_actionHom _ _ _ d := by
    show ((1 : ℚ[X]).eval 0 • 𝟙 d) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 d ≫ 𝟙 d
    simp
  leftUnitor_actionHom _ d := by
    show (1 : ℚ[X]).eval 0 • 𝟙 d = 𝟙 d ≫ 𝟙 d
    simp
  rightUnitor_actionHom _ d := by
    show (1 : ℚ[X]).eval 0 • 𝟙 d = 𝟙 d ≫ 𝟙 d
    simp

/-- A polynomial acts on an object as the scalar that is its value at `0`. -/
theorem actionHomLeft_eq {a b : PolyUnit} (f : a ⟶ b) (d : D) :
    f ⊵ₗ d = (toPoly f).eval 0 • 𝟙 d :=
  rfl

/-- The variable `X` acts as zero. -/
theorem actionHomLeft_varX (d : D) : varX ⊵ₗ d = 0 := by
  show (X : ℚ[X]).eval 0 • 𝟙 d = 0
  simp

/-- The action of `PolyUnit` is bilinear on morphisms. -/
instance isLinearLeftAction : IsLinearLeftAction ℚ PolyUnit D where
  add_actionHomLeft f g d := by
    show (toPoly f + toPoly g).eval 0 • 𝟙 d = (toPoly f).eval 0 • 𝟙 d + (toPoly g).eval 0 • 𝟙 d
    simp [add_smul]
  smul_actionHomLeft c _ _ f d := by
    show (c • toPoly f).eval 0 • 𝟙 d = c • ((toPoly f).eval 0 • 𝟙 d)
    simp [mul_smul]
  actionHomRight_add _ _ _ _ _ := rfl
  actionHomRight_smul _ _ _ _ _ := rfl

/-- The object of `PolyUnit` acts as the identity functor, which preserves finite limits. -/
instance preservesFiniteLimits_actionLeft (c : PolyUnit) :
    Limits.PreservesFiniteLimits (actionLeft D c) :=
  inferInstanceAs (Limits.PreservesFiniteLimits (𝟭 D))

/-- The object of `PolyUnit` acts as the identity functor, which preserves finite colimits. -/
instance preservesFiniteColimits_actionLeft (c : PolyUnit) :
    Limits.PreservesFiniteColimits (actionLeft D c) :=
  inferInstanceAs (Limits.PreservesFiniteColimits (𝟭 D))

end Action

end PolyUnit

namespace PolyUnit

universe u

variable (k : Type u) [Field k]

/-- A monomorphism of finite-dimensional vector spaces is injective. -/
theorem injective_of_mono {V W : FGModuleCat.{u} k} (f : V ⟶ W) [Mono f] :
    Function.Injective f.hom.hom := by
  have : Mono ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

/-- The dimension of a subobject of a finite-dimensional vector space grows strictly with the
subobject. -/
theorem finrank_subobject_strictMono (V : FGModuleCat.{u} k) :
    StrictMono fun S : Subobject V => Module.finrank k (S : FGModuleCat.{u} k).obj := by
  intro S T hST
  have : Module.Finite k (T : FGModuleCat.{u} k).obj := (T : FGModuleCat.{u} k).property
  have : Module.Finite k (S : FGModuleCat.{u} k).obj := (S : FGModuleCat.{u} k).property
  have hinj : Function.Injective (Subobject.ofLE S T hST.le).hom.hom := injective_of_mono k _
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun heq => hST.ne ?_
  have : IsIso ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map (Subobject.ofLE S T hST.le)) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩
  have : IsIso (Subobject.ofLE S T hST.le) :=
    isIso_of_reflects_iso _ (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))
  exact Subobject.eq_of_comm (asIso (Subobject.ofLE S T hST.le)) (Subobject.ofLE_arrow hST.le)

/-- The finite-dimensional vector spaces over a field form a locally finite abelian category:
morphism spaces are finite-dimensional, and every object has finite length, since the dimension
of a subobject is at most that of the object. -/
theorem isLocallyFiniteAbelian_fgModuleCat : IsLocallyFiniteAbelian k (FGModuleCat.{u} k) where
  finiteDimensional_hom _ _ := inferInstance
  isFiniteLengthObject V := by
    have : Module.Finite k V.obj := V.property
    let d : Subobject V → Fin (Module.finrank k V.obj + 1) := fun S =>
      ⟨Module.finrank k (S : FGModuleCat.{u} k).obj, by
        have : Module.Finite k (S : FGModuleCat.{u} k).obj := (S : FGModuleCat.{u} k).property
        exact Nat.lt_succ_of_le
          (LinearMap.finrank_le_finrank_of_injective (injective_of_mono k S.arrow))⟩
    have hd : StrictMono d := fun S T h => finrank_subobject_strictMono k V h
    exact ⟨(isArtinianObject_iff_not_strictAnti V).2 fun f hf =>
        not_strictAnti_of_wellFoundedLT (d ∘ f) (hd.comp_strictAnti hf),
      (isNoetherianObject_iff_not_strictMono V).2 fun f hf =>
        not_strictMono_of_wellFoundedGT (d ∘ f) (hd.comp hf)⟩

end PolyUnit
