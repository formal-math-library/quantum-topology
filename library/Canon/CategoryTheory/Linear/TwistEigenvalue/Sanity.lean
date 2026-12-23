import Canon.CategoryTheory.Linear.TwistEigenvalue
import Canon.CategoryTheory.Monoidal.Center.Modularization
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.TensorCat.Modular
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for the twist eigenvalue of a simple object
-/

namespace CategoryTheory.SimpleTwistEigenvalueSanity

open MonoidalCategory TensorCat

universe w v u

section General

variable {F : Type w} [Field F] {C : Type u} [Category.{v} C] [Preadditive C] [Linear F C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The defining equation `θ_X = ω_X • 𝟙 X`. -/
theorem twist_eq_smul (θ : {θ : 𝟭 C ≅ 𝟭 C // IsRibbon θ}) (X : C)
    (hX : Function.Bijective fun c : F => c • 𝟙 X) :
    θ.1.hom.app X = simpleTwistEigenvalue F θ X hX • 𝟙 X :=
  ((Equiv.ofBijective _ hX).apply_symm_apply (θ.1.hom.app X)).symm

/-- The eigenvalue is the only scalar `c` with `θ_X = c • 𝟙 X`. -/
theorem eq_of_twist_eq_smul (θ : {θ : 𝟭 C ≅ 𝟭 C // IsRibbon θ}) (X : C)
    (hX : Function.Bijective fun c : F => c • 𝟙 X) (c : F) (hc : θ.1.hom.app X = c • 𝟙 X) :
    simpleTwistEigenvalue F θ X hX = c :=
  hX.1 ((twist_eq_smul θ X hX).symm.trans hc)

/-- The identity of a simple object is not zero. -/
theorem id_ne_zero (θ : {θ : 𝟭 C ≅ 𝟭 C // IsRibbon θ}) (X : C)
    (hX : Function.Bijective fun c : F => c • 𝟙 X) :
    𝟙 X ≠ 0 ∧ θ.1.hom.app X = simpleTwistEigenvalue F θ X hX • 𝟙 X := by
  refine ⟨fun h => one_ne_zero (α := F) (hX.1 ?_), twist_eq_smul θ X hX⟩
  change (1 : F) • 𝟙 X = (0 : F) • 𝟙 X
  rw [h, smul_zero, smul_zero]

/-- The eigenvalue is not zero, the twist being invertible. -/
theorem ne_zero (θ : {θ : 𝟭 C ≅ 𝟭 C // IsRibbon θ}) (X : C)
    (hX : Function.Bijective fun c : F => c • 𝟙 X) : simpleTwistEigenvalue F θ X hX ≠ 0 := by
  intro h0
  have h := twist_eq_smul θ X hX
  rw [h0, zero_smul] at h
  apply (id_ne_zero θ X hX).1
  have h1 : θ.1.hom.app X ≫ θ.1.inv.app X = 𝟙 X := θ.1.hom_inv_id_app X
  rw [← h1, h, Limits.zero_comp]

/-- Isomorphic simple objects have the same twist eigenvalue. -/
theorem eq_of_iso (θ : {θ : 𝟭 C ≅ 𝟭 C // IsRibbon θ}) {X Y : C} (e : X ≅ Y)
    (hX : Function.Bijective fun c : F => c • 𝟙 X)
    (hY : Function.Bijective fun c : F => c • 𝟙 Y) :
    simpleTwistEigenvalue F θ X hX = simpleTwistEigenvalue F θ Y hY := by
  apply eq_of_twist_eq_smul
  have h : e.hom ≫ θ.1.hom.app Y = θ.1.hom.app X ≫ e.hom := θ.1.hom.naturality e.hom
  rw [twist_eq_smul θ Y hY, Linear.comp_smul, Category.comp_id] at h
  have h2 : (θ.1.hom.app X ≫ e.hom) ≫ e.inv = θ.1.hom.app X := by
    rw [Category.assoc, e.hom_inv_id]
    exact Category.comp_id _
  rw [← h2, ← h, Linear.smul_comp, e.hom_inv_id]

/-- The unit object, when it is simple, has twist eigenvalue `1`: a twist is the identity on the
unit object. -/
theorem unit_eq_one (θ : {θ : 𝟭 C ≅ 𝟭 C // IsRibbon θ})
    (h1 : Function.Bijective fun c : F => c • 𝟙 (𝟙_ C)) :
    simpleTwistEigenvalue F θ (𝟙_ C) h1 = 1 :=
  eq_of_twist_eq_smul θ _ h1 1 (by rw [θ.2.1.app_unit, one_smul])

/-- A zero object is not simple: it has no twist eigenvalue. -/
theorem not_exists_of_id_eq_zero (θ : {θ : 𝟭 C ≅ 𝟭 C // IsRibbon θ}) (X : C) (h0 : 𝟙 X = 0) :
    ¬ ∃ hX : Function.Bijective fun c : F => c • 𝟙 X, simpleTwistEigenvalue F θ X hX ≠ 0 :=
  fun ⟨hX, _⟩ => (id_ne_zero θ X hX).1 h0

/-- The twist eigenvalue is the scalar of the twist, which is defined for
all objects with a default. -/
theorem eq_twistScalar (θ : {θ : 𝟭 C ≅ 𝟭 C // IsRibbon θ}) (X : C)
    (hX : Function.Bijective fun c : F => c • 𝟙 X) :
    simpleTwistEigenvalue F θ X hX = twistScalar F θ.1 X := by
  rw [twistScalar, twist_eq_smul θ X hX, endScalar_smul_id F (id_ne_zero θ X hX).1]

section MonoidalLinear

variable [MonoidalPreadditive C] [MonoidalLinear F C]

/-- A simple object and its dual have the same twist eigenvalue, when the dual is simple. -/
theorem rightDual_eq (θ : {θ : 𝟭 C ≅ 𝟭 C // IsRibbon θ}) (X : C)
    (hX : Function.Bijective fun c : F => c • 𝟙 X)
    (hX' : Function.Bijective fun c : F => c • 𝟙 Xᘁ) :
    simpleTwistEigenvalue F θ Xᘁ hX' = simpleTwistEigenvalue F θ X hX := by
  apply eq_of_twist_eq_smul
  have h : (θ.1.hom.app X)ᘁ = θ.1.hom.app Xᘁ := θ.2.2 X
  rw [← h, twist_eq_smul θ X hX, ← rightAdjointMate_id]
  simp [rightAdjointMate, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]

/-- The balancing law on eigenvalues: when `X`, `Y` and `X ⊗ Y` are simple and the double
braiding of `X` and `Y` is the scalar `s`, then `ω_{X ⊗ Y} = s ω_X ω_Y`. -/
theorem tensor_eq (θ : {θ : 𝟭 C ≅ 𝟭 C // IsRibbon θ}) (X Y : C)
    (hX : Function.Bijective fun c : F => c • 𝟙 X)
    (hY : Function.Bijective fun c : F => c • 𝟙 Y)
    (hXY : Function.Bijective fun c : F => c • 𝟙 (X ⊗ Y)) (s : F)
    (hs : (β_ X Y).hom ≫ (β_ Y X).hom = s • 𝟙 (X ⊗ Y)) :
    simpleTwistEigenvalue F θ (X ⊗ Y) hXY =
      s * simpleTwistEigenvalue F θ X hX * simpleTwistEigenvalue F θ Y hY := by
  apply eq_of_twist_eq_smul
  have h := θ.2.1 X Y
  rw [← Category.assoc, hs, twist_eq_smul θ X hX, twist_eq_smul θ Y hY] at h
  rw [h, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul]
  simp only [id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, smul_smul]
  congr 1
  ring

end MonoidalLinear

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- An absolutely simple object is simple in the sense used here. -/
theorem bijective_of_isAbsolutelySimple (X : C) [IsAbsolutelySimple F X] :
    Function.Bijective fun c : F => c • 𝟙 X := by
  refine ⟨fun c c' h => ?_, fun f => ?_⟩
  · have h0 : (c - c') • 𝟙 X = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr h
    rcases smul_eq_zero.mp h0 with h1 | h1
    · exact sub_eq_zero.mp h1
    · exact absurd h1 (id_nonzero X)
  · obtain ⟨c, hc⟩ := IsAbsolutelySimple.surjective_algebraMap (k := F) (X := X) f
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl⟩

/-- On an absolutely simple object of a balanced category whose twist is the ribbon structure, the
twist eigenvalue is the scalar by which the balancing twist acts. -/
theorem eq_scalar_balancedCategory_twist [BalancedCategory C]
    (θ : {θ : 𝟭 C ≅ 𝟭 C // IsRibbon θ})
    (hθ : ∀ X : C, θ.1.hom.app X = (BalancedCategory.twist X).hom) (X : C)
    [IsAbsolutelySimple F X] :
    simpleTwistEigenvalue F θ X (bijective_of_isAbsolutelySimple X) =
      IsAbsolutelySimple.scalar F (BalancedCategory.twist X).hom := by
  apply eq_of_twist_eq_smul
  have hs := Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := F) (X := X) (BalancedCategory.twist X).hom)
  rw [Algebra.algebraMap_eq_smul_one] at hs
  exact (hθ X).trans hs.symm

end General

section Symmetric

variable {F : Type w} [Field F] {C : Type u} [Category.{v} C] [Preadditive C] [Linear F C]
  [MonoidalCategory C] [SymmetricCategory C] [RightRigidCategory C]

/-- In a symmetric category with duals the trivial twist is a ribbon structure, and every simple
object has twist eigenvalue `1` for it. -/
theorem refl_eq_one (X : C) (hX : Function.Bijective fun c : F => c • 𝟙 X) :
    simpleTwistEigenvalue F ⟨Iso.refl (𝟭 C), isRibbon_refl_of_symmetric⟩ X hX = 1 :=
  eq_of_twist_eq_smul _ X hX 1 (by rw [one_smul]; rfl)

end Symmetric

section Vec

/-- The unit object of the rational vector spaces of finite dimension, the line, is simple. -/
theorem bijective_smul_id_unit_vec :
    Function.Bijective fun c : ℚ => c • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  have h := fgModuleCat_unit_end (k := ℚ)
  refine ⟨fun c c' hcc => h.1 ?_, fun f => ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact hcc
  · obtain ⟨c, hc⟩ := h.2 f
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl⟩

/-- Every ribbon structure on the rational vector spaces has twist eigenvalue `1` on the line:
multiplication by `2`, which is not a twist, is not admitted. -/
theorem vec_unit (θ : {θ : 𝟭 (FGModuleCat.{0} ℚ) ≅ 𝟭 (FGModuleCat.{0} ℚ) // IsRibbon θ}) :
    simpleTwistEigenvalue ℚ θ (𝟙_ (FGModuleCat.{0} ℚ)) bijective_smul_id_unit_vec = 1 :=
  unit_eq_one θ _

/-- The rational plane is not simple: it has no twist eigenvalue. -/
theorem not_exists_vec_plane
    (θ : {θ : 𝟭 (FGModuleCat.{0} ℚ) ≅ 𝟭 (FGModuleCat.{0} ℚ) // IsRibbon θ}) :
    ¬ ∃ hX : Function.Bijective fun c : ℚ => c • 𝟙 (FGModuleCat.of ℚ (ℚ × ℚ)),
      simpleTwistEigenvalue ℚ θ (FGModuleCat.of ℚ (ℚ × ℚ)) hX ≠ 0 := by
  rintro ⟨hX, -⟩
  obtain ⟨c, hc⟩ := hX.2 (FGModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ))
  have h1 : c • ((1 : ℚ), (0 : ℚ)) = (1, 0) :=
    congrArg (fun f : FGModuleCat.of ℚ (ℚ × ℚ) ⟶ FGModuleCat.of ℚ (ℚ × ℚ) =>
      f.hom.hom (1, 0)) hc
  have h2 : c • ((0 : ℚ), (1 : ℚ)) = (0, 0) :=
    congrArg (fun f : FGModuleCat.of ℚ (ℚ × ℚ) ⟶ FGModuleCat.of ℚ (ℚ × ℚ) =>
      f.hom.hom (0, 1)) hc
  simp at h1 h2
  exact one_ne_zero (h1.symm.trans h2)

end Vec

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (b : Bicharacter G k)

/-- Every object of the pointed category of a bicharacter over a field is simple. -/
theorem bijective_smul_id_pointed (x : Pointed b) :
    Function.Bijective fun c : k => c • 𝟙 x := by
  refine ⟨fun c c' h => ?_, fun f => ⟨Pointed.scalar f, Pointed.hom_ext ?_⟩⟩
  · simpa using congrArg Pointed.scalar h
  · simp

/-- In the pointed category of a bicharacter `b`, with the ribbon structure of its quadratic
form, the object of degree `x` has twist eigenvalue `b(x, x)`. -/
theorem pointed_quadratic (x : Pointed b) :
    simpleTwistEigenvalue k ⟨Pointed.quadraticTwist b, Pointed.isRibbon_quadraticTwist b⟩ x
      (bijective_smul_id_pointed b x) = b.toFun x.deg x.deg :=
  eq_of_twist_eq_smul _ x _ _
    (Pointed.hom_ext (by simp [Pointed.quadraticTwist, Bicharacter.quadratic]))

attribute [local instance] Pointed.fact_prime_seven

/-- The pointed ribbon category of `ℤ/3` over `ℤ/7`, braided by `b(x, y) = 2 ^ (x y)` with `2` a
primitive cube root of unity: its three simple objects have the twist eigenvalues `1`, `2`,
`2`. -/
theorem pointedThree (x : ZMod 3) :
    simpleTwistEigenvalue (ZMod 7)
      ⟨Pointed.quadraticTwist Pointed.bicharThree,
        Pointed.isRibbon_quadraticTwist Pointed.bicharThree⟩
      (⟨x⟩ : Pointed Pointed.bicharThree) (bijective_smul_id_pointed _ _) = 2 ^ (x.val ^ 2) := by
  rw [pointed_quadratic]
  revert x
  decide

/-- There the object of degree `1` and its dual, of degree `2`, have the same twist eigenvalue
`2`, which is not `1`: the twist is not trivial. -/
theorem pointedThree_one :
    simpleTwistEigenvalue (ZMod 7)
        ⟨Pointed.quadraticTwist Pointed.bicharThree,
          Pointed.isRibbon_quadraticTwist Pointed.bicharThree⟩
        (⟨1⟩ : Pointed Pointed.bicharThree) (bijective_smul_id_pointed _ _) = 2 ∧
      simpleTwistEigenvalue (ZMod 7)
        ⟨Pointed.quadraticTwist Pointed.bicharThree,
          Pointed.isRibbon_quadraticTwist Pointed.bicharThree⟩
        (⟨1⟩ : Pointed Pointed.bicharThree)ᘁ (bijective_smul_id_pointed _ _) = 2 ∧
      (2 : ZMod 7) ≠ 1 := by
  refine ⟨(pointedThree 1).trans (by decide), ?_, by decide⟩
  exact (pointedThree 2).trans (by decide)

end Pointed

section VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The line `δ_g` of degree `g` among the graded vector spaces of a group is simple. -/
theorem bijective_smul_id_single (g : G) :
    Function.Bijective fun c : k => c • 𝟙 (VecG.single k (toCocycle ζ) g) :=
  (VecG.singleEndEquiv (ω := toCocycle ζ) g).symm.bijective

/-- Graded vector spaces of an abelian group, with the associator and the braiding of an abelian
3-cocycle `(ω, c)` and its ribbon structure: the line `δ_g` has twist eigenvalue `c(g, g)`. -/
theorem vecG_single (g : G) :
    simpleTwistEigenvalue k ⟨VecG.twist ζ, VecG.isRibbon_twist ζ⟩
      (VecG.single k (toCocycle ζ) g) (bijective_smul_id_single ζ g) = ζ.1.2 g g :=
  eq_of_twist_eq_smul _ _ _ _ (VecG.twist_hom_app_single ζ g)

/-- The abelian 3-cocycle of the semion category: the cyclic abelian 3-cocycle of `i` on the
group with two elements, with braiding `c(a, b) = i ^ (a b)`. -/
noncomputable def semionCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ :=
  mulAbelianCocycles₃.cyclic (Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, pow_mul, Complex.I_sq,
      neg_one_sq, Units.val_one]))
    (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, pow_mul, Complex.I_sq,
      neg_one_sq, Units.val_one]))

/-- In the semion category, a modular category, the non-trivial simple object has twist
eigenvalue `i`. -/
theorem semion :
    simpleTwistEigenvalue ℂ ⟨VecG.twist semionCocycle, VecG.isRibbon_twist semionCocycle⟩
      (VecG.single ℂ (toCocycle semionCocycle) (Multiplicative.ofAdd 1))
      (bijective_smul_id_single semionCocycle _) = Complex.I := by
  rw [vecG_single]
  change ((Units.mk0 Complex.I Complex.I_ne_zero ^ (1 * 1) : ℂˣ) : ℂ) = _
  rw [mul_one, pow_one, Units.val_mk0]

/-- In the semion category the trivial simple object has twist eigenvalue `1`. -/
theorem semion_one :
    simpleTwistEigenvalue ℂ ⟨VecG.twist semionCocycle, VecG.isRibbon_twist semionCocycle⟩
      (VecG.single ℂ (toCocycle semionCocycle) 1)
      (bijective_smul_id_single semionCocycle _) = 1 := by
  rw [vecG_single]
  change ((Units.mk0 Complex.I Complex.I_ne_zero ^ (0 * 0) : ℂˣ) : ℂ) = _
  rw [mul_zero, pow_zero, Units.val_one]

end VecG

end CategoryTheory.SimpleTwistEigenvalueSanity
