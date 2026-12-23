/-
Tests for morphisms of quasitriangular Hopf monads.
-/
import Canon.CategoryTheory.Monad.HopfMonad.RMatrixHom
import Canon.CategoryTheory.Monad.HopfMonad.Sanity
import Mathlib.Data.ZMod.Basic

/-!
# Tests for morphisms of quasitriangular Hopf monads

* The identity is a morphism from `(T, R)` to `(T, R')` exactly when `R = R'`; composites of
  morphisms are morphisms.
* Restriction of modules along a morphism takes the braiding of `R'` to that of `R`.
* Super degrees: the identity respects the sign R-matrix and does not carry it to the trivial one.
* A map of monads that is not a morphism of bimonads is no morphism, wherever it carries `R`.
* On sets and relations inversion of a commutative group is an endomorphism of the functions on
  it with the exchange R-matrix, and for three elements it is not the identity.
-/

namespace CategoryTheory.Monad.RMatrixHomSanity

universe v u

open MonoidalCategory HopfMonadSanity HopfMonadSanity.Degree

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T T' T'' : Monad C} [T.toFunctor.OplaxMonoidal] [T'.toFunctor.OplaxMonoidal]
  [T''.toFunctor.OplaxMonoidal]

/-- The identity carries `R` to `R'` exactly when they are equal. -/
theorem id_iff (R R' : ∀ X Y : C, X ⊗ Y ⟶ T.obj Y ⊗ T.obj X) :
    IsQuasitriangularHom (𝟙 T) R R' ↔ R = R' := by
  refine ⟨fun h => ?_, fun h => ⟨id_isBimonadHom C T, fun X Y => ?_⟩⟩
  · funext X Y
    simpa using h.app_rMatrix X Y
  · simp [h]

/-- Composites of morphisms of quasitriangular Hopf monads are such morphisms. -/
theorem comp {R : ∀ X Y : C, X ⊗ Y ⟶ T.obj Y ⊗ T.obj X}
    {R' : ∀ X Y : C, X ⊗ Y ⟶ T'.obj Y ⊗ T'.obj X}
    {R'' : ∀ X Y : C, X ⊗ Y ⟶ T''.obj Y ⊗ T''.obj X} {f : T ⟶ T'} {g : T' ⟶ T''}
    (hf : IsQuasitriangularHom f R R') (hg : IsQuasitriangularHom g R' R'') :
    IsQuasitriangularHom (f ≫ g) R R'' := by
  refine ⟨⟨fun X Y => ?_, ?_⟩, fun X Y => ?_⟩
  · simp [hg.app_δ, reassoc_of% (hf.app_δ X Y)]
  · simp [hg.app_counit, hf.app_counit]
  · simp [← hg.app_rMatrix, ← hf.app_rMatrix]

/-- Restriction along a morphism takes the braiding of `R'` to the braiding of `R`. -/
theorem action_eq {R : ∀ X Y : C, X ⊗ Y ⟶ T.obj Y ⊗ T.obj X}
    {R' : ∀ X Y : C, X ⊗ Y ⟶ T'.obj Y ⊗ T'.obj X} {f : T ⟶ T'}
    (hf : IsQuasitriangularHom f R R') (M N : T'.Algebra) :
    R M.A N.A ≫ ((f.app N.A ≫ N.a) ⊗ₘ (f.app M.A ≫ M.a)) = R' M.A N.A ≫ (N.a ⊗ₘ M.a) := by
  rw [← hf.app_rMatrix, Category.assoc, tensorHom_comp_tensorHom]

/-- The trivial family is an R-matrix on super degrees. -/
theorem one_isRMatrix : (identity (Degree true)).IsRMatrix (scalarR fun _ _ => 1) := by
  rw [scalarR_isRMatrix_iff]
  simp

/-- The identity respects the sign R-matrix and does not carry it to the trivial one. -/
theorem sign_to_sign_and_not_to_one :
    IsQuasitriangularHom (𝟙 (identity (Degree true)))
        (scalarR sign) (scalarR sign) ∧
      ¬ IsQuasitriangularHom (𝟙 (identity (Degree true)))
        (scalarR sign) (scalarR fun _ _ => 1) := by
  refine ⟨(id_iff _ _).2 rfl, fun h => ?_⟩
  have e := congrArg Mor.scalar (congrFun (congrFun ((id_iff _ _).1 h) ⟨1⟩) ⟨1⟩)
  change sign 1 1 = 1 at e
  simp [sign] at e

/-- Carrying `R` to its image is not enough: the map must be one of bimonads. -/
theorem not_of_not_isBimonadHom :
    ¬ IsQuasitriangularHom (coactionHom (Equiv.Perm (Fin 2)) fun _ => Equiv.swap 0 1)
      (coactionR (Equiv.Perm (Fin 2))) (fun X Y => coactionR (Equiv.Perm (Fin 2)) X Y ≫
        ((coactionHom (Equiv.Perm (Fin 2)) fun _ => Equiv.swap 0 1).app Y ⊗ₘ
          (coactionHom (Equiv.Perm (Fin 2)) fun _ => Equiv.swap 0 1).app X)) :=
  fun h => absurd ((coactionHom_isBimonadHom_iff _ _).1 h.toIsBimonadHom).2 (by decide)

open RelObj RelMonoid in
/-- For a commutative group `G` the functions on `G` in sets and relations are quasitriangular
with the exchange as R-matrix, and inversion is a morphism of this quasitriangular Hopf monad to
itself. -/
theorem groupDualInv_hom (G : Type) [CommGroup G] :
    (groupDual G).monad.IsRMatrix (swapUnits G) ∧
      IsQuasitriangularHom (groupDualInv G) (swapUnits G) (swapUnits G) :=
  ⟨(swapUnits_isRMatrix_iff G).2 mul_comm,
    ⟨groupDualInv_δ G, groupDualInv_counit G⟩, groupDualInv_swapUnits G⟩

open RelObj RelMonoid in
/-- Inversion on the group of three elements gives a morphism other than the identity. -/
theorem exists_ne_id :
    ∃ f : (groupDual (Multiplicative (ZMod 3))).monad ⟶
        (groupDual (Multiplicative (ZMod 3))).monad,
      IsQuasitriangularHom f (swapUnits _) (swapUnits _) ∧ f ≠ 𝟙 _ := by
  refine ⟨_, (groupDualInv_hom (Multiplicative (ZMod 3))).2, fun h => ?_⟩
  have h' := (congrArg (fun r => r.rel (Multiplicative.ofAdd (1 : ZMod 3), PUnit.unit)
    (Multiplicative.ofAdd (2 : ZMod 3), PUnit.unit)) (congrArg (fun g : (groupDual (Multiplicative
      (ZMod 3))).monad ⟶ (groupDual (Multiplicative (ZMod 3))).monad => g.app (𝟙_ RelObj)) h)).mp
    ⟨by decide, rfl⟩
  exact absurd (congrArg (fun q : Multiplicative (ZMod 3) × PUnit => q.1) h') (by decide)

end CategoryTheory.Monad.RMatrixHomSanity
