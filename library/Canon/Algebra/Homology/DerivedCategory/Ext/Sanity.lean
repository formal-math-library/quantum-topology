import Canon.Algebra.Homology.DerivedCategory.Ext
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits

universe w v u

open CategoryTheory MonoidalCategory Opposite Limits

namespace CategoryTheory.Abelian

variable (k : Type w) [Ring k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasInjectiveResolutions C]

/-- `Ext^0(V₀, M) ≅ Hom(V₀, M)` as `k`-modules: `Hom(V₀, -)` is left exact. -/
theorem extRightDerived_zero_iso (V₀ M : C) :
    Nonempty ((extRightDerived k V₀ 0).obj M ≅ ModuleCat.of k (V₀ ⟶ M)) := by
  have : PreservesFiniteLimits ((linearCoyoneda k C).obj (op V₀)) := by
    have : PreservesFiniteLimits
        ((linearCoyoneda k C).obj (op V₀) ⋙ forget₂ (ModuleCat.{v} k) AddCommGrpCat) :=
      inferInstanceAs (PreservesFiniteLimits (preadditiveCoyoneda.obj (op V₀)))
    exact preservesFiniteLimits_of_reflects_of_preserves _
      (forget₂ (ModuleCat.{v} k) AddCommGrpCat)
  exact ⟨(Functor.rightDerivedZeroIsoSelf ((linearCoyoneda k C).obj (op V₀))).app M⟩

/-- `Ext^{i+1}(V₀, I) = 0` for an injective object `I`. -/
theorem extRightDerived_succ_isZero_of_injective (V₀ I : C) [Injective I] (i : ℕ) :
    IsZero ((extRightDerived k V₀ (i + 1)).obj I) :=
  Functor.isZero_rightDerived_obj_injective_succ _ _ _

end CategoryTheory.Abelian

namespace CategoryTheory.PicardFunctor

variable {A : Type*} [Category A] [MonoidalCategory A] [SymmetricCategory A]
  {B : Type*} [Category B] [MonoidalCategory B] [SymmetricCategory B]

/-- Every braided (strong) monoidal functor in Mathlib's sense is a Picard functor, with the
same tensor isomorphism. -/
theorem exists_of_braided (F : A ⥤ B) [F.Braided] :
    ∃ P : PicardFunctor A B, P.toFunctor = F ∧
      ∀ X Y : A, HEq (P.μIso X Y).hom (Functor.LaxMonoidal.μ F X Y) :=
  ⟨{ toFunctor := F
     μIso := Functor.Monoidal.μIso F
     μIso_hom_natural_left := fun f X' => Functor.LaxMonoidal.μ_natural_left F f X'
     μIso_hom_natural_right := fun X' f => Functor.LaxMonoidal.μ_natural_right F X' f
     associativity := fun X Y Z => Functor.LaxMonoidal.associativity F X Y Z
     braided := fun X Y => Functor.LaxBraided.braided X Y }, rfl, fun _ _ => HEq.rfl⟩

/-- A Picard functor sends the unit to a unit: if `F(𝟙)` has a tensor inverse, then
`F(𝟙) ≅ 𝟙` (Deligne's remark, no unit datum being assumed). -/
theorem nonempty_obj_unit_iso (P : PicardFunctor A B) {Y : B} (e : P.obj (𝟙_ A) ⊗ Y ≅ 𝟙_ B) :
    Nonempty (P.obj (𝟙_ A) ≅ 𝟙_ B) :=
  ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ e.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (P.μIso _ _ ≪≫ P.toFunctor.mapIso (λ_ _)) Y ≪≫ e⟩

/-- A Picard functor preserves strict commutativity: if `β_{X,X} = 𝟙` then
`β_{F X, F X} = 𝟙`. -/
theorem braiding_obj_self_eq_id (P : PicardFunctor A B) (X : A) (h : (β_ X X).hom = 𝟙 _) :
    (β_ (P.obj X) (P.obj X)).hom = 𝟙 _ := by
  have hb := P.braided X X
  rw [h, Functor.map_id, Category.comp_id] at hb
  rw [← cancel_mono (P.μIso X X).hom, ← hb, Category.id_comp]

end CategoryTheory.PicardFunctor
