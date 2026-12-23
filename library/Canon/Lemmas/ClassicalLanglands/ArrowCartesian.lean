import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Cartesian morphisms for the codomain functor of an arrow category

## Main results

* `CategoryTheory.Arrow.isStronglyCartesian_rightFunc_of_isPullback`
* `CategoryTheory.Arrow.isPullback_of_isStronglyCartesian_rightFunc`
-/

universe v u

namespace CategoryTheory.Arrow

open CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {a b : Arrow C} (φ : a ⟶ b)

/-- A pullback square is cartesian for the codomain functor. -/
theorem isStronglyCartesian_rightFunc_of_isPullback
    (h : IsPullback φ.left a.hom b.hom φ.right) :
    (rightFunc : Arrow C ⥤ C).IsStronglyCartesian φ.right φ where
  toIsHomLift := IsHomLift.map rightFunc φ
  universal_property' {a'} g φ' hφ' := by
    have hr : φ'.right = g ≫ φ.right :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ rightFunc a' b (g ≫ φ.right) φ' hφ').symm
    have w : φ'.left ≫ b.hom = (a'.hom ≫ g) ≫ φ.right := by
      exact (Arrow.w φ').trans ((congrArg (a'.hom ≫ ·) hr).trans (Category.assoc _ _ _).symm)
    refine ⟨Arrow.homMk (h.lift φ'.left (a'.hom ≫ g) w) g (h.lift_snd _ _ _),
      ⟨IsHomLift.map rightFunc (Arrow.homMk (h.lift φ'.left (a'.hom ≫ g) w) g (h.lift_snd _ _ _)),
        Arrow.hom_ext _ _ (h.lift_fst _ _ _) hr.symm⟩, ?_⟩
    rintro χ ⟨hχ, rfl⟩
    have hg : χ.right = g :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ rightFunc a' a g χ hχ).symm
    refine Arrow.hom_ext _ _ (h.hom_ext ?_ ?_) hg
    · exact (h.lift_fst _ _ _).symm
    · exact ((Arrow.w χ).trans (congrArg (a'.hom ≫ ·) hg)).trans (h.lift_snd _ _ _).symm

private theorem isPullback_aux
    (h : (rightFunc : Arrow C ⥤ C).IsStronglyCartesian φ.right φ) :
    IsPullback φ.left a.hom b.hom φ.right := by
  have key : ∀ s : Limits.PullbackCone b.hom φ.right,
      ∃! l : s.pt ⟶ a.left, l ≫ φ.left = s.fst ∧ l ≫ a.hom = s.snd := fun s => by
    let φ' : Arrow.mk s.snd ⟶ b := Arrow.homMk s.fst φ.right s.condition
    have : (rightFunc : Arrow C ⥤ C).IsHomLift (𝟙 (rightFunc.obj (Arrow.mk s.snd)) ≫ φ.right) φ' :=
      IsHomLift.of_fac _ _ _ rfl rfl
        ((Category.id_comp φ.right).trans ((Category.id_comp _).trans (Category.comp_id φ.right)).symm)
    obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ :=
      @Functor.IsStronglyCartesian.universal_property' _ _ _ _ rightFunc _ _ _ _ φ.right φ h
        (Arrow.mk s.snd) (𝟙 _) φ' this
    have hr : χ.right = 𝟙 _ :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ rightFunc (Arrow.mk s.snd) a (𝟙 _) χ hχ).symm
    refine ⟨χ.left, ⟨congrArg (fun ψ => ψ.left) hc, ?_⟩, fun l ⟨h₁, h₂⟩ => ?_⟩
    · exact (Arrow.w χ).trans ((congrArg (s.snd ≫ ·) hr).trans (Category.comp_id _))
    · exact congrArg (fun ψ => ψ.left) (hu (Arrow.homMk l (𝟙 _) (h₂.trans (Category.comp_id _).symm))
        ⟨IsHomLift.of_fac _ _ _ rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm, Arrow.hom_ext _ _ h₁ (Category.id_comp _)⟩)
  exact ⟨⟨Arrow.w φ⟩, ⟨Limits.PullbackCone.IsLimit.mk (Arrow.w φ)
    (fun s => (key s).choose) (fun s => (key s).choose_spec.1.1) (fun s => (key s).choose_spec.1.2)
    (fun s m h₁ h₂ => (key s).choose_spec.2 m ⟨h₁, h₂⟩)⟩⟩

/-- A cartesian morphism for the codomain functor is a pullback square. -/
theorem isPullback_of_isStronglyCartesian_rightFunc {R S : C} {f : R ⟶ S}
    (h : (rightFunc : Arrow C ⥤ C).IsStronglyCartesian f φ) :
    IsPullback φ.left a.hom b.hom φ.right := by
  have := h.toIsHomLift
  subst_hom_lift (rightFunc : Arrow C ⥤ C) f φ
  exact isPullback_aux φ h

end CategoryTheory.Arrow
