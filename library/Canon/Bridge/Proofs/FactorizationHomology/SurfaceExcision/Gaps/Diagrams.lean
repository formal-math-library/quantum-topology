/-
Diagrams on nerves in a quasicategory that are left extended from a full subcategory.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtensionExistence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitTransitivity

/-!
# Diagrams left extended from a full subcategory

The extension theorems for left extended sections, stated for diagrams in one quasicategory: a
diagram on a full subcategory with pointwise colimits has a left extended extension, and families
of left extended diagrams extend along inclusions of parameters.

## Main definitions and results

* `FactorizationHomology.Bridge.IsExtendedAlong`
* `FactorizationHomology.Bridge.exists_isExtendedAlong`
* `FactorizationHomology.Bridge.exists_family_isExtendedAlong`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Canon

universe u

namespace FactorizationHomology.Bridge

variable {K L : Type} [SmallCategory K] [SmallCategory L] {X : SSet.{u}} [SSet.Quasicategory X]

/-- A diagram on the nerve of `L` is extended from `K` along `j` when at each object its value is
the colimit of its values at the objects of `K` over that object. -/
def IsExtendedAlong (j : K ⥤ L) (F : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⟶ X) : Prop :=
  ∀ d : L, SSet.IsColimitCylinder
    (nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (NerveSection.commaProj j d)) ≫ F)
    (F.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ d⟩)

omit [SSet.Quasicategory X] in
/-- A left extended section of a constant diagram is an extended diagram. -/
theorem isExtendedAlong_toMap {j : K ⥤ L}
    (t : NerveSection (nerveMap (pointBase L))
      ((Functor.const (Discrete PUnit.{1})).obj X))
    (ht : t.IsLeftExtended j) : IsExtendedAlong j t.toMap := fun d ↦ by
  obtain ⟨H, hH, hη⟩ := ht d ⟨⟨⟩⟩ (𝟙 _)
    { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
    fun _ ↦ HEq.rfl
  exact ⟨_, H, hH, hη⟩

/-- A diagram on a full subcategory with pointwise colimits has an extended extension. -/
theorem exists_isExtendedAlong (j : K ⥤ L) [j.Full] [j.Faithful] (hj : Function.Injective j.obj)
    (f : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⟶ X)
    (hcol : ∀ d ∉ Set.range j.obj, ∃ (k : SSet.uliftFunctor.{u, 0}.obj
        (nerve (CostructuredArrow j d)) ⊗ Δ[1] ⟶ X) (z : X _⦋0⦌),
      SSet.ι₀ ≫ k = SSet.uliftFunctor.{u, 0}.map (nerveMap (CostructuredArrow.proj j d)) ≫ f ∧
        SSet.IsColimitCylinder k z) :
    ∃ F : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⟶ X,
      SSet.uliftFunctor.{u, 0}.map (nerveMap j) ≫ F = f ∧ IsExtendedAlong j F := by
  let t₀ : NerveSection (nerveMap j ≫ nerveMap (pointBase L))
      ((Functor.const (Discrete PUnit.{1})).obj X) := NerveSection.ofMap f
  obtain ⟨t, ht, htj⟩ := NerveSection.exists_leftExtension_of_colimits
    (fun _ ↦ ‹SSet.Quasicategory X›) j hj t₀ fun d hd ↦ by
      obtain ⟨k, z, hk₀, hk⟩ := hcol d hd
      obtain ⟨H, hH, -⟩ := hk.exists_homotopy
      refine ⟨z, SSet.Homotopy.ofCylinder k hk₀ (hH ▸ H.h₁), fun c h ↦ ?_⟩
      exact hk
  refine ⟨t.toMap, ?_, isExtendedAlong_toMap t ht⟩
  exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ eq_of_heq (htj x.down)

/-- A family of extended diagrams, given with parameters in a subobject and on the subcategory
for all parameters, extends. -/
theorem exists_family_isExtendedAlong (j : K ⥤ L) [j.Full] [j.Faithful]
    (hj : Function.Injective j.obj) {A B : SSet.{0}} (i : A ⟶ B) [Mono i]
    (gA : SSet.uliftFunctor.{u, 0}.obj (nerve L ⊗ A) ⟶ X)
    (gB : SSet.uliftFunctor.{u, 0}.obj (nerve K ⊗ B) ⟶ X)
    (hAB : SSet.uliftFunctor.{u, 0}.map (nerveMap j ▷ A) ≫ gA =
      SSet.uliftFunctor.{u, 0}.map (nerve K ◁ i) ≫ gB)
    (hA : ∀ a : A _⦋0⦌, IsExtendedAlong j
      (SSet.uliftFunctor.{u, 0}.map (lift (𝟙 _) (SSet.const a)) ≫ gA))
    (hB : ∀ b : B _⦋0⦌, ∃ F : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⟶ X, IsExtendedAlong j F ∧
      SSet.uliftFunctor.{u, 0}.map (nerveMap j) ≫ F =
        SSet.uliftFunctor.{u, 0}.map (lift (𝟙 _) (SSet.const b)) ≫ gB) :
    ∃ g : SSet.uliftFunctor.{u, 0}.obj (nerve L ⊗ B) ⟶ X,
      SSet.uliftFunctor.{u, 0}.map (nerve L ◁ i) ≫ g = gA ∧
      SSet.uliftFunctor.{u, 0}.map (nerveMap j ▷ B) ≫ g = gB ∧
      ∀ b : B _⦋0⦌, IsExtendedAlong j
        (SSet.uliftFunctor.{u, 0}.map (lift (𝟙 _) (SSet.const b)) ≫ g) := by
  let sA : NerveSection (fst (nerve L) A ≫ nerveMap (pointBase L))
      ((Functor.const (Discrete PUnit.{1})).obj X) := NerveSection.ofMap gA
  let sB : NerveSection ((nerveMap j ▷ B) ≫ fst (nerve L) B ≫ nerveMap (pointBase L))
      ((Functor.const (Discrete PUnit.{1})).obj X) := NerveSection.ofMap gB
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := NerveSection.exists_leftExtension
    (fun _ ↦ ‹SSet.Quasicategory X›) j hj i sA sB
    (fun {m} x ↦ heq_of_eq (ConcreteCategory.congr_hom (NatTrans.congr_app hAB m) ⟨x⟩))
    (fun a ↦ NerveSection.isLeftExtended_of_toMap _ _ rfl (hA a))
    (fun b ↦ by
      obtain ⟨F, hF, hFb⟩ := hB b
      exact ⟨NerveSection.ofMap F, NerveSection.isLeftExtended_of_toMap _ F rfl hF,
        fun {m} x ↦ heq_of_eq (ConcreteCategory.congr_hom (NatTrans.congr_app hFb m) ⟨x⟩)⟩)
  exact ⟨s.toMap, SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ eq_of_heq (hs₁ x.down),
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ eq_of_heq (hs₂ x.down),
    fun b ↦ isExtendedAlong_toMap _ (hs₃ b)⟩

end FactorizationHomology.Bridge
