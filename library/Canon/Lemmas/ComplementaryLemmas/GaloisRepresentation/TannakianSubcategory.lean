import Canon.CategoryTheory.Monoidal.Tannakian.Subcategory
import Mathlib.RepresentationTheory.FDRep

/-!
# Tannakian subcategories of the category of representations

A class of finite-dimensional representations that contains the unit and is closed under tensor
products, dual representations, products, subobjects and quotients is a Tannakian subcategory.

## Main results

* `ComplementaryLemmas.TannakianSubcategory.dualIso`: the dual object is the dual representation.
* `ComplementaryLemmas.TannakianSubcategory.isTannakianSubcategory_of_closed`: the criterion.
* `ComplementaryLemmas.TannakianSubcategory.isTannakianSubcategory_forall`: intersections.
-/

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

universe u v

noncomputable section

namespace ComplementaryLemmas.TannakianSubcategory

variable {k : Type u} [Field k]

theorem evaluation_apply (V : FGModuleCat k) (φ : Module.Dual k V) (x : V) :
    (ε_ V Vᘁ).hom.hom (φ ⊗ₜ[k] x) = φ x :=
  FGModuleCat.FGModuleCatEvaluation_apply k V φ x

theorem comp_apply {U V W : FGModuleCat k} (f : U ⟶ V) (g : V ⟶ W) (x : U) :
    (f ≫ g).hom.hom x = g.hom.hom (f.hom.hom x) := rfl

/-- The adjoint of a linear map is the precomposition with it. -/
theorem rightAdjointMate_hom {V W : FGModuleCat k} (f : V ⟶ W) :
    (fᘁ : Wᘁ ⟶ Vᘁ).hom.hom = f.hom.hom.dualMap := by
  refine LinearMap.ext fun (φ : Module.Dual k W) ↦ LinearMap.ext fun x ↦ ?_
  have h := congrArg (fun p ↦ p.hom.hom (φ ⊗ₜ[k] x)) (rightAdjointMate_comp_evaluation f)
  simp only [comp_apply] at h
  exact (evaluation_apply V ((fᘁ : Wᘁ ⟶ Vᘁ).hom.hom φ) x).symm.trans
    (h.trans (evaluation_apply W φ _))

variable {G : Type v} [Group G]

theorem of_ρ_hom {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k G V) (g : G) : (Action.ρ (FDRep.of ρ) g).hom.hom = ρ g := rfl

/-- The dual object has the dual vector space. -/
def dualSpaceIso (A : FDRep k G) : (FDRep.of (Representation.dual A.ρ)).V ≅ A.Vᘁ := Iso.refl _

theorem dualSpaceIso_comm (A : FDRep k G) (g : G) :
    Action.ρ (FDRep.of (Representation.dual A.ρ)) g ≫ (dualSpaceIso A).hom =
      (dualSpaceIso A).hom ≫ (Action.ρ A g⁻¹)ᘁ := by
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine InducedCategory.Hom.ext (ModuleCat.hom_ext ?_)
  exact (of_ρ_hom (Representation.dual A.ρ) g).trans (rightAdjointMate_hom (Action.ρ A g⁻¹)).symm

/-- The dual object of a representation is the dual representation. -/
def dualIso (A : FDRep k G) : FDRep.of (Representation.dual A.ρ) ≅ Aᘁ :=
  Action.mkIso (dualSpaceIso A) fun g ↦ (dualSpaceIso_comm A g).trans
    (congrArg ((dualSpaceIso A).hom ≫ ·) (Action.rightDual_ρ A g).symm)

/-- A class of representations that contains the unit and is closed under tensor products, duals,
products, subobjects and quotients is a Tannakian subcategory. -/
theorem isTannakianSubcategory_of_closed {P : ObjectProperty (FDRep k G)} (h1 : P (𝟙_ _))
    (h2 : ∀ A B, P A → P B → P (A ⊗ B))
    (h3 : ∀ A, P A → P (FDRep.of (Representation.dual A.ρ))) (h4 : ∀ A B, P A → P B → P (A ⨯ B))
    (h5 : ∀ {A B : FDRep k G} (i : A ⟶ B), Mono i → P B → P A)
    (h6 : ∀ {A B : FDRep k G} (p : A ⟶ B), Epi p → P A → P B) : P.IsTannakianSubcategory :=
  have hP : P.IsClosedUnderIsomorphisms := ⟨fun e ↦ h5 e.inv inferInstance⟩
  { isClosedUnderIsomorphisms := hP
    isMonoidal := { prop_unit := h1, prop_tensor := h2 }
    isClosedUnderSubobjects := ⟨fun f hf ↦ h5 f hf⟩
    isClosedUnderQuotients := ⟨fun f hf ↦ h6 f hf⟩
    dual_mem := fun A hA ↦ h5 (dualIso A).inv inferInstance (h3 A hA)
    isClosedUnderBinaryProducts := ObjectProperty.IsClosedUnderLimitsOfShape.mk' <| by
      rintro _ ⟨F, hF⟩
      exact h5 (HasLimit.isoOfNatIso (diagramIsoPair F)).hom inferInstance (h4 _ _ (hF _) (hF _)) }

/-- An intersection of Tannakian subcategories is a Tannakian subcategory. -/
theorem isTannakianSubcategory_forall {S : ObjectProperty (FDRep k G) → Prop}
    (hS : ∀ P, S P → P.IsTannakianSubcategory) :
    ObjectProperty.IsTannakianSubcategory fun A : FDRep k G ↦ ∀ P, S P → P A where
  isClosedUnderIsomorphisms := ⟨fun e h P hP ↦
    have := (hS P hP).isClosedUnderIsomorphisms
    P.prop_of_iso e (h P hP)⟩
  isMonoidal :=
    { prop_unit := fun P hP ↦
        have := (hS P hP).isMonoidal
        P.prop_unit
      prop_tensor := fun A B hA hB P hP ↦
        have := (hS P hP).isMonoidal
        P.prop_tensor (hA P hP) (hB P hP) }
  isClosedUnderSubobjects := ⟨fun f _ h P hP ↦
    have := (hS P hP).isClosedUnderSubobjects
    P.prop_of_mono f (h P hP)⟩
  isClosedUnderQuotients := ⟨fun f _ h P hP ↦
    have := (hS P hP).isClosedUnderQuotients
    P.prop_of_epi f (h P hP)⟩
  dual_mem A h P hP := (hS P hP).dual_mem A (h P hP)
  isClosedUnderBinaryProducts := ⟨fun A hA P hP ↦ by
    obtain ⟨h⟩ := hA
    have := (hS P hP).isClosedUnderBinaryProducts
    exact P.limitsOfShape_le (Discrete WalkingPair) A ⟨h.ofLE fun W hW ↦ hW P hP⟩⟩

end ComplementaryLemmas.TannakianSubcategory
