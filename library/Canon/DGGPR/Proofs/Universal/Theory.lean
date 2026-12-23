/-
A symmetric monoidal functor on admissible decorated cobordisms from a closed invariant.
-/
import Canon.DGGPR.CobordismFunctor
import Canon.Lemmas.DGGPR.Universal.Category
import Canon.DGGPR.Proofs.Universal.Functor
import Canon.DGGPR.Proofs.Universal.Spanning
import Canon.DGGPR.UniversalConstruction

/-!
# The universal construction of an admissible TQFT

A function on closed admissible decorated cobordisms that is invariant under diffeomorphisms,
multiplicative under gluing and one on the empty identity extends, by the universal construction,
to a symmetric monoidal functor on admissible decorated cobordisms, provided that every surface has
finitely many fillings that span beside every other surface.

## Main definitions

* `DGGPR.Universal.value`: the function on the endomorphisms of the empty surface.

## Main results

* `DGGPR.Universal.exists_isAdmissibleTQFT`: the functor, with the two properties of a universal
  construction.
-/

open CategoryTheory MonoidalCategory Canon.SpinTQFT Canon.SpinTQFT.Space
open scoped TensorProduct

noncomputable section

universe w v u

namespace DGGPR.Universal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [Field k]
  (Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty → k)

variable {Z} {L : CobordismLaws C}

variable (hcongr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
  DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' → Z X = Z X')

/-- The function on the classes of closed admissible decorated cobordisms. -/
def value (f : 𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) : k :=
  Quotient.liftOn f (fun M => Z M.1) fun M N h => hcongr M.1 N.1 M.2 N.2 h

/-- **The universal construction.** A closed invariant for which every surface has finitely many
fillings that span beside every surface extends to a symmetric monoidal functor on admissible decorated cobordisms
with values in finite-dimensional vector spaces. -/
theorem exists_isAdmissibleTQFT (L : CobordismLaws C)
    (hmul : ∀ (M N X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty), M.IsAdmissible → N.IsAdmissible → M.IsGluing N X →
        Z X = Z M * Z N)
    (hone : ∀ I : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, I.IsAdmissible →
        I.IsMappingCylinder (SurfaceIso.refl DecoratedSurface.empty).toDiffeomorph → Z I = 1)
    (hcongr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' → Z X = Z X')
    (hspans : ∀ S : Cob L, ∃ (n : ℕ) (g : Fin n → (𝟙_ (Cob L) ⟶ S)),
      SpansBeside (value hcongr) g) :
    ∃ (obj : DecoratedSurface C → FGModuleCat.{w} k)
      (map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
        M.IsAdmissible → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
      (u : 𝟙_ (FGModuleCat.{w} k) ≅ obj DecoratedSurface.empty),
      IsAdmissibleTQFT obj map μ u ∧ IsUniversalConstruction obj map u ∧
        ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
          DecoratedSurface.empty) (hX : X.IsAdmissible),
          u.hom ≫ map X hX ≫ u.inv = Z X • 𝟙 (𝟙_ (FGModuleCat.{w} k)) := by
  have hτ : ∀ f g : 𝟙_ (Cob L) ⟶ 𝟙_ (Cob L),
      value hcongr (f ≫ g) = value hcongr f * value hcongr g := fun f g => by
    induction f using Quotient.inductionOn with | _ M => ?_
    induction g using Quotient.inductionOn with | _ N => ?_
    exact hmul _ _ _ M.2 N.2 (Cob.isGluing_glue M N)
  have hτ1 : value hcongr (𝟙 (𝟙_ (Cob L))) = 1 :=
    hone _ (Cob.cylinder L _).2 (Cob.isMappingCylinder_cylinder _)
  have hF : ∀ S : Cob L, Module.Finite k (Space (value hcongr) S) := fun S =>
    have ⟨_, _, hg⟩ := hspans S
    finite_of_spansBeside hτ hτ1 hg
  have hS : ∀ S T : Cob L, Function.Surjective
      (TensorProduct.lift (join (τ := value hcongr) (X := S) (Y := T))) := fun S =>
    have ⟨_, _, hg⟩ := hspans S
    surjective_join_of_spansBeside hg
  let G := coreMonoidal hF hτ hτ1 hS
  refine ⟨fun S => (functor hF).obj ⟨S⟩, fun M h => (functor hF).map (Cob.homMk M h),
    fun S T => G.μIso ⟨S⟩ ⟨T⟩, G.εIso, ?_, fun S => ⟨?_, fun x hx => ?_⟩,
    fun X hX => functor_value hF hτ hτ1 _⟩
  rotate_left
  · rw [eq_top_iff, ← functor_span hF hτ hτ1 (⟨S⟩ : Cob L), Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    obtain ⟨m, rfl⟩ := Quotient.exists_rep f
    exact Submodule.subset_span ⟨m.1, m.2, rfl⟩
  · refine functor_separates hF (⟨S⟩ : Cob L) x fun g => ?_
    obtain ⟨m, rfl⟩ := Quotient.exists_rep g
    exact hx m.1 m.2
  constructor
  case map_congr =>
    exact fun M M' h h' e => congrArg _ (Cob.homMk_congr h h' e)
  case map_id =>
    exact fun S I h hI => (congrArg _ (Cob.ofIso_eq_homMk (L := L) (S := ⟨S⟩) (T := ⟨S⟩)
      (SurfaceIso.refl S) h hI).symm).trans ((functor hF).map_id _)
  case map_comp =>
    exact fun M₁ M₂ X h₁ h₂ h hg => (congrArg _ (Cob.homMk_comp h₁ h₂ h hg).symm).trans
      ((functor hF).map_comp _ _)
  case μ_natural =>
    intro S T S' T' M M' X hM hM' hX hU
    show ((functor hF).map _ ⊗ₘ (functor hF).map _) ≫ _ = _
    rw [MonoidalCategory.tensorHom_def, Category.assoc, G.μIso_hom_natural_right, G.μIso_hom_natural_left_assoc,
      ← Functor.map_comp, ← MonoidalCategory.tensorHom_def]
    exact congrArg (fun e => _ ≫ (functor hF).map e) (Cob.homMk_tensor (L := L) hM hM' hX hU)
  case associativity =>
    intro S T U A h hA
    refine Eq.trans ?_ (G.associativity ⟨S⟩ ⟨T⟩ ⟨U⟩)
    exact congrArg (fun e => _ ≫ _ ≫ (functor hF).map e) (Cob.ofIso_eq_homMk (L := L)
      (S := ⟨(S.sum T).sum U⟩) (T := ⟨S.sum (T.sum U)⟩) (SurfaceIso.sumAssoc S T U) h hA).symm
  case left_unitality =>
    intro S A h hA
    refine (G.left_unitality ⟨S⟩).trans ?_
    exact congrArg (fun e => _ ≫ _ ≫ (functor hF).map e) (Cob.ofIso_eq_homMk (L := L)
      (S := ⟨DecoratedSurface.empty.sum S⟩) (T := ⟨S⟩) (SurfaceIso.emptySum S) h hA)
  case right_unitality =>
    intro S A h hA
    refine (G.right_unitality ⟨S⟩).trans ?_
    exact congrArg (fun e => _ ≫ _ ≫ (functor hF).map e) (Cob.ofIso_eq_homMk (L := L)
      (S := ⟨S.sum DecoratedSurface.empty⟩) (T := ⟨S⟩) (SurfaceIso.sumEmpty S) h hA)
  case braided =>
    intro S T A h hA
    refine Eq.trans ?_ (functor_braided hF hτ hS ⟨S⟩ ⟨T⟩)
    exact congrArg (fun e => _ ≫ (functor hF).map e) (Cob.ofIso_eq_homMk (L := L)
      (S := ⟨S.sum T⟩) (T := ⟨T.sum S⟩) (SurfaceIso.sumComm S T) h hA).symm

end DGGPR.Universal

end
