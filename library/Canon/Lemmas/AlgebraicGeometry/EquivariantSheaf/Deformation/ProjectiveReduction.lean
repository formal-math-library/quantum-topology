/-
Reductions of free covers are projective.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.FlatCover

/-!
# Reductions of free covers are projective

Over a field free covers are projective, as surjections of vector spaces split.  Reduction of a
principal thickening then gives projective modules from them, as a map out of a reduction is one
into a direct image and direct images keep epimorphisms.

## Main results

* `CategoryTheory.Linear.RightModule.projective_freeCover`
* `IsPrincipalThickening.projective_redFunctor_freeCover`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule TensorProduct

noncomputable section

namespace CategoryTheory.Linear.RightModule

universe v

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]

/-- **Free covers are projective over a field.** -/
theorem projective_freeCover (M : RightModule k C) : Projective ((freeCover k C).obj M) where
  factors {E F} g e he := by
    classical
    have hsurj (A : C) : Function.Surjective (e.hom.app A) := by
      have h : Epi ((IsLinearCopresheaf k C).ι.map e) := inferInstance
      exact (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app _).1 h A)
    have hsplit (A : C) : ∃ s : F.obj.obj A →ₗ[k] E.obj.obj A,
        (e.hom.app A).hom.comp s = LinearMap.id :=
      (e.hom.app A).hom.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (hsurj A))
    choose s hs using hsplit
    let t (A : C) : M.obj.obj A →ₗ[k] E.obj.obj A := s A ∘ₗ (g.hom.app A).hom ∘ₗ
      (incl (corep k) M A A) ∘ₗ (TensorProduct.mk k (M.obj.obj A) (A ⟶ A)).flip (𝟙 A)
    let φ : (freeCover k C).obj M ⟶ E := ObjectProperty.homMk
      { app := fun B => ModuleCat.ofHom
          (DirectSum.toModule k C _ fun A => actLin E A B ∘ₗ (t A).rTensor (A ⟶ B))
        naturality := fun B B' f => ModuleCat.hom_ext <| by
          refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x h => ?_
          show DirectSum.toModule k C _ (fun A => actLin E A B' ∘ₗ (t A).rTensor (A ⟶ B'))
              (((freeCover k C).obj M).obj.map f (incl (corep k) M A B (x ⊗ₜ h))) =
            E.obj.map f (DirectSum.toModule k C _ (fun A => actLin E A B ∘ₗ (t A).rTensor (A ⟶ B))
              (incl (corep k) M A B (x ⊗ₜ h)))
          erw [familySum_map_incl]
          unfold incl
          erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
          exact ConcreteCategory.congr_hom (E.obj.map_comp h f) (t A x) }
    refine ⟨φ, familySum_hom_ext fun A B x h => ?_⟩
    have h1 : φ.hom.app B (incl (corep k) M A B (x ⊗ₜ h)) = E.obj.map h (t A x) := by
      show DirectSum.toModule k C _ (fun A => actLin E A B ∘ₗ (t A).rTensor (A ⟶ B)) _ = _
      unfold incl
      erw [DirectSum.toModule_lof]
      rfl
    have h2 : e.hom.app A (t A x) = g.hom.app A (incl (corep k) M A A (x ⊗ₜ 𝟙 A)) :=
      LinearMap.congr_fun (hs A) _
    refine (congrArg (e.hom.app B) h1).trans ?_
    refine (ConcreteCategory.congr_hom (e.hom.naturality h) (t A x)).trans ?_
    refine (congrArg (F.obj.map h) h2).trans ?_
    refine (ConcreteCategory.congr_hom (g.hom.naturality h) _).symm.trans ?_
    refine congrArg (g.hom.app B) ((familySum_map_incl (corep k) M A h x (𝟙 A)).trans ?_)
    exact congrArg (fun u => incl (corep k) M A B (x ⊗ₜ u)) (Category.id_comp h)

end CategoryTheory.Linear.RightModule

namespace AlgebraicGeometry.GradedRingDiagram.IsPrincipalThickening

variable {P : Type} [Preorder P] {W A : GradedRingDiagram P}
  {app : ∀ U, W.ring U →ₐ[ℂ] A.ring U} {η : ∀ U, W.ring U} {m : ℤ}
  (hη : IsPrincipalThickening app η m)

include hη

/-- **Reductions of free covers are projective.** -/
theorem projective_redFunctor_freeCover (M : W.Modules) :
    Projective (hη.redFunctor.obj ((freeCover ℂ W.Site).obj M)) where
  factors {E F} g e he := by
    have := projective_freeCover (k := ℂ) M
    have : hη.comorphism.directImage.Full := hη.full_directImage
    have : hη.comorphism.directImage.Faithful := hη.faithful_directImage
    have : Epi (hη.comorphism.directImage.map e) := inferInstance
    have : Epi (hη.redUnit.app ((freeCover ℂ W.Site).obj M)) := hη.epi_redUnit _
    obtain ⟨φ, hφ⟩ := Projective.factors
      (hη.redUnit.app ((freeCover ℂ W.Site).obj M) ≫ hη.comorphism.directImage.map g)
      (hη.comorphism.directImage.map e)
    obtain ⟨f, hf⟩ := hη.moduleThickening.exists_red_desc (X := (freeCover ℂ W.Site).obj M) φ
    refine ⟨f, hη.comorphism.directImage.map_injective
      ((cancel_epi (hη.redUnit.app ((freeCover ℂ W.Site).obj M))).1 ?_)⟩
    refine (congrArg (_ ≫ ·) (hη.comorphism.directImage.map_comp f e)).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hf)).trans hφ

end AlgebraicGeometry.GradedRingDiagram.IsPrincipalThickening

end
