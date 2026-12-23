/-
An admissible TQFT from a kernel on fillings of decorated surfaces.
-/
import Canon.DGGPR.CobordismFunctor
import Canon.Lemmas.DGGPR.Universal.Category
import Canon.DGGPR.Proofs.Universal.Theory
import Canon.Lemmas.CategoryTheory.FillingKernel

/-!
# An admissible TQFT from a kernel on fillings

A kernel on the combinations of admissible fillings, stable under composition, whose kernel at
the empty surface is that of a multiplicative closed value and whose products are bijective on
finite-dimensional quotients, gives a symmetric monoidal functor on admissible decorated
cobordisms.  Its spaces are the quotients and are spanned by the fillings.

## Main results

* `DGGPR.StateSpace.exists_isAdmissibleTQFT_of_kernel`.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

universe w v u

namespace DGGPR.StateSpace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [Field k]
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k} {L : CobordismLaws C}

/-- **The theory of a kernel on fillings.** It comes with the identifications of its spaces with
the quotients, which carry the classes of composites to the images of cobordisms. -/
theorem exists_isAdmissibleTQFT_of_kernel
    (hcongr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' → Z X = Z X')
    (hone : ∀ I : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, I.IsAdmissible →
        I.IsMappingCylinder (SurfaceIso.refl DecoratedSurface.empty).toDiffeomorph → Z I = 1)
    (K : FillingKernel (Cob L) k)
    (hunit : K.carrier (𝟙_ (Cob L)) =
      LinearMap.ker (Finsupp.linearCombination k (Universal.value hcongr)))
    (hfin : ∀ S : Cob L, Module.Finite k (K.Space S))
    (hjoin : ∀ S T : Cob L, Function.Bijective
      (TensorProduct.lift (FillingKernel.join (K := K) (X := S) (Y := T)))) :
    ∃ (obj : DecoratedSurface C → FGModuleCat.{w} k)
      (map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
        M.IsAdmissible → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
      (u : 𝟙_ (FGModuleCat.{w} k) ≅ obj DecoratedSurface.empty)
      (e : ∀ S : DecoratedSurface C, K.Space (⟨S⟩ : Cob L) ≃ₗ[k] obj S),
      IsAdmissibleTQFT obj map μ u ∧
        (∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (h : M.IsAdmissible)
          (x : K.Space (⟨S⟩ : Cob L)),
          map M h (e S x) = e T (FillingKernel.map (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M h) x)) ∧
        (∀ S (f : obj S ⟶ obj DecoratedSurface.empty),
          (∀ (M : DecoratedCobordism DecoratedSurface.empty S) (h : M.IsAdmissible),
            map M h ≫ f = 0) → f = 0) ∧
        ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
          DecoratedSurface.empty) (hX : X.IsAdmissible),
          map X hX = Z X • 𝟙 (obj DecoratedSurface.empty) := by
  have hτ1 : Universal.value hcongr (𝟙 (𝟙_ (Cob L))) = 1 :=
    hone _ (Cob.cylinder L _).2 (Cob.isMappingCylinder_cylinder _)
  let G := FillingKernel.coreMonoidal hfin hunit hτ1 hjoin
  refine ⟨fun S => (FillingKernel.functor hfin).obj ⟨S⟩,
    fun M h => (FillingKernel.functor hfin).map (Cob.homMk M h),
    fun S T => G.μIso ⟨S⟩ ⟨T⟩, G.εIso, fun S => FillingKernel.coordinates hfin ⟨S⟩, ?_, ?_, ?_, ?_⟩
  rotate_left
  · exact fun {S T} M h x => congrArg (fun y => FillingKernel.coordinates hfin ⟨T⟩
      (FillingKernel.map _ y)) ((FillingKernel.coordinates hfin ⟨S⟩).symm_apply_apply x)
  · intro S f hf
    refine FGModuleCat.hom_ext (LinearMap.ext_on
      (FillingKernel.functor_span hfin hunit hτ1 (⟨S⟩ : Cob L)) ?_)
    rintro _ ⟨g, rfl⟩
    obtain ⟨m, rfl⟩ := Quotient.exists_rep g
    have h0 := congrArg (fun q => q.hom.hom (G.εIso.hom.hom.hom (1 : k))) (hf m.1 m.2)
    exact h0
  · intro X hX
    have h := FillingKernel.functor_value hfin hunit hτ1 (Cob.homMk (S := 𝟙_ (Cob L))
      (T := 𝟙_ (Cob L)) X hX)
    rw [← Iso.eq_inv_comp, Iso.comp_inv_eq] at h
    refine h.trans ?_
    simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Iso.inv_hom_id]
    rfl
  constructor
  case map_congr =>
    exact fun M M' h h' e => congrArg _ (Cob.homMk_congr h h' e)
  case map_id =>
    exact fun S I h hI => (congrArg _ (Cob.ofIso_eq_homMk (L := L) (S := ⟨S⟩) (T := ⟨S⟩)
      (SurfaceIso.refl S) h hI).symm).trans ((FillingKernel.functor hfin).map_id _)
  case map_comp =>
    exact fun M₁ M₂ X h₁ h₂ h hg => (congrArg _ (Cob.homMk_comp h₁ h₂ h hg).symm).trans
      ((FillingKernel.functor hfin).map_comp _ _)
  case μ_natural =>
    intro S T S' T' M M' X hM hM' hX hU
    show ((FillingKernel.functor hfin).map _ ⊗ₘ (FillingKernel.functor hfin).map _) ≫ _ = _
    rw [MonoidalCategory.tensorHom_def, Category.assoc, G.μIso_hom_natural_right,
      G.μIso_hom_natural_left_assoc, ← Functor.map_comp, ← MonoidalCategory.tensorHom_def]
    exact congrArg (fun e => _ ≫ (FillingKernel.functor hfin).map e)
      (Cob.homMk_tensor (L := L) hM hM' hX hU)
  case associativity =>
    intro S T U A h hA
    refine Eq.trans ?_ (G.associativity ⟨S⟩ ⟨T⟩ ⟨U⟩)
    exact congrArg (fun e => _ ≫ _ ≫ (FillingKernel.functor hfin).map e) (Cob.ofIso_eq_homMk
      (L := L) (S := ⟨(S.sum T).sum U⟩) (T := ⟨S.sum (T.sum U)⟩)
      (SurfaceIso.sumAssoc S T U) h hA).symm
  case left_unitality =>
    intro S A h hA
    refine (G.left_unitality ⟨S⟩).trans ?_
    exact congrArg (fun e => _ ≫ _ ≫ (FillingKernel.functor hfin).map e) (Cob.ofIso_eq_homMk
      (L := L) (S := ⟨DecoratedSurface.empty.sum S⟩) (T := ⟨S⟩) (SurfaceIso.emptySum S) h hA)
  case right_unitality =>
    intro S A h hA
    refine (G.right_unitality ⟨S⟩).trans ?_
    exact congrArg (fun e => _ ≫ _ ≫ (FillingKernel.functor hfin).map e) (Cob.ofIso_eq_homMk
      (L := L) (S := ⟨S.sum DecoratedSurface.empty⟩) (T := ⟨S⟩) (SurfaceIso.sumEmpty S) h hA)
  case braided =>
    intro S T A h hA
    refine Eq.trans ?_ (FillingKernel.functor_braided hfin hjoin ⟨S⟩ ⟨T⟩)
    exact congrArg (fun e => _ ≫ (FillingKernel.functor hfin).map e) (Cob.ofIso_eq_homMk (L := L)
      (S := ⟨S.sum T⟩) (T := ⟨T.sum S⟩) (SurfaceIso.sumComm S T) h hA).symm

end DGGPR.StateSpace

end
