import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Quasi-coherent modules with finitely generated sections

On a locally Noetherian scheme the quasi-coherent modules whose sections over each affine open are
finitely generated are closed under kernels, cokernels, images, subobjects cut out by maps, and
finite products. They are the coherent modules of the finiteness theorem for proper morphisms.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Modules.HasFiniteSections`: finitely generated affine sections.
* `AlgebraicGeometry.Scheme.Modules.coherent`: these, with quasi-coherence, as a property.
* `AlgebraicGeometry.Scheme.Modules.coherent_cokernel`, `coherent_kernel`, `coherent_pi`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

/-- A map of modules on the sections over `U`, as a linear map. -/
def Hom.appLinearMap (φ : M ⟶ N) (U : X.Opens) : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) where
  toFun := φ.app U
  map_add' := map_add _
  map_smul' := fun r x => Hom.app_smul φ r x

@[simp]
lemma Hom.appLinearMap_apply (φ : M ⟶ N) (U : X.Opens) (x : Γ(M, U)) :
    φ.appLinearMap U x = φ.app U x :=
  rfl

/-- The sections over every affine open set form a finitely generated module. -/
def HasFiniteSections (M : X.Modules) : Prop :=
  ∀ U : X.Opens, IsAffineOpen U → Module.Finite Γ(X, U) Γ(M, U)

/-- The quasi-coherent modules with finitely generated sections over affine opens. -/
def coherent : ObjectProperty X.Modules := fun M => M.IsQuasicoherent ∧ M.HasFiniteSections

lemma coherent.isQuasicoherent (h : coherent M) : M.IsQuasicoherent := h.1

instance isClosedUnderIsomorphisms_coherent : (coherent (X := X)).IsClosedUnderIsomorphisms where
  of_iso {M N} e h := by
    refine ⟨(SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e h.1, fun U hU => ?_⟩
    have := h.2 U hU
    refine Module.Finite.of_surjective (e.hom.appLinearMap U) fun x => ⟨e.inv.app U x, ?_⟩
    simp only [Hom.appLinearMap_apply, ← ConcreteCategory.comp_apply, ← Hom.comp_app,
      Iso.inv_hom_id, Hom.id_app]
    rfl

lemma isNoetherianRing_sections [IsLocallyNoetherian X] {U : X.Opens} (hU : IsAffineOpen U) :
    IsNoetherianRing Γ(X, U) :=
  IsLocallyNoetherian.component_noetherian ⟨U, hU⟩

/-- A subobject, cut out by a map to a quasi-coherent module, of a coherent module is coherent. -/
theorem coherent_of_exact_of_mono [IsLocallyNoetherian X] {S : ShortComplex X.Modules}
    (hS : S.Exact) [Mono S.f] (h₂ : coherent S.X₂) [S.X₃.IsQuasicoherent] : coherent S.X₁ := by
  have := h₂.1
  refine ⟨isQuasicoherent_of_exact_of_mono hS, fun U hU => ?_⟩
  have := isNoetherianRing_sections hU
  have := h₂.2 U hU
  exact Module.Finite.of_injective (S.f.appLinearMap U) (app_injective_of_mono S.f U)

/-- The kernel of a map from a coherent module is coherent. -/
theorem coherent_kernel [IsLocallyNoetherian X] (φ : M ⟶ N) (hM : coherent M)
    [N.IsQuasicoherent] : coherent (kernel φ) :=
  have : (ShortComplex.mk _ _ (kernel.condition φ)).X₃.IsQuasicoherent := ‹N.IsQuasicoherent›
  coherent_of_exact_of_mono (ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk _ _ (kernel.condition φ)) (kernelIsKernel φ)) hM

/-- A quotient of a coherent module that is quasi-coherent is coherent. -/
theorem coherent_of_epi (φ : M ⟶ N) [Epi φ] (hM : coherent M) [N.IsQuasicoherent] :
    coherent N := by
  have := hM.1
  refine ⟨inferInstance, fun U hU => ?_⟩
  have := hM.2 U hU
  exact Module.Finite.of_surjective (φ.appLinearMap U) (app_surjective_of_epi hU φ)

/-- The cokernel of a map into a coherent module is coherent. -/
theorem coherent_cokernel (φ : M ⟶ N) [M.IsQuasicoherent] (hN : coherent N) :
    coherent (cokernel φ) :=
  have := hN.1
  have := isQuasicoherent_cokernel φ
  coherent_of_epi (cokernel.π φ) hN

/-- The image of a map between coherent modules is coherent. -/
theorem coherent_image [IsLocallyNoetherian X] (φ : M ⟶ N) (hM : coherent M) (hN : coherent N) :
    coherent (Abelian.image φ) :=
  have := hM.1
  have := (coherent_cokernel φ hN).1
  coherent_kernel (cokernel.π φ) hN

/-- Sections of a product are determined by their components. -/
theorem pi_ext {ι : Type u} (P : ι → X.Modules) (U : X.Opens) {x y : Γ(∏ᶜ P, U)}
    (h : ∀ i, (Pi.π P i).app U x = (Pi.π P i).app U y) : x = y := by
  let F := Concrete.productEquiv (fun i ↦ Γ(P i, U))
  let e : Γ(∏ᶜ P, U) ≅ ∏ᶜ fun i ↦ Γ(P i, U) := PreservesProduct.iso (openSectionsFunctor U) P
  have he (z : Γ(∏ᶜ P, U)) (i : ι) : F (e.hom z) i = (Pi.π P i).app U z := by
    simp only [F, Concrete.productEquiv_apply_apply]
    rw [← ConcreteCategory.comp_apply]
    exact congr($(piComparison_comp_π (openSectionsFunctor U) P i) z)
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  apply F.injective
  funext i
  rw [he, he, h]

/-- A finite product of coherent modules is coherent. -/
theorem coherent_pi [IsLocallyNoetherian X] {ι : Type u} [Finite ι] (P : ι → X.Modules)
    (hP : ∀ i, coherent (P i)) : coherent (∏ᶜ P) := by
  have (i : ι) := (hP i).1
  refine ⟨isQuasicoherent_pi P, fun U hU => ?_⟩
  have := isNoetherianRing_sections hU
  have (i : ι) := (hP i).2 U hU
  exact Module.Finite.of_injective (LinearMap.pi fun i => (Pi.π P i).appLinearMap U)
    fun x y h => pi_ext P U fun i => congrFun h i

/-- A module with no nonzero sections over any affine open is zero. -/
theorem isZero_of_forall_affine (h : ∀ U : X.Opens, IsAffineOpen U → ∀ x : Γ(M, U), x = 0) :
    IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine hom_ext _ _ fun V => AddCommGrpCat.ext fun x => ?_
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩
    (fun U : {U : X.affineOpens // (U : X.Opens) ≤ V} => (U.1 : X.Opens)) V
    (fun U => homOfLE U.2) (fun p hp => ?_) _ _ fun U => ?_
  · obtain ⟨U, hU, hpU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hp V.2
    obtain ⟨W, hW, rfl⟩ := hU
    exact Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, hUV⟩, hpU⟩
  · exact (h _ U.1.2 _).trans (h _ U.1.2 _).symm

end AlgebraicGeometry.Scheme.Modules
