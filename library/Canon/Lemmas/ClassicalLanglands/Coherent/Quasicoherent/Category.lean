import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-!
# The abelian category of quasi-coherent modules and its sections over affine opens

Quasi-coherent modules form an abelian subcategory of all modules. Sections over an affine open
are an exact functor on it, and a short complex is exact if and only if its sections are exact on
affine opens small with respect to a given open cover.

## Main results

* `Scheme.Modules.exact_affineSections`, `Scheme.Modules.exact_of_exact_affineSections`
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The property of being quasi-coherent. -/
abbrev qcProp (X : Scheme.{u}) : ObjectProperty X.Modules :=
  SheafOfModules.isQuasicoherent.{u} X.ringCatSheaf

instance (M : (qcProp X).FullSubcategory) : M.obj.IsQuasicoherent := M.property

instance : (qcProp X).IsClosedUnderIsomorphisms where
  of_iso e h := (SheafOfModules.isQuasicoherent.{u} X.ringCatSheaf).prop_of_iso e h

instance : (qcProp X).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, h₁, h₂⟩
    have := h₁
    have := h₂
    exact (qcProp X).prop_of_iso ((kernelIsKernel f).conePointUniqueUpToIso hk)
      (isQuasicoherent_kernel f)

instance : (qcProp X).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, h₁, h₂⟩
    have := h₁
    have := h₂
    exact (qcProp X).prop_of_iso ((cokernelIsCokernel f).coconePointUniqueUpToIso hk)
      (isQuasicoherent_cokernel f)

instance : (qcProp X).IsClosedUnderFiniteProducts :=
  .of_isClosedUnderLimitsOfShape fun J _ ↦ ⟨fun M ⟨p⟩ ↦ by
    have (j : J) : (p.diag.obj ⟨j⟩).IsQuasicoherent := p.prop_diag_obj ⟨j⟩
    exact (qcProp X).prop_of_iso
      (HasLimit.isoOfNatIso Discrete.natIsoFunctor.symm ≪≫
        (limit.isLimit p.diag).conePointUniqueUpToIso p.isLimit)
      (isQuasicoherent_pi fun j : J ↦ p.diag.obj ⟨j⟩)⟩

instance : (qcProp X).ContainsZero where
  exists_zero := ⟨∏ᶜ fun i : PEmpty.{u + 1} ↦ i.elim,
    (IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun i ↦ i.elim),
    have : ∀ i : PEmpty.{u + 1}, (PEmpty.elim i : X.Modules).IsQuasicoherent := fun i ↦ i.elim
    isQuasicoherent_pi _⟩

instance : PreservesFiniteLimits (qcProp X).ι := by
  have := (qcProp X).preservesKernels_ι
  exact Functor.preservesFiniteLimits_of_preservesKernels _

instance : PreservesFiniteColimits (qcProp X).ι := by
  have := (qcProp X).preservesCokernels_ι
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

/-- Sections over `W`, on quasi-coherent modules. -/
abbrev affineSections (W : X.Opens) : (qcProp X).FullSubcategory ⥤ Ab :=
  (qcProp X).ι ⋙ openSectionsFunctor W

/-- Sections over an affine open are exact on quasi-coherent modules. -/
theorem exact_affineSections {W : X.Opens} (hW : IsAffineOpen W)
    {S : ShortComplex (qcProp X).FullSubcategory} (hS : S.Exact) :
    (S.map (affineSections W)).Exact := by
  let T := S.map (qcProp X).ι
  have : T.X₁.IsQuasicoherent := S.X₁.property
  have : T.X₂.IsQuasicoherent := S.X₂.property
  have : T.X₃.IsQuasicoherent := S.X₃.property
  exact (ShortComplex.ab_exact_iff _).mpr fun x hx ↦
    exists_app_eq_of_exact_of_isAffineOpen hW (S := T) (hS.map (qcProp X).ι) x hx

/-- Exactness of quasi-coherent modules may be checked on sections over affine opens contained in
members of an open cover. -/
theorem exact_of_exact_affineSections {ι : Type*} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    {S : ShortComplex (qcProp X).FullSubcategory}
    (h : ∀ W, IsAffineOpen W → (∃ i, W ≤ U i) → (S.map (affineSections W)).Exact) : S.Exact := by
  rw [← ShortComplex.exact_map_iff_of_faithful S (qcProp X).ι, ShortComplex.exact_iff_epi_kernel_lift]
  refine Preadditive.epi_of_cancel_zero _ fun {P} ψ hψ ↦ hom_ext _ _ fun V ↦ ?_
  ext s
  let T := S.map (qcProp X).ι
  let F : TopCat.Sheaf Ab X := ⟨_, P.isSheaf⟩
  choose W hW hW₁ using fun x : V ↦ show ∃ W : X.Opens,
      IsAffineOpen W ∧ x.1 ∈ W ∧ W ≤ V ∧ ∃ i, W ≤ U i by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.ge (Opens.mem_top x.1))
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x.1 ∈ ((V ⊓ U i : X.Opens) : Set X) from ⟨x.2, hi⟩) (V ⊓ U i).isOpen
    exact ⟨W, hW, hxW, fun a ha ↦ (hle ha).1, i, fun a ha ↦ (hle ha).2⟩
  refine F.eq_of_locally_eq' W V (fun x ↦ homOfLE (hW₁ x).2.1)
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, (hW₁ ⟨x, hx⟩).1⟩) _ _ fun x ↦ ?_
  let K := kernel T.g
  let i := kernel.ι T.g
  let s' : Γ(K, W x) := K.res (hW₁ x).2.1 s
  have hs : T.g.app _ (i.app _ s') = 0 := congr(($(kernel.condition T.g)).app (W x) s')
  obtain ⟨t, ht⟩ := (ShortComplex.ab_exact_iff _).mp (h _ (hW x) (hW₁ x).2.2) (i.app _ s') hs
  have ht' : (kernel.lift T.g T.f T.zero).app _ t = s' := by
    apply app_injective_of_mono i
    exact (congr(($(kernel.lift_ι T.g T.f T.zero)).app (W x) t)).trans ht
  change P.res (hW₁ x).2.1 (ψ.app V s) = P.res (hW₁ x).2.1 ((0 : _ ⟶ P).app V s)
  rw [res_app, res_app]
  change ψ.app _ s' = (0 : _ ⟶ P).app _ s'
  rw [← ht']
  exact congr(($hψ).app (W x) t)

end AlgebraicGeometry.Scheme.Modules
