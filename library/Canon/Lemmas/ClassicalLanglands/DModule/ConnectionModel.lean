/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.AffineModule
import Canon.Lemmas.ClassicalLanglands.DModule.Connection
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Canon.Lemmas.ClassicalLanglands.LocalFrame.AffineSubscheme
import Canon.Lemmas.ClassicalLanglands.LocalFrame.OperatorEquiv

/-!
# Connections on closed subschemes of affine opens

A module over the differential operators of a smooth algebra `Γ(U) ⧸ J` with coordinates that is
free of finite rank over `Γ(U) ⧸ J` is the module of global sections of an integrable connection
on the closed subscheme of `U`, simple if the module is.

## Main results

* `ClassicalLanglands.isSimpleDModule_of_isSimpleModule_top`
* `ClassicalLanglands.quotientOperatorsEquiv`
* `ClassicalLanglands.exists_isIntegrableConnection_quotientScheme`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k]

/-- On an affine scheme a quasi-coherent D-module with simple global sections is simple. -/
theorem isSimpleDModule_of_isSimpleModule_top {Z : Over (Spec (CommRingCat.of k))}
    (hT : IsAffineOpen (⊤ : Z.left.Opens))
    {L : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hL : isQuasicoherentDModule Z L)
    [IsSimpleModule (differentialOperatorsOn Z ⊤) (dSections L ⊤)] : IsSimpleDModule L := by
  have hcov : ⨆ _ : Unit, (⊤ : Z.left.Opens) = ⊤ := iSup_const
  refine ⟨hL, ⟨fun {K} f hf => ?_⟩⟩
  have : Mono f.hom := (isQuasicoherentDModule Z).ι.map_mono f
  let φ := dSectionsMap f.hom ⊤
  constructor
  · intro _ h0
    subst h0
    obtain ⟨a, b, hab⟩ :=
      (IsSimpleModule.nontrivial (differentialOperatorsOn Z ⊤) (dSections L ⊤)).exists_pair_ne
    refine hab ?_
    have hzero : 𝟙 (⟨L, hL⟩ : DModule Z) = 0 := by
      rw [← IsIso.inv_hom_id (0 : K ⟶ _), comp_zero]
    exact congr(($hzero).hom.val.app (op ⊤) a).trans
      congr(($hzero).hom.val.app (op ⊤) b).symm
  · intro hne
    rcases eq_bot_or_eq_top (LinearMap.range φ) with h | h
    · refine absurd ?_ hne
      have : Subsingleton (dSections K.obj ⊤) := subsingleton_of_forall_eq 0 fun x =>
        app_injective_of_mono f.hom ⊤ (((LinearMap.range_eq_bot.1 h).symm ▸
          rfl : φ x = 0).trans (map_zero φ).symm)
      exact ObjectProperty.hom_ext _ ((isZero_of_subsingleton_dSections K.property
        (fun _ : Unit => (⊤ : Z.left.Opens)) (fun _ => hT) hcov fun _ => this).eq_of_src _ _)
    · have hsurj : Function.Surjective φ := LinearMap.range_eq_top.1 h
      have : Epi f.hom := by
        refine Preadditive.epi_of_isZero_cokernel _ (isZero_of_subsingleton_dSections
          (isQuasicoherentDModule_cokernel f.hom K.property hL)
          (fun _ : Unit => (⊤ : Z.left.Opens)) (fun _ => hT) hcov fun _ => ?_)
        refine subsingleton_of_forall_eq 0 fun y => ?_
        obtain ⟨x, rfl⟩ := app_surjective_of_epi hT (cokernel.π f.hom) hL
          (isQuasicoherentDModule_cokernel f.hom K.property hL) y
        obtain ⟨z, rfl⟩ := hsurj x
        exact congr(($(cokernel.condition f.hom)).val.app (op ⊤) z)
      have : IsIso ((isQuasicoherentDModule Z).ι.map f) := isIso_of_mono_of_epi f.hom
      exact isIso_of_reflects_iso f (isQuasicoherentDModule Z).ι

variable [CharZero k] (X : Over (Spec (CommRingCat.of k))) {U : X.left.Opens}
  (J : Ideal Γ(X.left, U)) {r : ℕ}
  (c : CoordinateSystem k (Γ(X.left, U) ⧸ J) (Fin r))

/-- The operators of the functions on the closed subscheme of `U` are its global differential
operators. -/
def quotientOperatorsEquiv :
    differentialOperators k (Γ(X.left, U) ⧸ J) ≃ₐ[k]
      differentialOperatorsOn (quotientScheme X J) ⊤ :=
  (differentialOperatorsEquiv (quotientSectionsEquiv X J)).trans
    (AlgEquiv.ofBijective (evalOperators (quotientScheme X J)
      (isAffineOpen_top_quotientScheme X J).isCompact)
      (evalOperators_bijective (quotientScheme X J) (isAffineOpen_top_quotientScheme X J)
        (CoordinateSystem.nonempty_of_algEquiv (quotientSectionsEquiv X J) c).some)).symm

theorem quotientOperatorsEquiv_coeff (a : Γ(X.left, U) ⧸ J) :
    quotientOperatorsEquiv X J c (c.differentialFrame.coeff a) =
      mulOn (quotientScheme X J) ⊤ (quotientSectionsEquiv X J a) := by
  refine evalOperators_injective _ (isAffineOpen_top_quotientScheme X J) ?_
  refine ((AlgEquiv.ofBijective (evalOperators (quotientScheme X J)
    (isAffineOpen_top_quotientScheme X J).isCompact) (evalOperators_bijective _
      (isAffineOpen_top_quotientScheme X J) (CoordinateSystem.nonempty_of_algEquiv
        (quotientSectionsEquiv X J) c).some)).apply_symm_apply _).trans ?_
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  change quotientSectionsEquiv X J (a * (quotientSectionsEquiv X J).symm x) =
    restrictSections _ le_rfl (quotientSectionsEquiv X J a) * x
  rw [map_mul, AlgEquiv.apply_symm_apply, restrictSections_self]

/-- The global operators of a smooth closed subscheme of `U` with coordinates form a Noetherian
ring. -/
theorem isNoetherianRing_differentialOperatorsOn_quotientScheme
    (hJ : Algebra.Smooth k (Γ(X.left, U) ⧸ J))
    (c : CoordinateSystem k (Γ(X.left, U) ⧸ J) (Fin r)) :
    IsNoetherianRing (differentialOperatorsOn (quotientScheme X J) ⊤) :=
  have := smooth_quotientScheme X J hJ
  have : IsNoetherianRing Γ((quotientScheme X J).left, ⊤) :=
    isNoetherianRing_sections (isAffineOpen_top_quotientScheme X J)
  (differentialFrameOn _ (isAffineOpen_top_quotientScheme X J)
    (CoordinateSystem.nonempty_of_algEquiv (quotientSectionsEquiv X J) c).some
      ).isNoetherian_of_finite (differentialOperatorsOn (quotientScheme X J) ⊤)

omit [CharZero k] in
/-- A module finite over the functions is finite over the operators. -/
theorem finite_of_finite_coeff {R D : Type u} [CommRing R] [Ring D] {n : ℕ}
    (Φ : DifferentialFrame R D n) (N : Type u) [AddCommGroup N] [Module D N]
    (hfin : letI := Module.compHom N Φ.coeff
      Module.Finite R N) : Module.Finite D N := by
  let := Module.compHom N Φ.coeff
  obtain ⟨s, hs⟩ := hfin.fg_top
  refine ⟨⟨s, eq_top_iff.2 fun x hx' => ?_⟩⟩
  clear hx'
  have hx : x ∈ Submodule.span R (s : Set N) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul a z _ hz => exact Submodule.smul_mem _ (Φ.coeff a) hz

/-- A module free of finite rank over the functions whose sections are those of a quasi-coherent
D-module on the closed subscheme makes it a connection. -/
theorem isIntegrableConnection_of_sections {N : Type u} [AddCommGroup N]
    [Module (differentialOperators k (Γ(X.left, U) ⧸ J)) N]
    (hfin : letI := Module.compHom N c.differentialFrame.coeff
      Module.Finite (Γ(X.left, U) ⧸ J) N)
    (hfree : letI := Module.compHom N c.differentialFrame.coeff
      Module.Free (Γ(X.left, U) ⧸ J) N)
    {L : SheafOfModules.{u} (differentialOperatorSheaf (quotientScheme X J))}
    (hL : isQuasicoherentDModule (quotientScheme X J) L) (η : N ≃+ dSections L ⊤)
    (hη : ∀ (P : differentialOperators k (Γ(X.left, U) ⧸ J)) (x : N),
      η (P • x) = quotientOperatorsEquiv X J c P • η x) : IsIntegrableConnection L := by
  have : ((forgetAction (quotientScheme X J)).obj L).IsQuasicoherent := hL
  let := Module.compHom N c.differentialFrame.coeff
  let e := (quotientSectionsEquiv X J).toRingEquiv
  have : RingHomInvPair (e : (Γ(X.left, U) ⧸ J) →+* Γ((quotientScheme X J).left, ⊤))
      (e.symm : Γ((quotientScheme X J).left, ⊤) →+* Γ(X.left, U) ⧸ J) :=
    RingHomInvPair.of_ringEquiv e
  have : RingHomInvPair (e.symm : Γ((quotientScheme X J).left, ⊤) →+* Γ(X.left, U) ⧸ J)
      (e : (Γ(X.left, U) ⧸ J) →+* Γ((quotientScheme X J).left, ⊤)) :=
    RingHomInvPair.of_ringEquiv e.symm
  let he : N ≃ₛₗ[(e : (Γ(X.left, U) ⧸ J) →+* Γ((quotientScheme X J).left, ⊤))]
      Γ((forgetAction (quotientScheme X J)).obj L, ⊤) :=
    { η with
      map_smul' := fun a x => (hη _ x).trans
        (congrArg (· • η x) (quotientOperatorsEquiv_coeff X J c a)) }
  refine Scheme.Modules.isVectorBundle_of_projective fun x =>
    ⟨⊤, trivial, isAffineOpen_top_quotientScheme X J, ?_, ?_⟩
  · exact Module.Finite.of_surjective he.toLinearMap he.surjective
  · have := (Module.Free.iff_of_equiv he).1 hfree
    infer_instance

/-- A finite module over a ring isomorphic to the Noetherian ring of global operators of an affine
scheme is the module of global sections of a coherent D-module. -/
theorem exists_isCoherentDModule_addEquiv {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    (hT : IsAffineOpen (⊤ : Z.left.Opens)) [IsNoetherianRing (differentialOperatorsOn Z ⊤)]
    {D : Type u} [Ring D] (σ : D ≃+* differentialOperatorsOn Z ⊤) (N : Type u) [AddCommGroup N]
    [Module D N] [Module.Finite D N] :
    ∃ L : SheafOfModules.{u} (differentialOperatorSheaf Z), IsCoherentDModule L ∧
      ∃ η : N ≃+ dSections L ⊤, ∀ (P : D) (x : N), η (P • x) = σ P • η x := by
  let : Module (differentialOperatorsOn Z ⊤) N := Module.compHom N σ.symm.toRingHom
  have hsmul (P : D) (x : N) : σ P • x = P • x := congrArg (· • x) (σ.symm_apply_apply P)
  have : Module.Finite (differentialOperatorsOn Z ⊤) N := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := D) (M := N)
    refine ⟨⟨s, eq_top_iff.2 fun x hx' => ?_⟩⟩
    clear hx'
    have hx : x ∈ Submodule.span D (s : Set N) := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span hz
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul P z _ hz => exact hsmul P z ▸ Submodule.smul_mem _ _ hz
  have := Module.finitePresentation_of_finite (differentialOperatorsOn Z ⊤) N
  obtain ⟨L, hL, ⟨η⟩⟩ := exists_isCoherentDModule_linearEquiv hT N
  exact ⟨L, hL, η.toAddEquiv,
    fun P x => (congrArg η (hsmul P x).symm).trans (η.map_smul (σ P) x)⟩

omit [CharZero k] in
/-- A semilinear bijection transports simplicity. -/
theorem isSimpleModule_of_addEquiv {D E N N' : Type u} [Ring D] [Ring E] [AddCommGroup N]
    [AddCommGroup N'] [Module D N] [Module E N'] (σ : D ≃+* E) (η : N ≃+ N')
    (hη : ∀ (P : D) (x : N), η (P • x) = σ P • η x) [IsSimpleModule D N] :
    IsSimpleModule E N' :=
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  (LinearMap.isSimpleModule_iff_of_bijective
    ({ η.toAddMonoidHom with map_smul' := hη } : N →ₛₗ[σ.toRingHom] N')
      η.bijective).1 ‹_›

/-- **A connection with given global sections.** A module over the operators of `Γ(U) ⧸ J` free
of finite rank over it is the module of global sections of an integrable connection on the closed
subscheme of `U`, simple if the module is. -/
theorem exists_isIntegrableConnection_quotientScheme (hJ : Algebra.Smooth k (Γ(X.left, U) ⧸ J))
    (c : CoordinateSystem k (Γ(X.left, U) ⧸ J) (Fin r))
    (N : Type u) [AddCommGroup N] [Module (differentialOperators k (Γ(X.left, U) ⧸ J)) N]
    (hfin : letI := Module.compHom N c.differentialFrame.coeff
      Module.Finite (Γ(X.left, U) ⧸ J) N)
    (hfree : letI := Module.compHom N c.differentialFrame.coeff
      Module.Free (Γ(X.left, U) ⧸ J) N) :
    ∃ L : SheafOfModules.{u} (differentialOperatorSheaf (quotientScheme X J)),
      IsIntegrableConnection L ∧
        (IsSimpleModule (differentialOperators k (Γ(X.left, U) ⧸ J)) N → IsSimpleDModule L) ∧
        ∃ η : N ≃+ dSections L ⊤, ∀ (P : differentialOperators k (Γ(X.left, U) ⧸ J))
          (x : N), η (P • x) = quotientOperatorsEquiv X J c P • η x := by
  have hsm := smooth_quotientScheme X J hJ
  have hT := isAffineOpen_top_quotientScheme X J
  have := isNoetherianRing_differentialOperatorsOn_quotientScheme X J hJ c
  have : Module.Finite (differentialOperators k (Γ(X.left, U) ⧸ J)) N :=
    finite_of_finite_coeff c.differentialFrame N hfin
  obtain ⟨L, hL, η, hη⟩ := exists_isCoherentDModule_addEquiv hT
    (D := differentialOperators k (Γ(X.left, U) ⧸ J))
    (quotientOperatorsEquiv X J c).toRingEquiv N
  refine ⟨L, isIntegrableConnection_of_sections X J c hfin hfree hL.1 η hη, fun hs => ?_, η,
    hη⟩
  have := isSimpleModule_of_addEquiv (D := differentialOperators k (Γ(X.left, U) ⧸ J))
    (E := differentialOperatorsOn (quotientScheme X J) ⊤)
    (quotientOperatorsEquiv X J c).toRingEquiv η hη
  exact isSimpleDModule_of_isSimpleModule_top hT hL.1

end ClassicalLanglands
