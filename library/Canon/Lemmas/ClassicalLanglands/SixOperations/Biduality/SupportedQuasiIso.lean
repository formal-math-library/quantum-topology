/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomExact
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Locality
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Quasi-isomorphisms over an open

A map of complexes of modules is a quasi-isomorphism on the sections supported in an open `U` when
its maps in homology are invertible on the stalks at the points of `U`. So a map which is one
over every member of a cover is one, and over `U` the complex of homomorphisms out of a complex
acyclic there is acyclic there.

## Main results

* `LanglandsStatement.quasiIso_supported_iff`
* `LanglandsStatement.quasiIso_of_forall_supported`
* `ClassicalLanglands.SheafHomComplex.acyclic_supported_complex`
-/

noncomputable section

universe u v

open CategoryTheory Limits TopologicalSpace Opposite LanglandsStatement SheafOfModules

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

/-- A complex on which the zero map is a quasi-isomorphism is acyclic. -/
theorem acyclic_of_quasiIso_zero (K : HomologicalComplex C c) [QuasiIso (0 : K ⟶ K)] :
    K.Acyclic := fun i => by
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  have h : IsIso (homologyMap (0 : K ⟶ K) i) :=
    (quasiIsoAt_iff_isIso_homologyMap _ i).1 inferInstance
  rw [homologyMap_zero] at h
  exact (cancel_epi (0 : K.homology i ⟶ K.homology i)).1 (by simp)

/-- A map of acyclic complexes is a quasi-isomorphism. -/
theorem quasiIso_of_acyclic {K L : HomologicalComplex C c} (f : K ⟶ L) (hK : K.Acyclic)
    (hL : L.Acyclic) : QuasiIso f :=
  ⟨fun i => (quasiIsoAt_iff_exactAt f i (hK i)).2 (hL i)⟩

end HomologicalComplex

namespace LanglandsStatement

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {U : Opens T}

/-- Being invertible on the sections supported in `U` is being so on the stalks in `U`. -/
theorem isIso_sectionsSupportedInMap_iff {M N : SheafOfModules.{u} R} (f : M ⟶ N) :
    IsIso (sectionsSupportedInMap f U) ↔ ∀ x ∈ U, IsIso ((stalkAb R x).map f) := by
  refine ⟨fun h x hx => ?_, isIso_sectionsSupportedInMap_of_stalks f⟩
  have := isIso_stalkAb_sectionsSupportedInι (R := R) M hx
  have := isIso_stalkAb_sectionsSupportedInι (R := R) N hx
  exact IsIso.of_isIso_fac_left (((stalkAb R x).map_comp _ _).symm.trans
    ((congrArg (stalkAb R x).map (sectionsSupportedInMap_ι f U).symm).trans
      ((stalkAb R x).map_comp _ _)))

variable {K L : CochainComplex (SheafOfModules.{u} R) ℤ}

/-- A map is a quasi-isomorphism over `U` when its maps in homology are invertible on the stalks
in `U`. -/
theorem quasiIso_supported_iff (f : K ⟶ L) :
    QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map f) ↔
      ∀ i, ∀ x ∈ U, IsIso ((stalkAb R x).map (HomologicalComplex.homologyMap f i)) := by
  rw [quasiIso_iff]
  refine forall_congr' fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).trans ?_
  exact (NatIso.isIso_map_iff
    ((sectionsSupportedInFunctor (R := R) U).mapHomologicalComplexHomologyIso i) f).trans
      (isIso_sectionsSupportedInMap_iff (HomologicalComplex.homologyMap f i))

/-- A map which is a quasi-isomorphism over neighbourhoods of all points is one. -/
theorem quasiIso_of_forall_supported (f : K ⟶ L)
    (h : ∀ x : T, ∃ U : Opens T, x ∈ U ∧
      QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
        f)) :
    QuasiIso f := by
  rw [quasiIso_iff]
  refine fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).2 (isIso_of_stalkAb _ fun x => ?_)
  obtain ⟨U, hx, hU⟩ := h x
  exact (quasiIso_supported_iff f).1 hU i x hx

end LanglandsStatement

namespace ClassicalLanglands.SheafHomComplex

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ) {U : Opens T}
  [CochainComplex.IsKInjective
    (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]

/-- Over `U` the homomorphisms out of a complex acyclic over `U` form an acyclic complex. -/
theorem acyclic_supported_complex (K : CochainComplex (SheafOfModules.{u} R) ℤ)
    (h : (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      K).Acyclic) :
    (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex hcomm I K)).Acyclic := by
  have : QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (0 : K ⟶ K)) := HomologicalComplex.quasiIso_of_acyclic _ h h
  have h' : QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map ((functor hcomm I).map (0 : K ⟶ K).op)) :=
    quasiIso_supported_complexMap hcomm I (0 : K ⟶ K)
  rw [op_zero, Functor.map_zero, Functor.map_zero] at h'
  exact @HomologicalComplex.acyclic_of_quasiIso_zero _ _ _ _ _ _ h'

end ClassicalLanglands.SheafHomComplex

end
