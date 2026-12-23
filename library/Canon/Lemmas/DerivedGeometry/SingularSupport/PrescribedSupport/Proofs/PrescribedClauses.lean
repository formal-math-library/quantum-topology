import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.ModuleInputs
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.SupportedClosure
import Canon.Lemmas.InfinityCat.HomotopyOfTStructure
import Canon.Lemmas.InfinityCat.Proofs.IndCompletionTStructure
import Canon.Lemmas.InfinityCat.Proofs.RestrictedPsiClauses

/-!
# Modules and ind-coherent objects with support containing the zero section

Let a colimit-preserving `Ψ` extend the inclusion of the coherent modules along an Ind-completion
`j`.  When the conic closed `N` contains the zero section, the objects supported in `N` with
connective image are the connective part of a t-structure on whose coconnective part `Ψ` is an
equivalence; when `N` is the zero section, `Ψ` is an equivalence on the supported objects.  The
maps out of the shifts of the image of the unit are the inputs.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, Proposition 4.3.5 and
Corollary 4.3.6.

## Main results

* `DerivedGeometry.supportedObjects_tStructure`.
* `DerivedGeometry.supportedObjects_isEquivalence`.
-/

universe u

open CategoryTheory Opposite Simplicial Limits Pretriangulated Triangulated SSet InfinityCat
  InfinityFoundations
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {C : SSet.{u + 1}} {j : coherentModules R ⟶ C} (hj : InfinityCat.IsIndCompletion.{u} j)
  {Ψ : C ⟶ moduleCategory R} (hΨ : SSet.PreservesSmallColimits.{u} Ψ)
  (hψ : AreNaturallyEquivalent (j ≫ Ψ) (coherentModulesIncl R))
  [HasShift (hoFunctor.obj C) ℤ] [Preadditive (hoFunctor.obj C)]
  [HasZeroObject (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)] [CategoryTheory.IsTriangulated (hoFunctor.obj C)]
  [HasCoproducts.{u} (hoFunctor.obj C)] [LocallySmall.{u} (hoFunctor.obj C)]
  [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
  [HasZeroObject (hoFunctor.obj (moduleCategory R))]
  [Preadditive (hoFunctor.obj (moduleCategory R))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive]
  [Pretriangulated (hoFunctor.obj (moduleCategory R))]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
  (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
  (ψ : SuspensionIso (moduleCategory R) (shiftFunctor (hoFunctor.obj (moduleCategory R)) (1 : ℤ)))
  (hdist' : ∀ T : Triangle (hoFunctor.obj (moduleCategory R)),
    T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
  (hC : IsStableCategory C) (hcC : SSet.IsCocomplete.{u} C)
  (hcpt : ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
    ∃ a, Nonempty (hoObj (j.app (op ⦋0⦌) a) ≅ hoObj x))
  {N : Set (PrimeSpectrum (DG.SingularityRing R.1))} (hN : DG.IsConicClosed N)
  [IsNoetherianRing (DG.SingularityRing R.1)] [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]
  {ι : Type u} (g : ι → (coherentModules R : SSet.{u + 1}) _⦋0⦌)
  (hg : ∀ x, ∃ i, Nonempty
    (HomotopyCategory.mk (V := (truncation 2).obj (coherentModules R : SSet.{u + 1})) (g i) ≅
      HomotopyCategory.mk x))
  [LocallySmall.{u} (hoFunctor.obj (moduleCategory R))]
  {P₀ : SemifreeModule R.1.obj} (hP₀ : P₀.toDGModule.IsCoherent)
  (hPN : DG.mapSupport P₀ ⊆ N)
  (hbij : ∀ (n : ℤ) (X : hoFunctor.obj C),
    Function.Bijective ((hoFunctor.map Ψ).toFunctor.map :
      ((hoObj (j.app _ (coherentVertex P₀ hP₀)))⟦n⟧ ⟶ X) → _))
  (hdet : ∀ Z, (∀ (n : ℤ) (f : (hoFunctor.map Ψ).toFunctor.obj
    ((hoObj (j.app _ (coherentVertex P₀ hP₀)))⟦n⟧) ⟶ Z), f = 0) → IsZero Z)

include hj hψ φ hdist hC hcC hcpt hN hPN in
omit [CategoryTheory.IsTriangulated (hoFunctor.obj C)] [HasCoproducts.{u} (hoFunctor.obj C)]
  [LocallySmall.{u} (hoFunctor.obj C)] [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
  [HasZeroObject (hoFunctor.obj (moduleCategory R))]
  [Preadditive (hoFunctor.obj (moduleCategory R))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive]
  [Pretriangulated (hoFunctor.obj (moduleCategory R))]
  [LocallySmall.{u} (hoFunctor.obj (moduleCategory R))] in
/-- The image of a coherent module supported in `N` is supported in `N`. -/
theorem app_coherentVertex_mem_supportedObjects :
    j.app _ (coherentVertex P₀ hP₀) ∈ supportedAlong j N := by
  obtain ⟨_, _, -, hff, -, -⟩ := id hj
  have := isTriangulated_valueObjects hj φ hdist hC hcC hcpt
  exact (coherentVertex_mem_supportedCoherentObjects_iff hff hψ hP₀
    (valueObjects j).ext_of_isTriangulatedClosed₃ hN).2 hPN

include hj hΨ hψ φ hdist ψ hdist' hC hcC hcpt hN hg hPN hbij hdet

/-- **The t-structure.** The supported objects with connective image are the connective part of
a t-structure, and `Ψ` is an equivalence on its coconnective part. -/
theorem supportedObjects_tStructure :
    let sup := InfinityCat.fullSubcomplex C (supportedAlong j N)
    let P := {x : (sup : SSet.{u + 1}) _⦋0⦌ |
      (sup.ι ≫ Ψ).app _ x ∈ connectiveModuleObjects R}
    let Q := InfinityCat.rightOrthogonal (sup : SSet.{u + 1}) P
    InfinityCat.IsTStructure (sup : SSet.{u + 1}) P Q ∧
      InfinityCat.IsEquivalenceBetween (sup.ι ≫ Ψ) Q (coconnectiveModuleObjects R) := by
  obtain ⟨_, hQC, -, hff, hval, -⟩ := id hj
  have := quasicategory_moduleCategory R
  obtain ⟨t, hle, hge⟩ := IsTStructure.exists_homotopy_tStructure hdist'
    (isTStructure_moduleCategory R)
  have hP : (connectiveModuleObjects R) = {y | t.le 0 (hoObj y)} :=
    Set.ext fun x => (hle x).symm
  have hQ : (coconnectiveModuleObjects R) = {y | t.ge 0 (hoObj y)} :=
    Set.ext fun x => (hge x).symm
  let C' : SSet.QCat.{u + 1} := ⟨C, hQC⟩
  let D' : SSet.QCat.{u + 1} := ⟨moduleCategory R, quasicategory_moduleCategory R⟩
  let F : C' ⟶ D' := ObjectProperty.homMk Ψ
  have hG : ∀ y ∈ supportedGenerators j N g,
      SSet.IsCardinalCompact.{u} Cardinal.aleph0 y := by
    rintro _ ⟨i, -, rfl⟩
    exact hval (g i)
  have ha := app_coherentVertex_mem_supportedObjects hj hψ φ hdist hC hcC hcpt hN hP₀ hPN
  rw [supportedObjects_eq_smallColimitClosure hj hΨ hψ φ hdist hC hcC hcpt hN g hg ψ hdist']
    at ha ⊢
  rw [hQ, hP]
  exact @Generation.closure_tStructure C' D' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ hdist ψ hdist' hC
    (isStableCategory_moduleCategory R) hcC F hΨ _ _ hG
    (supportedGenerators_shift hj hΨ hψ φ hdist hC hcC hcpt hN g hg ψ hdist') _ ha
    (fun n x _ => hbij n (hoObj x)) hdet t

/-- **The equivalence.** If every object that receives no nonzero map from the shifts of the
image of `P₀` receives none from the images of the coherent modules supported in `N`, then `Ψ`
is an equivalence on the supported objects. -/
theorem supportedObjects_isEquivalence
    (horth : ∀ X : hoFunctor.obj C,
      (∀ (n : ℤ) (f : (hoObj (j.app _ (coherentVertex P₀ hP₀)))⟦n⟧ ⟶ X), f = 0) →
        ∀ (P : SemifreeModule R.1.obj) (hP : P.toDGModule.IsCoherent),
          DG.mapSupport P ⊆ N →
            ∀ y : hoObj (j.app _ (coherentVertex P hP)) ⟶ X, y = 0) :
    InfinityCat.IsEquivalence
      ((InfinityCat.fullSubcomplex C (supportedAlong j N)).ι ≫ Ψ) := by
  obtain ⟨_, hQC, -, hff, hval, -⟩ := id hj
  have := quasicategory_moduleCategory R
  have := isTriangulated_valueObjects hj φ hdist hC hcC hcpt
  let C' : SSet.QCat.{u + 1} := ⟨C, hQC⟩
  let D' : SSet.QCat.{u + 1} := ⟨moduleCategory R, quasicategory_moduleCategory R⟩
  let F : C' ⟶ D' := ObjectProperty.homMk Ψ
  have hG : ∀ y ∈ supportedGenerators j N g,
      SSet.IsCardinalCompact.{u} Cardinal.aleph0 y := by
    rintro _ ⟨i, -, rfl⟩
    exact hval (g i)
  obtain ⟨z, hz⟩ := hC.exists_zero
  have hzK : SSet.IsCardinalCompact.{u} Cardinal.aleph0 z := (hcpt z).2
    ((valueObjects j).prop_of_isZero (isZero_hoObj_of_isZeroVertex hz))
  -- the shifts of the image detect zero objects among the supported ones
  have hadet : ∀ x ∈ supportedAlong j N,
      (∀ (n : ℤ) (f : (hoObj (j.app _ (coherentVertex P₀ hP₀)))⟦n⟧ ⟶ hoObj x), f = 0) →
        IsZero (hoObj x : hoFunctor.obj C) := fun x hx hf => by
    refine @isZero_of_compact_homs _ C _ _ (inferInstanceAs (Preadditive (hoFunctor.obj C))) j hj
      hcC z hz hzK x fun v hv f => ?_
    obtain ⟨w, ⟨e⟩⟩ := (hcpt v).1 hv
    obtain ⟨P, hP, rfl⟩ := exists_eq_coherentVertex w
    obtain ⟨K, hK, a, b, hKN, hab⟩ := (mem_supportedObjects_iff_factors hff hψ
      (valueObjects j).ext_of_isTriangulatedClosed₃ hN x).1 hx P hP (e.hom ≫ f)
    rw [horth _ hf K hK hKN b, comp_zero] at hab
    exact (cancel_epi e.hom).1 (hab.symm.trans comp_zero.symm)
  have ha := app_coherentVertex_mem_supportedObjects hj hψ φ hdist hC hcC hcpt hN hP₀ hPN
  rw [supportedObjects_eq_smallColimitClosure hj hΨ hψ φ hdist hC hcC hcpt hN g hg ψ hdist']
    at ha hadet ⊢
  exact @Generation.closure_isEquivalence C' D' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ hdist ψ hdist' hC
    (isStableCategory_moduleCategory R) hcC F hΨ _ _ hG
    (supportedGenerators_shift hj hΨ hψ φ hdist hC hcC hcpt hN g hg ψ hdist') _ ha
    (fun n x _ => hbij n (hoObj x)) hdet hadet

end DerivedGeometry

end
