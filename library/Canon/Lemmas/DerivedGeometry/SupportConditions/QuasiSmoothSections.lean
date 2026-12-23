import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.FiniteHomology.Bounded
import Canon.Lemmas.DerivedGeometry.SmoothPoints.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.SupportConditions.AffineSmoothPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.QuasiSmoothPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.SupportedSections

/-!
# Coherent sheaves with prescribed support on quasi-smooth stacks

On a quasi-smooth stack the coherent modules with support in a closed conical subset of the
singularities form a coCartesian fibration over the affines smooth over the stack, and its
coCartesian sections are the coherent sheaves with that support.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 8.2.

## Main results

* `DerivedGeometry.Prestack.IsQuasiSmoothStack.isCoCartesianFibration_supportedModulesProj`
* `DerivedGeometry.Prestack.IsQuasiSmoothStack.exists_isEquivalence_supportedCoherent_sections`
* `DerivedGeometry.Prestack.exists_isEquivalence_supportedCoherent_sections_spec`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)

noncomputable section

namespace InfinityCat

/-- CoCartesian sections over a base with a strongly initial vertex are the objects of the fibre
there, by evaluation. -/
theorem exists_isEquivalence_fibre_of_isStronglyInitial {X K : SSet.{u}} [Quasicategory K]
    {q : X ⟶ K} (hq : IsCoCartesianFibration q) {o : K _⦋0⦌} (ho : IsStronglyInitial o) :
    ∃ ε : (coCartesianSections q (fst K (Δ[0] : SSet.{u})) : SSet.{u}) ⟶ (fibre q o : SSet.{u}),
      InfinityCat.IsEquivalence ε ∧ ε ≫ (fibre q o).ι = lift (SSet.const o) (𝟙 _) ≫
        MonoidalClosed.uncurry ((coCartesianSections q (fst K (Δ[0] : SSet.{u}))).ι ≫ fst _ _) := by
  have sq : IsPullback (fibre q o).ι (stdSimplex.isTerminalObj₀.from (fibre q o : SSet.{u})) q
      (lift (SSet.const o) (𝟙 Δ[0]) ≫ fst K (Δ[0] : SSet.{u})) := by
    rw [lift_fst]
    refine IsPullback.mk' ((fibre_ι_comp q o).trans (comp_const _ _).symm)
      (fun _ _ _ h _ => (cancel_mono (fibre q o).ι).1 h) fun _ a b w =>
        ⟨Subcomplex.lift a (range_le_fibre _ _ _ (w.trans (comp_const _ _))),
          Subcomplex.lift_ι _ _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨ε, -, hε, hε'⟩ := hq.exists_evaluation_trivialFibration_of_isStronglyInitial ho sq
  have := hq.1
  have := quasicategory_fibre q o
  have := HomInitial.quasicategory_point.{u}
  have := quasicategory_coCartesianSections_of_innerFibration q (fst K (Δ[0] : SSet.{u}))
  exact ⟨ε, isEquivalence_of_trivialFibration ε fun n =>
    hε' _ (MorphismProperty.monomorphisms.infer_property _), hε⟩

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- A quasi-smooth algebra of finite type is coherent over itself. -/
theorem isCoherent_self_of_isQuasiSmoothAlgebra {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hft : Algebra.FiniteType k R.1.zeroHomology) (hR : DG.IsQuasiSmoothAlgebra R) :
    (DGModule.self R.1.obj).IsCoherent :=
  let ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  isCoherent_self_of_isPerfectOfTorAmplitude G hR

section

variable {Y : Prestack k} {N : SupportCondition Y}
  (h : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    Algebra.FiniteType k
        (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1) ∧
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
  (hN : IsConicalSupportCondition Y N)

include h hN

/-- If the affines smooth over a prestack are quasi-smooth and of finite type, the supported
coherent modules over them form a coCartesian fibration. -/
theorem isCoCartesianFibration_supportedModulesProj_of_isQuasiSmooth :
    IsCoCartesianFibration (supportedModulesProj Y N) :=
  isCoCartesianFibration_supportedModulesProj Y N hN
    (fun y => have := (h y).1; Algebra.FiniteType.isNoetherianRing k _)
    (fun y => (isCoherent_self_of_isQuasiSmoothAlgebra (h y).1 (h y).2).2)
    fun _ _ f φ hφ => tangentClassMap_bijective_of_smoothPoints Y (fun y => (h y).1)
      (fun y => (h y).2) f φ hφ

/-- If moreover sheaves descend to these affines, the coherent sheaves with the support are the
coCartesian sections of that fibration. -/
theorem exists_isEquivalence_supportedCoherent_sections_of_isQuasiSmooth
    (hd : Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) (smoothPoints Y).ι) :
    ∃ E : (supportedCoherent Y N : SSet.{u + 1}) ⟶
        (coCartesianSections (supportedModulesProj Y N)
          (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧ E ≫ (coCartesianSections _ _).ι ≫ fst _ _ =
        MonoidalClosed.curry (supportedRestriction Y N) :=
  exists_isEquivalence_supportedCoherent_sections Y N hN
    (fun y => have := (h y).1; Algebra.FiniteType.isNoetherianRing k _)
    (fun y => (isCoherent_self_of_isQuasiSmoothAlgebra (h y).1 (h y).2).2)
    (fun _ _ f φ hφ => tangentClassMap_bijective_of_smoothPoints Y (fun y => (h y).1)
      (fun y => (h y).2) f φ hφ) hd

end

section

variable {Y : Prestack k} (hY : IsQuasiSmoothStack Y) {N : SupportCondition Y}
  (hN : IsConicalSupportCondition Y N)

include hY hN

/-- **On a quasi-smooth stack the supported coherent modules form a coCartesian fibration** over
the affines smooth over it. -/
theorem IsQuasiSmoothStack.isCoCartesianFibration_supportedModulesProj :
    IsCoCartesianFibration (supportedModulesProj Y N) :=
  isCoCartesianFibration_supportedModulesProj_of_isQuasiSmooth
    (fun y => ⟨finiteType_zeroHomology_smoothPoints hY.2.1 y, hY.isQuasiSmoothAlgebra y⟩) hN

/-- Along a smooth map its coCartesian edges are base changes of modules. -/
theorem IsQuasiSmoothStack.exists_hoObj_iso_baseChange_of_supportedModulesProj
    {e : (supportedModules Y N : SSet.{u + 1}) _⦋1⦌}
    (he : IsCoCartesianEdge (supportedModulesProj Y N) e)
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1) (hφ : (algebraEdge φ).edge =
      (smoothPoints.algebra Y).app _ ((supportedModulesProj Y N).app _ e))
    {M : SemifreeModule R.1.obj} (hM : (modulesOverPoints.module Y).app _
      ((supportedModules Y N : SSet.{u + 1}).δ 1 e).1 =
        (moduleCategoryIncl R).app _ (moduleObject R M)) :
    ∃ z : (moduleCategory S) _⦋0⦌, (moduleCategoryIncl S).app _ z =
        (modulesOverPoints.module Y).app _ ((supportedModules Y N : SSet.{u + 1}).δ 0 e).1 ∧
      Nonempty (hoObj (moduleObject S (M.baseChange φ.hom)) ≅ hoObj z) :=
  have h := fun y =>
    And.intro (finiteType_zeroHomology_smoothPoints hY.2.1 y) (hY.isQuasiSmoothAlgebra y)
  Prestack.exists_hoObj_iso_baseChange_of_supportedModulesProj hN
    (fun y => have := (h y).1; Algebra.FiniteType.isNoetherianRing k _)
    (fun y => (isCoherent_self_of_isQuasiSmoothAlgebra (h y).1 (h y).2).2)
    (fun _ _ f φ hφ => tangentClassMap_bijective_of_smoothPoints Y (fun y => (h y).1)
      (fun y => (h y).2) f φ hφ) he φ hφ hM

/-- **On a quasi-smooth stack the coherent sheaves with prescribed support are the coCartesian
sections of the family of supported coherent modules**, when sheaves descend along smooth maps. -/
theorem IsQuasiSmoothStack.exists_isEquivalence_supportedCoherent_sections
    (hres : InfinityCat.IsEquivalence (diagramRestriction Y (smoothAffinesSmoothMaps Y).ι)) :
    ∃ E : (supportedCoherent Y N : SSet.{u + 1}) ⟶
        (coCartesianSections (supportedModulesProj Y N)
          (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧ E ≫ (coCartesianSections _ _).ι ≫ fst _ _ =
        MonoidalClosed.curry (supportedRestriction Y N) :=
  exists_isEquivalence_supportedCoherent_sections_of_isQuasiSmooth
    (fun y => ⟨finiteType_zeroHomology_smoothPoints hY.2.1 y, hY.isQuasiSmoothAlgebra y⟩) hN
    (descends_smoothPoints Y hres)

end

section Affine

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : Algebra.FiniteType k R.1.zeroHomology ∧ DG.IsQuasiSmoothAlgebra R)
  {N : SupportCondition (Spec ((toAnimated k).app _ (algebraVertex R)))}
  (hN : IsConicalSupportCondition _ N)

include hR hN

/-- **On a quasi-smooth affine the coherent sheaves with prescribed support are the coCartesian
sections of the family of supported coherent modules.** -/
theorem exists_isEquivalence_supportedCoherent_sections_spec :
    ∃ E : (supportedCoherent _ N : SSet.{u + 1}) ⟶
        (coCartesianSections (supportedModulesProj _ N) (fst _ Δ[0]) : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧ E ≫ (coCartesianSections _ _).ι ≫ fst _ _ =
        MonoidalClosed.curry (supportedRestriction _ N) :=
  exists_isEquivalence_supportedCoherent_sections_of_isQuasiSmooth
    (finiteType_isQuasiSmooth_smoothPoints_spec hR) hN (descends_smoothPoints_spec _)

/-- So they are the coherent modules over the algebra with the support at the identity point. -/
theorem exists_isEquivalence_supportedCoherent_fibre_spec {o : (smoothPoints
      (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌}
    (ho : o.1 = Spec.dgIdentityPoint (algebraVertex R)) :
    ∃ E : (supportedCoherent _ N : SSet.{u + 1}) ⟶
        (fibre (supportedModulesProj _ N) o : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧ E ≫ (fibre (supportedModulesProj _ N) o).ι =
        lift (SSet.const o) (𝟙 _) ≫ supportedRestriction _ N := by
  obtain ⟨_, h⟩ := o
  subst ho
  have := quasicategory_smoothPoints (Spec ((toAnimated k).app _ (algebraVertex R)))
  obtain ⟨E, hE, hE'⟩ := exists_isEquivalence_supportedCoherent_sections_spec hR hN
  obtain ⟨ε, hε, hε'⟩ := exists_isEquivalence_fibre_of_isStronglyInitial
    (isCoCartesianFibration_supportedModulesProj_of_isQuasiSmooth
      (finiteType_isQuasiSmooth_smoothPoints_spec hR) hN)
    (isStronglyInitial_smoothPoints_spec (algebraVertex R))
  refine ⟨E ≫ ε, hE.comp hε, ?_⟩
  exact (congrArg (E ≫ ·) hε').trans (congrArg (lift (SSet.const _) (𝟙 _) ≫ ·)
    ((MonoidalClosed.uncurry_natural_left E _).symm.trans
      ((congrArg MonoidalClosed.uncurry hE').trans (MonoidalClosed.uncurry_curry _))))

end Affine

end DerivedGeometry.Prestack

end
