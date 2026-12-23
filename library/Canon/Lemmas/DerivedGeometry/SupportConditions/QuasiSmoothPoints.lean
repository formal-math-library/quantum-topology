import Canon.DerivedGeometry.QuasiSmooth.Basic
import Canon.DerivedGeometry.SingularityFunctional
import Canon.DerivedGeometry.SupportCompatibility
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedSmooth
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.DegreeTwoClass
import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothLocality
import Canon.Lemmas.DerivedGeometry.SingularSupport.ZeroSectionPullback

/-!
# Smooth maps of quasi-smooth affines over a prestack

When the affines smooth over a prestack are quasi-smooth and of finite type, the singular
codifferential of each of their maps is an isomorphism, and the related classes generate.  So every
support condition is compatible with these maps, and the zero section is a conical one.

## Main results

* `DerivedGeometry.Prestack.tangentClassMap_bijective_of_smoothPoints`,
  `DerivedGeometry.Prestack.exists_isRelatedClass_of_smoothPoints`
* `DerivedGeometry.Prestack.isPullbackLocus_supportCondition`
* `DerivedGeometry.Prestack.zeroSectionCondition_apply`
* `DerivedGeometry.Prestack.isConicalSupportCondition_zeroSection`
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace DerivedGeometry.Prestack

/-- The edges of the affines smooth over a prestack have smooth maps of animated algebras. -/
theorem isSmooth_toAnimated_of_smoothPoints {k : Type u} [CommRing k] {Y : Prestack k}
    (f : (smoothPoints Y : SSet.{u + 1}) _⦋1⦌) :
    animatedAlgebras.IsSmooth ((toAnimated k).app _ ((smoothPoints.algebra Y).app _ f)) := by
  have h := (f.2 (𝟙 ⦋1⦌)).2.2
  rw [op_id, Functor.map_id_apply] at h
  exact f.1.2 ▸ h

/-- The map of algebras of a map of affines smooth over a prestack is flat, and smooth on `H₀`. -/
theorem isFlatMap_and_smooth_of_smoothPoints {k : Type u} [CommRing k] [Algebra ℚ k]
    {Y : Prestack k} {y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge y y')
    {φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1}
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge) :
    CommDGAlgCat.IsFlatMap φ ∧ (CommDGAlgCat.zeroHomologyMap φ).toRingHom.Smooth := by
  have h := (isSmooth_toAnimated_iff (algebraEdge φ).edge).1
    (hφ.symm ▸ isSmooth_toAnimated_of_smoothPoints f.edge)
  rw [simplexMap_algebraEdge φ] at h
  exact ⟨h.1, mapZeroHomology_eq_zeroHomologyMap φ ▸
    (CommDGAlgCat.smooth_homologyZeroMap_iff φ).1 h.2⟩

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] (Y : Prestack k)
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hA : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))

include hft hA

variable {y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge y y')
  (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
    (algebraOf ((smoothPoints.algebra Y).app _ y')).1)
  (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge)
include hφ

/-- The singular codifferential of a map of affines smooth over the prestack is an isomorphism, here
on linear functions. -/
theorem tangentClassMap_bijective_of_smoothPoints : Function.Bijective (DG.tangentClassMap φ) := by
  obtain ⟨hflat, hs⟩ := isFlatMap_and_smooth_of_smoothPoints f hφ
  have := hft y
  have := hft y'
  exact tangentClassMap_bijective (algebraOf _).2 (algebraOf _).2 (hA y) (hA y') hflat hs

/-- Along a map of affines smooth over the prestack related classes exist and generate. -/
theorem exists_isRelatedClass_of_smoothPoints :
    (∀ ξ, ∃ ξ', DG.IsRelatedClass φ ξ ξ') ∧
      Submodule.span (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y')).1)
        {ξ' | ∃ ξ, DG.IsRelatedClass φ ξ ξ'} = ⊤ := by
  obtain ⟨hflat, hs⟩ := isFlatMap_and_smooth_of_smoothPoints f hφ
  have := hft y
  have := hft y'
  exact exists_isRelatedClass_and_span_eq_top (algebraOf _).2 (algebraOf _).2 (hA y) (hA y')
    hflat hs

/-- Along such a map the related class is a semilinear function of the class. -/
private theorem exists_semilinear_isRelatedClass_iff :
    ∃ g : DG.DegreeTwoClass (algebraOf ((smoothPoints.algebra Y).app _ y)).1
        →ₛₗ[(CommDGAlgCat.zeroHomologyMap φ).toRingHom]
        DG.DegreeTwoClass (algebraOf ((smoothPoints.algebra Y).app _ y')).1,
      ∀ ξ η, DG.IsRelatedClass φ ξ η ↔ g ξ = η := by
  have h := tangentClassMap_bijective_of_smoothPoints Y hft hA f φ hφ
  let e := LinearEquiv.ofBijective (DG.tangentClassMap φ) h
  refine ⟨e.symm.toLinearMap.comp (DG.pullbackClass φ), fun ξ η => ?_⟩
  rw [isRelatedClass_iff_tangentClassMap]
  constructor
  · intro t
    exact (congrArg e.symm t.symm).trans (e.symm_apply_apply η)
  · rintro rfl
    exact e.apply_symm_apply (DG.pullbackClass φ ξ)

/-- Along such a map each class has exactly one related class. -/
theorem exists_isRelatedClass_iff_of_smoothPoints :
    ∃ g : DG.DegreeTwoClass (algebraOf ((smoothPoints.algebra Y).app _ y)).1 →
        DG.DegreeTwoClass (algebraOf ((smoothPoints.algebra Y).app _ y')).1,
      ∀ ξ η, DG.IsRelatedClass φ ξ η ↔ g ξ = η := by
  obtain ⟨g, hg⟩ := exists_semilinear_isRelatedClass_iff Y hft hA f φ hφ
  exact ⟨fun ξ => g ξ, hg⟩

/-- Along such a map a support condition pulls back to itself. -/
theorem isPullbackLocus_supportCondition (N : SupportCondition Y) :
    DG.IsPullbackLocus φ (N y) (N y') :=
  (DG.isPullbackLocus_iff_liesOver
    (tangentClassMap_bijective_of_smoothPoints Y hft hA f φ hφ)).2
      fun _ _ => N.mem_iff_of_liesOver f hφ

omit hφ

/-- The zero section is that of the singularities on each affine smooth over the prestack. -/
theorem zeroSectionCondition_apply (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    zeroSectionCondition Y y =
      DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra Y).app _ y)).1 :=
  SupportCondition.ofCharts_apply (fun _ _ f φ hφ =>
    have h := tangentClassMap_bijective_of_smoothPoints Y hft hA f φ hφ
    (DG.isPullbackLocus_iff_liesOver h).1
        (DG.isPullbackLocus_zeroSectionLocus h
          (exists_isRelatedClass_of_smoothPoints Y hft hA f φ hφ).2)) y

/-- **The zero section is a conical support condition.** -/
theorem isConicalSupportCondition_zeroSection :
    IsConicalSupportCondition Y (zeroSectionCondition Y) :=
  fun y => zeroSectionCondition_apply Y hft hA y ▸ DG.isConicClosed_zeroSectionLocus

end DerivedGeometry.Prestack

end
