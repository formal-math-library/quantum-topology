import Canon.Lemmas.ClassicalLanglands.Picard.Functor.ChartIndex
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.FibreDegree
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The Picard functors of a curve are representable

The part of degree `d` of the rigidified Picard functor of a pointed curve is represented by a
scheme covered by the charts of degree `d`, smooth of relative dimension `h¹(O)`.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.exists_picardScheme`.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) {d : ℤ}

/-- The point of the functor of degree `d` over a chart. -/
def chartPoint (i : C.toTwoChartCurve.ChartIndex d) :
    (picardDegreeFunctor x d).obj (op (specOver k i.ring)) :=
  ⟨C.classAt x i.cls, (C.classAt_mem_iff x i.cls d).2 fun _ _ _ _ _ ↦ i.euler_baseChange_cls⟩

theorem chartPoint_val (i : C.toTwoChartCurve.ChartIndex d) :
    (C.chartPoint x i).1 = C.classAt x i.cls := rfl

/-- A point of a chart gives the class pulled back along it. -/
theorem map_specOverMap_chartPoint (i : C.toTwoChartCurve.ChartIndex d) (R : Type u) [CommRing R]
    [Algebra k R] [Algebra i.ring R] [IsScalarTower k i.ring R] :
    ((picardDegreeFunctor x d).map (specOverMap (IsScalarTower.toAlgHom k i.ring R)).op
      (C.chartPoint x i)).1 = C.classAt x (TwoChartCurve.BundleClass.baseChange R i.cls) :=
  C.map_classAt x R i.cls

/-- **Representability**: the degree `d` part of the rigidified Picard functor is represented by a
scheme covered by the charts of degree `d`, smooth of relative dimension `h¹(O)`. -/
theorem exists_picardScheme :
    ∃ (P : Over (Spec (CommRingCat.of k))) (r : (picardDegreeFunctor x d).RepresentableBy P)
      (j : ∀ i : C.toTwoChartCurve.ChartIndex d, specOver k i.ring ⟶ P),
      (∀ i, IsOpenImmersion (j i).left) ∧ (∀ p : P.left, ∃ i, p ∈ Set.range (j i).left) ∧
      (∀ i, r.homEquiv (j i) = C.chartPoint x i) ∧
      SmoothOfRelativeDimension (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1 P.hom := by
  classical
  suffices H : ∃ (P : Over (Spec (CommRingCat.of k)))
      (r : (picardDegreeFunctor x d).RepresentableBy P)
      (j : ∀ i : C.toTwoChartCurve.ChartIndex d, specOver k i.ring ⟶ P),
      (∀ i, IsOpenImmersion (j i).left) ∧ (∀ p : P.left, ∃ i, p ∈ Set.range (j i).left) ∧
      ∀ i, r.homEquiv (j i) = C.chartPoint x i by
    obtain ⟨P, r, j, hj, hcov, hju⟩ := H
    refine ⟨P, r, j, hj, hcov, hju, ?_⟩
    let 𝒰 : P.left.OpenCover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion)
      (C.toTwoChartCurve.ChartIndex d) (fun i ↦ Spec (CommRingCat.of i.ring)) (fun i ↦ (j i).left)
      (fun p ↦ by
        obtain ⟨i, y, hy⟩ := hcov p
        exact ⟨i, y, hy⟩) hj
    have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u}
        (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{u} _)
    refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension.{u}
      (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1) 𝒰 fun i ↦ ?_
    rw [show 𝒰.f i ≫ P.hom = Spec.map (CommRingCat.ofHom (algebraMap k i.ring)) from Over.w (j i)]
    exact TwoChartCurve.smoothOfRelativeDimension_chart i.f i.isGeneratingLocus.chart
  refine exists_representableBy_of_affineCharts
    (isSheaf_picardDegreeFunctor x (surjective_app_snd_left x) d)
    (fun i : C.toTwoChartCurve.ChartIndex d ↦ i.ring) (C.chartPoint x) ?_ ?_ ?_
  · intro i R _ _ φ φ' h
    refine TwoChartCurve.algHom_ext_of_baseChange_chartClass (f := i.f) (ξ := i.twist)
      i.isGeneratingLocus φ φ' ?_
    have h1 : ∀ (ψ : i.ring →ₐ[k] R),
        ((picardDegreeFunctor x d).map (specOverMap ψ).op (C.chartPoint x i)).1 =
          C.classAt x (letI := ψ.toRingHom.toAlgebra
            haveI : IsScalarTower k i.ring R := .of_algebraMap_eq fun a ↦ (ψ.commutes a).symm
            TwoChartCurve.BundleClass.baseChange R i.cls) := fun ψ ↦ by
      let : Algebra i.ring R := ψ.toRingHom.toAlgebra
      have : IsScalarTower k i.ring R := .of_algebraMap_eq fun a ↦ (ψ.commutes a).symm
      exact C.map_specOverMap_chartPoint x i R
    exact (C.classAt_eq_iff x _ _).1 ((h1 φ).symm.trans ((congrArg Subtype.val h).trans (h1 φ')))
  · intro i R _ _ s K _ _ g χ h
    obtain ⟨a, ha⟩ := C.classAt_surjective x s.1
    let : Algebra R K := g.toRingHom.toAlgebra
    have : IsScalarTower k R K := .of_algebraMap_eq fun c ↦ (g.commutes c).symm
    let : Algebra i.ring K := χ.toRingHom.toAlgebra
    have : IsScalarTower k i.ring K := .of_algebraMap_eq fun c ↦ (χ.commutes c).symm
    have hK : TwoChartCurve.InChartClass i.f i.twist
        (TwoChartCurve.BundleClass.baseChange K a) := by
      refine (TwoChartCurve.inChartClass_iff_exists_algHom i.isGeneratingLocus).2 ⟨χ, ?_⟩
      refine C.classAt_injective x ?_
      rw [← C.map_classAt x K a, ha]
      exact (C.map_specOverMap_chartPoint x i K).symm.trans (congrArg Subtype.val h)
    obtain ⟨t, ht, hin⟩ := TwoChartCurve.inChartClass_near i.isGeneratingLocus hK
    obtain ⟨χ', hχ'⟩ :=
      (TwoChartCurve.inChartClass_iff_exists_algHom i.isGeneratingLocus).1 hin
    refine ⟨t, ht, χ', Subtype.ext ?_⟩
    let : Algebra i.ring (Localization.Away t) := χ'.toRingHom.toAlgebra
    have : IsScalarTower k i.ring (Localization.Away t) :=
      .of_algebraMap_eq fun c ↦ (χ'.commutes c).symm
    refine (C.map_specOverMap_chartPoint x i (Localization.Away t)).trans ?_
    refine (congrArg (C.classAt x) hχ').trans ?_
    rw [← C.map_classAt x (Localization.Away t) a, ha]
    rfl
  · intro K _ _ s
    obtain ⟨a, ha⟩ := C.classAt_surjective x s.1
    have hdeg := (C.classAt_mem_iff x a d).1 (by rw [ha]; exact s.2) K
    rw [C.baseChange_self] at hdeg
    obtain ⟨i, hi⟩ := TwoChartCurve.exists_chartIndex d hdeg
    obtain ⟨χ, hχ⟩ := (TwoChartCurve.inChartClass_iff_exists_algHom i.isGeneratingLocus).1 hi
    let : Algebra i.ring K := χ.toRingHom.toAlgebra
    have : IsScalarTower k i.ring K := .of_algebraMap_eq fun c ↦ (χ.commutes c).symm
    exact ⟨i, χ, Subtype.ext ((C.map_specOverMap_chartPoint x i K).trans
      ((congrArg (C.classAt x) hχ).trans ha))⟩

end ClassicalLanglands.Picard.TwoChartCover
