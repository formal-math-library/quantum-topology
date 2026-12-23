/-
The hat differential on diagrams of genus one whose disks are bigons.
-/
import Canon.Lemmas.FloerTheory.HatBoundary.Link
import Canon.Lemmas.FloerTheory.HatBoundary.Witnesses.Values
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Models.FurtherTheory.TrefoilDiagram.KnotComplex

/-!
# The hat differential on diagrams with bigons

On the diagram of the three-sphere that two waves on a torus form, the middle one of the three
crossings is joined to the others by one bigon each, and one of these covers the basepoint.  For a
regular path both bigons have an odd number of disks, and the differential carries the middle
crossing to the one at the end of the free bigon.  On the diagram of `S² × S¹` with two crossings
both bigons go from one crossing to the other, each with one disk.

## Main results

* `BorderedFloer.HatBoundaryModels.hatBoundaryMap_single_apply`: the coefficients.
* `BorderedFloer.HatBoundaryModels.hatBoundaryMap_eq_hat`: the differential for the two waves.
* `BorderedFloer.HatBoundaryModels.finrank_homology_hat`: its homology has dimension one.
* `BorderedFloer.HatBoundaryModels.exists_two_bigons`: the bigons of `S² × S¹`.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis Set

namespace BorderedFloer.HatBoundaryModels

section Coefficients

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} {J : D.StructurePath}

/-- A class has at most one index. -/
theorem forall_isMaslovIndex_iff {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ₀ : ℤ) :
    (∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ↔ μ = μ₀) ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ₀ := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  exact ⟨fun h => (h μ₀).2 rfl, fun h μ => ⟨fun hμ =>
    (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique hμ h, fun e => e ▸ h⟩⟩

/-- A class has at most one multiplicity at the basepoint. -/
theorem forall_isClassMultiplicity_iff {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (n₀ : ℤ) :
    (∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n ↔ n = n₀) ↔
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n₀ := by
  have hw := DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
    (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => D.basepoint) (fun _ => rfl) 0
  exact ⟨fun h => (h n₀).2 rfl, fun h n => ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique
    (fun k => (hw k).1) (fun k => (hw k).2) hn h, fun e => e ▸ h⟩⟩

/-- The coefficients of the differential. -/
theorem hatBoundaryMap_single_apply (x y : D.Generator) :
    D.hatBoundaryMap J (Finsupp.single x 1) y =
      ∑ᶠ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (_ : (∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ↔ μ = 1) ∧
          ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n ↔ n = 0),
        ((unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard : ZMod 2) :=
  have := AnalyticBridge.finite_generator D
  BrokenCount.linearCombination_single_apply _ _ _

/-- A coefficient that is not zero has a class of index one that misses the basepoint and has a
disk. -/
theorem exists_class_of_hatBoundaryMap_ne_zero {x y : D.Generator}
    (h : D.hatBoundaryMap J (Finsupp.single x 1) y ≠ 0) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ 0 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty := by
  classical
  rw [hatBoundaryMap_single_apply] at h
  by_contra hno
  refine h (finsum_eq_zero_of_forall_eq_zero fun φ => ?_)
  rw [finsum_eq_if]
  split_ifs with hφ
  · rw [not_nonempty_iff_eq_empty.1 fun hn => hno ⟨φ, (hφ.1 1).2 rfl, (hφ.2 0).2 rfl, hn⟩,
      ncard_empty, Nat.cast_zero]
  · rfl

/-- Without classes of index one the differential is zero. -/
theorem hatBoundaryMap_eq_zero_of_forall_not_isMaslovIndex
    (h : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      ¬ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) : D.hatBoundaryMap J = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  by_contra hxy
  obtain ⟨φ, hμ, -⟩ := exists_class_of_hatBoundaryMap_ne_zero hxy
  exact h x y φ hμ

/-- A path which is not one of almost complex structures counts nothing. -/
theorem hatBoundaryMap_eq_zero_of_not_isAlmostComplexPath
    (hJ : ¬ IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) : D.hatBoundaryMap J = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  by_contra h
  obtain ⟨φ, -, -, -, u, hu, -⟩ := exists_class_of_hatBoundaryMap_ne_zero h
  exact hJ hu.1

end Coefficients

/-- Without circles no class has index one. -/
theorem not_isMaslovIndex_one {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (hd : d = 0) (a b : Fin d → Set S) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) : ¬ IsMaslovIndex a b φ 1 := by
  subst hd
  exact fun h => one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).1 h)

section Waves

open FurtherTheory.TrefoilDiagram

variable {J : analyticDiagram.StructurePath}

/-- The coefficients for the two waves. -/
theorem hatBoundaryMap_gen_apply (hJ : IsRegularPath J) (i j : Fin 3) :
    analyticDiagram.hatBoundaryMap J (Finsupp.single (gen i) 1) (gen j) =
      if i = 1 ∧ j = 2 then 1 else 0 := by
  classical
  refine (hatBoundaryMap_single_apply (D := analyticDiagram) (gen i) (gen j)).trans ?_
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have := subsingleton_whitneyClass 1 2
    refine (finsum_eq_single _ freeClass fun ψ hψ => absurd (Subsingleton.elim ψ _) hψ).trans ?_
    rw [finsum_eq_if, if_pos]
    · exact (ZMod.natCast_mod _ 2).symm.trans
        ((congrArg (fun m : ℕ => (m : ZMod 2)) (Nat.odd_iff.1 hJ.odd_free)).trans Nat.cast_one)
    · exact ⟨fun μ => isMaslovIndex_iff (i := 1) (j := 2) freeClass μ, fun n =>
        multiplicity_wPoint_iff (i := 1) (j := 2) freeClass n⟩
  · refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
    rw [finsum_eq_if, if_neg]
    rintro ⟨h1, h2⟩
    have h1 := (isMaslovIndex_iff φ 1).1 ((h1 1).2 rfl)
    have h2 := (multiplicity_wPoint_iff φ 0).1 ((h2 0).2 rfl)
    revert h h1 h2
    fin_cases i <;> fin_cases j <;> simp [height]

/-- The differential for the two waves sends the middle crossing to the last one. -/
theorem hatBoundaryMap_eq_hat (hJ : IsRegularPath J) : analyticDiagram.hatBoundaryMap J = hat := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  obtain ⟨i, rfl⟩ := gen_bijective.2 x
  obtain ⟨j, rfl⟩ := gen_bijective.2 y
  refine (hatBoundaryMap_gen_apply hJ i j).trans ?_
  show _ = Finsupp.single (gen 2) (Finsupp.single (gen i) (1 : ZMod 2) (gen 1)) (gen j)
  simp only [Finsupp.single_apply, gen_bijective.1.eq_iff]
  split_ifs <;> simp_all

/-- The image of the middle crossing. -/
theorem hatBoundaryMap_gen_one (hJ : IsRegularPath J) :
    analyticDiagram.hatBoundaryMap J (Finsupp.single (gen 1) 1) = Finsupp.single (gen 2) 1 :=
  (LinearMap.congr_fun (hatBoundaryMap_eq_hat hJ) _).trans
    (congrArg (Finsupp.single (gen 2)) Finsupp.single_eq_same)

/-- The homology for the two waves has dimension one. -/
theorem finrank_homology_hat : Module.finrank (ZMod 2) (differentialHomology hat) = 1 := by
  have hval : ∀ v, hat v = Finsupp.single (gen 2) (v (gen 1)) := fun _ => rfl
  have hne : ∀ i j, i ≠ j → gen i ≠ gen j := fun i j hi h => hi (gen_bijective.1 h)
  let f : ↥(LinearMap.ker hat) →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.lapply (gen 0) ∘ₗ (LinearMap.ker hat).subtype
  have hsurj : Function.Surjective f := fun c => by
    refine ⟨⟨Finsupp.single (gen 0) c, ?_⟩, Finsupp.single_eq_same⟩
    rw [LinearMap.mem_ker, hval, Finsupp.single_eq_of_ne (hne 1 0 (by decide)), Finsupp.single_zero]
  have hker : (LinearMap.range hat).comap (LinearMap.ker hat).subtype = LinearMap.ker f := by
    ext ⟨v, hv⟩
    rw [LinearMap.mem_ker, hval, Finsupp.single_eq_zero] at hv
    constructor
    · rintro ⟨w, hw⟩
      show v (gen 0) = 0
      rw [← show hat w = v from hw, hval, Finsupp.single_eq_of_ne (hne 0 2 (by decide))]
    · intro h0
      refine ⟨Finsupp.single (gen 1) (v (gen 2)), Finsupp.ext fun x => ?_⟩
      obtain ⟨i, rfl⟩ := gen_bijective.2 x
      rw [hval, Finsupp.single_eq_same]
      fin_cases i
      · exact (Finsupp.single_eq_of_ne (hne 0 2 (by decide))).trans
          (show v (gen 0) = 0 from h0).symm
      · exact (Finsupp.single_eq_of_ne (hne 1 2 (by decide))).trans hv.symm
      · exact Finsupp.single_eq_same
  rw [← Module.finrank_self (ZMod 2)]
  exact ((Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hsurj)).finrank_eq

end Waves

/-- On the meridian and the sine wave two classes of index one, which miss a point off both
bigons, have one disk each for the complex structure. -/
theorem exists_two_bigons {a b : Fin 1 → Set AngleTorus} (ha : a = range ∘ TorusSlopes.flat)
    (hb : b = range ∘ SineBigon.wave 1) :
    ∃ (x y : ↥(torus a ∩ torus b)) (φ ψ : WhitneyClass (torus a) (torus b) x.1 y.1), φ ≠ ψ ∧
      ∀ χ ∈ ({φ, ψ} : Set _), (∀ μ, IsMaslovIndex a b χ μ ↔ μ = 1) ∧
        (∀ n, IsClassMultiplicity a b SineBigon.outerPoint χ n ↔ n = 0) ∧
        (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ)
          (complexStructurePath (SymmetricProductSpace AngleTorus 1)) (torus a) (torus b)
          x.1 y.1 χ).ncard = 1 := by
  subst ha hb
  refine ⟨SineBigon.upperGen, SineBigon.lowerGen, SineBigon.bigonClass,
    SineBigon.reflectClass SineBigon.bigonClass, (SineBigon.reflectClass_ne _).symm,
    fun χ hχ => ⟨fun μ => ?_, fun n => ?_, ?_⟩⟩
  · rw [SineBigon.isMaslovIndex_iff_height]
    simp
  · refine ⟨SineBigon.multiplicity_outerPoint_eq_zero _ _ χ, fun hn => ?_⟩
    obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity SineBigon.outerPoint_notMem_flat
      SineBigon.outerPoint_notMem_wave χ
    rw [hn, ← SineBigon.multiplicity_outerPoint_eq_zero _ _ χ hm]
    exact hm
  · rcases hχ with rfl | rfl
    · exact SineBigon.ncard_unparametrizedModuli_bigonClass
    · exact (SineBigon.ncard_unparametrizedModuli_reflectClass _).trans
        SineBigon.ncard_unparametrizedModuli_bigonClass

section SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The diagram of `S² × S¹` with two crossings and the basepoint off both bigons. -/
noncomputable abbrev bigonsDiagram : AnalyticDiagram SphereCircleModel.orientation :=
  SphereCircleFinger.diagram FloerTheory.BoundaryGenerators.inclusion_outerPoint_mem

/-- The two bigons cancel. -/
theorem hatBoundaryMap_bigonsDiagram :
    bigonsDiagram.hatBoundaryMap (complexStructurePath _) = 0 := by
  refine (FloerTheory.HatBoundary.hatBoundaryMap_eq_hatFloerDifferential _ _).trans ?_
  exact Finsupp.lhom_ext' fun x => LinearMap.ext_ring
    (FloerTheory.HatBoundary.hatFloerDifferential_outerPoint
      FloerTheory.BoundaryGenerators.range_comp_lowerCurve
      FloerTheory.BoundaryGenerators.range_comp_upperCurve x)

/-- There are two generators. -/
theorem natCard_generator_bigonsDiagram : Nat.card bigonsDiagram.Generator = 2 := by
  show Nat.card ↥(torus (range ∘ SphereCircleFinger.lowerCurve) ∩
    torus (range ∘ SphereCircleFinger.upperCurve)) = 2
  rw [FloerTheory.BoundaryGenerators.range_comp_lowerCurve,
    FloerTheory.BoundaryGenerators.range_comp_upperCurve]
  exact Nat.card_eq_two_iff.2 ⟨_, _, SineBigon.upperGen_ne_lowerGen,
    eq_univ_of_forall SineBigon.eq_upperGen_or_eq_lowerGen⟩

end SphereCircle

end BorderedFloer.HatBoundaryModels
