/-
Tests for transversality of families over the strip.
-/
import Canon.FloerAnalysis.Naturality.StripTransversality
import Canon.FloerAnalysis.Continuation.Sanity
import Canon.HeegaardFloer.Holomorphic.KnotFiltered.Sanity
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerTheory.ContactIndependenceTests.TwistedBigon.Kernel
import Canon.Lemmas.FloerTheory.StripExamples.MovingShear
import Canon.Lemmas.FloerTheory.StripExamples.PlaneBigon
import Canon.Lemmas.FloerTheory.StripFrames.FrameIndependence
import Canon.Lemmas.FloerTheory.StripFrames.TimeGrowing
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Crossing
import Canon.Lemmas.HeegaardFloer.BigonCount
import Canon.Lemmas.HeegaardFloer.CrossingTransverse
import Canon.Lemmas.HeegaardFloer.StripObstruction
import Mathlib.Tactic

/-!
# Tests for `FloerAnalysis.IsTransverseStripFamily`

* A family that does not depend on the time is transverse exactly when the path it repeats has
  every moduli space transverse in the sense of the time-independent equation.
* At the crossing of the two axes of the plane the standard family is transverse, with a strip
  to test; at the real axis met by itself it is not.
* Between the real axis and the unit circle it is transverse, with the bigon as a strip from one
  point to another; with a second branch of the axis through the origin it is not, and only the
  bigon tells.
* The class of the bigon has Maslov index one, and the linearised equation at the bigon is onto with
  a line of solutions: its index is the Maslov index.
* The source's form.  On a vector space the linearised equation along a strip `u` is
  `ν ↦ ∂ν/∂s + K_{s,t} ∂ν/∂t + (D_ν K_{s,t}) ∂u/∂t`, and a family is transverse when along every
  strip this equation is onto.
* The operator takes the structure of the point of the strip at which it is evaluated.
* On the torus a family that moves the complex structure with the time is transverse.
* In dimension zero every family is transverse.
* Surjectivity does not depend on the frame: along one strip any linearisation is onto when one
  is, so transversality says that the equation is onto in every frame.
* A family that grows along the plane contributes the derivative of the structure to the
  linearised equation, at each point with the coefficient and derivative of that point's time.
* The operator has to be the linearised equation: at a bigon in the plane of dimension two whose
  second boundary line turns, that equation is not onto, and with a term of order zero of one's own
  choice it would be.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Metric HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis.Orientation

namespace FloerAnalysis.IsTransverseStripFamily

variable {d : ℕ}

/-- The linearised equation of the source for a family `K` of structures on the vector space `ℂ^d`:
along the map `u` of the strip it carries the field `ν` to
`∂ν/∂s + K_{s,t} ∂ν/∂t + (D_ν K_{s,t}) ∂u/∂t`. -/
def flatEquation (K : ℝ → ℝ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (u ν : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) : Fin d → ℂ :=
  fderiv ℝ ν p (1, 0) + K p.1 p.2 (u p) (fderiv ℝ ν p (0, 1)) +
    fderiv ℝ (K p.1 p.2) (u p) (ν p) (fderiv ℝ u p (0, 1))

/-- The map `u` of the strip into `ℂ^d` with the constant frame and, as its term of order zero, the
derivative `ν ↦ (D_ν K_{s,t}) ∂u/∂t` of the structure. -/
def flatRep (K : ℝ → ℝ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (u : ℝ × ℝ → Fin d → ℂ) : StripRep d (Fin d → ℂ) :=
  (u, fun _ => ContinuousLinearMap.id ℝ _, fun _ => ContinuousLinearMap.id ℝ _,
    fun p => (fderiv ℝ (K p.1 p.2) (u p)).flip (fderiv ℝ u p (0, 1)))

end FloerAnalysis.IsTransverseStripFamily

namespace FloerAnalysis.StripTransversalitySanity

/-- The time-independent notion given back. -/
theorem isTransverseStripFamily_const_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    IsTransverseStripFamily (fun s _ => J s) (torus.model q a) (torus.model q b) ↔
      ∀ x ∈ torus.model q a ∩ torus.model q b, ∀ y ∈ torus.model q a ∩ torus.model q b,
        ∀ φ : WhitneyClass (torus.model q a) (torus.model q b) x y,
          IsKnotFilteredComplex.IsTransverseClass q a b J φ := by
  simp only [IsTransverseStripFamily, IsKnotFilteredComplex.IsTransverseClass,
    ContinuationSanity.continuationModuli_const]
  rfl

section Flat

variable {d : ℕ}

/-- The source's form. On a vector space, in the constant frame, the operator is
`ν ↦ ∂ν/∂s + K_{s,t} ∂ν/∂t + (D_ν K_{s,t}) ∂u/∂t`, on the edges of the strip too. -/
theorem familyOperator_flatRep (K : ℝ → ℝ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (u : ℝ × ℝ → Fin d → ℂ) {ν : ℝ × ℝ → Fin d → ℂ} {p : ℝ × ℝ} (hp : p ∈ strip)
    (hν : DifferentiableAt ℝ ν p) :
    familyOperator (IsTransverseStripFamily.flatRep K u) K ν p =
      IsTransverseStripFamily.flatEquation K u ν p := by
  simp only [familyOperator, StripRep.operator, if_pos hp,
    hν.fderivWithin (StripObstruction.uniqueDiffOn_strip p hp)]
  rfl

/-- On a vector space, with its one chart, the frame read in a chart is the frame. -/
theorem frameInChart_model (r : StripRep d (Fin d → ℂ)) (z : Fin d → ℂ) :
    r.frameInChart z = r.frame := funext fun p => by
  simp [StripRep.frameInChart, chartAt_self_eq]
  exact ContinuousLinearMap.id_comp _

/-- On a vector space the structures read in a chart are the structures. -/
theorem pathInChart_flat (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)) (z w : Fin d → ℂ)
    (s : ℝ) : pathInChart 𝓘(ℝ, Fin d → ℂ) J z (s, w) = J s w := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [pathInChart, chartAt_self_eq]
  rfl

/-- The source's form, in any frame. On a vector space the operator of a representative is the
linearised equation exactly when, read in the frame, it is
`ν ↦ ∂ν/∂s + K_{s,t} ∂ν/∂t + (D_ν K_{s,t}) ∂u/∂t`. -/
theorem isFamilyLinearization_iff_flatEquation (r : StripRep d (Fin d → ℂ))
    (K : ℝ → ℝ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    IsFamilyLinearization r K ↔ ∀ ξ ∈ stripSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      r.frame p (familyOperator r K ξ p) =
        IsTransverseStripFamily.flatEquation K r.map (fun q => r.frame q (ξ q)) p := by
  refine forall₂_congr fun ξ _ => forall₂_congr fun p _ => ?_
  rw [frameInChart_model]
  have h1 : (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) (fun s => K s p.2) (r.map p) (p.1, z)) =
      K p.1 p.2 := funext fun z => pathInChart_flat (fun s => K s p.2) _ z _
  have h2 : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) = r.map := by
    funext q
    simp [chartAt_self_eq]
  have h3 : extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p) = r.map p := congrFun h2 p
  rw [h2, h3]
  erw [h1]
  rfl

/-- The constant frame is one in which the operator is the linearised equation. -/
theorem isFamilyLinearization_flatRep (K : ℝ → ℝ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (u : ℝ × ℝ → Fin d → ℂ) : IsFamilyLinearization (IsTransverseStripFamily.flatRep K u) K :=
  (isFamilyLinearization_iff_flatEquation _ K).2 fun ξ hξ p hp =>
    familyOperator_flatRep K u (mem_of_mem_nhds (StripObstruction.strip_mem_nhds hp))
      ((hξ.1.2.1.contDiffAt (StripObstruction.strip_mem_nhds hp)).differentiableAt (by simp))

/-- The source's form. On a vector space a family is transverse when every strip has a frame in
which the equation `ν ↦ ∂ν/∂s + K_{s,t} ∂ν/∂t + (D_ν K_{s,t}) ∂u/∂t` is onto. -/
theorem isTransverseStripFamily_flat_iff
    (K : ℝ → ℝ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (Tα Tβ : Set (Fin d → ℂ)) :
    IsTransverseStripFamily (X := Fin d → ℂ) K Tα Tβ ↔
      ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, ∀ (φ : WhitneyClass Tα Tβ x y),
        ∀ u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x y φ, ∃ r : StripRep d (Fin d → ℂ),
          r.IsOver φ ∧ (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) ∧
          (∀ ξ ∈ stripSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
            r.frame p (familyOperator r K ξ p) =
              IsTransverseStripFamily.flatEquation K r.map (fun q => r.frame q (ξ q)) p) ∧
          SurjOn (familyOperator r K) (stripSections d) (stripTargets d) := by
  simp only [IsTransverseStripFamily, isFamilyLinearization_iff_flatEquation]

end Flat

/-- At the point `(s, t)` the operator applies the structure `K_{s,t}`. -/
theorem familyOperator_time :
    familyOperator ((fun _ => 0, fun _ => ContinuousLinearMap.id ℝ _,
        fun _ => ContinuousLinearMap.id ℝ _, fun _ => 0) : StripRep 1 (Fin 1 → ℂ))
      (fun _ t _ => t • ContinuousLinearMap.id ℝ (Fin 1 → ℂ))
      (fun q _ => (q.2 : ℂ)) (0, 3) = fun _ => (3 : ℂ) := by
  have hp : ((0, 3) : ℝ × ℝ) ∈ strip := ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩
  have hd : fderivWithin ℝ (fun q : ℝ × ℝ => fun _ : Fin 1 => (q.2 : ℂ)) strip (0, 3) =
      ContinuousLinearMap.pi fun _ => Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    (ContinuousLinearMap.pi fun _ : Fin 1 =>
      Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).fderivWithin
      (StripObstruction.uniqueDiffOn_strip _ hp)
  funext k
  simp only [familyOperator, StripRep.operator, if_pos hp, hd]
  show ((0 : ℝ) : ℂ) + (3 : ℝ) • ((1 : ℝ) : ℂ) + 0 = 3
  simp

/-- Example: at the transverse crossing of two lines the standard family is transverse, and the
constant strip is one of its strips. -/
theorem isTransverseStripFamily_crossing :
    IsTransverseStripFamily (fun s _ => standardStructure s) realAxis imaginaryAxis ∧
      (continuationModuli 𝓘(ℝ, Fin 1 → ℂ) (fun s _ => standardStructure s) realAxis imaginaryAxis
        0 0 crossingClass).Nonempty := by
  refine ⟨fun x hx y hy φ u hu => ?_, ⟨ContinuousMap.const _ 0, ?_⟩⟩
  · obtain rfl : x = 0 := funext fun k => Subsingleton.elim k 0 ▸ Complex.ext hx.2 hx.1
    obtain rfl : y = 0 := funext fun k => Subsingleton.elim k 0 ▸ Complex.ext hy.2 hy.1
    replace hu := (ContinuationSanity.continuationModuli_const (I := 𝓘(ℝ, Fin 1 → ℂ))
      standardStructure φ).subset hu
    exact exists_surjOn_operator_crossing rfl rfl φ hu
  · refine (ContinuationSanity.continuationModuli_const (I := 𝓘(ℝ, Fin 1 → ℂ))
      standardStructure crossingClass).superset ?_
    exact ⟨isAlmostComplexPath_standardStructure, isWhitneyDisk_crossing, rfl,
      isHolomorphicDisk_constDisk _ _⟩

/-- Non-example: a line met by itself is not a transverse intersection. -/
theorem not_isTransverseStripFamily_line :
    ¬ IsTransverseStripFamily (fun s _ => standardStructure s) realAxisTorus
      realAxisTorus := by
  intro h
  have h0 : (0 : Fin 1 → ℂ) ∈ realAxisTorus :=
    ⟨0, fun _ => Complex.zero_im, rfl⟩
  exact KnotFilteredSanity.not_isTransverseClass_line
    ((isTransverseStripFamily_const_iff (fun p : Fin 1 → ℂ => p) _ _ _).1 h 0 ⟨h0, h0⟩ 0 ⟨h0, h0⟩
      StripObstruction.lineClass)

/-- Example with two intersection points: between the real axis and the unit circle without `-i`
the standard family is transverse, and the bigon is a strip from `-1` to `1`. -/
theorem isTransverseStripFamily_bigon :
    IsTransverseStripFamily (fun s _ => standardStructure s) realAxisTorus puncturedCircleTorus ∧
      (continuationModuli 𝓘(ℝ, Fin 1 → ℂ) (fun s _ => standardStructure s) realAxisTorus
        puncturedCircleTorus (fun _ => -1) (fun _ => 1)
        (Quot.mk _ ⟨planeDisk bigonDisk, isWhitneyDisk_planeDisk_bigonDisk⟩)).Nonempty :=
  ⟨(isTransverseStripFamily_const_iff (fun p : Fin 1 → ℂ => p) (fun _ => {w | w.im = 0})
      (fun _ => {w | ‖w‖ = 1 ∧ w ≠ -Complex.I}) standardStructure).2
      fun _ hx _ hy φ => FloerTheory.StripExamples.isTransverseClass_bigon hx hy φ,
    planeDisk bigonDisk, (ContinuationSanity.continuationModuli_const standardStructure _).superset
      ⟨isAlmostComplexPath_standardStructure, isWhitneyDisk_planeDisk_bigonDisk, rfl,
        isHolomorphicDisk_planeDisk_bigonDisk⟩⟩

/-- Value: the class of the bigon has Maslov index one, which is the index of the linearised
equation.  In a frame along the bigon the equation is onto, and its solutions are the multiples of
one section. -/
theorem isTransverseStripFamily_bigon_index :
    IsTransverseStripFamily (fun s _ => standardStructure s) realAxisTorus puncturedCircleTorus ∧
      (∀ μ, HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I}) bigonClass μ ↔ μ = 1) ∧
      ∃ r : StripRep 1 (Fin 1 → ℂ), r.IsOver bigonClass ∧
        (∀ p ∈ strip, r.map p = diskExtension (planeDisk bigonDisk) (stripPoint p)) ∧
        IsFamilyLinearization r (fun s _ => standardStructure s) ∧
        SurjOn (familyOperator r fun s _ => standardStructure s) (stripSections 1)
          (stripTargets 1) ∧
        ∃ v ≠ 0, {ξ ∈ stripSections 1 | familyOperator r (fun s _ => standardStructure s) ξ = 0} =
          range fun a : ℝ => a • v := by
  refine ⟨isTransverseStripFamily_bigon.1, hasClassMaslovIndex_bigon_iff bigonClass, bigonRep,
    isSmoothlyOver_bigonRep.1, fun _ hp => (bigonMap_stripPoint hp).symm,
    isLinearization_bigonRep, bigon_rigid.1, bigonVelocity, bigonVelocity_ne_zero, ?_⟩
  ext ξ
  constructor
  · rintro ⟨hξ, h0⟩
    obtain ⟨a, rfl⟩ := bigon_rigid.2 ξ hξ h0
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    refine ⟨(sectionSubmodule 1).smul_mem a bigonVelocity_mem, ?_⟩
    refine ((isLinearMap_operator bigonRep standardStructure).map_smul a
      (⟨bigonVelocity, bigonVelocity_mem⟩ : sectionSubmodule 1)).trans ?_
    exact (congrArg (a • ·) isTranslationVelocity_bigon.2).trans (smul_zero a)

/-- Non-example with two intersection points: when the axis has a second branch through the
origin, the bigon has no frame and the standard family is not transverse, though every strip from
a point to itself is. -/
theorem not_isTransverseStripFamily_spiked :
    ¬ IsTransverseStripFamily (fun s _ => standardStructure s)
      (torus.model (fun p : Fin 1 → ℂ => p)
        fun _ => {w : ℂ | w.im = 0 ∨ w.re = 0 ∧ |w.im| ≤ 1 / 2}) puncturedCircleTorus := by
  intro h
  obtain ⟨φ, hφ⟩ := FloerTheory.StripExamples.not_isTransverseClass_bigon_spiked
  obtain ⟨v, hW⟩ := φ.out
  exact hφ ((isTransverseStripFamily_const_iff (fun p : Fin 1 → ℂ => p) _ _ _).1 h _
    ⟨hW.1 ⟨-Complex.I, by simp⟩ rfl ▸ hW.2.2.1 ⟨-Complex.I, by simp⟩ (by simp) (by simp),
      hW.1 ⟨-Complex.I, by simp⟩ rfl ▸ hW.2.2.2 ⟨-Complex.I, by simp⟩ (by simp) (by simp)⟩ _
    ⟨hW.2.1 ⟨Complex.I, by simp⟩ rfl ▸ hW.2.2.1 ⟨Complex.I, by simp⟩ (by simp) (by simp),
      hW.2.1 ⟨Complex.I, by simp⟩ rfl ▸ hW.2.2.2 ⟨Complex.I, by simp⟩ (by simp) (by simp)⟩ φ)

/-- A family that is not almost complex, at a time other than zero say, has no strip, so nothing is
asked of it. -/
theorem isTransverseStripFamily_of_not_isAlmostComplexFamily {d : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {Tα Tβ : Set X}
    {K : ℝ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hK : ¬ IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) : IsTransverseStripFamily K Tα Tβ :=
  fun _ _ _ _ _ _ hu => absurd hu.1 hK

open FloerTheory.StripExamples (shearDiagram shearMotion) in
/-- Example of a family that depends on the time, with a strip: on the torus diagram of the sphere
the complex structure moved to a sheared one is transverse. -/
theorem isTransverseStripFamily_moving :
    IsTransverseStripFamily shearMotion (torus (range ∘ shearDiagram.lower))
        (torus (range ∘ shearDiagram.upper)) ∧
      shearMotion 0 0 ≠ shearMotion 0 1 ∧
      ∃ (x : shearDiagram.Generator) (φ : WhitneyClass (torus (range ∘ shearDiagram.lower))
          (torus (range ∘ shearDiagram.upper)) x.1 x.1),
        (continuationModuli 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ) shearMotion
          (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper)) x.1 x.1
          φ).Nonempty :=
  ⟨FloerTheory.StripExamples.isRegularStripFamily_shear.1, fun h => zero_ne_one (α := ℝ) (by
      simpa using ShearFamily.shearField_crossing_injective (congrFun h TorusShear.crossing)),
    FloerTheory.StripExamples.exists_shear_strip⟩

theorem mem_extChartAt_source_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {x y : X} (h : x = y) :
    y ∈ (extChartAt 𝓘(ℝ, E) x).source := by
  subst h
  exact mem_extChartAt_source x

/-- In dimension zero every family is transverse. -/
theorem isTransverseStripFamily_point {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin 0 → ℂ) X] [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ X] [Subsingleton X]
    (K : ℝ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)
    {Tα Tβ : Set X} (ha : Tα = univ) (hb : Tβ = univ) :
    IsTransverseStripFamily K Tα Tβ := by
  subst ha hb
  intro x _ y _ φ u hu
  obtain ⟨-, hW, hq, -⟩ := hu
  have : Subsingleton ((Fin 0 → ℂ) →L[ℝ] Fin 0 → ℂ) :=
    ⟨fun f g => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩
  have hend : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton F]
      (f : ℝ × ℝ → F) (l : ℝ → F) (σ : ℤˣ), ConvergesAtEnd f l σ := fun F _ _ _ f l σ n =>
    ⟨1, one_pos, 0, 0, fun p _ _ => by simp [Subsingleton.elim (fun q => f q - l q.1) 0]⟩
  refine ⟨(fun _ => x, fun _ => 0, fun _ => 0, fun _ => 0),
    ⟨⟨u, hW, hq, fun _ _ => Subsingleton.elim _ _⟩,
      fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_, contDiffOn_const,
      fun t => ⟨?_, ?_⟩, ?_, ?_⟩, fun _ _ => Subsingleton.elim _ _, fun _ _ _ _ =>
        Subsingleton.elim (α := Fin 0 → ℂ) _ _,
      fun g hg => ⟨0, ⟨⟨fun _ _ => rfl, contDiffOn_const, fun n => ⟨1, one_pos, 0, fun p _ => by
        simp⟩⟩, fun _ => ⟨fun k => k.elim0, fun k => k.elim0⟩⟩, Subsingleton.elim _ _⟩⟩
  · exact ContMDiff.contMDiffOn fun z => contMDiffAt_const.congr_of_eventuallyEq
      (.of_forall fun w => (Bundle.TotalSpace.ext (Subsingleton.elim _ _)
        (heq_of_eq (Subsingleton.elim (α := Fin 0 → ℂ) _ _)) :
          _ = (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, Fin 0 → ℂ) X)))
  iterate 2
    exact Subset.antisymm (fun v _ => ⟨fun _ => x, contMDiff_const, subset_univ _,
      Subsingleton.elim _ _, Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩)
      fun v _ => ⟨0, fun k => k.elim0, Subsingleton.elim _ _⟩
  iterate 2
    exact ⟨fun _ => 0, fun _ => 0, fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      contDiffOn_const, ⟨0, fun p _ _ => mem_extChartAt_source_of_eq (Subsingleton.elim _ _)⟩,
      hend _ _ _ _, hend _ _ _ _, hend _ _ _ _⟩

/-- The frame is no choice: of two linearisations along one map, if one is onto then so is the
other. -/
theorem surjOn_familyOperator_of_map_eq {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
    {φ : WhitneyClass Tα Tβ x y} {r r' : StripRep d X}
    {K : ℝ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    (hm : ∀ p ∈ strip, r'.map p = r.map p) (hl : IsFamilyLinearization r K)
    (hl' : IsFamilyLinearization r' K)
    (hs : SurjOn (familyOperator r K) (stripSections d) (stripTargets d)) :
    SurjOn (familyOperator r' K) (stripSections d) (stripTargets d) :=
  (FloerTheory.StripFrames.surjOn_familyOperator_iff hr hr' hm hK hl hl').1 hs

/-- Transversality asks that every strip has a linearisation and that in every frame it is onto. -/
theorem isTransverseStripFamily_iff_forall {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
    {K : ℝ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} :
    IsTransverseStripFamily K Tα Tβ ↔
      ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, ∀ (φ : WhitneyClass Tα Tβ x y),
        ∀ u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x y φ,
          (∃ r : StripRep d X, r.IsOver φ ∧
            (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) ∧ IsFamilyLinearization r K) ∧
          ∀ r : StripRep d X, r.IsOver φ →
            (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) → IsFamilyLinearization r K →
              SurjOn (familyOperator r K) (stripSections d) (stripTargets d) :=
  FloerTheory.StripFrames.isTransverseStripFamily_iff_forall

/-- Along the strip that moves on the real axis in the time, in the constant frame, a structure
that multiplies by the real coordinate gives the potential `ξ ↦ Re ξ`, its derivative. -/
theorem isFamilyLinearization_growing : ∀ r : StripRep 1 (Fin 1 → ℂ),
    r = ((fun p _ => (p.2 : ℂ), fun _ => ContinuousLinearMap.id ℝ _,
        fun _ => ContinuousLinearMap.id ℝ _, fun _ => ContinuousLinearMap.pi fun _ =>
          Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.proj 0))) :
        StripRep 1 (Fin 1 → ℂ)) →
      IsFamilyLinearization r
        (fun _ _ (x : Fin 1 → ℂ) => (x 0).re • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) := by
  intro r hr ξ hξ p hp
  have hn : strip ∈ nhds p := StripObstruction.strip_mem_nhds hp
  let L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
    (Complex.reCLM.comp (ContinuousLinearMap.proj 0)).smulRight (ContinuousLinearMap.id ℝ _)
  let w : ℝ × ℝ →L[ℝ] (Fin 1 → ℂ) :=
    ContinuousLinearMap.pi fun _ => Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hJ : (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ)
      ((fun _ x => (x 0).re • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) :
        EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) (w p) (p.1, z)) = ⇑L :=
    funext fun z => ContinuousLinearMap.ext fun v => by
      simp [pathInChart, chartAt_self_eq, L]
      rfl
  have hu : (fun q => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (w p) (w q)) = ⇑w := by
    funext q
    simp [chartAt_self_eq]
  simp only [familyOperator, StripRep.operator, if_pos (mem_of_mem_nhds hn),
    frameInChart_eq_line, fderivWithin_of_mem_nhds hn]
  subst hr
  show _ = fderiv ℝ ξ p (1, 0) + (w p 0).re • fderiv ℝ ξ p (0, 1) +
    fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ)
      ((fun _ x => (x 0).re • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) :
        EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) (w p) (p.1, z))
      (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (w p) (w p)) (ξ p)
      (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (w p) (w q)) p (0, 1))
  rw [hJ, hu, L.fderiv, w.fderiv]
  funext k
  simp [L, w, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
    Subsingleton.elim k 0]
  rfl

/-- When the structure grows with the time too, coefficient and derivative are those of the time
of the point. -/
theorem isFamilyLinearization_timeGrowing : ∀ r : StripRep 1 (Fin 1 → ℂ),
    r = ((fun p _ => (p.2 : ℂ), fun _ => ContinuousLinearMap.id ℝ _,
      fun _ => ContinuousLinearMap.id ℝ _, fun p => p.2 • ContinuousLinearMap.pi fun _ =>
        Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.proj 0))) :
      StripRep 1 (Fin 1 → ℂ)) →
      IsFamilyLinearization r
        (fun _ t (x : Fin 1 → ℂ) => (t * (x 0).re) • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) :=
  FloerTheory.StripFrames.isFamilyLinearization_timeGrowing

section Twisted

open FloerTheory.ContactIndependence.TwistedBigon

/-- The bigon times zero is a holomorphic disk in the plane of dimension two. -/
theorem isHolomorphicDisk_twisted :
    IsHolomorphicDisk 𝓘(ℝ, Fin 2 → ℂ) (complexStructurePath (Fin 2 → ℂ)) disk := by
  obtain ⟨hsm, heq⟩ := isHolomorphicDisk_planeDisk_bigonDisk
  let L : (Fin 1 → ℂ) →L[ℝ] (Fin 2 → ℂ) := inFirst.comp (ContinuousLinearMap.proj 0)
  have hext : diskExtension disk = L ∘ diskExtension (planeDisk bigonDisk) :=
    funext diskExtension_disk
  refine ⟨?_, fun z hz => ?_⟩
  · rw [hext]
    exact contMDiffOn_iff_contDiffOn.2
      (L.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 hsm))
  have hd : DifferentiableAt ℝ (diskExtension (planeDisk bigonDisk)) z :=
    (((contMDiffOn_iff_contDiffOn.1 hsm) z hz).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hm : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) (diskExtension disk) z v =
      L (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (diskExtension (planeDisk bigonDisk)) z v) := fun v => by
    rw [hext, mfderiv_eq_fderiv, mfderiv_eq_fderiv]
    exact DFunLike.congr_fun (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv v
  rw [hm, hm, heq z hz]
  funext k
  fin_cases k
  · rfl
  · exact (mul_zero Complex.I).symm

/-- The two lines of the frame along the bigon times zero solve the equation of their zeroth-order
terms. -/
theorem framePair_equation {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) (k : Fin 2) :
    DifferentiableAt ℝ (fun q => framePair q k) p ∧
      fderiv ℝ (fun q => framePair q k) p (1, 0) +
        Complex.I * fderiv ℝ (fun q => framePair q k) p (0, 1) =
      framePair p k * diagonalPair p.2 k := by
  obtain ⟨hd, he⟩ := bigonFrame_equation hp
  have hF := bigonFrame_ne_zero hp
  fin_cases k
  · exact ⟨hd, by simpa [framePair, diagonalPair, mul_comm] using he⟩
  · have hinv : HasFDerivAt (fun q => (bigonFrame q)⁻¹)
        ((-(bigonFrame p ^ 2)⁻¹) • fderiv ℝ bigonFrame p) p :=
      (((hasDerivAt_inv hF).hasFDerivAt.restrictScalars ℝ).comp p hd.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [mul_comm])
    refine ⟨hinv.differentiableAt, ?_⟩
    show fderiv ℝ (fun q => (bigonFrame q)⁻¹) p (1, 0) +
      Complex.I * fderiv ℝ (fun q => (bigonFrame q)⁻¹) p (0, 1) = _
    rw [hinv.fderiv]
    simp [framePair, diagonalPair]
    field_simp
    linear_combination -he

/-- In that frame the operator of the standard structure is the constant one with its potential. -/
theorem familyOperator_twisted (γ : ℝ × ℝ → ℝ) :
    familyOperator (rep γ) (fun s _ => complexStructurePath (Fin 2 → ℂ) s) =
      modelOperator (potentialWith γ) := by
  funext ξ p
  refine (congrFun (congrFun (operator_eq_fieldOperator (rep γ) _) ξ) p).trans ?_
  by_cases hp : p ∈ HeegaardFloer.strip
  · rw [fieldOperator_apply _ _ _ hp,
      show modelOperator (potentialWith γ) ξ p = _ from fieldOperator_apply _ _ _ hp]
    congr 2
    funext k
    have := framePair_ne_zero hp k
    show (framePair p k)⁻¹ * (Complex.I *
      (framePair p k * fderivWithin ℝ ξ HeegaardFloer.strip p (0, 1) k)) =
        Complex.I * fderivWithin ℝ ξ HeegaardFloer.strip p (0, 1) k
    field_simp
  · rw [fieldOperator_of_notMem _ _ _ hp,
      show modelOperator (potentialWith γ) ξ p = _ from fieldOperator_of_notMem _ _ _ hp]

/-- With the potential of the frame it is the linearised equation. -/
theorem isFamilyLinearization_twisted :
    IsFamilyLinearization (rep 0) (fun s _ => complexStructurePath (Fin 2 → ℂ) s) := by
  refine (isFamilyLinearization_iff_flatEquation (rep 0) fun _ _ _ => Gauge.mulI 2).2
    fun ξ hξ p hp => ?_
  have hn := StripObstruction.strip_mem_nhds hp
  have hps := mem_of_mem_nhds hn
  have hd : DifferentiableAt ℝ ξ p :=
    (hξ.1.2.1.contDiffAt hn).differentiableAt (by simp)
  have hk : ∀ k v, fderiv ℝ (fun q => mulPair (framePair q) (ξ q)) p v k =
      framePair p k * fderiv ℝ ξ p v k + ξ p k * fderiv ℝ (fun q => framePair q k) p v := by
    intro k v
    have h1 : ∀ k, HasFDerivAt (fun q => framePair q k * ξ q k) (framePair p k •
        (ContinuousLinearMap.proj k).comp (fderiv ℝ ξ p) +
          ξ p k • fderiv ℝ (fun q => framePair q k) p) p := fun k =>
      (framePair_equation hps k).1.hasFDerivAt.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) k).hasFDerivAt.comp p
          hd.hasFDerivAt)
    rw [show fderiv ℝ (fun q => mulPair (framePair q) (ξ q)) p = _ from
      (hasFDerivAt_pi.2 h1).fderiv]
    rfl
  rw [show familyOperator (rep 0) (fun _ _ _ => Gauge.mulI 2) =
    modelOperator (potentialWith 0) from familyOperator_twisted 0,
    show modelOperator (potentialWith 0) ξ p = _ from fieldOperator_apply _ _ _ hps,
    fderivWithin_of_mem_nhds hn]
  funext k
  have he := (framePair_equation hps k).2
  show framePair p k * (fderiv ℝ ξ p (1, 0) k + Complex.I * fderiv ℝ ξ p (0, 1) k +
    potentialWith 0 p (ξ p) k) = fderiv ℝ (fun q => mulPair (framePair q) (ξ q)) p (1, 0) k +
      Complex.I * fderiv ℝ (fun q => mulPair (framePair q) (ξ q)) p (0, 1) k +
        fderiv ℝ (fun _ : Fin 2 → ℂ => Gauge.mulI 2) ((rep 0).map p) _ _ k
  rw [fderiv_const_apply, hk, hk]
  simp [potentialWith]
  linear_combination -(ξ p k) * he

/-- The linearised equation along the bigon times zero is not onto. -/
theorem not_surjOn_twisted :
    ¬ SurjOn (modelOperator (potentialWith 0)) (stripSections 2) (stripTargets 2) := by
  intro hs
  let ρ : ContDiffBump ((1 / 2, 0) : ℝ × ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨ξ, hξ, he⟩ := hs (indicator_mem_stripTargets
    (g := fun p => ρ p • ![0, -Complex.I]) (ρ.hasCompactSupport.smul_right)
    (ρ.contDiff.smul contDiff_const))
  refine one_ne_zero (α := ℝ) (eq_zero_of_coupled (isRapid_coordinate hξ.1 1)
    (fun t => ⟨(hξ.2 t).1 1, (hξ.2 t).2 1⟩) ρ.continuous.continuousOn (fun p _ => ρ.nonneg)
    (fun s hs => ρ.pos_of_mem_ball ?_) (fun p hp => ?_))
  · rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by simp [ρ]⟩
  · have hd : ∀ v, fderivWithin ℝ (fun q => ξ q 1) HeegaardFloer.strip p v =
        fderivWithin ℝ ξ HeegaardFloer.strip p v 1 :=
      DFunLike.congr_fun
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt
          |>.comp_hasFDerivWithinAt p
            (hξ.1.2.1.differentiableOn (by simp) p hp).hasFDerivWithinAt
          |>.fderivWithin (StripObstruction.uniqueDiffOn_strip p hp))
    have h := congrFun (congrFun he p) 1
    rw [show modelOperator (potentialWith 0) ξ p = _ from fieldOperator_apply _ _ _ hp,
      indicator_of_mem hp] at h
    simp only [modeOperator, dsWithin, dtWithin, hd]
    simp [potentialWith, diagonalPair] at h ⊢
    linear_combination -Complex.I * h + (fderivWithin ℝ ξ HeegaardFloer.strip p (0, 1) 1 -
      bigonFun p.2 * ξ p 1 + ρ p) * Complex.I_mul_I

/-- Non-example in which only the equation tells. In the plane of dimension two let the first set be
the real points and the second the cylinder over the unit circle without `-i` whose line turns, at
`z` the line `i z⁻¹ ℝ`. Along the bigon times zero the linearised equation is not onto, although
with another term of order zero the operator would be: its index is zero. -/
theorem not_isTransverseStripFamily_twisted :
    ¬ IsTransverseStripFamily (d := 2) (fun s _ => complexStructurePath (Fin 2 → ℂ) s)
      {w : Fin 2 → ℂ | (w 0).im = 0 ∧ (w 1).im = 0}
      {w : Fin 2 → ℂ | ‖w 0‖ = 1 ∧ w 0 ≠ -Complex.I ∧ (w 1 * w 0).re = 0} := by
  intro h
  have hu : disk ∈ continuationModuli 𝓘(ℝ, Fin 2 → ℂ)
      (fun s _ => complexStructurePath (Fin 2 → ℂ) s) realPlane twistedCylinder
      (startPoint : Fin 2 → ℂ) endPoint discClass :=
    (ContinuationSanity.continuationModuli_const _ _).superset
      ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, isWhitneyDisk_disk, rfl,
        isHolomorphicDisk_twisted⟩
  obtain ⟨r, hr, hm, hl, hs⟩ := h _ startPoint.2 _ endPoint.2 discClass disk hu
  refine not_surjOn_twisted (familyOperator_twisted 0 ▸
    surjOn_familyOperator_of_map_eq hu.1 hr (isOver_rep contDiffOn_const fun _ _ => rfl)
      (fun p hp => ?_) hl isFamilyLinearization_twisted hs)
  rw [hm p hp, diskExtension_disk, bigonMap_stripPoint hp]
  rfl

end Twisted

end FloerAnalysis.StripTransversalitySanity

end
