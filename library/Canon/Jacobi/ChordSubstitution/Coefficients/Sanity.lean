/-
Tests for the change of coefficients of series of Jacobi diagrams on the circle.
-/
import Canon.Jacobi.ChordSubstitution.Coefficients
import Canon.Lemmas.StatementNotions.Jacobi.StrutBubble
import Canon.Lemmas.StatementNotions.Jacobi.TwoChordSeries
import Canon.Lemmas.Jacobi.ChordSubstitution.RealSeries
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.StatementNotions.BaseChangeInjective
import Mathlib.Data.Complex.Basic

/-!
# Tests for the change of coefficients of series

* the identity of the ring gives the identity, composites composites, and a homomorphism of
  fields an injective map;
* a chord goes to the same chord, the real anomaly to the complex one, products to products;
* in every degree a single diagram goes to the same diagram, and this determines the map;
* two chords go to two chords: no sign, normalisation or truncation by the degree;
* `i` times a chord is not the image of a real series.
-/

noncomputable section

namespace StatementNotions.CoefficientsSanity

open Jacobi StrutBubble TwoChordSeries
open SkeinStructure.LoopExpansion (baseChange baseChange_of)

/-- The identity of the coefficients gives the identity. -/
theorem circleSeriesBaseChange_id {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x : GradedCompletion (TangleSpace.degreePart R fun _ : Unit => SiteKind.circle)) :
    circleSeriesBaseChange (RingHom.id R) x = x := by
  refine GradedCompletion.ext fun d => ?_
  change PowerSeries.coeff d (PowerSeries.mk fun d =>
    baseChange (RingHom.id R) _ (GradedCompletion.component _ d x)) = _
  rw [PowerSeries.coeff_mk]
  generalize GradedCompletion.component _ d x = a
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hof D => rw [baseChange_of]
  | hadd a b ha hb => rw [map_add, ha, hb]
  | hsmul r a ha => rw [map_smulₛₗ, ha, RingHom.id_apply]

/-- Two changes of coefficients compose to the change along the composite. -/
theorem circleSeriesBaseChange_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Invertible (2 : R)] [Invertible (2 : S)] [Invertible (2 : T)] (φ : R →+* S) (ψ : S →+* T)
    (x : GradedCompletion (TangleSpace.degreePart R fun _ : Unit => SiteKind.circle)) :
    circleSeriesBaseChange ψ (circleSeriesBaseChange φ x) =
      circleSeriesBaseChange (ψ.comp φ) x := by
  refine GradedCompletion.ext fun d => ?_
  change PowerSeries.coeff d (PowerSeries.mk fun d =>
      baseChange ψ (fun _ : Unit => SiteKind.circle) (PowerSeries.coeff d (PowerSeries.mk fun d =>
        baseChange φ (fun _ : Unit => SiteKind.circle) (GradedCompletion.component _ d x)))) =
    PowerSeries.coeff d (PowerSeries.mk fun d =>
      baseChange (ψ.comp φ) (fun _ : Unit => SiteKind.circle) (GradedCompletion.component _ d x))
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  generalize GradedCompletion.component _ d x = a
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hof D => rw [baseChange_of, baseChange_of, baseChange_of]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smulₛₗ, ha, RingHom.comp_apply]

/-- Between fields the map is injective. -/
theorem circleSeriesBaseChange_injective {F L : Type*} [Field F] [CharZero F] [Field L]
    [CharZero L] (φ : F →+* L) : Function.Injective (circleSeriesBaseChange φ) := by
  refine fun x y h => GradedCompletion.ext fun d => baseChange_injective φ _ ?_
  have e := congrArg (GradedCompletion.component _ d) h
  simpa [circleSeriesBaseChange] using e

/-- A chord goes to the same chord. -/
theorem circleSeriesBaseChange_chord :
    GradedCompletion.component _ 1
        (circleSeriesBaseChange Complex.ofRealHom (oneChordSeries ℝ)) =
      GradedCompletion.component _ 1 (oneChordSeries ℂ) := by
  change PowerSeries.coeff 1 (PowerSeries.mk fun d =>
      baseChange Complex.ofRealHom _ (GradedCompletion.component _ d (oneChordSeries ℝ))) = _
  rw [PowerSeries.coeff_mk, component_one_oneChordSeries, component_one_oneChordSeries,
    baseChange_of]

/-- The real anomaly goes to the complex one. -/
theorem circleSeriesBaseChange_bottTaubesAnomaly :
    circleSeriesBaseChange (algebraMap ℝ ℂ) (bottTaubesAnomaly ℝ) = bottTaubesAnomaly ℂ := by
  refine GradedCompletion.ext fun d => ?_
  change PowerSeries.coeff d (PowerSeries.mk fun d =>
      baseChange (algebraMap ℝ ℂ) _ (GradedCompletion.component _ d (bottTaubesAnomaly ℝ))) =
    PowerSeries.coeff d (PowerSeries.mk (bottTaubesAnomalyTerm ℂ))
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine Eq.trans ?_ (closedOfReal_bottTaubesAnomalyTerm ℂ d)
  change baseChange (algebraMap ℝ ℂ) (fun _ : Unit => SiteKind.circle)
    (PowerSeries.coeff d (PowerSeries.mk (bottTaubesAnomalyTerm ℝ))) = _
  rw [PowerSeries.coeff_mk]
  rfl

/-- The change from real to complex coefficients respects the product. -/
theorem circleSeriesBaseChange_mul
    (x y : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle)) :
    circleSeriesBaseChange (algebraMap ℝ ℂ) (x * y) =
      circleSeriesBaseChange (algebraMap ℝ ℂ) x * circleSeriesBaseChange (algebraMap ℝ ℂ) y := by
  refine GradedCompletion.ext fun d => ?_
  have h : ∀ (e : ℕ) (z : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle)),
      GradedCompletion.component _ e (circleSeriesBaseChange (algebraMap ℝ ℂ) z) =
        closedOfReal ℂ (GradedCompletion.component _ e z) := fun e z => by
    change PowerSeries.coeff e (PowerSeries.mk fun d =>
      baseChange (algebraMap ℝ ℂ) (fun _ : Unit => SiteKind.circle)
        (GradedCompletion.component _ d z)) = _
    rw [PowerSeries.coeff_mk]
    rfl
  rw [h, GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_mul, h, h]

/-- The term of each degree is changed diagram by diagram. -/
theorem component_circleSeriesBaseChange {R S : Type*} [CommRing R] [CommRing S]
    [Invertible (2 : R)] [Invertible (2 : S)] (φ : R →+* S) (d : ℕ)
    (x : GradedCompletion (TangleSpace.degreePart R fun _ : Unit => SiteKind.circle)) :
    GradedCompletion.component _ d (circleSeriesBaseChange φ x) =
      baseChange φ (fun _ : Unit => SiteKind.circle) (GradedCompletion.component _ d x) := by
  simp [circleSeriesBaseChange]

/-- A diagram of any degree, alone in a series, goes to the same diagram alone. -/
theorem circleSeriesBaseChange_ofHomogeneous {R S : Type*} [CommRing R] [CommRing S]
    [Invertible (2 : R)] [Invertible (2 : S)] (φ : R →+* S) {d : ℕ} (D : TangleDiagram Unit)
    (hD : D.degree = d) :
    circleSeriesBaseChange φ (GradedCompletion.ofHomogeneous
        (TangleSpace.degreePart R fun _ : Unit => SiteKind.circle) d
        ⟨TangleSpace.of R _ D, Submodule.subset_span ⟨D, hD, rfl⟩⟩) =
      GradedCompletion.ofHomogeneous (TangleSpace.degreePart S fun _ : Unit => SiteKind.circle) d
        ⟨TangleSpace.of S _ D, Submodule.subset_span ⟨D, hD, rfl⟩⟩ := by
  refine GradedCompletion.ext fun e => ?_
  rw [component_circleSeriesBaseChange]
  rw [GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous]
  split_ifs
  · exact baseChange_of φ _ D
  · exact map_zero _

/-- The values on single diagrams determine the map among the semilinear maps whose term of each
degree depends on that term alone. -/
theorem eq_circleSeriesBaseChange {R S : Type*} [CommRing R] [CommRing S]
    [Invertible (2 : R)] [Invertible (2 : S)] (φ : R →+* S)
    (F : GradedCompletion (TangleSpace.degreePart R fun _ : Unit => SiteKind.circle) →ₛₗ[φ]
      GradedCompletion (TangleSpace.degreePart S fun _ : Unit => SiteKind.circle))
    (hdeg : ∀ d x y, GradedCompletion.component _ d x = GradedCompletion.component _ d y →
      GradedCompletion.component _ d (F x) = GradedCompletion.component _ d (F y))
    (hval : ∀ (d : ℕ) (D : TangleDiagram Unit) (hD : D.degree = d),
      GradedCompletion.component _ d (F (GradedCompletion.ofHomogeneous
          (TangleSpace.degreePart R fun _ : Unit => SiteKind.circle) d
          ⟨TangleSpace.of R _ D, Submodule.subset_span ⟨D, hD, rfl⟩⟩)) =
        TangleSpace.of S (fun _ : Unit => SiteKind.circle) D) :
    F = circleSeriesBaseChange φ := by
  refine LinearMap.ext fun x => GradedCompletion.ext fun d => ?_
  rw [hdeg d x (GradedCompletion.ofHomogeneous
      (TangleSpace.degreePart R fun _ : Unit => SiteKind.circle) d ⟨_, x.2 d⟩)
    (GradedCompletion.component_ofHomogeneous_self
      (𝒜 := TangleSpace.degreePart R fun _ : Unit => SiteKind.circle) d ⟨_, x.2 d⟩).symm]
  rw [component_circleSeriesBaseChange]
  suffices H : ∀ (a : ClosedSpace R)
      (ha : a ∈ TangleSpace.degreePart R (fun _ : Unit => SiteKind.circle) d),
      GradedCompletion.component _ d (F (GradedCompletion.ofHomogeneous _ d ⟨a, ha⟩)) =
        baseChange φ (fun _ : Unit => SiteKind.circle) a from H _ (x.2 d)
  intro a ha
  let G := GradedCompletion.ofHomogeneous
    (TangleSpace.degreePart R fun _ : Unit => SiteKind.circle) d
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨D, hD, rfl⟩ := h
    exact (hval d D hD).trans (baseChange_of φ _ D).symm
  | zero => exact (congrArg _ (congrArg F G.map_zero)).trans (by simp)
  | add a b ha hb iha ihb =>
    refine (congrArg _ (congrArg F (G.map_add ⟨a, ha⟩ ⟨b, hb⟩))).trans ?_
    rw [map_add, map_add, map_add, iha, ihb]
  | smul r a ha iha =>
    refine (congrArg _ (congrArg F (G.map_smul r ⟨a, ha⟩))).trans ?_
    rw [map_smulₛₗ, map_smul, map_smulₛₗ, iha]

/-- Two chords go to two chords: no sign, factor or cut depends on the degree. -/
theorem circleSeriesBaseChange_twoChords :
    GradedCompletion.component _ 2
        (circleSeriesBaseChange Complex.ofRealHom (twoChordSeries ℝ)) =
      GradedCompletion.component _ 2 (twoChordSeries ℂ) := by
  rw [component_circleSeriesBaseChange]
  rw [TwoChordSeries.component_two, TwoChordSeries.component_two, baseChange_of]

/-- The imaginary multiple of a chord comes from no real series. -/
theorem smul_I_chordSeries_notMem_range :
    Complex.I • oneChordSeries ℂ ∉ Set.range (circleSeriesBaseChange Complex.ofRealHom) := by
  rintro ⟨x, hx⟩
  have key : ∀ a : ClosedSpace ℝ,
      TangleSpace.vertexFree ℂ (fun _ : Unit => SiteKind.circle) 2
          (baseChange Complex.ofRealHom (fun _ : Unit => SiteKind.circle) a) =
        (TangleSpace.vertexFree ℝ (fun _ : Unit => SiteKind.circle) 2 a : ℂ) := fun a => by
    induction a using TangleSpace.induction_on with
    | h0 => simp
    | hof D =>
      rw [baseChange_of, TangleSpace.vertexFree_of, TangleSpace.vertexFree_of]
      split_ifs <;> simp
    | hadd a b ha hb => simp [map_add, ha, hb]
    | hsmul r a ha => simp [map_smulₛₗ, ha]
  have e := congrArg (fun y => TangleSpace.vertexFree ℂ (fun _ : Unit => SiteKind.circle) 2
    (GradedCompletion.component _ 1 y)) hx
  have e' : ((TangleSpace.vertexFree ℝ (fun _ : Unit => SiteKind.circle) 2
      (GradedCompletion.component _ 1 x) : ℝ) : ℂ) = Complex.I := by
    rw [← key]
    refine Eq.trans ?_ (e.trans ?_)
    · simp [circleSeriesBaseChange]
    · simp only [map_smul, smul_eq_mul]
      rw [component_one_oneChordSeries, TangleSpace.vertexFree_of, if_pos (by decide), mul_one]
  simpa using congrArg Complex.im e'

end StatementNotions.CoefficientsSanity

end
