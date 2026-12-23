import Canon.Export.Skein.EndStateSum
import Canon.Export.Skein.VerticalLift
import Canon.Lemmas.Export.Skein.CrossingCurves
import Canon.Lemmas.Export.Skein.DiagramHeights
import Canon.Lemmas.Export.Skein.VerticalLift
import Canon.Lemmas.Skein.CircleBandPair
import Canon.Lemmas.Skein.DiagramClass.ReturnArch
import Canon.Lemmas.Skein.EdgeStateSum
import Canon.Lemmas.Skein.ReturnArc
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Skein.VerticalArc.Sanity

/-!
# Tests for shadows, isotopy invariants and vertical lifts

* The cylinder over the unit circle and the standard trivial arc of the half-plane are vertical
  lifts, with the circle and the parabola as shadows; the empty tangle is the empty lift.
* The band over the figure eight is a lift of that curve, with an upper and a lower strand over the
  double point.
* In a lift of closed curves one strand is the upper one at every double point, and the curves with
  their upper strands determine the tangle up to isotopy.
* Over disjoint simple curves the diagram has no crossing: the lifts are exactly the bands over
  the curves, and over each point their heights form an interval.
* Touching circles, three circles through one point, an arc whose ends meet on the boundary and a
  curve that stops are no diagrams, though stated tangles stand over them.
* The sum of the states of the ends and the class in the stated skein module are isotopy
  invariants: isotopies keep the states and the order of the ends.  Membership of a given point is
  no invariant.
-/

namespace Export.VerticalLiftSanity

open Skein Set
open Skein.HomotopicMulticurves (MarkedCurve.domain)
open scoped Manifold ContDiff

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

omit [IsManifold I ∞ S] in
/-- The empty tangle has empty shadow. -/
theorem tangleShadow_empty {X : Set S} {L : Type*} :
    tangleShadow (StatedTangle.empty I X L) = ∅ :=
  image_empty _

/-- The empty tangle is the lift of the empty diagram. -/
theorem isVerticalLift_empty (y : Fin 0 → ℝ → S) :
    IsVerticalLift (StatedTangle.empty I (I.boundary S) ℤˣ) (fun i => i.elim0) y :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, 1, one_pos, fun i => i.elim0, by
    simp [StatedTangle.empty]⟩

/-- The shadow of a vertical lift is the union of its curves. -/
theorem tangleShadow_eq {T : StatedSurfaceTangle I S} {n : ℕ} {loop : Fin n → Bool}
    {y : Fin n → ℝ → S} (h : IsVerticalLift T loop y) :
    tangleShadow T = ⋃ i, y i '' MarkedCurve.domain (loop i) := by
  obtain ⟨-, -, η, r, -, -, hT⟩ := h
  rw [tangleShadow, hT, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [image_image]
  ext z
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, -⟩, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(t, 0), ⟨ht, by norm_num⟩, rfl⟩

/-- Over disjoint simple curves a lift has no crossing: the heights over a point form an
interval. -/
theorem ordConnected_fibre {T : StatedSurfaceTangle I S} {n : ℕ} {loop : Fin n → Bool}
    {y : Fin n → ℝ → S} (h : IsVerticalLift T loop y)
    (hinj : ∀ i, ∀ s ∈ MarkedCurve.domain (loop i), ∀ j, ∀ t ∈ MarkedCurve.domain (loop j),
      y i s = y j t → i = j ∧ (s = t ∨ loop i = true ∧ ∃ z : ℤ, t = s + z)) (z : S) :
    {a : ℝ | (z, a) ∈ T.1.1}.OrdConnected := by
  obtain ⟨-, -, η, r, hr, hη, hT⟩ := h
  refine ⟨fun a ha b hb c hc => ?_⟩
  rw [mem_ofPred_eq, hT, mem_iUnion] at ha hb ⊢
  obtain ⟨i, ⟨t, s⟩, ⟨ht, hs⟩, hi⟩ := ha
  obtain ⟨j, ⟨t', s'⟩, ⟨ht', hs'⟩, hj⟩ := hb
  have e : y i t = y j t' := (congrArg Prod.fst hi).trans (congrArg Prod.fst hj).symm
  obtain ⟨rfl, htt⟩ := hinj i t ht j t' ht' e
  have ea : η i t + r * s = a := congrArg Prod.snd hi
  have eb : η i t' + r * s' = b := congrArg Prod.snd hj
  have hh : η i t' = η i t := by
    rcases htt with rfl | ⟨hl, k, rfl⟩
    · rfl
    · have := ((hη i).2 hl).int_mul k t
      simpa using this
  have hz : y i t = z := congrArg Prod.fst hi
  refine ⟨i, (t, (c - η i t) / r), ⟨ht, ?_⟩, Prod.ext hz ?_⟩
  · rw [mem_Icc, le_div_iff₀ hr, div_le_iff₀ hr]
    constructor <;> nlinarith [hc.1, hc.2, hs.1, hs.2, hs'.1, hs'.2]
  · show η i t + r * ((c - η i t) / r) = c
    field_simp
    ring

/-- Over disjoint simple curves the lifts are the bands of one width over smooth immersed
curves. -/
theorem isVerticalLift_iff_of_injective {T : StatedSurfaceTangle I S} {n : ℕ}
    {loop : Fin n → Bool} {y : Fin n → ℝ → S}
    (hinj : ∀ i, ∀ s ∈ MarkedCurve.domain (loop i), ∀ j, ∀ t ∈ MarkedCurve.domain (loop j),
      y i s = y j t → i = j ∧ (s = t ∨ loop i = true ∧ ∃ z : ℤ, t = s + z)) :
    IsVerticalLift T loop y ↔
      (∀ i, ContMDiffOn 𝓘(ℝ) I ∞ (y i) (MarkedCurve.domain (loop i)) ∧
        (∀ t ∈ MarkedCurve.domain (loop i),
          mfderivWithin 𝓘(ℝ) I (y i) (MarkedCurve.domain (loop i)) t ≠ 0) ∧
        (loop i = true → Function.Periodic (y i) 1)) ∧
      ∃ (η : Fin n → ℝ → ℝ) (r : ℝ), 0 < r ∧
        (∀ i, ContDiffOn ℝ ∞ (η i) (MarkedCurve.domain (loop i)) ∧
          (loop i = true → Function.Periodic (η i) 1)) ∧
        T.1.1 = ⋃ i, verticalBand (y i) (η i) r '' (MarkedCurve.domain (loop i) ×ˢ Icc (-1) 1) :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨h1, _, _, hr, hη, hT⟩ =>
    isVerticalLift_of_crossingless h1 hinj hr hη hT⟩

/-- A constant is an isotopy invariant. -/
theorem isIsotopyInvariant_const {A : Type*} (a : A) :
    IsIsotopyInvariant fun _ : StatedSurfaceTangle I S => a :=
  fun _ _ _ => rfl

/-- Composing an isotopy invariant with a map gives one. -/
theorem isIsotopyInvariant_comp {A B : Type*} {f : StatedSurfaceTangle I S → A}
    (h : IsIsotopyInvariant f) (g : A → B) : IsIsotopyInvariant (g ∘ f) :=
  fun T T' hT => congrArg g (h T T' hT)

/-- **The sum of the states of the ends is an isotopy invariant.** -/
theorem isIsotopyInvariant_endStateSum [T2Space S] :
    IsIsotopyInvariant fun T : StatedSurfaceTangle I S => endStateSum T univ := by
  classical
  intro T T' h
  simp only [endStateSum, StatedTangle.card_sub_card_eq_stateSum]
  exact h.stateSum_eq fun _ _ _ => subset_univ _

/-- **The class in the stated skein module is an isotopy invariant.** -/
theorem isIsotopyInvariant_mk [FiniteDimensional ℝ E] (o : Manifold.Orientation I S) (R : Type*)
    [CommRing R] (r : Rˣ) :
    IsIsotopyInvariant fun T : StatedSurfaceTangle I S => StatedSkein.mk o R r T :=
  fun _ _ h => StatedSkein.mk_eq_of_isotopic h

/-- **One strand is the upper one at each double point.**  In a lift of closed curves the two
strands over a double point are further apart than the width of the bands. -/
theorem exists_heights_of_closed [T2Space S] [BoundarylessManifold I S] {n : ℕ}
    {y : Fin n → ℝ → S} {T : StatedSurfaceTangle I S} (h : IsVerticalLift T (fun _ => true) y) :
    ∃ (η : Fin n → ℝ → ℝ) (r : ℝ), 0 < r ∧ (∀ i, ContDiff ℝ ∞ (η i) ∧ (η i).Periodic 1) ∧
      T.1.1 = bandSet (fun i => verticalBand (y i) (η i) r) ∧
      ∀ i s j t, y i s = y j t → ¬ (i = j ∧ ∃ z : ℤ, t = s + z) → 2 * r < |η i s - η j t| := by
  obtain ⟨h1, h2, η, r, hr, hη, hT⟩ := h
  simp only [MarkedCurve.domain, if_true, contMDiffOn_univ, contDiffOn_univ, mem_univ,
    forall_const, mfderivWithin_univ] at h1 h2 hη hT
  have hT' := hT.trans (CrossingCurves.bandSet_verticalBand_eq_iUnion y η r).symm
  refine ⟨η, r, hr, hη, hT', fun i s j t e hne => ?_⟩
  exact T.two_mul_lt_abs_sub hr (fun i => (h1 i).1)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun i => (hη i).1) hT' e
    (h2 i s j t e fun h => hne ⟨h.1, h.2.elim (fun h => ⟨0, by simp [h]⟩) fun h => h.2⟩).2.1

/-- **Closed curves and their upper strands determine the tangle up to isotopy**: an isotopy
invariant takes one value on two lifts of the curves in which the same strand is the upper one at
every double point. -/
theorem apply_eq_of_same_upper [T2Space S] [BoundarylessManifold I S] {n : ℕ}
    {y : Fin n → ℝ → S} {T T' : StatedSurfaceTangle I S} (h : IsVerticalLift T (fun _ => true) y)
    {η η' : Fin n → ℝ → ℝ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hη : ∀ i, ContDiff ℝ ∞ (η i) ∧ (η i).Periodic 1)
    (hη' : ∀ i, ContDiff ℝ ∞ (η' i) ∧ (η' i).Periodic 1)
    (hT : T.1.1 = bandSet fun i => verticalBand (y i) (η i) r)
    (hT' : T'.1.1 = bandSet fun i => verticalBand (y i) (η' i) r')
    (hord : ∀ i s j t, y i s = y j t → η i s < η j t → η' i s < η' j t)
    {A : Type*} {f : StatedSurfaceTangle I S → A} (hf : IsIsotopyInvariant f) : f T = f T' := by
  obtain ⟨h1, h2, -⟩ := h
  simp only [MarkedCurve.domain, if_true, contMDiffOn_univ, mem_univ, forall_const,
    mfderivWithin_univ] at h1 h2
  refine hf _ _ (StatedTangle.isotopicB_of_heights hr hr' (fun i => (h1 i).1)
    (fun i => (h1 i).2.2) (fun i => (h1 i).2.1) (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (fun i s j t e => or_iff_not_imp_left.2 fun hne => ?_) (fun i => (hη i).1)
    (fun i => (hη i).2) (fun i => (hη' i).1) (fun i => (hη' i).2) hT hT' hord)
  exact (h2 i s j t e fun h =>
    hne ⟨h.1, h.2.elim (fun h => ⟨0, by simp [h]⟩) fun h => h.2⟩).2.1

end General

/-- The cylinder over the unit circle is a vertical lift of the circle. -/
theorem isVerticalLift_circle {T : StatedSurfaceTangle 𝓘(ℝ, ℂ) ℂ}
    (hT : T.1.1 = {p | ‖p.1‖ = 1 ∧ |p.2| ≤ 1}) :
    IsVerticalLift T (fun _ : Fin 1 => true) fun _ => CircleBand.curve := by
  refine isVerticalLift_of_crossingless
    (fun _ => ⟨(contMDiff_iff_contDiff.2 CircleBand.contDiff_curve).contMDiffOn,
      fun t _ => ?_, fun _ => CircleBand.periodic_curve⟩) ?_ (η := fun _ _ => 0) one_pos
    (fun _ => ⟨contDiffOn_const, fun _ _ => rfl⟩) ?_
  · rw [show MarkedCurve.domain true = univ from rfl, mfderivWithin_univ]
    exact CircleBand.mfderiv_curve_ne_zero t
  · intro i s _ j t _ e
    exact ⟨Subsingleton.elim i j, .inr ⟨rfl, CircleBand.curve_eq_imp e⟩⟩
  · rw [hT, ← CircleBand.bandSet_band]
    ext p
    simp only [bandSet, mem_ofPred_eq, mem_iUnion, MarkedCurve.domain, if_true]
    constructor
    · rintro ⟨i, t, s, hs, rfl⟩
      exact ⟨i, (t, s), ⟨mem_univ _, abs_le.1 hs⟩, rfl⟩
    · rintro ⟨i, ⟨t, s⟩, ⟨-, hs⟩, rfl⟩
      exact ⟨i, t, s, abs_le.2 hs, rfl⟩

/-- The cylinder is a tangle of the thickened plane whose shadow is the circle. -/
theorem exists_isVerticalLift_circle : ∃ T : StatedSurfaceTangle 𝓘(ℝ, ℂ) ℂ,
    IsVerticalLift T (fun _ : Fin 1 => true) (fun _ => CircleBand.curve) ∧
      tangleShadow T = {z | ‖z‖ = 1} := by
  obtain ⟨T, hT, -⟩ := VerticalArcSanity.exists_isVerticalKnot_circle
  refine ⟨T, isVerticalLift_circle hT, ?_⟩
  rw [tangleShadow_eq (isVerticalLift_circle hT)]
  simp [MarkedCurve.domain, CircleBand.range_curve, iUnion_const]

/-- The standard trivial arc is a vertical lift of its parabola. -/
theorem isVerticalLift_returnTangle (μ ν : ℤˣ) :
    IsVerticalLift (returnTangle μ ν) (fun _ : Fin 1 => false)
      fun _ => arch fun t => 2 * t - 1 := by
  refine isVerticalLift_of_crossingless
    (fun _ => ⟨contMDiffOn_arch (by fun_prop), fun t ht => ?_, fun h => absurd h (by simp)⟩)
    ?_ (η := fun _ t => 1 + (0 - 1) * t) (r := 1 / 4) (by norm_num)
    (fun _ => ⟨by fun_prop, fun h => absurd h (by simp)⟩) ?_
  · exact mfderivWithin_arch_ne_zero (by fun_prop) ht (Or.inr (by simp))
  · intro i s _ j t _ e
    refine ⟨Subsingleton.elim i j, .inl ?_⟩
    have := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
    simp only [arch_val_one] at this
    linarith
  · rw [returnTangle, arcTangle_bands]
    simp [MarkedCurve.domain, bandRect, iUnion_const]

/-- The band over the figure eight, whose strands have different heights at the double point, is
a vertical lift of that curve. -/
theorem isVerticalLift_figureEight {T : StatedSurfaceTangle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)}
    (hT : T.1.1 = bandSet fun _ : Fin 1 =>
      verticalBand FigureEight.curve FigureEight.height (1 / 2)) :
    IsVerticalLift T (fun _ : Fin 1 => true) fun _ => FigureEight.curve := by
  refine ⟨fun _ => ⟨(contMDiff_iff_contDiff.2 FigureEight.contDiff_curve).contMDiffOn,
    fun t _ => ?_, fun _ => FigureEight.periodic_curve⟩, ?_, fun _ => FigureEight.height, 1 / 2,
    by norm_num, fun _ => ⟨FigureEight.contDiff_height.contDiffOn,
      fun _ => FigureEight.periodic_height⟩, ?_⟩
  · rw [show MarkedCurve.domain true = univ from rfl, mfderivWithin_univ]
    exact FigureEight.mfderiv_curve_ne_zero t
  · intro i s _ j t _ e hne
    have hne' : ¬ ∃ k : ℤ, t = s + k := fun h => hne ⟨Subsingleton.elim i j, Or.inr ⟨rfl, h⟩⟩
    refine ⟨fun hb => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      BoundarylessManifold.isInteriorPoint hb, ?_, fun k u _ hu => ?_⟩
    · simp only [show MarkedCurve.domain true = univ from rfl, mfderivWithin_univ]
      exact CrossingCurves.linearIndependent_figureEight e hne'
    · by_cases h1 : ∃ m : ℤ, u = s + m
      · exact Or.inl ⟨Subsingleton.elim i k, Or.inr ⟨rfl, h1⟩⟩
      refine Or.inr ⟨Subsingleton.elim j k, Or.inr ⟨rfl, by_contra fun h2 => ?_⟩⟩
      obtain ⟨-, hc, ht⟩ := CrossingCurves.figureEight_double e hne'
      obtain ⟨-, -, hu'⟩ := CrossingCurves.figureEight_double hu.symm h1
      obtain ⟨-, -, hu''⟩ := CrossingCurves.figureEight_double (e.symm.trans hu.symm) h2
      rw [hu', ht, neg_neg] at hu''
      exact hc (by linarith)
  · rw [hT, CrossingCurves.bandSet_verticalBand_eq_iUnion]
    rfl

/-- **A lift with a crossing.**  A tangle of the thickened plane is the lift of the figure eight;
over the double point it has an upper and a lower strand. -/
theorem exists_isVerticalLift_figureEight : ∃ T : StatedSurfaceTangle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
    IsVerticalLift T (fun _ : Fin 1 => true) (fun _ => FigureEight.curve) ∧
      tangleShadow T = range FigureEight.curve ∧
      {a : ℝ | ((0, 0), a) ∈ T.1.1} = {a | |a - 1| ≤ 1 / 2} ∪ {a | |a + 1| ≤ 1 / 2} := by
  let T := linkTangle (𝓘(ℝ, ℝ × ℝ).boundary (ℝ × ℝ)) ℤˣ FigureEight.isBandFamily_band
  have hT : IsVerticalLift T (fun _ : Fin 1 => true) fun _ => FigureEight.curve :=
    isVerticalLift_figureEight rfl
  refine ⟨T, hT, by simp [tangleShadow_eq hT, MarkedCurve.domain, iUnion_const], ?_⟩
  ext a
  have h1 : ((0, 0), a) ∈ T.1.1 ↔ ∃ t, ((0 : ℝ), (0 : ℝ)) = FigureEight.curve t ∧
      |a - FigureEight.height t| ≤ |1 / 2| :=
    Set.ext_iff.1 (bandSet_verticalBand_fin_one FigureEight.curve FigureEight.height (1 / 2))
      ((0, 0), a)
  rw [mem_ofPred_eq, h1]
  constructor
  · rintro ⟨t, e, h⟩
    have hs : Real.sin (2 * Real.pi * t) = 0 := (congrArg Prod.fst e).symm
    rcases Real.sin_eq_zero_iff_cos_eq.1 hs with hc | hc
    · left
      simpa [FigureEight.height, hc, abs_of_pos] using h
    · right
      simpa [FigureEight.height, hc, abs_of_pos] using h
  · rintro (h | h)
    · exact ⟨0, by simp [FigureEight.curve], by simpa [FigureEight.height, abs_of_pos] using h⟩
    · have e2 : 2 * Real.pi * (1 / 2) = Real.pi := by ring
      have e4 : 4 * Real.pi * (1 / 2) = 2 * Real.pi := by ring
      refine ⟨1 / 2, by rw [FigureEight.curve, e2, e4, Real.sin_pi, Real.sin_two_pi], ?_⟩
      rw [FigureEight.height, e2, Real.cos_pi, sub_neg_eq_add]
      simpa [abs_of_pos] using h

/-- The touching circles with centres `1` and `-1` carry no diagram. -/
theorem not_isVerticalLift_touch :
    ¬ IsVerticalLift (CrossingCurves.circlesTangle ![1, -1]) (fun _ : Fin 2 => true)
      fun i => CrossingCurves.circle (![1, -1] i) := fun h => by
  obtain ⟨s, t, e, hst⟩ := CrossingCurves.not_linearIndependent_touch
  obtain ⟨-, hd, -⟩ := h.2.1 0 s (mem_univ _) 1 t (mem_univ _) (by simpa using e)
    (fun h => absurd h.1 (by decide))
  simp only [show MarkedCurve.domain true = univ from rfl, mfderivWithin_univ] at hd
  exact hst hd

/-- Three circles through one point carry no diagram. -/
theorem not_isVerticalLift_triple :
    ¬ IsVerticalLift (CrossingCurves.circlesTangle ![1, Complex.I, ⟨3 / 5, 4 / 5⟩])
      (fun _ : Fin 3 => true)
      fun i => CrossingCurves.circle (![1, Complex.I, ⟨3 / 5, 4 / 5⟩] i) := fun h => by
  have h0 : ∀ i : Fin 3,
      ∃ t, CrossingCurves.circle (![1, Complex.I, ⟨3 / 5, 4 / 5⟩] i) t = 0 := fun i =>
    CrossingCurves.exists_circle_eq (by
      fin_cases i
      · simp
      · simp
      · simp [Complex.norm_def, Complex.normSq_apply]; norm_num)
  obtain ⟨a, ha⟩ := h0 0
  obtain ⟨b, hb⟩ := h0 1
  obtain ⟨c, hc⟩ := h0 2
  obtain ⟨-, -, ht⟩ := h.2.1 0 a (mem_univ _) 1 b (mem_univ _) (ha.trans hb.symm)
    (fun h => absurd h.1 (by decide))
  rcases ht 2 c (mem_univ _) (hc.trans ha.symm) with h' | h'
  · exact absurd h'.1 (by decide)
  · exact absurd h'.1 (by decide)

/-- The teardrop, whose ends meet on the boundary, carries no diagram. -/
theorem not_isVerticalLift_teardrop :
    ¬ IsVerticalLift (teardropTangle (1 : ℤˣ) 1) (fun _ : Fin 1 => false)
      fun _ => arch teardropCoord := fun h => by
  have hd := h.2.1 0 0 (left_mem_Icc.2 zero_le_one) 0 1 (right_mem_Icc.2 zero_le_one)
    arch_teardropCoord_zero_eq_one
    (fun h => by rcases h.2 with h | ⟨h, -⟩ <;> simp at h)
  exact hd.1 ((arch_mem_boundary_iff _ (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))

/-- A curve that stops is no diagram. -/
theorem not_isVerticalLift_stopped :
    ∀ T : StatedSurfaceTangle 𝓘(ℝ, ℂ) ℂ, T.1.1 = {p | ‖p.1‖ = 1 ∧ |p.2| ≤ 1} →
      ¬ IsVerticalLift T (fun _ : Fin 1 => true) fun _ => CrossingCurves.stopped := fun T _ h => by
  refine (h.1 0).2.1 (1 / 2) (mem_univ _) ?_
  rw [show MarkedCurve.domain true = univ from rfl, mfderivWithin_univ]
  exact CrossingCurves.mfderiv_stopped_half

/-- The ends of a tangle lie over its shadow. -/
theorem end_mem_tangleShadow (μ ν : ℤˣ) :
    HalfPlaneBand.pt 0 (-1) ∈ tangleShadow (returnTangle μ ν) := by
  refine ⟨(HalfPlaneBand.pt 0 (-1), 1), ?_, rfl⟩
  rw [returnTangle_bands]
  simp [HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one]

/-- The trivial arc with the states `μ` and `ν` has the sum `μ + ν` of states: isotopies keep the
states of the ends. -/
theorem endStateSum_returnTangle (μ ν : ℤˣ) :
    endStateSum (returnTangle μ ν) univ = (μ : ℤ) + (ν : ℤ) := by
  classical
  have : T2Space (EuclideanHalfSpace 2) := Topology.IsEmbedding.subtypeVal.t2Space
  rw [endStateSum, StatedTangle.card_sub_card_eq_stateSum, ← returnArch_one_zero,
    StatedTangle.stateSum_eq _ (isTangleParam_returnArch (by norm_num)) rfl
      (σ := fun _ b => bif b then ν else μ)]
  simp [paramStateSum, Fintype.sum_prod_type, add_comm]

/-- **Isotopies keep the order of the ends**: an isotopy invariant tells the trivial arc whose
first end along the boundary is the higher one from the arc over the same curve and with the same
states whose first end is the lower one. -/
theorem exists_isIsotopyInvariant_order :
    ∃ f : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2) →
        StatedSkein halfPlaneOrientation F9 F9.i,
      IsIsotopyInvariant f ∧
        f (returnArch 0 1 (by norm_num) 1 (-1)) ≠ f (returnArch 1 0 (by norm_num) 1 (-1)) :=
  ⟨_, isIsotopyInvariant_mk _ _ _, StatedSkein.mk_returnArch_ne⟩

/-- Whether a tangle passes through a given point is not an isotopy invariant. -/
theorem exists_not_isIsotopyInvariant :
    ∃ f : StatedSurfaceTangle 𝓘(ℝ, ℂ) ℂ → Prop, ¬ IsIsotopyInvariant f := by
  classical
  let γ : ℝ → ℂ := CircleBand.curve
  let c : ℝ → Fin 1 → ℝ × ℝ → ℂ × ℝ := fun u _ => verticalBand γ (fun _ => 3 * u) 1
  have hc : ∀ u, IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (c u) := fun u =>
    isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => γ) (m := fun _ => 3 * u)
      (r := fun _ => 1) (fun _ => one_pos)
      (fun _ => contMDiff_iff_contDiff.2 CircleBand.contDiff_curve)
      (fun _ => CircleBand.periodic_curve) (fun _ t => CircleBand.mfderiv_curve_ne_zero t)
      (fun _ t t' h => CircleBand.curve_eq_imp h)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
  let T : ℝ → StatedSurfaceTangle 𝓘(ℝ, ℂ) ℂ := fun u =>
    linkTangle (𝓘(ℝ, ℂ).boundary ℂ) ℤˣ (hc u)
  refine ⟨fun X => (γ 0, 0) ∈ X.1.1, fun h => ?_⟩
  have hiso : StatedTangle.IsotopicB (T 0) (T 1) :=
    ⟨1, 0, c, fun _ j => j.elim0, fun j => j.elim0, ⟨fun i => by
        have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × ℝ × ℝ => γ p.2.1 :=
          contMDiff_iff_contDiff.2 (CircleBand.contDiff_curve.comp (by fun_prop))
        have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
            fun p : ℝ × ℝ × ℝ => 3 * p.1 + 1 * p.2.2 :=
          contMDiff_iff_contDiff.2 (by fun_prop)
        exact h1.prodMk h2, fun j => j.elim0⟩,
      fun u _ => isTangleParam_of_isBandFamily (hc u) _,
      Prod.ext (bandSystemSet_fin_zero_right _ _).symm
        (funext fun l => (bandEnds_fin_zero _ _ l).symm),
      Prod.ext (bandSystemSet_fin_zero_right _ _).symm
        (funext fun l => (bandEnds_fin_zero _ _ l).symm)⟩
  have hmem : (γ 0, (0 : ℝ)) ∈ (T 0).1.1 := ⟨0, 0, 0, by simp, by simp [c]⟩
  have heq : ((γ 0, (0 : ℝ)) ∈ (T 0).1.1) = ((γ 0, (0 : ℝ)) ∈ (T 1).1.1) := h _ _ hiso
  rw [heq] at hmem
  obtain ⟨i, t, s, hs, e⟩ := hmem
  have e2 : 3 * (1 : ℝ) + 1 * s = 0 := congrArg Prod.snd e
  rw [abs_le] at hs
  linarith [hs.1]

end

end Export.VerticalLiftSanity
