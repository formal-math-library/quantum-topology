/-
The patching of the triangle and a strip at the middle corner.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerValues
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceCuts
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Patch

/-!
# The patching at the middle corner

A strip is moved to the time `-2 T` of the middle corner, cut off there and read in the
coordinates of the corner.  The triangle keeps the rest: what is cut off is a restriction to the
coordinates followed by an extension, and on sections seen early at the corner the restriction
undoes the extension.

## Main definitions

* `FarFloer.Signs.cornerPiece`, `FarFloer.Signs.cornerPieceValue`: the part seen at the corner
  through a cut-off.
* `FarFloer.Signs.cornerOff`: what the triangle leaves out.
* `FarFloer.Signs.cornerPatchingOn`: the patching.

## Main results

* `FarFloer.Signs.shift_cornerRestriction_cornerExtension`: restriction undoes extension early.
* `FarFloer.Signs.corner_cuts`: the cut-offs.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured
open FarFloer.ContactIndependence (cornerPoint cornerCoordinate)
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {χ χ' χ'' : ℝ → ℝ} {τ τ' τ'' : ℝ}
  {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : ℝ}

/-- Every cut-off moves the strip without punctures to itself. -/
theorem isShiftCut_strip (hχ : GLUA.IsCutoff χ) (τ : ℝ) :
    IsShiftCut (∅ : Finset ℝ) ∅ χ τ :=
  ⟨hχ, fun c hc => absurd hc (by simp), fun c _ => by simp⟩

/-- Moves of sections of the strip compose. -/
theorem shiftSections_comp (h : IsShiftCut (∅ : Finset ℝ) ∅ χ τ)
    (h' : IsShiftCut (∅ : Finset ℝ) ∅ χ' τ') (h'' : IsShiftCut (∅ : Finset ℝ) ∅ χ'' τ'')
    (hcut : ∀ t, χ'' t = χ' t * χ (t - τ')) (hτ : τ'' = τ + τ')
    (ξ : PuncturedSections d isSpaced_empty p) :
    shiftSections (hC' := isSpaced_empty) h' (shiftSections (hC' := isSpaced_empty) h ξ) =
      shiftSections (hC' := isSpaced_empty) h'' ξ := by
  obtain rfl : χ'' = fun t => χ' t * χ (t - τ') := funext hcut
  subst hτ
  exact Subtype.ext (shiftJets_shiftJets h h' h'' _)

/-- Moves of right-hand sides on the strip compose. -/
theorem shiftValue_comp (h : IsShiftCut (∅ : Finset ℝ) ∅ χ τ)
    (h' : IsShiftCut (∅ : Finset ℝ) ∅ χ' τ') (h'' : IsShiftCut (∅ : Finset ℝ) ∅ χ'' τ'')
    (hcut : ∀ t, χ'' t = χ' t * χ (t - τ')) (hτ : τ'' = τ + τ')
    (f : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))) :
    shiftValue h' (shiftValue h f) = shiftValue h'' f := by
  obtain rfl : χ'' = fun t => χ' t * χ (t - τ') := funext hcut
  subst hτ
  exact shiftValue_shiftValue h h' h'' f

/-- Where a cut-off vanishes on an open half line it is off its support. -/
theorem notMem_tsupport_of_late {b t : ℝ} (hb : ∀ s, b < s → χ s = 0) (ht : b < t) :
    t ∉ tsupport χ :=
  notMem_tsupport_iff_eventuallyEq.2 (by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hb s hs)

/-- A move that sees the times before `-5` alone depends on the section before `-4` alone. -/
theorem shiftSections_congr (h : IsShiftCut (∅ : Finset ℝ) ∅ χ τ)
    (hb : ∀ t, -5 + τ < t → χ t = 0) {ξ η : PuncturedSections d isSpaced_empty p}
    (e : ∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ), u.2 < -4 →
      (ξ : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) u =
        (η : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) u) :
    shiftSections (hC' := isSpaced_empty) h ξ = shiftSections (hC' := isSpaced_empty) h η := by
  refine Subtype.ext (Lp.ext ?_)
  simp only [coe_shiftSections]
  filter_upwards [coeFn_shiftJets h (ξ : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))),
    coeFn_shiftJets h (η : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))),
    ae_moveTime e ∅ τ] with x h₁ h₂ h₃
  rw [h₁, h₂]
  by_cases hx : x.2 ∈ tsupport χ
  · have hlt : (moveTime τ x).2 < -4 := by
      by_contra hn
      exact notMem_tsupport_of_late hb
        (show -5 + τ < x.2 by linarith [show -4 ≤ x.2 - τ from not_lt.1 hn]) hx
    exact congrArg _ (h₃ hlt)
  · simp [(shiftField_eq_zero hx).1]

/-- The same for right-hand sides. -/
theorem shiftValue_congr (h : IsShiftCut (∅ : Finset ℝ) ∅ χ τ)
    (hb : ∀ t, -5 + τ < t → χ t = 0) {f g : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))}
    (e : ∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ), u.2 < -4 → f u = g u) :
    shiftValue h f = shiftValue h g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftValue h f, coeFn_shiftValue h g, ae_moveTime e ∅ τ] with x h₁ h₂ h₃
  rw [h₁, h₂]
  by_cases hx : x.2 ∈ tsupport χ
  · have hlt : (moveTime τ x).2 < -4 := by
      by_contra hn
      exact notMem_tsupport_of_late hb
        (show -5 + τ < x.2 by linarith [show -4 ≤ x.2 - τ from not_lt.1 hn]) hx
    rw [h₃ hlt]
  · simp [(shiftField_eq_zero hx).2]

/-- A moved section vanishes with its jets where its cut-off vanishes. -/
theorem ae_shiftSections_eq_zero (h : IsShiftCut (∅ : Finset ℝ) ∅ χ τ)
    (hb : ∀ t, -5 < t → χ t = 0) (ξ : PuncturedSections d isSpaced_empty p) :
    ∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ), -4 ≤ u.2 →
      (shiftSections (hC' := isSpaced_empty) h ξ :
        Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) u = 0 := by
  simp only [coe_shiftSections]
  filter_upwards [coeFn_shiftJets h (ξ : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ)))]
    with u hu hu4
  rw [hu, (shiftField_eq_zero (notMem_tsupport_of_late hb (by linarith))).1, zero_apply]

/-- **Restriction undoes extension early.** -/
theorem shift_cornerRestriction_cornerExtension (h : IsShiftCut (∅ : Finset ℝ) ∅ χ τ)
    (hb : ∀ t, -5 + τ < t → χ t = 0) {η : PuncturedSections d isSpaced_empty p}
    (hη : ∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ), -4 ≤ u.2 →
      (η : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) u = 0) :
    shiftSections (hC' := isSpaced_empty) h
        (cornerRestriction d p (cornerExtension d p η)) =
      shiftSections (hC' := isSpaced_empty) h η := by
  refine shiftSections_congr h hb ?_
  filter_upwards [coeFn_cornerRestriction (cornerExtension d p η),
    ae_cornerPoint (coeFn_cornerExtension hη), Punctured.ae_mem_interior (∅ : Finset ℝ)]
    with u h₁ h₂ hu ht
  have e := cornerCoordinate_cornerPoint_interior hu
  rw [h₁ ht, h₂, indicator_of_mem (s := earlyCornerZone)
    ⟨(cornerPoint_interior hu).1, by rw [e]; exact ht⟩, e, ← ContinuousLinearMap.comp_apply,
    jetPull_comp, mul_comm (cornerBack u), (cornerBack_spec ⟨hu, ht⟩).1]
  simp [jetPull_one]

/-- Factors of a number and of its inverse undo one another. -/
theorem cornerFactor_mul_cancel {b : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hb : ∀ w, b (b w) = -w)
    {κ κ' : ℂ} (h : κ * κ' = 1) (v : Fin d → ℂ) :
    cornerFactor b κ (cornerFactor b κ' v) = v := by
  rw [cornerFactor_cornerFactor hb, h]
  simp [cornerFactor_apply]

/-- Restriction undoes extension early, for right-hand sides. -/
theorem shift_cornerRestrictionValue_cornerExtensionValue (hA : IsBoundedLead A a)
    (hsq : ∀ x ∈ interior strip, ∀ w, A x (A x w) = -w) (h : IsShiftCut (∅ : Finset ℝ) ∅ χ τ)
    (hb : ∀ t, -5 + τ < t → χ t = 0) (f : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))) :
    shiftValue h (cornerRestrictionValue hA (cornerExtensionValue hA f)) = shiftValue h f := by
  refine shiftValue_congr h hb ?_
  filter_upwards [coeFn_cornerRestrictionValue hA (cornerExtensionValue hA f),
    ae_cornerPoint (coeFn_cornerExtensionValue hA f), Punctured.ae_mem_interior (∅ : Finset ℝ)]
    with u h₁ h₂ hu ht
  have e := cornerCoordinate_cornerPoint_interior hu
  rw [h₁, indicator_of_mem (s := earlyZone) ⟨hu, ht⟩, h₂, indicator_of_mem (s := earlyCornerZone)
    ⟨(cornerPoint_interior hu).1, by rw [e]; exact ht⟩, e]
  exact cornerFactor_mul_cancel (hsq _ (cornerPoint_interior hu).1)
    (by rw [mul_comm, (cornerBack_spec ⟨hu, ht⟩).1]) _

/-- The part of a section of the triangle that is seen at the middle corner through a cut-off. -/
def cornerPiece (h : IsShiftCut (∅ : Finset ℝ) ∅ χ 0) :
    PuncturedSections d isSpaced_zero p →L[ℝ] PuncturedSections d isSpaced_zero p :=
  (cornerExtension d p).comp
    ((shiftSections (hC := isSpaced_empty) (hC' := isSpaced_empty) h).comp
      (cornerRestriction d p))

/-- The part of a right-hand side of the triangle seen there. -/
def cornerPieceValue (hA : IsBoundedLead A a) (h : IsShiftCut (∅ : Finset ℝ) ∅ χ 0) :
    Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) :=
  (cornerExtensionValue hA).comp ((shiftValue h).comp (cornerRestrictionValue hA))

/-- Parts seen through early cut-offs compose as the cut-offs do. -/
theorem cornerPiece_cornerPiece (h : IsShiftCut (∅ : Finset ℝ) ∅ χ 0)
    (h' : IsShiftCut (∅ : Finset ℝ) ∅ χ' 0) (h'' : IsShiftCut (∅ : Finset ℝ) ∅ χ'' 0)
    (hb : ∀ t, -5 < t → χ t = 0) (hb' : ∀ t, -5 < t → χ' t = 0)
    (hcut : ∀ t, χ'' t = χ' t * χ t) (w : PuncturedSections d isSpaced_zero p) :
    cornerPiece h' (cornerPiece h w) = cornerPiece h'' w := by
  show cornerExtension d p (shiftSections h' (cornerRestriction d p (cornerExtension d p
    (shiftSections h (cornerRestriction d p w))))) = _
  rw [shift_cornerRestriction_cornerExtension h' (by simpa using hb')
      (ae_shiftSections_eq_zero h hb _),
    shiftSections_comp h h' h'' (by simpa using hcut) (add_zero 0).symm]
  rfl

/-- The same for right-hand sides. -/
theorem cornerPieceValue_cornerPieceValue (hA : IsBoundedLead A a)
    (hsq : ∀ x ∈ interior strip, ∀ w, A x (A x w) = -w) (h : IsShiftCut (∅ : Finset ℝ) ∅ χ 0)
    (h' : IsShiftCut (∅ : Finset ℝ) ∅ χ' 0) (h'' : IsShiftCut (∅ : Finset ℝ) ∅ χ'' 0)
    (hb' : ∀ t, -5 < t → χ' t = 0) (hcut : ∀ t, χ'' t = χ' t * χ t)
    (f : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) :
    cornerPieceValue hA h' (cornerPieceValue hA h f) = cornerPieceValue hA h'' f := by
  show cornerExtensionValue hA (shiftValue h' (cornerRestrictionValue hA (cornerExtensionValue hA
    (shiftValue h (cornerRestrictionValue hA f))))) = _
  rw [shift_cornerRestrictionValue_cornerExtensionValue hA hsq h' (by simpa using hb'),
    shiftValue_comp h h' h'' (by simpa using hcut) (add_zero 0).symm]
  rfl

/-- What the triangle leaves out of the middle corner for the length `T`. -/
def cornerOff (T : ℝ) (t : ℝ) : ℝ :=
  1 - sideCut (-1) T T false t

variable {T : ℝ}

/-- The three cut-offs at the middle corner. -/
theorem isCutoff_corner (T : ℝ) :
    GLUA.IsCutoff (sideCut (-1) T T true) ∧ GLUA.IsCutoff (sidePart (-1) T T true) ∧
      GLUA.IsCutoff (cornerOff T) := by
  refine ⟨isCutoff_side (isCutoff_insCut T true) _ _, isCutoff_side (isCutoff_partCut T true) _ _,
    ?_⟩
  have e : cornerOff T = fun t => (fun t => GLUA.upperCut (-1) T (t - T))
      (((( -1 : ℤˣ) : ℤ) : ℝ) * t - 2 * (T - T)) := funext fun t => by
    simp [cornerOff, sideCut, insCut, GLUA.pieceCut, GLUA.lowerCut]
  rw [e]
  exact isCutoff_side (isCutoff_comp_sub (GLUA.isCutoff_upperCut _ _) T) _ _

/-- They are seen before the time `-T / 2` alone, and the products. -/
theorem corner_cuts (hT : 10 ≤ T) :
    (∀ t, -5 < t →
      sideCut (-1) T T true t = 0 ∧ sidePart (-1) T T true t = 0 ∧ cornerOff T t = 0) ∧
    (∀ t, sideCut (-1) T T true t ≠ 0 → t ≤ -T / 2) ∧
    (∀ t, sidePart (-1) T T true t ≠ 0 → t ≤ -T / 2) ∧
    (∀ t, cornerOff T t ≠ 0 → t ≤ -T / 2) ∧
    (∀ t, t < -3 * T / 2 → cornerOff T t = 1 ∧ sidePart (-1) T T true t = 1) ∧
    (∀ t, cornerOff T t * sidePart (-1) T T true t = cornerOff T t) ∧
    (∀ t, sideCut (-1) T T true t * sidePart (-1) T T true t = sidePart (-1) T T true t) := by
  have hT4 : 4 ≤ T := by linarith
  have e : (((-1 : ℤˣ) : ℤ) : ℝ) = -1 := by simp
  have hlate : ∀ t, -T / 2 < t → sideCut (-1) T T true t = 0 ∧
      sidePart (-1) T T true t = 0 ∧ cornerOff T t = 0 := fun t ht => by
    obtain ⟨h₁, h₂, -, h₄⟩ := side_of_lt (σ := -1) (U := T) hT4 (t := t) (by rw [e]; linarith)
    exact ⟨h₂, h₄, by rw [cornerOff, h₁, sub_self]⟩
  refine ⟨fun t ht => hlate t (by linarith), fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t => ?_, congrFun (sideCut_mul_sidePart (-1) T T true)⟩
  · exact not_lt.1 fun hh => ht (hlate t hh).1
  · exact not_lt.1 fun hh => ht (hlate t hh).2.1
  · exact not_lt.1 fun hh => ht (hlate t hh).2.2
  · obtain ⟨h₁, -, -, h₄⟩ := side_of_gt (σ := -1) (U := T) hT4 (t := t) (by rw [e]; linarith)
    exact ⟨by rw [cornerOff, h₁, sub_zero], h₄⟩
  · have hs := partCut_add T ((((-1 : ℤˣ) : ℤ) : ℝ) * t - 2 * (T - T))
    have hm := congrFun (sideCut_mul_sidePart (-1) T T false) t
    simp only [cornerOff, sidePart] at hm ⊢
    linear_combination hm + (1 - sideCut (-1) T T false t) * hs

/-- The move back of the part kept by the strip. -/
theorem isCutoff_cornerPart_back (T τ : ℝ) :
    GLUA.IsCutoff fun t => sidePart (-1) T T true (t + τ) := by
  simpa [sub_neg_eq_add] using isCutoff_comp_sub (isCutoff_corner T).2.1 (-τ)

/-- **The patching at the middle corner**: the strip moved to the time `-2 T` of the corner and
the triangle. -/
def cornerPatchingOn (hA : IsBoundedLead A a)
    (hsq : ∀ x ∈ interior strip, ∀ w, A x (A x w) = -w) (hT : 10 ≤ T) :
    Patching (PuncturedSections d isSpaced_empty p) (PuncturedSections d isSpaced_zero p)
      (PuncturedSections d isSpaced_zero p)
      (Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)))
      (Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)))
      (Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) where
  cutW := (cornerExtension d p).comp
    (shiftSections (isShiftCut_strip (isCutoff_corner T).1 (sideShift (-1) T)))
  cutW' := ContinuousLinearMap.id ℝ _ -
    cornerPiece (isShiftCut_strip (isCutoff_corner T).2.2 0)
  resW := (shiftSections (isShiftCut_strip
    (isCutoff_cornerPart_back T (sideShift (-1) T)) (-sideShift (-1) T))).comp
      (cornerRestriction d p)
  resW' := ContinuousLinearMap.id ℝ _ -
    cornerPiece (isShiftCut_strip (isCutoff_corner T).2.1 0)
  cutE := (cornerExtensionValue hA).comp
    (shiftValue (isShiftCut_strip (isCutoff_corner T).1 (sideShift (-1) T)))
  cutE' := ContinuousLinearMap.id ℝ _ -
    cornerPieceValue hA (isShiftCut_strip (isCutoff_corner T).2.2 0)
  resE := (shiftValue (isShiftCut_strip
    (isCutoff_cornerPart_back T (sideShift (-1) T)) (-sideShift (-1) T))).comp
      (cornerRestrictionValue hA)
  resE' := ContinuousLinearMap.id ℝ _ -
    cornerPieceValue hA (isShiftCut_strip (isCutoff_corner T).2.1 0)
  sum_W w := by
    obtain ⟨hb, -, -, -, -, hoff, hins⟩ := corner_cuts hT
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub]
    rw [shiftSections_comp (χ'' := sidePart (-1) T T true) (τ'' := 0) _ _
        (isShiftCut_strip (isCutoff_corner T).2.1 0)
        (fun t => by rw [sub_add_cancel]; exact (hins t).symm) (neg_add_cancel _).symm,
      cornerPiece_cornerPiece _ _ (isShiftCut_strip (isCutoff_corner T).2.2 0)
        (fun t ht => (hb t ht).2.1) (fun t ht => (hb t ht).2.2) fun t => (hoff t).symm]
    simp [cornerPiece]
  sum_E f := by
    obtain ⟨hb, -, -, -, -, hoff, hins⟩ := corner_cuts hT
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub]
    rw [shiftValue_comp (χ'' := sidePart (-1) T T true) (τ'' := 0) _ _
        (isShiftCut_strip (isCutoff_corner T).2.1 0)
        (fun t => by rw [sub_add_cancel]; exact (hins t).symm) (neg_add_cancel _).symm,
      cornerPieceValue_cornerPieceValue hA hsq _ _ (isShiftCut_strip (isCutoff_corner T).2.2 0)
        (fun t ht => (hb t ht).2.2) fun t => (hoff t).symm]
    simp [cornerPieceValue]

end FarFloer.Signs
