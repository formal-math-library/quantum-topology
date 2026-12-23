/-
The patching at the middle corner almost commutes with the operators.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerMoves
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Splice
import Canon.FloerApplications.ContactIndependence.TriangleOrientation

/-!
# The patching at the middle corner is fine

For a lead field on the triangle that is that of the triangle away from the middle corner and
that of the strip, read in the coordinates of the corner, early there, the patching commutes with
the operators up to the slope of the cut-offs.  Cutting off in the coordinates commutes with every
operator up to that slope, and the extension turns the operator of the strip exactly into that of
the triangle.

## Main definitions

* `FarFloer.Signs.jetEquation`: the value of an equation on a jet.

## Main results

* `FarFloer.Signs.coeFn_cornerPieceValue`: the part of a right-hand side seen at the corner.
* `FarFloer.Signs.norm_cornerPiece_comm_le`: cutting off at the corner almost commutes.
* `FarFloer.Signs.exists_isPatched_cornerPatchingOn`: the patching is fine.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured
open FarFloer.ContactIndependence (cornerPoint cornerCoordinate cornerDerivative)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {χ : ℝ → ℝ} {τ K a : ℝ}
  {A A' B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {b₁ b₂ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The value of the equation with the lead `a` and the term of order zero `b` on a jet. -/
def jetEquation (a b : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (j : TR.Jet d) : Fin d → ℂ :=
  j.2.1 + a j.2.2 + b j.1

/-- The equation on the zero jet. -/
theorem jetEquation_zero (a b : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    jetEquation a b 0 = 0 := by
  simp [jetEquation]

/-- **A change of variable turns the equation by its factor.** -/
theorem jetEquation_jetPull_turn (h₁ : ∀ w, b₁ (b₁ w) = -w) (κ : ℂ) (j : TR.Jet d) :
    jetEquation b₁ ((cornerFactor b₁ κ).comp b₂) (jetPull 1 0 κ j) =
      cornerFactor b₁ κ (jetEquation b₁ b₂ j) := by
  simp only [jetEquation, jetPull_apply, ContinuousLinearMap.comp_apply, cornerFactor_apply,
    zero_apply, map_add, map_smul, h₁]
  module

/-- **A cut-off adds its slope times the lead of the value.** -/
theorem jetEquation_jetPull_cut (c c' : ℝ) (j : TR.Jet d) :
    jetEquation b₁ b₂ (jetPull c (c' • ContinuousLinearMap.snd ℝ ℝ ℝ) 1 j) =
      c • jetEquation b₁ b₂ j + c' • b₁ j.1 := by
  simp only [jetEquation, jetPull_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
    Complex.one_re, Complex.one_im, map_add, map_smul]
  module

/-- A factor commutes with its lead. -/
theorem cornerFactor_comm (κ : ℂ) (v : Fin d → ℂ) :
    cornerFactor b₁ κ (b₁ v) = b₁ (cornerFactor b₁ κ v) := by
  simp only [cornerFactor_apply, map_sub, map_smul]

/-- A real multiple of a factor is the factor of the multiple. -/
theorem smul_cornerFactor (r : ℝ) (κ : ℂ) :
    r • cornerFactor b₁ κ = cornerFactor b₁ (r * κ) := by
  simp only [cornerFactor, Complex.re_ofReal_mul, Complex.im_ofReal_mul, smul_sub, smul_smul]

/-- An operator with two fields has the value of its equation on the jets. -/
theorem IsLeadMap.coeFn_jetEquation {C : Finset ℝ} {hC : IsSpaced C}
    {L : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hL : IsLeadMap A' B' L) (η : PuncturedSections d hC p) :
    ∀ᵐ x ∂puncturedMeasure C, L η x = jetEquation (A' x) (scale C x • B' x)
      ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x) :=
  (hL η).mono fun x hx => by rw [hx]; rfl

/-- The jets of a moved section of the strip. -/
theorem coeFn_shiftSections_empty (h : IsShiftCut (∅ : Finset ℝ) ∅ χ τ)
    (ξ : PuncturedSections d isSpaced_empty p) :
    ∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ),
      (shiftSections (hC' := isSpaced_empty) h ξ :
        Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) u =
        jetPull (χ u.2) (deriv χ u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) 1
          ((ξ : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) (moveTime τ u)) := by
  simp only [coe_shiftSections]
  filter_upwards [coeFn_shiftJets h (ξ : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ)))]
    with u hu
  rw [hu, shiftField]
  congr 2 <;> simp [scale_empty, unscale, puncturedDensity]

/-- The values of a moved right-hand side of the strip. -/
theorem coeFn_shiftValue_empty (h : IsShiftCut (∅ : Finset ℝ) ∅ χ τ)
    (f : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))) :
    ∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ), shiftValue h f u = χ u.2 • f (moveTime τ u) := by
  filter_upwards [coeFn_shiftValue_smul h f] with u hu
  rw [hu]
  simp [scaleRatio, scale_empty, unscale, puncturedDensity]

/-- The slope of a cut-off times the moved values, as one class. -/
theorem exists_slope_part (h : IsShiftCut (∅ : Finset ℝ) ∅ χ τ) (hK : ∀ t, |deriv χ t| ≤ K)
    (ξ : PuncturedSections d isSpaced_empty p) :
    ∃ s : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)), ‖s‖ ≤ K * ‖ξ‖ ∧
      ∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ), s u = deriv χ u.2 •
        ((ξ : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) (moveTime τ u)).1 := by
  set j := (ξ : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ)))
  set v := (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).compLp j
  have hs := isSubstitution_cutSlope (d := d) h hK
  refine ⟨substitution hs v, ((ContinuousLinearMap.le_of_opNorm_le _
    (LinearMap.mkContinuous_norm_le _ (by positivity) _) v).trans (mul_le_mul ?_ ?_ (norm_nonneg _)
      ((abs_nonneg _).trans (hK 0)))), ?_⟩
  · rw [Real.coe_toNNReal _ ((abs_nonneg _).trans (hK 0))]
    simp
  · exact (ContinuousLinearMap.norm_compLp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ _ _))
  filter_upwards [coeFn_substitution hs v, ae_moveTime (ContinuousLinearMap.coeFn_compLp
    (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))) j) ∅ τ,
    ae_cut_eq_zero ∅ χ] with u e₁ e₂ e₃
  rw [e₁]
  by_cases hu : u ∈ shiftRegion χ
  · rw [substitutionFun, indicator_of_mem hu, smul_apply, ContinuousLinearMap.id_apply,
      scale_empty, one_mul, show v (moveTime τ u) = (j (moveTime τ u)).1 from e₂]
  · rw [substitutionFun, indicator_of_notMem hu, (e₃ hu).2, zero_smul]

/-- **The part of a section seen at the corner.** -/
theorem coeFn_cornerPiece (h : IsShiftCut (∅ : Finset ℝ) ∅ χ 0)
    (hb : ∀ t, -5 < t → χ t = 0) (w : PuncturedSections d isSpaced_zero p) :
    ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ),
      (cornerPiece h w : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x =
        earlyCornerZone.indicator (fun x => jetPull 1 0 (cornerScale x)
          (jetPull (χ (cornerCoordinate x).2)
            (deriv χ (cornerCoordinate x).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) 1
            (jetPull 1 0 (cornerBack (cornerCoordinate x))
              ((w : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x)))) x := by
  filter_upwards [coeFn_cornerExtension (ae_shiftSections_eq_zero h hb (cornerRestriction d p w)),
    ae_cornerCoordinate (coeFn_shiftSections_empty h (cornerRestriction d p w)),
    ae_cornerCoordinate (coeFn_cornerRestriction w)] with x e₁ e₂ e₃
  refine e₁.trans ?_
  by_cases hx : x ∈ earlyCornerZone
  · rw [indicator_of_mem hx, indicator_of_mem hx, e₂,
      show moveTime 0 (cornerCoordinate x) = cornerCoordinate x by simp [moveTime], e₃ hx.2,
      cornerPoint_cornerCoordinate_interior hx.1]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-- In the zone the two factors are inverse. -/
theorem cornerScale_mul_cornerBack {x : ℝ × ℝ} (hx : x ∈ earlyCornerZone) :
    cornerScale x * cornerBack (cornerCoordinate x) = 1 := by
  have h := (cornerBack_spec (u := cornerCoordinate x) (earlyCornerZone_zones.2.2.1 hx)).1
  rwa [cornerPoint_cornerCoordinate_interior hx.1] at h

/-- **The part of a right-hand side seen at the corner** is its multiple by the cut-off. -/
theorem coeFn_cornerPieceValue (hA : IsBoundedLead A a)
    (hsq : ∀ x ∈ interior strip, ∀ w, A x (A x w) = -w) (h : IsShiftCut (∅ : Finset ℝ) ∅ χ 0)
    (f : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) :
    ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), cornerPieceValue hA h f x =
      earlyCornerZone.indicator (fun x => χ (cornerCoordinate x).2 • f x) x := by
  filter_upwards [coeFn_cornerExtensionValue hA (shiftValue h (cornerRestrictionValue hA f)),
    ae_cornerCoordinate (coeFn_shiftValue_empty h (cornerRestrictionValue hA f)),
    ae_cornerCoordinate (coeFn_cornerRestrictionValue hA f)] with x e₁ e₂ e₃
  refine e₁.trans ?_
  by_cases hx : x ∈ earlyCornerZone
  · rw [indicator_of_mem hx, indicator_of_mem hx, e₂,
      show moveTime 0 (cornerCoordinate x) = cornerCoordinate x by simp [moveTime], e₃,
      indicator_of_mem (s := earlyZone) (earlyCornerZone_zones.2.2.1 hx), map_smul,
      cornerPoint_cornerCoordinate_interior hx.1,
      cornerFactor_mul_cancel (hsq x hx.1) (cornerScale_mul_cornerBack hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-- A right-hand side seen only where a cut-off is one is its part seen there. -/
theorem cornerPieceValue_eq_self (hA : IsBoundedLead A a)
    (hsq : ∀ x ∈ interior strip, ∀ w, A x (A x w) = -w) (h : IsShiftCut (∅ : Finset ℝ) ∅ χ 0)
    {f : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))}
    (hf : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ),
      f x ≠ 0 → x ∈ earlyCornerZone ∧ χ (cornerCoordinate x).2 = 1) :
    cornerPieceValue hA h f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cornerPieceValue hA hsq h f, hf] with x e hx
  rw [e]
  by_cases h0 : f x = 0
  · by_cases hz : x ∈ earlyCornerZone <;> simp [hz, h0]
  · rw [indicator_of_mem (hx h0).1, (hx h0).2, one_smul]

/-- **Cutting off at the corner almost commutes with every operator.** -/
theorem norm_cornerPiece_comm_le (hA : IsBoundedLead A a)
    (hsq : ∀ x ∈ interior strip, ∀ w, A x (A x w) = -w) (hA' : IsBoundedLead A' a) (ha : 0 ≤ a)
    (hsq' : ∀ x ∈ interior strip, ∀ w, A' x (A' x w) = -w)
    {L : PuncturedSections d isSpaced_zero p →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))} (hL : IsLeadMap A' B' L)
    (h : IsShiftCut (∅ : Finset ℝ) ∅ χ 0) (hb : ∀ t, -5 < t → χ t = 0)
    (hK : ∀ t, |deriv χ t| ≤ K) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ‖(cornerExtensionValue hA' : Lp (Fin d → ℂ) p _ →L[ℝ] _)‖ ≤ C)
    (w : PuncturedSections d isSpaced_zero p) :
    ‖L (cornerPiece h w) - cornerPieceValue hA h (L w)‖ ≤
      a * (C * (K * ‖cornerRestriction d p‖)) * ‖w‖ := by
  obtain ⟨s, hs, hse⟩ := exists_slope_part h hK (cornerRestriction d p w)
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := a) (g := cornerExtensionValue hA' s) ?_).trans ?_
  swap
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ha
    refine (ContinuousLinearMap.le_of_opNorm_le _ hC s).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hs.trans ?_) hC0
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((cornerRestriction d p).le_opNorm w)
      ((abs_nonneg _).trans (hK 0))
  filter_upwards [Lp.coeFn_sub (L (cornerPiece h w)) (cornerPieceValue hA h (L w)),
    hL.coeFn_jetEquation (cornerPiece h w), hL.coeFn_jetEquation w,
    coeFn_cornerPiece h hb w, coeFn_cornerPieceValue hA hsq h (L w),
    coeFn_cornerExtensionValue hA' s, ae_cornerCoordinate hse,
    ae_cornerCoordinate (coeFn_cornerRestriction w), Punctured.ae_mem_interior ({0} : Finset ℝ)]
    with x e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ hxi
  rw [e₁, Pi.sub_apply, e₂, e₄, e₅, e₆]
  by_cases hx : x ∈ earlyCornerZone
  swap
  · simp [hx, jetEquation_zero]
  rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, e₇, e₃,
    show moveTime 0 (cornerCoordinate x) = cornerCoordinate x by simp [moveTime], e₈ hx.2,
    cornerPoint_cornerCoordinate_interior hx.1]
  set j := (w : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x
  set κ := cornerScale x
  set κ' := cornerBack (cornerCoordinate x)
  have hc : κ * κ' = 1 := cornerScale_mul_cornerBack hx
  set b := (cornerFactor (A' x) κ').comp (scale ({0} : Finset ℝ) x • B' x) with hbdef
  have hb' : scale ({0} : Finset ℝ) x • B' x = (cornerFactor (A' x) κ).comp b :=
    ContinuousLinearMap.ext fun v => (cornerFactor_mul_cancel (hsq' x hxi) hc _).symm
  conv_lhs => arg 1; arg 1; rw [hb']
  rw [jetEquation_jetPull_turn (hsq' x hxi), jetEquation_jetPull_cut, hbdef,
    jetEquation_jetPull_turn (hsq' x hxi), map_add, map_smul, map_smul, cornerFactor_comm,
    cornerFactor_mul_cancel (hsq' x hxi) hc, add_sub_cancel_left, ← map_smul]
  exact ((A' x).le_of_opNorm_le (hA'.norm_le x hxi) _).trans_eq (by simp [map_smul])

variable {T : ℝ} {A₁ A₂ B B₁ B₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A point of the coordinates of the corner at the time of the strip. -/
theorem stripPointAtCorner_eq (T : ℝ) (x : ℝ × ℝ) :
    stripPointAtCorner T x = moveTime (sideShift (-1) T) (cornerCoordinate x) := by
  simp [stripPointAtCorner, moveTime, sideShift]

set_option maxHeartbeats 800000 in
-- the classes of sections of class `W^{1,p}` are slow to unfold
variable (d p) in
/-- **The patching at the middle corner is fine.**  There are a bound and a constant such that for
all long necks and operators with lead fields bounded by `a`, that of the whole being that of the
triangle away from the corner and that of the strip read there early at it, the patching commutes
with them up to the constant over the length. -/
theorem exists_isPatched_cornerPatchingOn {a : ℝ} (ha : 0 ≤ a) :
    ∃ c K : ℝ, 1 ≤ c ∧ 0 ≤ K ∧ ∀ (T : ℝ) (hT : 10 ≤ T)
      (A A₁ A₂ B B₁ B₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (hA : IsBoundedLead A a) (hsq : ∀ x ∈ interior strip, ∀ w, A x (A x w) = -w)
      (L L₁ : PuncturedSections d isSpaced_zero p →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)))
      (L₂ : PuncturedSections d isSpaced_empty p →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))),
      IsLeadMap A B L → IsLeadMap A₁ B₁ L₁ → IsLeadMap A₂ B₂ L₂ →
      IsBoundedLead A₁ a → (∀ x ∈ interior strip, ∀ w, A₁ x (A₁ x w) = -w) →
      (∀ u ∈ interior strip, ‖A₂ u‖ ≤ a) →
      (∀ x ∈ interior strip, -3 * T / 2 ≤ (cornerCoordinate x).2 → A x = A₁ x ∧ B x = B₁ x) →
      (∀ x ∈ interior strip, (cornerCoordinate x).2 ≤ -T / 2 →
        A x = A₂ (stripPointAtCorner T x) ∧
          B x = (cornerFactor (A x) (cornerDerivative (cornerCoordinate x))⁻¹).comp
            (B₂ (stripPointAtCorner T x))) →
        (cornerPatchingOn (p := p) hA hsq hT).IsPatched L L₂ L₁ c (K / T) := by
  obtain ⟨S, hS0, hS⟩ := exists_slope_sideCut
  obtain ⟨C, hC0, hC⟩ := exists_norm_cornerValue_le d p a
  set cX := ‖cornerExtension d p‖
  set cR := ‖cornerRestriction d p‖
  have hX0 : 0 ≤ cX := norm_nonneg (cornerExtension d p)
  have hR0 : 0 ≤ cR := norm_nonneg (cornerRestriction d p)
  refine ⟨(1 + cX) * (1 + cR) * (4 + S) + (1 + C) * (1 + C), a * ((1 + C) * (S * (1 + cR))),
    by nlinarith [mul_nonneg hX0 hR0], by positivity,
    fun T hT A A₁ A₂ B B₁ B₂ hA hsq L L₁ L₂ hL hL₁ hL₂ hA₁ hsq₁ hA₂ h₁ h₂ => ?_⟩
  obtain ⟨hcE, hcR⟩ := hC A hA
  obtain ⟨hcE₁, -⟩ := hC A₁ hA₁
  obtain ⟨hb, hbins, hbpart, hboff, hdeep, hoff, hins⟩ := corner_cuts hT
  have hT0 : 0 < T := by linarith
  set k := S / T
  have hk0 : 0 ≤ k := by positivity
  have hkS : k ≤ S := div_le_self hS0 (by linarith)
  have hsl : ∀ t, |deriv (sideCut (-1) T T true) t| ≤ k ∧
      |deriv (sidePart (-1) T T true) t| ≤ k ∧ |deriv (cornerOff T) t| ≤ k := fun t => by
    have := hS (-1) T T true t
    have h' := (hS (-1) T T false t).1
    rw [abs_of_pos hT0] at this h'
    refine ⟨this.1, this.2, ?_⟩
    rw [show cornerOff T = fun t => 1 - sideCut (-1) T T false t from rfl, deriv_const_sub,
      abs_neg]
    exact h'
  have hslback : ∀ t, |deriv (fun t => sidePart (-1) T T true (t + sideShift (-1) T)) t| ≤ k :=
    fun t => by rw [deriv_comp_add_const]; exact (hsl _).2.1
  have hsec : ∀ {χ : ℝ → ℝ} {τ : ℝ} (h : IsShiftCut (∅ : Finset ℝ) ∅ χ τ),
      (∀ t, |deriv χ t| ≤ k) →
      ‖(shiftSections h : PuncturedSections d isSpaced_empty p →L[ℝ]
        PuncturedSections d isSpaced_empty p)‖ ≤ 3 + S := fun h hs =>
    (norm_shiftSections_le h hs).trans (by norm_num; linarith)
  have hval : ∀ {χ : ℝ → ℝ} {τ : ℝ} (h : IsShiftCut (∅ : Finset ℝ) ∅ χ τ),
      ‖(shiftValue h : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)) →L[ℝ] _)‖ ≤ 1 :=
    fun h => (norm_shiftTargets_le h).trans_eq (by norm_num)
  have hpiece : ∀ {χ : ℝ → ℝ} (h : IsShiftCut (∅ : Finset ℝ) ∅ χ 0),
      (∀ t, |deriv χ t| ≤ k) →
      ‖(cornerPiece h : PuncturedSections d isSpaced_zero p →L[ℝ] _)‖ ≤ cX * ((3 + S) * cR) :=
    fun h hs => (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hsec h hs) hR0)) hX0)
  have hone : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (M : V →L[ℝ] V) {b : ℝ},
      ‖M‖ ≤ b → ‖ContinuousLinearMap.id ℝ V - M‖ ≤ 1 + b := fun M _ hM =>
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hM)
  have hagree : ∀ η : PuncturedSections d isSpaced_zero p,
      ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ),
      (L η - L₁ η) x ≠ 0 → x ∈ earlyCornerZone ∧ (cornerCoordinate x).2 < -3 * T / 2 := fun η => by
    filter_upwards [Lp.coeFn_sub (L η) (L₁ η), hL.coeFn_jetEquation η, hL₁.coeFn_jetEquation η,
      Punctured.ae_mem_interior ({0} : Finset ℝ)] with x e₁ e₂ e₃ hx hne
    have hlt : (cornerCoordinate x).2 < -3 * T / 2 := by
      by_contra hle
      obtain ⟨eA, eB⟩ := h₁ x hx (not_lt.1 hle)
      exact hne (by rw [e₁, Pi.sub_apply, e₂, e₃, eA, eB, sub_self])
    exact ⟨⟨hx, by linarith⟩, hlt⟩
  refine ⟨by nlinarith [mul_nonneg hX0 hR0], ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun x => ?_, fun x => ?_,
    fun w => ?_, fun w => ?_⟩
  · refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hsec _ fun t => (hsl t).1) hX0)).trans ?_
    nlinarith [mul_nonneg hX0 hR0]
  · refine (hone _ (hpiece _ fun t => (hsl t).2.2)).trans ?_
    nlinarith [mul_nonneg hX0 hR0]
  · refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hsec _ hslback) hR0)).trans ?_
    nlinarith [mul_nonneg hX0 hR0]
  · refine (hone _ (hpiece _ fun t => (hsl t).2.1)).trans ?_
    nlinarith [mul_nonneg hX0 hR0]
  · refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (hval _) (norm_nonneg _)).trans
        ((one_mul _).trans_le hcR))).trans ?_
    nlinarith [mul_nonneg hX0 hR0]
  · refine (hone _ ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hcE
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_right (hval _) (norm_nonneg _)).trans ((one_mul _).trans_le hcR)))
      (norm_nonneg _) hC0))).trans ?_
    nlinarith [mul_nonneg hX0 hR0]
  -- the insertion of the strip
  · have hcut := isShiftCut_strip (isCutoff_corner T).1 (sideShift (-1) T)
    have hb' : ∀ t, -5 < t → sideCut (-1) T T true t = 0 := fun t ht => (hb t ht).1
    obtain ⟨s, hs, hse⟩ := exists_slope_part hcut (fun t => (hsl t).1) x
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := a) (g := cornerExtensionValue hA s) ?_).trans ?_
    swap
    · refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_of_opNorm_le _ hcE s).trans
        (mul_le_mul_of_nonneg_left hs hC0)) ha).trans ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_mul_eq_mul_div]
      nlinarith [mul_nonneg (mul_nonneg ha (norm_nonneg x)) (mul_nonneg hk0 hC0),
        mul_nonneg (mul_nonneg ha (norm_nonneg x)) (mul_nonneg hk0 hR0),
        mul_nonneg (mul_nonneg ha (norm_nonneg x)) (mul_nonneg (mul_nonneg hk0 hC0) hR0),
        mul_nonneg (mul_nonneg ha (norm_nonneg x)) hk0]
    simp only [cornerPatchingOn, ContinuousLinearMap.comp_apply]
    filter_upwards [Lp.coeFn_sub (L (cornerExtension d p (shiftSections hcut x)))
        (cornerExtensionValue hA (shiftValue hcut (L₂ x))),
      hL.coeFn_jetEquation (cornerExtension d p (shiftSections hcut x)),
      coeFn_cornerExtension (ae_shiftSections_eq_zero hcut hb' x),
      ae_cornerCoordinate (coeFn_shiftSections_empty hcut x),
      coeFn_cornerExtensionValue hA (shiftValue hcut (L₂ x)),
      ae_cornerCoordinate (coeFn_shiftValue_empty hcut (L₂ x)),
      ae_cornerCoordinate (ae_moveTime (hL₂.coeFn_jetEquation x) ∅ (sideShift (-1) T)),
      coeFn_cornerExtensionValue hA s, ae_cornerCoordinate hse,
      Punctured.ae_mem_interior ({0} : Finset ℝ)] with y e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ hy
    rw [e₁, Pi.sub_apply, e₂, e₃, e₅, e₈]
    by_cases hz : y ∈ earlyCornerZone
    swap
    · simp [hz, jetEquation_zero]
    rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hz, e₄, e₆, e₇, e₉,
      scale_empty, one_smul]
    set u := cornerCoordinate y
    set j := (x : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ)))
      (moveTime (sideShift (-1) T) u)
    set χ := sideCut (-1) T T true
    have key : jetEquation (A y) (scale ({0} : Finset ℝ) y • B y)
        (jetPull 1 0 (cornerScale y)
          (jetPull (χ u.2) (deriv χ u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) 1 j)) =
        cornerFactor (A y) (cornerScale y) (χ u.2 •
          jetEquation (A₂ (moveTime (sideShift (-1) T) u)) (B₂ (moveTime (sideShift (-1) T) u)) j +
            deriv χ u.2 • A y j.1) := by
      by_cases h0 : χ u.2 = 0
      · refine Eq.trans ?_ ((jetEquation_jetPull_turn (b₂ := (0 : _ →L[ℝ] _)) (hsq y hy) _
          (jetPull (χ u.2) (deriv χ u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) 1 j)).trans
            (congrArg _ ?_))
        · simp [jetEquation, h0]
        · rw [jetEquation_jetPull_cut, h0, zero_smul, zero_smul]
      · obtain ⟨eA, eB⟩ := h₂ y hy (hbins _ h0)
        rw [stripPointAtCorner_eq] at eA eB
        rw [show scale ({0} : Finset ℝ) y • B y = (cornerFactor (A y) (cornerScale y)).comp
            (B₂ (moveTime (sideShift (-1) T) u)) by
          rw [eB, ← ContinuousLinearMap.smul_comp, smul_cornerFactor, cornerScale],
          jetEquation_jetPull_turn (hsq y hy), jetEquation_jetPull_cut, ← eA]
    rw [key, ← map_sub, add_sub_cancel_left, ← map_smul (A y), cornerFactor_comm]
    exact (A y).le_of_opNorm_le (hA.norm_le y hy) _
  -- the insertion of the triangle
  · simp only [cornerPatchingOn, sub_apply, ContinuousLinearMap.id_apply, map_sub]
    set h := isShiftCut_strip (isCutoff_corner T).2.2 0
    have hg : cornerPieceValue hA h (L x - L₁ x) = L x - L₁ x :=
      cornerPieceValue_eq_self hA hsq h ((hagree x).mono fun y hy hne =>
        ⟨(hy hne).1, (hdeep _ (hy hne).2).1⟩)
    rw [map_sub] at hg
    rw [show L x - L (cornerPiece h x) - (L₁ x - cornerPieceValue hA h (L₁ x)) =
      -(L (cornerPiece h x) - cornerPieceValue hA h (L x)) by
        rw [← sub_eq_zero]
        refine Eq.trans ?_ (sub_eq_zero.2 hg.symm)
        abel, norm_neg]
    refine (norm_cornerPiece_comm_le hA hsq hA ha hsq hL h (fun t ht => (hb t ht).2.2)
      (fun t => (hsl t).2.2) hC0 hcE x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [mul_div_assoc, mul_div_assoc, ← div_mul_eq_mul_div]
    nlinarith [mul_nonneg ha (mul_nonneg hk0 hC0), mul_nonneg ha (mul_nonneg hk0 hR0),
      mul_nonneg ha hk0]
  -- the restriction to the strip
  · have hcut := isShiftCut_strip (isCutoff_cornerPart_back T (sideShift (-1) T))
      (-sideShift (-1) T)
    obtain ⟨s, hs, hse⟩ := exists_slope_part hcut hslback (cornerRestriction d p w)
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := a) (g := s) ?_).trans ?_
    swap
    · refine (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left
        ((cornerRestriction d p).le_opNorm w) hk0)) ha).trans ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_mul_eq_mul_div]
      nlinarith [mul_nonneg (mul_nonneg ha (norm_nonneg w)) (mul_nonneg hk0 hC0),
        mul_nonneg (mul_nonneg ha (norm_nonneg w)) (mul_nonneg (mul_nonneg hk0 hC0) hR0),
        mul_nonneg (mul_nonneg ha (norm_nonneg w)) hk0]
    simp only [cornerPatchingOn, ContinuousLinearMap.comp_apply]
    filter_upwards [Lp.coeFn_sub (shiftValue hcut (cornerRestrictionValue hA (L w)))
        (L₂ (shiftSections hcut (cornerRestriction d p w))),
      coeFn_shiftValue_empty hcut (cornerRestrictionValue hA (L w)),
      ae_moveTime (coeFn_cornerRestrictionValue hA (L w)) ∅ (-sideShift (-1) T),
      ae_moveTime (ae_cornerPoint (hL.coeFn_jetEquation w)) ∅ (-sideShift (-1) T),
      hL₂.coeFn_jetEquation (shiftSections hcut (cornerRestriction d p w)),
      coeFn_shiftSections_empty hcut (cornerRestriction d p w),
      ae_moveTime (coeFn_cornerRestriction w) ∅ (-sideShift (-1) T), hse,
      ae_moveTime (Punctured.ae_mem_interior (∅ : Finset ℝ)) ∅ (-sideShift (-1) T),
      Punctured.ae_mem_interior (∅ : Finset ℝ)]
      with y e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ hu hy
    rw [e₁, Pi.sub_apply, e₂, e₃, e₅, e₆, e₈, scale_empty, one_smul, jetEquation_jetPull_cut]
    set u := moveTime (-sideShift (-1) T) y with hudef
    set ρ := fun t => sidePart (-1) T T true (t + sideShift (-1) T) with hρ
    set jR := (cornerRestriction d p w : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) u
    have key : ρ y.2 • jetEquation (A₂ y) (B₂ y) jR = ρ y.2 • earlyZone.indicator
        (fun u => cornerFactor (A (cornerPoint u)) (cornerBack u) (L w (cornerPoint u))) u := by
      by_cases h0 : ρ y.2 = 0
      · simp [h0]
      have hu2 : u.2 ≤ -T / 2 := by
        have := hbpart _ h0
        simpa [hudef, moveTime] using this
      have he : u ∈ earlyZone := ⟨hu, by linarith⟩
      have hp := (cornerPoint_interior hu).1
      have ec := cornerCoordinate_cornerPoint_interior hu
      obtain ⟨eA, eB⟩ := h₂ (cornerPoint u) hp (by rw [ec]; exact hu2)
      rw [stripPointAtCorner_eq, ec, show moveTime (sideShift (-1) T) u = y by
        simp [hudef, moveTime]] at eA eB
      have hcomp : B₂ y = (cornerFactor (A (cornerPoint u)) (cornerBack u)).comp
          (scale ({0} : Finset ℝ) (cornerPoint u) • B (cornerPoint u)) := by
        rw [eB, ← ContinuousLinearMap.smul_comp, smul_cornerFactor,
          show (scale ({0} : Finset ℝ) (cornerPoint u) : ℂ) * (cornerDerivative u)⁻¹ =
            cornerScale (cornerPoint u) by rw [cornerScale, ec]]
        exact ContinuousLinearMap.ext fun v => (cornerFactor_mul_cancel (hsq _ hp)
          (by rw [mul_comm, (cornerBack_spec he).1]) _).symm
      rw [indicator_of_mem he, e₄, e₇ he.2, ← eA, hcomp,
        jetEquation_jetPull_turn (hsq _ hp)]
    rw [← key, sub_add_cancel_left, norm_neg, ← map_smul (A₂ y)]
    exact (A₂ y).le_of_opNorm_le (hA₂ y hy) _
  -- the restriction to the triangle
  · simp only [cornerPatchingOn, sub_apply, ContinuousLinearMap.id_apply, map_sub]
    set h := isShiftCut_strip (isCutoff_corner T).2.1 0
    have hg : cornerPieceValue hA h (L w - L₁ w) = L w - L₁ w :=
      cornerPieceValue_eq_self hA hsq h ((hagree w).mono fun y hy hne =>
        ⟨(hy hne).1, (hdeep _ (hy hne).2).2⟩)
    rw [map_sub] at hg
    rw [show L w - cornerPieceValue hA h (L w) - (L₁ w - L₁ (cornerPiece h w)) =
      L₁ (cornerPiece h w) - cornerPieceValue hA h (L₁ w) by
        rw [← sub_eq_zero]
        refine Eq.trans ?_ (sub_eq_zero.2 hg.symm)
        abel]
    refine (norm_cornerPiece_comm_le hA hsq hA₁ ha hsq₁ hL₁ h (fun t ht => (hb t ht).2.1)
      (fun t => (hsl t).2.1) hC0 hcE₁ w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [mul_div_assoc, mul_div_assoc, ← div_mul_eq_mul_div]
    nlinarith [mul_nonneg ha (mul_nonneg hk0 hC0), mul_nonneg ha (mul_nonneg hk0 hR0),
      mul_nonneg ha hk0]

end FarFloer.Signs
