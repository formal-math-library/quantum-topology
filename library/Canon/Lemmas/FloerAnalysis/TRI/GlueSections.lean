/-
Pieces on punctured strips and their spliced sections.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GlueCuts
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedPieces

/-!
# Pieces on punctured strips

A piece is a zero of a quasilinear equation on a punctured strip together with a map to a complete
space that sees a window of heights; it is nondegenerate when the two make the linearisation
bijective.  Two pieces are joined
when the term of order zero of the first vanishes at the zero section high up and the two zeros
are small at the common end; coefficients on the glued strip are glued when each side is near the
moved coefficients of its piece.

## Main definitions

* `FloerAnalysis.Punctured.IsStoredJets`: jets that are the stored ones.
* `FloerAnalysis.Punctured.shiftSections`: a shift between spaces of sections.
* `FloerAnalysis.Punctured.PuncturedPiece`: a piece; `PuncturedPiece.IsNondegenerate`: its
  normalisation makes the linearisation bijective.
* `FloerAnalysis.Punctured.IsJoinedPieces`, `FloerAnalysis.Punctured.IsGluedCoefficients`.
* `FloerAnalysis.Punctured.gluedSection`: the spliced section.

## Main results

* `FloerAnalysis.Punctured.coeFn_jets_shiftSections`: the jets of a moved section.
* `FloerAnalysis.Punctured.IsShiftCut.isWeightedMove`: a shift is a weighted move.
-/

open MeasureTheory Set Filter Topology Metric HeegaardFloer
open scoped Real ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

open GLUB (Jets Coefficients)

variable {C C' : Finset ℝ} {χ : ℝ → ℝ} {τ : ℝ}

/-- The ratio of the scales at a point and at the translated point. -/
def scaleRatio (C C' : Finset ℝ) (τ : ℝ) (x : ℝ × ℝ) : ℝ :=
  scale C' x * unscale C (moveTime τ x)

theorem scaleRatio_nonneg (C C' : Finset ℝ) (τ : ℝ) (x : ℝ × ℝ) : 0 ≤ scaleRatio C C' τ x :=
  mul_nonneg (scale_spec C' x).1.le (Real.sqrt_nonneg _)

@[simp]
theorem moveTime_neg_moveTime (τ : ℝ) (x : ℝ × ℝ) : moveTime (-τ) (moveTime τ x) = x := by
  simp [moveTime]

/-- The ratios of a translation and of its inverse are inverse to each other. -/
theorem scaleRatio_mul_scaleRatio (C C' : Finset ℝ) (τ : ℝ) (x : ℝ × ℝ) :
    scaleRatio C' C (-τ) (moveTime τ x) * scaleRatio C C' τ x = 1 := by
  have h₁ := (scale_spec C' x).2.2
  have h₂ := (scale_spec C (moveTime τ x)).2.2
  simp only [scaleRatio, moveTime_neg_moveTime]
  linear_combination h₂ + (scale C (moveTime τ x) * unscale C (moveTime τ x)) * h₁

/-- What holds almost everywhere holds at almost all translated points. -/
theorem ae_moveTime {P : ℝ × ℝ → Prop} (h : ∀ᵐ y ∂puncturedMeasure C, P y) (C' : Finset ℝ)
    (τ : ℝ) : ∀ᵐ x ∂puncturedMeasure C', P (moveTime τ x) := by
  rw [ae_puncturedMeasure] at h ⊢
  exact (measurePreserving_moveTime τ).quasiMeasurePreserving.ae h

/-- A shift is a weighted move on the region of its cut-off. -/
theorem IsShiftCut.isWeightedMove (h : IsShiftCut C C' χ τ) :
    IsWeightedMove (puncturedMeasure C') (puncturedMeasure C) (shiftRegion χ) (moveTime τ)
      (scaleRatio C C' τ) (1 + 9 * (C.card + C'.card) : ℕ) := by
  have hm := (measurePreserving_moveTime τ).measurable
  refine ⟨measurableSet_shiftRegion χ, hm, h.map_moveTime_le.trans ?_,
    (measurable_scale C').1.mul ((measurable_scale C).2.comp hm), ?_⟩
  · refine Measure.le_iff.2 fun s _ => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 (Nat.cast_le.2 (by omega))) le_rfl
  · filter_upwards [ae_restrict_mem (measurableSet_shiftRegion χ)] with x hx
    rw [abs_of_nonneg (scaleRatio_nonneg C C' τ x)]
    refine (h.scale_mul_unscale_le hx.2).trans ((Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) C.card, Nat.cast_nonneg (α := ℝ) C'.card]

/-- Off its region a cut-off vanishes with its slope, almost everywhere on the strip. -/
theorem ae_cut_eq_zero (C' : Finset ℝ) (χ : ℝ → ℝ) :
    ∀ᵐ x ∂puncturedMeasure C', x ∉ shiftRegion χ → χ x.2 = 0 ∧ deriv χ x.2 = 0 :=
  (ae_mem_interior C').mono fun _ hs hx => eq_zero_of_notMem fun ht => hx ⟨interior_subset hs, ht⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The moved and cut off values of the equation. -/
theorem coeFn_shiftValue_smul (h : IsShiftCut C C' χ τ) (f : Lp V p (puncturedMeasure C)) :
    shiftValue h f =ᵐ[puncturedMeasure C']
      fun x => χ x.2 • scaleRatio C C' τ x • f (moveTime τ x) :=
  (coeFn_shiftValue h f).mono fun x hx => by
    simp only [hx, shiftValueField, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      scaleRatio]

variable [CompleteSpace V] {R : Submodule ℝ V} {hC : IsSpaced C} {hC' : IsSpaced C'}

/-- The values and derivatives are the stored ones. -/
def IsStoredJets (J : Jets (puncturedMeasure C) p V (puncturedSpace R hC p)) : Prop :=
  ∀ ξ : puncturedSpace R hC p, ∀ᵐ x ∂puncturedMeasure C,
    J.val ξ x = ((ξ : Lp (V × V × V) p (puncturedMeasure C)) x).1 ∧
      J.ds ξ x = ((ξ : Lp (V × V × V) p (puncturedMeasure C)) x).2.1 ∧
      J.dt ξ x = ((ξ : Lp (V × V × V) p (puncturedMeasure C)) x).2.2

/-- The stored values and derivatives are bounded by the section. -/
theorem IsStoredJets.norm_le {J : Jets (puncturedMeasure C) p V (puncturedSpace R hC p)}
    (hJ : IsStoredJets J) : ‖J.val‖ ≤ 1 ∧ ‖J.ds‖ ≤ 1 ∧ ‖J.dt‖ ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_ <;>
    rw [one_mul, Submodule.coe_norm] <;> refine Lp.norm_le_norm_of_ae_le ?_ <;>
    filter_upwards [hJ ξ] with x hx
  · rw [hx.1]; exact norm_fst_le _
  · rw [hx.2.1]; exact (norm_fst_le _).trans (norm_snd_le _)
  · rw [hx.2.2]; exact (norm_snd_le _).trans (norm_snd_le _)

/-- A shift between spaces of sections. -/
def shiftSections (h : IsShiftCut C C' χ τ) :
    puncturedSpace R hC p →L[ℝ] puncturedSpace R hC' p :=
  ((shiftJets h).comp (puncturedSpace R hC p).subtypeL).codRestrict _
    fun ξ => shiftJets_mem h hC hC' ξ.2

@[simp]
theorem coe_shiftSections (h : IsShiftCut C C' χ τ) (ξ : puncturedSpace R hC p) :
    (shiftSections (hC' := hC') h ξ : Lp (V × V × V) p (puncturedMeasure C')) =
      shiftJets h (ξ : Lp (V × V × V) p (puncturedMeasure C)) :=
  rfl

/-- The values and derivatives of a moved section. -/
theorem coeFn_jets_shiftSections (h : IsShiftCut C C' χ τ)
    {J : Jets (puncturedMeasure C) p V (puncturedSpace R hC p)} (hJ : IsStoredJets J)
    {J' : Jets (puncturedMeasure C') p V (puncturedSpace R hC' p)} (hJ' : IsStoredJets J')
    (ξ : puncturedSpace R hC p) : ∀ᵐ x ∂puncturedMeasure C',
    J'.val (shiftSections h ξ) x = χ x.2 • J.val ξ (moveTime τ x) ∧
      J'.ds (shiftSections h ξ) x = χ x.2 • scaleRatio C C' τ x • J.ds ξ (moveTime τ x) ∧
      J'.dt (shiftSections h ξ) x = χ x.2 • scaleRatio C C' τ x • J.dt ξ (moveTime τ x) +
        (scale C' x * deriv χ x.2) • J.val ξ (moveTime τ x) := by
  filter_upwards [hJ' (shiftSections h ξ), ae_moveTime (hJ ξ) C' τ,
    coeFn_shiftJets h (ξ : Lp (V × V × V) p (puncturedMeasure C))] with x ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ e
  rw [a₁, a₂, a₃, b₁, b₂, b₃, coe_shiftSections, e, shiftField, jetPull_apply]
  simp [scaleRatio, mul_smul]

/-- A piece: an equation on a punctured strip, a zero with values well inside the ball, and a map
to `G` that sees the heights of a window. -/
structure PuncturedPiece (R : Submodule ℝ V) (hC : IsSpaced C) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] where
  /-- The values and derivatives. -/
  jets : Jets (puncturedMeasure C) p V (puncturedSpace R hC p)
  isStoredJets : IsStoredJets jets
  /-- The coefficients. -/
  coeff : Coefficients (puncturedMeasure C) p V
  /-- The zero. -/
  sol : puncturedSpace R hC p
  ae_norm_sol_le : ∀ᵐ x ∂puncturedMeasure C, ‖jets.val sol x‖ ≤ coeff.radius / 2
  op_sol : coeff.op jets sol = 0
  /-- The normalisation. -/
  functional : puncturedSpace R hC p →L[ℝ] G
  /-- The window that it sees. -/
  window : ℝ
  functional_eq_zero : ∀ ξ : puncturedSpace R hC p, (∀ᵐ x ∂puncturedMeasure C,
    |x.2| ≤ window → (ξ : Lp (V × V × V) p (puncturedMeasure C)) x = 0) → functional ξ = 0

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The zero of a piece is in the ball of its coefficients. -/
theorem PuncturedPiece.inBall (P : PuncturedPiece R hC p G) : P.coeff.InBall P.jets P.sol := by
  filter_upwards [P.ae_norm_sol_le] with x hx
  exact mem_closedBall_zero_iff.2 (hx.trans (half_le_self P.coeff.radius_pos.le))

/-- The normalisation makes the linearisation at the zero bijective. -/
def PuncturedPiece.IsNondegenerate (P : PuncturedPiece R hC p G) : Prop :=
  ∃ e : puncturedSpace R hC p ≃L[ℝ] Lp V p (puncturedMeasure C) × G,
    ∀ ξ, e ξ = (P.coeff.deriv P.jets P.inBall ξ, P.functional ξ)

/-- Sections that agree on the window have the same normalisation. -/
theorem PuncturedPiece.functional_congr (P : PuncturedPiece R hC p G)
    {ξ ξ' : puncturedSpace R hC p} (h : ∀ᵐ x ∂puncturedMeasure C, |x.2| ≤ P.window →
      (ξ : Lp (V × V × V) p (puncturedMeasure C)) x =
        (ξ' : Lp (V × V × V) p (puncturedMeasure C)) x) :
    P.functional ξ = P.functional ξ' := by
  rw [← sub_eq_zero, ← map_sub]
  refine P.functional_eq_zero _ ?_
  filter_upwards [h, Lp.coeFn_sub (ξ : Lp (V × V × V) p (puncturedMeasure C))
    (ξ' : Lp (V × V × V) p (puncturedMeasure C))] with x hx hs h'
  rw [Submodule.coe_sub, hs, Pi.sub_apply, hx h', sub_self]

/-- The height towards the common end of the piece `k`. -/
def endHeight (k : Bool) (x : ℝ × ℝ) : ℝ :=
  bif k then -x.2 else x.2

/-- The heights of the glued strip at which the coefficients are compared with those of the
piece `k`: those at which patching can see the piece. -/
def neckSide (T : ℝ) (k : Bool) : Set ℝ :=
  bif k then Ici (T / 2) else Iic (3 * T / 2)

variable {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]

/-- The two pieces are joined at the free ends: beyond `R₀` the term of order zero of the first
vanishes at the zero section, and the values of both zeros tend to zero at the common end. -/
structure IsJoinedPieces (P : ∀ k, PuncturedPiece R (hC k) p (G k)) (R₀ : ℝ) : Prop where
  radius_eq : (P true).coeff.radius = (P false).coeff.radius
  zero_end : ∀ᵐ x ∂puncturedMeasure (C false), R₀ ≤ x.2 → (P false).coeff.b x 0 = 0
  small : ∀ k, ∀ ε > 0, ∃ R', ∀ᵐ x ∂puncturedMeasure (C k),
    R' ≤ endHeight k x → ‖(P k).jets.val (P k).sol x‖ ≤ ε

/-- Coefficients on the glued strip whose bound is `B` and that, on the side of each piece, are
within `δ` of those of the piece moved to its place; at the zero section the terms of order zero
may differ only over the core of height `R₀` of the piece. -/
structure IsGluedCoefficients (P : ∀ k, PuncturedPiece R (hC k) p (G k)) {T : ℝ}
    (c : Coefficients (puncturedMeasure (gluePunctures C T)) p V) (R₀ B δ : ℝ) : Prop where
  radius_eq : ∀ k, c.radius = (P k).coeff.radius
  bound_le : c.bound ≤ B
  near : ∀ k, ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), x.2 ∈ neckSide T k →
    ∀ z ∈ closedBall (0 : V) (P k).coeff.radius,
      ‖c.a x z - (P k).coeff.a (moveTime (glueShift T k) x) z‖ ≤ δ ∧
      ‖c.Da x z - (P k).coeff.Da (moveTime (glueShift T k) x) z‖ ≤ δ ∧
      ‖c.Db x z - scaleRatio (C k) (gluePunctures C T) (glueShift T k) x •
        (P k).coeff.Db (moveTime (glueShift T k) x) z‖ ≤ δ ∧
      ‖c.b x z - scaleRatio (C k) (gluePunctures C T) (glueShift T k) x •
        (P k).coeff.b (moveTime (glueShift T k) x) z‖ ≤
          δ * (‖z‖ + (core (C k) R₀).indicator 1 (moveTime (glueShift T k) x))

/-- The spliced section: both zeros moved to their places, cut off and added. -/
def gluedSection (P : ∀ k, PuncturedPiece R (hC k) p (G k)) {T : ℝ} (hN : IsLongNeck C T) :
    puncturedSpace R (hN.isSpaced hC) p :=
  ∑ k, shiftSections (hN.isShiftCut_splice k) (P k).sol

/-- The normalisation of the piece `k` read on the glued strip. -/
def gluedFunctional (P : ∀ k, PuncturedPiece R (hC k) p (G k)) {T : ℝ} (hN : IsLongNeck C T)
    (k : Bool) : puncturedSpace R (hN.isSpaced hC) p →L[ℝ] G k :=
  (P k).functional.comp (shiftSections (hN.isShiftCut_res k))

/-- On the side of a piece the ratio of the scales is at most one. -/
theorem scaleRatio_le_one (C : Bool → Finset ℝ) (T : ℝ) (k : Bool) (x : ℝ × ℝ) :
    scaleRatio (C k) (gluePunctures C T) (glueShift T k) x ≤ 1 := by
  have h1 : 0 < unscale (gluePunctures C T) x :=
    zero_lt_one.trans_le (Real.one_le_sqrt.2 (one_le_puncturedDensity _ _))
  rw [scaleRatio, scale, ← div_eq_inv_mul, div_le_one h1]
  refine Real.sqrt_le_sqrt (add_le_add le_rfl ?_)
  set g : ℝ → ℝ := fun c => ‖cornerDeriv c (Complex.equivRealProdCLM.symm x)‖ ^ 2
  calc ∑ d ∈ C k, ‖cornerDeriv d (Complex.equivRealProdCLM.symm (moveTime (glueShift T k) x))‖ ^ 2
      = ∑ c ∈ (C k).image (· + glueShift T k), g c := by
        rw [Finset.sum_image fun a _ b _ h => add_right_cancel h]
        refine Finset.sum_congr rfl fun d _ => ?_
        show _ = ‖cornerDeriv (d + glueShift T k) _‖ ^ 2
        rw [← cornerDeriv_moveTime (d + glueShift T k) (glueShift T k), add_sub_cancel_right]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
        exact mem_gluePunctures_of_mem (k := k) (by simpa using hd)) fun _ _ _ => sq_nonneg _

end FloerAnalysis.Punctured
