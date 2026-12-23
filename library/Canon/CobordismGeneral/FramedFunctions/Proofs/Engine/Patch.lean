import Canon.CobordismLow.DimensionTwo.Proofs.Generic.Fibrewise
import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Jets
import Canon.Lemmas.CobordismLow.Plateau
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Patches of labelled families on lines with several transverse variables

In a fibre `ℝ × E` the lines are those of the first variable and the transverse directions are the
vectors `(0, v)`.  A family `G` which agrees with `F` near both ends of an interval is cut into `F`
over the support of a cut-off `θ` of the parameters, after multiplication by a small positive
number.  The result is valid where `θ` is one and `G` is, and its transverse derivatives change by
no more than the bounds of `F` and of `θ` allow.

## Main definitions

* `CobordismGeneral.Engine.lineParam`, `CobordismGeneral.Engine.linePoint`: lines and their points.
* `CobordismGeneral.Engine.IsValidPoint`: validity of a labelled family at a point.

## Main results

* `CobordismGeneral.Engine.exists_patch`: the patched family.
-/

open Set Filter Function Canon.Bordism Metric
open CobordismLow
open CobordismLow.DimensionTwo (IsValidAt)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Engine

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P]
  [NormedSpace ℝ P]

/-- The parameters of the line through a point. -/
def lineParam (q : (ℝ × E) × P) : E × P := (q.1.2, q.2)

/-- The point of a line at a time. -/
def linePoint (s : ℝ) (z : E × P) : (ℝ × E) × P := ((s, z.1), z.2)

omit [NormedSpace ℝ E] [NormedSpace ℝ P] in
/-- The points of lines depend continuously on the time and the line. -/
theorem continuous_linePoint : Continuous fun w : ℝ × (E × P) ↦ linePoint w.1 w.2 := by
  unfold linePoint
  fun_prop

omit [NormedSpace ℝ E] [NormedSpace ℝ P] in
/-- The line through a point depends continuously on it. -/
theorem continuous_lineParam : Continuous (lineParam : (ℝ × E) × P → E × P) := by
  unfold lineParam
  fun_prop

/-- The labelled family is valid at a point, as a function on the line through it. -/
def IsValidPoint (F g : (ℝ × E) × P → ℝ) (q : (ℝ × E) × P) : Prop :=
  IsValidAt (fun u ↦ F (linePoint u (lineParam q))) (fun u ↦ g (linePoint u (lineParam q))) q.1.1

omit [NormedSpace ℝ E] [NormedSpace ℝ P] in
/-- Validity at a point depends on the family near it and on the label there. -/
theorem IsValidPoint.congr {F g F' g' : (ℝ × E) × P → ℝ} {q : (ℝ × E) × P}
    (h : IsValidPoint F g q) (hF : F' =ᶠ[𝓝 q] F) (hg : g' q = g q) : IsValidPoint F' g' q :=
  IsValidAt.congr h (((continuous_linePoint.comp (Continuous.prodMk_left (lineParam q))).tendsto'
    q.1.1 q rfl).eventually hF) hg

omit [NormedSpace ℝ P] in
/-- A family smooth along the fibres `ℝ × E` is smooth along the lines of the first variable. -/
theorem isSmoothAlongFibres_lines {f : (ℝ × E) × P → ℝ} (hf : IsSmoothAlongFibres f univ) :
    IsSmoothAlongFibres (fun q : ℝ × E × P ↦ f ((q.1, q.2.1), q.2.2)) univ :=
  IsSmoothAlongFibres.comp (f := fun q : ℝ × E × P ↦ (q.1, q.2.1))
    (h := fun w : (ℝ × E) × E × P ↦ f (w.1, w.2.2)) (hf.pullback continuous_snd)
    (IsSmoothAlongFibres.of_contDiff_param (g := fun w : ℝ × E ↦ w) contDiff_id
      (φ := fun z : E × P ↦ z.1) continuous_fst univ) isOpen_univ
    (by simp) fun _ _ ↦ by simp

omit [NormedSpace ℝ P] in
/-- Validity is an open condition on the points. -/
theorem isOpen_setOf_isValidPoint {f g : (ℝ × E) × P → ℝ} (hf : IsSmoothAlongFibres f univ)
    (hg : Continuous g) : IsOpen {q | IsValidPoint f g q} := by
  have h := DimensionTwo.isOpen_setOf_isValidAt
    ((isSmoothAlongFibres_lines hf).contDiffAlongFibres 2)
    (G := fun w ↦ g (linePoint w.1 w.2)) (hg.comp continuous_linePoint)
  exact h.preimage (f := fun q : (ℝ × E) × P ↦ (q.1.1, lineParam q))
    ((by fun_prop : Continuous fun q : (ℝ × E) × P ↦ q.1.1).prodMk continuous_lineParam)

omit [NormedSpace ℝ P] in
/-- The derivative of a family along a straight segment in a transverse direction. -/
theorem hasDerivAt_transverse {f : (ℝ × E) × P → ℝ} (hf : IsSmoothAlongFibres f univ) (s : ℝ)
    (x v : E) (p : P) :
    HasDerivAt (fun r : ℝ ↦ f ((s, x + r • v), p)) (fibreDeriv f ((s, x), p) (0, v)) 0 :=
  (hf.hasFDerivAt (q := ((s, x), p)) trivial).comp_hasDerivAt_of_eq 0
    (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) s)
      (show HasDerivAt (fun r : ℝ ↦ x + r • v) v 0 by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)) (by simp)

omit [NormedSpace ℝ P] in
/-- A transverse bound on the derivative bounds a family along transverse segments. -/
theorem abs_sub_le_of_transverse {f : (ℝ × E) × P → ℝ} (hf : IsSmoothAlongFibres f univ) {s : ℝ}
    {p : P} {S : Set E} (hS : Convex ℝ S) {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ x ∈ S, ∀ v, |fibreDeriv f ((s, x), p) (0, v)| ≤ L * ‖v‖) {x y : E} (hx : x ∈ S)
    (hy : y ∈ S) : |f ((s, x), p) - f ((s, y), p)| ≤ L * ‖x - y‖ := by
  refine hS.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e ↦ f ((s, e), p))
    (f' := fun e ↦ (fibreDeriv f ((s, e), p)).comp (ContinuousLinearMap.inr ℝ ℝ E))
    (fun e _ ↦ ((hf.hasFDerivAt (q := ((s, e), p)) trivial).comp e
      ((hasFDerivAt_const s e).prodMk (hasFDerivAt_id e))).hasFDerivWithinAt)
    (fun e he ↦ ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ ?_) hy hx
  simpa using hd e he v

omit [NormedSpace ℝ P] in
/-- Some positive multiple of a family is small with its derivative on a compact set of segments
of lines. -/
theorem exists_scale {G : (ℝ × E) × P → ℝ} (hG : IsSmoothAlongFibres G univ) {Q : Set (E × P)}
    (hQ : IsCompact Q) (a b : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ ∀ z ∈ Q, ∀ s ∈ Icc a b, κ * |G (linePoint s z)| ≤ ν ∧
      ∀ v, κ * |fibreDeriv G (linePoint s z) (0, v)| ≤ ν * ‖v‖ := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod hQ).image continuous_linePoint
    ).exists_bound_of_continuousOn ((continuousOn_univ.1 hG.continuousOn).prodMk
      (continuousOn_univ.1 (hG.fibreDeriv isOpen_univ).continuousOn)).continuousOn
  refine ⟨min 1 (ν / (max M 0 + 1)), lt_min one_pos (by positivity), min_le_left _ _,
    fun z hz s hs ↦ ?_⟩
  have h := hM _ ⟨(s, z), ⟨hs, hz⟩, rfl⟩
  simp only [norm_prod_le_iff, Real.norm_eq_abs] at h
  refine ⟨(mul_le_mul (min_le_right _ _) (h.1.trans ((le_max_left M 0).trans
    (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _) (by positivity)).trans
      (div_mul_cancel₀ ν (by positivity)).le, fun v ↦ ?_⟩
  have hv : |fibreDeriv G (linePoint s z) (0, v)| ≤ (max M 0 + 1) * ‖v‖ := by
    refine ((fibreDeriv G (linePoint s z)).le_opNorm ((0 : ℝ), v)).trans
      (mul_le_mul (by linarith [h.2, le_max_left M 0]) (by simp) (norm_nonneg _) (by positivity))
  refine (mul_le_mul (min_le_right _ _) hv (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [← mul_assoc, div_mul_cancel₀ ν (by positivity)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A family equal near a time to a positive multiple of a valid one, with its label, is valid. -/
theorem IsValidPoint.of_eq_mul {G gG F' g' : (ℝ × E) × P → ℝ} {z : E × P}
    (hG : ContDiff ℝ ∞ fun u ↦ G (linePoint u z))
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) {a b s : ℝ} (hs : s ∈ Ioo a b) (hpos : 0 < r s)
    (heq : ∀ u ∈ Ioo a b, F' (linePoint u z) = r u * G (linePoint u z) ∧
      g' (linePoint u z) = gG (linePoint u z))
    (h : IsValidPoint G gG (linePoint s z)) : IsValidPoint F' g' (linePoint s z) :=
  IsValidAt.congr (h.mul (contDiff_infty.1 hG 2) (contDiff_infty.1 hr 2) hpos)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ (heq u hu).1) (heq s hs).2

/-- The change of the transverse derivatives made by cutting a multiple of `G` into `F`. -/
theorem fibreDeriv_sub_of_eq_cut {F G F' : (ℝ × E) × P → ℝ} (hF : IsSmoothAlongFibres F univ)
    (hG : IsSmoothAlongFibres G univ) (hF' : IsSmoothAlongFibres F' univ) {θ : E × P → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {χ : ℝ → ℝ} {κ : ℝ}
    (heq : ∀ q, F' q = F q + θ (lineParam q) * χ q.1.1 * (κ * G q - F q)) (s : ℝ) (x v : E)
    (p : P) :
    fibreDeriv F' ((s, x), p) (0, v) - fibreDeriv F ((s, x), p) (0, v) =
      fderiv ℝ (fun y ↦ θ (y, p)) x v * χ s * (κ * G ((s, x), p) - F ((s, x), p)) +
        θ (x, p) * χ s *
          (κ * fibreDeriv G ((s, x), p) (0, v) - fibreDeriv F ((s, x), p) (0, v)) := by
  have hθd : HasDerivAt (fun r : ℝ ↦ θ (x + r • v, p) * χ s)
      (fderiv ℝ (fun y ↦ θ (y, p)) x v * χ s) 0 :=
    ((((hθ.comp (by fun_prop : ContDiff ℝ ∞ fun y : E ↦ (y, p))).differentiable (by simp)
      ).differentiableAt (x := x)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
        (by simp)).mul_const (χ s)
  have hd := (hasDerivAt_transverse hF s x v p).add
    (hθd.mul (((hasDerivAt_transverse hG s x v p).const_mul κ).sub
      (hasDerivAt_transverse hF s x v p)))
  rw [(hasDerivAt_transverse hF' s x v p).unique
    (hd.congr_of_eventuallyEq (.of_forall fun r ↦ heq _)), add_sub_cancel_left]
  simp

/-- Cutting a small multiple of `G` into `F` changes transverse derivatives by no more than the
bounds of `F` and of the cut-off allow. -/
theorem abs_fibreDeriv_sub_le_of_eq_cut {F G F' : (ℝ × E) × P → ℝ}
    (hF : IsSmoothAlongFibres F univ) (hG : IsSmoothAlongFibres G univ)
    (hF' : IsSmoothAlongFibres F' univ) {θ : E × P → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ₀ : ∀ z, θ z ∈ Icc (0 : ℝ) 1) {Q : Set (E × P)} (hQ : IsCompact Q)
    (hθQ : ∀ z, z ∉ Q → θ z = 0) {χ : ℝ → ℝ} (hχ₀ : ∀ s, χ s ∈ Icc (0 : ℝ) 1) {I : Set ℝ}
    (hχout : ∀ s ∉ I, χ s = 0) {κ : ℝ} (hκ : 0 < κ)
    (heq : ∀ q, F' q = F q + θ (lineParam q) * χ q.1.1 * (κ * G q - F q)) {B₀ B₁ Cθ ν : ℝ}
    (hB₀' : 0 ≤ B₀) (hB₁' : 0 ≤ B₁) (hν : 0 < ν)
    (hB₀ : ∀ z ∈ Q, ∀ s ∈ I, |F (linePoint s z)| ≤ B₀)
    (hB₁ : ∀ z ∈ Q, ∀ s ∈ I, ∀ v, |fibreDeriv F (linePoint s z) (0, v)| ≤ B₁ * ‖v‖)
    (hκM : ∀ z ∈ Q, ∀ s ∈ I, κ * |G (linePoint s z)| ≤ ν ∧
      ∀ v, κ * |fibreDeriv G (linePoint s z) (0, v)| ≤ ν * ‖v‖)
    (hCθ : ∀ z : E × P, ‖fderiv ℝ (fun y ↦ θ (y, z.2)) z.1‖ ≤ Cθ) (s : ℝ) (x v : E) (p : P) :
    |fibreDeriv F' ((s, x), p) (0, v) - fibreDeriv F ((s, x), p) (0, v)| ≤
      (Cθ * (B₀ + ν) + B₁ + ν) * ‖v‖ := by
  rw [fibreDeriv_sub_of_eq_cut hF hG hF' hθ heq]
  have hCθ' : 0 ≤ Cθ := (norm_nonneg _).trans (hCθ (x, p))
  by_cases hq : (x, p) ∈ Q ∧ s ∈ I
  · obtain ⟨h₁, h₂⟩ := hκM _ hq.1 s hq.2
    have h₁ : κ * |G ((s, x), p)| ≤ ν := h₁
    have h₂ : κ * |fibreDeriv G ((s, x), p) (0, v)| ≤ ν * ‖v‖ := h₂ v
    have hχ : |χ s| ≤ 1 := (abs_of_nonneg (hχ₀ s).1).trans_le (hχ₀ s).2
    have e₀ : |κ * G ((s, x), p) - F ((s, x), p)| ≤ B₀ + ν := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hκ]
      linarith [show |F ((s, x), p)| ≤ B₀ from hB₀ _ hq.1 s hq.2]
    have e₁ : |κ * fibreDeriv G ((s, x), p) (0, v) - fibreDeriv F ((s, x), p) (0, v)|
        ≤ (B₁ + ν) * ‖v‖ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hκ, add_mul]
      linarith [show |fibreDeriv F ((s, x), p) (0, v)| ≤ B₁ * ‖v‖ from hB₁ _ hq.1 s hq.2 v]
    have eθ : |fderiv ℝ (fun y ↦ θ (y, p)) x v| ≤ Cθ * ‖v‖ :=
      ((fderiv ℝ (fun y ↦ θ (y, p)) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hCθ (x, p)) (norm_nonneg v))
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    rw [abs_of_nonneg (hθ₀ (x, p)).1]
    have := mul_le_mul (mul_le_mul eθ hχ (abs_nonneg _) (by positivity)) e₀ (abs_nonneg _)
      (by positivity)
    have := mul_le_mul (mul_le_one₀ (hθ₀ (x, p)).2 (abs_nonneg _) hχ) e₁ (abs_nonneg _) zero_le_one
    linarith
  · have h0 : fderiv ℝ (fun y ↦ θ (y, p)) x v * χ s = 0 := by
      rcases not_and_or.1 hq with h | h
      · refine mul_eq_zero_of_left ?_ _
        rw [Filter.EventuallyEq.fderiv_eq (show (fun y ↦ θ (y, p)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) from
          eventually_of_mem ((hQ.isClosed.isOpen_compl.preimage
            (by fun_prop : Continuous fun y : E ↦ (y, p))).mem_nhds h) fun y hy ↦ hθQ _ hy)]
        simp
      · exact mul_eq_zero_of_right _ (hχout _ h)
    have hc : θ (x, p) * χ s = 0 := (not_and_or.1 hq).elim
      (fun h ↦ mul_eq_zero_of_left (hθQ _ h) _) fun h ↦ mul_eq_zero_of_right _ (hχout _ h)
    rw [h0, hc]
    simp
    positivity

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Cutting a positive multiple of a valid family into another keeps validity on a line where, at
each time, the cut-off is one or the two families agree with their labels. -/
theorem IsValidPoint.of_eq_cut {F G gF gG F' g' : (ℝ × E) × P → ℝ} {z : E × P}
    (hG : ContDiff ℝ ∞ fun u ↦ G (linePoint u z)) {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t)
    (ht₀ : ∀ u, t u ∈ Icc (0 : ℝ) 1) {κ : ℝ} (hκ : 0 < κ) {a b s : ℝ} (hs : s ∈ Ioo a b)
    (heq : ∀ u, F' (linePoint u z) =
        F (linePoint u z) + t u * (κ * G (linePoint u z) - F (linePoint u z)) ∧
      g' (linePoint u z) = gF (linePoint u z) + t u * (gG (linePoint u z) - gF (linePoint u z)))
    (hagree : ∀ u ∈ Ioo a b, t u = 1 ∨
      (G (linePoint u z) = F (linePoint u z) ∧ gG (linePoint u z) = gF (linePoint u z)))
    (h : IsValidPoint G gG (linePoint s z)) : IsValidPoint F' g' (linePoint s z) := by
  have hr : 0 < 1 + t s * (κ - 1) := by
    nlinarith [(ht₀ s).1, (ht₀ s).2, mul_nonneg (ht₀ s).1 hκ.le]
  refine IsValidPoint.of_eq_mul hG (contDiff_const.add (ht.mul contDiff_const)) hs hr
    (fun u hu ↦ ?_) h
  rw [(heq u).1, (heq u).2]
  rcases hagree u hu with h₁ | ⟨h₁, h₂⟩
  · rw [h₁]
    constructor <;> ring
  · rw [h₁, h₂]
    constructor <;> ring

/-- The family `G`, equal to `F` near the ends of an interval, patched into `F` over the support
of a cut-off `θ` of the parameters after scaling it down. -/
theorem exists_patch {F G : (ℝ × E) × P → ℝ} (hF : IsSmoothAlongFibres F univ)
    (hG : IsSmoothAlongFibres G univ) {gF gG : (ℝ × E) × P → ℝ} (hgF : Continuous gF)
    (hgG : Continuous gG) {θ : E × P → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ₀ : ∀ z, θ z ∈ Icc (0 : ℝ) 1)
    {Q : Set (E × P)} (hQ : IsCompact Q) (hθQ : ∀ z, z ∉ Q → θ z = 0) {a b ε : ℝ} (hε : 0 < ε)
    {B₀ B₁ Cθ : ℝ}
    (hends : ∀ z ∈ Q, ∀ s ∈ Icc a (a + ε) ∪ Icc (b - ε) b,
      G (linePoint s z) = F (linePoint s z) ∧ gG (linePoint s z) = gF (linePoint s z))
    (hB₀ : ∀ z ∈ Q, ∀ s ∈ Icc a b, |F (linePoint s z)| ≤ B₀)
    (hB₁ : ∀ z ∈ Q, ∀ s ∈ Icc a b, ∀ v, |fibreDeriv F (linePoint s z) (0, v)| ≤ B₁ * ‖v‖)
    (hB₀' : 0 ≤ B₀) (hB₁' : 0 ≤ B₁)
    (hCθ : ∀ z : E × P, ‖fderiv ℝ (fun y ↦ θ (y, z.2)) z.1‖ ≤ Cθ) {ν : ℝ} (hν : 0 < ν) :
    ∃ F' gF' : (ℝ × E) × P → ℝ, IsSmoothAlongFibres F' univ ∧ Continuous gF' ∧
      (∀ q, ¬(lineParam q ∈ Q ∧ q.1.1 ∈ Icc (a + ε / 2) (b - ε / 2)) →
        F' q = F q ∧ gF' q = gF q) ∧
      (∀ q, |F' q - F q| ≤ B₀ + ν) ∧
      (∀ q v, |fibreDeriv F' q (0, v) - fibreDeriv F q (0, v)| ≤
        (Cθ * (B₀ + ν) + B₁ + ν) * ‖v‖) ∧
      (∀ z, θ z = 1 → ∀ s ∈ Ioo a b, IsValidPoint G gG (linePoint s z) →
        IsValidPoint F' gF' (linePoint s z)) ∧
      ∀ z : E × P, ∀ s ∈ Ioo a b,
        (∀ u ∈ Ioo a b, G (linePoint u z) = F (linePoint u z) ∧
          gG (linePoint u z) = gF (linePoint u z)) →
        IsValidPoint F gF (linePoint s z) → IsValidPoint F' gF' (linePoint s z) := by
  let χ : ℝ → ℝ := plateau (a + ε / 2) (a + ε) (b - ε) (b - ε / 2)
  have hχd : ContDiff ℝ ∞ χ := contDiff_plateau
  have hχ₀ : ∀ s, χ s ∈ Icc (0 : ℝ) 1 := fun _ ↦ plateau_mem_Icc
  have hχout : ∀ s, s ∉ Icc (a + ε / 2) (b - ε / 2) → χ s = 0 := fun s hs ↦
    plateau_eq_zero (by linarith) (by linarith) fun h ↦ hs ⟨h.1.le, h.2.le⟩
  have hχone : ∀ s ∈ Icc (a + ε) (b - ε), χ s = 1 := fun s hs ↦
    plateau_eq_one (by linarith) (by linarith) hs
  obtain ⟨κ, hκ, hκ₁, hκM⟩ := exists_scale hG hQ a b hν
  let c : (ℝ × E) × P → ℝ := fun q ↦ θ (lineParam q) * χ q.1.1
  let F' : (ℝ × E) × P → ℝ := fun q ↦ F q + c q * (κ * G q - F q)
  let gF' : (ℝ × E) × P → ℝ := fun q ↦ gF q + c q * (gG q - gF q)
  have hc : IsSmoothAlongFibres c univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun w : (ℝ × E) × P ↦ θ (w.1.2, w.2) * χ w.1.1)
      ((hθ.comp (by fun_prop)).mul (hχd.comp (by fun_prop))) (φ := fun p : P ↦ p) continuous_id _
  have hF's : IsSmoothAlongFibres F' univ :=
    IsSmoothAlongFibres.comp_contDiff (f := fun q ↦ (F q, c q, G q))
      (g := fun w : ℝ × ℝ × ℝ ↦ w.1 + w.2.1 * (κ * w.2.2 - w.1)) (by fun_prop)
      (hF.prodMk (hc.prodMk hG)) isOpen_univ
  have hcc : Continuous c := continuousOn_univ.1 hc.continuousOn
  have hcz : ∀ q, ¬(lineParam q ∈ Q ∧ q.1.1 ∈ Icc (a + ε / 2) (b - ε / 2)) → c q = 0 :=
    fun q h ↦ by
      rcases not_and_or.1 h with h | h
      · exact mul_eq_zero_of_left (hθQ _ h) _
      · exact mul_eq_zero_of_right _ (hχout _ h)
  have hc01 : ∀ q, c q ∈ Icc (0 : ℝ) 1 := fun q ↦
    ⟨mul_nonneg (hθ₀ _).1 (hχ₀ _).1, mul_le_one₀ (hθ₀ _).2 (hχ₀ _).1 (hχ₀ _).2⟩
  have hsub : Icc (a + ε / 2) (b - ε / 2) ⊆ Icc a b := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfibre : ∀ {H : (ℝ × E) × P → ℝ}, IsSmoothAlongFibres H univ → ∀ z : E × P,
      ContDiff ℝ ∞ fun u ↦ H (linePoint u z) := fun hH z ↦
    (hH.contDiff_fibre z.2).comp (contDiff_id.prodMk contDiff_const)
  refine ⟨F', gF', hF's, by fun_prop, fun q h ↦ ⟨by simp [F', hcz q h], by simp [gF', hcz q h]⟩,
    fun q ↦ ?_, fun q v ↦ abs_fibreDeriv_sub_le_of_eq_cut hF hG hF's hθ hθ₀ hQ hθQ hχ₀ hχout hκ
      (fun _ ↦ rfl) hB₀' hB₁' hν (fun z hz u hu ↦ hB₀ z hz u (hsub hu))
      (fun z hz u hu ↦ hB₁ z hz u (hsub hu)) (fun z hz u hu ↦ hκM z hz u (hsub hu)) hCθ _ _ v _,
    fun z hz s hs h ↦ ?_, fun z s hs hfix h ↦ ?_⟩
  · change |F q + c q * _ - F q| ≤ _
    rw [add_sub_cancel_left, abs_mul]
    by_cases hq : lineParam q ∈ Q ∧ q.1.1 ∈ Icc (a + ε / 2) (b - ε / 2)
    · refine (mul_le_of_le_one_left (abs_nonneg _)
        ((abs_of_nonneg (hc01 _).1).trans_le (hc01 _).2)).trans ((abs_sub _ _).trans ?_)
      rw [abs_mul, abs_of_pos hκ]
      linarith [show κ * |G q| ≤ ν from (hκM _ hq.1 _ (hsub hq.2)).1,
        show |F q| ≤ B₀ from hB₀ _ hq.1 _ (hsub hq.2)]
    · rw [hcz q hq, abs_zero, zero_mul]
      positivity
  · -- where the cut-off of the parameters is one
    have hzQ : z ∈ Q := by_contra fun hc ↦ by simp [hθQ z hc] at hz
    refine IsValidPoint.of_eq_cut (F := F) (gF := gF) (hfibre hG z) hχd hχ₀ hκ hs
      (fun u ↦ by simp [F', gF', c, lineParam, linePoint, hz]) (fun u hu ↦ ?_) h
    by_cases hu' : u ∈ Icc (a + ε) (b - ε)
    · exact .inl (hχone u hu')
    · refine .inr (hends z hzQ u ?_)
      rcases not_and_or.1 hu' with h | h
      · exact .inl ⟨hu.1.le, (not_le.1 h).le⟩
      · exact .inr ⟨(not_le.1 h).le, hu.2.le⟩
  · -- where the families agree
    exact IsValidPoint.of_eq_cut (F := F) (gF := gF) (G := G) (gG := gG) (hfibre hG z)
      (t := fun u ↦ θ z * χ u) (contDiff_const.mul hχd) (fun u ↦ hc01 (linePoint u z)) hκ hs
      (fun u ↦ ⟨rfl, rfl⟩)
      (fun u hu ↦ .inr (hfix u hu)) (IsValidAt.congr h
        (eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ (hfix u hu).1) (hfix s hs).2)

end CobordismGeneral.Engine
