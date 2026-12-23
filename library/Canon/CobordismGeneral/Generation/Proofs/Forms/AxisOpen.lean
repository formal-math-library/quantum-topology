import Canon.CobordismGeneral.Generation.Proofs.Forms.Birth
import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthNear

/-!
# Conditions on the axis of a patch stay at the parameters nearby

The jets on the axis of a patch, with the second derivative along it shrunk by a factor, depend
continuously on the point, the parameter and the factor.  So an open condition on them over a
compact set of points of the axis holds at the parameters nearby.

## Main definitions

* `CobordismGeneral.Generation.chartAxisJet`: the jets on the axis of a patch.

## Main results

* `CobordismGeneral.Generation.forall_data_iff`: the data of the form in these jets.
* `CobordismGeneral.Generation.eventually_axis_data`: they stay in an open condition nearby.
-/

open CategoryTheory Set Filter Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (IsPatchOf coordinateFrame coordinateTag)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a}
  {W : Set (Point (n + 1) a.len)} {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
  {φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1)}
  {F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ} {p : Fin (n + 1)}

variable (σ φ F p) in
/-- The jet at the point of the axis over that of a patch, with the second derivative along it
multiplied by the factor `r`. -/
def chartAxisJet (q : Coord (n + 1) × Canon.TopologicalSimplex a.len) (r : ℝ) :
    CriticalJet (n + 1) :=
  axisJet (fun y ↦ F (y, q.2)) p (q.1 p)
    ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1))).comp (fibreDeriv φ q))
    (coordinateFrame σ φ q) (coordinateTag σ φ 0 q)
    (r * deriv (deriv (axisRestriction (fun y ↦ F (y, q.2)) p)) (q.1 p))

/-- The data of the form of a birth are the jets on the axis with factors in the unit interval. -/
theorem forall_data_iff (hφ : IsPatchOf σ.family.total W dom φ)
    {Q : CriticalData (n + 1) → Prop} :
    (∀ q ∈ dom, q.1 = Pi.single p (q.1 p) → ∀ x : σ.family.total,
      inclPoint N (φ q, q.2) = x.1 → ∀ M : Fin (n + 1) → Coord (n + 1),
        (∀ i, inclLinear (n + 1) N (fibreDeriv φ q (M i)) = (value σ x).1 i) →
          ∀ c ∈ uIcc 0 (deriv (deriv (axisRestriction (fun y ↦ F (y, q.2)) p)) (q.1 p)),
            Q (ofJet (axisJet (fun y ↦ F (y, q.2)) p (q.1 p)
              ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1))).comp (fibreDeriv φ q)) M
              (value σ x).2 c))) ↔
      ∀ q ∈ dom, q.1 = Pi.single p (q.1 p) →
        ∀ r ∈ Icc (0 : ℝ) 1, Q (ofJet (chartAxisJet σ φ F p q r)) := by
  constructor
  · intro h q hq hax r hr
    have hrange : ∀ g : ℝ, r * g ∈ uIcc 0 g := fun g ↦ by
      rw [mem_uIcc]
      rcases le_total 0 g with hg | hg
      · exact Or.inl ⟨mul_nonneg hr.1 hg, mul_le_of_le_one_left hg hr.2⟩
      · exact Or.inr ⟨le_mul_of_le_one_left hg hr.2, mul_nonpos_of_nonneg_of_nonpos hr.1 hg⟩
    have := h q hq hax ⟨_, (hφ.mem_inter hq).2⟩ rfl _ (hφ.fibreDeriv_frame hq) _ (hrange _)
    rwa [show (value σ ⟨_, (hφ.mem_inter hq).2⟩).2 = coordinateTag σ φ 0 q from
      (congrArg Prod.snd (hφ.coordinateValue_eq hq)).symm] at this
  · intro h q hq hax x hx M hM c hc
    obtain ⟨rfl, hl⟩ := eq_coordinateFrame hφ hq hx hM
    rw [← segment_eq_uIcc, segment_eq_image] at hc
    obtain ⟨r, hr, e⟩ := hc
    have := h q hq hax r hr
    simp only [smul_eq_mul, mul_zero, zero_add] at e
    simp only [chartAxisJet, e] at this
    rwa [hl]

/-- The jets on the axis have symmetric Hessians. -/
theorem chartAxisJet_symm (hF : IsSmoothAlongFibres F univ)
    (q : Coord (n + 1) × Canon.TopologicalSimplex a.len) (r : ℝ) (u v : Coord (n + 1)) :
    (chartAxisJet σ φ F p q r).1 u v = (chartAxisJet σ φ F p q r).1 v u := by
  have h : ContDiff ℝ ∞ fun y ↦ F (y, q.2) :=
    contDiff_iff_contDiffAt.2 fun y ↦ hF.1 (y, q.2) trivial
  rw [chartAxisJet, axisJet_hessian, axisJet_hessian,
    ((h.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 2 _).contDiffAt.isSymmSndFDerivAt
      (by simp))]
  ring

/-- **Open conditions on the axis hold nearby.** -/
theorem eventually_axis_data (hφ : IsPatchOf σ.family.total W dom φ)
    (hF : IsSmoothAlongFibres F univ) {Q : CriticalData (n + 1) → Prop} (hQ : IsOpenCondition Q)
    {x : Canon.TopologicalSimplex a.len} {K : Set (Coord (n + 1))} (hK : IsCompact K)
    (hKdom : ∀ y ∈ K, (y, x) ∈ dom)
    (h : ∀ y ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, Q (ofJet (chartAxisJet σ φ F p (y, x) r))) :
    ∀ᶠ s in 𝓝 x, ∀ y ∈ K, ∀ r ∈ Icc (0 : ℝ) 1,
      Q (ofJet (chartAxisJet σ φ F p (y, s) r)) := by
  suffices ∀ᶠ s in 𝓝 x, ∀ w ∈ K ×ˢ Icc (0 : ℝ) 1,
      Q (ofJet (chartAxisJet σ φ F p (w.1, s) w.2)) from
    this.mono fun s hs y hy r hr ↦ hs (y, r) ⟨hy, hr⟩
  refine (hK.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
  rintro ⟨y, r⟩ ⟨hy, hr⟩
  let g : Canon.TopologicalSimplex a.len × Coord (n + 1) × ℝ →
      (Coord (n + 1) × Canon.TopologicalSimplex a.len) × ℝ := fun w ↦ ((w.2.1, w.1),
    w.2.2 * deriv (deriv (axisRestriction (fun z ↦ F (z, w.1)) p)) (w.2.1 p))
  have hg : Continuous g :=
    (Continuous.prodMk (by fun_prop) (continuous_snd.snd.mul
      ((continuous_deriv_deriv_axisRestriction hF).comp
        (continuous_snd.fst.prodMk continuous_fst))))
  have hc : ContinuousAt (fun w ↦ (⟨chartAxisJet σ φ F p (w.2.1, w.1) w.2.2,
      chartAxisJet_symm hF _ _⟩ : SymmetricJet (n + 1))) (x, y, r) :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.2
      (((continuousOn_axisJet hφ hF).continuousAt
        ((hφ.isOpen.prod isOpen_univ).mem_nhds
          (show g (x, y, r) ∈ dom ×ˢ univ from ⟨hKdom y hy, trivial⟩))).comp hg.continuousAt)
  exact hc.eventually (hQ.isOpen.mem_nhds (h y hy r hr))

end CobordismGeneral.Generation
