/-
The holomorphic curves in the model around the standard tube.
-/
import Canon.Lemmas.BareCurves.Tube.ModelArea
import Canon.Lemmas.BareCurves.Tube.ModelBrane
import Canon.Lemmas.BareCurves.Tube.ModelRigid

/-!
# The curves in the model

The holomorphic curves in the model around the standard tube are covers of the annulus in the tube,
or lie in a fibre over a positive number.

## Main results

* `BareCurves.norm_le_of_isHolomorphic_model`: the curves lie in a compact set.
* `BareCurves.mem_modelPiece_of_isHolomorphic`: the curves at the times `0` and `1`.
* `BareCurves.modelPoints_eq`: the fibres with curves at these times.
-/

open Complex Manifold Set SkeinCount Topology
open Homfly hiding thickening

noncomputable section

namespace BareCurves

/-- Near a point of the three Lagrangians there are only points of one of them. -/
theorem eventually_mem_range_modelBrane {z : modelSpace} (hz : z ∈ range modelBrane) :
    (∀ᶠ w in 𝓝 z, w ∈ range modelBrane → ‖w.1 0‖ = 1 ∧ (w.1 1).im = 0 ∧ (w.1 2).im = 0) ∨
      (∀ᶠ w in 𝓝 z, w ∈ range modelBrane → ‖w.1 0‖ = 2 ∧ (w.1 1).re = 0 ∧ (w.1 2).re = 0) ∨
        ∀ᶠ w in 𝓝 z, w ∈ range modelBrane →
          (w.1 0).im = 0 ∧ 0 < (w.1 0).re ∧ IsOnMeridian 2 1 ![w.1 1, w.1 2] := by
  have hc (k) : Continuous fun z : modelSpace => z.1 k :=
    (continuous_apply k).comp continuous_subtype_val
  have hn := (hc 0).norm.continuousAt (x := z)
  let f (z : modelSpace) : ℝ := (z.1 1).re * (z.1 2).im - (z.1 2).re * (z.1 1).im
  have hf : ContinuousAt f z := (((continuous_re.comp (hc 1)).mul (continuous_im.comp (hc 2))).sub
    ((continuous_re.comp (hc 2)).mul (continuous_im.comp (hc 1)))).continuousAt
  have hf' {z : modelSpace} (h : IsOnMeridian 2 1 ![z.1 1, z.1 2]) : 1 < f z :=
    lt_of_lt_of_eq (by norm_num) h.2.symm
  rcases mem_range_modelBrane.1 hz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨-, -, h1⟩
  · have h4 : ∀ᶠ w : modelSpace in 𝓝 z, f w < 1 ∧ ‖w.1 0‖ < 2 :=
      (hf.eventually_lt continuousAt_const (by simp [f, h2, h3])).and
        (hn.eventually_lt continuousAt_const (h1.trans_lt one_lt_two))
    refine .inl (h4.mono fun w hw h => ?_)
    rcases mem_range_modelBrane.1 h with h | h | h
    exacts [h, (hw.2.ne h.1).elim, ((hf' h.2.2).not_gt hw.1).elim]
  · have h4 : ∀ᶠ w : modelSpace in 𝓝 z, f w < 1 ∧ 1 < ‖w.1 0‖ :=
      (hf.eventually_lt continuousAt_const (by simp [f, h2, h3])).and
        (continuousAt_const.eventually_lt hn (one_lt_two.trans_eq h1.symm))
    refine .inr (.inl (h4.mono fun w hw h => ?_))
    rcases mem_range_modelBrane.1 h with h | h | h
    exacts [(hw.2.ne' h.1).elim, h, ((hf' h.2.2).not_gt hw.1).elim]
  · have h4 : ∀ᶠ w : modelSpace in 𝓝 z, 1 < f w := continuousAt_const.eventually_lt hf (hf' h1)
    refine .inr (.inr (h4.mono fun w hw h => ?_))
    have h5 (h : f w = 0) : False := by linarith
    rcases mem_range_modelBrane.1 h with h | h | h
    exacts [(h5 (by simp [f, h])).elim, (h5 (by simp [f, h])).elim, h]

variable {t l : ℝ} {u : BareMap (range modelBrane)}

/-- Where the slope is constant, the coordinates of a holomorphic curve are holomorphic. -/
theorem isHolomorphicFunction_slopeCoordinate (hu : u.IsHolomorphic fun _ => modelStructure t)
    (hl : ∀ p, modelSlope t ‖(u.toFun p).1 0‖ = l) {j : Fin 3} (hj : j ≠ 0) :
    IsHolomorphicFunction fun p => slopeCoordinate l ((u.toFun p).1 j) := by
  refine ⟨((slopeCoordinate l).contDiff.comp (contDiff_apply ℝ ℂ j)).contMDiff.comp
    (contMDiff_subtype_val.comp hu.1), fun p => ?_⟩
  have hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun p := hu.1.mdifferentiableAt (by simp)
  have h : curveDeriv (E := Fin 3 → ℂ) u.toFun p (EuclideanSpace.single 0 1) j =
      stretch (modelSlope t ‖(u.toFun p).1 0‖)
        (curveDeriv (E := Fin 3 → ℂ) u.toFun p (EuclideanSpace.single 1 1) j) :=
    (congrFun (hu.2 p) j).trans (congrArg (fun A : (Fin 3 → ℂ) →L[ℝ] ℂ =>
      A (curveDeriv (E := Fin 3 → ℂ) u.toFun p (EuclideanSpace.single 1 1))) (if_neg hj))
  rw [partialDeriv_slopeCoordinate hd, partialDeriv_slopeCoordinate hd, h, hl,
    slopeCoordinate_stretch (hl p ▸ (modelSlope_pos t _).ne')]

theorem modelSlope_of_mem_Icc (t : ℝ) {v : ℝ} (hv : v ∈ Icc (1 / 2) 4) :
    modelSlope t v = 1 - 3 / 4 * Real.smoothTransition t := by
  rw [modelSlope, Real.smoothTransition.one_of_one_le (by linarith [hv.1] : 1 ≤ 4 * v - 1),
    Real.smoothTransition.one_of_one_le (by linarith [hv.2] : 1 ≤ 2 - v / 4), mul_one, mul_one]

private theorem norm_le_of_add_sub {a b : ℂ} {m n : ℝ} (h1 : ‖a + I * b‖ ≤ m)
    (h2 : ‖a - I * b‖ ≤ n) : ‖a‖ ≤ (m + n) / 2 ∧ ‖b‖ ≤ (m + n) / 2 := by
  have h3 : ‖2 * a‖ ≤ m + n := by
    rw [show 2 * a = a + I * b + (a - I * b) by ring]
    exact norm_add_le_of_le h1 h2
  have h4 : ‖2 * I * b‖ ≤ m + n := by
    rw [show 2 * I * b = a + I * b - (a - I * b) by ring]
    exact norm_sub_le_of_le h1 h2
  simp at h3 h4
  constructor <;> linarith

theorem mem_modelPiece_iff {x ρ : ℝ} {z : modelSpace} : z ∈ modelPiece x ρ ↔ z.1 0 = x ∧
    let ζ (j : Fin 2) : ℂ := slopeCoordinate ρ (z.1 j.succ)
    ζ 0 ^ 2 + ζ 1 ^ 2 = (4 - (ρ ^ 2)⁻¹ : ℝ) ∧ ‖ζ 0 + I * ζ 1‖ ^ 2 ≤ |4 - (ρ ^ 2)⁻¹| ∧
      ‖ζ 0 - I * ζ 1‖ ≤ 2 + ρ⁻¹ := by
  have h (z : ℂ) : slopeCoordinate ρ z = z.re + ρ⁻¹ * z.im * I := by
    apply Complex.ext <;> simp [slopeCoordinate_apply]
  simp only [h]
  rfl

/-- The curves with connected domain. -/
private theorem cases_of_connectedSpace [ConnectedSpace u.carrier]
    (hu : u.IsHolomorphic fun _ => modelStructure t) (p : u.carrier) :
    ((u.toFun p).1 1 = 0 ∧ (u.toFun p).1 2 = 0 ∧ ‖(u.toFun p).1 0‖ ∈ Icc 1 2) ∨
      (∃ x ∈ modelPoints t, u.toFun p ∈ modelPiece x (modelSlope t x)) ∨
        ‖(u.toFun p).1 0‖ ∈ Icc 1 2 ∧ modelSlope t ‖(u.toFun p).1 0‖ = 1 / 2 ∧
          ∀ j ≠ 0, ‖slopeCoordinate (1 / 2) ((u.toFun p).1 j)‖ ≤ 4 := by
  let f (q : u.carrier) : ℂ := ((u.toFun q).1 0)⁻¹
  have hf0 (q) : f q ≠ 0 := inv_ne_zero (u.toFun q).2
  have hf : IsHolomorphicFunction f := (isHolomorphicFunction_model hu).comp (A := fun z => z⁻¹)
    fun q => contDiffAt_inv ℂ (u.toFun q).2
  have hfn (q) : ‖f q‖ = ‖(u.toFun q).1 0‖⁻¹ := norm_inv _
  have hb (p) (hp : p ∈ (𝓡∂ 2).boundary u.carrier) :
      (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary u.carrier] p,
        ‖f q‖ = 1 ∧ ((u.toFun q).1 1).im = 0 ∧ ((u.toFun q).1 2).im = 0) ∨
      (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary u.carrier] p,
        ‖f q‖ = 1 / 2 ∧ ((u.toFun q).1 1).re = 0 ∧ ((u.toFun q).1 2).re = 0) ∨
      ∀ᶠ q in 𝓝[(𝓡∂ 2).boundary u.carrier] p, (f q).im = 0 ∧ 0 < (f q).re ∧
        IsOnMeridian 2 1 ![(u.toFun q).1 1, (u.toFun q).1 2] := by
    have h {P : modelSpace → Prop} {Q : u.carrier → Prop} (hPQ : ∀ q, P (u.toFun q) → Q q)
        (hP : ∀ᶠ w in 𝓝 (u.toFun p), w ∈ range modelBrane → P w) :
        ∀ᶠ q in 𝓝[(𝓡∂ 2).boundary u.carrier] p, Q q := by
      filter_upwards [nhdsWithin_le_nhds (u.continuous_toFun.continuousAt.eventually hP),
        self_mem_nhdsWithin] with q hq hq'
      exact hPQ q (hq (u.mapsTo_boundary hq'))
    refine (eventually_mem_range_modelBrane (u.mapsTo_boundary hp)).imp (h fun q hq => ?_)
      (Or.imp (h fun q hq => ?_) (h fun q hq => ?_))
    · exact ⟨by rw [hfn, hq.1, inv_one], hq.2⟩
    · exact ⟨by rw [hfn, hq.1, one_div], hq.2⟩
    · refine ⟨by simp [f, hq.1], ?_, hq.2.2⟩
      rw [inv_re]
      exact div_pos hq.2.1 (normSq_pos.2 (u.toFun q).2)
  have hn := norm_mem_Icc_or_eq hf hf0 (half_pos one_pos) (by norm_num) fun p hp => by
    rcases hb p hp with h | h | h
    exacts [.inl (h.self_of_nhdsWithin hp).1, .inr (.inl (h.self_of_nhdsWithin hp).1),
      .inr (.inr (h.mono fun q h => h.1))]
  have hfi (q) (hq : ‖f q‖ ∈ Icc (1 / 2) 1) : ‖(u.toFun q).1 0‖ ∈ Icc 1 2 := by
    have h := norm_pos_iff.2 (show (u.toFun q).1 0 ≠ 0 from (u.toFun q).2)
    rw [hfn] at hq
    exact ⟨(inv_le_one₀ h).1 hq.2, by simpa using (le_inv_comm₀ (half_pos one_pos) h).1 hq.1⟩
  have hρ (q) : modelSlope t ‖(u.toFun q).1 0‖ = modelSlope t ‖(u.toFun p).1 0‖ := by
    by_cases h : ∀ q, f q = f p
    · rw [inv_injective (h q)]
    · have h1 (q) : ‖(u.toFun q).1 0‖ ∈ Icc (1 / 2) 4 := by
        have h2 := hfi q ((hn q).resolve_right fun h2 => h fun q' => by
          have h3 (q') : f q' = f q :=
            h2 q' (PreconnectedSpace.connectedComponent_eq_univ q ▸ mem_univ q')
          rw [h3 q', h3 p])
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      rw [modelSlope_of_mem_Icc t (h1 q), modelSlope_of_mem_Icc t (h1 p)]
  have hρ0 := modelSlope_pos t ‖(u.toFun p).1 0‖
  generalize hρ' : modelSlope t ‖(u.toFun p).1 0‖ = ρ at hρ hρ0
  let ζ (q : u.carrier) (j : Fin 2) : ℂ := slopeCoordinate ρ ((u.toFun q).1 j.succ)
  have hζ (j) : IsHolomorphicFunction fun q => ζ q j :=
    isHolomorphicFunction_slopeCoordinate hu hρ (Fin.succ_ne_zero j)
  have hb' (p) (hp : p ∈ (𝓡∂ 2).boundary u.carrier) :
      (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary u.carrier] p, ‖f q‖ = 1 ∧ ∀ j, (ζ q j).im = 0) ∨
      (∀ᶠ q in 𝓝[(𝓡∂ 2).boundary u.carrier] p, ‖f q‖ = 1 / 2 ∧ ∀ j, (ζ q j).re = 0) ∨
      ∀ᶠ q in 𝓝[(𝓡∂ 2).boundary u.carrier] p, (f q).im = 0 ∧ 0 < (f q).re ∧
        IsOnMeridian 2 ρ⁻¹ (ζ q) := by
    refine (hb p hp).imp (fun h => h.mono fun q hq => ⟨hq.1, fun j => ?_⟩)
      (Or.imp (fun h => h.mono fun q hq => ⟨hq.1, fun j => ?_⟩) fun h => h.mono fun q hq =>
        ⟨hq.1, hq.2.1, ?_⟩)
    · fin_cases j <;> simp [ζ, slopeCoordinate_apply, hq]
    · fin_cases j <;> simp [ζ, slopeCoordinate_apply, hq]
    · obtain ⟨h1, h2⟩ : IsOnMeridian 2 1 fun j : Fin 2 => (u.toFun q).1 j.succ := hq.2.2
      simp only [ζ, IsOnMeridian, slopeCoordinate_apply]
      exact ⟨h1, by linear_combination ρ⁻¹ * h2⟩
  have hne : ∃ p q, f p ≠ f q ∨ ζ p ≠ ζ q := by
    obtain ⟨q, -, hq⟩ := u.isBare p
    by_contra! h
    refine hq (Subtype.ext (funext (Fin.cases ?_ fun j => ?_)))
    · exact inv_injective (h q p).1
    · exact injective_slopeCoordinate hρ0.ne' (congrFun (h q p).2 j)
  -- the curve in a fibre
  have key {x : ℝ} (hx : 0 < x) (hxf : f p = (x : ℂ)⁻¹)
      (h1 : ζ p 0 ^ 2 + ζ p 1 ^ 2 = (4 - (ρ ^ 2)⁻¹ : ℝ))
      (h2 : ‖ζ p 0 + I * ζ p 1‖ ^ 2 ≤ |4 - (ρ ^ 2)⁻¹|) (h3 : ‖ζ p 0 - I * ζ p 1‖ ≤ 2 + ρ⁻¹) :
      u.toFun p ∈ modelPiece x (modelSlope t x) ∧ modelSlope t x = ρ := by
    have h4 : (u.toFun p).1 0 = x := inv_injective hxf
    have h5 : modelSlope t x = ρ := by
      rw [← hρ', h4, norm_real, Real.norm_of_nonneg hx.le]
    exact ⟨h5 ▸ mem_modelPiece_iff.2 ⟨h4, h1, h2, h3⟩, h5⟩
  rcases eq_or_ne ρ (1 / 2) with rfl | hρ2
  · have hr : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [hr] at hb'
    obtain ⟨h1, h2, h3⟩ := norm_le_modelCurve hf hf0 hζ ⟨half_pos one_pos, half_lt_self one_pos⟩
      two_pos hb' hne p
    by_cases h4 : ‖f p‖ ∈ Icc (1 / 2) 1
    · have h5 := norm_le_of_add_sub h2 h3
      norm_num at h5
      refine .inr (.inr ⟨hfi p h4, rfl, Fin.cases (fun h => (h rfl).elim) fun j _ => ?_⟩)
      fin_cases j
      exacts [h5.1, h5.2]
    · obtain ⟨h5, h6, h7⟩ := h1.resolve_left h4
      obtain ⟨h8, h9⟩ := modelCurve_eq_zero hf hζ ⟨half_pos one_pos, half_lt_self one_pos⟩ two_pos
        hb' hne (fun q => h7 q ▸ h4) p
      obtain ⟨h10, h11⟩ := key (x := (f p).re⁻¹) (inv_pos.2 h6) (by
        rw [ofReal_inv, inv_inv]
        exact Complex.ext rfl h5) (by rw [h8]; norm_num) (by rw [h9]; norm_num) (by
          rw [hr]; linarith)
      exact .inr (.inl ⟨_, .inr (.inr ⟨inv_pos.2 h6, h11⟩), h10⟩)
  · have h2 : 2 ≠ ρ⁻¹ := fun h => hρ2 (by rw [one_div, h, inv_inv])
    have h3 {x : ℝ} (hx : 0 < x) (hxf : f p = (x : ℂ)⁻¹)
        (h1 : ζ p 0 ^ 2 + ζ p 1 ^ 2 = (2 ^ 2 - ρ⁻¹ ^ 2 : ℝ)) (h3 : |2 - ρ⁻¹| ≤ ‖ζ p 0 + I * ζ p 1‖)
        (h4 : ‖ζ p 0 + I * ζ p 1‖ ≤ √|2 ^ 2 - ρ⁻¹ ^ 2|) := by
      have h5 : (2 : ℝ) ^ 2 - ρ⁻¹ ^ 2 = 4 - (ρ ^ 2)⁻¹ := by
        rw [inv_pow]
        norm_num
      have h6 : ‖ζ p 0 + I * ζ p 1‖ * ‖ζ p 0 - I * ζ p 1‖ = |2 - ρ⁻¹| * (2 + ρ⁻¹) := by
        rw [← norm_mul, show (ζ p 0 + I * ζ p 1) * (ζ p 0 - I * ζ p 1) = (2 ^ 2 - ρ⁻¹ ^ 2 : ℝ) by
          rw [← h1]
          linear_combination -ζ p 1 ^ 2 * I_sq, norm_real, Real.norm_eq_abs, sq_sub_sq, abs_mul,
          abs_of_pos (by positivity : 0 < 2 + ρ⁻¹), mul_comm]
      exact key hx hxf (h5 ▸ h1) (h5 ▸ (Real.le_sqrt (norm_nonneg _) (abs_nonneg _)).1 h4)
        (le_of_mul_le_mul_left (h6.trans_le (mul_le_mul_of_nonneg_right h3 (by positivity)))
          ((abs_pos.2 (sub_ne_zero.2 h2)).trans_le h3))
    rcases exists_modelCurve hf hf0 hζ ⟨half_pos one_pos, half_lt_self one_pos⟩ two_pos
      (inv_pos.2 hρ0) h2 hb' hne with h | ⟨h, h1⟩ | ⟨h, h1⟩
    · have h4 (j : Fin 2) : (u.toFun p).1 j.succ = 0 := injective_slopeCoordinate hρ0.ne'
        ((congrFun (h p).1 j).trans (map_zero _).symm)
      exact .inl ⟨h4 0, h4 1, hfi p (h p).2⟩
    · obtain ⟨h4, h5, h6⟩ := h1 p
      obtain ⟨h7, h8⟩ := h3 one_pos (by simpa using h4) h5
        (by rw [abs_of_pos (sub_pos.2 h)]; exact h6.1)
        (h6.2.trans (Real.sqrt_le_sqrt (le_abs_self _)))
      refine .inr (.inl ⟨1, .inl ⟨rfl, ?_⟩, h7⟩)
      rw [h8, one_div]
      exact inv_lt_of_inv_lt₀ hρ0 h
    · obtain ⟨h4, h5, h6⟩ := h1 p
      obtain ⟨h7, h8⟩ := h3 two_pos (by simpa using h4) h5
        (by rw [abs_of_neg (sub_neg.2 h), neg_sub]; exact h6.1)
        (h6.2.trans (Real.sqrt_le_sqrt ((neg_sub _ _).symm.le.trans (neg_le_abs _))))
      refine .inr (.inl ⟨2, .inr (.inl ⟨rfl, ?_⟩), h7⟩)
      rw [h8, one_div]
      exact (lt_inv_comm₀ two_pos hρ0).1 h

/-- **The curves in the model** are covers of the annulus in the tube, or lie in a fibre over a
positive number; if the slope there is `1 / 2`, there may be others near the tube. -/
theorem modelCurve_cases (hu : u.IsHolomorphic fun _ => modelStructure t) (p : u.carrier) :
    ((u.toFun p).1 1 = 0 ∧ (u.toFun p).1 2 = 0 ∧ ‖(u.toFun p).1 0‖ ∈ Icc 1 2) ∨
      (∃ x ∈ modelPoints t, u.toFun p ∈ modelPiece x (modelSlope t x)) ∨
        ‖(u.toFun p).1 0‖ ∈ Icc 1 2 ∧ modelSlope t ‖(u.toFun p).1 0‖ = 1 / 2 ∧
          ∀ j ≠ 0, ‖slopeCoordinate (1 / 2) ((u.toFun p).1 j)‖ ≤ 4 := by
  have : LocallyConnectedSpace u.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  let v : BareMap (range modelBrane) := part (L' := range modelBrane) u
    ⟨connectedComponent p, isOpen_connectedComponent⟩ isClosed_connectedComponent
      fun q _ hq => u.mapsTo_boundary hq
  have : ConnectedSpace v.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := p))
  exact cases_of_connectedSpace (u := v) (isHolomorphic_part hu) ⟨p, mem_connectedComponent⟩

/-- **All curves lie in a compact set.** -/
theorem norm_le_of_isHolomorphic_model (hu : u.IsHolomorphic fun _ => modelStructure t)
    (p : u.carrier) :
    ‖(u.toFun p).1 0‖ ∈ Icc (1 / 4) 8 ∧ ‖(u.toFun p).1 1‖ ≤ 5 ∧ ‖(u.toFun p).1 2‖ ≤ 5 := by
  have hn {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (z : ℂ) : ‖z‖ ≤ ‖slopeCoordinate ρ z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply,
      normSq_apply, slopeCoordinate_apply]
    have h2 := one_le_inv₀ h0 |>.2 h1
    nlinarith [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le h2 h2)
      (mul_self_nonneg z.im)]
  rcases modelCurve_cases hu p with ⟨h1, h2, h3⟩ | ⟨x, hx, h⟩ | ⟨h1, -, h2⟩
  · rw [h1, h2, norm_zero]
    exact ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, by norm_num, by norm_num⟩
  · obtain ⟨h1, -, h2, h3⟩ := mem_modelPiece_iff.1 h
    have h4 (x : ℝ) := Real.smoothTransition.nonneg x
    have h5 := mul_nonneg (mul_nonneg (h4 t) (h4 (4 * x - 1))) (h4 (2 - x / 4))
    have h6 := mul_le_one₀ (mul_le_one₀ (Real.smoothTransition.le_one t) (h4 (4 * x - 1))
      (Real.smoothTransition.le_one _)) (h4 (2 - x / 4)) (Real.smoothTransition.le_one _)
    have hx' : x ∈ Icc (1 / 4) 8 := by
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, hx⟩
      · norm_num
      · norm_num
      · rw [modelSlope] at hx
        constructor <;> refine le_of_not_gt fun hx' => ?_
        · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 * x - 1 ≤ 0)] at hx
          norm_num at hx
        · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 - x / 4 ≤ 0)] at hx
          norm_num at hx
    have h7 : 1 / 4 ≤ modelSlope t x ∧ modelSlope t x ≤ 1 := by
      rw [modelSlope]
      constructor <;> linarith
    generalize modelSlope t x = ρ at h2 h3 h7
    have h8 : ρ⁻¹ ≤ 4 := by
      rw [← inv_inv (4 : ℝ)]
      exact inv_anti₀ (by norm_num) (by linarith)
    have h9 : 0 < ρ⁻¹ := inv_pos.2 (by linarith)
    have h10 := norm_le_of_add_sub (m := 4) (n := 6) ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
      (h2.trans (abs_le.2 ⟨?_, ?_⟩))) (by linarith)
    · norm_num at h10
      refine ⟨?_, ?_, ?_⟩
      · rw [h1, norm_real, Real.norm_of_nonneg (by linarith [hx'.1])]
        exact hx'
      · exact (hn (by linarith) h7.2 _).trans h10.1
      · exact (hn (by linarith) h7.2 _).trans h10.2
    · rw [← inv_pow]
      nlinarith
    · rw [← inv_pow]
      nlinarith
  · have h3 (j) (hj : j ≠ 0) := (hn (half_pos one_pos) (by norm_num) _).trans (h2 j hj)
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h3 1 (by simp)],
      by linarith [h3 2 (by simp)]⟩

/-- **The curves at the times `0` and `1`.** -/
theorem mem_modelPiece_of_isHolomorphic (ht : t = 0 ∨ t = 1)
    (hu : u.IsHolomorphic fun _ => modelStructure t) (p : u.carrier) :
    ((u.toFun p).1 1 = 0 ∧ (u.toFun p).1 2 = 0 ∧ ‖(u.toFun p).1 0‖ ∈ Icc 1 2) ∨
      ∃ x ∈ modelPoints t, u.toFun p ∈ modelPiece x (modelSlope t x) := by
  refine (modelCurve_cases hu p).imp_right fun h => h.resolve_right fun ⟨h1, h2, _⟩ => ?_
  rcases ht with rfl | rfl
  · rw [modelSlope_zero] at h2
    norm_num at h2
  · rw [modelSlope_one ⟨by linarith [h1.1], by linarith [h1.2]⟩] at h2
    norm_num at h2

/-- **The fibres with curves** at the times `0` and `1`. -/
theorem modelPoints_eq : modelPoints 0 = {1} ∧
    ∃ x ∈ Ioo (1 / 4 : ℝ) (1 / 2), ∃ y ∈ Ioo (4 : ℝ) 8, modelPoints 1 = {2, x, y} := by
  refine ⟨by norm_num [modelPoints, modelSlope_zero], ?_⟩
  obtain ⟨s, hs, h⟩ : (2 / 3 : ℝ) ∈ Real.smoothTransition '' Ioo 0 1 :=
    intermediate_value_Ioo zero_le_one Real.smoothTransition.continuous.continuousOn
      (by norm_num : (2 / 3 : ℝ) ∈ Ioo _ _)
  have hm : StrictMonoOn Real.smoothTransition (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) Real.smoothTransition.continuous.continuousOn
      fun x hx => by
        rw [interior_Icc] at hx
        exact Real.smoothTransition.deriv_pos_of_mem_Ioo hx.1 hx.2
  have h1 {r : ℝ} : 1 - 3 / 4 * Real.smoothTransition r = 1 / 2 ↔ r = s := by
    refine ⟨fun hr => ?_, fun hr => by rw [hr, h]; norm_num⟩
    have h2 : Real.smoothTransition r = 2 / 3 := by linarith
    have h3 : r ∈ Icc 0 1 := by
      refine ⟨le_of_not_ge fun h3 => ?_, le_of_not_ge fun h3 => ?_⟩
      · rw [Real.smoothTransition.zero_of_nonpos h3] at h2
        norm_num at h2
      · rw [Real.smoothTransition.one_of_one_le h3] at h2
        norm_num at h2
    exact hm.injOn h3 (Ioo_subset_Icc_self hs) (h2.trans h.symm)
  have h2 {x : ℝ} : modelSlope 1 x = 1 / 2 ↔ x = (s + 1) / 4 ∨ x = 8 - 4 * s := by
    rw [modelSlope, Real.smoothTransition.one, one_mul]
    rcases le_total x 4 with hx | hx
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - x / 4), mul_one, h1]
      exact ⟨fun h => .inl (by linarith), fun h => by rcases h with h | h <;> linarith [hs.2]⟩
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * x - 1), one_mul, h1]
      exact ⟨fun h => .inr (by linarith), fun h => by rcases h with h | h <;> linarith [hs.2]⟩
  refine ⟨(s + 1) / 4, ⟨by linarith [hs.1], by linarith [hs.2]⟩, 8 - 4 * s,
    ⟨by linarith [hs.2], by linarith [hs.1]⟩, Set.ext fun x => ?_⟩
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, h3⟩ | ⟨rfl, -⟩ | ⟨-, h3⟩)
    · rw [modelSlope_one ⟨by norm_num, by norm_num⟩] at h3
      norm_num at h3
    · exact .inl rfl
    · exact .inr (h2.1 h3)
  · rintro (rfl | h3)
    · exact .inr (.inl ⟨rfl, by rw [modelSlope_one ⟨by norm_num, by norm_num⟩]; norm_num⟩)
    · exact .inr (.inr ⟨by rcases h3 with rfl | rfl <;> linarith [hs.1, hs.2], h2.2 h3⟩)

end BareCurves
