/-
A twist pair in standard position is brought into row position.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.LevelRow
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.RowSets
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Twist pairs in row position

A twist pair in standard position is isotopic to one in row position.  The circle slides to a
regular height of the other components, these are moved onto the line of the diagram without
crossing the wall, straightened, given the blackboard framing, and the cylinder is made thin.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsStandardTwist.exists_row`
-/

open Set Filter Topology Function Real MeasureTheory
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

open TangleB (Curve.graphRays Curve.graphFrames Curve.spunPath)
open StatementNotions.BlowDown

/-- The coordinate space of three real numbers. -/
private abbrev P3 : Type := ℝ × ℝ × ℝ

variable {a k : ℕ} {x₀ r z₀ h z₁ d : ℝ}

/-- Between two heights there is a regular height of a tangle. -/
theorem exists_regular_height (R : TangleB a k) {u v : ℝ} (huv : u < v) :
    ∃ z ∈ Ioo u v, ∀ j ∈ R.jets, j.1.2.2 = z → j.2.2.2 ≠ 0 := by
  let g : Fin a ⊕ Fin k → ℝ → ℝ := fun κ t => (R.comp κ t).2.2
  have hnull : ∀ κ, volume (g κ '' {t | deriv (g κ) t = 0}) = 0 := fun κ => by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fderiv ℝ (g κ))
      (fun t _ => ((R.contDiff_comp_height κ).differentiable (by simp) t).hasFDerivAt
        |>.hasFDerivWithinAt) fun t ht => ?_
    have e : fderiv ℝ (g κ) t = 0 := ContinuousLinearMap.ext_ring (by simpa using ht)
    rw [e]
    simp [ContinuousLinearMap.det]
  have hlt : volume (⋃ κ, g κ '' {t | deriv (g κ) t = 0}) < volume (Ioo u v) := by
    rw [measure_iUnion_null hnull, Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith
  obtain ⟨z, hz, hzn⟩ := not_subset.1 fun hsub => hlt.not_ge (measure_mono hsub)
  refine ⟨z, hz, fun j hj hjz h0 => ?_⟩
  obtain ⟨κ, t, -, rfl⟩ := R.mem_jets_iff_comp.1 hj
  exact hzn (mem_iUnion.2 ⟨κ, t, (R.deriv_comp_height κ t).trans h0, hjz⟩)

/-- A tangle off the wall is off the circle near the level. -/
theorem OffRing.notMem_wall {R : TangleB a k} (h : OffRing R x₀ r z₁ d) {p : P3}
    (hp : p ∈ R.carrier) : p ∉ ringWall x₀ r z₁ d := fun hw => h p hp hw.2 hw.1

/-- In standard position the other components are off the circle near the level. -/
theorem IsStandardTwist.offRing {S : FramedTangleB a (k + 1)} {S' : FramedTangleB a k}
    {j : Fin (k + 1)} {ε : ℤ} (h : IsStandardTwist S S' j ε x₀ r z₁ d) :
    OffRing (dropCircle S j).toTangleB x₀ r z₁ d := fun p hp hz he => h.notMem_wall p hp ⟨he, hz⟩

/-- A family off the circle moves a standard twist pair at its height. -/
theorem IsStandardTwist.exists_step {S : FramedTangleB a (k + 1)} {S' : FramedTangleB a k}
    {j : Fin (k + 1)} {ε : ℤ} (h : IsStandardTwist S S' j ε x₀ r z₁ d)
    {F : ℝ → FramedTangleB a k} (hF : FramedTangleB.IsSmoothFamily F)
    (hE : TangleB.HasFixedEnds fun s => (F s).toTangleB)
    (hF0 : IsImageUnder id (dropCircle S j) (F 0))
    (hoff : ∀ u, OffRing (F u).toTangleB x₀ r z₁ d) :
    ∃ (S₁ : FramedTangleB a (k + 1)) (S₁' : FramedTangleB a k),
      S.FixedEndIsotopic S₁ ∧ S'.FixedEndIsotopic S₁' ∧
      IsStandardTwist S₁ S₁' j ε x₀ r z₁ d ∧ IsImageUnder id (F 1) (dropCircle S₁ j) :=
  h.exists_of_family (z := fun _ => z₁) (d := fun _ => d) contDiff_const contDiff_const
    (fun _ => ⟨h.pos.2.2, h.inside.2.2.1, h.inside.2.2.2⟩) rfl rfl hF hE hF0
    fun u _ _ hp => (hoff u).notMem_wall hp

/-- The cylinder of a standard twist pair may be made to lie at any heights inside it. -/
theorem IsStandardTwist.exists_slide {S : FramedTangleB a (k + 1)} {S' : FramedTangleB a k}
    {j : Fin (k + 1)} {ε : ℤ} (hS : IsStandardTwist S S' j ε x₀ r z₀ h) (hd : 0 < d)
    (hlo : z₀ - h ≤ z₁ - d) (hhi : z₁ + d ≤ z₀ + h) :
    ∃ (S₁ : FramedTangleB a (k + 1)) (S₁' : FramedTangleB a k),
      S.FixedEndIsotopic S₁ ∧ S'.FixedEndIsotopic S₁' ∧
      IsStandardTwist S₁ S₁' j ε x₀ r z₁ d ∧
      IsImageUnder id (dropCircle S j) (dropCircle S₁ j) := by
  obtain ⟨hr, -, hh⟩ := hS.pos
  obtain ⟨-, -, h1, h2⟩ := hS.inside
  let σ := smoothTransition
  have hσ : ∀ u, 0 ≤ σ u ∧ 0 ≤ 1 - σ u := fun u =>
    ⟨smoothTransition.nonneg u, sub_nonneg.2 (smoothTransition.le_one u)⟩
  let z : ℝ → ℝ := fun u => z₀ + σ u * (z₁ - z₀)
  let e : ℝ → ℝ := fun u => h + σ u * (d - h)
  have hze : ∀ u, 0 < e u ∧ z₀ - h ≤ z u - e u ∧ z u + e u ≤ z₀ + h := fun u => by
    obtain ⟨g1, g2⟩ := hσ u
    refine ⟨?_, ?_, ?_⟩ <;> simp only [z, e]
    · rcases g1.eq_or_lt with hs | hs
      · rw [← hs]; linarith
      · nlinarith [mul_pos hs hd, mul_nonneg g2 hh.le]
    · nlinarith
    · nlinarith
  obtain ⟨S₁, S₁', i1, i2, hS₁, hcopy⟩ := hS.exists_of_family (z := z) (d := e)
    (contDiff_const.add (smoothTransition.contDiff.mul contDiff_const))
    (contDiff_const.add (smoothTransition.contDiff.mul contDiff_const))
    (fun u => by
      obtain ⟨g0, g1, g2⟩ := hze u
      exact ⟨g0, by linarith, by linarith⟩)
    (by simp [z, σ, smoothTransition.zero]) (by simp [e, σ, smoothTransition.zero])
    (F := fun _ => dropCircle S j)
    ⟨TangleB.isSmoothFamily_const _, fun i => (S.arcFrame_contDiff i).comp contDiff_snd,
      fun l => (S.circleFrame_contDiff _).comp contDiff_snd⟩
    (TangleB.hasFixedEnds_const _) (isImageUnder_id _)
    (fun u _ p hp ⟨g1, g2⟩ => hS.notMem_wall p hp (by
      refine ⟨g1, abs_le.2 ?_⟩
      rw [abs_le] at g2
      obtain ⟨-, g3, g4⟩ := hze u
      constructor <;> linarith))
  refine ⟨S₁, S₁', i1, i2, ?_, hcopy⟩
  rwa [show z 1 = z₁ by simp [z, σ, smoothTransition.one],
    show e 1 = d by simp [e, σ, smoothTransition.one]] at hS₁

/-- A direction across finitely many nonzero vectors. -/
theorem exists_real_forall_mul_sub_ne {L : Set (ℝ × ℝ)} (hL : L.Finite) (h0 : ∀ v ∈ L, v ≠ 0) :
    ∃ c : ℝ, ∀ v ∈ L, v.1 * c - v.2 ≠ 0 := by
  obtain ⟨c, hc⟩ := (hL.image fun v => v.2 / v.1).exists_notMem
  refine ⟨c, fun v hv e => ?_⟩
  by_cases h1 : v.1 = 0
  · rw [h1, zero_mul, zero_sub, neg_eq_zero] at e
    exact h0 v hv (Prod.ext h1 e)
  · exact hc ⟨v, hv, by field_simp; linarith⟩

/-- **Row position.**  A twist pair in standard position is isotopic to one in row position. -/
theorem IsStandardTwist.exists_row {S : FramedTangleB a (k + 1)} {S' : FramedTangleB a k}
    {j : Fin (k + 1)} {ε : ℤ} (hS : IsStandardTwist S S' j ε x₀ r z₀ h) :
    ∃ (S₁ : FramedTangleB a (k + 1)) (S₁' : FramedTangleB a k) (j₁ : Fin (k + 1))
      (x₁ r₁ z₁ d₁ : ℝ) (cable Rc : List (ℝ × Bool)),
      S.FixedEndIsotopic S₁ ∧ S'.FixedEndIsotopic S₁' ∧
      IsRowTwist S₁ S₁' j₁ ε x₁ r₁ z₁ d₁ cable Rc := by
  classical
  obtain ⟨hr, hr1, hh⟩ := hS.pos
  -- a regular height
  obtain ⟨z₁, hz₁, hregz⟩ := exists_regular_height (dropCircle S j).toTangleB
    (show z₀ - h < z₀ + h by linarith)
  obtain ⟨d, hd, hdle⟩ := exists_between
    (lt_min (sub_pos.2 hz₁.1) (sub_pos.2 hz₁.2))
  rw [lt_min_iff] at hdle
  obtain ⟨S₁, S₁', i₁, i₁', h₁, c₁⟩ :=
    hS.exists_slide (z₁ := z₁) hd (by linarith [hdle.1]) (by linarith [hdle.2])
  obtain ⟨-, -, hdz, hzH⟩ := h₁.inside
  have hxw₁ := h₁.inside.2.1
  -- onto the line
  obtain ⟨F, hF, hE, hF0, hFoff, hFline⟩ := exists_onLine_family (dropCircle S₁ j) hr hr1
    h₁.inside.1 hxw₁ hd hdz hzH h₁.offRing fun q hq => hregz q (c₁.jets_eq ▸ hq)
  obtain ⟨S₂, S₂', i₂, i₂', h₂, c₂⟩ := h₁.exists_step hF hE hF0 hFoff
  have hline : ∀ q ∈ (dropCircle S₂ j).jets, q.1.2.2 = z₁ →
      q.2.2.2 ≠ 0 ∧ q.1.2.1 = 0 ∧ x₀ - r < q.1.1 := fun q hq => hFline q (c₂.jets_eq ▸ hq)
  -- straight
  obtain ⟨G, η, full, hG, hGE, hG0, hGoff, ⟨hη, hηd⟩, hsort, hsides, hGrow⟩ :=
    exists_row_family (dropCircle S₂ j) hr hd h₂.inside.2.2.1 h₂.inside.2.2.2 h₂.offRing hline
  obtain ⟨S₃, S₃', i₃, i₃', h₃, c₃⟩ := h₂.exists_step hG hGE hG0 hGoff
  have hHt : S₃.height = S₂.height := by
    have := c₃.size_eq.2
    rw [hG.1.2.1 1, hG0.size_eq.2] at this
    exact this
  let R₃ := dropCircle S₃ j
  have hoc : ∀ q : P3 × P3, |q.1.2.2 - z₁| ≤ η → (q ∈ R₃.toTangleB.orientedCarrier ↔
      q ∈ ⋃ b ∈ full, Curve.graphRays S₃.height (fun _ => (b.1, 0)) b.2) := by
    intro q hq
    rw [c₃.orientedCarrier_eq, hHt]
    exact hGrow q hq
  -- the jets near the level
  have hjet : ∀ q ∈ R₃.jets, |q.1.2.2 - z₁| ≤ η →
      (∃ b ∈ full, q.1 = (b.1, 0, q.1.2.2)) ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 ∧ q.2.2.2 ≠ 0 := by
    intro q hq hz
    have := (hoc q hz).1 ((mem_orientedCarrier_iff_jets _).2 ⟨q, hq, 1, one_pos, by simp⟩)
    obtain ⟨b, hb, z, -, c, hc, e⟩ := mem_iUnion₂.1 this
    rw [e]
    refine ⟨⟨b, hb, rfl⟩, ?_⟩
    cases b.2 <;> simp [hc.ne']
  have hηlo : η < z₁ ∧ z₁ + η < S₃.height :=
    ⟨by linarith [h₃.inside.2.2.1], by linarith [h₃.inside.2.2.2]⟩
  -- a horizontal direction across the framing at the level
  have hfin : {q | q ∈ R₃.framing ∧ q.1.2.2 = z₁}.Finite := by
    refine Set.Finite.of_finite_image (f := Prod.fst)
      (((List.finite_toSet full).image fun b => (b.1, (0 : ℝ), z₁)).subset ?_) fun q hq q' hq' e =>
        R₃.eq_of_mem_framing_of_fst_eq hq.1 hq'.1 e
    rintro p ⟨q, ⟨hq, hz⟩, rfl⟩
    obtain ⟨v, hv, e, -, -⟩ := R₃.exists_mem_jets_of_mem_framing hq
    obtain ⟨⟨b, hb, eb⟩, -⟩ := hjet v hv (by rw [e, hz, sub_self, abs_zero]; exact hη.le)
    exact ⟨b, hb, by rw [← e, eb, e, hz]⟩
  obtain ⟨m, hm⟩ := exists_real_forall_mul_sub_ne (hfin.image fun q => (q.2.1, q.2.2.1)) (by
    rintro v ⟨q, ⟨hq, hz⟩, rfl⟩ e0
    obtain ⟨w, hw, e, -, hnt⟩ := R₃.exists_mem_jets_of_mem_framing hq
    obtain ⟨-, w1, w2, w3⟩ := hjet w hw (by rw [e, hz, sub_self, abs_zero]; exact hη.le)
    simp only [Prod.mk_eq_zero] at e0
    exact hnt (q.2.2.2 / w.2.2.2) (Prod.ext (by simp [e0.1, w1]) (Prod.ext (by simp [e0.2, w2])
      (by simp [div_mul_cancel₀ _ w3]))))
  obtain ⟨δ₂, hδ₂, hfar⟩ := TangleB.exists_pos_forall_le_abs_sub
    (K := R₃.framing ∩ {q | q.2.1 * m - q.2.2.1 = 0})
    (R₃.isCompact_framing.inter_right (isClosed_eq
      ((by fun_prop : Continuous fun q : P3 × P3 => q.2.1 * m - q.2.2.1)) continuous_const))
    (f := fun q : P3 × P3 => q.1.2.2) continuous_fst.snd.snd.continuousOn (ζ := z₁) (by
      rintro q ⟨hq, hbad⟩ hz
      exact hm _ ⟨q, ⟨hq, hz⟩, rfl⟩ hbad)
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hη hδ₂)
  rw [lt_min_iff] at hδ'
  obtain ⟨hδη, hδδ₂⟩ := hδ'
  have hend : ∀ η', 0 < η' → η' ≤ δ → ∀ p ∈ TangleB.endLines S₃.width S₃.height,
      TangleB.levelBump z₁ η' p.2.2 = 0 := fun η' h1 h2 p hp =>
    TangleB.levelBump_eq_zero_of_mem_endLines h1 (by linarith) (by linarith) hp
  -- the framing turned to the chosen direction
  obtain ⟨B, hB, hBE, hB0, hBeq, hBfr⟩ := exists_reframe_family R₃
    (B := fun p => TangleB.levelBump z₁ δ p.2.2) (C := fun _ => (1, m, 0))
    ((TangleB.contDiff_levelBump z₁ δ).comp contDiff_snd.snd) contDiff_const
    (fun p => ⟨TangleB.levelBump_nonneg _ _ _, TangleB.levelBump_le_one _ _ _⟩)
    (hend δ hδ le_rfl) (by
      intro q hq w hw e hne u hu c heq
      have hzq : |q.1.2.2 - z₁| < δ := TangleB.abs_sub_lt_of_levelBump_ne_zero hδ hne
      obtain ⟨-, w1, w2, -⟩ := hjet w hw (by rw [e]; linarith)
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, w1, w2, mul_zero, mul_one] at heq
      obtain ⟨e1, e2, -⟩ := heq
      have hu1 : 1 - u ≠ 0 := fun h0 => by rw [h0] at e1; linarith
      have e3 : (1 - u) * (q.2.1 * m - q.2.2.1) = 0 := by linear_combination m * e1 - e2
      have := hfar q ⟨hq, (mul_eq_zero.1 e3).resolve_left hu1⟩
      linarith)
  obtain ⟨S₄, S₄', i₄, i₄', h₄, c₄⟩ := h₃.exists_step hB hBE hB0 fun u => by
    rw [hBeq u]
    exact h₃.offRing
  -- then to the blackboard
  let R₄ := dropCircle S₄ j
  have hj4 : R₄.jets = R₃.jets := by rw [c₄.jets_eq, hBeq]
  have hf4 : R₄.framing = (B 1).framing := c₄.framing_eq
  have hsz4 : R₄.width = R₃.width ∧ R₄.height = R₃.height := by
    refine ⟨c₄.size_eq.1.trans ?_, c₄.size_eq.2.trans ?_⟩ <;> rw [hBeq]
  obtain ⟨C, hC, hCE, hC0, hCeq, hCfr⟩ := exists_reframe_family R₄
    (B := fun p => TangleB.levelBump z₁ (δ / 3) p.2.2) (C := fun _ => (0, -1, 0))
    ((TangleB.contDiff_levelBump z₁ (δ / 3)).comp contDiff_snd.snd) contDiff_const
    (fun p => ⟨TangleB.levelBump_nonneg _ _ _, TangleB.levelBump_le_one _ _ _⟩)
    (by rw [hsz4.1, hsz4.2]; exact hend (δ / 3) (by positivity) (by linarith)) (by
      intro q₂ hq₂ w hw e hne u hu c heq
      obtain ⟨q, hq, e1, e2⟩ := hBfr q₂ (hf4 ▸ hq₂)
      have hzq : |q.1.2.2 - z₁| < δ / 3 := by
        rw [← e1]
        exact TangleB.abs_sub_lt_of_levelBump_ne_zero (by positivity) hne
      rw [TangleB.levelBump_eq_one hδ hzq.le, sub_self, zero_smul, zero_add, one_smul] at e2
      obtain ⟨-, w1, w2, -⟩ := hjet w (hj4 ▸ hw) (by rw [e, e1]; linarith)
      simp only [e2, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, w1, w2, mul_zero, mul_one, mul_neg, add_zero] at heq
      obtain ⟨c1, c2, -⟩ := heq
      obtain rfl : u = 1 := by linarith
      norm_num at c2)
  obtain ⟨S₅, S₅', i₅, i₅', h₅, c₅⟩ := h₄.exists_step hC hCE hC0 fun u => by
    rw [hCeq u]
    exact h₄.offRing
  -- a thin cylinder
  have hd5 : 0 < δ / 18 := by positivity
  obtain ⟨S₆, S₆', i₆, i₆', h₆, c₆⟩ :=
    h₅.exists_slide (z₁ := z₁) hd5 (by linarith) (by linarith)
  refine ⟨S₆, S₆', j, x₀, r, z₁, δ / 18, full.filter fun b => |b.1 - x₀| < r,
    full.filter fun b => x₀ + r < b.1,
    i₁.trans (i₂.trans (i₃.trans (i₄.trans (i₅.trans i₆)))),
    i₁'.trans (i₂'.trans (i₃'.trans (i₄'.trans (i₅'.trans i₆')))), ?_⟩
  let R₆ := dropCircle S₆ j
  have hR6oc : R₆.toTangleB.orientedCarrier = R₃.toTangleB.orientedCarrier := by
    rw [c₆.orientedCarrier_eq, c₅.orientedCarrier_eq, hCeq, c₄.orientedCarrier_eq, hBeq]
  have hR6fr : R₆.framing = (C 1).framing := by rw [c₆.framing_eq, c₅.framing_eq]
  have hR6H : S₆.height = S₃.height ∧ S₆.width = S₃.width := by
    refine ⟨c₆.size_eq.2.trans (c₅.size_eq.2.trans ?_), c₆.size_eq.1.trans (c₅.size_eq.1.trans ?_)⟩
    · rw [hCeq]; exact hsz4.2
    · rw [hCeq]; exact hsz4.1
  have hHw : S₃.width = S₂.width := by
    have := c₃.size_eq.1
    rw [hG.1.1 1, hG0.size_eq.1] at this
    exact this
  -- the sets in the band
  have hband : ∀ q : P3 × P3, |q.1.2.2 - z₁| ≤ 2 * (δ / 18) →
      (q ∈ R₆.toTangleB.orientedCarrier ↔
        ∃ b ∈ full, q ∈ Curve.graphRays S₆.height (fun _ => (b.1, 0)) b.2) := by
    intro q hq
    rw [hR6oc, hR6H.1, hoc q (by linarith)]
    exact mem_iUnion₂.trans (by simp only [exists_prop])
  have hzI : ∀ q : P3 × P3, |q.1.2.2 - z₁| ≤ 2 * (δ / 18) →
      q.1.2.2 ∈ Icc (0 : ℝ) S₆.height := fun q hq => by
    rw [abs_le] at hq
    rw [hR6H.1]
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hframe : ∀ q : P3 × P3, |q.1.2.2 - z₁| ≤ 2 * (δ / 18) →
      (q ∈ R₆.framing ↔
        ∃ b ∈ full, q ∈ Curve.graphFrames S₆.height (fun _ => (b.1, 0)) fun _ => 0) := by
    intro q hq
    have hvec : ∀ q' ∈ R₆.framing, |q'.1.2.2 - z₁| ≤ 2 * (δ / 18) → q'.2 = (0, -1, 0) := by
      intro q' hq' hz'
      obtain ⟨q₂, -, e1, e2⟩ := hCfr q' (hR6fr ▸ hq')
      rw [e2, TangleB.levelBump_eq_one (by positivity : (0 : ℝ) < δ / 3) (by rw [← e1]; linarith),
        sub_self, zero_smul, zero_add, one_smul]
    constructor
    · intro hqm
      obtain ⟨w, hw, e, -, -⟩ := R₆.exists_mem_jets_of_mem_framing hqm
      have hwoc : (w.1, w.2) ∈ R₆.toTangleB.orientedCarrier :=
        (mem_orientedCarrier_iff_jets _).2 ⟨w, hw, 1, one_pos, by simp⟩
      obtain ⟨b, hb, z, -, c, -, ew⟩ := (hband _ (by show |w.1.2.2 - z₁| ≤ _; rwa [e])).1 hwoc
      refine ⟨b, hb, q.1.2.2, hzI q hq, Prod.ext ?_ (by rw [hvec q hqm hq]; simp)⟩
      have ew1 := congrArg Prod.fst ew
      rw [show (w.1, w.2).1 = q.1 from e] at ew1
      rw [ew1]
    · rintro ⟨b, hb, z, hz, rfl⟩
      have hmem : (((b.1, 0, z), (if b.2 then -(1 : ℝ) else 1) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) :
          P3 × P3) ∈ R₆.toTangleB.orientedCarrier :=
        (hband ((b.1, 0, z), (if b.2 then -(1 : ℝ) else 1) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) hq).2
          ⟨b, hb, z, hz, 1, one_pos, by simp⟩
      obtain ⟨w, hw, c, hc, ew⟩ := (mem_orientedCarrier_iff_jets _).1 hmem
      have hpc : ((b.1, 0, z) : P3) ∈ R₆.carrier := by
        rw [R₆.toTangleB.carrier_eq_image_jets]
        exact ⟨w, hw, (congrArg Prod.fst ew).symm⟩
      rcases hpc with hpc | hpc
      · obtain ⟨i, t, ht, et⟩ := mem_iUnion.1 hpc
        exact Or.inl ⟨i, t, ht, Prod.ext et.symm (by
          rw [hvec _ (R₆.mem_framing_arc i ht) (by rw [et]; exact hq)]; simp)⟩
      · obtain ⟨l, t, et⟩ := mem_iUnion.1 hpc
        exact Or.inr ⟨l, t, Prod.ext et.symm (by
          rw [hvec _ (R₆.mem_framing_circle l t) (by rw [et]; exact hq)]; simp)⟩
  -- the twist
  set f := ringTwist x₀ r z₁ (δ / 18) (-ε) with hf
  have hfd : ∀ p ∈ R₆.carrier, DifferentiableAt ℝ f p := fun p hp =>
    (contDiffAt_ringTwist hd5 _ (h₆.notMem_wall p hp)).differentiableAt (by simp)
  have hfz : ∀ p, (f p).2.2 = p.2.2 := fun p => ringTwist_snd_snd x₀ r z₁ (δ / 18) _ p
  have hline6 : ∀ q, |q.1.2.2 - z₁| ≤ 2 * (δ / 18) → (q ∈ R₆.toTangleB.orientedCarrier →
      ∃ b ∈ full, ∃ c : ℝ, 0 < c ∧
        q = ((b.1, 0, q.1.2.2), (if b.2 then -c else c) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))) := by
    intro q hq hqm
    obtain ⟨b, hb, z, -, c, hc, rfl⟩ := (hband q hq).1 hqm
    exact ⟨b, hb, c, hc, by simp⟩
  have hcab : ∀ {b}, b ∈ full.filter (fun b => |b.1 - x₀| < r) ↔ b ∈ full ∧ |b.1 - x₀| < r := by
    simp
  have hrc : ∀ {b}, b ∈ full.filter (fun b => x₀ + r < b.1) ↔ b ∈ full ∧ x₀ + r < b.1 := by
    simp
  have hall : ∀ {b}, b ∈ full.filter (fun b => |b.1 - x₀| < r) ++
      full.filter (fun b => x₀ + r < b.1) ↔ b ∈ full := by
    intro b
    rw [List.mem_append, hcab, hrc]
    exact ⟨fun h => h.elim And.left And.left,
      fun h => (hsides b h).imp (fun g => ⟨h, g⟩) fun g => ⟨h, g.1⟩⟩
  have hpos5 : 2 * (δ / 18) < z₁ ∧ z₁ + 2 * (δ / 18) < S₆.height := by
    rw [hR6H.1]
    exact ⟨by linarith, by linarith⟩
  exact {
    sign := h₆.sign
    pos := h₆.pos
    inside := ⟨h₆.inside.1, h₆.inside.2.1, hpos5.1, hpos5.2⟩
    circle_eq := h₆.circle_eq
    size_eq := h₆.size_eq
    sorted := by
      refine List.pairwise_append.2 ⟨hsort.filter _, hsort.filter _, fun b hb b' hb' => ?_⟩
      linarith [(abs_lt.1 (hcab.1 hb).2).2, (hrc.1 hb').2]
    cable_mem := fun b hb => (hcab.1 hb).2
    right_mem := fun b hb => by
      obtain ⟨hb1, hb2⟩ := hrc.1 hb
      refine ⟨hb2, ?_⟩
      rcases hsides b hb1 with g | g
      · linarith [(abs_lt.1 g).2]
      · rw [hR6H.2, hHw]; exact g.2
    mem_iff := fun q hq => by
      rw [h₆.mem_orientedCarrier_iff, hband q hq, or_comm]
      simp only [mem_union, mem_iUnion, exists_prop, hall]
    frame_iff := fun q hq => by
      rw [h₆.mem_framing_iff, hframe q hq, or_comm]
      simp only [mem_union, mem_iUnion, exists_prop, hall]
    twisted_iff := fun q hq => by
      rw [h₆.isImageUnder.mem_orientedCarrier_iff hfd]
      simp only [mem_union, mem_iUnion, exists_prop, hcab, hrc]
      constructor
      · rintro ⟨q₀, hq₀, rfl⟩
        simp only [← hf, hfz] at hq
        obtain ⟨b, hb, c, hc, e⟩ := hline6 q₀ hq hq₀
        rw [e]
        rcases hsides b hb with g | g
        · obtain ⟨e1, e2, -⟩ := twist_cable_point (z₀ := z₁) hd5 (-ε) g q₀.1.2.2
          refine Or.inr ⟨b, ⟨hb, g⟩, q₀.1.2.2, hzI q₀ hq, c, hc, ?_⟩
          simp only [← hf, map_smul] at e1 e2 ⊢
          rw [e1, e2]
        · obtain ⟨e1, e2⟩ := twist_side_point (z₀ := z₁) (h := δ / 18) hr (-ε)
            (p := (b.1, 0, q₀.1.2.2)) g.1
          refine Or.inl ⟨b, ⟨hb, g.1⟩, q₀.1.2.2, hzI q₀ hq, c, hc, ?_⟩
          simp only [← hf] at e1 e2 ⊢
          rw [e1, e2]
          simp
      · rintro (⟨b, ⟨hb, g⟩, z, hz, c, hc, rfl⟩ | ⟨b, ⟨hb, g⟩, z, hz, c, hc, rfl⟩)
        · obtain ⟨e1, e2⟩ := twist_side_point (z₀ := z₁) (h := δ / 18) hr (-ε) (p := (b.1, 0, z)) g
          refine ⟨((b.1, 0, z), (if b.2 then -c else c) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))),
            (hband ((b.1, 0, z), (if b.2 then -c else c) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) hq).2
              ⟨b, hb, z, hz, c, hc, by simp⟩, ?_⟩
          simp only [← hf] at e1 e2 ⊢
          rw [e1, e2]
          simp
        · obtain ⟨e1, e2, -⟩ := twist_cable_point (z₀ := z₁) hd5 (-ε) g z
          refine ⟨((b.1, 0, z), (if b.2 then -c else c) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))),
            (hband ((b.1, 0, z), (if b.2 then -c else c) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) hq).2
              ⟨b, hb, z, hz, c, hc, by simp⟩, ?_⟩
          simp only [← hf, map_smul] at e1 e2 ⊢
          rw [e1, e2]
    twisted_frame_iff := fun q hq => by
      rw [h₆.isImageUnder.mem_framing_iff]
      simp only [mem_union, mem_iUnion, exists_prop, hcab, hrc]
      constructor
      · rintro ⟨q₀, hq₀, rfl⟩
        simp only [← hf, hfz] at hq
        obtain ⟨b, hb, z, hz, rfl⟩ := (hframe q₀ hq).1 hq₀
        rcases hsides b hb with g | g
        · obtain ⟨e1, -, e3⟩ := twist_cable_point (z₀ := z₁) hd5 (-ε) g z
          refine Or.inr ⟨b, ⟨hb, g⟩, z, hz, ?_⟩
          simp only [← hf, sin_zero, cos_zero] at e1 e3 ⊢
          rw [e1, e3]
        · obtain ⟨e1, e2⟩ := twist_side_point (z₀ := z₁) (h := δ / 18) hr (-ε)
            (p := (b.1, 0, z)) g.1
          refine Or.inl ⟨b, ⟨hb, g.1⟩, z, hz, ?_⟩
          simp only [← hf] at e1 e2 ⊢
          rw [e1, e2]
          rfl
      · rintro (⟨b, ⟨hb, g⟩, z, hz, rfl⟩ | ⟨b, ⟨hb, g⟩, z, hz, rfl⟩)
        · obtain ⟨e1, e2⟩ := twist_side_point (z₀ := z₁) (h := δ / 18) hr (-ε) (p := (b.1, 0, z)) g
          refine ⟨((b.1, 0, z), (sin (0 : ℝ), -cos (0 : ℝ), (0 : ℝ))),
            (hframe ((b.1, 0, z), (sin (0 : ℝ), -cos (0 : ℝ), (0 : ℝ))) hq).2
              ⟨b, hb, z, hz, rfl⟩, ?_⟩
          simp only [← hf] at e1 e2 ⊢
          rw [e1, e2]
          rfl
        · obtain ⟨e1, -, e3⟩ := twist_cable_point (z₀ := z₁) hd5 (-ε) g z
          refine ⟨((b.1, 0, z), (sin (0 : ℝ), -cos (0 : ℝ), (0 : ℝ))),
            (hframe ((b.1, 0, z), (sin (0 : ℝ), -cos (0 : ℝ), (0 : ℝ))) hq).2
              ⟨b, hb, z, hz, rfl⟩, ?_⟩
          simp only [← hf, sin_zero, cos_zero] at e1 e3 ⊢
          rw [e1, e3]
    off_iff := fun q hq => by
      have hne : q.1.2.2 ≠ z₁ := fun e => by
        rw [e, sub_self, abs_zero] at hq
        linarith
      have hfix : ∀ p ∈ R₆.carrier, δ / 18 ≤ |p.2.2 - z₁| →
          f p = p ∧ fderiv ℝ f p = ContinuousLinearMap.id ℝ P3 := fun p hp hz =>
        twist_off_point hd5 _ (h₆.notMem_wall p hp) hz
      constructor
      · rw [h₆.mem_orientedCarrier_iff, h₆.isImageUnder.mem_orientedCarrier_iff hfd]
        constructor
        · rintro ⟨q₀, hq₀, rfl⟩
          simp only [← hf, hfz] at hq
          obtain ⟨w, hw, c, -, e⟩ := (mem_orientedCarrier_iff_jets _).1 hq₀
          have hc : q₀.1 ∈ R₆.carrier := by
            rw [R₆.toTangleB.carrier_eq_image_jets]
            exact ⟨w, hw, by rw [e]⟩
          obtain ⟨e1, e2⟩ := hfix _ hc hq
          refine Or.inl ?_
          simp only [← hf, e1, e2]
          exact hq₀
        · rintro (hqR | ⟨t, c, -, rfl⟩)
          · obtain ⟨w, hw, c, -, e⟩ := (mem_orientedCarrier_iff_jets _).1 hqR
            have hc : q.1 ∈ R₆.carrier := by
              rw [R₆.toTangleB.carrier_eq_image_jets]
              exact ⟨w, hw, by rw [e]⟩
            obtain ⟨e1, e2⟩ := hfix _ hc hq
            exact ⟨q, hqR, by simp [← hf, e1, e2]⟩
          · exact absurd rfl hne
      · rw [h₆.mem_framing_iff, h₆.isImageUnder.mem_framing_iff]
        constructor
        · rintro ⟨q₀, hq₀, rfl⟩
          simp only [← hf, hfz] at hq
          obtain ⟨w, hw, e, -, -⟩ := R₆.exists_mem_jets_of_mem_framing hq₀
          have hc : q₀.1 ∈ R₆.carrier := by
            rw [R₆.toTangleB.carrier_eq_image_jets]
            exact ⟨w, hw, e⟩
          obtain ⟨e1, e2⟩ := hfix _ hc hq
          refine Or.inl ?_
          simp only [← hf, e1, e2]
          exact hq₀
        · rintro (hqR | ⟨t, rfl⟩)
          · obtain ⟨w, hw, e, -, -⟩ := R₆.exists_mem_jets_of_mem_framing hqR
            have hc : q.1 ∈ R₆.carrier := by
              rw [R₆.toTangleB.carrier_eq_image_jets]
              exact ⟨w, hw, e⟩
            obtain ⟨e1, e2⟩ := hfix _ hc hq
            exact ⟨q, hqR, by simp [← hf, e1, e2]⟩
          · exact absurd rfl hne }

end FiniteTypeFoundations.RelativeKirby

end
