import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalCoords
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalSet
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.ExtensionData
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.OpenClasses
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.Existence
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Moved
import Canon.Lemmas.CobordismLow.Generic.SimplexBoundary
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Boxes around the sheets of a family in position

Around a critical point at which the second orbit derivative of the last time is not zero a box
of orbits shrinks and translates to one with a single sheet.  When the family is valid along
orbits and the critical points at which this derivative vanishes are framed, the critical points
near which all are framed and the cores of finitely many such boxes cover the critical set.

## Main results

* `CobordismLow.DimensionTwo.Framed.OrbitBox.exists_middleLine`: the bounds near a point of a box.
* `CobordismLow.DimensionTwo.Framed.OrbitBox.exists_sheetBox`: one sheet box at a point of a box.
* `CobordismLow.DimensionTwo.Framed.exists_sheetCover`: the finite cover.
-/

open CategoryTheory Set Filter Metric Canon.Bordism
open CobordismLow.Generic (IsChartBound)
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}

/-- Near a critical point of the core of a box at which the second orbit derivative has the sign
`σ`, it keeps this sign on the box and the label on the second vector stays nonzero where `σ` is
negative. -/
theorem OrbitBox.eventually_sign (B₀ : OrbitBox x W f) (hf : IsFrameExtension x W f)
    {q : Coords N × Canon.TopologicalSimplex b.len} (hq : q ∈ criticalSet x N) (hqB : q ∈ B₀.core)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσq : 0 < σ * orbitSecond f q)
    (hlab : orbitSecond f q < 0 → ∀ h : inclPoint N q ∈ x.family.total, (value x ⟨_, h⟩).2.2 ≠ 0) :
    ∀ᶠ z in 𝓝 (B₀.coord q, q.2), z ∈ ball (0 : ℝ × ℝ) B₀.radius ×ˢ B₀.params ∧
      0 < σ * orbitSecond f (B₀.chart z, z.2) ∧
      (σ = -1 → ∀ h : inclPoint N (B₀.chart z, z.2) ∈ x.family.total,
        (value x ⟨_, h⟩).2.2 ≠ 0) := by
  classical
  obtain ⟨⟨hqD, hqr⟩, -⟩ := hqB
  obtain ⟨-, hqP, hchart⟩ := B₀.chart_coord q hqD hq.1
  let O := ball (0 : ℝ × ℝ) B₀.radius ×ˢ B₀.params
  have hO : O ∈ 𝓝 (B₀.coord q, q.2) := (isOpen_ball.prod B₀.isOpen_params).mem_nhds
    ⟨ball_subset_ball (by linarith [B₀.radius_pos]) hqr, hqP⟩
  let at₀ : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → Coords N × Canon.TopologicalSimplex b.len :=
    fun z ↦ (B₀.chart z, z.2)
  have hat : ContinuousOn at₀ O :=
    B₀.isSmoothAlongFibres_chart.continuousOn.prodMk continuousOn_snd
  have hat₀ : at₀ (B₀.coord q, q.2) = q := Prod.ext hchart rfl
  have hsec : ∀ᶠ z in 𝓝 (B₀.coord q, q.2), 0 < σ * orbitSecond f (at₀ z) :=
    ((continuousOn_const.mul (hf.continuousOn_orbitSecond.2.comp hat
      fun z hz ↦ B₀.domain_subset (B₀.mem_domain z hz))).continuousAt hO).eventually_mem
        (isOpen_Ioi.mem_nhds (show (0 : ℝ) < σ * orbitSecond f (at₀ (B₀.coord q, q.2)) by
          rw [hat₀]; exact hσq))
  refine (Filter.Eventually.and hO hsec).and ?_ |>.mono fun z hz ↦ ⟨hz.1.1, hz.1.2, hz.2⟩
  rcases hσ with e | e
  · exact Eventually.of_forall fun z h ↦ by rw [e] at h; norm_num at h
  let g : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ := fun z ↦
    if h : inclPoint N (at₀ z) ∈ x.family.total then (value x ⟨_, h⟩).2.2 else 0
  have hgc : ContinuousOn g O := continuousOn_iff_continuous_domRestrict.2 <| by
    refine Continuous.congr ?_ fun z : O ↦ (dif_pos (B₀.mem_total z z.2)).symm
    exact ((x.str : TangentField labelType x.family.total).continuous_value.comp
      (((continuous_inclPoint N).comp (continuousOn_iff_continuous_domRestrict.1 hat)).subtype_mk
        _)).snd.snd
  have hne : g (B₀.coord q, q.2) ≠ 0 := by
    have hmem : inclPoint N (at₀ (B₀.coord q, q.2)) ∈ x.family.total := by rw [hat₀]; exact hq.1
    simp only [g, dif_pos hmem]
    simp only [hat₀]
    exact hlab (by rw [e] at hσq; linarith) hq.1
  refine ((hgc.continuousAt hO).eventually_ne hne).mono fun z hz _ h ↦ ?_
  rwa [show g z = _ from dif_pos h] at hz

/-- Where the second orbit derivative has the sign `σ` on a middle line through a critical point,
the orbit derivative of the last time has the signs of the sides near the two middle heights. -/
theorem OrbitBox.eventually_sides (B₀ : OrbitBox x W f) (hf : IsFrameExtension x W f)
    {q : Coords N × Canon.TopologicalSimplex b.len} (hq : q ∈ criticalSet x N) (hqB : q ∈ B₀.core)
    {σ δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ s, |s - (B₀.coord q).1| < δ →
      ((s, (B₀.coord q).2), q.2) ∈ ball (0 : ℝ × ℝ) B₀.radius ×ˢ B₀.params ∧
        0 < σ * orbitSecond f (B₀.chart ((s, (B₀.coord q).2), q.2), q.2)) :
    ∀ᶠ z : ℝ × Canon.TopologicalSimplex b.len in 𝓝 ((B₀.coord q).2, q.2),
      σ * (f (B₀.chart (((B₀.coord q).1 - δ / 2, z.1), z.2), z.2) 1).2 1 < 0 ∧
        0 < σ * (f (B₀.chart (((B₀.coord q).1 + δ / 2, z.1), z.2), z.2) 1).2 1 := by
  obtain ⟨⟨hqD, -⟩, -⟩ := hqB
  obtain ⟨-, -, hchart⟩ := B₀.chart_coord q hqD hq.1
  set c := B₀.coord q
  let O := ball (0 : ℝ × ℝ) B₀.radius ×ˢ B₀.params
  have hO : IsOpen O := isOpen_ball.prod B₀.isOpen_params
  have hatW : MapsTo (fun z ↦ (B₀.chart z, z.2)) O W :=
    fun z hz ↦ B₀.domain_subset (B₀.mem_domain z hz)
  let τ : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ := fun z ↦ (f (B₀.chart z, z.2) 1).2 1
  have hτc : ContinuousOn τ O :=
    ((continuous_apply 1).comp_continuousOn ((continuous_apply 1).comp_continuousOn
      (hf.2.1.continuousOn.comp
        (B₀.isSmoothAlongFibres_chart.continuousOn.prodMk continuousOn_snd) hatW)).snd)
  have hder : ∀ s, |s - c.1| < δ → HasDerivAt (fun u ↦ σ * τ ((u, c.2), q.2))
      (σ * orbitSecond f (B₀.chart ((s, c.2), q.2), q.2)) s := fun s hs ↦ by
    obtain ⟨hsO, -⟩ := hin s hs
    have hd := ((hf.2.1.comp_left
      ((lastTimeLinear N).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Coords N) 1))).hasFDerivAt
            (hatW hsO)).comp_hasDerivAt s (B₀.hasDerivAt_line hsO.1 hsO.2)
    exact hd.const_mul σ
  have hI : ∀ {s}, s ∈ Ioo (c.1 - δ) (c.1 + δ) → |s - c.1| < δ := fun hs ↦
    abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmono : StrictMonoOn (fun u ↦ σ * τ ((u, c.2), q.2)) (Ioo (c.1 - δ) (c.1 + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun s hs ↦ (hder s (hI hs)).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Ioo] at hs
    rw [(hder s (hI hs)).deriv]
    exact (hin s (hI hs)).2
  have h₀ : σ * τ ((c.1, c.2), q.2) = 0 := by
    have h := hq.2 1
    rw [hf.2.2 q (B₀.domain_subset hqD) hq.1 1] at h
    simp only [τ, Prod.mk.eta, hchart]
    rw [show (f q 1).2 1 = 0 by simpa [inclLinear] using h, mul_zero]
  have hnear : ∀ s, |s - c.1| < δ → ∀ (J : Set ℝ), IsOpen J → σ * τ ((s, c.2), q.2) ∈ J →
      ∀ᶠ z : ℝ × Canon.TopologicalSimplex b.len in 𝓝 (c.2, q.2), σ * τ ((s, z.1), z.2) ∈ J := by
    intro s hs J hJ hmem
    have h : ContinuousAt (fun z : ℝ × Canon.TopologicalSimplex b.len ↦ σ * τ ((s, z.1), z.2))
        (c.2, q.2) :=
      ContinuousAt.comp (g := fun z ↦ σ * τ z)
        (f := fun z : ℝ × Canon.TopologicalSimplex b.len ↦ (((s, z.1) : ℝ × ℝ), z.2))
        (x := (c.2, q.2))
        ((continuousOn_const.mul hτc).continuousAt (hO.mem_nhds (hin s hs).1)) (by fun_prop)
    exact h.eventually_mem (hJ.mem_nhds hmem)
  have hl : c.1 - δ / 2 ∈ Ioo (c.1 - δ) (c.1 + δ) := ⟨by linarith, by linarith⟩
  have hu : c.1 + δ / 2 ∈ Ioo (c.1 - δ) (c.1 + δ) := ⟨by linarith, by linarith⟩
  have hc : c.1 ∈ Ioo (c.1 - δ) (c.1 + δ) := ⟨by linarith, by linarith⟩
  exact (hnear _ (hI hl) _ isOpen_Iio (h₀ ▸ hmono hl hc (by linarith))).and
    (hnear _ (hI hu) _ isOpen_Ioi (h₀ ▸ hmono hc hu (by linarith)))

/-- Near a critical point of the core of a box at which the second orbit derivative has the sign
`σ` there are a size, a factor for the height and neighbourhoods of the parameter such that on the
translated and flattened square the sign persists, the label on the second vector stays nonzero
where `σ` is negative, and the orbit derivative changes sign between the two middle heights. -/
theorem OrbitBox.exists_middleLine (B₀ : OrbitBox x W f) (hf : IsFrameExtension x W f)
    {q : Coords N × Canon.TopologicalSimplex b.len} (hq : q ∈ criticalSet x N) (hqB : q ∈ B₀.core)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσq : 0 < σ * orbitSecond f q)
    (hlab : orbitSecond f q < 0 → ∀ h : inclPoint N q ∈ x.family.total, (value x ⟨_, h⟩).2.2 ≠ 0) :
    ∃ δ > 0, ∃ t > 0, ∃ P K : Set (Canon.TopologicalSimplex b.len),
      IsOpen P ∧ IsCompact K ∧ K ⊆ P ∧ q.2 ∈ interior K ∧ P ⊆ B₀.params ∧
      (∀ z ∈ ball (0 : ℝ × ℝ) δ ×ˢ P,
        let w := (((B₀.coord q).1 + z.1.1, (B₀.coord q).2 + t * z.1.2), z.2)
        w ∈ ball (0 : ℝ × ℝ) B₀.radius ×ˢ B₀.params ∧
          0 < σ * orbitSecond f (B₀.chart w, z.2) ∧
          (σ = -1 → ∀ h : inclPoint N (B₀.chart w, z.2) ∈ x.family.total,
            (value x ⟨_, h⟩).2.2 ≠ 0)) ∧
      ∀ X : ℝ, |X| < δ → ∀ p ∈ P,
        σ * (f (B₀.chart (((B₀.coord q).1 - δ / 2, (B₀.coord q).2 + t * X), p), p) 1).2 1 < 0 ∧
          0 <
            σ * (f (B₀.chart (((B₀.coord q).1 + δ / 2, (B₀.coord q).2 + t * X), p), p) 1).2 1 := by
  set c := B₀.coord q
  obtain ⟨U₁, hU₁, V₁, hV₁, hUV⟩ :=
    mem_nhds_prod_iff.1 (B₀.eventually_sign hf hq hqB hσ hσq hlab)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU₁
  have hin : ∀ {s y : ℝ} {p}, |s - c.1| < δ → |y - c.2| < δ → p ∈ V₁ →
      ((s, y), p) ∈ {z | z ∈ ball (0 : ℝ × ℝ) B₀.radius ×ˢ B₀.params ∧
        0 < σ * orbitSecond f (B₀.chart z, z.2) ∧
        (σ = -1 → ∀ h : inclPoint N (B₀.chart z, z.2) ∈ x.family.total,
          (value x ⟨_, h⟩).2.2 ≠ 0)} := fun hs hy hp ↦ by
    refine hUV ⟨hδU ?_, hp⟩
    simp only [mem_ball, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
      Real.norm_eq_abs, max_lt_iff]
    exact ⟨hs, hy⟩
  obtain ⟨U₂, hU₂, V₂, hV₂, hUV₂⟩ := mem_nhds_prod_iff.1 (B₀.eventually_sides hf hq hqB hδ
    fun s hs ↦
      let h := hin hs (by simpa using hδ : |c.2 - c.2| < δ) (mem_of_mem_nhds hV₁)
      ⟨h.1, h.2.1⟩)
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hU₂
  let t : ℝ := min 1 (η / δ)
  have ht : 0 < t := lt_min one_pos (div_pos hη hδ)
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htη : t * δ ≤ η := by
    have := min_le_right (1 : ℝ) (η / δ)
    exact (le_div_iff₀ hδ).1 this
  obtain ⟨P, hP, hqP', hPV⟩ : ∃ P, IsOpen P ∧ q.2 ∈ P ∧ P ⊆ V₁ ∩ V₂ ∩ B₀.params := by
    obtain ⟨P, hPs, hP, hqP'⟩ := _root_.mem_nhds_iff.1
      (inter_mem (inter_mem hV₁ hV₂) (B₀.isOpen_params.mem_nhds
        (B₀.chart_coord q hqB.1.1 hq.1).2.1))
    exact ⟨P, hP, hqP', hPs⟩
  obtain ⟨K, hK, hqK', hKP⟩ := exists_compact_subset hP hqP'
  have hball : ∀ {e : ℝ × ℝ}, e ∈ ball (0 : ℝ × ℝ) δ →
      |e.1| < δ ∧ |t * e.2| < δ ∧ |t * e.2| < η := by
    intro e he
    simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, max_lt_iff] at he
    rw [abs_mul, abs_of_pos ht]
    refine ⟨he.1, ?_, (mul_lt_mul_of_pos_left he.2 ht).trans_le htη⟩
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht₁) he.2
  refine ⟨δ, hδ, t, ht, P, K, hP, hK, hKP, hqK', fun p hp ↦ (hPV hp).2, fun z hz ↦ ?_,
    fun X hX p hp ↦ ?_⟩
  · exact hin (s := c.1 + z.1.1) (y := c.2 + t * z.1.2)
      (by simpa using (hball hz.1).1) (by simpa using (hball hz.1).2.1) (hPV hz.2).1.1
  · have hy := (hball (e := (0, X)) (mem_ball_zero_iff.2 (by simpa using hX))).2.2
    have hU : c.2 + t * X ∈ U₂ := hηU (by simpa [mem_ball, Real.dist_eq, c] using hy)
    exact hUV₂ (show (c.2 + t * X, p) ∈ U₂ ×ˢ V₂ from ⟨hU, (hPV hp).1.2⟩)

/-- **One sheet near a point.** A box of orbits shrinks and translates to a sheet box around a
critical point of its core at which the second orbit derivative is not zero. -/
theorem OrbitBox.exists_sheetBox (B₀ : OrbitBox x W f) (hf : IsFrameExtension x W f)
    {q : Coords N × Canon.TopologicalSimplex b.len} (hq : q ∈ criticalSet x N) (hqB : q ∈ B₀.core)
    (h₂ : orbitSecond f q ≠ 0) (hlab : orbitSecond f q < 0 →
      ∀ h : inclPoint N q ∈ x.family.total, (value x ⟨_, h⟩).2.2 ≠ 0) :
    ∃ B : SheetBox x W f, B.params ⊆ B₀.params ∧ q ∈ B.core := by
  have hr₀ := B₀.radius_pos
  have hqD : q ∈ B₀.domain := hqB.1.1
  set c := B₀.coord q
  let σ : ℝ := if 0 < orbitSecond f q then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by simp only [σ]; split_ifs <;> simp
  have hσq : 0 < σ * orbitSecond f q := by
    rcases h₂.lt_or_gt with h | h
    · simp [σ, h.not_gt, h]
    · simp [σ, h]
  obtain ⟨δ, hδ, t, ht, P, K, hP, hK, hKP, hqK', hPB, hmemO, hedges⟩ :=
    B₀.exists_middleLine hf hq hqB hσ hσq hlab
  have hqP' : q.2 ∈ P := hKP (interior_subset hqK')
  have hO : IsOpen (ball (0 : ℝ × ℝ) B₀.radius ×ˢ B₀.params) := isOpen_ball.prod B₀.isOpen_params
  -- the new coordinates
  let A : ℝ × ℝ → ℝ × ℝ := fun e ↦ (c.1 + e.1, c.2 + t * e.2)
  let A' : ℝ × ℝ → ℝ × ℝ := fun e ↦ (e.1 - c.1, t⁻¹ * (e.2 - c.2))
  have hA : ContDiff ℝ ∞ A := by fun_prop
  have hA' : ContDiff ℝ ∞ A' := by fun_prop
  have hAA : ∀ e, A' (A e) = e := fun e ↦ by simp [A, A', ht.ne']
  have hA'A : ∀ e, A (A' e) = e := fun e ↦ by simp [A, A', ht.ne']
  have hfst : IsSmoothAlongFibres (fun z : (ℝ × ℝ) × Canon.TopologicalSimplex b.len ↦ A z.1)
      (ball 0 δ ×ˢ P) := .of_contDiff hA
  have hsq : closedBall (0 : ℝ × ℝ) (3 * δ / 4) ×ˢ K ⊆ ball 0 δ ×ˢ P :=
    prod_mono (closedBall_subset_ball (by linarith)) hKP
  have hmemA : ∀ z ∈ ball (0 : ℝ × ℝ) δ ×ˢ P,
      (A z.1, z.2) ∈ ball (0 : ℝ × ℝ) B₀.radius ×ˢ B₀.params := fun z hz ↦ (hmemO z hz).1
  let D : Set (Coords N × Canon.TopologicalSimplex b.len) :=
    (B₀.domain ∩ (fun p ↦ A' (B₀.coord p)) ⁻¹' ball 0 δ) ∩ Prod.snd ⁻¹' P
  have hD : IsOpen D := ((hA'.continuous.comp_continuousOn
    B₀.isSmoothAlongFibres_coord.continuousOn).isOpen_inter_preimage B₀.isOpen_domain
      isOpen_ball).inter (hP.preimage continuous_snd)
  let B : SheetBox x W f :=
    { radius := δ
      radius_pos := hδ
      params := P
      isOpen_params := hP
      coreParams := K
      isCompact_coreParams := hK
      coreParams_subset := hKP
      chart := fun z ↦ B₀.chart (A z.1, z.2)
      domain := D
      isOpen_domain := hD
      coord := fun p ↦ A' (B₀.coord p)
      isSmoothAlongFibres_chart := B₀.isSmoothAlongFibres_chart.comp hfst
        (isOpen_ball.prod hP) hO fun z hz ↦ (hmemA z hz)
      isSmoothAlongFibres_coord := (IsSmoothAlongFibres.of_contDiff (U := univ) hA').comp
        (B₀.isSmoothAlongFibres_coord.mono fun p hp ↦ hp.1.1) hD isOpen_univ fun _ _ ↦ trivial
      mem_domain := fun z hz ↦ by
        have h := B₀.coord_chart _ (hmemA z hz)
        refine ⟨⟨B₀.mem_domain _ (hmemA z hz), ?_⟩, hz.2⟩
        show A' (B₀.coord (B₀.chart (A z.1, z.2), z.2)) ∈ ball (0 : ℝ × ℝ) δ
        rw [h, hAA]
        exact hz.1
      mem_total := fun z hz ↦ B₀.mem_total _ (hmemA z hz)
      coord_chart := fun z hz ↦ by
        show A' (B₀.coord (B₀.chart (A z.1, z.2), z.2)) = z.1
        rw [B₀.coord_chart (A z.1, z.2) (hmemA z hz), hAA]
      chart_coord := fun p hp hpx ↦ by
        refine ⟨hp.1.2, hp.2, ?_⟩
        show B₀.chart (A (A' (B₀.coord p)), p.2) = p.1
        rw [hA'A]
        exact (B₀.chart_coord p hp.1.1 hpx).2.2
      domain_subset := fun p hp ↦ B₀.domain_subset hp.1.1
      fibreDeriv_chart := fun z hz ↦ by
        have hd : HasFDerivAt A ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (t • ContinuousLinearMap.snd ℝ ℝ ℝ)) z.1 := by
          refine ((hasFDerivAt_fst.const_add c.1).prodMk
            ((hasFDerivAt_snd.const_mul t).const_add c.2)).congr_fderiv ?_
          ext <;> simp
        have h := (B₀.isSmoothAlongFibres_chart.hasFDerivAt (hmemA z hz)).comp z.1 hd
        show fderiv ℝ (fun e ↦ B₀.chart (A e, z.2)) z.1 (1, 0) = _
        rw [show fderiv ℝ (fun e ↦ B₀.chart (A e, z.2)) z.1 = _ from h.fderiv,
          ← B₀.fibreDeriv_chart (A z.1, z.2) (hmemA z hz)]
        simp
      sign := σ
      sign_eq := hσ
      curved := fun z hz ↦ (hmemO z (hsq hz)).2.1
      label_ne_zero := fun e z hz ↦ (hmemO z (hsq hz)).2.2 e
      edges := fun X hX p hp ↦ by
        simpa [A, sub_eq_add_neg] using
          hedges X (abs_lt.2 ⟨by linarith [hX.1], by linarith [hX.2]⟩) p (hKP hp) }
  refine ⟨B, hPB, ⟨⟨⟨⟨hqD, ?_⟩, hqP'⟩, ?_⟩, hqK'⟩⟩
  · show A' c ∈ ball (0 : ℝ × ℝ) δ
    simp [A', hδ]
  · show A' c ∈ ball (0 : ℝ × ℝ) (δ / 2)
    simp [A', hδ]

/-- The critical points near which all critical points are framed and finitely many sheet boxes
over parameters without zero coordinate cover the critical set, when the family is valid along
orbits, its members over the boundary are framed, and the critical points where the Hessian
vanishes on the second vector are framed. -/
theorem exists_sheetCover (hN : IsChartBound x.family N) (hf : IsValidExtensionOver x W f univ)
    (hbd : ∀ s : Canon.TopologicalSimplex b.len, (∃ j, s j = 0) →
      HasCriticalPointsIn CriticalData.IsFramed (Generic.atParam x s))
    (hzero : HasCriticalPointsIn (fun J ↦ J.hessVV = 0 → J.IsFramed) x) :
    ∃ S : Set (Coords N × Canon.TopologicalSimplex b.len), IsCompact S ∧
      (∀ q ∈ criticalSet x N, q ∈ S → ∀ h : inclPoint N q ∈ x.family.total,
        IsCriticalIn CriticalData.IsFramed x ⟨inclPoint N q, h⟩) ∧
      ∃ (n : ℕ) (B : Fin n → SheetBox x W f), (∀ i, ∀ p ∈ (B i).params, ∀ j, p j ≠ 0) ∧
        criticalSet x N ⊆ interior S ∪ ⋃ i, (B i).core := by
  classical
  let G : Set (Coords N × Canon.TopologicalSimplex b.len) :=
    {q | ∀ᶠ p in 𝓝 q, ∀ hp : inclPoint N p ∈ x.family.total,
      IsCriticalIn CriticalData.IsFramed x ⟨inclPoint N p, hp⟩}
  have hin : ∀ q (hq : q ∈ criticalSet x N), q ∉ G →
      ¬ IsCriticalIn CriticalData.IsFramed x ⟨inclPoint N q, hq.1⟩ :=
    fun q hq hqG h ↦ hqG (eventually_forall_isCriticalIn isOpenCondition_isFramed hq.1 h)
  have hsheet : ∀ q ∈ criticalSet x N \ G,
      ∃ B : SheetBox x W f, (∀ p ∈ B.params, ∀ j, p j ≠ 0) ∧ q ∈ B.core := by
    rintro q ⟨hq, hqG⟩
    let U : Set (Canon.TopologicalSimplex b.len) := {p | ∀ j, p j ≠ 0}
    have hU : IsOpen U := by
      rw [show U = {p | ∃ j, p j = 0}ᶜ by ext; simp [U]]
      exact isClosed_setOf_exists_eq_zero.isOpen_compl
    have hqU : q.2 ∈ U := fun j hj ↦
      hin q hq hqG (isCriticalIn_of_atParam (hbd q.2 ⟨j, hj⟩))
    obtain ⟨B₀, hBU, hB₀⟩ := exists_orbitBox hN hf.1 hq.1 (hf.2.1 hq) hU hqU
    have h₂ : orbitSecond f q ≠ 0 := fun h₀ ↦ by
      refine hin q hq hqG fun c hc hcrit ↦ hzero ⟨_, hq.1⟩ c hc hcrit ?_
      rw [hf.1.hessVV_eq hN (hf.2.1 hq) hq.1 hq.2 hc _]
      exact h₀
    have hlab : orbitSecond f q < 0 → ∀ h : inclPoint N q ∈ x.family.total,
        (value x ⟨_, h⟩).2.2 ≠ 0 := fun hneg h ↦ by
      rcases hf.2.2 q hq trivial h with h' | h' | ⟨-, h'⟩ | h'
      · exact absurd rfl h'
      · exact absurd hneg h'.not_gt
      · exact h'
      · exact left_ne_zero_of_mul h'.ne'
    obtain ⟨B, hB, hqB⟩ := B₀.exists_sheetBox hf.1 hq hB₀ h₂ hlab
    exact ⟨B, fun p hp ↦ hBU (hB hp), hqB⟩
  choose B hBU hB using fun q : ↥(criticalSet x N \ G) ↦ hsheet q q.2
  obtain ⟨t, ht⟩ := ((isCompact_criticalSet hN).diff
    isOpen_setOfPred_eventually_nhds).elim_finite_subcover (fun q ↦ (B q).core)
      (fun q ↦ (B q).isOpen_core) fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, hB ⟨q, hq⟩⟩
  have hsub : criticalSet x N \ ⋃ i : Fin t.card, (B (t.equivFin.symm i)).core ⊆ G :=
    fun q hq ↦ by_contra fun hg ↦ hq.2 (by
      obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht ⟨hq.1, hg⟩)
      exact mem_iUnion.2 ⟨t.equivFin ⟨p, hp⟩, by simpa using hqp⟩)
  obtain ⟨S, hS, hKS, hSG⟩ := exists_compact_between ((isCompact_criticalSet hN).diff
    (isOpen_iUnion fun i ↦ (B (t.equivFin.symm i)).isOpen_core))
      isOpen_setOfPred_eventually_nhds hsub
  refine ⟨S, hS, fun q _ hqS h ↦ (show ∀ᶠ r in 𝓝 q, _ from hSG hqS).self_of_nhds h, t.card,
    fun i ↦ B (t.equivFin.symm i), fun i ↦ hBU _, fun q hq ↦ ?_⟩
  by_cases h : q ∈ ⋃ i : Fin t.card, (B (t.equivFin.symm i)).core
  exacts [.inr h, .inl (hKS ⟨hq, h⟩)]

end CobordismLow.DimensionTwo.Framed
