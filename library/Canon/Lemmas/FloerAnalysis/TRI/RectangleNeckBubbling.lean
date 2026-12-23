/-
The limit of plumbed rectangles of growing height without small squares.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.NeckWindows
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Bubbling
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartLimit
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckSubsequence

/-!
# Bubbling of rectangles with growing neck

Plumbed rectangles of bounded energy and of heights tending to infinity whose small squares do not
carry uniformly little energy have a subsequence that converges, in the coordinates of each of the
middle vertices and off points of concentration, to a triangle, and in windows at the four
vertices and in the neck to discs, some of which join the corners and carry the turns of given
maps to the circle; at one of these limits there is a point of concentration.

## Main definitions

* `FloerAnalysis.MultiAnalyticData.NeckBreaking`: windows in a neck with a chain of discs.

## Main results

* `FloerAnalysis.MultiAnalyticData.isTamedAt_comp_diskShift`: taming in moved charts.
* `FloerAnalysis.MultiAnalyticData.exists_neck_solutions`: the equations of the two triangles.
* `FloerAnalysis.MultiAnalyticData.exists_concentration_of_not_small_neck`: the centres.
* `FloerAnalysis.MultiAnalyticData.exists_rectangle_neck_bubbling`: the limit.
-/

open Bundle Complex Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis

/-- Maps that agree on the closed strip carry the same on squares. -/
theorem squareIntegral_congr {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : ℝ × ℝ → W} (h : EqOn f g (Icc (0 : ℝ) 1 ×ˢ univ)) (z : ℝ × ℝ) (r : ℝ) :
    squareIntegral f z r = squareIntegral g z r := by
  refine setLIntegral_congr_fun ((measurableSet_Ioo.prod MeasurableSet.univ).inter
    measurableSet_closedBall) fun w hw => ?_
  rw [Filter.EventuallyEq.fderiv_eq]
  exact eventually_of_mem (Icc_prod_univ_mem_nhds hw.1) h

/-- The times before the exact chart at a middle vertex are at most those before `-log 2 / π`. -/
theorem vertexTimes_subset_endDomain {h : ℝ} (hh : 0 < h) :
    vertexTimes h 0 ⊆ endDomain (Real.log 2 / π) := fun p hp => by
  have hp' : |(0 : ℝ)| + 2 / (1 - Real.exp (-(π * h))) < Real.exp (-(π * p.2)) := hp
  have h1 : Real.exp (-(π * h)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have h2 : (2 : ℝ) ≤ 2 / (1 - Real.exp (-(π * h))) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [Real.exp_pos (-(π * h))]
  have h3 : Real.log 2 < -(π * p.2) := by
    rw [abs_zero, zero_add] at hp'
    exact (Real.log_lt_iff_lt_exp two_pos).2 (lt_of_le_of_lt h2 hp')
  show p.2 < -(Real.log 2 / π)
  rw [← neg_div, lt_div_iff₀ Real.pi_pos]
  linarith

namespace MultiAnalyticData

open FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- Windows in a neck with limit discs, some of which form a chain from `x₀` to `x₁` along which
the maps `k` to the circle turn as along the neck. -/
structure NeckBreaking (Q : Set D.Surface) {κ : Type*}
    (k : κ → C(SymmetricProductSpace D.Surface D.d, Circle)) {W : Type*} [NormedAddCommGroup W]
    (e : SymmetricProductSpace D.Surface D.d → W) {a b : Fin N}
    (P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) (H : ℕ → ℝ)
    (u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
    (x₀ x₁ : D.Generator a b) where
  /-- The number of windows. -/
  size : ℕ
  /-- Their times. -/
  time : ℕ → Fin size → ℝ
  /-- Their points of concentration. -/
  points : Fin size → Set (ℝ × ℝ)
  /-- The sources of the limit discs. -/
  source : Fin size → SymmetricProductSpace D.Surface D.d
  /-- Their targets. -/
  target : Fin size → SymmetricProductSpace D.Surface D.d
  /-- The limit discs. -/
  disc : Fin size → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
  /-- The length of the chain. -/
  length : ℕ
  /-- The places of the discs of the chain. -/
  place : Fin length → Fin size
  /-- The generators of the chain. -/
  corner : Fin (length + 1) → D.Generator a b
  /-- They are windows. -/
  windows : Δ.IsEndWindows Q e a b 1 1 u time points source target disc
  /-- They stay away from the far end of the neck. -/
  before : ∀ i, Tendsto (fun n => H n - time n i) atTop atTop
  /-- The discs form a chain. -/
  chain : D.IsDiscChain P x₀ x₁ source target disc place corner
  /-- The maps `k` turn along the neck as along the chain. -/
  turns : Bubble.HasNeckTurns k H u x₀.1 (disc ∘ place)

variable {Δ} in
/-- The windows in the neck of a subsequence. -/
def NeckBreaking.compSubseq {Q : Set D.Surface} {κ : Type*}
    {k : κ → C(SymmetricProductSpace D.Surface D.d, Circle)} {W : Type*} [NormedAddCommGroup W]
    {e : SymmetricProductSpace D.Surface D.d → W} {a b : Fin N}
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p} {H : ℕ → ℝ}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {x₀ x₁ : D.Generator a b} (L : Δ.NeckBreaking Q k e P H u x₀ x₁) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) :
    Δ.NeckBreaking Q k e P (fun n => H (χ n)) (fun n => u (χ n)) x₀ x₁ :=
  { L with
    time := fun n => L.time (χ n)
    windows := L.windows.comp_subseq hχ
    before := fun i => (L.before i).comp hχ.tendsto_atTop
    turns := L.turns.comp_tendsto hχ.tendsto_atTop }

/-- If the windows in the neck of a sequence have a point of concentration, so do those of a
subsequence. -/
theorem NeckBreaking.exists_nonempty_points {Q : Set D.Surface} {κ : Type*}
    {k : κ → C(SymmetricProductSpace D.Surface D.d, Circle)} {W : Type*} [NormedAddCommGroup W]
    {e : SymmetricProductSpace D.Surface D.d → W} {a b : Fin N}
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p} {H : ℕ → ℝ}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {x₀ x₁ : D.Generator a b} {L : Δ.NeckBreaking Q k e P H u x₀ x₁} {χ : ℕ → ℕ}
    (hχ : StrictMono χ) (hL : ∃ i, (L.points i).Nonempty) :
    ∃ i, ((L.compSubseq hχ).points i).Nonempty :=
  hL

/-- In every moved chart a rectangle of a tamed field is tamed and meets the diagonal at isolated
points. -/
theorem isTamedAt_comp_diskShift {i j k l : Fin N} {h : ℝ}
    {J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) h J (diskExtension u))
    {G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    {C : ℝ} (hC : 0 ≤ C)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, IsTamedField Δ.metric G Δ.nearDiagonal C (J z) ∧
      ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, J z x a = I • a)
    (c : ℝ) (r : Circle) (τ : ℝ) {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    IsTamedAt Δ.metric (C * C + 2)
        (Bubble.shiftTime (cornerForm (r : ℂ) (diskExtension (u.comp (diskShift c)))) τ) z ∧
      ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
        (Bubble.shiftTime (cornerForm (r : ℂ) (diskExtension (u.comp (diskShift c)))) τ
          w)).Nodup := by
  obtain ⟨-, -, -, hg⟩ := Δ.data_conditions
  set κ : ℂ → ℂ := fun w => stripShift c (discChart r (w + (τ : ℂ) * I)) with hκ
  have hre : ∀ {w : ℂ}, w.re ∈ Ioo (0 : ℝ) 1 → (w + (τ : ℂ) * I).re ∈ Ioo (0 : ℝ) 1 :=
    fun hw => by simpa using hw
  have hr : ‖(r : ℂ)‖ = 1 := Circle.norm_coe r
  have hball : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → κ w ∈ ball (0 : ℂ) 1 := fun w hw =>
    mem_ball_zero_iff.2 (norm_stripShift_lt _ (norm_discChart_lt hr (hre hw)))
  have hd : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℂ κ w := fun w hw => by
    obtain ⟨_, -, hc⟩ := exists_hasDerivAt_discChart hr (Ioo_subset_Icc_self (hre hw))
    obtain ⟨_, -, hd⟩ := exists_hasDerivAt_stripShift c
      (norm_discChart_le hr (Ioo_subset_Icc_self (hre hw)))
    exact (hd.comp (h := fun w => discChart r (w + (τ : ℂ) * I)) w
      (hc.comp_add_const w ((τ : ℂ) * I))).differentiableAt
  have hinj : InjOn κ {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} := fun w hw w' hw' e' => by
    refine add_right_cancel (injOn_discChart (norm_pos_iff.1 (hr ▸ one_pos)) (hre hw) (hre hw') ?_)
    rw [← stripShift_neg_stripShift c (norm_discChart_le hr (Ioo_subset_Icc_self (hre hw))),
      ← stripShift_neg_stripShift c (norm_discChart_le hr (Ioo_subset_Icc_self (hre hw')))]
    exact congrArg _ e'
  have hev := (isOpen_Ioo.prod isOpen_univ).mem_nhds hz
  have heq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      Bubble.shiftTime (cornerForm (r : ℂ) (diskExtension (u.comp (diskShift c)))) τ p =
        diskExtension u (κ (p.1 + p.2 * I)) := fun p hp => by
    rw [Bubble.shiftTime, cornerForm_comp_diskShift c r u (p := (p.1, p.2 + τ))
      ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩, hκ]
    push_cast
    ring_nf
  have hz' := hball _ (show ((z.1 : ℂ) + z.2 * I).re ∈ Ioo (0 : ℝ) 1 by simpa using hz.1)
  have h₁ : IsTamedAt Δ.metric (C * C + 2)
      (fun p : ℝ × ℝ => diskExtension u (κ (p.1 + p.2 * I))) z :=
    isTamedAt_of_equation (fun p hp x y hxy =>
      (hJ _ hz').1.sum_sq_le_taming hC hg (hJ _ hz').2 hp hxy)
      (eq_apply_of_add_apply_eq_zero _ (hu.sq _ hz' _)
        (mfderiv_comp_chart_equation hu.sq (hu.smooth.mono fun y hy =>
          ⟨ball_subset_closedBall hy, disjoint_left.1 (disjoint_ball_rectangleCorners _) hy⟩)
          hu.holomorphic hz' (hd _ (by simpa using hz.1))))
  refine ⟨h₁.congr_of_eventuallyEq (eventually_of_mem hev heq), ?_⟩
  filter_upwards [Δ.eventually_nodup_rectangle hu (fun y hy => (hJ y hy).2) hball hd hinj hz,
    nhdsWithin_le_nhds hev] with w hw hwΩ
  rwa [heq w hwΩ]

variable {i j l o : Fin N}
  {P : Fin 4 → D.PathOn} {Pm : D.PathOn} {T : ℝ}
  {F₁ F₂ : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- The equations of the two triangles in a plumbed rectangle of height `h`: in the charts at the
first middle vertex before `h - T'`, at the second after `T' - h`, with `T' = |T| + 3`. -/
theorem exists_neck_solutions {h τ : ℝ} (hb : 2 * (|T| + 3) + 4 ≤ h) (hτ₀ : 11 / 50 ≤ τ)
    (hτ : 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ))
    {J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h J (diskExtension u))
    (hagree₁ : ∀ z ∈ ball (0 : ℂ) 1, (stripInv z).im < h - T → J (stripShift 0 z) = F₁ z)
    (hagree₂ : ∀ z ∈ ball (0 : ℂ) 1, T - h < (stripInv z).im → J (stripShift h z) = F₂ z) :
    (IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
        (fun p => F₁ (discChart 1 (p.1 + p.2 * I))) (upperDomain ∩ {p | p.2 < h - (|T| + 3)})
        (cornerForm 1 (diskExtension u)) ∧
      IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
        (fun p => F₁ (discChart 1 (p.1 + p.2 * I))) (lowerDomain ∩ {p | p.2 < h - (|T| + 3)})
        (cornerForm 1 (diskExtension u)) ∧
      IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j))
        (fun p => F₁ (discChart (-I) (p.1 + p.2 * I))) (cornerDomain ∩ endDomain τ)
        (cornerForm (-I) (diskExtension u))) ∧
    (IsStripSolution (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i))
        (fun p => F₂ (discChart 1 (p.1 + p.2 * I))) (upperDomain ∩ {p | |T| + 3 - h < p.2})
        (cornerForm 1 (diskExtension (u.comp (diskShift h)))) ∧
      IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
        (fun p => F₂ (discChart 1 (p.1 + p.2 * I))) (lowerDomain ∩ {p | |T| + 3 - h < p.2})
        (cornerForm 1 (diskExtension (u.comp (diskShift h)))) ∧
      IsStripSolution (torus (range ∘ D.curve o)) (torus (range ∘ D.curve l))
        (fun p => F₂ (discChart (-I) (p.1 + p.2 * I))) (cornerDomain ∩ endDomain τ)
        (cornerForm (-I) (diskExtension (u.comp (diskShift h))))) := by
  have hT := le_abs_self T
  have hT₀ := abs_nonneg T
  have hIcc : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun hp => ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hlt : IsOpen {p : ℝ × ℝ | p.2 < h - (|T| + 3)} :=
    isOpen_lt continuous_snd continuous_const
  have hgt : IsOpen {p : ℝ × ℝ | |T| + 3 - h < p.2} := isOpen_lt continuous_const continuous_snd
  have hcoe : (circleNegI : ℂ) = -I := by simp [circleNegI]
  have hone : cornerForm 1 (diskExtension u) = fun p : ℝ × ℝ =>
      diskExtension u (discChart 1 (p.1 + p.2 * I)) := rfl
  have hτ' : |(0 : ℝ)| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ) := by
    rwa [abs_zero, zero_add]
  -- the charts of the strip
  have first : ∀ {D' : Set (ℝ × ℝ)} {T₀ : Set (SymmetricProductSpace D.Surface D.d)},
      IsOpen D' → (∀ p ∈ D', p.2 < h - (|T| + 3)) →
      (∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D' →
        t + 0 ≠ 0 ∧ t + 0 ≠ h ∧ diskExtension u (stripMap (((t + 0 : ℝ) : ℂ) * I)) ∈ T₀) →
      IsStripSolution T₀ (torus (range ∘ D.curve i))
        (fun p => F₁ (discChart 1 (p.1 + p.2 * I))) D' (cornerForm 1 (diskExtension u)) :=
    fun hD' hsub hleft => ((hu.isStripSolution_shift 0 hD' hleft).congr_structure fun p hp => by
      have hb' := hsub p hp.1
      exact (hagree₁ _ (by simpa using discChart_mem_ball 1 hp.2)
        (by rw [im_stripInv_discChart_one (hIcc hp.2)]; linarith)).symm).congr_strip
        fun p hp => by simp [hone, stripShift_zero]
  have second : ∀ {D' : Set (ℝ × ℝ)} {T₀ : Set (SymmetricProductSpace D.Surface D.d)},
      IsOpen D' → (∀ p ∈ D', |T| + 3 - h < p.2) →
      (∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D' →
        t + h ≠ 0 ∧ t + h ≠ h ∧ diskExtension u (stripMap (((t + h : ℝ) : ℂ) * I)) ∈ T₀) →
      IsStripSolution T₀ (torus (range ∘ D.curve i))
        (fun p => F₂ (discChart 1 (p.1 + p.2 * I))) D'
        (cornerForm 1 (diskExtension (u.comp (diskShift h)))) :=
    fun hD' hsub hleft => ((hu.isStripSolution_shift h hD' hleft).congr_structure fun p hp => by
      have hb' := hsub p hp.1
      exact (hagree₂ _ (by simpa using discChart_mem_ball 1 hp.2)
        (by rw [im_stripInv_discChart_one (hIcc hp.2)]; linarith)).symm).congr_strip
        fun p hp => by simpa using cornerForm_comp_diskShift h 1 u hp.2
  -- the charts at the middle vertices
  have hedge : ∀ t : ℝ, ((0 : ℝ), t) ∈ upperDomain → 0 < t := fun t ht =>
    ht.resolve_left (lt_irrefl _)
  have hedge' : ∀ t : ℝ, ((0 : ℝ), t) ∈ lowerDomain → t < 0 := fun t ht =>
    ht.resolve_left (lt_irrefl _)
  have hbd : ∀ {p : ℝ × ℝ}, p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → p.2 < -τ →
      |(stripInv (discChart (-I) (p.1 + p.2 * I))).im| < 1 := fun hp ht =>
    abs_im_stripInv_negI_mul_stripMap_lt (re_coord_mem hp) (by rw [im_coord]; linarith)
  refine ⟨⟨first (isOpen_upperDomain.inter hlt) (fun p hp => hp.2) fun t ht =>
      (hu.left_edges t).1.2 (hedge t ht.1) (by linarith [show t < h - (|T| + 3) from ht.2]),
    first (isOpen_lowerDomain.inter hlt) (fun p hp => hp.2) fun t ht =>
      (hu.left_edges t).1.1 (hedge' t ht.1), ?_⟩,
    second (isOpen_upperDomain.inter hgt) (fun p hp => hp.2) fun t ht =>
      (hu.left_edges t).2.1 (hedge t ht.1),
    second (isOpen_lowerDomain.inter hgt) (fun p hp => hp.2) fun t ht =>
      (hu.left_edges t).2.2 (by linarith [show |T| + 3 - h < t from ht.2]) (hedge' t ht.1), ?_⟩
  · refine (((hu.isStripSolution_vertex_first (by linarith) hτ').mono
      (isOpen_cornerDomain.inter (isOpen_lt continuous_snd continuous_const))
      inter_subset_right).congr_structure fun p hp => ?_).congr_strip fun p hp => ?_
    · obtain ⟨hp, hpS⟩ := hp
      rw [vertexChart_zero, ← hcoe]
      refine (hagree₁ _ (by simpa [hcoe] using discChart_mem_ball circleNegI hpS) ?_).symm
      rw [hcoe]
      linarith [(abs_lt.1 (hbd (hIcc hpS) hp.2)).2]
    · simp [cornerForm, vertexForm_zero, stripShift_zero]
  · refine (((hu.isStripSolution_vertex_second (by linarith) hτ').mono
      (isOpen_cornerDomain.inter (isOpen_lt continuous_snd continuous_const))
      inter_subset_right).congr_structure fun p hp => ?_).congr_strip fun p hp => ?_
    · obtain ⟨hp, hpS⟩ := hp
      rw [vertexChart_zero, ← hcoe]
      refine (hagree₂ _ (by simpa [hcoe] using discChart_mem_ball circleNegI hpS) ?_).symm
      rw [hcoe]
      linarith [(abs_lt.1 (hbd (hIcc hpS) hp.2)).1]
    · rw [vertexForm_zero, ← hcoe]
      exact cornerForm_comp_diskShift h circleNegI u hp.2

/-- **Centres.**  Rectangles without small squares have a subsequence with a fixed amount of
energy in shrinking squares about points at a distance from the boundary of one of the three
charts. -/
theorem exists_concentration_of_not_small_neck {h : ℕ → ℝ}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} {A : ℝ}
    (hA₁ : ∀ n, dirichletIntegral (e ∘ cornerForm 1 (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    (hA₂ : ∀ n,
      dirichletIntegral (e ∘ cornerForm (-I) (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    (hA₃ : ∀ n, dirichletIntegral
      (e ∘ cornerForm (-I) (diskExtension ((u n).comp (diskShift (h n))))) univ ≤ ENNReal.ofReal A)
    (hnot : ¬ HasSmallRectangleSquares e h (fun _ => 0) u) :
    ∃ η > (0 : ℝ), ∃ d > (0 : ℝ), ∃ (σ : ℕ → ℕ) (z : ℕ → ℝ × ℝ) (ρ : ℕ → ℝ), StrictMono σ ∧
      Tendsto ρ atTop (𝓝 0) ∧ (∀ n, z n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      ((∀ n, closedBall (z n) d ⊆ rectangleTimes (h (σ n)) ∧ ENNReal.ofReal η <
          squareIntegral (e ∘ cornerForm 1 (diskExtension (u (σ n)))) (z n) (ρ n)) ∨
        (∀ n, closedBall (z n) d ⊆ vertexTimes (h (σ n)) 0 ∧ ENNReal.ofReal η <
          squareIntegral (e ∘ cornerForm (-I) (diskExtension (u (σ n)))) (z n) (ρ n)) ∨
        ∀ n, closedBall (z n) d ⊆ vertexTimes (h (σ n)) 0 ∧ ENNReal.ofReal η < squareIntegral
          (e ∘ cornerForm (-I) (diskExtension ((u (σ n)).comp (diskShift (h (σ n))))))
          (z n) (ρ n)) := by
  have key : ∀ {Dn : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
      (∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A) → ¬ HasSmallSquares e Dn v →
      ∃ η > (0 : ℝ), ∃ d > (0 : ℝ), ∃ (σ : ℕ → ℕ) (z : ℕ → ℝ × ℝ) (ρ : ℕ → ℝ), StrictMono σ ∧
        Tendsto ρ atTop (𝓝 0) ∧ (∀ n, z n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
        ∀ n, closedBall (z n) d ⊆ Dn (σ n) ∧
          ENNReal.ofReal η < squareIntegral (e ∘ v (σ n)) (z n) (ρ n) := fun hAv hns => by
    obtain ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz⟩ :=
      exists_concentration_of_not_small (f := fun n => e ∘ _) hAv hns
    exact ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, fun n => (hz n).1, fun n => (hz n).2⟩
  have hcoe : (circleNegI : ℂ) = -I := by simp [circleNegI]
  by_cases h1 : HasSmallSquares e (fun n => rectangleTimes (h n))
      fun n => cornerForm 1 (diskExtension (u n))
  swap
  · obtain ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, hc⟩ := key hA₁ h1
    exact ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, Or.inl hc⟩
  by_cases h2 : HasSmallSquares e (fun n => vertexTimes (h n) 0)
      fun n => cornerForm (-I) (diskExtension (u n))
  swap
  · obtain ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, hc⟩ := key hA₂ h2
    exact ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, Or.inr (Or.inl hc)⟩
  by_cases h3 : HasSmallSquares e (fun n => vertexTimes (h n) 0)
      fun n => cornerForm (-I) (diskExtension ((u n).comp (diskShift (h n))))
  swap
  · obtain ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, hc⟩ := key hA₃ h3
    exact ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, Or.inr (Or.inr hc)⟩
  refine absurd ⟨h1, h2.congr fun n p hp => ?_, h3.congr fun n p hp => ?_⟩ hnot
  · simp [cornerForm, vertexForm_zero, stripShift_zero]
  · simp only [vertexForm_zero]
    rw [← hcoe]
    exact (cornerForm_comp_diskShift (h n) circleNegI (u n) hp).symm

variable (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

set_option maxHeartbeats 800000 in
/-- **Bubbling.**  Plumbed rectangles of bounded energy with fixed vertices and heights tending to
infinity, whose small squares do not carry uniformly little, have a subsequence with two limit
triangles, windows with chains of discs at the four vertices and in the neck and a point of
concentration. -/
theorem exists_rectangle_neck_bubbling (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hil : i ≠ l)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hPm : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Pm)
    (hF₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (P 0) (P 1) Pm T F₁)
    (hF₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric Pm (P 2) (P 3) T F₂)
    {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hbig : ∀ n, 2 * |T| + 10 ≤ h n)
    {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : ∀ n z, (h n, z) ∈ rectangleDomain → J n z = rectangleFamily (h n / 2) F₁ F₂ z)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h n) (J n) (diskExtension (u n)))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)
    {κ : Type*} [Finite κ] (k : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    (hval : ∀ n m, u n (rectangleVertex (h n) m) = ![x.1, y.1, z.1, v.1] m)
    (hnot : ¬ HasSmallRectangleSquares e h (fun _ => 0) u) :
    ∃ (φ : ℕ → ℕ) (x' : D.Generator i j) (y' : D.Generator j l) (w₁ : D.Generator i l)
      (w₂ : D.Generator i l) (z' : D.Generator l o) (v' : D.Generator i o)
      (c₁ : D.TriClass x' y' w₁) (c₂ : D.TriClass w₂ z' v')
      (U₁ U₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (B₁ B₂ : Set (ℝ × ℝ))
      (L₁ : Δ.EndBreaking (range D.w) k e (P 0) 1 (-1) (fun n => u (φ n)) x x')
      (L₂ : Δ.EndBreaking (range D.w) k e (P 1) (-I) (-1) (fun n => u (φ n)) y y')
      (L₃ : Δ.EndBreaking (range D.w) k e (P 2) (-I) (-1)
        (fun n => (u (φ n)).comp (diskShift (h (φ n)))) z z')
      (L₄ : Δ.EndBreaking (range D.w) k e (P 3) 1 1
        (fun n => (u (φ n)).comp (diskShift (h (φ n)))) v' v)
      (L : Δ.NeckBreaking (range D.w) k e Pm (fun n => h (φ n)) (fun n => u (φ n)) w₁ w₂),
      StrictMono φ ∧ U₁ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₁ c₁ ∧
      U₂ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₂ c₂ ∧
      Δ.IsBubbledCore (range D.w) e (fun n => u (φ n)) U₁ B₁ ∧
      Δ.IsBubbledCore (range D.w) e (fun n => (u (φ n)).comp (diskShift (h (φ n)))) U₂ B₂ ∧
      (B₁.Nonempty ∨ B₂.Nonempty ∨ (∃ a, (L₁.points a).Nonempty) ∨
        (∃ a, (L₂.points a).Nonempty) ∨ (∃ a, (L₃.points a).Nonempty) ∨
        (∃ a, (L₄.points a).Nonempty) ∨ ∃ a, (L.points a).Nonempty) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨Ct, A', hCt, htame, hagree₁, hagree₂, hen₁, hen₂⟩ :=
    Δ.exists_neck_estimates G hP hPm hF₁ hF₂ hbig hu he hij hJ hA
  have hcoe : (circleNegI : ℂ) = -I := by simp [circleNegI]
  have hone : ((1 : Circle) : ℂ) = 1 := Circle.coe_one
  -- bounds on the Dirichlet integrals in the four charts
  have hDir : ∀ n (c : ℝ) (r : Circle),
      dirichletIntegral (e ∘ fun p : ℝ × ℝ => diskExtension (u n)
        (stripShift c (discChart r (p.1 + p.2 * I)))) univ ≤ ENNReal.ofReal A' →
      dirichletIntegral (e ∘ cornerForm (r : ℂ) (diskExtension ((u n).comp (diskShift c)))) univ ≤
        ENNReal.ofReal A' := fun n c r hle => by
    refine (le_of_eq (dirichletIntegral_congr (fun p hp => ?_) MeasurableSet.univ)).trans hle
    exact congrArg e (cornerForm_comp_diskShift c r (u n)
      ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩)
  have hA₁ : ∀ n, dirichletIntegral (e ∘ cornerForm 1 (diskExtension (u n))) univ ≤
      ENNReal.ofReal A' := fun n => by simpa [diskShift_zero] using hDir n 0 1 (hen₁ 0 n)
  have hA₂ : ∀ n, dirichletIntegral (e ∘ cornerForm (-I) (diskExtension (u n))) univ ≤
      ENNReal.ofReal A' := fun n => by
    simpa [diskShift_zero, hcoe] using hDir n 0 circleNegI (hen₂ 0 n)
  have hB₁ : ∀ n, dirichletIntegral
      (e ∘ cornerForm 1 (diskExtension ((u n).comp (diskShift (h n))))) univ ≤
      ENNReal.ofReal A' := fun n => by simpa using hDir n (h n) 1 (hen₁ (h n) n)
  have hB₂ : ∀ n, dirichletIntegral
      (e ∘ cornerForm (-I) (diskExtension ((u n).comp (diskShift (h n))))) univ ≤
      ENNReal.ofReal A' := fun n => by simpa [hcoe] using hDir n (h n) circleNegI (hen₂ (h n) n)
  obtain ⟨η, hη, d, hd, σ₀, zc, ρ, hσ₀, hρ, hzS, hcase⟩ :=
    exists_concentration_of_not_small_neck hA₁ hA₂ hB₂ hnot
  -- the centres converge in the coordinates of the two vertices
  obtain ⟨τ₁, hτ₁, htime⟩ := exists_subseq_tendsto_trichotomy fun n => (zc n).2
  obtain ⟨τ₂, hτ₂, htime'⟩ :=
    exists_subseq_tendsto_trichotomy fun n => (zc (τ₁ n)).2 - h (σ₀ (τ₁ n))
  obtain ⟨s, hs, θ, hθ, hspace⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
    fun n => (hzS (τ₁ (τ₂ n))).1
  set τ₀ : ℝ := Real.log 2 / π + d / 4 with hτ₀
  have hl2 : (11 / 50 : ℝ) ≤ Real.log 2 / π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.log_two_gt_d9, Real.pi_lt_d2]
  have hexp2 : (2 : ℝ) < Real.exp (π * τ₀) := by
    rw [← Real.log_lt_iff_lt_exp two_pos, hτ₀, mul_add, mul_div_cancel₀ _ Real.pi_ne_zero]
    nlinarith [Real.pi_pos]
  have hlim2 : Tendsto (fun r : ℝ => 2 / (1 - Real.exp (-(π * r)))) atTop (𝓝 2) := by
    have h1 : Tendsto (fun r : ℝ => Real.exp (-(π * r))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop Real.pi_pos))
    simpa [Pi.div_def] using tendsto_const_nhds.div (h1.const_sub 1) (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((hh.comp (hσ₀.comp (hτ₁.comp (hτ₂.comp hθ))).tendsto_atTop
    |>.eventually (hlim2.eventually_le_const hexp2)))
  set idx : ℕ → ℕ := fun n => τ₁ (τ₂ (θ (n + M))) with hidx
  have hidxm : StrictMono idx := (hτ₁.comp (hτ₂.comp hθ)).comp (strictMono_id.add_const M)
  set ν : ℕ → ℕ := fun n => σ₀ (idx n) with hν
  have hνm : StrictMono ν := hσ₀.comp hidxm
  have hh' : Tendsto (fun n => h (ν n)) atTop atTop := hh.comp hνm.tendsto_atTop
  set u' : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) := fun n => u (ν n)
  set g' : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun n => (u (ν n)).comp (diskShift (h (ν n))) with hg'
  set zz : ℕ → ℝ × ℝ := fun n => zc (idx n) with hzz
  set zg : ℕ → ℝ × ℝ := fun n => ((zz n).1, (zz n).2 - h (ν n)) with hzg
  have hρ' : Tendsto (fun n => ρ (idx n)) atTop (𝓝 0) := hρ.comp hidxm.tendsto_atTop
  have hT₀ := abs_nonneg T
  have hsol := fun n => exists_neck_solutions (T := T) (F₁ := F₁) (F₂ := F₂)
    (h := h (ν n)) (τ := τ₀) (by linarith [hbig (ν n)]) (by linarith) (hM _ (Nat.le_add_left M n))
    (hu (ν n)) (hagree₁ _) (hagree₂ _)
  have hC : 0 < Ct * Ct + 2 := by positivity
  have hgood : ∀ n, ∀ r : ℂ, (r = 1 ∨ r = -I) → ∀ τ : ℝ, ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (IsTamedAt Δ.metric (Ct * Ct + 2)
          (Bubble.shiftTime (cornerForm r (diskExtension (u' n))) τ) w ∧
        ∀ᶠ p in 𝓝[≠] w, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm r (diskExtension (u' n))) τ p)).Nodup) ∧
      (IsTamedAt Δ.metric (Ct * Ct + 2)
          (Bubble.shiftTime (cornerForm r (diskExtension (g' n))) τ) w ∧
        ∀ᶠ p in 𝓝[≠] w, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm r (diskExtension (g' n))) τ p)).Nodup) := by
    intro n r hr τ w hw
    obtain ⟨r', rfl⟩ : ∃ r' : Circle, (r' : ℂ) = r := by
      rcases hr with rfl | rfl
      exacts [⟨1, hone⟩, ⟨circleNegI, hcoe⟩]
    have h0 : (u (ν n)).comp (diskShift 0) = u' n := by simp [u', diskShift_zero]
    exact ⟨h0 ▸ Δ.isTamedAt_comp_diskShift (hu (ν n)) hCt (htame (ν n)) 0 r' τ hw,
      Δ.isTamedAt_comp_diskShift (hu (ν n)) hCt (htame (ν n)) (h (ν n)) r' τ hw⟩
  -- the two cores
  set c : ℝ := Real.log 2 / π + d / 2 with hc
  have hc0 : 0 < c := by linarith
  obtain ⟨ε, hε, hεd, hε1, hεc⟩ := exists_regions_of_core c (half_pos hd)
  have hexh₂ : ∀ w ∈ S, w.2 < -c → ∃ r > 0, ∀ᶠ _n : ℕ in atTop,
      closedBall w r ⊆ endDomain τ₀ := fun w _ hw =>
    ⟨d / 8, by linarith, Eventually.of_forall fun _ q hq => by
      show q.2 < -τ₀
      linarith [(abs_le.1 ((le_max_right (dist q.1 w.1) (dist q.2 w.2)).trans hq)).2]⟩
  have hball : ∀ {a b : ℝ × ℝ}, b ∈ closedBall a 1 → |b.2 - a.2| ≤ 1 := fun hb =>
    (le_max_right _ _).trans (mem_closedBall.1 hb)
  have hexh₁ : ∀ {χ : ℕ → ℕ}, StrictMono χ → ∀ w ∈ S, ∃ r > 0, ∀ᶠ n in atTop,
      closedBall w r ⊆ {p : ℝ × ℝ | p.2 < h (ν (χ n)) - (|T| + 3)} ∩
        {p | |T| + 3 - h (ν (χ n)) < p.2} := fun {χ} hχ w _ =>
    ⟨1, one_pos, ((hh'.comp hχ.tendsto_atTop).eventually_ge_atTop (|T| + |w.2| + 6)).mono
      fun n hn q hq => by
        simp only [Function.comp_apply] at hn
        have := abs_le.1 (hball hq)
        exact ⟨show q.2 < h (ν (χ n)) - (|T| + 3) by linarith [le_abs_self w.2],
          show |T| + 3 - h (ν (χ n)) < q.2 by linarith [neg_abs_le w.2]⟩⟩
  obtain ⟨φa, x', y', w₁, c₁, U₁, q₁, Ba, Bb, Bc, hφa, hU₁, hPa, hPb, hPc, hcore₁⟩ :=
    Δ.exists_bubbled_core hij hjl hil hF₁ he (u := u') (fun n => (hsol n).1)
      (fun w hw _ => (hexh₁ strictMono_id w hw).imp fun _ hr =>
        ⟨hr.1, hr.2.mono fun _ hn => hn.trans inter_subset_left⟩)
      hexh₂ (fun n => hA₁ (ν n)) (fun n => hA₂ (ν n)) hC
      (fun n r hr τ w hw => (hgood n r hr τ w hw).1) hc0 hε hε1 hεc
  obtain ⟨φb, w₂, z', v', c₂, U₂, q₂, Bd, Be, Bf, hφb, hU₂, hQa, hQb, hQc, hcore₂⟩ :=
    Δ.exists_bubbled_core hil hlo hio hF₂ he (u := fun n => g' (φa n))
      (fun n => (hsol (φa n)).2)
      (fun w hw _ => (hexh₁ hφa w hw).imp fun _ hr =>
        ⟨hr.1, hr.2.mono fun _ hn => hn.trans inter_subset_right⟩)
      hexh₂ (fun n => hB₁ (ν (φa n))) (fun n => hB₂ (ν (φa n))) hC
      (fun n r hr τ w hw => (hgood (φa n) r hr τ w hw).2) hc0 hε hε1 hεc
  set φ₀ : ℕ → ℕ := fun n => φa (φb n) with hφ₀
  have hφ₀m : StrictMono φ₀ := hφa.comp hφb
  -- how far out the ends begin
  obtain ⟨M₁, hM₁⟩ := exists_forall_abs_snd_lt ((hPa.finite.union (hPb.finite.union
    hPc.finite)).union (hQa.finite.union (hQb.finite.union hQc.finite)))
  set R : ℝ := |T| + |M₁| + c + 6 with hR
  obtain ⟨hTR, hMR, hcR, hR6⟩ : |T| + 4 < R ∧ M₁ < R ∧ c + 1 < R ∧ 5 < R := by
    have := le_abs_self M₁
    have := abs_nonneg M₁
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hT₁ := le_abs_self T
  have hfar : ∀ {p : ℝ × ℝ}, ε < |p.2| → ε < dist p 0 := fun hp =>
    lt_of_lt_of_le hp (le_trans (by simp) (le_max_right _ _))
  have hup : ∀ {p : ℝ × ℝ}, R < 1 * p.2 →
      p ∈ upperDomain ∩ {p : ℝ × ℝ | ε < dist p 0} ∧ M₁ < |p.2| := fun {p} hp => by
    rw [one_mul] at hp
    have h' : |p.2| = p.2 := abs_of_pos (by linarith)
    exact ⟨⟨Or.inr (show 0 < p.2 by linarith), hfar (by linarith)⟩, by linarith⟩
  have hdown : ∀ {p : ℝ × ℝ}, R < -1 * p.2 →
      p ∈ lowerDomain ∩ {p : ℝ × ℝ | ε < dist p 0} ∧ p.2 < -c ∧ M₁ < |p.2| := fun {p} hp => by
    have h' : |p.2| = -p.2 := abs_of_neg (by linarith)
    exact ⟨⟨Or.inr (show p.2 < 0 by linarith), hfar (by linarith)⟩, by linarith, by linarith⟩
  have hnotB : ∀ {p : ℝ × ℝ}, M₁ < |p.2| →
      p ∉ (Ba ∪ (Bb ∪ Bc)) ∪ (Bd ∪ (Be ∪ Bf)) := fun hp hB => (hM₁ _ hB).not_gt hp
  have hvert : ∀ (a b : closedBall (0 : ℂ) 1) {r : ℂ} {σ : ℝ}, (a : ℂ) = r * (σ * I) →
      (b : ℂ) = r * (σ * I) → a = b := fun a b r σ ha hb => Subtype.ext (ha.trans hb.symm)
  have hW₁ := hU₁.choose
  have hW₂ := hU₂.choose
  have hI2 : (-I : ℂ) * (((-1 : ℝ) : ℂ) * I) = -1 := by
    push_cast
    linear_combination I_mul_I
  -- the windows at the four vertices
  obtain ⟨φ₁, L₁, hφ₁, hne₁⟩ := Δ.exists_endBreaking hij (hP 0) (he i j hij) k norm_one
    (Or.inr rfl) (R := R) (O := endDomain 0) (u := u')
    (fun w _ hw p hp => show p.2 < -0 by linarith [(abs_le.1 (hball hp)).2])
    (S := fun _ p => F₁ (discChart 1 (p.1 + p.2 * I)))
    (fun n => (hsol n).1.2.1.mono (isOpen_lt continuous_snd continuous_const) fun p hp =>
      ⟨Or.inr (show p.2 < 0 by linarith [show p.2 < -0 from hp]),
        show p.2 < h (ν n) - (|T| + 3) by linarith [hbig (ν n), show p.2 < -0 from hp]⟩)
    (fun _ w hw hwR => (Δ.eq_path_of_mem_ends hF₁ hw).1 (by linarith) (by linarith))
    hC (fun n τ w hw => (hgood n 1 (Or.inl rfl) τ w hw).1) (fun n => hA₁ (ν n)) hφ₀m
    (hPa.comp_subseq hφb le_rfl)
    (fun p hp => ⟨⟨(hdown hp.1).1, hp.2⟩, fun hB =>
      hnotB (hdown hp.1).2.2 (Or.inl (Or.inl hB))⟩)
    (x := x) (x' := x') (x₀ := x) (x₁ := x')
    (fun n a ha => by
      rw [hvert a (rectangleVertex (h (ν n)) 0) ha (by simp [rectangleVertex, endVertex])]
      exact hval _ 0)
    (fun a ha => hW₁.1 a (by rw [ha]; push_cast; ring))
    (Or.inr ⟨rfl, rfl, rfl⟩) zz hρ' hη
  have hφ₁' : StrictMono fun n => φ₀ (φ₁ n) := hφ₀m.comp hφ₁
  obtain ⟨φ₂, L₂, hφ₂, hne₂⟩ := Δ.exists_endBreaking hjl (hP 1) (he j l hjl) k
    (show ‖(-I : ℂ)‖ = 1 by simp) (Or.inr rfl) (R := R) (O := endDomain τ₀) (u := u')
    (fun w _ hw p hp => show p.2 < -τ₀ by linarith [(abs_le.1 (hball hp)).2])
    (S := fun _ p => F₁ (discChart (-I) (p.1 + p.2 * I)))
    (fun n => (hsol n).1.2.2.mono (isOpen_lt continuous_snd continuous_const) fun p hp =>
      ⟨show p.2 < 0 by linarith [show p.2 < -τ₀ from hp], hp⟩)
    (fun _ w hw hwR => (Δ.eq_path_of_mem_ends hF₁ hw).2.1 (by linarith) (by linarith))
    hC (fun n τ w hw => (hgood n (-I) (Or.inr rfl) τ w hw).1) (fun n => hA₂ (ν n)) hφ₁'
    (hPb.comp_subseq (hφb.comp hφ₁) le_rfl)
    (fun p hp => ⟨⟨(hdown hp.1).2.1, hp.2⟩, fun hB =>
      hnotB (hdown hp.1).2.2 (Or.inl (Or.inr (Or.inl hB)))⟩)
    (x := y) (x' := y') (x₀ := y) (x₁ := y')
    (fun n a ha => by
      rw [show a = rectangleVertex (h (ν n)) 1 from Subtype.ext (by
        rw [ha, hI2, show rectangleVertex (h (ν n)) 1 = heightPoint 0 from rfl,
          heightPoint_zero (hσ := Or.inr rfl)]
        simp [endVertex, circleNegI])]
      exact hval _ 1)
    (fun a ha => hW₁.2.1 a (by rw [ha, hI2]))
    (Or.inr ⟨rfl, rfl, rfl⟩) zz hρ' hη
  have hφ₂' : StrictMono fun n => φ₀ (φ₁ (φ₂ n)) := hφ₁'.comp hφ₂
  obtain ⟨φ₃, L₃, hφ₃, hne₃⟩ := Δ.exists_endBreaking hlo (hP 2) (he l o hlo) k
    (show ‖(-I : ℂ)‖ = 1 by simp) (Or.inr rfl) (R := R) (O := endDomain τ₀) (u := g')
    (fun w _ hw p hp => show p.2 < -τ₀ by linarith [(abs_le.1 (hball hp)).2])
    (S := fun _ p => F₂ (discChart (-I) (p.1 + p.2 * I)))
    (fun n => (hsol n).2.2.2.mono (isOpen_lt continuous_snd continuous_const) fun p hp =>
      ⟨show p.2 < 0 by linarith [show p.2 < -τ₀ from hp], hp⟩)
    (fun _ w hw hwR => (Δ.eq_path_of_mem_ends hF₂ hw).2.1 (by linarith) (by linarith))
    hC (fun n τ w hw => (hgood n (-I) (Or.inr rfl) τ w hw).2) (fun n => hB₂ (ν n)) hφ₂'
    (hQb.comp_subseq (hφ₁.comp hφ₂) le_rfl)
    (fun p hp => ⟨⟨(hdown hp.1).2.1, hp.2⟩, fun hB =>
      hnotB (hdown hp.1).2.2 (Or.inr (Or.inr (Or.inl hB)))⟩)
    (x := z) (x' := z') (x₀ := z) (x₁ := z')
    (fun n a ha => by
      rw [ContinuousMap.comp_apply, show a = endVertex circleNegI (-1) (Or.inr rfl) from
        Subtype.ext (by rw [ha, hI2]; simp [endVertex, circleNegI]),
        (diskShift_endVertex _).2.2]
      exact hval (ν n) 2)
    (fun a ha => hW₂.2.1 a (by rw [ha, hI2]))
    (Or.inr ⟨rfl, rfl, rfl⟩) zz hρ' hη
  have hφ₃' : StrictMono fun n => φ₀ (φ₁ (φ₂ (φ₃ n))) := hφ₂'.comp hφ₃
  obtain ⟨φ₄, L₄, hφ₄, hne₄⟩ := Δ.exists_endBreaking hio (hP 3) (he i o hio) k norm_one
    (Or.inl rfl) (R := R) (O := {p : ℝ × ℝ | 0 < p.2}) (u := g')
    (fun w _ hw p hp => show 0 < p.2 by linarith [(abs_le.1 (hball hp)).1])
    (S := fun _ p => F₂ (discChart 1 (p.1 + p.2 * I)))
    (fun n => (hsol n).2.1.mono (isOpen_lt continuous_const continuous_snd) fun p hp =>
      ⟨Or.inr hp, show |T| + 3 - h (ν n) < p.2 by linarith [hbig (ν n), show 0 < p.2 from hp]⟩)
    (fun _ w hw hwR => (Δ.eq_path_of_mem_ends hF₂ hw).2.2 (by linarith) (by linarith))
    hC (fun n τ w hw => (hgood n 1 (Or.inl rfl) τ w hw).2) (fun n => hB₁ (ν n)) hφ₃'
    (hQc.comp_subseq ((hφ₁.comp hφ₂).comp hφ₃) le_rfl)
    (fun p hp => ⟨⟨(hup hp.1).1, hp.2⟩, fun hB =>
      hnotB (hup hp.1).2 (Or.inr (Or.inr (Or.inr hB)))⟩)
    (x := v) (x' := v') (x₀ := v') (x₁ := v)
    (fun n a ha => by
      rw [ContinuousMap.comp_apply, show a = endVertex 1 1 (Or.inl rfl) from
        Subtype.ext (by rw [ha]; simp [endVertex]), (diskShift_endVertex _).2.1]
      exact hval (ν n) 3)
    (fun a ha => hW₂.2.2.1 a (by rw [ha]; push_cast; ring))
    (Or.inl ⟨rfl, rfl, rfl⟩) zg hρ' hη
  set Φ₄ : ℕ → ℕ := fun n => φ₀ (φ₁ (φ₂ (φ₃ (φ₄ n)))) with hΦ₄
  have hΦ₄m : StrictMono Φ₄ := hφ₃'.comp hφ₄
  have hφ₁₄ : StrictMono fun n => φ₁ (φ₂ (φ₃ (φ₄ n))) := (hφ₁.comp hφ₂).comp (hφ₃.comp hφ₄)
  -- the windows in the neck
  have hshift : ∀ n, EqOn (cornerForm 1 (diskExtension (u' n)))
      (fun p : ℝ × ℝ => cornerForm 1 (diskExtension (g' n)) (p.1, p.2 - h (ν n))) S :=
    fun n p hp => by
      have e₁ := cornerForm_comp_diskShift (h (ν n)) 1 (u (ν n))
        (p := (p.1, p.2 - h (ν n))) ⟨hp.1, mem_univ _⟩
      rw [hone] at e₁
      simp only [g']
      rw [e₁, stripShift_discChart_one _ (p := (p.1, p.2 - h (ν n))) ⟨hp.1, mem_univ _⟩]
      simp [cornerForm, u']
  obtain ⟨φ₅, mw, cw, Bw, xs, ys, ww, lw, ι, pw, hφ₅, hwins, hbefore, hchain, hturns, hne₅⟩ :=
    Δ.exists_neckWindows hil hPm (he i l hil) k (H := fun n => h (ν (Φ₄ n)))
      (hh'.comp hΦ₄m.tendsto_atTop) (R := R)
      (O := fun n => upperDomain ∩ {p : ℝ × ℝ | p.2 < h (ν (Φ₄ n)) - (|T| + 3)})
      (fun n w _ hw p hp => ⟨Or.inr (show 0 < p.2 by linarith [(abs_le.1 (hball hp)).1, hw.1]),
        show p.2 < h (ν (Φ₄ n)) - (|T| + 3) by linarith [(abs_le.1 (hball hp)).2, hw.2]⟩)
      (f := fun n => u' (Φ₄ n)) (g := fun n => g' (Φ₄ n)) (r := 1)
      (fun n w hw _ => hshift _ hw) (fun n => (hsol (Φ₄ n)).1.1)
      (fun n w hw hwR => (Δ.eq_path_of_mem_ends hF₁ hw).2.2 (by linarith [hwR.1])
        (by linarith [hwR.1]))
      hC (fun n τ w hw => (hgood _ 1 (Or.inl rfl) τ w hw).1) (fun n => hA₁ _)
      ((hPc.comp_subseq (hφb.comp hφ₁₄) le_rfl).tendsto.mono fun p hp => by
        have hp1 : R < 1 * p.2 := by rw [one_mul]; exact hp.1
        exact ⟨⟨(hup hp1).1, hp.2⟩, fun hB => hnotB (hup hp1).2 (Or.inl (Or.inr (Or.inr hB)))⟩)
      ((hQa.comp_subseq hφ₁₄ le_rfl).tendsto.mono fun p hp => by
        have hp1 : R < -1 * p.2 := by linarith [hp.1.out]
        exact ⟨⟨(hdown hp1).1, hp.2⟩, fun hB => hnotB (hdown hp1).2.2 (Or.inr (Or.inl hB))⟩)
      (x₀ := w₁) (x₁ := w₂)
      (fun ε hε => exists_halfLine_dist_lt_of_vertex (he i l hil).isClosedEmbedding.continuous
        U₁ norm_one (Or.inl rfl) (fun a ha => hW₁.2.2.1 a (by rw [ha]; push_cast; ring)) hε)
      (fun ε hε => exists_halfLine_dist_lt_of_vertex (he i l hil).isClosedEmbedding.continuous
        U₂ norm_one (Or.inr rfl) (fun a ha => hW₂.1 a (by rw [ha]; push_cast; ring)) hε)
      (fun n => zz (Φ₄ n)) (hρ'.comp hΦ₄m.tendsto_atTop) hη
  set Φ : ℕ → ℕ := fun n => Φ₄ (φ₅ n) with hΦ
  have hΦm : StrictMono Φ := hΦ₄m.comp hφ₅
  refine ⟨fun n => ν (Φ n), x', y', w₁, w₂, z', v', c₁, c₂, U₁, U₂, _, _,
    (((L₁.compSubseq hφ₂).compSubseq hφ₃).compSubseq hφ₄).compSubseq hφ₅,
    ((L₂.compSubseq hφ₃).compSubseq hφ₄).compSubseq hφ₅,
    (L₃.compSubseq hφ₄).compSubseq hφ₅, L₄.compSubseq hφ₅,
    ⟨mw, cw, Bw, xs, ys, ww, lw, ι, pw, hwins, hbefore, hchain, hturns⟩,
    hνm.comp hΦm, hU₁, hU₂, hcore₁.comp_subseq ((hφb.comp hφ₁₄).comp hφ₅),
    hcore₂.comp_subseq (hφ₁₄.comp hφ₅), ?_⟩
  -- where the energy stays
  have hbase : ∀ {f : ℕ → ℝ} {l' : Filter ℝ}, Tendsto (f ∘ τ₁) atTop l' → ∀ {ψ : ℕ → ℕ},
      StrictMono ψ → Tendsto (fun n => f (idx (ψ n))) atTop l' := fun hf ψ hψ =>
    ((hf.comp (hτ₂.comp hθ).tendsto_atTop).comp (tendsto_add_atTop_nat M)).comp hψ.tendsto_atTop
  have hbase' : ∀ {l' : Filter ℝ}, Tendsto (fun n => (zc (τ₁ (τ₂ n))).2 - h (σ₀ (τ₁ (τ₂ n))))
      atTop l' → ∀ {ψ : ℕ → ℕ}, StrictMono ψ → Tendsto (fun n => (zg (ψ n)).2) atTop l' :=
    fun hf ψ hψ =>
      ((hf.comp hθ.tendsto_atTop).comp (tendsto_add_atTop_nat M)).comp hψ.tendsto_atTop
  have hsp : ∀ {ψ : ℕ → ℕ}, StrictMono ψ → Tendsto (fun n => (zz (ψ n)).1) atTop (𝓝 s) :=
    fun hψ => (hspace.comp (tendsto_add_atTop_nat M)).comp hψ.tendsto_atTop
  have hup' : ∀ {χ : ℕ → ℕ} {a : ℝ}, Tendsto (fun n => (zz (χ n)).2) atTop (𝓝 a) →
      (∀ n, closedBall (zc n) d ⊆ vertexTimes (h (σ₀ n)) 0) → a < -c := fun {χ a} ha hsub => by
    have hle : a ≤ -(Real.log 2 / π) - d := le_of_tendsto ha (Eventually.of_forall fun n => by
      have := vertexTimes_subset_endDomain (by linarith [hbig (σ₀ (idx (χ n)))])
        (hsub (idx (χ n)) (show ((zz (χ n)).1, (zz (χ n)).2 + d) ∈ closedBall (zz (χ n)) d by
          simp [mem_closedBall, Prod.dist_eq, abs_of_pos hd, hd.le]))
      linarith [show (zz (χ n)).2 + d < -(Real.log 2 / π) from this])
    linarith
  have hnotTop : Tendsto ((fun n => (zc n).2) ∘ τ₁) atTop atTop →
      (∀ n, closedBall (zc n) d ⊆ vertexTimes (h (σ₀ n)) 0) → False := fun ha hsub => by
    obtain ⟨n, hn⟩ := (ha.eventually_gt_atTop 0).exists
    have := vertexTimes_subset_endDomain (by linarith [hbig (σ₀ (τ₁ n))])
      (hsub (τ₁ n) (mem_closedBall_self hd.le))
    linarith [show (zc (τ₁ n)).2 < -(Real.log 2 / π) from this, show 0 < (zc (τ₁ n)).2 from hn]
  rcases hcase with hc' | hc' | hc'
  · -- the chart of the strip
    have hg : ∀ n, zg n ∈ S ∧ ENNReal.ofReal η <
        squareIntegral (e ∘ cornerForm 1 (diskExtension (g' n))) (zg n) (ρ (idx n)) := fun n => by
      refine ⟨⟨(hzS _).1, mem_univ _⟩, ?_⟩
      refine (hc' (idx n)).2.trans_le (le_of_eq ?_)
      refine (squareIntegral_congr (fun p hp => congrArg e (hshift n hp)) _ _).trans ?_
      exact (squareIntegral_shift (fun p => e (cornerForm 1 (diskExtension (g' n)) p)) (-h (ν n))
        (zz n) _).trans rfl
    have hsep : ∀ n, d ≤ dist (zz n) 0 ∧ d ≤ dist (zg n) 0 := fun n => by
      have hno : ∀ a : ℝ, a = 0 ∨ a = h (ν n) → d ≤ dist (zz n) ((0, a) : ℝ × ℝ) := fun a ha => by
        by_contra hlt
        rcases (hc' (idx n)).1 (mem_closedBall'.2 (not_le.1 hlt).le) with h0 | h0
        · exact lt_irrefl _ h0
        · rcases ha with rfl | rfl
          exacts [h0.1 rfl, h0.2 rfl]
      refine ⟨hno 0 (Or.inl rfl), (hno _ (Or.inr rfl)).trans (le_of_eq ?_)⟩
      simp [Prod.dist_eq, Real.dist_eq, hzg]
    rcases htime with ha | ha | ⟨a, ha⟩
    · rcases htime' with hb | hb | ⟨b, hb⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (EndBreaking.exists_nonempty_points Δ hφ₅ (hne₄ ⟨?_, hg⟩)))))))
        simpa only [one_mul] using hbase' hb hφ₃'
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hne₅
          ⟨hbase (f := fun n => (zc n).2) ha hΦ₄m, ?_, fun n => ⟨hzS _, (hc' _).2⟩⟩))))))
        simpa [hzg, Function.comp_def] using
          tendsto_neg_atBot_atTop.comp (hbase' hb hΦ₄m)
      · have hlim : Tendsto (fun n => zg (φ₀ n)) atTop (𝓝 (s, b)) :=
          (hsp hφ₀m).prodMk_nhds (hbase' hb hφ₀m)
        have hd0 : ε < dist ((s, b) : ℝ × ℝ) 0 := lt_of_lt_of_le (by linarith)
          (ge_of_tendsto (hlim.dist tendsto_const_nhds)
            (Eventually.of_forall fun n => (hsep _).2))
        have hbig' : ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal η < squareIntegral
            (e ∘ cornerForm 1 (diskExtension (g' (φ₀ n)))) (s, b) r := fun r hr =>
          eventually_lt_squareIntegral_of_tendsto (hρ'.comp hφ₀m.tendsto_atTop) hlim
            (fun n => (hg _).2) hr
        refine Or.inr (Or.inl ?_)
        rcases mem_upperDomain_or_lowerDomain (p := (s, b)) ⟨hs, mem_univ _⟩
            (fun h0 => by rw [h0, dist_self] at hd0; linarith) with h' | h'
        · exact ⟨_, Or.inl (Or.inr (hQc.mem_of_eventually ⟨⟨h', hd0⟩, hs, mem_univ _⟩ hη hbig'))⟩
        · exact ⟨_, Or.inl (Or.inl (hQa.mem_of_eventually ⟨⟨h', hd0⟩, hs, mem_univ _⟩ hη hbig'))⟩
    · refine Or.inr (Or.inr (Or.inl (EndBreaking.exists_nonempty_points Δ hφ₅
        (EndBreaking.exists_nonempty_points Δ hφ₄ (EndBreaking.exists_nonempty_points Δ hφ₃
          (EndBreaking.exists_nonempty_points Δ hφ₂
            (hne₁ ⟨?_, fun n => ⟨hzS _, (hc' _).2⟩⟩)))))))
      simpa [Function.comp_def] using
        tendsto_neg_atBot_atTop.comp (hbase (f := fun n => (zc n).2) ha hφ₀m)
    · have hlim : Tendsto (fun n => zz (φa n)) atTop (𝓝 (s, a)) :=
        (hsp hφa).prodMk_nhds (hbase (f := fun n => (zc n).2) ha hφa)
      have hd0 : ε < dist ((s, a) : ℝ × ℝ) 0 := lt_of_lt_of_le (by linarith)
        (ge_of_tendsto (hlim.dist tendsto_const_nhds) (Eventually.of_forall fun n => (hsep _).1))
      have hbig' : ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal η < squareIntegral
          (e ∘ cornerForm 1 (diskExtension (u' (φa n)))) (s, a) r := fun r hr =>
        eventually_lt_squareIntegral_of_tendsto (hρ'.comp hφa.tendsto_atTop) hlim
          (fun n => (hc' _).2) hr
      refine Or.inl ?_
      rcases mem_upperDomain_or_lowerDomain (p := (s, a)) ⟨hs, mem_univ _⟩
          (fun h0 => by rw [h0, dist_self] at hd0; linarith) with h' | h'
      · exact ⟨_, Or.inl (Or.inr (hPc.mem_of_eventually ⟨⟨h', hd0⟩, hs, mem_univ _⟩ hη hbig'))⟩
      · exact ⟨_, Or.inl (Or.inl (hPa.mem_of_eventually ⟨⟨h', hd0⟩, hs, mem_univ _⟩ hη hbig'))⟩
  · -- the chart at the first middle vertex
    rcases htime with ha | ha | ⟨a, ha⟩
    · exact (hnotTop ha fun n => (hc' n).1).elim
    · refine Or.inr (Or.inr (Or.inr (Or.inl (EndBreaking.exists_nonempty_points Δ hφ₅
        (EndBreaking.exists_nonempty_points Δ hφ₄ (EndBreaking.exists_nonempty_points Δ hφ₃
          (hne₂ ⟨?_, fun n => ⟨hzS _, (hc' _).2⟩⟩)))))))
      simpa [Function.comp_def] using
        tendsto_neg_atBot_atTop.comp (hbase (f := fun n => (zc n).2) ha hφ₁')
    · have hlim : Tendsto (fun n => zz (φa n)) atTop (𝓝 (s, a)) :=
        (hsp hφa).prodMk_nhds (hbase (f := fun n => (zc n).2) ha hφa)
      refine Or.inl ⟨_, Or.inr (mem_image_of_mem _ (hPb.mem_of_eventually (z := (s, a))
        ⟨hup' ((continuous_snd.tendsto _).comp hlim) fun n => (hc' n).1, hs, mem_univ _⟩ hη
        fun r hr => eventually_lt_squareIntegral_of_tendsto (hρ'.comp hφa.tendsto_atTop) hlim
          (fun n => (hc' _).2) hr))⟩
  · -- the chart at the second middle vertex
    rcases htime with ha | ha | ⟨a, ha⟩
    · exact (hnotTop ha fun n => (hc' n).1).elim
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (EndBreaking.exists_nonempty_points Δ hφ₅
        (EndBreaking.exists_nonempty_points Δ hφ₄
          (hne₃ ⟨?_, fun n => ⟨hzS _, (hc' _).2⟩⟩)))))))
      simpa [Function.comp_def] using
        tendsto_neg_atBot_atTop.comp (hbase (f := fun n => (zc n).2) ha hφ₂')
    · have hlim : Tendsto (fun n => zz (φ₀ n)) atTop (𝓝 (s, a)) :=
        (hsp hφ₀m).prodMk_nhds (hbase (f := fun n => (zc n).2) ha hφ₀m)
      refine Or.inr (Or.inl ⟨_, Or.inr (mem_image_of_mem _ (hQb.mem_of_eventually (z := (s, a))
        ⟨hup' ((continuous_snd.tendsto _).comp hlim) fun n => (hc' n).1, hs, mem_univ _⟩ hη
        fun r hr => eventually_lt_squareIntegral_of_tendsto (hρ'.comp hφ₀m.tendsto_atTop) hlim
          (fun n => (hc' _).2) hr))⟩)

end MultiAnalyticData

end FloerAnalysis
