/-
Heights on compact three-manifolds with one maximum and the boundary as the lowest level.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Height
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.NoExtremum
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Ordered
import Canon.Lemmas.Bordism.GradientField
import Canon.Lemmas.Manifold.FiberwiseCritical
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.AdaptedFunction
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Heights with one maximum

A connected bordism to the empty surface with non-empty start has a height which is the collar
coordinate near the start, has one maximum, no minimum, and its other critical points of index one
below those of index two.  The function is made in the closed double: the highest critical point
is cut out by a small ball, and what lies between the collar and that ball is a connected band, in
which extrema are cancelled and one value is given to each index.  A gradient-like field of the
double, pulled back and blended with the coordinate field of the collar, raises the height.

## Main definitions

* `BorderedFloer.IsTopHeight`: such heights.

## Main results

* `BorderedFloer.exists_isTopHeight`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BorderedFloer

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : BordismB.ClosedOrientedManifold 2}

/-- A height on a bordism with a field that raises it: near the start both are those of the collar,
the height has its greatest value at one point, and its other critical points have index one and
the value `low` or index two and the value `high`; at each the field is linear in a Morse chart. -/
structure IsTopHeight (W : BordismB M N) (f : W.carrier → ℝ)
    (v : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q) (δ low high : ℝ) (top : W.carrier) : Prop where
  /-- The width is positive. -/
  pos : 0 < δ
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f
  /-- The field is smooth. -/
  contMDiff_field :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) W.carrier)
  /-- The values on the collar. -/
  inCollar : ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < δ → f (W.inCollar q) = q.1.1 0
  /-- The field on the collar. -/
  field_inCollar : ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < δ →
    v (W.inCollar q) = mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.inCollar q
      ((EuclideanSpace.single 0 1, 0) : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) q)
  /-- The values off the collar. -/
  le_of_notMem : ∀ x ∉ W.inCollar '' {q | q.1.1 0 < δ}, δ ≤ f x
  /-- The lower value is off the collar. -/
  lt_low : δ < low
  /-- The lower value is below the upper one. -/
  low_lt : low < high
  /-- The maximum is above the upper value. -/
  high_lt : high < f top
  /-- The maximum is less than one. -/
  top_lt_one : f top < 1
  /-- The maximum is strict. -/
  lt_top : ∀ x, x ≠ top → f x < f top
  /-- The top is a critical point. -/
  critical_top : Canon.IsCriticalPoint (𝓡∂ 3) f top
  /-- The field raises the height. -/
  mfderiv_pos : ∀ x, ¬Canon.IsCriticalPoint (𝓡∂ 3) f x →
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x (v x))
  /-- The critical points. -/
  critical : ∀ x, Canon.IsCriticalPoint (𝓡∂ 3) f x →
    (𝓡∂ 3).IsInteriorPoint x ∧ δ < f x ∧
      ∃ i, ((i = 3 ∧ x = top) ∨ (i = 1 ∧ f x = low) ∨ (i = 2 ∧ f x = high ∧ x ≠ top)) ∧
        ∃ φ : OpenPartialHomeomorph W.carrier E3, x ∈ φ.source ∧ φ x = 0 ∧
          ContMDiffOn (𝓡∂ 3) (𝓡 3) ∞ φ φ.source ∧ ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ φ.symm φ.target ∧
          ∀ y ∈ φ.source, f y = f x + ∑ l, morseSign i l * φ y l ^ 2 ∧
            ∀ l, differential (𝓡∂ 3) (𝓡 3) φ y (v y) l = morseSign i l * φ y l

/-- Functions agreeing near a point have it as a critical point together. -/
private theorem isCriticalPoint_congr' {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {f g : X → ℝ} {x : X} (h : f =ᶠ[𝓝 x] g) :
    Canon.IsCriticalPoint I f x ↔ Canon.IsCriticalPoint I g x :=
  Manifold.isCriticalPoint_congr_of_eventuallyEq h

/-- A preconnected open set stays preconnected without a closed ball of a chart. -/
theorem isPreconnected_sdiff_ball {X : Type*} [TopologicalSpace X] {Ω : Set X}
    (hΩ : IsPreconnected Ω) (hΩo : IsOpen Ω) (χ : OpenPartialHomeomorph X E3) {r ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρr : ρ < r) (hr : Metric.ball 0 r ⊆ χ.target)
    (hsub : χ.symm '' Metric.ball 0 r ⊆ Ω)
    (hcl : IsClosed (χ.symm '' Metric.closedBall 0 ρ)) :
    IsPreconnected (Ω \ χ.symm '' Metric.closedBall 0 ρ) := by
  set B := χ.symm '' Metric.closedBall (0 : E3) ρ
  set S := χ.symm '' (Metric.ball (0 : E3) r \ Metric.closedBall 0 ρ)
  have hann : IsPreconnected (Metric.ball (0 : E3) r \ Metric.closedBall 0 ρ) := by
    have he : Metric.ball (0 : E3) r \ Metric.closedBall 0 ρ =
        (fun v : E3 × ℝ => v.2 • v.1) '' (Metric.sphere 0 1 ×ˢ Ioo ρ r) := by
      ext y
      simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le]
      constructor
      · rintro ⟨h1, h2⟩
        have hy : ‖y‖ ≠ 0 := by linarith
        exact ⟨(‖y‖⁻¹ • y, ‖y‖), ⟨by simp [norm_smul, hy], h2, h1⟩, by simp [smul_smul, hy]⟩
      · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hu
        simp [norm_smul, hu, abs_of_nonneg (hρ.trans hs.1.le), hs.1, hs.2]
    rw [he]
    refine ((isPreconnected_sphere ?_ 0 1).prod isPreconnected_Ioo).image _ (by fun_prop)
    rw [← Module.finrank_eq_rank ℝ E3, finrank_euclideanSpace_fin]
    norm_num
  have hS : IsPreconnected S := hann.image _ (χ.continuousOn_symm.mono (sdiff_subset.trans hr))
  have hSO : S ⊆ Ω \ B := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hsub (mem_image_of_mem _ hy.1), fun ⟨z, hz, e⟩ => hy.2 ?_⟩
    have hzb : z ∈ Metric.ball (0 : E3) r := Metric.closedBall_subset_ball hρr hz
    rwa [← χ.symm.injOn (hr hzb) (hr hy.1) e]
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hcov hdisj
  wlog hSU : S ⊆ U generalizing U V
  · have hSV : S ⊆ V := by
      rcases isPreconnected_iff_subset_of_disjoint.1 hS U V hU hV (hSO.trans hcov)
        (eq_empty_of_subset_empty fun x hx => hdisj.subset ⟨hSO hx.1, hx.2⟩) with h | h
      exacts [absurd h hSU, h]
    exact (this V U hV hU (by rwa [union_comm]) (by rwa [inter_comm V U]) hSV).symm
  have hball : IsOpen (χ.symm '' Metric.ball (0 : E3) r) :=
    χ.isOpen_image_symm_of_subset_target Metric.isOpen_ball hr
  have hBball : B ⊆ χ.symm '' Metric.ball (0 : E3) r :=
    image_mono (Metric.closedBall_subset_ball hρr)
  set U' := U ∩ (Ω \ B) ∪ χ.symm '' Metric.ball (0 : E3) r
  set V' := V ∩ (Ω \ B)
  have hdis : ∀ x ∈ U', x ∉ V' := by
    rintro x (⟨hxU, hxO⟩ | ⟨y, hy, rfl⟩) ⟨hxV, hxO'⟩
    · exact (hdisj.subset ⟨hxO, hxU, hxV⟩ : x ∈ (∅ : Set X))
    · have hxS : χ.symm y ∈ S := ⟨y, ⟨hy, fun h => hxO'.2 (mem_image_of_mem _ h)⟩, rfl⟩
      exact (hdisj.subset ⟨hxO', hSU hxS, hxV⟩ : χ.symm y ∈ (∅ : Set X))
  obtain ⟨y, hy⟩ : (Metric.ball (0 : E3) r).Nonempty := ⟨0, by simpa using hρ.trans_lt hρr⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hΩ U' V'
    ((hU.inter (hΩo.sdiff hcl)).union hball) (hV.inter (hΩo.sdiff hcl))
    (fun x hx => by
      by_cases hxB : x ∈ B
      · exact .inl (.inr (hBball hxB))
      · exact (hcov ⟨hx, hxB⟩).imp (fun h => .inl ⟨h, hx, hxB⟩) fun h => ⟨h, hx, hxB⟩)
    (eq_empty_of_subset_empty fun x hx => hdis x hx.2.1 hx.2.2) with h | h
  · refine .inl fun x hx => ?_
    rcases hcov hx with hxU | hxV
    · exact hxU
    · exact absurd ⟨hxV, hx⟩ (hdis x (h hx.1))
  · have hy' : χ.symm y ∈ U' := .inr (mem_image_of_mem _ hy)
    exact absurd (h (hsub (mem_image_of_mem _ hy))) (hdis _ hy')

/-- **One maximum, no minimum.**  A connected bordism with non-empty start and empty end has a
height which is the collar coordinate near the start, with one maximum and the other critical
points of index one below those of index two. -/
theorem exists_isTopHeight (W : BordismB M N) [ConnectedSpace W.carrier] [Nonempty M.carrier]
    [IsEmpty N.carrier] : ∃ f v δ low high top, IsTopHeight W f v δ low high top := by
  classical
  obtain ⟨f, δ, hfa, hh, hreg⟩ := BordismB.exists_isCollaredHeight (W := W)
  have hδ := hh.pos
  have hδ8 := hh.le_eighth
  have hfs := hfa.isMorse.1
  have hfc := hfs.continuous
  obtain ⟨b, hb, hbδ⟩ : ∃ b, b = δ / 2 ∧ b < δ := ⟨δ / 2, rfl, half_lt_self hδ⟩
  have hout : ∀ q, q ∉ W.outCollar '' {p | p.1.1 0 < δ} := fun q ⟨p, _, _⟩ => isEmptyElim p.2
  have hhigh : ∀ x, f x ≤ 1 - δ := fun x => by
    by_contra hx
    obtain ⟨p, -, -⟩ := hh.exists_outCollar (not_le.1 hx)
    exact isEmptyElim p.2
  have hcrit : ∀ x, Canon.IsCriticalPoint (𝓡∂ 3) f x → δ ≤ f x := fun x hx =>
    (hh.mem_Icc x fun h => hreg x h hx).1
  have hint : ∀ {x}, f x ∈ Ioo (0 : ℝ) 1 → (𝓡∂ 3).IsInteriorPoint x := hh.isInteriorPoint
  have hint' : ∀ {x}, 0 < f x → (𝓡∂ 3).IsInteriorPoint x := fun {x} hx =>
    hint ⟨hx, (hhigh x).trans_lt (by linarith)⟩
  obtain ⟨X, _, _, _, _, _, j, r, hj, hr, hrj, hld, hsm⟩ := W.exists_closed_retraction
  have hjinj : Injective j := LeftInverse.injective hrj
  have hopen : ∀ {U : Set W.carrier}, IsOpen U → (∀ x ∈ U, 0 < f x) → IsOpen (j '' U) :=
    fun {U} hU hUint => isOpen_iff_mem_nhds.2 <| by
      rintro _ ⟨w, hw, rfl⟩
      have h := hld w (hint' (hUint w hw))
      filter_upwards [h.localInverse.open_source.mem_nhds h.localInverse_mem_source,
        h.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (hU.mem_nhds (by
          rwa [h.localInverse_left_inv h.localInverse_mem_target]))] with y hy hyU
      exact ⟨_, hyU, h.localInverse_right_inv hy⟩
  have hclosed : ∀ u : ℝ, IsClosed (j '' {x | u ≤ f x}) := fun u =>
    ((((isClosed_le continuous_const hfc)).isCompact).image hj).isClosed
  -- the height on the double
  obtain ⟨ψ, hψ, hψv, hψid, hψ0⟩ : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ t ∈ Icc (0 : ℝ) (1 - δ), ψ t ∈ Ioo (0 : ℝ) 1) ∧ (∀ t, δ / 8 ≤ t → ψ t = t) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ψ t = 1 / 2 := by
    set s : ℝ → ℝ := fun t => Real.smoothTransition ((t - δ / 16) / (δ / 16))
    refine ⟨fun t => 1 / 2 + s t * (t - 1 / 2), contDiff_const.add
      ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop)),
      fun t ht => ?_, fun t ht => ?_, ?_⟩
    · have hsn : 0 ≤ s t := Real.smoothTransition.nonneg _
      have hs1 : s t ≤ 1 := Real.smoothTransition.le_one _
      rcases eq_or_lt_of_le ht.1 with h | h
      · have : s t = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        simp only [this, zero_mul, add_zero]
        norm_num
      constructor <;> nlinarith [ht.2]
    · have h1 : s t = 1 :=
        Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
      simp only [h1]
      ring
    · filter_upwards [eventually_lt_nhds (show (0 : ℝ) < δ / 16 by linarith)] with t ht
      have : s t = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      simp [this]
  set G : X → ℝ := fun z => ψ (f (r z))
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G :=
    hsm (ψ ∘ f) (hψ.contMDiff.comp hfs) fun w hw => by
      have hw' : f w = 0 := by
        have hwb : w ∈ (𝓡∂ 3).boundary W.carrier := hw
        rw [hfa.boundary_eq, ← hfa.preimage_zero, ← hfa.preimage_one] at hwb
        rcases hwb with h | h
        · exact h
        · exact absurd (show f w = 1 from h) (by linarith [hhigh w])
      filter_upwards [hfc.continuousAt.eventually (hw'.symm ▸ hψ0)] with v hv
      simp only [comp_apply, hw', hv, hψ0.self_of_nhds]
  have hGj : ∀ {w}, δ / 8 < f w → G ∘ j =ᶠ[𝓝 w] f := fun {w} hw => by
    filter_upwards [hfc.continuousAt.eventually (eventually_gt_nhds hw)] with v hv
    show ψ (f (r (j v))) = f v
    rw [hrj]
    exact hψid _ (le_of_lt hv)
  have hcritG : ∀ {w}, δ / 8 < f w →
      (Canon.IsCriticalPoint (𝓡 3) G (j w) ↔ Canon.IsCriticalPoint (𝓡∂ 3) f w) := fun {w} hw => by
    rw [← MorseTransfer.isCriticalPoint_comp_iff (hld w (hint' (by linarith)))
      (hG.mdifferentiable (by simp) _)]
    exact isCriticalPoint_congr' (hGj hw)
  -- Morse everywhere, with charts
  obtain ⟨g₁, hg₁, -, hg₁G⟩ := exists_isMorseFunction_eq_near hG (hclosed (δ / 4))
    (by rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact empty_subset _)
    (fun x hx => by
      obtain ⟨w, hw, rfl⟩ := hx
      have hw' : δ / 8 < f w := by linarith [show δ / 4 ≤ f w from hw]
      have hmem : j '' {v | δ / 8 < f v} ∈ 𝓝 (j w) :=
        (hopen (isOpen_lt continuous_const hfc) fun v hv =>
          lt_trans (by linarith) hv).mem_nhds ⟨w, hw', rfl⟩
      filter_upwards [hmem] with y hy hyc
      obtain ⟨v, hv, rfl⟩ := hy
      have hl := hld v (hint' (lt_trans (by linarith) hv))
      have hnd : Canon.IsNondegenerateCriticalPoint (𝓡∂ 3) f v :=
        hfa.isMorse.2 v ((hcritG hv).1 hyc)
      have hback : G =ᶠ[𝓝 (j v)] f ∘ hl.localInverse := by
        have h1 : Tendsto hl.localInverse (𝓝 (j v)) (𝓝 v) := by
          have := hl.localInverse_contMDiffAt.continuousAt.tendsto
          rwa [hl.localInverse_left_inv hl.localInverse_mem_target] at this
        filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source,
          h1.eventually (hGj hv)] with y hy hy'
        simpa [hl.localInverse_right_inv hy] using hy'
      refine IsNondegenerateCriticalPoint.congr_of_eventuallyEq ?_ hback
      exact IsNondegenerateCriticalPoint.comp_isLocalDiffeomorphAt
        hl.localInverse_isLocalDiffeomorphAt
        (by rwa [hl.localInverse_left_inv hl.localInverse_mem_target]))
    (fun x _ => hψv _ ⟨(hfa.mem_Icc _).1, hhigh _⟩)
  obtain ⟨g₂, hg₂, hg₂g, -, hg₂c, hg₂v, hg₂chart⟩ :=
    exists_isMorseFunction_forall_isMorseChart_of_finite hg₁ hg₁.finite_setOf_isCriticalPoint
      (hclosed (δ / 4))
  have hgerm₂ : ∀ {w}, δ / 4 < f w → g₂ =ᶠ[𝓝 (j w)] G := fun {w} hw => by
    filter_upwards [(hopen (isOpen_lt continuous_const hfc) fun v hv =>
      lt_trans (by linarith) hv).mem_nhds ⟨w, hw, rfl⟩,
      hg₁G (j w) ⟨w, show δ / 4 ≤ f w from hw.le, rfl⟩] with y hy hy'
    obtain ⟨v, hv, rfl⟩ := hy
    exact (hg₂g ⟨v, show δ / 4 ≤ f v from le_of_lt hv, rfl⟩).trans hy'
  have hcrit₂ : ∀ {w}, δ / 4 < f w →
      (Canon.IsCriticalPoint (𝓡 3) g₂ (j w) ↔ Canon.IsCriticalPoint (𝓡∂ 3) f w) := fun {w} hw => by
    rw [isCriticalPoint_iff_of_eventuallyEq (hgerm₂ hw), hcritG (by linarith)]
  have hval₂ : ∀ {w}, δ / 4 < f w → g₂ (j w) = f w := fun {w} hw => by
    rw [(hgerm₂ hw).eq_of_nhds]
    show ψ (f (r (j w))) = f w
    rw [hrj, hψid _ (by linarith)]
  set O' : Set X := j '' {x | 3 * δ / 4 < f x}
  have hO' : IsOpen O' := hopen (isOpen_lt continuous_const hfc) fun v hv =>
    lt_trans (by linarith) hv
  obtain ⟨g₃, hg₃, hg₃g, -, hg₃c, hg₃v, hg₃chart⟩ :=
    exists_isMorseFunction_forall_isMorseChart_of_finite hg₂ hg₂.finite_setOf_isCriticalPoint
      hO'.isClosed_compl
  have hgerm₃ : ∀ x ∉ j '' {x | 3 * δ / 4 ≤ f x}, g₃ =ᶠ[𝓝 x] g₂ := fun x hx =>
    eventuallyEq_of_mem ((hclosed _).isOpen_compl.mem_nhds hx) fun y hy =>
      hg₃g fun hy' => hy (image_mono (fun z (hz : 3 * δ / 4 < f z) => hz.le) hy')
  have hidx₃ : ∀ q, Canon.IsCriticalPoint (𝓡 3) g₃ q → ∃ i, HasMorseIndex 3 g₃ q i := fun q hq => by
    have hq₂ := (hg₃c q).1 hq
    obtain ⟨i, χ, hχ⟩ : ∃ i χ, IsMorseChart g₃ q i χ := by
      by_cases hqO : q ∈ O'
      · exact hg₃chart q hq₂ (not_not.2 hqO)
      by_cases hqC : q ∈ j '' {x | δ / 4 ≤ f x}
      · exfalso
        obtain ⟨w, hw, rfl⟩ := hqC
        have hc : Canon.IsCriticalPoint (𝓡∂ 3) f w := by
          rwa [← hcritG (by linarith [show δ / 4 ≤ f w from hw]),
            ← isCriticalPoint_iff_of_eventuallyEq (hg₁G _ ⟨w, hw, rfl⟩), ← hg₂c]
        exact hqO ⟨w, show 3 * δ / 4 < f w by linarith [hcrit w hc], rfl⟩
      · obtain ⟨i, χ, hχ⟩ := hg₂chart q ((hg₂c q).1 hq₂) hqC
        obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 (hgerm₃ q fun hqK =>
          hqC (image_mono (fun x (hx : 3 * δ / 4 ≤ f x) =>
            (show δ / 4 ≤ f x by linarith)) hqK))
        exact ⟨i, _, hχ.restr hUo hqU hU⟩
    exact ⟨min i 3, min_le_right _ _, χ, hχ.1, hχ.2.1, hχ.2.2.1,
      fun w hw => by simpa only [morseSign_min] using hχ.2.2.2 w hw⟩
  have hlow₃ : ∀ {w}, δ / 4 < f w → f w < 3 * δ / 4 → g₃ =ᶠ[𝓝 (j w)] g₂ := fun {w} _ h =>
    hgerm₃ _ fun ⟨v, hv, e⟩ => by
      obtain rfl := hjinj e
      exact absurd (show 3 * δ / 4 ≤ f v from hv) (not_le.2 h)
  have hb₃ : ∀ {w}, f w = b → g₃ (j w) = b ∧ ¬Canon.IsCriticalPoint (𝓡 3) g₃ (j w) :=
    fun {w} hw => by
      have h1 : δ / 4 < f w := by linarith
      refine ⟨?_, fun hc => ?_⟩
      · rw [(hlow₃ h1 (by linarith)).eq_of_nhds, hval₂ h1, hw]
      · linarith [hcrit w ((hcrit₂ h1).1 ((hg₃c _).1 hc))]
  have hcrit₃ : ∀ {w}, b < f w → Canon.IsCriticalPoint (𝓡 3) g₃ (j w) →
      Canon.IsCriticalPoint (𝓡∂ 3) f w ∧ g₃ (j w) = f w := fun {w} hw hc =>
    ⟨(hcrit₂ (by linarith)).1 ((hg₃c _).1 hc),
      (hg₃v _ ((hg₃c _).1 hc)).trans (hval₂ (by linarith))⟩
  -- the part above the collar
  set Ω : Set X := j '' {x | b < f x}
  set Ω' : Set X := j '' {x | b ≤ f x}
  have hΩo : IsOpen Ω := hopen (isOpen_lt continuous_const hfc) fun v hv =>
    lt_trans (by linarith) hv
  have hΩ' : IsCompact Ω' := (isClosed_le continuous_const hfc).isCompact.image hj
  have hΩsub : Ω ⊆ Ω' := image_mono fun x (hx : b < f x) => hx.le
  have hΩp : IsPreconnected Ω := by
    have he : {x | b < f x} = {x | f x ∈ Ioo b (1 - b)} := by
      ext x
      exact ⟨fun h => ⟨h, by linarith [hhigh x]⟩, fun h => h.1⟩
    rw [show Ω = j '' {x | f x ∈ Ioo b (1 - b)} from congrArg (j '' ·) he]
    exact (hh.isPreconnected_between hfc (by linarith) hbδ).image j hj.continuousOn
  obtain ⟨m₀⟩ : Nonempty M.carrier := inferInstance
  obtain ⟨w₀, hw₀, hw₀c⟩ : ∃ w, f w = b ∧ j w ∈ closure Ω := by
    set γ : ℝ → W.carrier := fun t => W.inCollar (Manifold.halfLineMk t, m₀)
    have hγ : Continuous γ :=
      W.continuous_inCollar.comp (Manifold.continuous_halfLineMk.prodMk continuous_const)
    have hγf : ∀ t ∈ Ico b δ, f (γ t) = t := fun t ht => by
      have e : (Manifold.halfLineMk t).1 0 = t :=
        Manifold.halfLineCoord_mk_of_nonneg (by linarith [ht.1])
      rw [hh.inCollar _ (e.symm ▸ ht.2), e]
    refine ⟨γ b, hγf b ⟨le_rfl, hbδ⟩, map_mem_closure (f := fun t => j (γ t)) (hj.comp hγ)
      (show b ∈ closure (Ioo b δ) from closure_Ioo hbδ.ne ▸ left_mem_Icc.2 hbδ.le) fun t ht =>
      ⟨γ t, show b < f (γ t) by rw [hγf t ⟨ht.1.le, ht.2⟩]; exact ht.1, rfl⟩⟩
  obtain ⟨_, ⟨wp, hwp, rfl⟩, hpmax⟩ := hΩ'.exists_isMaxOn
    ⟨j w₀, w₀, hw₀.ge, rfl⟩ hg₃.1.continuous.continuousOn
  -- values above the collar
  have hgt : ∀ z ∈ Ω, b < g₃ z := fun z hz => by
    obtain ⟨_, ⟨v, hv, rfl⟩, hmin⟩ := hΩ'.exists_isMinOn ⟨z, hΩsub hz⟩
      hg₃.1.continuous.continuousOn
    rcases eq_or_lt_of_le (show b ≤ f v from hv) with h | h
    · refine lt_of_le_of_ne ((hb₃ h.symm).1.symm.trans_le (hmin (hΩsub hz))) fun e => ?_
      have hzmin : IsMinOn g₃ Ω' z := fun y hy =>
        (e.symm.trans (hb₃ h.symm).1.symm).trans_le (hmin hy)
      obtain ⟨u, hu, rfl⟩ := hz
      have hc := isCriticalPoint_of_isLocalExtr hg₃.1 BoundarylessManifold.isInteriorPoint
        (.inl (hzmin.isLocalMin (mem_of_superset (hΩo.mem_nhds ⟨u, hu, rfl⟩) hΩsub)))
      linarith [(hcrit₃ hu hc).2, show b < f u from hu]
    · have hc := isCriticalPoint_of_isLocalExtr hg₃.1 BoundarylessManifold.isInteriorPoint
        (.inl (hmin.isLocalMin (mem_of_superset (hΩo.mem_nhds ⟨v, h, rfl⟩) hΩsub)))
      exact (((hcrit₃ h hc).2).symm ▸ h : b < g₃ (j v)).trans_le (hmin (hΩsub hz))
  obtain ⟨z₁, hz₁⟩ : Ω.Nonempty := by
    rw [← closure_nonempty_iff]
    exact ⟨_, hw₀c⟩
  have hwp' : b < f wp := lt_of_le_of_ne hwp fun e => by
    linarith [hgt z₁ hz₁, (hb₃ e.symm).1,
      show g₃ z₁ ≤ g₃ (j wp) from hpmax (hΩsub hz₁)]
  have hpc : Canon.IsCriticalPoint (𝓡 3) g₃ (j wp) :=
    isCriticalPoint_of_isLocalExtr hg₃.1 BoundarylessManifold.isInteriorPoint
      (.inr (hpmax.isLocalMax (mem_of_superset (hΩo.mem_nhds ⟨wp, hwp', rfl⟩) hΩsub)))
  have huniq : ∀ z ∈ Ω', z ≠ j wp → g₃ z < g₃ (j wp) := fun z hz hne => by
    refine lt_of_le_of_ne (hpmax hz) fun e => hne ?_
    obtain ⟨v, hv, rfl⟩ := hz
    rcases eq_or_lt_of_le (show b ≤ f v from hv) with h | h
    · rw [(hb₃ h.symm).1] at e
      linarith [hgt (j wp) ⟨wp, hwp', rfl⟩]
    · have hvmax : IsMaxOn g₃ Ω' (j v) := fun y hy => (hpmax hy).trans_eq e.symm
      have hc := isCriticalPoint_of_isLocalExtr hg₃.1 BoundarylessManifold.isInteriorPoint
        (.inr (hvmax.isLocalMax (mem_of_superset (hΩo.mem_nhds ⟨v, h, rfl⟩) hΩsub)))
      rw [(hcrit₃ h hc).2, (hcrit₃ hwp' hpc).2] at e
      rw [hfa.injOn_criticalPoints (hcrit₃ h hc).1 (hcrit₃ hwp' hpc).1 e]
  -- a chart at the top in which it is the top
  obtain ⟨i, hi3, χ, hχ⟩ := hidx₃ _ hpc
  obtain ⟨r, hr0, hrt⟩ : ∃ r > 0, Metric.ball (0 : E3) r ⊆ χ.target ∩ χ.symm ⁻¹' Ω := by
    refine Metric.mem_nhds_iff.1 ((χ.isOpen_inter_preimage_symm hΩo).mem_nhds
      ⟨hχ.2.2.1 ▸ χ.map_source hχ.2.1, ?_⟩)
    show χ.symm 0 ∈ Ω
    rw [← hχ.2.2.1, χ.left_inv hχ.2.1]
    exact ⟨wp, hwp', rfl⟩
  have hread : ∀ y ∈ χ.target, g₃ (χ.symm y) = g₃ (j wp) + ∑ l, morseSign i l * y l ^ 2 :=
    fun y hy => by rw [hχ.2.2.2 _ (χ.map_target hy), χ.right_inv hy]
  have hi : i = 3 := by
    refine le_antisymm hi3 (not_lt.1 fun hlt => ?_)
    set y : E3 := EuclideanSpace.single ⟨i, hlt⟩ (r / 2)
    have hy : y ∈ Metric.ball (0 : E3) r := by
      rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos (half_pos hr0)]
      linarith
    have h := hread y (hrt hy).1
    have h' : g₃ (χ.symm y) ≤ g₃ (j wp) := hpmax (hΩsub (hrt hy).2)
    rw [Finset.sum_eq_single (⟨i, hlt⟩ : Fin 3) (fun l _ hl => by simp [y, hl]) (by simp)] at h
    simp [y, morseSign] at h
    nlinarith
  have hsum : ∀ y : E3, ∑ l, morseSign i l * y l ^ 2 = -‖y‖ ^ 2 := fun y => by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [morseSign, hi, l.2, Real.norm_eq_abs, sq_abs]
  -- the other values are lower
  obtain ⟨c₀, hc₀, hc₀'⟩ : ∃ c₀ < g₃ (j wp), ∀ z ∈ Ω', z ∉ χ.symm '' Metric.ball 0 r →
      g₃ z ≤ c₀ := by
    rcases (Ω' \ χ.symm '' Metric.ball (0 : E3) r).eq_empty_or_nonempty with he | hne
    · exact ⟨g₃ (j wp) - 1, by linarith, fun z hz hz' => absurd ⟨hz, hz'⟩ (he ▸ notMem_empty z)⟩
    obtain ⟨z, hz, hzmax⟩ := (IsCompact.diff hΩ' (χ.isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (fun y hy => (hrt hy).1))).exists_isMaxOn hne hg₃.1.continuous.continuousOn
    refine ⟨g₃ z, huniq z hz.1 fun e => hz.2 ⟨0, Metric.mem_ball_self hr0, ?_⟩,
      fun y hy hy' => hzmax ⟨hy, hy'⟩⟩
    rw [e, ← hχ.2.2.1, χ.left_inv hχ.2.1]
  obtain ⟨ρ, hρ0, hρr, hρc⟩ : ∃ ρ > 0, ρ < r ∧ c₀ < g₃ (j wp) - ρ ^ 2 := by
    refine ⟨min (r / 2) (Real.sqrt ((g₃ (j wp) - c₀) / 2)),
      lt_min (half_pos hr0) (Real.sqrt_pos.2 (by linarith)), by
        linarith [min_le_left (r / 2) (Real.sqrt ((g₃ (j wp) - c₀) / 2))], ?_⟩
    have h := pow_le_pow_left₀ (le_min (half_pos hr0).le (Real.sqrt_nonneg _))
      (min_le_right (r / 2) (Real.sqrt ((g₃ (j wp) - c₀) / 2))) 2
    rw [Real.sq_sqrt (by linarith)] at h
    linarith
  set c := g₃ (j wp) - ρ ^ 2
  have hball : ∀ z ∈ Ω', c ≤ g₃ z ↔ z ∈ χ.symm '' Metric.closedBall 0 ρ := fun z hz => by
    constructor
    · intro hcz
      by_cases hzb : z ∈ χ.symm '' Metric.ball 0 r
      · obtain ⟨y, hy, rfl⟩ := hzb
        rw [hread y (hrt hy).1, hsum] at hcz
        exact ⟨y, mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' (by linarith) hρ0.le).2, rfl⟩
      · linarith [hc₀' z hz hzb]
    · rintro ⟨y, hy, rfl⟩
      rw [hread y (hrt (Metric.closedBall_subset_ball hρr hy)).1, hsum]
      have := pow_le_pow_left₀ (norm_nonneg y) (mem_closedBall_zero_iff.1 hy) 2
      simp only [c]
      linarith
  have hcl : IsClosed (χ.symm '' Metric.closedBall (0 : E3) ρ) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (χ.continuousOn_symm.mono
      fun y hy => (hrt (Metric.closedBall_subset_ball hρr hy)).1)).isClosed
  -- the band
  set O : Set X := Ω ∩ {z | g₃ z < c}
  have hO : IsOpen O := hΩo.inter (isOpen_lt hg₃.1.continuous continuous_const)
  have hOe : O = Ω \ χ.symm '' Metric.closedBall 0 ρ := by
    ext z
    exact and_congr_right fun hz => not_le.symm.trans (not_congr (hball z (hΩsub hz)))
  have hclO : closure O ⊆ Ω' := closure_minimal (inter_subset_left.trans hΩsub) hΩ'.isClosed
  have hyρ : EuclideanSpace.single (0 : Fin 3) ρ ∈ Metric.closedBall (0 : E3) ρ := by
    simp [abs_of_pos hρ0]
  have hbc : b < c := by
    have h'' := hgt _ (hrt (Metric.closedBall_subset_ball hρr hyρ)).2
    rw [hread _ (hrt (Metric.closedBall_subset_ball hρr hyρ)).1, hsum] at h''
    simp [abs_of_pos hρ0] at h''
    simp only [c]
    linarith
  have hband₃ : IsHeightBand 3 g₃ O b c := by
    refine ⟨hO, hOe ▸ isPreconnected_sdiff_ball hΩp hΩo χ hρ0.le hρr (fun y hy => (hrt hy).1)
      (image_subset_iff.2 fun y hy => (hrt hy).2) hcl, hbc, fun x hx => ⟨hgt x hx.1, hx.2⟩,
      fun x hx hxO => ?_, fun x hx hxO hxc => ?_, ⟨j w₀, ?_, (hb₃ hw₀).1⟩, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := hclO hx
      rcases eq_or_lt_of_le (show b ≤ f w from hw) with h | h
      · exact .inl (hb₃ h.symm).1
      · exact .inr (le_antisymm (closure_minimal (fun z hz => (show g₃ z < c from hz.2).le)
          (isClosed_le hg₃.1.continuous continuous_const) hx)
          (not_lt.1 fun hlt => hxO ⟨⟨w, h, rfl⟩, hlt⟩))
    · obtain ⟨w, hw, rfl⟩ := hclO hx
      rcases eq_or_lt_of_le (show b ≤ f w from hw) with h | h
      · exact (hb₃ h.symm).2 hxc
      · have hwc : c ≤ g₃ (j w) := not_lt.1 fun hlt => hxO ⟨⟨w, h, rfl⟩, hlt⟩
        have hne : j w ≠ j wp := fun e => by
          have h1 : g₃ (j w) ≤ c := closure_minimal (fun z hz => (show g₃ z < c from hz.2).le)
            (isClosed_le hg₃.1.continuous continuous_const) hx
          rw [e] at h1
          simp only [c] at h1
          nlinarith
        obtain ⟨y, hy, he⟩ := (hball _ (hΩsub ⟨w, h, rfl⟩)).1 hwc
        -- in the chart the top is the only critical point
        have hyr := Metric.closedBall_subset_ball hρr hy
        have hy0 : y ≠ 0 := fun e => hne (by rw [← he, e, ← hχ.2.2.1, χ.left_inv hχ.2.1])
        rw [← he] at hxc
        refine hy0 ((χ.right_inv (hrt hyr).1).symm.trans ?_)
        rw [hχ.eq_of_isCriticalPoint (χ.map_target (hrt hyr).1) hxc, hχ.2.2.1]
    · refine mem_closure_iff_nhds.2 fun U hU => ?_
      obtain ⟨z, ⟨hzU, hzc⟩, hzΩ⟩ := mem_closure_iff_nhds.1 hw₀c _ (inter_mem hU
        ((isOpen_lt hg₃.1.continuous continuous_const).mem_nhds
          (show g₃ (j w₀) < c by rw [(hb₃ hw₀).1]; exact hbc)))
      exact ⟨z, hzU, hzΩ, hzc⟩
    · set e := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
      have he : ∀ s : ℝ, 0 ≤ s → ‖s • e‖ = s := fun s hs => by simp [e, norm_smul, abs_of_nonneg hs]
      have hρe : ρ • e ∈ χ.target := (hrt (by rw [mem_ball_zero_iff, he ρ hρ0.le]; exact hρr)).1
      refine ⟨χ.symm (ρ • e), ?_, ?_⟩
      · have hmem : ∀ s ∈ Ioo ρ r, χ.symm (s • e) ∈ O := fun s hs => by
          have hsb : s • e ∈ Metric.ball (0 : E3) r := by
            rw [mem_ball_zero_iff, he s (hρ0.trans hs.1).le]; exact hs.2
          refine hOe ▸ ⟨(hrt hsb).2, fun ⟨y, hy, hye⟩ => ?_⟩
          rw [χ.symm.injOn (hrt (Metric.closedBall_subset_ball hρr hy)).1 (hrt hsb).1 hye,
            mem_closedBall_zero_iff, he s (hρ0.trans hs.1).le] at hy
          linarith [hs.1]
        exact ContinuousWithinAt.mem_closure (f := fun s : ℝ => χ.symm (s • e))
          (((χ.continuousAt_symm hρe).comp (f := fun s : ℝ => s • e)
            (by fun_prop)).continuousWithinAt)
          (closure_Ioo hρr.ne ▸ left_mem_Icc.2 hρr.le) hmem
      · rw [hread _ hρe, hsum, he ρ hρ0.le]
        ring
  -- no extrema, and in the order of the indices
  have hcritO : ∀ {z}, z ∈ O → Canon.IsCriticalPoint (𝓡 3) g₃ z →
      ∃ w, j w = z ∧ b < f w ∧ Canon.IsCriticalPoint (𝓡∂ 3) f w ∧ g₃ z = f w := by
    rintro _ ⟨⟨w, hw, rfl⟩, -⟩ hc
    exact ⟨w, rfl, hw, hcrit₃ hw hc⟩
  obtain ⟨g₄, hg₄, hband₄, hg₄out, hg₄cr, hg₄idx⟩ := hband₃.exists_no_extremum le_rfl hg₃ (by
    rintro u ⟨hu, huO⟩ v ⟨hv, hvO⟩ e
    obtain ⟨u', rfl, -, hu', eu⟩ := hcritO huO hu
    obtain ⟨v', rfl, -, hv', ev⟩ := hcritO hvO hv
    rw [hfa.injOn_criticalPoints hu' hv' (by rw [← eu, e, ev])]) hidx₃
  obtain ⟨g, X₁, C, B, hg, hgl, hband, hgord, hgcr, hgidx, hB, hbC, hCc, hgval⟩ :=
    hband₄.exists_levelled hg₄ (fun q hq => let ⟨i, hi⟩ := hidx₃ q (hg₄cr q hq).1
      ⟨i, (Cerf.hasMorseIndex_congr (hg₄cr q hq).2).2 hi⟩) (fun _ => 1 / 2)
      fun _ _ => ⟨by norm_num, by norm_num⟩
  have hgout : ∀ z ∉ O, g =ᶠ[𝓝 z] g₃ := fun z hz => (hgord z hz).trans (hg₄out z hz)
  have hgb : ∀ z ∈ Ω, b < g z := fun z hz => by
    by_cases hzO : z ∈ O
    · exact (hband.mem_Ioo z hzO).1
    · rw [(hgout z hzO).eq_of_nhds]; exact hgt z hz
  -- back on the bordism
  set F : W.carrier → ℝ := fun w => if b < f w then g (j w) else f w
  have hFin : ∀ {w}, b < f w → F =ᶠ[𝓝 w] g ∘ j := fun {w} hw => by
    filter_upwards [(isOpen_lt continuous_const hfc).mem_nhds hw] with v hv
    exact if_pos hv
  have hFout : ∀ {w}, f w ≤ b → F =ᶠ[𝓝 w] f := fun {w} hw => by
    have hev : ∀ᶠ v in 𝓝 w, b < f v → g (j v) = f v := by
      rcases eq_or_lt_of_le hw with hw' | hw'
      · have hwO : j w ∉ O := fun ⟨⟨v, hv, e⟩, _⟩ => by
          obtain rfl := hjinj e; linarith [show b < f v from hv]
        have h4 : δ / 4 < f w := by linarith
        filter_upwards [hj.continuousAt.eventually ((hgout _ hwO).trans
            ((hlow₃ h4 (by linarith)).trans (hgerm₂ h4))),
          hGj (w := w) (by linarith)] with v h1 h2 _
        exact h1.trans h2
      · filter_upwards [(isOpen_lt hfc continuous_const).mem_nhds hw'] with v hv hv'
        exact absurd hv' (not_lt.2 (le_of_lt hv))
    filter_upwards [hev] with v hv
    by_cases h : b < f v
    · exact (if_pos h).trans (hv h)
    · exact if_neg h
  have hFs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F := fun w => by
    by_cases hw : b < f w
    · exact ((hg.1.contMDiffAt).comp w (hld w (hint' (by linarith))).contMDiffAt)
        |>.congr_of_eventuallyEq (hFin hw)
    · exact hfs.contMDiffAt.congr_of_eventuallyEq (hFout (not_lt.1 hw))
  have hFcr : ∀ {w}, Canon.IsCriticalPoint (𝓡∂ 3) F w →
      b < f w ∧ Canon.IsCriticalPoint (𝓡 3) g (j w) := fun {w} hw => by
    by_cases hwb : b < f w
    · rw [isCriticalPoint_congr' (hFin hwb)] at hw
      exact ⟨hwb, (MorseTransfer.isCriticalPoint_comp_iff
        (hld w (hint' (by linarith))) (hg.1.mdifferentiable (by simp) _)).1 hw⟩
    · rw [isCriticalPoint_congr' (hFout (not_lt.1 hwb))] at hw
      exact absurd (hcrit w hw) (by linarith [not_lt.1 hwb])
  have hpO : j wp ∉ O := fun h => by
    have := h.2
    simp only [mem_ofPred_eq, c] at this
    nlinarith
  have hgp : g (j wp) = g₃ (j wp) := (hgout _ hpO).eq_of_nhds
  have hFp : F wp = g₃ (j wp) := (if_pos hwp').trans hgp
  have hlt : ∀ w, w ≠ wp → F w < F wp := fun w hw => by
    rw [hFp]
    by_cases hwb : b < f w
    · rw [(hFin hwb).eq_of_nhds, comp_apply]
      by_cases hwO : j w ∈ O
      · linarith [(hband.mem_Ioo _ hwO).2, show c ≤ g₃ (j wp) from sub_le_self _ (sq_nonneg ρ)]
      · rw [(hgout _ hwO).eq_of_nhds]
        exact huniq _ (hΩsub ⟨w, hwb, rfl⟩) fun e => hw (hjinj e)
    · rw [(hFout (not_lt.1 hwb)).eq_of_nhds]
      linarith [not_lt.1 hwb, show c ≤ g₃ (j wp) from sub_le_self _ (sq_nonneg ρ)]
  -- the field
  have hgj : ∀ {w}, δ / 4 < f w → F =ᶠ[𝓝 w] g ∘ j := fun {w} hw => by
    by_cases hwb : b < f w
    · exact hFin hwb
    have hwO : j w ∉ O := fun ⟨⟨v, hv, e⟩, _⟩ => by
      obtain rfl := hjinj e; linarith [show b < f v from hv]
    refine (hFout (not_lt.1 hwb)).trans ?_
    filter_upwards [hj.continuousAt.eventually ((hgout _ hwO).trans
        ((hlow₃ hw (by linarith [not_lt.1 hwb])).trans (hgerm₂ hw))),
      hGj (w := w) (by linarith)] with v h1 h2
    exact (h1.trans h2).symm
  obtain ⟨κ, hκs, hκ01, hκ0, hκ1⟩ : ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧
      (∀ s, κ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, s ≤ 3 * δ / 8 → κ s = 0) ∧ ∀ s, b ≤ s → κ s = 1 :=
    ⟨fun s => Real.smoothTransition ((s - 3 * δ / 8) / (δ / 8)),
      Real.smoothTransition.contDiff.comp (by fun_prop),
      fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      fun s hs => Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      fun s hs => Real.smoothTransition.one_of_one_le
        (by rw [le_div_iff₀ (by linarith)]; linarith)⟩
  set Y : ∀ q : EuclideanHalfSpace 1 × M.carrier, TangentSpace ((𝓡∂ 1).prod (𝓡 2)) q := fun q =>
    ((EuclideanSpace.single 0 1, 0) : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) q)
  set C₁ := Manifold.pushField ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.inCollar Y
  set P := VectorField.mpullback (𝓡∂ 3) (𝓡 3) j (fun z => (X₁ z : TangentSpace (𝓡 3) z))
  set v : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q := fun w => κ (f w) • P w + (1 - κ (f w)) • C₁ w
  have hC₁ : ∀ w, f w < δ → ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun q => (⟨q, C₁ q⟩ : TangentBundle (𝓡∂ 3) W.carrier)) w := fun w hw => by
    obtain ⟨q, -, rfl⟩ := hh.exists_inCollar hw
    exact (Manifold.contMDiffOn_pushField W.injective_inCollar W.isLocalDiffeomorph_inCollar
      isOpen_univ Manifold.contMDiff_halfLine_unitField.contMDiffOn).contMDiffAt
        ((W.isLocalDiffeomorph_inCollar.isOpenMap _ isOpen_univ).mem_nhds ⟨q, mem_univ _, rfl⟩)
  have hP : ∀ w, 0 < f w → ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun q => (⟨q, P q⟩ : TangentBundle (𝓡∂ 3) W.carrier)) w := fun w hw => by
    have hl := hld w (hint' hw)
    exact ContMDiffAt.mpullback_vectorField_preimage (hgl.1 (j w)) hl.contMDiffAt
      ⟨hl.mfderivToContinuousLinearEquiv (by simp),
        hl.mfderivToContinuousLinearEquiv_coe (by simp)⟩ le_rfl
  have hvP : ∀ {w}, b < f w → v w = P w := fun {w} hw => by
    simp [v, hκ1 _ hw.le]
  have hjP : ∀ {w}, 0 < f w →
      differential (𝓡∂ 3) (𝓡 3) j w (P w) = X₁ (j w) := fun {w} hw => by
    have hl := hld w (hint' hw)
    set L := hl.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    show mfderiv (𝓡∂ 3) (𝓡 3) j w ((mfderiv (𝓡∂ 3) (𝓡 3) j w).inverse (X₁ (j w))) = _
    rw [← show (L : _ →L[ℝ] _) = mfderiv (𝓡∂ 3) (𝓡 3) j w from
      hl.mfderivToContinuousLinearEquiv_coe (by simp), ContinuousLinearMap.inverse_equiv]
    exact L.apply_symm_apply _
  have hPdf : ∀ {w}, δ / 4 < f w → ¬Canon.IsCriticalPoint (𝓡∂ 3) F w →
      0 < differential (𝓡∂ 3) 𝓘(ℝ, ℝ) F w (P w) := fun {w} hw hwc => by
    have hl := hld w (hint' (by linarith))
    rw [show differential (𝓡∂ 3) 𝓘(ℝ, ℝ) F w = (differential (𝓡 3) 𝓘(ℝ, ℝ) g (j w)).comp
        (differential (𝓡∂ 3) (𝓡 3) j w) from (hgj hw).mfderiv_eq.trans
      (mfderiv_comp w (hg.1.mdifferentiable (by simp) _) (hl.mdifferentiableAt (by simp)))]
    show 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g (j w) (differential (𝓡∂ 3) (𝓡 3) j w (P w))
    rw [hjP (by linarith)]
    exact hgl.2.1 _ fun hc => hwc <| (isCriticalPoint_congr' (hgj hw)).2 <|
      (MorseTransfer.isCriticalPoint_comp_iff hl (hg.1.mdifferentiable (by simp) _)).2 hc
  have hCdf : ∀ {w}, f w < b → (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F w (C₁ w)) = 1 :=
    fun {w} hw => by
    obtain ⟨q, hq, rfl⟩ := hh.exists_inCollar (hw.trans hbδ)
    simp only [C₁, Manifold.pushField_apply W.injective_inCollar]
    refine Manifold.mfderiv_apply_mfderiv_unitField (a := 0) (σ := 1)
      ((W.isLocalDiffeomorph_inCollar q).contMDiffAt.mdifferentiableAt (by simp))
      (hFs.mdifferentiable (by simp) _) ?_
    filter_upwards [(W.continuous_inCollar.continuousAt.eventually (hFout hw.le)),
      (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds
        (show q.1.1 0 < δ by rw [hq]; exact hw.trans hbδ)] with q' h1 h2
    show F (W.inCollar q') = 0 + 1 * q'.1.1 0
    rw [h1, hh.inCollar q' h2, zero_add, one_mul]
  have hbc' : c ≤ g₃ (j wp) := sub_le_self _ (sq_nonneg ρ)
  refine ⟨F, v, δ / 4, C + B * ((1 : ℕ) + 1 / 2), C + B * ((2 : ℕ) + 1 / 2), wp, by linarith,
    hFs, fun w => ?_, fun q hq => ?_, fun q hq => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, hlt, ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · show ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) W.carrier)) w
    by_cases hw0 : f w < 3 * δ / 8
    · refine (hC₁ w (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hfc continuous_const).mem_nhds hw0] with y hy
      simp [v, hκ0 _ hy.le]
    by_cases hwb : b < f w
    · refine (hP w (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hfc).mem_nhds hwb] with y hy
      simp [hvP hy]
    · exact (((hκs.contMDiff.comp hfs) w).smul_section (hP w (by linarith [not_lt.1 hw0]))).add_section
        (((contMDiff_const.sub (hκs.contMDiff.comp hfs)) w).smul_section
          (hC₁ w (by linarith [not_lt.1 hwb])))
  · have e := hh.inCollar q (hq.trans (by linarith))
    rw [(hFout (show f (W.inCollar q) ≤ b by rw [e]; linarith)).eq_of_nhds, e]
  · have e := hh.inCollar q (hq.trans (by linarith))
    show κ _ • P _ + (1 - κ _) • C₁ (W.inCollar q) = _
    rw [hκ0 _ (show f (W.inCollar q) ≤ 3 * δ / 8 by rw [e]; linarith), zero_smul, sub_zero,
      one_smul, zero_add]
    exact Manifold.pushField_apply W.injective_inCollar Y q
  · by_cases hxb : b < f x
    · rw [(hFin hxb).eq_of_nhds]
      exact le_of_lt ((show δ / 4 < b by linarith).trans (hgb _ ⟨x, hxb, rfl⟩))
    · rw [(hFout (not_lt.1 hxb)).eq_of_nhds]
      refine not_lt.1 fun hlt' => hx ?_
      obtain ⟨q, hq, rfl⟩ := hh.exists_inCollar (hlt'.trans (by linarith))
      exact ⟨q, show q.1.1 0 < δ / 4 from hq ▸ hlt', rfl⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · rw [hFp]
    push_cast at hCc ⊢
    linarith
  · rw [hFp, (hcrit₃ hwp' hpc).2]
    linarith [hhigh wp]
  · rw [isCriticalPoint_congr' (hFin hwp')]
    refine (MorseTransfer.isCriticalPoint_comp_iff (hld wp (hint' (by linarith)))
      (hg.1.mdifferentiable (by simp) _)).2 ?_
    rwa [isCriticalPoint_iff_of_eventuallyEq (hgout _ hpO)]
  · simp only [v, map_add, map_smul]
    show 0 < κ (f x) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x (P x)) +
      (1 - κ (f x)) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x (C₁ x))
    obtain ⟨h0, h1⟩ := hκ01 (f x)
    have hPdf' : δ / 4 < f x →
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x (P x)) := fun h => hPdf h hx
    rcases lt_or_ge (f x) b with hb' | hb'
    · rw [hCdf hb']
      rcases le_or_gt (f x) (δ / 4) with h4 | h4
      · rw [hκ0 _ (by linarith)]; linarith
      · rcases h0.eq_or_lt with h | h
        · rw [← h]; linarith
        · nlinarith [mul_pos h (hPdf' h4)]
    · rw [hκ1 _ hb']
      linarith [hPdf' (show δ / 4 < f x by linarith)]
  · obtain ⟨hxb, hxg⟩ := hFcr hx
    have hgx : F x = g (j x) := if_pos hxb
    obtain ⟨i₀, χ', hχ', hlin⟩ := hgl.2.2 (j x) hxg
    have hl := hld x (hint' (by linarith))
    set e := hl.localInverse.symm.toOpenPartialHomeomorph
    have hej : ∀ y ∈ e.source, e y = j y := fun y hy => by
      have h1 := hl.localInverse_right_inv (e.map_source hy)
      rwa [show hl.localInverse (e y) = y from e.left_inv hy, eq_comm] at h1
    set φ := (e.trans χ').restrOpen {w | b < f w} (isOpen_lt continuous_const hfc)
    have hφ : x ∈ φ.source ∧ φ x = 0 ∧ ContMDiffOn (𝓡∂ 3) (𝓡 3) ∞ φ φ.source ∧
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.source, F y = F x + ∑ l, morseSign i₀ l * φ y l ^ 2 ∧
          ∀ l, differential (𝓡∂ 3) (𝓡 3) φ y (v y) l = morseSign i₀ l * φ y l := by
      refine ⟨⟨⟨hl.localInverse_mem_target, ?_⟩, hxb⟩, ?_, ?_, ?_, fun y hy => ⟨?_, fun l => ?_⟩⟩
      · show e x ∈ χ'.source
        rw [hej x hl.localInverse_mem_target]
        exact hχ'.2.1
      · show χ' (e x) = 0
        rw [hej x hl.localInverse_mem_target]
        exact hχ'.2.2.1
      · exact (contMDiffOn_of_mem_maximalAtlas hχ'.1).comp
          (hl.localInverse.contMDiffOn_invFun.mono fun y hy => hy.1.1) fun y hy => hy.1.2
      · exact hl.localInverse.contMDiffOn_toFun.comp
          ((contMDiffOn_symm_of_mem_maximalAtlas hχ'.1).mono fun y hy => hy.1.1) fun y hy => hy.1.2
      · show F y = F x + ∑ l, morseSign i₀ l * χ' (e y) l ^ 2
        rw [hgx, show F y = g (j y) from if_pos hy.2, ← hej y hy.1.1]
        exact hχ'.2.2.2 _ hy.1.2
      · have hyb : b < f y := hy.2
        have hyj : j y ∈ χ'.source := hej y hy.1.1 ▸ hy.1.2
        have hφe : φ =ᶠ[𝓝 y] χ' ∘ j := by
          filter_upwards [e.open_source.mem_nhds hy.1.1] with z hz
          show χ' (e z) = χ' (j z)
          rw [hej z hz]
        rw [hvP hyb, show differential (𝓡∂ 3) (𝓡 3) φ y =
          differential (𝓡∂ 3) (𝓡 3) (χ' ∘ j) y from hφe.mfderiv_eq]
        have hχd := ((contMDiffOn_of_mem_maximalAtlas hχ'.1).contMDiffAt
          (χ'.open_source.mem_nhds hyj)).mdifferentiableAt (by simp)
        rw [show differential (𝓡∂ 3) (𝓡 3) (χ' ∘ j) y = (differential (𝓡 3) (𝓡 3) χ' (j y)).comp
            (differential (𝓡∂ 3) (𝓡 3) j y) from
          mfderiv_comp y hχd ((hld y (hint' (by linarith))).mdifferentiableAt (by simp)),
          show φ y = χ' (j y) from hφe.eq_of_nhds]
        show differential (𝓡 3) (𝓡 3) χ' (j y) (differential (𝓡∂ 3) (𝓡 3) j y (P y)) l = _
        rw [hjP (by linarith)]
        exact hlin _ hyj l
    refine ⟨hint' (by linarith), by rw [hgx]; linarith [hgb _ ⟨x, hxb, rfl⟩], ?_⟩
    have hidx : ∀ i, HasMorseIndex 3 g (j x) i → ∀ l : Fin 3, morseSign i₀ l = morseSign i l :=
      fun i hi l => by
      have h1 : IsLinearZero X₁ (j x) (min i₀ 3) := ⟨min_le_right _ _, χ', hχ'.1, hχ'.2.1,
        hχ'.2.2.1, fun y hy l => by rw [morseSign_min]; exact hlin y hy l⟩
      rw [← morseSign_min i₀ l, h1.unique (hgl.isLinearZero_of_hasMorseIndex hxg hi)]
    have hfinish : ∀ i, HasMorseIndex 3 g (j x) i →
        ((i = 3 ∧ x = wp) ∨ (i = 1 ∧ F x = C + B * ((1 : ℕ) + 1 / 2)) ∨
          (i = 2 ∧ F x = C + B * ((2 : ℕ) + 1 / 2) ∧ x ≠ wp)) →
        ∃ i, ((i = 3 ∧ x = wp) ∨ (i = 1 ∧ F x = C + B * ((1 : ℕ) + 1 / 2)) ∨
          (i = 2 ∧ F x = C + B * ((2 : ℕ) + 1 / 2) ∧ x ≠ wp)) ∧
        ∃ φ : OpenPartialHomeomorph W.carrier E3, x ∈ φ.source ∧ φ x = 0 ∧
          ContMDiffOn (𝓡∂ 3) (𝓡 3) ∞ φ φ.source ∧ ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ φ.symm φ.target ∧
          ∀ y ∈ φ.source, F y = F x + ∑ l, morseSign i l * φ y l ^ 2 ∧
            ∀ l, differential (𝓡∂ 3) (𝓡 3) φ y (v y) l = morseSign i l * φ y l :=
      fun i hi hcase => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hφ
      refine ⟨i, hcase, φ, h1, h2, h3, h4, fun y hy => ?_⟩
      simpa only [hidx i hi] using h5 y hy
    by_cases hxp : x = wp
    · subst hxp
      obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (hgout _ hpO)
      exact hfinish 3 ⟨le_rfl, _, hi ▸ hχ.restr hUo hpU hU⟩ (.inl ⟨rfl, rfl⟩)
    · have hxO : j x ∈ O := by
        by_contra hxO
        have hxg₃ : Canon.IsCriticalPoint (𝓡 3) g₃ (j x) := by
          rwa [← isCriticalPoint_iff_of_eventuallyEq (hgout _ hxO)]
        obtain ⟨y, hy, he⟩ := (hball _ (hΩsub ⟨x, hxb, rfl⟩)).1
          (not_lt.1 fun h => hxO ⟨⟨x, hxb, rfl⟩, h⟩)
        have hyt := (hrt (Metric.closedBall_subset_ball hρr hy)).1
        rw [← he] at hxg₃
        exact hxp (hjinj (he.symm.trans (hχ.eq_of_isCriticalPoint (χ.map_target hyt) hxg₃)))
      have hx₄ := (hgcr _).1 hxg
      obtain ⟨i, hi₄, hi1, hi2⟩ := hg₄idx _ hxO hx₄
      refine hfinish i (hgidx _ i hx₄ hi₄) ?_
      rw [hgx, hgval _ hxO i hx₄ hi₄]
      interval_cases i
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr ⟨rfl, rfl, hxp⟩)

end BorderedFloer
