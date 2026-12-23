/-
The multiplicity at the basepoint carried by a bubbled rectangle and the windows at its vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiscWindowCount
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCoreLimit
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSquares
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexMove

/-!
# The count at the basepoint in a bubbled rectangle

Let rectangles whose heights tend to a positive number converge off finitely many points to a
rectangle, and in windows that move to the four vertices to discs, the middle vertices read at
`-i` by the automorphisms of the disc that move them there.  With one basepoint, the winding of
the rectangle of the limit, those of the discs and the numbers of points of concentration sum to
at most the winding of the rectangles of the sequence.

## Main definitions

* `FloerAnalysis.rectangleWindowChart`: the charts at the four vertices.

## Main results

* `FloerAnalysis.eventually_injOn_rectangleWindowChart`: the windows are eventually apart.
* `FloerAnalysis.MultiAnalyticData.winding_add_sum_le_of_bubbledRectangle`: the count.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open SymmetricProductSpace (points)

/-- The charts from the strip at the four vertices of the rectangle of height `h`, the upper
middle one moved by `d`. -/
def rectangleWindowChart (h d : ℝ) : Fin 4 → ℂ → ℂ :=
  ![stripMap, vertexChart 0 0, vertexChart h d, stripMap]

/-- The closed strip goes into the closed disc. -/
theorem norm_rectangleWindowChart_le (h d : ℝ) (a : Fin 4) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    ‖rectangleWindowChart h d a w‖ ≤ 1 := by
  fin_cases a
  exacts [norm_stripMap_le hw.1 hw.2, norm_vertexChart_le _ _ hw, norm_vertexChart_le _ _ hw,
    norm_stripMap_le hw.1 hw.2]

/-- The open strip goes into the open disc. -/
theorem norm_rectangleWindowChart_lt (h d : ℝ) (a : Fin 4) {w : ℂ} (hw : w.re ∈ Ioo (0 : ℝ) 1) :
    ‖rectangleWindowChart h d a w‖ < 1 := by
  fin_cases a
  exacts [norm_stripMap_lt hw.1 hw.2, norm_vertexChart_lt _ _ hw, norm_vertexChart_lt _ _ hw,
    norm_stripMap_lt hw.1 hw.2]

/-- The edges go to the circle. -/
theorem norm_rectangleWindowChart_eq_one (h d : ℝ) (a : Fin 4) {w : ℂ}
    (hw : w.re = 0 ∨ w.re = 1) : ‖rectangleWindowChart h d a w‖ = 1 := by
  have hre : w.re ∈ Icc (0 : ℝ) 1 := by rcases hw with e | e <;> simp [e]
  have h1 : ‖stripMap w‖ = 1 := by
    rcases hw with e | e
    · refine (norm_stripMap_le hre.1 hre.2).antisymm (not_lt.1 fun hlt => ?_)
      have := re_stripInv_pos hlt
      rw [stripInv_stripMap hre, e] at this
      exact this.false
    · exact norm_stripMap_of_re_eq_one e
  have hv : ∀ c δ : ℝ, ‖vertexChart c δ w‖ = 1 := fun c δ => by
    refine (norm_vertexChart_le c δ hre).antisymm (not_lt.1 fun hlt => ?_)
    set z : closedBall (0 : ℂ) 1 := ⟨stripMap w, StripDisc.stripMap_mem_closedBall hre⟩
    have hm := vertexMove_stripMap c δ hre (z := z) rfl
    have := norm_vertexBack_lt c δ (z := vertexMove c δ z) (hm ▸ hlt)
    rw [vertexBack_vertexMove] at this
    exact this.ne h1
  fin_cases a
  exacts [h1, hv _ _, hv _ _, h1]

/-- They are holomorphic on the closed strip. -/
theorem differentiableAt_rectangleWindowChart (h d : ℝ) (a : Fin 4) {w : ℂ}
    (hw : w.re ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℂ (rectangleWindowChart h d a) w := by
  have h1 : DifferentiableAt ℂ stripMap w := (hasDerivAt_stripMap
    (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2)).differentiableAt
  fin_cases a
  exacts [h1, differentiableAt_vertexChart _ _ hw, differentiableAt_vertexChart _ _ hw, h1]

/-- They are injective on the closed strip. -/
theorem injOn_rectangleWindowChart (h d : ℝ) (a : Fin 4) :
    InjOn (rectangleWindowChart h d a) (Complex.re ⁻¹' Icc 0 1) := by
  have h1 : InjOn stripMap (Complex.re ⁻¹' Icc (0 : ℝ) 1) := fun z hz z' hz' e => by
    rw [← stripInv_stripMap hz, ← stripInv_stripMap hz', e]
  have hv : ∀ c δ : ℝ, InjOn (vertexChart c δ) (Complex.re ⁻¹' Icc (0 : ℝ) 1) :=
    fun c δ z hz z' hz' e => by
      set Z : closedBall (0 : ℂ) 1 := ⟨stripMap z, StripDisc.stripMap_mem_closedBall hz⟩
      set Z' : closedBall (0 : ℂ) 1 := ⟨stripMap z', StripDisc.stripMap_mem_closedBall hz'⟩
      have he : vertexMove c δ Z = vertexMove c δ Z' := Subtype.ext <| by
        rw [vertexMove_stripMap c δ hz (z := Z) rfl, vertexMove_stripMap c δ hz' (z := Z') rfl, e]
      have := congrArg (vertexBack c δ) he
      rw [vertexBack_vertexMove, vertexBack_vertexMove] at this
      exact h1 hz hz' (congrArg Subtype.val this)
  fin_cases a
  exacts [h1, hv _ _, hv _ _, h1]

/-- **The windows are eventually apart.**  On compact sets of windows that move to the vertices
and drift apart at each of them, and of the strip without the middle vertices, the charts have
eventually no value in common. -/
theorem eventually_injOn_rectangleWindowChart {h d : ℕ → ℝ} {h₀ d₀ : ℝ}
    (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀) (hd : Tendsto d atTop (𝓝 d₀))
    {ι : Type*} [Finite ι] (va : ι → Fin 4) {c : ℕ → ι → ℝ}
    (hmove : ∀ q, Tendsto (fun n => ![(-1 : ℝ), -1, -1, 1] (va q) * c n q) atTop atTop)
    (hdrift : ∀ q q', q ≠ q' → va q = va q' →
      Tendsto (fun n => |c n q - c n q'|) atTop atTop)
    {K : Option ι → Set (ℝ × ℝ)} (hK : ∀ o, IsCompact (K o))
    (hKS : ∀ o, K o ⊆ Icc (0 : ℝ) 1 ×ˢ univ) (hK₀ : Disjoint (K none) {(0, 0), (0, h₀)}) :
    ∀ᶠ n in atTop, InjOn
      (fun s : Σ _ : Option ι, ℝ × ℝ => Option.elim s.1 stripMap
        (fun q w => rectangleWindowChart (h n) (d n) (va q) (w + (c n q : ℝ) * I))
        (s.2.1 + s.2.2 * I))
      {s | s.2 ∈ K s.1 ∩ Ioo (0 : ℝ) 1 ×ˢ univ} := by
  set V : Fin 4 → ℂ := fun a => (rectangleVertex h₀ a : ℂ)
  have hVinj : Function.Injective V :=
    Subtype.val_injective.comp (injective_rectangleVertex hh₀)
  -- the core keeps away from the vertices
  set C : Set ℂ := (fun p : ℝ × ℝ => stripMap (p.1 + p.2 * I)) '' K none
  have hsc : ContinuousOn stripMap (Complex.re ⁻¹' Icc (0 : ℝ) 1) := fun w hw =>
    (differentiableAt_rectangleWindowChart 0 0 0 hw).continuousAt.continuousWithinAt
  have hC : IsCompact C := (hK none).image_of_continuousOn
    (hsc.comp (Continuous.continuousOn (by fun_prop))
      fun p hp => by simpa using (hKS none hp).1)
  have hVC : ∀ a, V a ∉ C := by
    rintro a ⟨p, hp, e⟩
    have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Icc (0 : ℝ) 1 := re_coord_mem (hKS none hp)
    fin_cases a
    · exact stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2)
        (by simpa [V, rectangleVertex, endVertex] using e)
    · have e' := congrArg stripInv (show stripMap _ = (heightPoint 0 : ℂ) from e)
      rw [stripInv_stripMap hre, heightPoint, stripInv_stripMap (by simp)] at e'
      exact disjoint_left.1 hK₀ hp (Or.inl (Prod.ext (by simpa using congrArg Complex.re e')
        (by simpa using congrArg Complex.im e')))
    · have e' := congrArg stripInv (show stripMap _ = (heightPoint h₀ : ℂ) from e)
      rw [stripInv_stripMap hre, heightPoint, stripInv_stripMap (by simp)] at e'
      exact disjoint_left.1 hK₀ hp (Or.inr (Prod.ext (by simpa using congrArg Complex.re e')
        (by simpa using congrArg Complex.im e')))
    · exact stripMap_ne_I hre (by simpa [V, rectangleVertex, endVertex] using e)
  -- a distance that tells them apart
  obtain ⟨ρ, ⟨hρC, hρV⟩, hρ⟩ : ∃ ρ : ℝ, ((∀ a, ball (V a) ρ ⊆ Cᶜ) ∧
      ∀ a b, a ≠ b → ρ + ρ < dist (V a) (V b)) ∧ 0 < ρ := by
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) (Eventually.and (Eventually.and ?_ ?_) ?_)
    · refine eventually_all.2 fun a => ?_
      obtain ⟨r, hr, hrC⟩ := Metric.mem_nhds_iff.1 (hC.isClosed.isOpen_compl.mem_nhds (hVC a))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with ρ hρ
      exact (ball_subset_ball (le_of_lt hρ)).trans hrC
    · refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ hne => absurd hab hne
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (half_pos (dist_pos.2 (hVinj.ne hab))))] with ρ hρ _
      linarith [mem_Iio.1 hρ]
    · exact self_mem_nhdsWithin
  obtain ⟨R, hR⟩ := ((isCompact_iUnion hK).image continuous_snd).isBounded.subset_closedBall 0
  obtain ⟨T₁, hT₁⟩ := exists_dist_vertexChart_lt (max (|h₀| + 1) (|d₀| + 1)) (half_pos hρ)
  obtain ⟨T₂, hT₂⟩ : ∃ T, ∀ w : ℂ, w.im ≤ T → dist (stripMap w) (-I) < ρ := by
    have h' := (tendsto_discChart_atBot 1).eventually (ball_mem_nhds _ hρ)
    rw [eventually_comap, eventually_atBot] at h'
    obtain ⟨T, hT⟩ := h'
    exact ⟨T, fun w hw => by simpa [discChart] using hT w.im hw w rfl⟩
  obtain ⟨T₃, hT₃⟩ : ∃ T, ∀ w : ℂ, T ≤ w.im → dist (stripMap w) I < ρ := by
    have h' := (tendsto_discChart_atTop 1).eventually (ball_mem_nhds _ hρ)
    rw [eventually_comap, eventually_atTop] at h'
    obtain ⟨T, hT⟩ := h'
    exact ⟨T, fun w hw => by simpa [discChart] using hT w.im hw w rfl⟩
  have hfar : ∀ᶠ n in atTop, ∀ q,
      R + (|T₁| + |T₂| + |T₃|) < ![(-1 : ℝ), -1, -1, 1] (va q) * c n q :=
    eventually_all.2 fun q => (hmove q).eventually_gt_atTop _
  have hpair : ∀ᶠ n in atTop, ∀ q q', q ≠ q' → va q = va q' → 2 * R < |c n q - c n q'| :=
    eventually_all.2 fun q => eventually_all.2 fun q' => by
      by_cases hq : q = q'
      · exact Eventually.of_forall fun n h' => absurd hq h'
      by_cases hv : va q = va q'
      · exact ((hdrift q q' hq hv).eventually_gt_atTop _).mono fun n h' _ _ => h'
      · exact Eventually.of_forall fun n _ h' => absurd h' hv
  have hvert : ∀ᶠ n in atTop, dist (heightPoint (h n) : ℂ) (heightPoint h₀) < ρ / 2 :=
    Metric.tendsto_nhds.1
      ((continuous_subtype_val.comp continuous_heightPoint).continuousAt.tendsto.comp hh) _
      (half_pos hρ)
  filter_upwards [hfar, hpair, hvert, hh.abs.eventually (gt_mem_nhds (lt_add_one |h₀|)),
    hd.abs.eventually (gt_mem_nhds (lt_add_one |d₀|))] with n hn hn₂ hn₃ hnh hnd
  rintro ⟨o, p⟩ ⟨hp, hpΩ⟩ ⟨o', p'⟩ ⟨hp', hpΩ'⟩ heq
  have hre : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → ∀ s : ℝ,
      ((p.1 : ℂ) + p.2 * I + s * I).re ∈ Icc (0 : ℝ) 1 := fun hp s => by
    simpa using Ioo_subset_Icc_self hp.1
  have hbd : ∀ o {p : ℝ × ℝ}, p ∈ K o → |p.2| ≤ R := fun o p hp => by
    simpa using hR ⟨p, mem_iUnion.2 ⟨o, hp⟩, rfl⟩
  have hnear : ∀ q {p : ℝ × ℝ}, p ∈ K (some q) → p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      dist (rectangleWindowChart (h n) (d n) (va q) (p.1 + p.2 * I + (c n q : ℝ) * I))
        (V (va q)) < ρ := by
    intro q p hp hpΩ
    have hR' := abs_le.1 (hbd _ hp)
    have hq := hn q
    have hT : ∀ T : ℝ, |T| ≤ |T₁| + |T₂| + |T₃| →
        (va q ≠ 3 → p.2 + c n q < -|T|) ∧ (va q = 3 → |T| < p.2 + c n q) := fun T hT => by
      refine ⟨fun hne => ?_, fun e => ?_⟩
      · have : ![(-1 : ℝ), -1, -1, 1] (va q) = -1 := by
          generalize va q = a at hne
          fin_cases a <;> simp at hne ⊢
        rw [this] at hq
        linarith
      · rw [e] at hq
        simp at hq
        linarith
    have h1 : |T₁| ≤ |T₁| + |T₂| + |T₃| := by linarith [abs_nonneg T₂, abs_nonneg T₃]
    have h2 : |T₂| ≤ |T₁| + |T₂| + |T₃| := by linarith [abs_nonneg T₁, abs_nonneg T₃]
    have h3 : |T₃| ≤ |T₁| + |T₂| + |T₃| := by linarith [abs_nonneg T₁, abs_nonneg T₂]
    have him : ((p.1 : ℂ) + p.2 * I + (c n q : ℝ) * I).im = p.2 + c n q := by simp
    have hmax := le_max_left (|h₀| + 1) (|d₀| + 1)
    have hmax' := le_max_right (|h₀| + 1) (|d₀| + 1)
    have hcases : va q = 0 ∨ va q = 1 ∨ va q = 2 ∨ va q = 3 := by
      generalize va q = a
      fin_cases a <;> simp
    rcases hcases with
      e | e | e | e <;> rw [e]
    · simpa [V, rectangleWindowChart, rectangleVertex, endVertex] using hT₂ _
        (him.le.trans (by linarith [(hT T₂ h2).1 (by simp [e]), neg_abs_le T₂]))
    · refine lt_trans (hT₁ 0 0 (le_trans (by simp; positivity) hmax)
        (le_trans (by simp; positivity) hmax') _ (hre hpΩ _) ?_) (half_lt_self hρ)
      exact him.trans_lt (by linarith [(hT T₁ h1).1 (by simp [e]), le_abs_self T₁])
    · refine (dist_triangle _ (heightPoint (h n) : ℂ) _).trans_lt ?_
      have := hT₁ (h n) (d n) (hnh.le.trans hmax) (hnd.le.trans hmax') _ (hre hpΩ (c n q))
        (him.trans_lt (by linarith [(hT T₁ h1).1 (by simp [e]), le_abs_self T₁]))
      simp [V, rectangleWindowChart, rectangleVertex] at this hn₃ ⊢
      linarith
    · simpa [V, rectangleWindowChart, rectangleVertex, endVertex] using hT₃ _
        (by rw [him]; linarith [(hT T₃ h3).2 e, le_abs_self T₃])
  -- a window has no point of the core
  have hcore : ∀ q {p p' : ℝ × ℝ}, p ∈ K none → p' ∈ K (some q) →
      p' ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → stripMap (p.1 + p.2 * I) ≠
        rectangleWindowChart (h n) (d n) (va q) (p'.1 + p'.2 * I + (c n q : ℝ) * I) :=
    fun q p p' hp hp' hpΩ' e =>
      hρC (va q) (mem_ball.2 (hnear q hp' hpΩ')) (e ▸ mem_image_of_mem _ hp)
  have hcoord : ∀ {z z' : ℝ × ℝ}, (z.1 : ℂ) + z.2 * I = z'.1 + z'.2 * I → z = z' := fun e =>
    Prod.ext (by simpa using congrArg Complex.re e) (by simpa using congrArg Complex.im e)
  rcases o with _ | q <;> rcases o' with _ | q'
  · have e := congrArg stripInv heq
    simp only [Option.elim_none] at e
    rw [stripInv_stripMap (re_coord_mem (hKS _ hp)), stripInv_stripMap (re_coord_mem (hKS _ hp'))]
      at e
    obtain rfl := hcoord e
    rfl
  · exact absurd heq (hcore q' hp hp' hpΩ')
  · exact absurd heq.symm (hcore q hp' hp hpΩ)
  · simp only [Option.elim_some] at heq
    have hvv : va q = va q' := by
      by_contra hne
      have := hρV _ _ hne
      have h1 := hnear q hp hpΩ
      rw [heq] at h1
      linarith [dist_triangle_left (V (va q)) (V (va q'))
        (rectangleWindowChart (h n) (d n) (va q') (p'.1 + p'.2 * I + (c n q' : ℝ) * I)),
        hnear q' hp' hpΩ']
    rw [hvv] at heq
    have e := injOn_rectangleWindowChart _ _ _ (hre hpΩ _) (hre hpΩ' _) heq
    have hqq : q = q' := by
      by_contra hne
      have him : p.2 + c n q = p'.2 + c n q' := by simpa using congrArg Complex.im e
      have := hn₂ q q' hne hvv
      rw [show c n q - c n q' = p'.2 - p.2 by linarith] at this
      linarith [abs_sub p'.2 p.2, hbd _ hp, hbd _ hp']
    subst hqq
    obtain rfl := hcoord (add_right_cancel e)
    rfl

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {δ : ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P δ J) {i j k l : Fin N}

include hJ in
/-- A rectangle of the family is holomorphic in the set of the data. -/
theorem isHolomorphicIn_of_rectangle {h : ℝ} (hh : 0 < h)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) h (fun z => J (h, z))
      (diskExtension u)) :
    Bubble.IsHolomorphicIn Δ.nearDiagonal u ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ Δ.nearDiagonal, ∀ v : Fin D.d → ℂ,
        J (h, z) x v = Complex.I • v := by
  have hdom : ∀ z ∈ ball (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 \ rectangleCorners h := fun z hz =>
    ⟨ball_subset_closedBall hz, disjoint_left.1 (disjoint_ball_rectangleCorners h) hz⟩
  have hI : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ Δ.nearDiagonal, ∀ v : Fin D.d → ℂ,
      J (h, z) x v = Complex.I • v := fun z hz x hx v =>
    (hJ.nearlySymmetric (h, z) ⟨hh, hdom z hz⟩).2.1 0 (left_mem_Icc.2 zero_le_one) x hx v
  exact ⟨⟨hu.smooth.mono hdom, fun z hz hzV => (hu.holomorphic z hz).trans (hI z hz _ hzV _)⟩, hI⟩

set_option maxHeartbeats 800000 in
include hJ in
/-- **The count.**  With one basepoint the winding of the rectangle of the limit, those of the
discs in the windows at the four vertices and the numbers of points of concentration sum to at
most the winding of the rectangles. -/
theorem winding_add_sum_le_of_bubbledRectangle [Subsingleton (Fin D.k)] (m : Fin D.k)
    {h d : ℕ → ℝ} {h₀ d₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀) (hpos : ∀ n, 0 < h n)
    (hd : Tendsto d atTop (𝓝 d₀))
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) (h n) (fun z => J (h n, z))
      (diskExtension (u n)))
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) h₀ (fun z => J (h₀, z))
      (diskExtension U))
    {W : Type*} [NormedAddCommGroup W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : Topology.IsInducing e) {F : Set (closedBall (0 : ℂ) 1)}
    (hF : Δ.IsBubbledRectangle e u h₀ U F)
    {m₀ m₁ m₂ m₃ : ℕ} {c₀ : ℕ → Fin m₀ → ℝ} {c₁ : ℕ → Fin m₁ → ℝ} {c₂ : ℕ → Fin m₂ → ℝ}
    {c₃ : ℕ → Fin m₃ → ℝ} {B₀ : Fin m₀ → Set (ℝ × ℝ)} {B₁ : Fin m₁ → Set (ℝ × ℝ)}
    {B₂ : Fin m₂ → Set (ℝ × ℝ)} {B₃ : Fin m₃ → Set (ℝ × ℝ)}
    {a₀ b₀ : Fin m₀ → SymmetricProductSpace D.Surface D.d}
    {a₁ b₁ : Fin m₁ → SymmetricProductSpace D.Surface D.d}
    {a₂ b₂ : Fin m₂ → SymmetricProductSpace D.Surface D.d}
    {a₃ b₃ : Fin m₃ → SymmetricProductSpace D.Surface D.d}
    {w₀ : Fin m₀ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {w₁ : Fin m₁ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {w₂ : Fin m₂ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {w₃ : Fin m₃ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (h₀' : Δ.IsEndWindows (range D.w) e i j 1 (-1) u c₀ B₀ a₀ b₀ w₀)
    (h₁' : Δ.IsEndWindows (range D.w) e j k 1 (-1) (fun n => (u n).comp (vertexMove 0 0))
      c₁ B₁ a₁ b₁ w₁)
    (h₂' : Δ.IsEndWindows (range D.w) e k l 1 (-1) (fun n => (u n).comp (vertexMove (h n) (d n)))
      c₂ B₂ a₂ b₂ w₂)
    (h₃' : Δ.IsEndWindows (range D.w) e i l 1 1 u c₃ B₃ a₃ b₃ w₃)
    {M Mc : ℤ} {M₀ : Fin m₀ → ℤ} {M₁ : Fin m₁ → ℤ} {M₂ : Fin m₂ → ℤ} {M₃ : Fin m₃ → ℤ}
    (hM : ∀ᶠ p in 𝓝 (D.w m), ∀ n,
      HasDiscWinding SymmetricProductSpace.mk p (diskExtension (u n)) M)
    (hMc : ∀ᶠ p in 𝓝 (D.w m), HasDiscWinding SymmetricProductSpace.mk p (diskExtension U) Mc)
    (hM₀ : ∀ q, ∀ᶠ p in 𝓝 (D.w m),
      HasDiscWinding SymmetricProductSpace.mk p (diskExtension (w₀ q)) (M₀ q))
    (hM₁ : ∀ q, ∀ᶠ p in 𝓝 (D.w m),
      HasDiscWinding SymmetricProductSpace.mk p (diskExtension (w₁ q)) (M₁ q))
    (hM₂ : ∀ q, ∀ᶠ p in 𝓝 (D.w m),
      HasDiscWinding SymmetricProductSpace.mk p (diskExtension (w₂ q)) (M₂ q))
    (hM₃ : ∀ q, ∀ᶠ p in 𝓝 (D.w m),
      HasDiscWinding SymmetricProductSpace.mk p (diskExtension (w₃ q)) (M₃ q)) :
    Mc + F.ncard + ∑ q, (M₀ q + (B₀ q).ncard) + ∑ q, (M₁ q + (B₁ q).ncard) +
      ∑ q, (M₂ q + (B₂ q).ncard) + ∑ q, (M₃ q + (B₃ q).ncard) ≤ M := by
  classical
  obtain ⟨hV, -, -, -⟩ := Δ.data_conditions
  obtain ⟨G₀, hGo, hwG, hGoff, hGcomp, hGV, -, -⟩ := Δ.exists_nhds_marked (Δ.w_mem m)
  let ι := Fin m₀ ⊕ Fin m₁ ⊕ Fin m₂ ⊕ Fin m₃
  set va : ι → Fin 4 := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2)
    fun _ => 3)) with hva
  set c : ℕ → ι → ℝ := fun n => Sum.elim (c₀ n) (Sum.elim (c₁ n) (Sum.elim (c₂ n) (c₃ n))) with hc
  set v : Option ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun o => o.elim U (Sum.elim w₀ (Sum.elim w₁ (Sum.elim w₂ w₃))) with hv
  set Mo : Option ι → ℤ :=
    fun o => o.elim Mc (Sum.elim M₀ (Sum.elim M₁ (Sum.elim M₂ M₃))) with hMo
  set coord : closedBall (0 : ℂ) 1 → ℝ × ℝ := fun z => ((stripInv z).re, (stripInv z).im)
  set B : Option ι → Set (ℝ × ℝ) :=
    fun o => o.elim (coord '' F) (Sum.elim B₀ (Sum.elim B₁ (Sum.elim B₂ B₃))) with hBdef
  set X : Option ι → Set (ℝ × ℝ) := fun o => o.elim {(0, 0), (0, h₀)} fun _ => ∅ with hX
  set Φ : ℕ → Option ι → ℂ → ℂ := fun n o => o.elim stripMap
    fun q w => rectangleWindowChart (h n) (d n) (va q) (w + (c n q : ℝ) * I) with hΦ
  -- a common open set for all the windings
  obtain ⟨G₁, hG₁, hG₁o, hwG₁⟩ := _root_.eventually_nhds_iff.1
    (hM.and (show ∀ᶠ p in 𝓝 (D.w m), ∀ o,
      HasDiscWinding SymmetricProductSpace.mk p (diskExtension (v o)) (Mo o) from
        eventually_all.2 fun o => by
          rcases o with _ | q | q | q | q
          exacts [hMc, hM₀ q, hM₁ q, hM₂ q, hM₃ q]))
  have hoff : ∀ p ∈ G₀ ∩ G₁, ∀ a x, x ∈ torus (range ∘ D.curve a) → p ∉ points x :=
    fun p hp a x hx => notMem_points_of_mem_torus (D.notMem_circle (hGoff p hp.1) a) hx
  have hbdry : ∀ {h' : ℝ} {f : ℂ → SymmetricProductSpace D.Surface D.d},
      IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) h' (fun z => J (h', z)) f →
      ∀ z : ℂ, ‖z‖ = 1 → ∃ a, f z ∈ torus (range ∘ D.curve a) := fun hf z hz => by
    rcases hf.mem_edge hz with ((h' | h') | h') | h'
    exacts [⟨i, h'⟩, ⟨j, h'⟩, ⟨k, h'⟩, ⟨l, h'⟩]
  have hwbd : ∀ (o : Option ι) (z : ℂ), ‖z‖ = 1 →
      ∃ a, diskExtension (v o) z ∈ torus (range ∘ D.curve a) := by
    intro o z hz
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    have key : ∀ {a b : Fin N} {x y : SymmetricProductSpace D.Surface D.d}
        {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
        IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) x y w →
        ∃ a, diskExtension w z ∈ torus (range ∘ D.curve a) := fun hw => by
      rw [diskExtension, dif_pos hzb]
      rcases le_total 0 z.re with hre | hre
      exacts [⟨_, hw.2.2.1 ⟨z, hzb⟩ hz hre⟩, ⟨_, hw.2.2.2 ⟨z, hzb⟩ hz hre⟩]
    rcases o with _ | q | q | q | q
    exacts [hbdry hU z hz, key (h₀'.whitney q), key (h₁'.whitney q), key (h₂'.whitney q),
      key (h₃'.whitney q)]
  -- the count on each divisor
  have hcount : ∀ n, ∀ p ∈ G₀ ∩ G₁,
      {z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension (u n) z)}.Finite ∧
        ({z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension (u n) z)}.ncard : ℤ) ≤ M := by
    intro n p hp
    obtain ⟨hhol, hI⟩ := Δ.isHolomorphicIn_of_rectangle hJ (hpos n) (hu n)
    obtain ⟨S, hS, hSl, hSw⟩ := (hG₁ p hp.2).1 n
    refine Polygon.finite_and_ncard_le_of_hasWinding hV ?_ hI hhol.contMDiffOn
      (fun z hz _ => (hu n).holomorphic z hz) (fun z hz => ?_) hS hSl hSw
    · rintro _ ⟨t, ht, rfl⟩
      exact hGV p hp.1 t ht
    · rintro ⟨t, ⟨r, hr⟩, ht⟩
      obtain ⟨a, ha⟩ := hbdry (hu n) z hz
      rw [diskExtension, dif_pos z.2] at ha
      exact hoff p hp a _ ha (ht ▸ SymmetricProductSpace.mem_points_mk.2 ⟨r, hr⟩)
  -- the limits and the convergence
  have hvform : ∀ o (z : ℝ × ℝ), diskExtension (v o) (stripMap (z.1 + z.2 * I)) =
      stripForm (v o) z := fun o z => rfl
  have hreS : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s : ℝ,
      ((z.1 : ℂ) + z.2 * I + s * I).re ∈ Icc (0 : ℝ) 1 := fun z hz s => by simpa using hz.1
  have hends : ∀ n (q : ι), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      diskExtension (u n) (Φ n (some q) (z.1 + z.2 * I)) = Bubble.shiftTime (cornerForm 1
        (diskExtension ((![u n, (u n).comp (vertexMove 0 0),
          (u n).comp (vertexMove (h n) (d n)), u n] : Fin 4 → C(closedBall (0 : ℂ) 1,
            SymmetricProductSpace D.Surface D.d)) (va q)))) (c n q) z := by
    intro n q z hz
    have hz' : (z.1, z.2 + c n q) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hz.1, mem_univ _⟩
    simp only [hΦ, Option.elim_some, Bubble.shiftTime, rectangleWindowChart]
    generalize va q = a
    fin_cases a
    · simp [cornerForm, discChart, add_mul, add_assoc]
    · simp [cornerForm_comp_vertexMove (u n) 0 0 hz', vertexForm, add_mul, add_assoc]
    · simp [cornerForm_comp_vertexMove (u n) (h n) (d n) hz', vertexForm, add_mul, add_assoc]
    · simp [cornerForm, discChart, add_mul, add_assoc]
  have hFmem : ∀ z ∈ F, (z : ℂ) ≠ -I ∧ (z : ℂ) ≠ I := fun z hz =>
    ⟨fun e => hF.notMem_vertex z hz ⟨0, Subtype.ext (by simp [rectangleVertex, endVertex, e])⟩,
      fun e => hF.notMem_vertex z hz ⟨3, Subtype.ext (by simp [rectangleVertex, endVertex, e])⟩⟩
  have hback : ∀ z ∈ F, stripMap ((coord z).1 + (coord z).2 * I) = z := fun z hz => by
    simp only [coord, re_add_im]
    exact stripMap_stripInv_of_ne (mem_closedBall_zero_iff.1 z.2) (hFmem z hz).1 (hFmem z hz).2
  have hncard : (coord '' F).ncard = F.ncard := InjOn.ncard_image fun z hz z' hz' e =>
    Subtype.ext (by rw [← hback z hz, ← hback z' hz', e])
  have hcoordS : ∀ z ∈ F, coord z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) \ X none := fun z hz => by
    refine ⟨⟨re_stripInv_mem (mem_closedBall_zero_iff.1 z.2) (hFmem z hz).1 (hFmem z hz).2,
      mem_univ _⟩, fun hX' => hF.notMem_vertex z hz ?_⟩
    have hb := hback z hz
    rcases hX' with e | e <;> rw [e] at hb
    · exact ⟨1, Subtype.ext (by simpa [rectangleVertex, heightPoint] using hb)⟩
    · exact ⟨2, Subtype.ext (by simpa [rectangleVertex, heightPoint] using hb)⟩
  -- the projection of the strip to the disc
  set π' : ℝ × ℝ → closedBall (0 : ℂ) 1 := fun z =>
    ⟨stripMap ((projIcc (0 : ℝ) 1 zero_le_one z.1 : ℝ) + z.2 * I),
      StripDisc.stripMap_mem_closedBall (by simp)⟩
  have hπ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (π' z : ℂ) = stripMap (z.1 + z.2 * I) :=
    fun z hz => by simp [π', projIcc_of_mem zero_le_one hz.1]
  have hscont : ContinuousOn stripMap (Complex.re ⁻¹' Icc (0 : ℝ) 1) := fun w hw =>
    (differentiableAt_rectangleWindowChart 0 0 0 hw).continuousAt.continuousWithinAt
  have hπc : Continuous π' := by
    refine Continuous.subtype_mk (hscont.comp_continuous (by fun_prop) fun z => ?_) _
    simp
  have hsum := Δ.sum_winding_add_le_of_charts (b := M.toNat) (hGo.inter hG₁o) ⟨hwG, hwG₁⟩
    (inter_subset_left.trans hGcomp) (fun p hp => hGV p hp.1) he
    (fun n => (Δ.isHolomorphicIn_of_rectangle hJ (hpos n) (hu n)).1)
    (fun n z hz p hp => (hbdry (hu n) z hz).elim fun a ha => hoff p hp a _ ha)
    (fun n p hp => ⟨(hcount n p hp).1, Int.ofNat_le.1
      ((hcount n p hp).2.trans (Int.self_le_toNat M))⟩)
    (Φ := Φ) (fun n o => ?_) (fun n o => ?_) (fun n o w hw => ?_) (fun n o => ?_) (fun n o => ?_)
    (fun n o => ?_) (X := X) (B := B) (fun o => ?_) (fun o => ?_) (fun o => ?_) (fun o => ?_)
    (g := fun o z => diskExtension (v o) (stripMap (z.1 + z.2 * I))) (fun o => ?_) (fun o => ?_)
    (fun K hK hKX => ?_) (v := v) (fun o => ?_) (fun o z hz => ?_) (fun o z hz p hp => ?_)
    (m := Mo) (fun o p hp => (hG₁ p hp.2).2 o) (Ψ := fun _ => stripMap) (fun _ => ?_)
    fun o z _ => rfl
  · -- reading off the sum
    have hall : ∀ o, {z ∈ B o | Δ.MeetsNear (D.w m)
        (fun n y => diskExtension (u n) (Φ n o (y.1 + y.2 * I))) z} = B o := by
      intro o
      refine sep_eq_self_iff_mem_true.2 ?_
      rcases o with _ | q
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨m', hm'⟩ := hF.meets z hz
        rw [Subsingleton.elim m' m] at hm'
        have hfun : (fun n => cornerForm 1 (diskExtension (u n))) = fun n (y : ℝ × ℝ) =>
            diskExtension (u n) (Φ n none (y.1 + y.2 * I)) := by
          funext n y
          simp [hΦ, cornerForm, discChart]
        rw [hfun] at hm'
        exact hm'
      · intro z hz P' hP' hne δ' hδ'
        have hex : ∃ w' ∈ range D.w, Δ.MeetsNear w' (fun n => Bubble.shiftTime (cornerForm 1
            (diskExtension ((![u n, (u n).comp (vertexMove 0 0),
              (u n).comp (vertexMove (h n) (d n)), u n] : Fin 4 → C(closedBall (0 : ℂ) 1,
                SymmetricProductSpace D.Surface D.d)) (va q)))) (c n q)) z := by
          rcases q with q | q | q | q
          exacts [h₀'.meets q z hz, h₁'.meets q z hz, h₂'.meets q z hz, h₃'.meets q z hz]
        obtain ⟨_, ⟨m', rfl⟩, hm'⟩ := hex
        rw [Subsingleton.elim m' m] at hm'
        filter_upwards [hm' P' hP' hne δ' hδ'] with n hn
        obtain ⟨y, hy, p, hp, hpy⟩ := hn
        exact ⟨y, hy, p, hp, by rwa [hends n q y hy.2]⟩
    have hM0 : 0 ≤ M := (Nat.cast_nonneg _).trans (hcount 0 (D.w m) ⟨hwG, hwG₁⟩).2
    rw [Int.toNat_of_nonneg hM0, Finset.sum_congr rfl fun o _ => by rw [hall o],
      Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
    simp only [hMo, hBdef, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr,
      hncard] at hsum
    linarith
  · rcases o with _ | q
    · exact hscont
    · refine ContinuousOn.comp (g := rectangleWindowChart (h n) (d n) (va q))
        (t := Complex.re ⁻¹' Icc 0 1)
        (fun w hw =>
          (differentiableAt_rectangleWindowChart _ _ _ hw).continuousAt.continuousWithinAt)
        (Continuous.continuousOn (by fun_prop)) fun w hw => by simpa using hw
  · intro w hw
    rcases o with _ | q
    · exact StripDisc.stripMap_mem_closedBall hw
    · exact mem_closedBall_zero_iff.2 (norm_rectangleWindowChart_le _ _ _ (by simpa using hw))
  · rcases o with _ | q
    · exact norm_rectangleWindowChart_eq_one 0 0 0 hw
    · exact norm_rectangleWindowChart_eq_one _ _ _ (by simpa using hw)
  · intro w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases o with _ | q
    · exact differentiableAt_rectangleWindowChart 0 0 0 (Ioo_subset_Icc_self hw)
    · exact (differentiableAt_rectangleWindowChart _ _ _
        (by simpa using Ioo_subset_Icc_self hw)).comp (f := fun w => w + (c n q : ℝ) * I) w
        (by fun_prop)
  · intro w hw
    rcases o with _ | q
    · exact mem_ball_zero_iff.2 (norm_stripMap_lt hw.1 hw.2)
    · exact mem_ball_zero_iff.2 (norm_rectangleWindowChart_lt _ _ _ (by simpa using hw))
  · intro w hw w' hw' e
    rcases o with _ | q
    · exact injOn_rectangleWindowChart 0 0 0 (Ioo_subset_Icc_self hw : w.re ∈ Icc (0 : ℝ) 1)
        (Ioo_subset_Icc_self hw' : w'.re ∈ Icc (0 : ℝ) 1) e
    · exact add_right_cancel (injOn_rectangleWindowChart (h n) (d n) (va q)
        (by simpa using Ioo_subset_Icc_self hw) (by simpa using Ioo_subset_Icc_self hw') e)
  · rcases o with _ | q <;> simp [hX]
  · rcases o with _ | q <;> simp [hX, disjoint_left]
  · rcases o with _ | q | q | q | q
    exacts [hF.finite.image _, h₀'.finite q, h₁'.finite q, h₂'.finite q, h₃'.finite q]
  · rcases o with _ | q | q | q | q
    · exact image_subset_iff.2 hcoordS
    all_goals simp only [hBdef, hX, Option.elim_some, Sum.elim_inl, Sum.elim_inr, sdiff_empty]
    exacts [h₀'.subset q, h₁'.subset q, h₂'.subset q, h₃'.subset q]
  · exact (StripDisc.continuousOn_diskExtension.comp (hscont.comp
      (Continuous.continuousOn (by fun_prop)) fun z hz => by simpa using hz.1)
      fun z hz => StripDisc.stripMap_mem_closedBall (by simpa using hz.1)).mono sdiff_subset
  · rcases o with _ | q
    · refine ((hF.tendsto.comp π' (fun z hz => ?_) hπc.continuousOn).congr ?_).congr_right ?_
      · simp only [hX, hBdef, Option.elim_none, Set.mem_sdiff, Set.mem_union] at hz ⊢
        have hzS := hz.1
        have hre : ((z.1 : ℂ) + z.2 * I).re ∈ Icc (0 : ℝ) 1 := re_coord_mem hzS
        refine ⟨?_, fun hzF => hz.2 (Or.inl ⟨_, hzF, ?_⟩)⟩
        · rintro ⟨a, ha⟩
          have e := congrArg Subtype.val ha
          rw [hπ z hzS] at e
          fin_cases a
          · exact stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2)
              (by simpa [rectangleVertex, endVertex] using e.symm)
          · have e' := congrArg stripInv (show (heightPoint 0 : ℂ) = stripMap _ from e)
            rw [stripInv_stripMap hre, heightPoint, stripInv_stripMap (by simp)] at e'
            exact hz.2 (Or.inr (Or.inl (Prod.ext (by simpa using (congrArg Complex.re e').symm)
              (by simpa using (congrArg Complex.im e').symm))))
          · have e' := congrArg stripInv (show (heightPoint h₀ : ℂ) = stripMap _ from e)
            rw [stripInv_stripMap hre, heightPoint, stripInv_stripMap (by simp)] at e'
            exact hz.2 (Or.inr (Or.inr (Prod.ext (by simpa using (congrArg Complex.re e').symm)
              (by simpa using (congrArg Complex.im e').symm))))
          · exact stripMap_ne_I hre (by simpa [rectangleVertex, endVertex] using e.symm)
        · simp [coord, hπ z hzS, stripInv_stripMap hre]
      · intro n z hz
        simp only [Function.comp_apply, hΦ, Option.elim_none]
        rw [← hπ z hz.1, StripDisc.diskExtension_apply (π' z).2]
      · intro z hz
        simp only [Function.comp_apply, hv, Option.elim_none]
        rw [← hπ z hz.1, StripDisc.diskExtension_apply (π' z).2]
    · have hlim : TendstoLocallyUniformlyOn (fun n z => e (Bubble.shiftTime (cornerForm 1
          (diskExtension ((![u n, (u n).comp (vertexMove 0 0),
            (u n).comp (vertexMove (h n) (d n)), u n] : Fin 4 → C(closedBall (0 : ℂ) 1,
              SymmetricProductSpace D.Surface D.d)) (va q)))) (c n q) z))
          (fun z => e (stripForm (v (some q)) z)) atTop
          (Icc (0 : ℝ) 1 ×ˢ univ \ B (some q)) := by
        rcases q with q | q | q | q
        exacts [h₀'.tendsto q, h₁'.tendsto q, h₂'.tendsto q, h₃'.tendsto q]
      have hXq : X (some q) = ∅ := rfl
      rw [hXq, union_empty]
      refine (hlim.congr fun n z hz => ?_).congr_right fun z _ => ?_
      · exact congrArg e (hends n q z hz.1).symm
      · exact congrArg e (hvform _ z).symm
  · refine eventually_injOn_rectangleWindowChart hh hh₀ hd va (fun q => ?_) (fun q q' hne hq => ?_)
      hK (fun o => (hKX o).trans sdiff_subset) (disjoint_left.2 fun z hz => (hKX none hz).2)
    · rcases q with q | q | q | q
      exacts [h₀'.moves q, h₁'.moves q, h₂'.moves q, h₃'.moves q]
    · rcases q with q | q | q | q <;> rcases q' with q' | q' | q' | q' <;>
        simp [hva] at hq
      exacts [h₀'.drift q q' fun e => hne (by rw [e]), h₁'.drift q q' fun e => hne (by rw [e]),
        h₂'.drift q q' fun e => hne (by rw [e]), h₃'.drift q q' fun e => hne (by rw [e])]
  · rcases o with _ | q | q | q | q
    exacts [(Δ.isHolomorphicIn_of_rectangle hJ hh₀ hU).1, h₀'.holo q, h₁'.holo q, h₂'.holo q,
      h₃'.holo q]
  · obtain ⟨a, ha⟩ := hwbd o z hz
    exact Δ.nodup_points_of_mem_torus ha
  · obtain ⟨a, ha⟩ := hwbd o z hz
    exact hoff p hp a _ ha
  · refine ⟨fun w hw => mem_ball_zero_iff.2 (norm_stripMap_lt hw.1 hw.2),
      (injOn_rectangleWindowChart 0 0 0).mono (preimage_mono Ioo_subset_Icc_self), fun w hw => ?_⟩
    have hw' := mem_ball_zero_iff.1 hw
    exact ⟨stripInv w, ⟨re_stripInv_pos hw', re_stripInv_lt_one hw'⟩, stripMap_stripInv hw'⟩

end MultiAnalyticData

end FloerAnalysis

end
