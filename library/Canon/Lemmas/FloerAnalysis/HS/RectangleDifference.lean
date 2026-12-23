/-
Two classes of rectangles with equal jumps on the two middle families differ by a class of discs.
-/
import Canon.Lemmas.FloerAnalysis.HS.ArcMatching
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDiscIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMultiplicity

/-!
# Differences of classes of rectangles

With its upper left vertex at `-1` a rectangle is a triangle whose second edge runs on the two
middle families.  So let two classes of rectangles have the same first three vertices and jump
equally across each curve of the second and of the third family at one point.  Then a class of
discs on the first and last families joins their last vertices, with the differences of their
indices and windings as index and multiplicities.

## Main definitions

* `FloerAnalysis.HS.IsRectangleMultiplicities`: the windings of a class at the points off the four
  families.

## Main results

* `FloerAnalysis.HS.exists_middle_lifts`: the jumps across the middle families are the passages
  on the middle edges.
* `FloerAnalysis.HS.exists_rectangle_difference`: the class of discs.
-/

noncomputable section

open Set Metric HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.ClassMaslov
open scoped Manifold ContDiff Real unitInterval

namespace FloerAnalysis.HS

section Edges

variable {l : ℝ} (hl : -1 < l ∧ l < 0)

include hl

/-- The times of a rectangle with upper left vertex `-1`. -/
theorem rectangleTimes_zero_spec :
    π < π - Real.arcsin l ∧ π - Real.arcsin l < 3 * π / 2 ∧
      Real.sin (π - Real.arcsin l) = l ∧ π - Real.arcsin 0 = π := by
  have h1 := Real.arcsin_lt_zero.2 hl.2
  have h2 := Real.neg_pi_div_two_lt_arcsin.2 hl.1
  refine ⟨lt_sub_iff_add_lt.2 (add_lt_of_le_of_neg le_rfl h1), by linarith, ?_, by simp⟩
  rw [Real.sin_pi_sub, Real.sin_arcsin hl.1.le (by linarith [hl.2])]

/-- The points of the two open middle edges. -/
theorem im_of_mem_middle {s : ℝ} :
    (s ∈ Ioo π (π - Real.arcsin l) →
      (Complex.exp (s * Complex.I)).re < 0 ∧ l < (Complex.exp (s * Complex.I)).im ∧
        (Complex.exp (s * Complex.I)).im < 0) ∧
    (s ∈ Ioo (π - Real.arcsin l) (3 * π / 2) →
      (Complex.exp (s * Complex.I)).re < 0 ∧ -1 < (Complex.exp (s * Complex.I)).im ∧
        (Complex.exp (s * Complex.I)).im < l) := by
  obtain ⟨h1, h2, h3, -⟩ := rectangleTimes_zero_spec hl
  have hre : ∀ s ∈ Ioo π (3 * π / 2), Real.cos s < 0 := fun s hs =>
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hs.1, Real.pi_pos]) (by linarith [hs.2])
  have hanti : ∀ s t : ℝ, π ≤ s → s < t → t ≤ 3 * π / 2 → Real.sin t < Real.sin s := by
    intro s t hs hst ht
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := s - π) (y := t - π)
      (by linarith [Real.pi_pos]) (by linarith) (sub_lt_sub_right hst _)
    rw [Real.sin_sub_pi, Real.sin_sub_pi] at this
    linarith
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  refine ⟨fun hs => ⟨hre s ⟨hs.1, hs.2.trans h2⟩, ?_, ?_⟩,
    fun hs => ⟨hre s ⟨h1.trans hs.1, hs.2⟩, ?_, ?_⟩⟩
  · have := hanti s _ hs.1.le hs.2 h2.le
    rwa [h3] at this
  · have := hanti π s le_rfl hs.1 (hs.2.trans h2).le
    rwa [Real.sin_pi] at this
  · have := hanti s _ (h1.trans hs.1).le hs.2 le_rfl
    rwa [show (3 * π / 2) = π + π / 2 by ring, Real.sin_add, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi, zero_mul, zero_add, neg_one_mul] at this
  · have := hanti _ s h1.le hs.1 hs.2.le
    rwa [h3] at this

omit hl

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Te : Set X} {x y z v : X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- Such a rectangle is a triangle on the union of the middle tori. -/
theorem isWhitneyTriangle_of_boundaryIn
    (hu : BoundaryIn (rectangleBoundary l 0 Ta Tb Tc Te x y z v) u) :
    IsWhitneyTriangle Ta (Tb ∪ Tc) Te x z v u := by
  refine ⟨fun w hw => (hu w (by simp [hw])).1 hw, fun w hw => ?_, fun w hw => ?_,
    fun w hn hr => (hu w hn).2.2.2.2.1 hr, fun w hn hr hi => ?_,
    fun w hn hr hi => (hu w hn).2.2.2.2.2.2.2 hr hi⟩
  · exact (hu w (by simp [hw])).2.2.1 (by simp [hw]) (by simp [hw])
  · exact (hu w (by simp [hw])).2.2.2.1 hw
  · rcases le_total (w : ℂ).im l with h | h
    · exact Or.inl ((hu w hn).2.2.2.2.2.1 hr h)
    · exact Or.inr ((hu w hn).2.2.2.2.2.2.1 hr h hi)

end Edges

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {x y z v v' : SymmetricProductSpace S d} {l : ℝ}

/-- The function gives the windings of a class of rectangles at the points off the four
families. -/
def IsRectangleMultiplicities (a b c e : Fin d → Circle → S)
    (R : RectangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (torus (range ∘ e)) x y z v) (f : S → ℤ) : Prop :=
  ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
    (∀ k, w ∉ range (e k)) → HasRectangleWinding w R (f w)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A lift moved by turns to start at another one of the same start ends at the same point when
some point is passed equally often. -/
theorem exists_shifted_lift (hc : Function.Injective fun s : Fin d → Circle =>
      SymmetricProductSpace.mk fun k => c k (s k))
    {u u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {α β : ℝ} (hαβ : α ≤ β)
    {V W : Fin d → ℝ → ℝ} (hV : IsBoundaryLift c u α β V) (hW : IsBoundaryLift c u₀ α β W)
    (hα : diskExtension u (Complex.exp (α * Complex.I)) =
      diskExtension u₀ (Complex.exp (α * Complex.I)))
    (hβ : diskExtension u (Complex.exp (β * Complex.I)) =
      diskExtension u₀ (Complex.exp (β * Complex.I)))
    (hcount : ∀ k, ∃ θ, crossCount θ (V k α) (V k β) = crossCount θ (W k α) (W k β)) :
    ∃ W', IsBoundaryLift c u₀ α β W' ∧ ∀ k, W' k α = V k α ∧ W' k β = V k β := by
  have hexp : ∀ s ∈ Icc α β, diskExtension u (Complex.exp (s * Complex.I)) =
      diskExtension u₀ (Complex.exp (s * Complex.I)) →
        ∀ k, Circle.exp (V k s) = Circle.exp (W k s) := fun s hs he =>
    congrFun (hc ((hV.2 s hs).trans (he.trans (hW.2 s hs).symm)))
  refine ⟨fun k s => W k s + (V k α - W k α),
    ⟨fun k => (hW.1 k).add continuousOn_const, fun s hs => ?_⟩,
    fun k => ⟨add_sub_cancel _ _, ?_⟩⟩
  · rw [← hW.2 s hs]
    refine congrArg SymmetricProductSpace.mk (funext fun k => congrArg (c k) ?_)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hexp α (left_mem_Icc.2 hαβ) hα k)
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  · obtain ⟨θ, hθ⟩ := hcount k
    have := sub_eq_of_crossCount (hexp α (left_mem_Icc.2 hαβ) hα k)
      (hexp β (right_mem_Icc.2 hαβ) hβ k) hθ
    linarith

variable (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
  (hc : CurveFamily.IsCurveFamily c) (he : CurveFamily.IsCurveFamily e)
  (hl : -1 < l ∧ l < 0)

include hb hc hl in
omit [Nonempty S] in
/-- A rectangle is homotopic through rectangles to one that agrees on the two middle edges with
another one with the same first three vertices, when the angles of the two pass some point
equally often on each of these edges. -/
theorem exists_homotopicWith_eq_on_middle
    {u u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : BoundaryIn (rectangleBoundary l 0 (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) (torus (range ∘ e)) x y z v) u)
    (hu₀ : BoundaryIn (rectangleBoundary l 0 (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) (torus (range ∘ e)) x y z v') u₀)
    {Vb Wb Vc Wc : Fin d → ℝ → ℝ}
    (hVb : IsBoundaryLift b u (π - Real.arcsin l) (3 * π / 2) Vb)
    (hWb : IsBoundaryLift b u₀ (π - Real.arcsin l) (3 * π / 2) Wb)
    (hVc : IsBoundaryLift c u π (π - Real.arcsin l) Vc)
    (hWc : IsBoundaryLift c u₀ π (π - Real.arcsin l) Wc)
    (hcb : ∀ k, ∃ θ, crossCount θ (Vb k (π - Real.arcsin l)) (Vb k (3 * π / 2)) =
      crossCount θ (Wb k (π - Real.arcsin l)) (Wb k (3 * π / 2)))
    (hcc : ∀ k, ∃ θ, crossCount θ (Vc k π) (Vc k (π - Real.arcsin l)) =
      crossCount θ (Wc k π) (Wc k (π - Real.arcsin l))) :
    ∃ u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      BoundaryIn (rectangleBoundary l 0 (torus (range ∘ a)) (torus (range ∘ b))
        (torus (range ∘ c)) (torus (range ∘ e)) x y z v) u' ∧
      u.HomotopicWith u' (BoundaryIn (rectangleBoundary l 0 (torus (range ∘ a))
        (torus (range ∘ b)) (torus (range ∘ c)) (torus (range ∘ e)) x y z v)) ∧
      ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 → (w : ℂ).re ≤ 0 → (w : ℂ).im ≤ 0 →
        u' w = u₀ w := by
  obtain ⟨h1, h2, h3, -⟩ := rectangleTimes_zero_spec hl
  set τ := π - Real.arcsin l
  have hmem : ∀ s : ℝ, Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
  have hext : ∀ (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (s : ℝ),
      diskExtension f (Complex.exp (s * Complex.I)) = f ⟨_, hmem s⟩ := fun f s => dif_pos (hmem s)
  have hvert : ∀ {v₁ : SymmetricProductSpace S d}
      {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)},
      BoundaryIn (rectangleBoundary l 0 (torus (range ∘ a)) (torus (range ∘ b))
        (torus (range ∘ c)) (torus (range ∘ e)) x y z v₁) f →
      diskExtension f (Complex.exp ((3 * π / 2 : ℝ) * Complex.I)) = x ∧
        diskExtension f (Complex.exp (τ * Complex.I)) = y ∧
        diskExtension f (Complex.exp (π * Complex.I)) = z := fun {v₁ f} hf => by
    refine ⟨?_, ?_, ?_⟩
    · rw [hext]
      exact (hf _ (Complex.norm_exp_ofReal_mul_I _)).1 exp_three_pi_div_two_mul_I
    · rw [hext]
      refine (hf _ (Complex.norm_exp_ofReal_mul_I _)).2.1 ?_ ?_
      · simp only [Complex.exp_ofReal_mul_I_re]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
      · simp only [Complex.exp_ofReal_mul_I_im, h3]
    · rw [hext]
      exact (hf _ (Complex.norm_exp_ofReal_mul_I _)).2.2.1
        (by simp [Complex.exp_pi_mul_I]) (by simp [Complex.exp_pi_mul_I])
  obtain ⟨hx, hy, hz⟩ := hvert hu
  obtain ⟨hx₀, hy₀, hz₀⟩ := hvert hu₀
  obtain ⟨Wb', hWb', hWbe⟩ := exists_shifted_lift (isClosedEmbedding_mk_curves hb).injective
    h2.le hVb hWb (hy.trans hy₀.symm) (hx.trans hx₀.symm) hcb
  obtain ⟨Wc', hWc', hWce⟩ := exists_shifted_lift (isClosedEmbedding_mk_curves hc).injective
    h1.le hVc hWc (hz.trans hz₀.symm) (hy.trans hy₀.symm) hcc
  obtain ⟨U, hU0, hUoff, hUon⟩ := exists_homotopy_on_arc hb.continuous u h2.le
    (by linarith [Real.pi_pos]) hVb hWb'.1 (fun k => (hWbe k).1) fun k => (hWbe k).2
  set u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
    ⟨fun w => U (1, w), by fun_prop⟩ with hu₁def
  have hkeep : ∀ {v₁ : SymmetricProductSpace S d}
      {f g : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {α β : ℝ}
      {d₁ : Fin d → Circle → S},
      BoundaryIn (rectangleBoundary l 0 (torus (range ∘ a)) (torus (range ∘ b))
        (torus (range ∘ c)) (torus (range ∘ e)) x y z v₁) f →
      (∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 →
        (∀ s ∈ Ioo α β, (w : ℂ) ≠ Complex.exp (s * Complex.I)) → g w = f w) →
      (∀ w : closedBall (0 : ℂ) 1, ∀ s ∈ Ioo α β, (w : ℂ) = Complex.exp (s * Complex.I) →
        g w ∈ torus (range ∘ d₁)) →
      (α = π ∧ β = τ ∧ d₁ = c ∨ α = τ ∧ β = 3 * π / 2 ∧ d₁ = b) →
      BoundaryIn (rectangleBoundary l 0 (torus (range ∘ a)) (torus (range ∘ b))
        (torus (range ∘ c)) (torus (range ∘ e)) x y z v₁) g := by
    intro v₁ f g α β d₁ hf hoff hon hwhich w hw
    by_cases hin : ∃ s ∈ Ioo α β, (w : ℂ) = Complex.exp (s * Complex.I)
    swap
    · push Not at hin
      rw [hoff w hw hin]
      exact hf w hw
    obtain ⟨s, hs, hws⟩ := hin
    have hT := hon w s hs hws
    have hI : (w : ℂ) = Complex.I → (w : ℂ).im = 1 := fun h => by rw [h]; rfl
    have hI' : (w : ℂ) = -Complex.I → (w : ℂ).im = -1 := fun h => by rw [h]; simp
    rcases hwhich with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨k₁, k₂, k₃⟩ := (im_of_mem_middle hl).1 hs
      rw [← hws] at k₁ k₂ k₃
      exact ⟨fun h => absurd (hI' h) (by linarith [hl.1]), fun _ h => absurd h k₂.ne',
        fun _ h => absurd h k₃.ne, fun h => absurd (hI h) (by linarith),
        fun h => absurd h (not_le.2 k₁), fun _ h => absurd h (not_le.2 k₂), fun _ _ _ => hT,
        fun _ h => absurd h (not_le.2 k₃)⟩
    · obtain ⟨k₁, k₂, k₃⟩ := (im_of_mem_middle hl).2 hs
      rw [← hws] at k₁ k₂ k₃
      exact ⟨fun h => absurd (hI' h) (by linarith), fun _ h => absurd h k₃.ne,
        fun _ h => absurd h (by linarith [hl.2]), fun h => absurd (hI h) (by linarith [hl.2]),
        fun h => absurd h (not_le.2 k₁), fun _ _ => hT,
        fun _ h => absurd h (not_le.2 k₃), fun _ h => absurd h ((k₃.le.trans_lt hl.2).not_ge)⟩
  have hBU : ∀ r : I, BoundaryIn (rectangleBoundary l 0 (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) (torus (range ∘ e)) x y z v) ⟨fun w => U (r, w), by fun_prop⟩ := fun r =>
    hkeep (d₁ := b) hu (fun w hw h => hUoff r w hw h)
      (fun w s hs hws =>
        ⟨_, fun k => mem_range_self _, (hUon r w s (Ioo_subset_Icc_self hs) hws).symm⟩)
      (Or.inr ⟨rfl, rfl, rfl⟩)
  -- the third edge is untouched, so its lift is one of the new map
  have hVc₁ : IsBoundaryLift c u₁ π τ Vc := by
    refine ⟨hVc.1, fun s hs => (hVc.2 s hs).trans ?_⟩
    rw [hext, hext]
    refine (hUoff 1 _ (Complex.norm_exp_ofReal_mul_I _) fun s' hs' h => ?_).symm
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have hm' : s = s' + m * (2 * π) := by
      have := congrArg Complex.im hm
      simpa using this
    have h0 : m = 0 := by
      have e1 : (m : ℝ) < 1 := by nlinarith [hs.2, hs'.1, Real.pi_pos]
      have e2 : (-1 : ℝ) < m := by nlinarith [hs.1, hs'.2, Real.pi_pos, h1, h2]
      have e1' : m < 1 := by exact_mod_cast e1
      have e2' : -1 < m := by exact_mod_cast e2
      omega
    subst h0
    simp only [Int.cast_zero, zero_mul, add_zero] at hm'
    exact hs.2.not_gt (hs'.1.trans_le hm'.ge)
  obtain ⟨U', hU'0, hU'off, hU'on⟩ := exists_homotopy_on_arc hc.continuous u₁ h1.le
    (by linarith [Real.pi_pos]) hVc₁ hWc'.1 (fun k => (hWce k).1) fun k => (hWce k).2
  have hBU' : ∀ r : I, BoundaryIn (rectangleBoundary l 0 (torus (range ∘ a))
      (torus (range ∘ b)) (torus (range ∘ c)) (torus (range ∘ e)) x y z v)
      ⟨fun w => U' (r, w), by fun_prop⟩ := fun r =>
    hkeep (d₁ := c) (hBU 1) (fun w hw h => hU'off r w hw h)
      (fun w s hs hws =>
        ⟨_, fun k => mem_range_self _, (hU'on r w s (Ioo_subset_Icc_self hs) hws).symm⟩)
      (Or.inl ⟨rfl, rfl, rfl⟩)
  refine ⟨⟨fun w => U' (1, w), by fun_prop⟩, hBU' 1,
    ContinuousMap.HomotopicWith.trans (g := u₁)
      ⟨{ toContinuousMap := U, map_zero_left := hU0, map_one_left := fun _ => rfl, prop' := hBU }⟩
      ⟨{ toContinuousMap := U', map_zero_left := hU'0, map_one_left := fun _ => rfl,
         prop' := hBU' }⟩, fun w hw hr hi => ?_⟩
  obtain ⟨s, hs, hws⟩ : ∃ s ∈ Icc π (3 * π / 2), (w : ℂ) = Complex.exp (s * Complex.I) :=
    ⟨_, ⟨by linarith [Real.arcsin_nonpos.2 hi],
      by linarith [Real.neg_pi_div_two_le_arcsin (w : ℂ).im]⟩,
      Polygon.eq_exp_pi_sub_arcsin hw hr⟩
  have hval : ∀ {d₁ : Fin d → Circle → S} {W : Fin d → ℝ → ℝ} {α β : ℝ},
      IsBoundaryLift d₁ u₀ α β W → s ∈ Icc α β →
      SymmetricProductSpace.mk (fun k => d₁ k (Circle.exp (W k s))) = u₀ w := by
    intro d₁ W α β hW hsW
    rw [hW.2 s hsW, hext]
    exact congrArg u₀ (Subtype.ext hws.symm)
  rcases le_or_gt s τ with h | h
  · refine (hU'on 1 w s ⟨hs.1, h⟩ hws).trans ?_
    simpa using hval hWc' ⟨hs.1, h⟩
  · refine (hU'off 1 w hw fun s' hs' hs'' => ?_).trans ?_
    · obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hws.symm.trans hs'')
      have hm' : s = s' + m * (2 * π) := by
        have := congrArg Complex.im hm
        simpa using this
      have h0 : m = 0 := by
        have e1 : (m : ℝ) < 1 := by nlinarith [hs.2, hs'.1, Real.pi_pos]
        have e2 : (-1 : ℝ) < m := by nlinarith [hs.1, hs'.2, Real.pi_pos, h2]
        have e1' : m < 1 := by exact_mod_cast e1
        have e2' : -1 < m := by exact_mod_cast e2
        omega
      subst h0
      simp only [Int.cast_zero, zero_mul, add_zero] at hm'
      exact hs'.2.not_ge (h.le.trans hm'.le)
    · refine (hUon 1 w s ⟨h.le, hs.2⟩ hws).trans ?_
      simpa using hval hWb' ⟨h.le, hs.2⟩

include ha hb hc he hl in
/-- The index of the disc glued from two rectangles that agree on the middle edges is the
difference of theirs. -/
theorem hasPolygonIndex_glue_rectangles
    {up down : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hup : BoundaryIn (rectangleBoundary l 0 (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) (torus (range ∘ e)) x y z v') up)
    (hdown : BoundaryIn (rectangleBoundary l 0 (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) (torus (range ∘ e)) x y z v) down)
    {h : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 → (w : ℂ).re ≤ 0 → (w : ℂ).im ≤ 0 →
      up w = down w} {Θu Θd Θy Θz Θx : ℝ} {μu μd : ℤ}
    (hu : Polygon.HasPolygonIndex SymmetricProductSpace.mk 4 (Polygon.rectangleTimes l 0)
      (Polygon.rectangleFamilies a b c e) (Polygon.rectangleAngles Θx Θy Θz Θu) up μu)
    (hd : Polygon.HasPolygonIndex SymmetricProductSpace.mk 4 (Polygon.rectangleTimes l 0)
      (Polygon.rectangleFamilies a b c e) (Polygon.rectangleAngles Θx Θy Θz Θd) down μd) :
    Polygon.HasPolygonIndex SymmetricProductSpace.mk 2 Polygon.bigonTimes
      (Polygon.bigonFamilies a e) (Polygon.bigonAngles Θd Θu)
      (glueAlongEdge up down h) (μu - μd) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  have hq := SymmetricProductSpace.contMDiff_mk (S := S) (d := d)
  have hfib := fun P P' : Fin d → S => SymmetricProductSpace.mk_eq_mk_iff P P'
  have hbij := fun (P : Fin d → S) hP => SymmetricProductSpace.bijective_mfderiv_mk (p := P) hP
  set w := glueAlongEdge up down h with hw
  have hu3 := isWhitneyTriangle_of_boundaryIn hup
  have hd3 := isWhitneyTriangle_of_boundaryIn hdown
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyDisk (q := SymmetricProductSpace.mk)
    (a := a) (b := e) (isWhitneyDisk_glueAlongEdge (h := h) hu3 hd3)
  obtain ⟨Ψ, hΨ⟩ := TrivializationFamily.exists_frame (d := d) (isCompact_closedBall (0 : ℂ) 1)
    (fun z hz t ht => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) hz ht) (MultiplicityUnique.continuousOn_diskExtension w)
  have hΨ' : IsTrivialization w Ψ := Polygon.isTrivialization_iff_isFrameOn.2 hΨ
  have hmaps : MapsTo straightenEdge (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 (straightenEdge_mem (mem_closedBall_zero_iff.1 hz)).1
  have hΨu : IsTrivialization up (Ψ ∘ straightenEdge) :=
    Polygon.isTrivialization_iff_isFrameOn.2 (Polygon.IsFrameOn.pullback
      (f := diskExtension w) (p := straightenEdge) hΨ continuousOn_straightenEdge hmaps
      fun z hz => (glueAlongEdge_straightenEdge hz).symm)
  have hΨd : IsTrivialization down (Ψ ∘ fun z => starRingEnd ℂ (straightenEdge z)) :=
    Polygon.isTrivialization_iff_isFrameOn.2 (Polygon.IsFrameOn.pullback
      (f := diskExtension w) (p := fun z => starRingEnd ℂ (straightenEdge z)) hΨ
      (Complex.continuous_conj.comp_continuousOn continuousOn_straightenEdge)
      (fun z hz => mem_closedBall_zero_iff.2 (by simpa using hmaps hz))
      fun z hz => (glueAlongEdge_conj_straightenEdge hz).symm)
  have hπ := Real.pi_pos
  obtain ⟨h1, h2, -, h4⟩ := rectangleTimes_zero_spec hl
  have hea := hedge 0 (by omega)
  have hee := hedge 1 (by omega)
  simp only [Polygon.bigonTimes, Polygon.bigonFamilies, Nat.reduceAdd] at hea hee
  obtain ⟨A₀, hA₀⟩ := Polygon.exists_edgeTurn hq hfib hbij ha hΨ' (t₀ := -(π / 2)) (t₁ := 0)
    fun s hs => hea s ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨A₁, hA₁⟩ := Polygon.exists_edgeTurn hq hfib hbij ha hΨ' (t₀ := 0) (t₁ := π / 2)
    fun s hs => hea s ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨E₁, hE₁⟩ := Polygon.exists_edgeTurn hq hfib hbij he hΨ' (t₀ := π / 2) (t₁ := π)
    fun s hs => hee s ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨E₀, hE₀⟩ := Polygon.exists_edgeTurn hq hfib hbij he hΨ' (t₀ := π) (t₁ := 3 * π / 2)
    fun s hs => hee s ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨-, huedge⟩ := Polygon.isPolygonMap_of_boundaryIn (q := SymmetricProductSpace.mk)
    (a := a) (b := b) (c := c) (e := e) ⟨hl.1, hl.2, one_pos⟩ hup
  have hec := huedge 2 (by omega)
  have heb := huedge 3 (by omega)
  simp only [Polygon.rectangleTimes, Polygon.rectangleFamilies, Nat.reduceAdd, h4] at hec heb
  obtain ⟨C, hC⟩ := Polygon.exists_edgeTurn hq hfib hbij hc hΨu hec
  obtain ⟨B, hB⟩ := Polygon.exists_edgeTurn hq hfib hbij hb hΨu heb
  obtain ⟨e0, e1, e2⟩ := edgeAngle_vertices
  have hφ := continuous_edgeAngle
  have hsecond : ∀ s ∈ Icc (π / 2) π, edgeAngle s ∈ Icc (π / 2) π ∧
      Complex.exp (edgeAngle s * Complex.I) = straightenEdge (Complex.exp (s * Complex.I)) :=
    fun s hs => ⟨edgeAngle_mem_of_cos_nonpos (cos_sin_of_mem_second hs).1
      (cos_sin_of_mem_second hs).2, exp_edgeAngle (Or.inr (cos_sin_of_mem_second hs).2)⟩
  have hfirst : ∀ s ∈ Icc (-(π / 2)) (π / 2), edgeAngle s ∈ Icc 0 (π / 2) ∧
      Complex.exp (edgeAngle s * Complex.I) = straightenEdge (Complex.exp (s * Complex.I)) :=
    fun s hs => ⟨edgeAngle_mem_of_cos_nonneg (Real.cos_nonneg_of_mem_Icc hs),
      exp_edgeAngle (Or.inl (Real.cos_nonneg_of_mem_Icc hs))⟩
  -- the turns of the two rectangles in the pulled back frames
  set δu : ℕ → ℝ := fun i => if i = 0 then A₁ else if i = 1 then E₁ else if i = 2 then C else B
    with hδu
  set δd : ℕ → ℝ := fun i => if i = 0 then -A₀ else if i = 1 then -E₀ else if i = 2 then C else B
    with hδd
  have htu : ∀ i < 4, Polygon.HasEdgeTurn SymmetricProductSpace.mk
      (Polygon.rectangleFamilies a b c e i)
      (fun s => diskExtension up (Complex.exp (s * Complex.I)))
      (fun s => (Ψ ∘ straightenEdge) (Complex.exp (s * Complex.I)))
      (Polygon.rectangleTimes l 0 i) (Polygon.rectangleTimes l 0 (i + 1)) (δu i) := by
    intro i hi
    match i, hi with
    | 0, _ =>
      refine (hA₁.reparam hφ.continuousOn (fun s hs => (hfirst s hs).1) e0 e1).congr
        (fun s hs => ?_) fun s hs => ?_
      · simp only [Function.comp_apply, (hfirst s hs).2]
        exact (glueAlongEdge_straightenEdge (exp_mem_disk s)).symm
      · simp only [Function.comp_apply, (hfirst s hs).2]
    | 1, _ =>
      simp only [Polygon.rectangleTimes, h4]
      refine (hE₁.reparam hφ.continuousOn (fun s hs => (hsecond s hs).1) e1 e2).congr
        (fun s hs => ?_) fun s hs => ?_
      · simp only [Function.comp_apply, (hsecond s hs).2]
        exact (glueAlongEdge_straightenEdge (exp_mem_disk s)).symm
      · simp only [Function.comp_apply, (hsecond s hs).2]
    | 2, _ =>
      simp only [Polygon.rectangleTimes, h4]
      exact hC
    | 3, _ =>
      simp only [Polygon.rectangleTimes]
      exact hB
  have htd : ∀ i < 4, Polygon.HasEdgeTurn SymmetricProductSpace.mk
      (Polygon.rectangleFamilies a b c e i)
      (fun s => diskExtension down (Complex.exp (s * Complex.I)))
      (fun s => (Ψ ∘ fun z => starRingEnd ℂ (straightenEdge z)) (Complex.exp (s * Complex.I)))
      (Polygon.rectangleTimes l 0 i) (Polygon.rectangleTimes l 0 (i + 1)) (δd i) := by
    intro i hi
    have hmid : ∀ s ∈ Icc π (3 * π / 2),
        diskExtension down (Complex.exp (s * Complex.I)) =
          diskExtension up (Complex.exp (s * Complex.I)) ∧
        (Ψ ∘ fun z => starRingEnd ℂ (straightenEdge z)) (Complex.exp (s * Complex.I)) =
          (Ψ ∘ straightenEdge) (Complex.exp (s * Complex.I)) := fun s hs => by
      have hs' := conj_straightenEdge_exp hs
      refine ⟨?_, by simp only [Function.comp_apply, hs']⟩
      rw [← glueAlongEdge_straightenEdge (h := h) (exp_mem_disk s),
        ← glueAlongEdge_conj_straightenEdge (h := h) (exp_mem_disk s), hs']
    match i, hi with
    | 0, _ =>
      refine (hasEdgeTurn_reparam_reverse hA₀ (φ := fun s => -edgeAngle s) hφ.neg.continuousOn
        (fun s hs => ⟨by linarith [(hfirst s hs).1.2], by linarith [(hfirst s hs).1.1]⟩)
        (by simp [Polygon.rectangleTimes, e0]) (by simp [Polygon.rectangleTimes, e1])).congr
        (fun s hs => ?_) fun s hs => ?_
      · simp only [Function.comp_apply, ← conj_exp_mul_I, (hfirst s hs).2]
        exact (glueAlongEdge_conj_straightenEdge (exp_mem_disk s)).symm
      · simp only [Function.comp_apply, ← conj_exp_mul_I, (hfirst s hs).2]
    | 1, _ =>
      simp only [Polygon.rectangleTimes, h4]
      refine (hasEdgeTurn_reparam_reverse hE₀ (φ := fun s => 2 * π - edgeAngle s)
        (by fun_prop)
        (fun s hs => ⟨by linarith [(hsecond s hs).1.2], by linarith [(hsecond s hs).1.1]⟩)
        (by simp only [e1]; ring) (by simp only [e2]; ring)).congr (fun s hs => ?_) fun s hs => ?_
      · simp only [Function.comp_apply, ← conj_exp_mul_I', (hsecond s hs).2]
        exact (glueAlongEdge_conj_straightenEdge (exp_mem_disk s)).symm
      · simp only [Function.comp_apply, ← conj_exp_mul_I', (hsecond s hs).2]
    | 2, _ =>
      simp only [Polygon.rectangleTimes, h4]
      exact hC.congr (fun s hs => (hmid s ⟨hs.1, hs.2.trans h2.le⟩).1)
        fun s hs => (hmid s ⟨hs.1, hs.2.trans h2.le⟩).2
    | 3, _ =>
      simp only [Polygon.rectangleTimes]
      exact hB.congr (fun s hs => (hmid s ⟨h1.le.trans hs.1, hs.2⟩).1)
        fun s hs => (hmid s ⟨h1.le.trans hs.1, hs.2⟩).2
  have hfam : ∀ i < 4, CurveFamily.IsCurveFamily (Polygon.rectangleFamilies a b c e i)
    | 0, _ => ha
    | 1, _ => he
    | 2, _ => hc
    | 3, _ => hb
    | n + 4, h => by omega
  have eu := hu.sum_turns_eq hq hfib (Polygon.rectangleTimes_le hl.2.le)
    (Polygon.rectangleTimes_four l 0) hfam hΨu htu
  have ed := hd.sum_turns_eq hq hfib (Polygon.rectangleTimes_le hl.2.le)
    (Polygon.rectangleTimes_four l 0) hfam hΨd htd
  refine ⟨Ψ, fun i => if i = 0 then A₀ + A₁ else E₁ + E₀, hΨ', fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, _ =>
      exact hA₀.trans hA₁ (by linarith : -(π / 2) ≤ (0 : ℝ))
        (by simp only [Polygon.bigonTimes, Nat.reduceAdd]; linarith)
        (isClosedEmbedding_torus hq hfib ha).injective
    | 1, _ =>
      exact hE₁.trans hE₀ (by linarith : π / 2 ≤ π)
        (by simp only [Polygon.bigonTimes, Nat.reduceAdd]; linarith)
        (isClosedEmbedding_torus hq hfib he).injective
  · simp [hδu, hδd, Finset.sum_range_succ, Polygon.rectangleAngles, Polygon.bigonAngles] at eu ed ⊢
    linarith

include ha hb hc he hl in
/-- A rectangle lifts to the angles of its two middle edges, whose passages are the jumps of its
windings across their curves. -/
theorem exists_middle_lifts
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : BoundaryIn (rectangleBoundary l 0 (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) (torus (range ∘ e)) x y z v) u) {f : S → ℤ}
    (hf : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
      (∀ k, w ∉ range (e k)) → HasWindingAt w u (f w)) :
    ∃ Vb Vc : Fin d → ℝ → ℝ, IsBoundaryLift b u (π - Real.arcsin l) (3 * π / 2) Vb ∧
      IsBoundaryLift c u π (π - Real.arcsin l) Vc ∧
      (∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) → (∀ j, b k (Circle.exp θ) ∉ range (c j)) →
        (∀ j, b k (Circle.exp θ) ∉ range (e j)) →
        HasJump f (b k) θ (crossCount θ (Vb k (π - Real.arcsin l)) (Vb k (3 * π / 2)))) ∧
      ∀ k θ, (∀ j, c k (Circle.exp θ) ∉ range (a j)) → (∀ j, c k (Circle.exp θ) ∉ range (b j)) →
        (∀ j, c k (Circle.exp θ) ∉ range (e j)) →
        HasJump f (c k) θ (crossCount θ (Vc k π) (Vc k (π - Real.arcsin l))) := by
  obtain ⟨-, -, -, h4⟩ := rectangleTimes_zero_spec hl
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_boundaryIn (q := SymmetricProductSpace.mk)
    (a := a) (b := b) (c := c) (e := e) ⟨hl.1, hl.2, one_pos⟩ hu
  have hlift : ∀ i < 4, ∃ V, IsBoundaryLift (Polygon.rectangleFamilies a b c e i) u
      (Polygon.rectangleTimes l 0 i) (Polygon.rectangleTimes l 0 (i + 1)) V := fun i hi => by
    match i, hi with
    | 0, _ => exact exists_isBoundaryLift ha (hedge 0 (by omega))
    | 1, _ => exact exists_isBoundaryLift he (hedge 1 (by omega))
    | 2, _ => exact exists_isBoundaryLift hc (hedge 2 (by omega))
    | 3, _ => exact exists_isBoundaryLift hb (hedge 3 (by omega))
  choose! V hV using hlift
  have hfam : ∀ i < 4, CurveFamily.IsCurveFamily (Polygon.rectangleFamilies a b c e i)
    | 0, _ => ha
    | 1, _ => he
    | 2, _ => hc
    | 3, _ => hb
    | n + 4, h => by omega
  have hwind : ∀ w, (∀ i < 4, ∀ k, w ∉ range (Polygon.rectangleFamilies a b c e i k)) →
      HasWindingAt w u (f w) := fun w h =>
    hf w (h 0 (by omega)) (h 3 (by omega)) (h 2 (by omega)) (h 1 (by omega))
  have hjump := @fun i₀ : ℕ => hasJump_polygon (m := 4) (i₀ := i₀) (by omega)
    (Polygon.rectangleTimes_le hl.2.le) (Polygon.rectangleTimes_four l 0) hfam hV hwind
  refine ⟨V 3, V 2, hV 3 (by omega), ?_, fun k θ hka hkc hke => ?_, fun k θ hka hkb hke => ?_⟩
  · have h := hV 2 (by omega)
    simp only [Polygon.rectangleTimes, Polygon.rectangleFamilies, Nat.reduceAdd, h4] at h
    exact h
  · have h := hjump 3 (by omega) k θ fun i hi hne => by
      match i, hi with
      | 0, _ => exact hka
      | 1, _ => exact hke
      | 2, _ => exact hkc
      | 3, _ => exact absurd rfl hne
    simpa only [Polygon.rectangleTimes, Polygon.rectangleFamilies, Nat.reduceAdd] using h
  · have h := hjump 2 (by omega) k θ fun i hi hne => by
      match i, hi with
      | 0, _ => exact hka
      | 1, _ => exact hke
      | 2, _ => exact absurd rfl hne
      | 3, _ => exact hkb
    simpa only [Polygon.rectangleTimes, Polygon.rectangleFamilies, Nat.reduceAdd, h4] using h

include ha hb hc he in
/-- **The difference of two classes of rectangles.**  Two classes with the same first three
vertices, whose windings jump equally across each curve of the second and of the third family at
one point, differ by a class of discs on the first and last families between their last
vertices. -/
theorem exists_rectangle_difference (hab : CurveFamily.Crosses a b)
    (hbc : CurveFamily.Crosses b c) (hce : CurveFamily.Crosses c e) (hae : CurveFamily.Crosses a e)
    {R₀ : RectangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (torus (range ∘ e)) x y z v}
    {R : RectangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (torus (range ∘ e)) x y z v'}
    {μ₀ μ : ℤ} (hμ₀ : Polygon.IsRectangleClassIndex a b c e R₀ μ₀)
    (hμ : Polygon.IsRectangleClassIndex a b c e R μ) {f₀ f : S → ℤ}
    (hf₀ : IsRectangleMultiplicities a b c e R₀ f₀) (hf : IsRectangleMultiplicities a b c e R f)
    (hjb : ∀ k, ∃ t j, (∀ i, b k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, b k (Circle.exp t) ∉ range (c i)) ∧ (∀ i, b k (Circle.exp t) ∉ range (e i)) ∧
      HasJump f (b k) t j ∧ HasJump f₀ (b k) t j)
    (hjc : ∀ k, ∃ t j, (∀ i, c k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, c k (Circle.exp t) ∉ range (b i)) ∧ (∀ i, c k (Circle.exp t) ∉ range (e i)) ∧
      HasJump f (c k) t j ∧ HasJump f₀ (c k) t j) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ e)) v v',
      IsMaslovIndex (range ∘ a) (range ∘ e) φ (μ - μ₀) ∧
      ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
        (∀ k, w ∉ range (e k)) →
        IsClassMultiplicity (range ∘ a) (range ∘ e) w φ (f w - f₀ w) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  have hl : (-1 : ℝ) < -1 / 2 ∧ (-1 / 2 : ℝ) < 0 := by norm_num
  have hlm : (-1 : ℝ) < -1 / 2 ∧ (-1 / 2 : ℝ) < 0 ∧ (0 : ℝ) < 1 := by norm_num
  obtain ⟨u, hu, rfl, huI⟩ := Polygon.IsRectangleClassIndex.exists_at hμ hlm
  obtain ⟨u₀, hu₀, rfl, hu₀I⟩ := Polygon.IsRectangleClassIndex.exists_at hμ₀ hlm
  have hw₀ : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
      (∀ k, w ∉ range (e k)) → HasWindingAt w u₀ (f₀ w) := fun w h₁ h₂ h₃ h₄ =>
    (hasRectangleWinding_rectangleClassAt_iff (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      (e := range ∘ e) h₁ h₂ h₃ h₄ hlm hu₀).1 (hf₀ w h₁ h₂ h₃ h₄)
  have hw : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
      (∀ k, w ∉ range (e k)) → HasWindingAt w u (f w) := fun w h₁ h₂ h₃ h₄ =>
    (hasRectangleWinding_rectangleClassAt_iff (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      (e := range ∘ e) h₁ h₂ h₃ h₄ hlm hu).1 (hf w h₁ h₂ h₃ h₄)
  obtain ⟨Vb, Vc, hVb, hVc, jb, jc⟩ := exists_middle_lifts ha hb hc he hl hu hw
  obtain ⟨Wb, Wc, hWb, hWc, jb₀, jc₀⟩ := exists_middle_lifts ha hb hc he hl hu₀ hw₀
  obtain ⟨u', hu', hhom, hedge⟩ := exists_homotopicWith_eq_on_middle hb hc hl hu hu₀ hVb hWb
    hVc hWc (fun k => by
      obtain ⟨t, j, h₁, h₂, h₃, hj, hj₀⟩ := hjb k
      exact ⟨t, ((jb k t h₁ h₂ h₃).unique hj).trans ((jb₀ k t h₁ h₂ h₃).unique hj₀).symm⟩)
    fun k => by
      obtain ⟨t, j, h₁, h₂, h₃, hj, hj₀⟩ := hjc k
      exact ⟨t, ((jc k t h₁ h₂ h₃).unique hj).trans ((jc₀ k t h₁ h₂ h₃).unique hj₀).symm⟩
  have hclass := rectangleClassAt_eq_of_homotopicWith hlm hu hu' hhom
  -- the corner angles are shared
  obtain ⟨Θx, Θy, Θz, Θd, kx, ky, kz, kd, hd⟩ := hu₀I
  have hangles : ∀ {μ'}, Polygon.HasRectangleIndex SymmetricProductSpace.mk a b c e x y z v'
      (-1 / 2) 0 u' μ' → ∃ Θu, IsCornerAngle SymmetricProductSpace.mk (fun k => range (a k))
        (fun k => range (e k)) v' Θu ∧ Polygon.HasPolygonIndex SymmetricProductSpace.mk 4
          (Polygon.rectangleTimes (-1 / 2) 0) (Polygon.rectangleFamilies a b c e)
          (Polygon.rectangleAngles Θx Θy Θz Θu) u' μ' := by
    rintro μ' ⟨Θx', Θy', Θz', Θu, kx', ky', kz', ku, hu''⟩
    have hf' : ∀ P P' : Fin d → S, SymmetricProductSpace.mk P = SymmetricProductSpace.mk P' →
        ∃ ρ : Equiv.Perm (Fin d), P' = P ∘ ρ := fun P P' =>
      (SymmetricProductSpace.mk_eq_mk_iff P P').1
    obtain ⟨t1, t2, t3⟩ := tangentLines ha hb hab
    obtain ⟨t1', t2', t3'⟩ := tangentLines hb hc hbc
    obtain ⟨t1'', t2'', t3''⟩ := tangentLines hc he hce
    obtain rfl := MaslovUnique.isCornerAngle_unique hf' ha.disjoint t1 t2 t3 kx' kx
    obtain rfl := MaslovUnique.isCornerAngle_unique hf' hb.disjoint t1' t2' t3' ky' ky
    obtain rfl := MaslovUnique.isCornerAngle_unique hf' hc.disjoint t1'' t2'' t3'' kz' kz
    exact ⟨Θu, ku, hu''⟩
  have fam := fun {w w' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
      (hww : ContinuousMap.HomotopicWith w w' (BoundaryIn (rectangleBoundary (-1 / 2) 0
        (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) (torus (range ∘ e))
        x y z v'))) =>
    Polygon.exists_rectangleIndex_family SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
      ha hb hc he hab hbc hce hae hlm hww
  obtain ⟨ν, h₁, h₂, -⟩ := fam hhom
  obtain ⟨ν', -, -, hν'⟩ := fam (ContinuousMap.HomotopicWith.refl u hu)
  obtain rfl : ν = μ := (hν' ν h₁).trans (hν' μ huI).symm
  obtain ⟨Θu, ku, hμ'⟩ := hangles h₂
  refine ⟨Quot.mk _ ⟨_, isWhitneyDisk_glueAlongEdge (h := hedge)
      (isWhitneyTriangle_of_boundaryIn hu') (isWhitneyTriangle_of_boundaryIn hu₀)⟩,
    ⟨_, _, rfl, Polygon.hasMaslovIndex_of_hasPolygonIndex ha he kd ku
      (hasPolygonIndex_glue_rectangles ha hb hc he hl hu' hu₀ (h := hedge) hμ' hd)⟩,
    fun w h₁ h₂ h₃ h₄ => ?_⟩
  have hw' : HasWindingAt w u' (f w) := by
    have h := hf w h₁ h₂ h₃ h₄
    rw [hclass] at h
    exact (hasRectangleWinding_rectangleClassAt_iff (a := range ∘ a) (b := range ∘ b)
      (c := range ∘ c) (e := range ∘ e) h₁ h₂ h₃ h₄ hlm hu').1 h
  obtain ⟨n, hn, -⟩ := CLS.existsUnique_hasClassMultiplicity
    (a := range ∘ a) (b := range ∘ e) h₁ h₄
    (Quot.mk _ ⟨_, isWhitneyDisk_glueAlongEdge (h := hedge) (isWhitneyTriangle_of_boundaryIn hu')
      (isWhitneyTriangle_of_boundaryIn hu₀)⟩ :
      WhitneyClass (torus (range ∘ a)) (torus (range ∘ e)) v v')
  have e' := hasWindingAt_glueAlongEdge
    ((CLS.hasClassMultiplicity_iff_hasWindingAt (a := range ∘ a) (b := range ∘ e) h₁ h₄ _).1 hn)
    hw' (hw₀ w h₁ h₂ h₃ h₄)
  exact e' ▸ hn

end FloerAnalysis.HS

end
