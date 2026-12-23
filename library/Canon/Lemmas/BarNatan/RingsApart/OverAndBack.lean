/-
A ring that is moved over the ring beside it and back, on frames that show the regions.
-/
import Canon.Lemmas.BarNatan.PlaneFrames
import Canon.Lemmas.BarNatan.Realization.OfSides
import Canon.Lemmas.BarNatan.RingsApart.Presentation

/-!
# A second Reidemeister move and its undoing

Two rings lie side by side.  One of them is moved over the other one and back.  The frames of this
movie show the regions of its diagrams: the rings side by side are known from the outsides of the
two rings, and the diagram of the rings that cross is connected, so that one of its outer sides is
enough.

## Main definitions and results

* `AdditionalLemmas.sideValue_eq_zero`: an outer side of a ring.
* `AdditionalLemmas.isPlaneRecord_of_part_eq`, `AdditionalLemmas.isPlaneRecord_of_apart`: the records of
  connected diagrams and of circles side by side.
* `AdditionalLemmas.Rings.overAndBack`: the movie, with `AdditionalLemmas.Rings.represents_overAndBack` and
  `AdditionalLemmas.Rings.hasPlaneFrames_overAndBack`.
-/

open BarNatan OrientedTangleDiagram Diagram Diagram.Witness Knot Set Filter
open scoped Manifold Topology

noncomputable section

namespace AdditionalLemmas

variable {X : OrientedTangleDiagram []} {F : Frame X.toCode}

/-- At a point with nothing of the diagram above it all winding numbers are zero. -/
theorem partWinding_eq_zero {x : ℂ} (h : ∀ i t, F.diagram i t 0 = x.re → F.diagram i t 1 < x.im) :
    (fun i => F.partData.partWinding i x) = 0 := by
  funext i
  have hc : Tendsto (fun t : ℝ => (⟨x.re, t⟩ : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun t => (le_abs_self t).trans (Complex.abs_im_le_norm ⟨x.re, t⟩))
      tendsto_id
  obtain ⟨t, ht, h0⟩ := ((hc.eventually (F.partData.isPieceFamily.eventually_eq_zero i)).and
    (eventually_ge_atTop x.im)).exists
  refine (F.partData.isPieceFamily.eq_of_isPreconnected i {z | z.re = x.re ∧ x.im ≤ z.im} ?_ ?_ x
    ⟨rfl, le_rfl⟩ ⟨x.re, t⟩ ⟨rfl, h0⟩).trans ht
  · exact ((convex_hyperplane Complex.reLm.isLinear x.re).inter
      (convex_halfSpace_ge Complex.imLm.isLinear x.im)).isPreconnected
  · refine disjoint_left.2 fun z hz hzi => ?_
    obtain ⟨j, u, hu⟩ := F.partData.partSet_subset_support i hzi
    rw [F.complexDrawing_curve] at hu
    subst hu
    have h1 := h j u (by simpa [planeToComplex_re] using hz.1)
    have h2 := hz.2
    rw [planeToComplex_im] at h2
    exact absurd h2 (not_le.2 h1)

/-- **The outer side of a ring.**  If nothing of the diagram lies above the points just outside the
upper half of a round arc, then the right side of this arc is on the outside of the diagram. -/
theorem sideValue_eq_zero {a : X.toCode.1.Dart ⊕ Fin X.arcs.loops × Bool} {c t₀ : ℝ}
    (ha : (foot F a).2 = (t₀, 1))
    (h : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      F.diagram (foot F a).1 (t₀ + θ) = !₂[c + Real.cos (t₀ + θ), Real.sin (t₀ + θ)] ∧
      deriv (F.diagram (foot F a).1) (t₀ + θ) = !₂[-Real.sin (t₀ + θ), Real.cos (t₀ + θ)] ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i u, F.diagram i u 0 = c + (1 + ε) * Real.cos (t₀ + θ) →
        F.diagram i u 1 < (1 + ε) * Real.sin (t₀ + θ)) : sideValue F (some a) = 0 := by
  have key : ∀ᶠ x in near F (some a), ∀ i t, F.diagram i t 0 = x.re → F.diagram i t 1 < x.im := by
    refine eventually_bind.2 ?_
    filter_upwards [h] with θ ⟨h1, h2, h3⟩
    refine eventually_map.2 ?_
    filter_upwards [h3] with ε hε i u hu
    rw [congrArg Prod.fst ha, congrArg Prod.snd ha, one_mul, F.complexDrawing_curve,
      F.complexDrawing_velocity, h1, h2] at hu ⊢
    refine (hε i u (hu.trans ?_)).trans_eq ?_ <;>
    · simp [planeToComplex_re, planeToComplex_im]
      ring
  obtain ⟨x, h1, h2⟩ := ((eventually_near (F := F) (some a)).and key).exists
  exact h1.2.symm.trans (partWinding_eq_zero h2)

/-- No point of a circle lies above a point outside its upper half. -/
theorem sin_lt_of_cos_eq {t u ε : ℝ} (hε : 0 < ε) (ht : 0 < Real.sin t)
    (h : Real.cos u = (1 + ε) * Real.cos t) : Real.sin u < (1 + ε) * Real.sin t := by
  by_contra! h'
  have h1 : ((1 + ε) * Real.sin t) ^ 2 ≤ Real.sin u ^ 2 := pow_le_pow_left₀ (by positivity) h' 2
  have h2 := Real.sin_sq_add_cos_sq u
  rw [h] at h2
  have h3 : ((1 + ε) * Real.sin t) ^ 2 + ((1 + ε) * Real.cos t) ^ 2 = (1 + ε) ^ 2 := by
    linear_combination (1 + ε) ^ 2 * Real.sin_sq_add_cos_sq t
  nlinarith

/-- **A connected diagram** with a known outer side shows the record. -/
theorem isPlaneRecord_of_part_eq (hp : ∀ a b, part (X := X) a = part b)
    (a : X.toCode.1.Dart ⊕ Fin X.arcs.loops × Bool) (h0 : region (some a) = region none)
    (hv : sideValue F (some a) = 0) : X.IsPlaneRecord F := by
  have key : ∀ b, region (some b) = region none → sideValue F (some b) = 0 := fun b hb =>
    (sideValue_eq_of_region_eq (hp b a) (hb.trans h0.symm)).trans hv
  refine isPlaneRecord_of_sideValue fun σ τ h => ?_
  rcases σ with _ | b <;> rcases τ with _ | b'
  exacts [rfl, (key b' h.symm).symm, key b h, sideValue_eq_of_region_eq (hp b b') h]

/-- **Counterclockwise circles side by side** show the record. -/
theorem isPlaneRecord_of_apart (h0 : X.numCrossings = 0) (hl : Function.Injective X.left)
    (hs : ∀ l, X.left l ≠ X.base none ∧ X.sides l = s(X.left l, X.base none))
    (hv : ∀ l, sideValue F (some (Sum.inr (l, false))) = 0) : X.IsPlaneRecord F := by
  have hr : ∀ l, region (X := X) (some (Sum.inr (l, false))) = region none := fun l =>
    Sym2.congr_right.1 ((mk_left_other l).trans (hs l).2)
  have key : ∀ σ : Side X, (region σ = region none ∧ sideValue F σ = 0) ∨
      ∃ l, σ = some (Sum.inr (l, true)) := by
    rintro (_ | d | ⟨l, _ | _⟩)
    exacts [.inl ⟨rfl, rfl⟩, (Fin.cast h0 d.1).elim0, .inl ⟨hr l, hv l⟩, .inr ⟨l, rfl⟩]
  refine isPlaneRecord_of_sideValue fun σ τ h => ?_
  rcases key σ with ⟨h1, h2⟩ | ⟨l, rfl⟩ <;> rcases key τ with ⟨h3, h4⟩ | ⟨l', rfl⟩
  · exact h2.trans h4.symm
  · exact absurd (h.symm.trans h1) (hs l').1
  · exact absurd (h.trans h3) (hs l).1
  · rw [hl h]

namespace Rings

set_option synthInstance.maxSize 1024

/-- The rings side by side show their record. -/
theorem isPlaneRecord_beside : (apart true false 2).IsPlaneRecord (besideFrame true false 2) := by
  refine isPlaneRecord_of_apart (numCrossings_apart _ _ _) (by decide +kernel) (by decide +kernel)
    fun l => ?_
  have hp := Real.pi_pos
  have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have h1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < Real.sin θ ∧ 0 < Real.cos θ := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < Real.pi / 2 by linarith)] with θ hθ
    exact ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2]),
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩⟩
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hf : (foot (besideFrame true false 2) (Sum.inr (l, false))).1 =
    ((besideFrame true false 2).loop l).1 := rfl
  rcases hi ((besideFrame true false 2).loop l).1 with h | h
  · refine sideValue_eq_zero (c := 0) (t₀ := 0) rfl ?_
    filter_upwards [h1] with θ ⟨hs, hc⟩
    rw [hf, h, zero_add, zero_add]
    refine ⟨rfl, deriv_bigonDiagram_zero _ _ _ θ, ?_⟩
    filter_upwards [h2] with ε hε i u hu
    rw [zero_add] at hu
    rcases hi i with rfl | rfl
    · exact sin_lt_of_cos_eq hε.1 hs hu
    · replace hu : fingerX false u = (1 + ε) * Real.cos θ := hu
      rw [fingerX_false] at hu
      nlinarith [Real.neg_one_le_cos u, Real.cos_le_one θ, hε.1, hε.2]
  · refine sideValue_eq_zero (c := 8 / 3) (t₀ := 0) rfl ?_
    filter_upwards [h1] with θ ⟨hs, hc⟩
    rw [hf, h, zero_add, ← fingerX_false]
    refine ⟨rfl, deriv_bigonCurve_one false (.inl rfl), ?_⟩
    filter_upwards [h2] with ε hε i u hu
    rcases hi i with rfl | rfl
    · replace hu : Real.cos u = 8 / 3 + (1 + ε) * Real.cos θ := hu
      nlinarith [Real.cos_le_one u, hε.1]
    · replace hu : fingerX false u = 8 / 3 + (1 + ε) * Real.cos θ := hu
      rw [fingerX_false] at hu
      exact sin_lt_of_cos_eq hε.1 hs (by linarith)

/-- The code of the rings that cross is that of a ring with a finger over it; the first crossing is
the upper one. -/
theorem isMarking_crossed :
    (crossed true false 2).toCode.1.IsMarking (crossed true false 2).toCode.2
      (bigonDiagram true true true)
      (fun d => fingerCurve ((crossed true false 2).toCode.1.isOver d))
      fun d => fingerAngle ((crossed true false 2).toCode.1.isOver d) (d.1.1 == 0) :=
  isMarking_finger _ _ (fun c => c.1 == 0) (by decide +kernel) (loops_crossed _ _ _)
    (by decide +kernel) (by decide +kernel)

/-- A ring with a finger of the ring beside it over it. -/
abbrev crossedFrame : Frame (crossed true false 2).toCode :=
  fingerFrame _ _ isMarking_crossed
    ((finCongr isMarking_crossed.2.2.2.2.2.2).trans (Finite.equivFin _).symm)

/-- The dart along which the lower ring leaves the upper crossing, with the outside on its right. -/
abbrev outerDart : (crossed true false 2).toCode.1.Dart :=
  (Fin.cast (numCrossings_crossed true false 2).symm 0, 1)

theorem foot_outerDart :
    foot crossedFrame (Sum.inl outerDart) = ((0 : Fin 2), Real.pi / 3, 1) := by
  have h1 : (crossed true false 2).toCode.1.isOver outerDart = false := by decide +kernel
  have h2 : (outerDart.1.1 == 0) = true := by decide +kernel
  have h3 : (crossed true false 2).toCode.2.out outerDart = true := by decide +kernel
  have e1 : (foot crossedFrame (Sum.inl outerDart)).1 =
    fingerCurve ((crossed true false 2).toCode.1.isOver outerDart) := rfl
  have e2 : (foot crossedFrame (Sum.inl outerDart)).2.1 =
    fingerAngle ((crossed true false 2).toCode.1.isOver outerDart) (outerDart.1.1 == 0) := rfl
  have e3 : (foot crossedFrame (Sum.inl outerDart)).2.2 =
    if (crossed true false 2).toCode.2.out outerDart = true then (1 : ℝ) else -1 := rfl
  rw [h1] at e1 e2
  rw [h2] at e2
  exact Prod.ext e1 (Prod.ext e2 (e3.trans (if_pos h3)))

/-- The rings that cross show their record. -/
theorem isPlaneRecord_crossed : (crossed true false 2).IsPlaneRecord crossedFrame := by
  have hd : ∀ d d' : (crossed true false 2).toCode.1.Dart,
      part (X := crossed true false 2) (Sum.inl d) = part (Sum.inl d') := by decide +kernel
  refine isPlaneRecord_of_part_eq (fun a b => ?_) (Sum.inl outerDart) (by decide +kernel) ?_
  · rcases a with d | ⟨l, _⟩
    · rcases b with d' | ⟨l, _⟩
      exacts [hd d d', (Fin.cast (loops_crossed _ _ _) l).elim0]
    · exact (Fin.cast (loops_crossed _ _ _) l).elim0
  have hp := Real.pi_pos
  have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  refine sideValue_eq_zero (c := 0) (t₀ := Real.pi / 3) (congrArg Prod.snd foot_outerDart) ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < Real.pi / 6 by linarith)] with θ hθ
  rw [show (foot crossedFrame (Sum.inl outerDart)).1 = (0 : Fin 2) from
    congrArg Prod.fst foot_outerDart, zero_add]
  generalize ht : Real.pi / 3 + θ = t
  have ht' : t ∈ Ioo (Real.pi / 3) (Real.pi / 2) := by constructor <;> linarith [hθ.1, hθ.2]
  have hs := Real.sin_pos_of_pos_of_lt_pi (x := t) (by linarith [ht'.1]) (by linarith [ht'.2])
  have hc := Real.cos_pos_of_mem_Ioo (x := t) ⟨by linarith [ht'.1], ht'.2⟩
  have hc' : Real.cos t < 1 / 2 := Real.cos_pi_div_three ▸
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [ht'.2]) ht'.1
  refine ⟨rfl, deriv_bigonDiagram_zero _ _ _ t, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / 2 - Real.cos t by linarith)] with ε hε i u hu
  rw [zero_add] at hu
  rcases hi i with rfl | rfl
  · exact sin_lt_of_cos_eq hε.1 hs hu
  · replace hu : fingerX true u = (1 + ε) * Real.cos t := hu
    have h1 := hu ▸ le_fingerX true u
    have h2 : Real.cos u < -1 / 2 := by nlinarith [hε.1, hε.2]
    have h3 := Real.sin_sq_add_cos_sq u
    have h4 := Real.sin_sq_add_cos_sq t
    show Real.sin u < _
    by_contra! h
    have h5 : Real.sin t ≤ Real.sin u := by nlinarith [hε.1]
    nlinarith

/-- **A ring is moved over the ring beside it and back**: a second Reidemeister move and its
undoing. -/
def overAndBack : BarNatan.Movie (apart true false 2) (apart true false 2) :=
  ((BarNatan.Movie.nil _).snoc (cross true false 2)).snoc (separate true false 2)

/-- The finger goes over the other ring and back. -/
theorem represents_overAndBack : overAndBack.toKnot.Represents (besideFrame true false 2)
    [⟨_, crossedFrame⟩] (besideFrame true false 2) (bigonTrace.stack bigonTrace.reverse) :=
  (Knot.Movie.represents_snoc_snoc _ _ _ _ _ _ _).2 ⟨[], crossedFrame, bigonTrace,
    bigonTrace.reverse, rfl, (Knot.Movie.represents_single _ _ _ _ _).2
      ⟨rfl, isShownBy_finger (loops_crossed _ _ _) rfl (loopDart_cross _ _ _)⟩,
    isShownBy_finger_reverse (loops_crossed _ _ _) rfl (dartLoop_separate _ _ _),
    FurtherTheory.isotopicB_self _⟩

/-- The frame between the two steps shows the regions of the rings that cross. -/
theorem hasPlaneFrames_overAndBack : overAndBack.HasPlaneFrames [⟨_, crossedFrame⟩] :=
  (BarNatan.Movie.hasPlaneFrames_snoc_snoc _ _ _).2 ⟨[], crossedFrame, rfl, isPlaneRecord_crossed,
    (BarNatan.Movie.hasPlaneFrames_single _).2 rfl⟩

end Rings

end AdditionalLemmas

end
