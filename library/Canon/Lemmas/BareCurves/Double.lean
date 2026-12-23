/-
The double of a bordered Riemann surface.
-/
import Canon.Lemmas.BareCurves.Basic
import Canon.Lemmas.Port.Analysis.SchwarzReflection
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism
import Canon.Lemmas.StatementNotions.OpenModuli.BorderedSurface
import Canon.Lemmas.TopManifold.Double

/-!
# The double of a bordered Riemann surface

Two copies of a Riemann surface with boundary, glued along the boundary, form a Riemann surface.  A
chart of the surface and its conjugate on the second copy make up a chart of the double; by the
reflection principle the changes of these charts are holomorphic also on the real line.

## Main definitions

* `BareCurves.Double S`: two copies of `S`, glued along the boundary, a Riemann surface.

## Main results

* `BareCurves.Double.isRealStructure_swap`, `BareCurves.Double.isHalf_upper`: the two copies change
  places under a real structure, and the surface is one half of its double.
-/

open EuclideanHalfSpace Set Topology
open BorderedRiemannSurface (symm_ofComplex_mem_interior toComplex_chart_im_pos)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace BareCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A function is continuous if it is continuous on two closed sets that cover the space. -/
theorem continuousOn_of_isClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (h : A ∪ B = univ)
    (h₁ : ContinuousOn f (s ∩ A)) (h₂ : ContinuousOn f (s ∩ B)) : ContinuousOn f s := by
  intro x hx
  have h' : s = s ∩ A ∪ s ∩ B := by rw [← inter_union_distrib_left, h, inter_univ]
  rw [h']
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases hxA : x ∈ A
    · exact h₁ x ⟨hx, hxA⟩
    · exact continuousWithinAt_of_notMem_closure fun hc =>
        hxA (hA.closure_subset (closure_mono inter_subset_right hc))
  · by_cases hxB : x ∈ B
    · exact h₂ x ⟨hx, hxB⟩
    · exact continuousWithinAt_of_notMem_closure fun hc =>
        hxB (hB.closure_subset (closure_mono inter_subset_right hc))

variable (S) in
/-- Two copies of a surface with boundary, glued along the boundary. -/
def Double : Type _ := Quotient (GluedCopies.setoid ((𝓡∂ 2).boundary S))

namespace Double

instance : TopologicalSpace (Double S) :=
  inferInstanceAs (TopologicalSpace (Quotient (GluedCopies.setoid ((𝓡∂ 2).boundary S))))

instance [CompactSpace S] : CompactSpace (Double S) :=
  inferInstanceAs (CompactSpace (Quotient (GluedCopies.setoid ((𝓡∂ 2).boundary S))))

/-- The first copy. -/
def upper (s : S) : Double S := Quotient.mk (GluedCopies.setoid _) (Sum.inl s)

/-- The second copy. -/
def lower (s : S) : Double S := Quotient.mk (GluedCopies.setoid _) (Sum.inr s)

/-- The point of the surface under a point of the double. -/
def fold : Double S → S :=
  Quotient.lift (Sum.elim id id) fun a b h => h.elim (fun h => by rw [h]) fun h => h.1

/-- The exchange of the two copies. -/
def swap : Double S → Double S :=
  Quotient.lift (Sum.elim lower upper) fun a b h => by
    rcases h with rfl | ⟨h, hb⟩
    · rfl
    · rcases a with a | a <;> rcases b with b | b <;> obtain rfl : a = b := h
      · rfl
      · exact (GluedCopies.mk_inl_eq_mk_inr_iff.2 ⟨rfl, hb⟩).symm
      · exact GluedCopies.mk_inl_eq_mk_inr_iff.2 ⟨rfl, hb⟩
      · rfl

theorem swap_upper (s : S) : swap (upper s) = lower s := rfl

theorem swap_lower (s : S) : swap (lower s) = upper s := rfl

theorem upper_or_lower (p : Double S) : (∃ s, p = upper s) ∨ ∃ s, p = lower s := by
  obtain ⟨s | s, rfl⟩ := Quotient.mk_surjective p
  exacts [.inl ⟨s, rfl⟩, .inr ⟨s, rfl⟩]

/-- The points over a set. -/
theorem exists_of_fold_mem {p : Double S} {A : Set S} (hp : fold p ∈ A) :
    ∃ s ∈ A, p = upper s ∨ p = lower s := by
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower p
  exacts [⟨s, hp, .inl rfl⟩, ⟨s, hp, .inr rfl⟩]

theorem upper_eq_lower_iff {s t : S} :
    upper s = lower t ↔ s = t ∧ s ∈ (𝓡∂ 2).boundary S :=
  GluedCopies.mk_inl_eq_mk_inr_iff

theorem continuous_fold : Continuous (fold : Double S → S) :=
  (continuous_id.sumElim continuous_id).quotient_lift _

theorem swap_swap (p : Double S) : swap (swap p) = p := by
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower p <;> rfl

theorem fold_swap (p : Double S) : fold (swap p) = fold p := by
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower p <;> rfl

variable [BorderedRiemannSurface S]

theorem isClosedEmbedding_upper : IsClosedEmbedding (upper : S → Double S) :=
  (GluedCopies.isGlued_quotient ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))).1

theorem isClosedEmbedding_lower : IsClosedEmbedding (lower : S → Double S) :=
  (GluedCopies.isGlued_quotient ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))).2.1

theorem continuous_swap : Continuous (swap : Double S → Double S) :=
  (isClosedEmbedding_lower.continuous.sumElim isClosedEmbedding_upper.continuous).quotient_lift _

/-- In a chart the boundary lies on the real line. -/
theorem im_toComplex_eq_zero {e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) S) {s : S} (hs : s ∈ e.source) :
    (toComplex (e s)).im = 0 ↔ s ∈ (𝓡∂ 2).boundary S := by
  rw [← (𝓡∂ 2).compl_interior, mem_compl_iff]
  refine ⟨fun h hi => (toComplex_chart_im_pos he hs hi).ne' h, fun h => ?_⟩
  by_contra h0
  have hpos : 0 < (toComplex (e s)).im := lt_of_le_of_ne (e s).2 (Ne.symm h0)
  have := symm_ofComplex_mem_interior he hpos (by
    rw [ofComplex_toComplex]
    exact e.map_source hs)
  rw [ofComplex_toComplex, e.left_inv hs] at this
  exact h this

/-- The point of the upper half-plane at a complex number or at its conjugate. -/
def up (z : ℂ) : EuclideanHalfSpace 2 := ofComplex (z.re + |z.im| * Complex.I)

theorem up_of_nonneg {z : ℂ} (h : 0 ≤ z.im) : up z = ofComplex z := by
  rw [up, abs_of_nonneg h, Complex.re_add_im]

theorem up_conj (z : ℂ) : up (conj z) = up z := by simp [up]

theorem up_toComplex (v : EuclideanHalfSpace 2) : up (toComplex v) = v := by
  rw [up_of_nonneg v.2, ofComplex_toComplex]

theorem toComplex_up_of_nonneg {z : ℂ} (h : 0 ≤ z.im) : toComplex (up z) = z := by
  rw [up_of_nonneg h, toComplex_ofComplex h]

theorem toComplex_up_of_nonpos {z : ℂ} (h : z.im ≤ 0) : toComplex (up z) = conj z := by
  rw [← up_conj, toComplex_up_of_nonneg (by simpa using h)]

theorem continuous_up : Continuous up := continuous_ofComplex.comp (by fun_prop)

open Classical in
/-- The coordinate of a chart on the first copy, and its conjugate on the second. -/
def coord (e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (p : Double S) : ℂ :=
  if p ∈ range upper then toComplex (e (fold p)) else conj (toComplex (e (fold p)))

/-- The point with a given coordinate. -/
def point (e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (z : ℂ) : Double S :=
  if 0 ≤ z.im then upper (e.symm (up z)) else lower (e.symm (up z))

omit [BorderedRiemannSurface S] in
theorem coord_upper (e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (s : S) :
    coord e (upper s) = toComplex (e s) := if_pos (mem_range_self s)

omit [BorderedRiemannSurface S] in
theorem point_of_nonneg (e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) {z : ℂ}
    (hz : 0 ≤ z.im) : point e z = upper (e.symm (up z)) := if_pos hz

omit [BorderedRiemannSurface S] in
theorem fold_point (e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (z : ℂ) :
    fold (point e z) = e.symm (up z) := by
  unfold point
  split_ifs <;> rfl

omit [BorderedRiemannSurface S] in
theorem up_coord (e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (p : Double S) :
    up (coord e p) = e (fold p) := by
  unfold coord
  split_ifs
  · exact up_toComplex _
  · rw [up_conj, up_toComplex]

section

variable {e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
  (he : e ∈ atlas (EuclideanHalfSpace 2) S)
include he

theorem coord_lower {s : S} (hs : s ∈ e.source) : coord e (lower s) = conj (toComplex (e s)) := by
  by_cases h : lower s ∈ range upper
  · obtain ⟨t, ht⟩ := h
    obtain ⟨rfl, hb⟩ := upper_eq_lower_iff.1 ht
    rw [← ht, coord_upper, Complex.conj_eq_iff_im.2 ((im_toComplex_eq_zero he hs).2 hb)]
  · exact if_neg h

theorem coord_swap {p : Double S} (hp : fold p ∈ e.source) :
    coord e (swap p) = conj (coord e p) := by
  obtain ⟨s, hs, rfl | rfl⟩ := exists_of_fold_mem hp
  · rw [swap_upper, coord_lower he hs, coord_upper]
  · rw [swap_lower, coord_lower he hs, coord_upper, Complex.conj_conj]

theorem point_of_nonpos {z : ℂ} (hz : z.im ≤ 0) (ht : up z ∈ e.target) :
    point e z = lower (e.symm (up z)) := by
  obtain hz | hz := hz.lt_or_eq
  · exact if_neg hz.not_ge
  · rw [point_of_nonneg e hz.ge, upper_eq_lower_iff, ← im_toComplex_eq_zero he (e.map_target ht),
      e.right_inv ht, toComplex_up_of_nonneg hz.ge]
    exact ⟨rfl, hz⟩

end

/-- A chart of the surface on the first copy, and its conjugate on the second. -/
def chart (e : OpenPartialHomeomorph S (EuclideanHalfSpace 2))
    (he : e ∈ atlas (EuclideanHalfSpace 2) S) : OpenPartialHomeomorph (Double S) ℂ where
  toFun := coord e
  invFun := point e
  source := fold ⁻¹' e.source
  target := up ⁻¹' e.target
  map_source' p hp := by
    rw [mem_preimage, up_coord]
    exact e.map_source hp
  map_target' z hz := by
    rw [mem_preimage, fold_point]
    exact e.map_target hz
  left_inv' p hp := by
    obtain ⟨s, hs, rfl | rfl⟩ := exists_of_fold_mem hp
    · rw [coord_upper, point_of_nonneg e (e s).2, up_toComplex, e.left_inv hs]
    · have h : up (conj (toComplex (e s))) = e s := by rw [up_conj, up_toComplex]
      rw [coord_lower he hs, point_of_nonpos he (neg_nonpos.2 (e s).2)
        (by rw [h]; exact e.map_source hs), h, e.left_inv hs]
  right_inv' z hz := by
    obtain h | h := le_total 0 z.im
    · rw [point_of_nonneg e h, coord_upper, e.right_inv hz, toComplex_up_of_nonneg h]
    · rw [point_of_nonpos he h hz, coord_lower he (e.map_target hz), e.right_inv hz,
        toComplex_up_of_nonpos h, Complex.conj_conj]
  open_source := e.open_source.preimage continuous_fold
  open_target := e.open_target.preimage continuous_up
  continuousOn_toFun := by
    have h : ContinuousOn (fun p => toComplex (e (fold p))) (fold ⁻¹' e.source) :=
      (StatementNotions.OpenModuli.toComplex.continuous.comp continuous_subtype_val
        ).comp_continuousOn (e.continuousOn.comp continuous_fold.continuousOn fun p hp => hp)
    refine continuousOn_of_isClosed isClosedEmbedding_upper.isClosed_range
      isClosedEmbedding_lower.isClosed_range ?_ ?_ ?_
    · refine eq_univ_of_forall fun p => ?_
      obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower p
      exacts [.inl ⟨s, rfl⟩, .inr ⟨s, rfl⟩]
    · refine (h.mono inter_subset_left).congr ?_
      rintro _ ⟨hs, s, rfl⟩
      exact coord_upper e s
    · refine ((Complex.continuous_conj.comp_continuousOn h).mono inter_subset_left).congr ?_
      rintro _ ⟨hs, s, rfl⟩
      exact coord_lower he hs
  continuousOn_invFun := by
    have h : ContinuousOn (fun z => e.symm (up z)) (up ⁻¹' e.target) :=
      e.continuousOn_symm.comp continuous_up.continuousOn fun z hz => hz
    refine continuousOn_of_isClosed (isClosed_le continuous_const Complex.continuous_im)
      (isClosed_le Complex.continuous_im continuous_const)
      (eq_univ_of_forall fun z => le_total 0 z.im) ?_ ?_
    · exact ((isClosedEmbedding_upper.continuous.comp_continuousOn h).mono inter_subset_left).congr
        fun z hz => point_of_nonneg e hz.2
    · exact ((isClosedEmbedding_lower.continuous.comp_continuousOn h).mono inter_subset_left).congr
        fun z hz => point_of_nonpos he hz.2 hz.1

/-- The charts of the double are those of the surface, on both copies. -/
instance : ChartedSpace ℂ (Double S) where
  atlas := {E | ∃ e he, E = chart e he}
  chartAt p := chart (chartAt (EuclideanHalfSpace 2) (fold p)) (chart_mem_atlas _ _)
  mem_chart_source p := mem_chart_source (EuclideanHalfSpace 2) (fold p)
  chart_mem_atlas _ := ⟨_, _, rfl⟩

/-- The changes of charts are holomorphic. -/
theorem differentiableOn_chart {e e' : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) S) (he' : e' ∈ atlas (EuclideanHalfSpace 2) S) :
    DifferentiableOn ℂ (chart e' he' ∘ (chart e he).symm)
      ((chart e he).symm ≫ₕ chart e' he').source := by
  set U := ((chart e he).symm ≫ₕ chart e' he').source with hU
  have hmem : ∀ z, z ∈ U ↔ up z ∈ e.target ∧ e.symm (up z) ∈ e'.source := fun z => by
    rw [← fold_point]
    rfl
  have hnn : ∀ z ∈ U, 0 ≤ z.im → ofComplex z ∈ (e.symm ≫ₕ e').source := fun z hz h => by
    rw [← up_of_nonneg h]
    exact (hmem z).1 hz
  have hr : ∀ z ∈ U, z.im = 0 → ((toComplex ∘ (e' ∘ e.symm) ∘ ofComplex) z).im = 0 := by
    intro z hz h
    obtain ⟨h1, h2⟩ := (hmem z).1 hz
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, ← up_of_nonneg h.ge,
      im_toComplex_eq_zero he' h2, ← im_toComplex_eq_zero he (e.map_target h1),
      e.right_inv h1, toComplex_up_of_nonneg h.ge, h]
  refine (Port.differentiableOn_schwarzExtension (OpenPartialHomeomorph.open_source _)
    (fun z hz => ?_) ?_ ?_ hr).congr fun z hz => ?_
  · rwa [← hU, hmem, up_conj, ← hmem]
  · exact (StatementNotions.OpenModuli.toComplex.continuous.comp continuous_subtype_val
      ).comp_continuousOn ((e.symm ≫ₕ e').continuousOn.comp continuous_ofComplex.continuousOn
        fun z hz => hnn z hz.1 hz.2)
  · exact (BorderedRiemannSurface.isHolomorphicInside e he e' he').mono fun z hz =>
      ⟨hz.2, hnn z hz.1 (le_of_lt hz.2)⟩
  · obtain ⟨h1, h2⟩ := (hmem z).1 hz
    show coord e' (point e z) = _
    obtain h | h := le_total 0 z.im
    · rw [Port.schwarzExtension_of_nonneg h, point_of_nonneg e h, coord_upper, up_of_nonneg h]
      rfl
    · rw [Port.schwarzExtension_of_nonpos (hr z hz) h, point_of_nonpos he h h1, coord_lower he' h2,
        ← up_conj, up_of_nonneg (by simpa using h)]
      rfl

instance : T2Space (Double S) :=
  have h := GluedCopies.isGlued_quotient ((𝓡∂ 2).isClosed_boundary (M := S) (n := ∞) (by simp))
  GluedCopies.t2Space h.1 h.2.1 h.2.2.1 fun x y hxy => ((h.2.2.2 x y).1 hxy).1

/-- The double is a Riemann surface. -/
instance : RiemannSurface (Double S) where
  toIsManifold := by
    refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ ?_
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    have h := (differentiableOn_chart he he').contDiffOn (n := ω)
      (OpenPartialHomeomorph.open_source _)
    simpa using h
  toT2Space := inferInstance

/-- The exchange is antiholomorphic. -/
theorem isRealStructure_swap : IsRealStructure (swap : Double S → Double S) where
  involutive := swap_swap
  continuous := continuous_swap
  mdifferentiableAt_conj p := by
    refine (mdifferentiableAt_atlas (chart_mem_atlas ℂ p)
      (mem_chart_source ℂ p)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)] with q hq
    show conj (coord (chartAt _ (fold (swap p))) (swap q)) = coord (chartAt _ (fold p)) q
    rw [fold_swap, coord_swap (chart_mem_atlas _ _) hq, Complex.conj_conj]

/-- In the charts the first copy is the inclusion of the half-plane. -/
theorem writtenInExtChartAt_upper (s : S) :
    writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℂ) s (upper : S → Double S)
      =ᶠ[𝓝[range (𝓡∂ 2)] extChartAt (𝓡∂ 2) s s] StatementNotions.OpenModuli.toComplex := by
  filter_upwards [extChartAt_target_mem_nhdsWithin s] with v hv
  refine (coord_upper _ _).trans ?_
  exact congrArg StatementNotions.OpenModuli.toComplex ((extChartAt (𝓡∂ 2) s).right_inv hv)

theorem hasMFDerivAt_upper (s : S) : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (upper : S → Double S) s
    (StatementNotions.OpenModuli.toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
  ⟨isClosedEmbedding_upper.continuous.continuousAt,
    StatementNotions.OpenModuli.toComplex.hasFDerivWithinAt.congr_of_eventuallyEq
      (writtenInExtChartAt_upper s)
      ((writtenInExtChartAt_upper s).eq_of_nhdsWithin (mem_range_self _))⟩

/-- The surface is a half of its double. -/
theorem isHalf_upper : IsHalf (swap : Double S → Double S) upper where
  isClosedEmbedding := isClosedEmbedding_upper
  mem_or_mem p := by
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower p
    exacts [.inl ⟨s, rfl⟩, .inr ⟨s, rfl⟩]
  apply_eq s h := by
    obtain ⟨t, ht⟩ := h
    obtain ⟨rfl, -⟩ := upper_eq_lower_iff.1 ht
    exact ht.symm
  mem_boundary_iff s := by
    rw [eq_comm, swap_upper, upper_eq_lower_iff]
    exact (and_iff_right rfl).symm
  contMDiff s := contMDiffAt_iff.2 ⟨isClosedEmbedding_upper.continuous.continuousAt,
    StatementNotions.OpenModuli.toComplex.contDiff.contDiffWithinAt.congr_of_eventuallyEq
      (writtenInExtChartAt_upper s)
      ((writtenInExtChartAt_upper s).eq_of_nhdsWithin (mem_range_self _))⟩
  mfderiv_ne_zero s := by
    rw [(hasMFDerivAt_upper s).mfderiv]
    show StatementNotions.OpenModuli.toComplex _ ≠ 0
    rw [ne_eq, EmbeddingLike.map_eq_zero_iff]
    simp
  mfderiv_eq s := by
    rw [(hasMFDerivAt_upper s).mfderiv]
    show StatementNotions.OpenModuli.toComplex _ = Complex.I * StatementNotions.OpenModuli.toComplex _
    rw [StatementNotions.OpenModuli.toComplex_apply, StatementNotions.OpenModuli.toComplex_apply]
    apply Complex.ext <;> simp

end Double

end BareCurves
