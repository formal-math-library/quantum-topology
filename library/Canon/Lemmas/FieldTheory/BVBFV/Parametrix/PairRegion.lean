/-
The region of nearby pairs on which the shifted angular form can be pulled back.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.BoundaryShift
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.ConeEstimate
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The region of nearby pairs of points

For an immersion `e` and a shift `s` pointing into `∂₁M` and out of `∂₂M` there are a neighbourhood
of the diagonal and a radius such that there the difference `e x - e y` is not normal at `y`, and
no multiple of it of length at least one is within the radius of `s y` modulo the normal space
when `x ∈ ∂₁M` or `y ∈ ∂₂M`.

## Main results

* `BVBFV.exists_pairRegion`: the region and the radius.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} (P : PolarisedManifold n) {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Near every point the differences of an immersion are not normal. -/
theorem exists_nhds_eq_of_orthogonal {e : P.M → F}
    (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) ∞ e)
    (hinj : ∀ x, Function.Injective (mvfderiv (𝓡∂ (n + 1)) e x)) (x₀ : P.M) :
    ∃ V ∈ 𝓝 x₀, ∀ x ∈ V, ∀ y ∈ V,
      (∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) e y v) (e x - e y) = 0) → x = y := by
  set I := 𝓡∂ (n + 1)
  set φ := extChartAt I x₀
  obtain ⟨G, κ, hκ, -, hG⟩ := exists_chartExtension he x₀ (mem_extChartAt_source x₀) (hinj x₀)
  obtain ⟨r, hr, hval, hest⟩ := hG (κ / 2) (by positivity)
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x₀) r, inter_mem
    ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
    ((continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)),
    fun x hx y hy horth => ?_⟩
  have hax := hval _ ⟨hx.2, extChartAt_target_subset_range x₀ (φ.map_source hx.1)⟩
  have hay := hval _ ⟨hy.2, extChartAt_target_subset_range x₀ (φ.map_source hy.1)⟩
  rw [φ.left_inv hx.1] at hax
  rw [φ.left_inv hy.1] at hay
  obtain ⟨hlow, hdiff⟩ := hest _ hy.2
  have h0 : φ x - φ y = 0 := eq_zero_of_orthogonal (fderiv ℝ G (φ y)) hlow (η := κ / 2)
    (by linarith)
    (u := e x - e y) (by rw [← hax.2.1, ← hay.2.1]; exact hdiff _ hx.2) fun v => by
      rw [hay.2.2 v]
      exact horth _
  exact φ.injOn hx.1 hy.1 (sub_eq_zero.1 h0)

/-- Near a boundary point at which the shift is the image of `ξ`, a difference close to the shift
modulo the normal space keeps the sign of the first coordinate of `ξ`. -/
theorem exists_nhds_mul_pos {e s : P.M → F} (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) ∞ e)
    (hs : Continuous s) (hinj : ∀ x, Function.Injective (mvfderiv (𝓡∂ (n + 1)) e x))
    (x₀ : P.M) {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ 0 ≠ 0)
    (hsξ : mvfderiv (𝓡∂ (n + 1)) e x₀ ξ = s x₀) :
    ∃ V ∈ 𝓝 x₀, ∃ ε₀ > 0, ∀ x ∈ V, ∀ y ∈ V, ∀ ρ : ℝ, 0 ≤ ρ → ∀ c : F,
      (∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) e y v) c = 0) →
        ‖ρ • (e x - e y) + c - s y‖ ≤ ε₀ →
          0 < ξ 0 * (extChartAt (𝓡∂ (n + 1)) x₀ x 0 - extChartAt (𝓡∂ (n + 1)) x₀ y 0) := by
  set I := 𝓡∂ (n + 1)
  set φ := extChartAt I x₀
  obtain ⟨G, κ, hκ, hGs, hG⟩ := exists_chartExtension he x₀ (mem_extChartAt_source x₀) (hinj x₀)
  have hξ' : 0 < |ξ 0| := abs_pos.2 hξ
  set η : ℝ := min (κ / 2) (κ * |ξ 0| / (10 * (‖ξ‖ + 1))) with hηdef
  have hη : 0 < η := by positivity
  set δ : ℝ := κ * |ξ 0| / 10 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨r, hr, hval, hest⟩ := hG η hη
  -- the shift stays close to the image of `ξ`
  set f : P.M → F := fun y => s y - fderiv ℝ G (φ y) ξ with hfdef
  have hf0 : f x₀ = 0 := by
    have h := hval (φ x₀) ⟨Metric.mem_ball_self hr, mem_range_self _⟩
    rw [φ.left_inv (mem_extChartAt_source x₀)] at h
    rw [hfdef]
    simp only
    rw [h.2.2 ξ, tangentCoordChange_self (mem_extChartAt_source x₀), hsξ, sub_self]
  have hfc : ContinuousAt f x₀ := hs.continuousAt.sub
    (((hGs.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt.comp
      (continuousAt_extChartAt x₀))
  have hfV : ∀ᶠ y in 𝓝 x₀, ‖f y‖ < δ := by
    refine hfc.norm.eventually (Iio_mem_nhds ?_)
    simpa [hf0] using hδ
  refine ⟨(φ.source ∩ φ ⁻¹' Metric.ball (φ x₀) r) ∩ {y | ‖f y‖ < δ}, inter_mem (inter_mem
    ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
    ((continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))) hfV,
    δ, hδ, fun x hx y hy ρ hρ c hc hnear => ?_⟩
  have hax := hval _ ⟨hx.1.2, extChartAt_target_subset_range x₀ (φ.map_source hx.1.1)⟩
  have hay := hval _ ⟨hy.1.2, extChartAt_target_subset_range x₀ (φ.map_source hy.1.1)⟩
  rw [φ.left_inv hx.1.1] at hax
  rw [φ.left_inv hy.1.1] at hay
  obtain ⟨hlow, hdiff⟩ := hest _ hy.1.2
  refine mul_apply_pos_of_near_cone (fderiv ℝ G (φ y)) (h := φ x - φ y) (u := e x - e y)
    (s := s y) (δ := δ) hlow hη.le (min_le_left _ _)
    (by rw [← hax.2.1, ← hay.2.1]; exact hdiff _ hx.1.2) hρ (fun v => ?_) hnear hy.2.le ?_
  · rw [hay.2.2 v]
    exact hc _
  · have h1 : η * ‖ξ‖ ≤ κ * |ξ 0| / 10 := by
      have h2 := min_le_right (κ / 2) (κ * |ξ 0| / (10 * (‖ξ‖ + 1)))
      calc η * ‖ξ‖ ≤ κ * |ξ 0| / (10 * (‖ξ‖ + 1)) * (‖ξ‖ + 1) :=
            mul_le_mul h2 (by linarith) (norm_nonneg _) (by positivity)
        _ = κ * |ξ 0| / 10 := by field_simp
    have h3 : 0 < κ * |ξ 0| := by positivity
    linarith

/-- **The region.** -/
theorem exists_pairRegion {e s : P.M → F} (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) ∞ e)
    (hs : Continuous s) (hinj : ∀ x, Function.Injective (mvfderiv (𝓡∂ (n + 1)) e x))
    (hA : ∀ z ∈ P.aPart, ∃ ξ : EuclideanSpace ℝ (Fin (n + 1)), 0 < ξ 0 ∧
      mvfderiv (𝓡∂ (n + 1)) e (P.incl z) ξ = s (P.incl z))
    (hB : ∀ z ∈ P.bPart, ∃ ξ : EuclideanSpace ℝ (Fin (n + 1)), ξ 0 < 0 ∧
      mvfderiv (𝓡∂ (n + 1)) e (P.incl z) ξ = s (P.incl z)) :
    ∃ ε > 0, ∃ O : Set (P.M × P.M), IsOpen O ∧ (∀ x, (x, x) ∈ O) ∧
      (∀ q ∈ O, q.1 ≠ q.2 →
        ¬∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) e q.2 v) (e q.1 - e q.2) = 0) ∧
      ∀ q ∈ O, (q.1 ∈ P.incl '' P.aPart ∨ q.2 ∈ P.incl '' P.bPart) → ∀ ρ : ℝ, 1 ≤ ρ → ∀ c : F,
        (∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) e q.2 v) c = 0) →
          ε < ‖ρ • (e q.1 - e q.2) + c - s q.2‖ := by
  classical
  set I := 𝓡∂ (n + 1)
  choose V hV hVn using fun x => exists_nhds_eq_of_orthogonal P he hinj x
  have hpart : ∀ z : P.N, ∃ U ∈ 𝓝 (P.incl z), ∃ ε₀ > 0,
      ∀ x ∈ U, ∀ y ∈ U, (z ∈ P.aPart ∧ I.IsBoundaryPoint x ∨ z ∈ P.bPart ∧ I.IsBoundaryPoint y) →
        ∀ ρ : ℝ, 1 ≤ ρ → ∀ c : F, (∀ v, inner ℝ (mvfderiv I e y v) c = 0) →
          ε₀ < ‖ρ • (e x - e y) + c - s y‖ := by
    intro z
    have hsrc : (extChartAt I (P.incl z)).source ∈ 𝓝 (P.incl z) :=
      (isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)
    by_cases hz : z ∈ P.aPart
    · obtain ⟨ξ, hξ, hsξ⟩ := hA z hz
      obtain ⟨U, hU, ε₀, hε₀, h⟩ := exists_nhds_mul_pos P he hs hinj _ hξ.ne' hsξ
      refine ⟨U ∩ (extChartAt I (P.incl z)).source, inter_mem hU hsrc, ε₀, hε₀,
        fun x hx y hy hor ρ hρ c hc => ?_⟩
      obtain ⟨-, hxb⟩ | ⟨hzb, -⟩ := hor
      · by_contra hle
        have hpos := h x hx.1 y hy.1 ρ (by linarith) c hc (not_lt.1 hle)
        rw [(Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hx.2).1 hxb] at hpos
        have := Manifold.zero_le_extChartAt_apply_zero (m := n + 1) (P.incl z) y
        nlinarith
      · exact absurd hz hzb
    · obtain ⟨ξ, hξ, hsξ⟩ := hB z hz
      obtain ⟨U, hU, ε₀, hε₀, h⟩ := exists_nhds_mul_pos P he hs hinj _ hξ.ne hsξ
      refine ⟨U ∩ (extChartAt I (P.incl z)).source, inter_mem hU hsrc, ε₀, hε₀,
        fun x hx y hy hor ρ hρ c hc => ?_⟩
      obtain ⟨hza, -⟩ | ⟨-, hyb⟩ := hor
      · exact absurd hza hz
      · by_contra hle
        have hpos := h x hx.1 y hy.1 ρ (by linarith) c hc (not_lt.1 hle)
        rw [(Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hy.2).1 hyb] at hpos
        have := Manifold.zero_le_extChartAt_apply_zero (m := n + 1) (P.incl z) x
        nlinarith
  choose U hU ε₀ hε₀ hUε using hpart
  set A := P.incl '' P.aPart
  set B := P.incl '' P.bPart
  have hAc : IsClosed A :=
    ((P.isClopen_aPart.1).isCompact.image P.smooth_incl.continuous).isClosed
  have hBc : IsClosed B :=
    ((P.isClopen_aPart.2.isClosed_compl).isCompact.image P.smooth_incl.continuous).isClosed
  -- the neighbourhoods of the points of one part miss the other
  set U' : P.N → Set P.M := fun z => interior (U z) ∩ (if z ∈ P.aPart then B else A)ᶜ with hU'
  have hU'o : ∀ z, IsOpen (U' z) := fun z =>
    isOpen_interior.inter (by split_ifs <;> [exact hBc.isOpen_compl; exact hAc.isOpen_compl])
  have hU'm : ∀ z, P.incl z ∈ U' z := fun z => by
    refine ⟨mem_interior_iff_mem_nhds.2 (hU z), ?_⟩
    split_ifs with hz <;> rintro ⟨w, hw, hwz⟩
    · exact hw (injective_incl P hwz ▸ hz)
    · exact hz (injective_incl P hwz ▸ hw)
  obtain ⟨t, ht⟩ : ∃ t : Finset P.N, range P.incl ⊆ ⋃ z ∈ t, U' z :=
    (isCompact_range P.smooth_incl.continuous).elim_finite_subcover _ hU'o (by
      rintro _ ⟨z, rfl⟩
      exact mem_iUnion.2 ⟨z, hU'm z⟩)
  obtain ⟨ε, hεt, hε⟩ := (((Finset.eventually_all t).2 fun z _ =>
    eventually_of_mem (Ioc_mem_nhdsGT (hε₀ z)) fun _ h => h.2).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  refine ⟨ε, hε, (⋃ x, interior (V x) ×ˢ interior (V x)) ∩
      ((A ×ˢ univ ∪ univ ×ˢ B)ᶜ ∪ ⋃ z ∈ t, U' z ×ˢ U' z), ?_, fun x => ⟨?_, ?_⟩,
    fun q hq hne horth => ?_, fun q hq hor ρ hρ c hc => ?_⟩
  · exact (isOpen_iUnion fun x => isOpen_interior.prod isOpen_interior).inter
      (((hAc.prod isClosed_univ).union (isClosed_univ.prod hBc)).isOpen_compl.union
        (isOpen_biUnion fun z _ => (hU'o z).prod (hU'o z)))
  · exact mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hV x),
      mem_interior_iff_mem_nhds.2 (hV x)⟩
  · by_cases hx : x ∈ range P.incl
    · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht hx)
      exact Or.inr (mem_iUnion₂.2 ⟨z, hz, hxz, hxz⟩)
    · refine Or.inl ?_
      rintro (⟨⟨w, -, hw⟩, -⟩ | ⟨-, ⟨w, -, hw⟩⟩) <;> exact hx ⟨w, hw⟩
  · obtain ⟨x, hx1, hx2⟩ := mem_iUnion.1 hq.1
    exact hne (hVn x q.1 (interior_subset hx1) q.2 (interior_subset hx2) horth)
  · obtain hn | hq' := hq.2
    · rcases hor with h | h
      · exact absurd (Or.inl ⟨h, mem_univ _⟩) hn
      · exact absurd (Or.inr ⟨mem_univ _, h⟩) hn
    obtain ⟨z, hz, hq1, hq2⟩ := mem_iUnion₂.1 hq'
    refine lt_of_le_of_lt (hεt z hz) (hUε z q.1 (interior_subset hq1.1) q.2
      (interior_subset hq2.1) ?_ ρ hρ c hc)
    rcases hor with h | h
    · have hza : z ∈ P.aPart := by
        by_contra hza
        have := hq1.2
        rw [if_neg hza] at this
        exact this h
      obtain ⟨w, -, hw⟩ := h
      exact Or.inl ⟨hza, hw ▸ isBoundaryPoint_incl P w⟩
    · have hza : z ∈ P.bPart := fun hza => by
        have := hq2.2
        rw [if_pos hza] at this
        exact this h
      obtain ⟨w, -, hw⟩ := h
      exact Or.inr ⟨hza, hw ▸ isBoundaryPoint_incl P w⟩

end BVBFV
