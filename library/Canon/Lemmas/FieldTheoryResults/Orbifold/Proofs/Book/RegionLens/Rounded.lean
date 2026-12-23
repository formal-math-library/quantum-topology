/-
The rounded handlebody next to its surface.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Region
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The rounded handlebody next to its surface

Where a function is not negative and has no critical zero, the points where it is positive are
dense and connected near every point.  For the rounded handlebody this lets maps given on the
inside extend to the surface.

## Main results

* `FieldTheoryResults.Orbifold.exists_nhds_superlevel`: near a point of a regular superlevel set.
* `FieldTheoryResults.Orbifold.dense_openRounded`, `FieldTheoryResults.Orbifold.exists_nhds_openRounded`: for the
  rounded handlebody.
-/

open Set Filter Topology
open scoped ContDiff
open Canon.HandlebodyProfile (rounded)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **Near every point of a regular superlevel set its inside is connected and not empty.** -/
theorem exists_nhds_superlevel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (hreg : ∀ p, F p = 0 → fderiv ℝ F p ≠ 0) (y : {p | 0 ≤ F p}) {V : Set {p | 0 ≤ F p}}
    (hV : V ∈ 𝓝 y) : ∃ V' ∈ 𝓝 y, V' ⊆ V ∧ IsPreconnected (V' ∩ {p | 0 < F p}) ∧
      (V' ∩ {p | 0 < F p}).Nonempty := by
  obtain ⟨U, hU, hUV⟩ := mem_nhds_subtype _ y V |>.1 hV
  suffices h : ∃ U' ∈ 𝓝 (y : E), U' ⊆ U ∧ IsPreconnected (U' ∩ {p | 0 < F p}) ∧
      (U' ∩ {p | 0 < F p}).Nonempty by
    obtain ⟨U', hU', hsub, hc, p, hp, hp'⟩ := h
    refine ⟨Subtype.val ⁻¹' U', continuous_subtype_val.continuousAt hU',
      (preimage_mono hsub).trans hUV, ?_, ⟨⟨p, le_of_lt (a := (0 : ℝ)) hp'⟩, hp, hp'⟩⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have e : Subtype.val '' (Subtype.val ⁻¹' U' ∩ {p : {p | 0 ≤ F p} | 0 < F p}) =
        U' ∩ {p | 0 < F p} := by
      ext p
      exact ⟨by rintro ⟨q, hq, rfl⟩; exact hq, fun hp => ⟨⟨p, le_of_lt (a := (0 : ℝ)) hp.2⟩, hp, rfl⟩⟩
    exact e ▸ hc
  rcases (show (0 : ℝ) ≤ F y from y.2).lt_or_eq with hpos | hzero
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (inter_mem hU ((isOpen_lt continuous_const hF.continuous).mem_nhds hpos))
    refine ⟨Metric.ball (y : E) ε, Metric.ball_mem_nhds _ hε, fun p hp => (hball hp).1, ?_,
      ⟨y, Metric.mem_ball_self hε, hpos⟩⟩
    rw [inter_eq_left.2 fun p hp => (hball hp).2]
    exact (convex_ball _ _).isPreconnected
  · have hs : HasStrictFDerivAt F (fderiv ℝ F y) (y : E) :=
      hF.contDiffAt.hasStrictFDerivAt (by simp)
    have hr : (fderiv ℝ F (y : E)).range = ⊤ :=
      LinearMap.range_eq_top.2 (LinearMap.surjective
        fun h => hreg _ hzero.symm (ContinuousLinearMap.coe_inj.1 h))
    set e := hs.implicitToOpenPartialHomeomorph F _ hr
    have hy : (y : E) ∈ e.source := hs.mem_implicitToOpenPartialHomeomorph_source hr
    have he₀ : e y = (0, 0) := by
      rw [hs.implicitToOpenPartialHomeomorph_self hr, ← hzero]
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds
      (e.map_source hy)) ((e.continuousAt_symm (e.map_source hy)).preimage_mem_nhds
        (by rwa [e.left_inv hy])))
    refine ⟨e.source ∩ e ⁻¹' Metric.ball (e y) ε,
      inter_mem (e.open_source.mem_nhds hy)
        ((e.continuousAt hy).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)),
      fun p hp => e.left_inv hp.1 ▸ (hball hp.2).2, ?_, ?_⟩
    · have key : e.source ∩ e ⁻¹' Metric.ball (e y) ε ∩ {p | 0 < F p} =
          e.symm '' (Metric.ball (e y) ε ∩ {z | 0 < z.1}) := by
        ext p
        constructor
        · rintro ⟨⟨hp, hb⟩, hF'⟩
          refine ⟨e p, ⟨hb, ?_⟩, e.left_inv hp⟩
          show 0 < (e p).1
          rwa [hs.implicitToOpenPartialHomeomorph_fst hr]
        · rintro ⟨z, ⟨hb, hz⟩, rfl⟩
          have ht := (hball hb).1
          refine ⟨⟨e.map_target ht, by rwa [mem_preimage, e.right_inv ht]⟩, ?_⟩
          show 0 < F (e.symm z)
          rwa [← hs.implicitToOpenPartialHomeomorph_fst hr, e.right_inv ht]
      rw [key]
      exact ((convex_ball _ _).inter
        (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)).isPreconnected.image _
        (e.continuousOn_symm.mono fun z hz => (hball hz.1).1)
    · have hz : ((ε / 2, 0) : ℝ × (fderiv ℝ F (y : E)).ker) ∈ Metric.ball (e y) ε := by
        rw [he₀, Metric.mem_ball, Prod.dist_eq]
        simp [abs_of_pos hε, hε]
      have ht := (hball hz).1
      refine ⟨e.symm _, ⟨e.map_target ht, by rwa [mem_preimage, e.right_inv ht]⟩, ?_⟩
      show 0 < F (e.symm _)
      rw [← hs.implicitToOpenPartialHomeomorph_fst hr, e.right_inv ht]
      exact half_pos hε

variable (g : ℕ)

/-- The rounded profile in the coordinates of the domain of the charts. -/
def planeRounded (p : ℝ × ℝ × ℝ) : ℝ :=
  planeProfile g (p.1, p.2.1) - p.2.2 ^ 2

/-- The rounded profile is smooth in these coordinates. -/
theorem contDiff_planeRounded : ContDiff ℝ ∞ (planeRounded g) :=
  ((Canon.HandlebodyProfile.contDiff_profile g).comp
    (Skein.ofCoords3.contDiff.comp (by fun_prop))).sub (by fun_prop)

/-- These coordinates of the rounded profile. -/
theorem planeRounded_eq (p : ℝ × ℝ × ℝ) : planeRounded g p = rounded g (Skein.ofCoords3 p) := by
  have e : planeProfile g (p.1, p.2.1) = Canon.HandlebodyProfile.profile g (Skein.ofCoords3 p) :=
    Canon.HandlebodyProfile.profile_congr (by simp [Skein.ofCoords3]) (by simp [Skein.ofCoords3])
  simp [planeRounded, rounded, e, Skein.ofCoords3]

/-- Zero is a regular value. -/
theorem fderiv_planeRounded_ne_zero {p : ℝ × ℝ × ℝ} (hp : planeRounded g p = 0) :
    fderiv ℝ (planeRounded g) p ≠ 0 := by
  rw [show planeRounded g = rounded g ∘ Skein.ofCoords3 from funext (planeRounded_eq g),
    fderiv_comp p ((Canon.HandlebodyProfile.contDiff_rounded g).differentiable (by simp) _)
      Skein.ofCoords3.differentiableAt, ContinuousLinearMap.fderiv]
  intro h
  refine Canon.HandlebodyProfile.fderiv_rounded_ne_zero (planeRounded_eq g p ▸ hp) ?_
  ext v
  simpa using congrArg (fun L => L (Knot.coords3 v)) h

/-- The rounded handlebody with its surface is where the profile is not negative. -/
theorem closedRounded_eq : closedRounded g = {p | 0 ≤ planeRounded g p} := by
  ext p
  exact (sub_nonneg (a := planeProfile g (p.1, p.2.1)) (b := p.2.2 ^ 2)).symm

/-- Its inside is where the profile is positive. -/
theorem openRounded_eq : openRounded g = {p | 0 < planeRounded g p} := by
  ext p
  exact (sub_pos (a := planeProfile g (p.1, p.2.1)) (b := p.2.2 ^ 2)).symm

/-- The rounded handlebody with its surface is compact. -/
theorem isCompact_closedRounded : IsCompact (closedRounded g) := by
  have e : closedRounded g = Knot.coords3 '' {q | 0 ≤ rounded g q} := by
    ext p
    rw [mem_closedRounded_iff]
    exact ⟨fun hp => ⟨_, hp, Skein.coords3_ofCoords3 p⟩,
      fun ⟨q, hq, e⟩ => by rw [← e, Skein.ofCoords3_coords3]; exact hq⟩
  rw [e]
  exact (Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const (Canon.HandlebodyProfile.contDiff_rounded g).continuous)
    (Canon.HandlebodyProfile.isBounded_rounded_nonneg g)).image Knot.coords3.continuous

instance : CompactSpace (closedRounded g) :=
  isCompact_iff_compactSpace.1 (isCompact_closedRounded g)

/-- **Near every point the inside is connected.** -/
theorem exists_nhds_openRounded (y : closedRounded g) {V : Set (closedRounded g)} (hV : V ∈ 𝓝 y) :
    ∃ V' ∈ 𝓝 y, V' ⊆ V ∧ IsPreconnected (V' ∩ Subtype.val ⁻¹' openRounded g) ∧
      (V' ∩ Subtype.val ⁻¹' openRounded g).Nonempty := by
  revert y V
  rw [openRounded_eq, closedRounded_eq]
  exact fun y _ hV => exists_nhds_superlevel (contDiff_planeRounded g)
    (fun _ => fderiv_planeRounded_ne_zero g) y hV

/-- **The inside is dense.** -/
theorem dense_openRounded : Dense (Subtype.val ⁻¹' openRounded g : Set (closedRounded g)) :=
  fun y => mem_closure_iff_nhds.2 fun V hV => by
    obtain ⟨V', -, hsub, -, z, hz⟩ := exists_nhds_openRounded g y hV
    exact ⟨z, hsub hz.1, hz.2⟩

end FieldTheoryResults.Orbifold

end
