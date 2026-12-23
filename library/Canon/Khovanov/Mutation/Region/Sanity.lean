/-
Tests for Wehrli's category of decorated cobordisms over a region of the plane.
-/
import Canon.Khovanov.Mutation.Region
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Capsule
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.OddFamily
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ThreeDots
import Canon.Lemmas.Khovanov.MarkedRegion.ClosedRelations
import Canon.Lemmas.Khovanov.MarkedRegion.Curve
import Canon.Lemmas.Khovanov.MarkedRegion.EssentialCircle
import Canon.Lemmas.Khovanov.MarkedRegion.SurfaceEquation
import Canon.Lemmas.Khovanov.MarkedRegion.TangentCone
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Tests for decorated cobordisms over a region of the plane

Regions: the plane, the disc and an annulus are examples, a circle is none.  The regions are the
closed sets with smooth boundary.

Curves: the empty curve, a diameter of the disc and a circle about the hole of the annulus are
examples.  A curve has an even number of ends.

Dots: in every region only the number of dots on each connected part of a surface matters, and in a
connected region two of them may be exchanged for a sphere with three dots.

Closed surfaces: in every region without marked points they have a value in the polynomials over
`𝔽₂`, and in the plane these are the endomorphisms of the empty curve.

Circles: in the plane a circle is the direct sum of two empty curves.  A circle about the hole of an
annulus has only the zero morphism to the empty curve, but its identity is not zero.
-/

namespace Supplements.MarkedRegion.Sanity

open Set Metric Filter CategoryTheory BarNatan.EmbeddedCob3 ComparisonTheorems.WehrliEmbedded FurtherNotions
open FurtherNotions.AnnularCobordism hiding sphere
open scoped ContDiff Topology Manifold Polynomial unitInterval

noncomputable section

variable {R R' : MarkedRegion}

/-! ### Regions and curves -/

/-- A function of the distance from `0` is regular at its zeros. -/
theorem fderiv_radial_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ t, 0 ≤ t → f t = 0 → t ≠ 0 ∧ deriv f t ≠ 0) (z : ℂ) (hz : f (‖z‖ ^ 2) = 0) :
    fderiv ℝ (fun z : ℂ => f (‖z‖ ^ 2)) z ≠ 0 := fun h' => by
  obtain ⟨h1, h2⟩ := h _ (sq_nonneg _) hz
  have h3 : HasFDerivAt (fun z : ℂ => f (‖z‖ ^ 2)) (deriv f (‖z‖ ^ 2) • (2 • innerSL ℝ z)) z :=
    ((hf.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt z
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h4 := congrArg (fun L : ℂ →L[ℝ] ℝ => L z) (h3.fderiv.symm.trans h')
  simp [h2] at h4
  exact h1 (by simp [h4])

/-- The region of the points `z` with `f (|z|²) ≤ 0`. -/
def radial (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (h : ∀ t, 0 ≤ t → f t = 0 → t ≠ 0 ∧ deriv f t ≠ 0)
    (P : Finset ℂ) (hP : ∀ z ∈ P, f (‖z‖ ^ 2) = 0) : MarkedRegion :=
  have hu : ContDiff ℝ ∞ fun z : ℂ => f (‖z‖ ^ 2) := hf.comp (contDiff_norm_sq ℝ)
  ⟨((fun z => f (‖z‖ ^ 2)) ⁻¹' Iic 0, P), ⟨_, hu, rfl, fderiv_radial_ne_zero hf h⟩, by
    rw [frontier_preimage_Iic hu.continuous (fderiv_radial_ne_zero hf h)]
    exact hP⟩

/-- The boundary of a region `f (|z|²) ≤ 0`. -/
theorem mem_frontier_radial {f hf h P hP} {z : ℂ} :
    z ∈ frontier (radial f hf h P hP).carrier ↔ f (‖z‖ ^ 2) = 0 :=
  Set.ext_iff.1 (frontier_preimage_Iic (hf.comp (contDiff_norm_sq ℝ)).continuous
    (fderiv_radial_ne_zero hf h)) z

/-- Example.  The plane, without marked points. -/
def plane : MarkedRegion :=
  radial (fun _ => -1) contDiff_const (fun _ _ h => by norm_num at h) ∅ (by simp)

theorem plane_carrier : plane.carrier = univ :=
  eq_univ_of_forall fun _ => by show (-1 : ℝ) ≤ 0; norm_num

/-- Example.  The closed unit disc with marked points on its boundary. -/
def disc (P : Finset ℂ) (hP : ∀ z ∈ P, ‖z‖ = 1) : MarkedRegion :=
  radial (fun t => t - 1) (by fun_prop) (fun t _ h => by
    rw [sub_eq_zero] at h
    simp [h]) P fun z hz => by simp [hP z hz]

/-- Example.  The annulus of the points `z` with `1 ≤ |z| ≤ 2`. -/
def annulus (P : Finset ℂ) (hP : ∀ z ∈ P, ‖z‖ = 1 ∨ ‖z‖ = 2) : MarkedRegion :=
  radial (fun t => (t - 1) * (t - 4)) (by fun_prop) (fun t _ h => by
    have h1 : deriv (fun t : ℝ => (t - 1) * (t - 4)) t = 2 * t - 5 := by
      have h2 : HasDerivAt (fun t : ℝ => (t - 1) * (t - 4)) (1 * (t - 4) + (t - 1) * 1) t :=
        ((hasDerivAt_id t).sub_const 1).mul ((hasDerivAt_id t).sub_const 4)
      rw [h2.deriv]
      ring
    rw [h1]
    rcases mul_eq_zero.1 h with h | h <;> rw [sub_eq_zero] at h <;> subst h <;> norm_num)
    P fun z hz => by rcases hP z hz with h | h <;> rw [h] <;> norm_num

/-- The local equations of a smooth boundary may be glued to one equation. -/
theorem exists_equation {U : Set ℂ} (hU : IsClosed U)
    (h : ∀ p ∈ frontier U, ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, z ∈ U ↔ g z ≤ 0) :
    ∃ u : ℂ → ℝ, ContDiff ℝ ∞ u ∧ U = u ⁻¹' Iic 0 ∧ ∀ z, u z = 0 → fderiv ℝ u z ≠ 0 := by
  have h1 : ∀ p, ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ᶠ z in 𝓝 p, (z ∈ U ↔ g z ≤ 0) ∧ (g z = 0 → fderiv ℝ g z ≠ 0) := fun p => by
    by_cases hp : p ∈ frontier U
    · obtain ⟨g, hg, hgp, hgU⟩ := h p hp
      have h2 := (hg.continuous_fderiv (by simp)).continuousAt.eventually_ne hgp
      exact ⟨g, hg, hgU.and (h2.mono fun z hz _ => hz)⟩
    · by_cases hpU : p ∈ U
      · refine ⟨fun _ => -1, contDiff_const, ?_⟩
        have h2 : p ∈ interior U := by
          rw [← self_sdiff_frontier]
          exact ⟨hpU, hp⟩
        filter_upwards [mem_interior_iff_mem_nhds.1 h2] with z hz
        exact ⟨by simp [hz], by simp⟩
      · refine ⟨fun _ => 1, contDiff_const, ?_⟩
        filter_upwards [hU.isOpen_compl.mem_nhds hpU] with z hz
        exact ⟨by simpa [not_le.2 (zero_lt_one' ℝ)] using hz, by simp⟩
  choose g hg h2 using h1
  choose W hW hWo hpW using fun p => _root_.eventually_nhds_iff.1 (h2 p)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ W hWo
    fun p _ => mem_iUnion.2 ⟨p, hpW p⟩
  have hmem : ∀ {i z}, ρ i z ≠ 0 → z ∈ W i := fun {i z} h => hρ i (subset_tsupport _ h)
  have hfin : ∀ z, (Function.support fun i => ρ i z * g i z).Finite := fun z =>
    (ρ.locallyFinite.point_finite z).subset fun i hi => left_ne_zero_of_mul hi
  have hin : ∀ z ∈ U, ∀ i, ρ i z * g i z ≤ 0 := fun z hz i => by
    by_cases hi : ρ i z = 0
    · simp [hi]
    · exact mul_nonpos_of_nonneg_of_nonpos (ρ.nonneg i z) (((hW i z (hmem hi)).1).1 hz)
  have hout : ∀ z ∉ U, ∀ i, 0 ≤ ρ i z * g i z := fun z hz i => by
    by_cases hi : ρ i z = 0
    · simp [hi]
    · exact mul_nonneg (ρ.nonneg i z) (not_le.1 fun h => hz (((hW i z (hmem hi)).1).2 h)).le
  have hu : ContDiff ℝ ∞ fun z => ∑ᶠ i, ρ i z * g i z :=
    (ρ.contMDiff_finsum_smul (g := g) fun i z _ => (hg i).contMDiff.contMDiffAt).contDiff
  have hle : ∀ z ∉ U, ∀ i, ρ i z * g i z ≤ ∑ᶠ i, ρ i z * g i z := fun z hz i =>
    single_le_finsum i (hfin z) (hout z hz)
  have hpos : ∀ {i z}, 0 < ρ i z → z ∉ U → 0 < ρ i z * g i z := fun {i z} hi hz =>
    mul_pos hi (not_le.1 fun h => hz (((hW i z (hmem hi.ne')).1).2 h))
  have hiff : ∀ z, z ∈ U ↔ ∑ᶠ i, ρ i z * g i z ≤ 0 := fun z => by
    refine ⟨fun hz => ?_, fun hz => by_contra fun hzU => ?_⟩
    · rw [finsum_eq_sum _ (hfin z)]
      exact Finset.sum_nonpos fun i _ => hin z hz i
    · obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ z)
      exact hz.not_gt ((hpos hi hzU).trans_le (hle z hzU i))
  refine ⟨_, hu, ext hiff, fun z hz h' => ?_⟩
  obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ z)
  have hzU : z ∈ U := (hiff z).2 hz.le
  -- all terms vanish
  have h0 : ρ i z * g i z = 0 := by
    refine (hin z hzU i).antisymm ?_
    have h3 := single_le_finsum (f := fun i => -(ρ i z * g i z)) i
      ((hfin z).subset fun i hi => by simpa using hi)
      fun i => neg_nonneg.2 (hin z hzU i)
    rw [finsum_neg_distrib, hz, neg_zero] at h3
    exact neg_nonpos.1 h3
  have h4 : g i z = 0 := (mul_eq_zero.1 h0).resolve_left hi.ne'
  obtain ⟨v, hv⟩ : ∃ v, 0 < fderiv ℝ (g i) z v := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 ((hW i z (hmem hi.ne')).2 h4)
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨-v, by simpa using h⟩
    · exact ⟨v, h⟩
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hd : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f →
      HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 := fun f hf => by
    have h := (hf.differentiable (by simp) (z + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hline
    rw [zero_smul, add_zero] at h
    exact h
  have h5 := ((hd _ (ρ i).contMDiff.contDiff).mul (hd _ (hg i))).tendsto_slope_zero_right
  have h6 := (hd _ hu).tendsto_slope_zero_right
  have h7 := le_of_tendsto_of_tendsto h5 h6 ?_
  · simp only [zero_smul, add_zero, h4, mul_zero, zero_add, h'] at h7
    exact h7.not_gt (mul_pos hi hv)
  · have h8 := (hd _ (hg i)).tendsto_slope_zero_right.eventually_const_lt hv
    have h9 : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • v ∈ W i := by
      refine (hline.continuousAt.eventually_mem ?_).filter_mono nhdsWithin_le_nhds
      simpa using (hWo i).mem_nhds (hmem hi.ne')
    filter_upwards [h8, h9, self_mem_nhdsWithin] with t ht htW ht0
    have h10 : z + t • v ∉ U := fun h => by
      have h11 := (hW i _ htW).1.1 h
      simp only [zero_smul, add_zero, zero_add, h4, sub_zero, smul_eq_mul] at ht
      exact h11.not_gt ((pos_iff_pos_of_mul_pos ht).1 (inv_pos.2 ht0))
    have h12 := hle _ h10 i
    simp only [Pi.mul_apply, zero_smul, add_zero, zero_add, h4, mul_zero, sub_zero, smul_eq_mul, hz]
    exact mul_le_mul_of_nonneg_left h12 (inv_pos.2 ht0).le

/-- The regions are the closed sets with smooth boundary: near a point of its boundary the set is
one side of a smooth curve.  Any finite set of points of the boundary may be marked. -/
theorem exists_region_iff {U : Set ℂ} {P : Finset ℂ} :
    (∃ R : MarkedRegion, R.carrier = U ∧ R.marked = P) ↔ IsClosed U ∧ ↑P ⊆ frontier U ∧
      ∀ p ∈ frontier U, ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧
        ∀ᶠ z in 𝓝 p, z ∈ U ↔ g z ≤ 0 := by
  refine ⟨?_, fun ⟨hU, hP, h⟩ => ⟨⟨(U, P), exists_equation hU h, hP⟩, rfl, rfl⟩⟩
  rintro ⟨R, rfl, rfl⟩
  obtain ⟨u, hu, hR, h⟩ := R.2.1
  have hR' : R.carrier = u ⁻¹' Iic 0 := hR
  refine ⟨hR' ▸ isClosed_Iic.preimage hu.continuous, R.2.2, fun p hp => ⟨u, hu, h p ?_,
    .of_forall fun z => by rw [hR']; rfl⟩⟩
  rwa [hR', frontier_preimage_Iic hu.continuous h] at hp

/-- A region is the closure of an open set. -/
theorem closure_interior_carrier (R : MarkedRegion) : closure (interior R.carrier) = R.carrier := by
  obtain ⟨u, hu, hR, h⟩ := R.2.1
  rw [carrier, hR]
  refine (closure_minimal interior_subset (isClosed_Iic.preimage hu.continuous)).antisymm
    fun p hp => by_contra fun hpi => ?_
  have h1 : ∀ᶠ q in 𝓝 p, 0 ≤ u q := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hpi] with q hq
    exact not_lt.1 fun h0 => hq (subset_closure (mem_interior_iff_mem_nhds.2
      ((hu.continuous.continuousAt.eventually_lt_const h0).mono fun z hz => le_of_lt hz)))
  have h2 : u p = 0 := le_antisymm hp h1.self_of_nhds
  exact h p h2 (IsLocalMin.fderiv_eq_zero (h1.mono fun q hq => h2.le.trans hq))

/-- A marked point is a limit of points outside the region. -/
theorem mem_closure_compl {p : ℂ} (hp : p ∈ R.marked) : p ∈ closure R.carrierᶜ := by
  have h := R.2.2 hp
  rw [frontier_eq_closure_inter_closure] at h
  exact h.2

/-- A circle is no region. -/
theorem carrier_ne_sphere (R : MarkedRegion) : R.carrier ≠ sphere 0 1 := fun h => by
  have h1 := closure_interior_carrier R
  rw [h, interior_sphere _ one_ne_zero, closure_empty] at h1
  exact (NormedSpace.sphere_nonempty.2 zero_le_one).ne_empty h1.symm

/-- Example.  The empty curve, in a region without marked points. -/
def emptyCurve (hR : R.marked = ∅) : CobEll R :=
  ⟨∅, isCompact_empty, by simp, by simp [hR]⟩

/-- The points of the disc and of its boundary. -/
theorem mem_disc {P : Finset ℂ} {hP : ∀ z ∈ P, ‖z‖ = 1} {z : ℂ} :
    (z ∈ (disc P hP).carrier ↔ ‖z‖ ≤ 1) ∧ (z ∈ frontier (disc P hP).carrier ↔ ‖z‖ = 1) := by
  refine ⟨sub_nonpos.trans (sq_le_one_iff₀ (norm_nonneg z)), mem_frontier_radial.trans ?_⟩
  rw [sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]

/-- The diameter of the disc from `-1` to `1` is properly embedded. -/
theorem isProper_diameter {hP : ∀ z ∈ ({-1, 1} : Finset ℂ), ‖z‖ = 1} :
    IsCompact (closedBall (0 : ℂ) 1 ∩ {z | z.im = 0}) ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ∩ {z | z.im = 0},
        IsNeatAt (disc {-1, 1} hP).carrier (closedBall (0 : ℂ) 1 ∩ {z | z.im = 0}) p) ∧
        closedBall (0 : ℂ) 1 ∩ {z | z.im = 0} ∩ frontier (disc {-1, 1} hP).carrier =
          (disc {-1, 1} hP).marked := by
  have hr : ∀ z : ℂ, z.im = 0 → (‖z‖ = 1 ↔ z = -1 ∨ z = 1) := fun z h => by
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext rfl h.symm⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one, or_comm]
    norm_cast
  refine ⟨(isCompact_closedBall _ _).inter_right
    (isClosed_eq Complex.continuous_im continuous_const), fun p hp => ⟨Complex.im,
      Complex.imCLM.contDiff, Eventually.of_forall fun q => ?_, Complex.I, fun h => ?_, ?_⟩, ?_⟩
  · exact and_congr_left fun _ => mem_closedBall_zero_iff.trans mem_disc.1.symm
  · -- the point `p` moves with unit speed along the circle
    have h0 := mem_disc.2.1 h
    have h1 : p * p = 1 := by rcases (hr p hp.2).1 h0 with rfl | rfl <;> norm_num
    have h2 : HasDerivAt (fun t : ℝ => p * Complex.exp (t * (p * Complex.I))) Complex.I 0 :=
      ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (p * Complex.I)).cexp).const_mul
        p).congr_deriv (by simp [← mul_assoc, h1])
    have h3 := (h2.hasFDerivAt.hasFDerivWithinAt (s := univ)).mapsTo_tangent_cone
      (show (1 : ℝ) ∈ tangentConeAt ℝ univ 0 by simp)
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one] at h3
    refine tangentConeAt_mono (fun q hq => ?_) h3
    obtain ⟨t, -, rfl⟩ := hq
    rw [mem_disc.2, norm_mul, h0, one_mul, Complex.norm_exp]
    simp [show p.im = 0 from hp.2]
  · rw [show fderiv ℝ Complex.im p = Complex.imCLM from Complex.imCLM.fderiv]
    simp
  · ext z
    have h1 : z ∈ ((disc {-1, 1} hP).marked : Set ℂ) ↔ z = -1 ∨ z = 1 := by
      show z ∈ (({-1, 1} : Finset ℂ) : Set ℂ) ↔ _
      simp
    rw [mem_inter_iff, mem_disc.2, h1]
    refine ⟨fun h => (hr z h.1.2).1 h.2, fun h => ?_⟩
    have h2 : z.im = 0 := by rcases h with rfl | rfl <;> simp
    have h3 := (hr z h2).2 h
    exact ⟨⟨mem_closedBall_zero_iff.2 h3.le, h2⟩, h3⟩

/-- Example.  The diameter of the disc from `-1` to `1`, a curve with two ends. -/
def diameter : CobEll (disc {-1, 1} (by simp)) :=
  ⟨closedBall 0 1 ∩ {z | z.im = 0}, isProper_diameter⟩

/-- The points of the annulus. -/
theorem mem_annulus {P : Finset ℂ} {hP : ∀ z ∈ P, ‖z‖ = 1 ∨ ‖z‖ = 2} {z : ℂ} :
    z ∈ (annulus P hP).carrier ↔ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
  show (‖z‖ ^ 2 - 1) * (‖z‖ ^ 2 - 4) ≤ 0 ↔ _
  have h := norm_nonneg z
  refine ⟨fun h' => ⟨?_, ?_⟩, fun h' => ?_⟩
  · by_contra! h1
    exact h'.not_gt (mul_pos_of_neg_of_neg (by nlinarith) (by nlinarith))
  · by_contra! h1
    exact h'.not_gt (mul_pos (by nlinarith) (by nlinarith))
  · exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith [h'.1]) (by nlinarith [h'.2])

/-- A circle about the hole of the annulus is properly embedded. -/
theorem isProper_core {r : ℝ} (h1 : 1 < r) (h2 : r < 2) {hP : ∀ z ∈ (∅ : Finset ℂ), _} :
    IsCompact (sphere (0 : ℂ) r) ∧
      (∀ p ∈ sphere (0 : ℂ) r, IsNeatAt (annulus ∅ hP).carrier (sphere 0 r) p) ∧
        sphere 0 r ∩ frontier (annulus ∅ hP).carrier = (annulus ∅ hP).marked := by
  have hn : ∀ {z : ℂ}, z ∈ sphere 0 r → ‖z‖ = r := mem_sphere_zero_iff_norm.1
  have hf : ∀ z ∈ sphere (0 : ℂ) r, z ∉ frontier (annulus ∅ hP).carrier := fun z hz h => by
    have := mem_frontier_radial.1 h
    rw [hn hz] at this
    rcases mul_eq_zero.1 this with h | h <;> nlinarith
  refine ⟨isCompact_sphere 0 r, fun p hp => ⟨fun z => ‖z‖ ^ 2 - r ^ 2,
    (contDiff_norm_sq ℝ).sub contDiff_const, Eventually.of_forall fun q => ?_, p,
      fun h => absurd h (hf p hp), ?_⟩, ?_⟩
  · rw [sub_eq_zero, sq_eq_sq₀ (norm_nonneg q) (by linarith), mem_sphere_zero_iff_norm]
    exact (and_iff_right_of_imp fun h => mem_annulus.2 ⟨by linarith, by linarith⟩).symm
  · have h3 : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2 - r ^ 2) (2 • innerSL ℝ p) p :=
      (hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const _
    have h4 : (2 • innerSL ℝ p) p = 2 * r ^ 2 := by simp [hn hp]
    rw [h3.fderiv, h4]
    positivity
  · exact (disjoint_iff_inter_eq_empty.1 (disjoint_left.2 hf)).trans Finset.coe_empty.symm

/-- Example.  A circle about the hole of the annulus. -/
def core (r : ℝ) (h1 : 1 < r) (h2 : r < 2) : CobEll (annulus ∅ (by simp)) :=
  ⟨sphere 0 r, isProper_core h1 h2⟩

/-- A curve has an even number of ends. -/
theorem even_card_marked (O : CobEll R) : Even R.marked.card := by
  obtain ⟨u, hu, hR, h⟩ := R.2.1
  have hF : ∀ z, z ∈ frontier R.carrier ↔ u z = 0 := fun z => by
    rw [carrier, hR, frontier_preimage_Iic hu.continuous h]
    rfl
  obtain ⟨-, h1⟩ := two_mul_eulerCharacteristic_of_curve hu h O.isCompact fun p hp => by
    obtain ⟨g, hg, hpg, v, hv, hgv⟩ := O.isNeatAt p hp
    exact ⟨g, hg, ⟨v, fun h => fderiv_eq_zero_of_mem_tangentConeAt (hu.differentiable (by simp) p) h
      (fun q => (hF q).1) (hv ((hF p).2 h)), hgv⟩,
        hpg.mono fun z hz => by rw [hz, carrier, hR]; rfl⟩
  have h2 : {z ∈ O.carrier | u z = 0} = R.marked := by
    rw [← O.inter_frontier]
    ext z
    simp [hF]
  rw [h2, ncard_coe_finset] at h1
  rw [← Int.even_coe_nat, ← h1]
  exact even_two_mul _

/-! ### Dots -/

/-- The decorated cobordisms from a curve to another one may be changed in the inside, and their
classes respect isotopies and the local relations. -/
def localTheory (O₁ O₂ : R.Curve) : LocalTheory (interior R.carrier ×ˢ Ioo (0 : ℝ) 1)
    (DecoratedCobordism O₁ O₂) (Hom O₁ O₂) where
  carrier := DecoratedCobordism.surface
  dots := DecoratedCobordism.dots
  cls := Hom.mk
  isOpen := isOpen_interior.prod isOpen_Ioo
  ext h1 h2 := Subtype.ext (Prod.ext h1 h2)
  isClosed W := W.isCompact.isClosed
  isSurfaceAt W p hp hp' := by
    obtain ⟨g, hg, hpg, v, -, hgv⟩ := W.isNeatAt p hp hp'.2
    obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 hpg
    refine ⟨U ∩ interior R.carrier ×ˢ univ, g, hUo.inter (isOpen_interior.prod isOpen_univ),
      ⟨hpU, hp'.1, trivial⟩, hg.contDiffOn, fun q hq => (hU q hq.1).trans
        (and_iff_right ⟨interior_subset hq.2.1, trivial⟩), fun h => hgv (by rw [h]; rfl)⟩
  finite_dots := DecoratedCobordism.finite_dots
  dots_subset := DecoratedCobordism.dots_subset
  exists_change W F P K hF hFs hK hKΩ hFW hP hPF := by
    obtain ⟨ε, hε, hW⟩ := W.exists_collar
    obtain ⟨δ, hδ, hδK⟩ := hK.exists_forall_le' (f := fun p : ℂ × ℝ => min p.2 (1 - p.2))
      (by fun_prop) (a := 0) fun p hp => lt_min (hKΩ hp).2.1 (sub_pos.2 (hKΩ hp).2.2)
    have hlow : ∀ {z : ℂ} {t : ℝ}, t < min ε δ → (z, t) ∉ K := fun {z t} ht h =>
      absurd ((hδK _ h).trans (min_le_left _ _)) (not_le.2 (ht.trans_le (min_le_right _ _)))
    have hupp : ∀ {z : ℂ} {t : ℝ}, 1 - min ε δ < t → (z, t) ∉ K := fun {z t} ht h => by
      have h1 : δ ≤ 1 - t := (hδK _ h).trans (min_le_right _ _)
      linarith [min_le_right ε δ]
    have hwall : ∀ {p : ℂ × ℝ}, p.1 ∈ frontier R.carrier → p ∉ K := fun h h' =>
      h.2 (hKΩ h').1
    refine ⟨⟨(F, P), ?_, fun p hp hp2 => ?_, ⟨min ε δ, lt_min hε hδ, fun z t => ⟨fun h => ?_,
      fun h => ?_⟩⟩, ?_, hP, hPF⟩, rfl, rfl⟩
    · refine (W.isCompact.union hK).of_isClosed_subset hF fun p hp => ?_
      by_cases h : p ∈ K
      exacts [Or.inr h, Or.inl ((hFW p h).1 hp)]
    · by_cases h : p ∈ K
      · obtain ⟨g, hg, hpg, v, hv⟩ := exists_equation_of_isSurfaceAt (hFs p hp (hKΩ h))
        refine ⟨g, hg, ?_, v, fun h' => ?_, hv⟩
        · filter_upwards [hpg, continuousAt_fst.eventually (isOpen_interior.mem_nhds (hKΩ h).1)]
            with q h1 h2
          exact h1.trans (and_iff_right ⟨interior_subset h2, trivial⟩).symm
        · rw [frontier_prod_univ_eq] at h'
          exact absurd h (hwall h'.1)
      · obtain ⟨g, hg, hpg, hv⟩ := W.isNeatAt p ((hFW p h).1 hp) hp2
        refine ⟨g, hg, ?_, hv⟩
        filter_upwards [hpg, hK.isClosed.isOpen_compl.mem_nhds h] with q h1 h2
        exact (hFW q h2).trans h1
    · exact (hFW _ (hlow h)).trans ((hW z t).1 (h.trans_le (min_le_left _ _)))
    · exact (hFW _ (hupp h)).trans ((hW z t).2 (by linarith [min_le_left ε δ]))
    · rw [← W.inter_wall]
      ext p
      exact and_congr_left fun h => hFW p (hwall h.1)
  cls_eq_of_isotopy {W W' Θ} hΘ hW hD := by
    obtain ⟨hΘc, hΘ0, ⟨Θ', hΘ', hinv⟩, C, -, hC, hfix⟩ := hΘ
    let H : I → ℂ × ℝ ≃ₜ ℂ × ℝ := fun s =>
      { toFun := Θ s
        invFun := Θ' s
        left_inv := fun x => (hinv s x).1
        right_inv := fun x => (hinv s x).2
        continuous_toFun := hΘc.continuous.comp (Continuous.prodMk_right (s : ℝ))
        continuous_invFun := hΘ'.continuous.comp (Continuous.prodMk_right (s : ℝ)) }
    refine Hom.mk_eq_of_isotopic ⟨H, ⟨hΘc.continuous.comp (by fun_prop : Continuous
      fun x : I × ℂ × ℝ => ((x.1 : ℝ), x.2)), Homeomorph.ext hΘ0, fun s q hq => ?_,
        fun s q hq => ?_⟩, hW, hD⟩
    · exact hfix s q fun h => hq (hC h).2
    · exact congrArg Prod.fst (hfix s q fun h => hq (hC h).1)
  cls_eq_add_of_neck {W W₁ W₂ e p q} he hp hq h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 :=
    sub_eq_zero.1 (Hom.mk_eq_zero (Or.inr ⟨e, ⟨he.contDiff, he.injective, he.bijective_fderiv,
      he.range_subset⟩, Or.inr (Or.inr ⟨W, W₁, W₂, p, q, hp, hq, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩,
        ⟨h7, h8⟩, ⟨h9, h10⟩, rfl⟩)⟩))
  cls_eq_zero_of_sphere {W e} he h1 h2 :=
    Hom.mk_eq_zero (Or.inr ⟨e, ⟨he.contDiff, he.injective, he.bijective_fderiv, he.range_subset⟩,
      Or.inl ⟨W, ⟨h1, h2⟩, rfl⟩⟩)
  cls_eq_of_dottedSphere {W W' e p} he h1 h2 h3 h4 h5 h6 :=
    sub_eq_zero.1 (Hom.mk_eq_zero (Or.inr ⟨e, ⟨he.contDiff, he.injective, he.bijective_fderiv,
      he.range_subset⟩, Or.inr (Or.inl ⟨W, W', p, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, rfl⟩)⟩))

/-- **Dots move**: on each connected part of a surface only the number of the dots matters. -/
theorem mk_eq_mk_of_ncard_eq {O₁ O₂ : CobEll R} {X Y : DecoratedCobordism O₁ O₂}
    (h : X.surface = Y.surface) {T : Set (ℂ × ℝ)} (hT : IsPreconnected T)
    (hTX : T ⊆ X.surface ∩ interior R.carrier ×ˢ Ioo 0 1) (hoff : X.dots \ T = Y.dots \ T)
    (hn : (X.dots ∩ T).ncard = (Y.dots ∩ T).ncard) : (Hom.mk X : O₁ ⟶ O₂) = Hom.mk Y :=
  LocalTheory.cls_eq_of_ncard_eq (L := localTheory O₁ O₂) h hT hTX hoff hn

/-- **The double dot relation** in a region with connected inside: two dots on a connected part of a
surface may be exchanged for a sphere with three dots, wherever it is added. -/
theorem doubleDot (hR : IsPreconnected (interior R.carrier)) {O₁ O₂ : CobEll R}
    {W X Y : DecoratedCobordism O₁ O₂} {T : Set (ℂ × ℝ)} (hT : IsPreconnected T)
    (hTW : T ⊆ W.surface ∩ interior R.carrier ×ˢ Ioo 0 1) {p q : ℂ × ℝ} (hp : p ∈ T \ W.dots)
    (hq : q ∈ T \ W.dots) (hpq : p ≠ q) (hX : X.surface = W.surface)
    (hXd : X.dots = W.dots ∪ {p, q}) {e : ℂ × ℝ → ℂ × ℝ} (he : R.IsBall e)
    (hWe : Disjoint W.surface (range e)) (hY : Y.surface = W.surface ∪ e '' AnnularCobordism.sphere)
    {D : Set (ℂ × ℝ)} (hD : D ⊆ AnnularCobordism.sphere) (hD3 : D.ncard = 3)
    (hYd : Y.dots = W.dots ∪ e '' D) : (Hom.mk X : O₁ ⟶ O₂) = Hom.mk Y := by
  have hWY : (localTheory O₁ O₂).AddsSphere W e 3 Y :=
    ⟨⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩, hWe, hY, D, hD, hD3, hYd⟩
  refine (hWY.cls_eq_of_two_dots (hR.prod isPreconnected_Ioo) hX hT hTW hp.1 hq.1 hpq hp.2 hq.2
    (hXd.trans ?_)).symm
  rw [union_comm, insert_union, singleton_union, insert_comm]
  rfl

/-! ### Closed surfaces -/

/-- Without marked points a decorated cobordism is a smooth surface between its two ends, and it
does not meet the side wall. -/
theorem exists_equation_surface (hR : R.marked = ∅) {O₁ O₂ : R.Curve} (X : DecoratedCobordism O₁ O₂)
    {p : ℂ × ℝ} (hp : p ∈ X.surface) (hp2 : p.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ g : ℂ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧ ∀ᶠ q in 𝓝 p, q ∈ X.surface ↔ g q = 0 := by
  have hw : p.1 ∉ frontier R.carrier := fun h' => by
    have := X.inter_wall.subset ⟨hp, h', trivial⟩
    rw [hR] at this
    simpa using this.1
  obtain ⟨g, hg, hpg, v, -, hgv⟩ := X.isNeatAt p hp hp2
  have hi : p.1 ∈ interior R.carrier := by
    by_contra h'
    exact hw ⟨subset_closure (hpg.self_of_nhds.1 hp).1.1, h'⟩
  refine ⟨g, hg, fun h => hgv (by rw [h]; rfl), ?_⟩
  filter_upwards [hpg, continuousAt_fst.eventually (isOpen_interior.mem_nhds hi)] with q h1 h2
  exact h1.trans (and_iff_right ⟨interior_subset h2, trivial⟩)

/-- The top edge is empty if the curve at the top is empty. -/
theorem snd_lt_one {O₁ O₂ : R.Curve} (X : DecoratedCobordism O₁ O₂) (h : O₂.carrier = ∅)
    {p : ℂ × ℝ} (hp : p ∈ X.surface) : p.2 < 1 := by
  obtain ⟨ε, hε, hX⟩ := X.exists_collar
  by_contra! h'
  have := (((hX p.1 p.2).2 (by linarith)).1 hp).1
  rwa [h] at this

/-- The bottom edge is empty if the curve at the bottom is empty. -/
theorem snd_pos {O₁ O₂ : R.Curve} (X : DecoratedCobordism O₁ O₂) (h : O₁.carrier = ∅)
    {p : ℂ × ℝ} (hp : p ∈ X.surface) : 0 < p.2 := by
  obtain ⟨ε, hε, hX⟩ := X.exists_collar
  by_contra! h'
  have := (((hX p.1 p.2).1 (by linarith)).1 hp).1
  rwa [h] at this

/-- A decorated cobordism from the empty curve to itself is a closed surface. -/
theorem isHypersurface (hR : R.marked = ∅) {O : R.Curve} (hO : O.carrier = ∅)
    (X : DecoratedCobordism O O) : IsHypersurface X.surface := fun p hp => by
  obtain ⟨g, hg, hgp, h⟩ := exists_equation_surface hR X hp ⟨snd_pos X hO hp, snd_lt_one X hO hp⟩
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 h
  exact ⟨U, g, hUo, hpU, hg.contDiffOn, hU, hgp⟩

/-- **The value of a closed dotted surface**, in any region without marked points: there is a linear
function on the endomorphisms of the empty curve, with values in the polynomials over `𝔽₂`, which
carries a surface to the product over its components of `t ^ m` for a sphere with `2 m + 1` dots and
of `0` for the others. -/
theorem exists_value (hR : R.marked = ∅) {O : R.Curve} (hO : O.carrier = ∅) :
    ∃ ε : ((O : CobEll R) ⟶ O) →ₗ[ZMod 2] (ZMod 2)[X],
      ∀ X : DecoratedCobordism O O, ε (.mk X) = closedValue X.surface X.dots := by
  have hs := isHypersurface hR hO
  have emb : ∀ {e}, R.IsBall e → Topology.IsOpenEmbedding e := fun he =>
    IsWindow.isOpenEmbedding ⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩
  have hd : ∀ X : DecoratedCobordism O O, X.dots ⊆ X.surface := fun X _ h => (X.dots_subset h).1
  let f : (DecoratedCobordism O O →₀ ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X] :=
    Finsupp.linearCombination (ZMod 2) fun X => closedValue X.surface X.dots
  have hf : ∀ X, f (.single X 1) = closedValue X.surface X.dots := fun X => by simp [f]
  refine ⟨Submodule.liftQ _ f (Submodule.span_le.2 fun x hx => ?_), fun X => hf X⟩
  show f x = 0
  rcases hx with ⟨X, Y, ⟨H, -, h1, h2⟩, rfl⟩ | ⟨e, he, ⟨X, h, rfl⟩ | ⟨X, Y, p, hX, hY, h, rfl⟩ |
    ⟨X, Y, Z, p, q, hp, hq, hX, hY, hZ, hXY, hXZ, rfl⟩⟩
  · rw [map_sub, hf, hf, ← h1, ← h2, closedValue_image X.isCompact (H 1).continuous.continuousOn
      (H 1).injective.injOn (hd X), sub_self]
  · rw [hf, closedValue_eq_zero_of_sphere (emb he) (hs X) X.isCompact h.1 h.2]
  · rw [map_sub, hf, hf, closedValue_eq_of_dottedSphere (emb he) (hs X) X.isCompact (hd X) hX.1 hX.2
      hY.1 h.1 h.2, sub_self]
  · rw [map_sub, map_add, hf, hf, hf, closedValue_eq_add_of_neck (emb he) hp hq (hs X) X.isCompact
      X.finite_dots hX.1 hX.2 (hs Y) Y.isCompact (hd Y) hY.1 hY.2 hXY.1 hXY.2 (hd Z) hZ.1 hZ.2 hXZ.1
      hXZ.2, sub_self]

/-- **The endomorphisms of the empty curve** in the plane are the polynomials over `𝔽₂`. -/
theorem exists_linearEquiv_polynomial {O : CobEll plane} (hO : O.carrier = ∅) :
    ∃ ε : (O ⟶ O) ≃ₗ[ZMod 2] (ZMod 2)[X],
      ∀ X : DecoratedCobordism O O, ε (.mk X) = closedValue X.surface X.dots := by
  obtain ⟨ε, hε⟩ := exists_value (R := plane) rfl hO
  have hΩ : interior plane.carrier ×ˢ Ioo (0 : ℝ) 1 = univ ×ˢ Ioo 0 1 := by
    rw [plane_carrier, interior_univ]
  obtain ⟨τ, hτ, h⟩ := (localTheory O O).exists_oddFamily <| by
    rw [hΩ]
    exact isConnected_univ.prod (isConnected_Ioo zero_lt_one)
  have h1 : (DecoratedCobordism.id O).surface = ∅ := by
    show curtain O.carrier = ∅
    rw [hO]
    exact empty_prod
  -- the value of a sphere with `2 n + 1` dots
  have h2 : ∀ n, ε (.mk (τ (.id O) n)) = Polynomial.X ^ n := fun n => by
    obtain ⟨e, he⟩ := hτ (.id O) n
    obtain ⟨P, hP, hn, h3⟩ := he.exists_dots
    have h4 : (τ (.id O) n).surface = e '' AnnularCobordism.sphere :=
      (he.carrier_eq.trans (congrArg (· ∪ _) h1)).trans (empty_union _)
    have h5 : (τ (.id O) n).dots = e '' P := h3.trans (empty_union _)
    rw [hε, h4, h5, closedValue_image AnnularCobordism.isCompact_sphere
      he.isWindow.contDiff.continuous.continuousOn he.isWindow.injective.injOn hP,
      closedValue_of_isConnected AnnularCobordism.isConnected_sphere, inter_eq_left.2 hP, hn,
      AnnularCobordism.eulerCharacteristic_sphere, closedFactor, if_pos ⟨rfl, n, rfl⟩]
    congr 1
    omega
  -- they span
  have h3 : ⊤ ≤ Submodule.span (ZMod 2) (range fun n => Hom.mk (τ (.id O) n)) := fun f _ => by
    induction f using Hom.induction with
    | zero => exact zero_mem _
    | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
    | mk X =>
      obtain ⟨δ, hδ, hX⟩ := X.exists_collar
      obtain ⟨g, hg, hgi, hgd, hg1, hg2⟩ := exists_embedding_ball (1 / 2 : ℝ)
        (r := 1 / 2 - min δ (1 / 4)) (R := 1 / 2) (by linarith [min_le_right δ (1 / 4)])
          (by linarith [lt_min hδ (by norm_num : (0 : ℝ) < 1 / 4)])
      have hb : ∀ p ∈ X.surface, Prod.map id g p = p := fun p hp => Prod.ext rfl <| hg2 _ <| by
        have h4 : δ ≤ p.2 := not_lt.1 fun h4 => by
          have := (((hX p.1 p.2).1 h4).1 hp).1
          rwa [hO] at this
        have h5 : p.2 ≤ 1 - δ := not_lt.1 fun h5 => by
          have := (((hX p.1 p.2).2 h5).1 hp).1
          rwa [hO] at this
        rw [Real.closedBall_eq_Icc]
        constructor <;> linarith [min_le_left δ (1 / 4)]
      have hw : IsWindow (interior plane.carrier ×ˢ Ioo (0 : ℝ) 1) (Prod.map id g) := by
        rw [hΩ]
        refine isWindow_prodMap contDiff_id hg Function.injective_id hgi (fun z => ?_) hgd
          (subset_univ _) (hg1.trans_eq ?_)
        · rw [fderiv_id]
          exact Function.bijective_id
        · rw [Real.ball_eq_Ioo]
          norm_num
      have h4 : Prod.map id g ⁻¹' X.surface = X.surface := by
        ext p
        refine ⟨fun hp => ?_, fun hp => by rwa [mem_preimage, hb p hp]⟩
        rwa [← hw.injective (hb _ hp)]
      have h5 : X.surface ⊆ range (Prod.map id g) := fun p hp => ⟨p, hb p hp⟩
      refine (AddSubgroup.closure_le (Submodule.span (ZMod 2) _).toAddSubgroup).2
        Submodule.subset_span (h (.id O) X _ hw (h4.symm ▸ X.isCompact)
          ⟨(congrArg _ h1).trans preimage_empty, preimage_empty⟩ ⟨(sdiff_eq_empty.2 h5).trans ?_,
            (sdiff_eq_empty.2 fun p hp => h5 (X.dots_subset hp).1).trans (empty_sdiff _).symm⟩)
      exact ((congrArg (· \ _) h1).trans (empty_sdiff _)).symm
  have h4 : (ε ∘ fun n => Hom.mk (τ (.id O) n)) = Polynomial.basisMonomials (ZMod 2) :=
    funext fun n => by simp [h2, Polynomial.X_pow_eq_monomial]
  let B := Module.Basis.mk (LinearIndependent.of_comp ε
    (h4 ▸ (Polynomial.basisMonomials (ZMod 2)).linearIndependent)) h3
  have h5 : ε = (B.equiv (Polynomial.basisMonomials (ZMod 2)) (Equiv.refl ℕ)).toLinearMap :=
    B.ext fun n => by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.mk_apply]
      exact congrFun h4 n
  exact ⟨B.equiv (Polynomial.basisMonomials (ZMod 2)) (Equiv.refl ℕ), fun X =>
    (LinearMap.congr_fun h5 _).symm.trans (hε X)⟩

/-- In a region without marked points the identity of the empty curve is not zero. -/
theorem id_empty_ne_zero (hR : R.marked = ∅) {O : CobEll R} (hO : O.carrier = ∅) : 𝟙 O ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_value hR hO
  intro h
  have h1 : ε (𝟙 O) = closedValue (curtain O.carrier) ∅ := hε (.id O)
  rw [h, map_zero, hO, show curtain (∅ : Set ℂ) = ∅ from empty_prod, closedValue_empty] at h1
  exact zero_ne_one h1

/-! ### Inclusions -/

/-- The points of a curve without ends lie inside the region. -/
theorem mem_interior (hR : R.marked = ∅) (O : R.Curve) {p : ℂ} (hp : p ∈ O.carrier) :
    p ∈ interior R.carrier := by
  obtain ⟨g, -, hg, -⟩ := O.isNeatAt p hp
  by_contra h
  have := O.inter_frontier.subset ⟨hp, subset_closure (hg.self_of_nhds.1 hp).1, h⟩
  simp [hR] at this

/-- The points of a surface without side edges lie inside the region. -/
theorem fst_mem_interior (hR : R.marked = ∅) {O₁ O₂ : R.Curve} (X : DecoratedCobordism O₁ O₂)
    {p : ℂ × ℝ} (hp : p ∈ X.surface) : p.1 ∈ interior R.carrier := by
  obtain ⟨ε, hε, hX⟩ := X.exists_collar
  have hp2 := X.snd_mem p hp
  rcases hp2.1.eq_or_lt with h0 | h0
  · exact mem_interior hR O₁ (((hX p.1 p.2).1 (h0 ▸ hε)).1 hp).1
  rcases hp2.2.eq_or_lt with h1 | h1
  · exact mem_interior hR O₂ (((hX p.1 p.2).2 (by linarith)).1 hp).1
  obtain ⟨g, -, hg, -⟩ := X.isNeatAt p hp ⟨h0, h1⟩
  by_contra h
  have := X.inter_wall.subset ⟨hp, ⟨subset_closure (hg.self_of_nhds.1 hp).1.1, h⟩, trivial⟩
  simp [hR] at this

/-- A curve without ends is also one in every larger region without marked points. -/
def inclCurve (hR : R.marked = ∅) (hR' : R'.marked = ∅) (h : R.carrier ⊆ R'.carrier)
    (O : R.Curve) : R'.Curve :=
  ⟨O.carrier, O.isCompact, fun p hp => by
    have hi := mem_interior hR O hp
    obtain ⟨g, hg, hpg, v, -, hv⟩ := O.isNeatAt p hp
    refine ⟨g, hg, ?_, v, fun h' => absurd (interior_mono h hi) h'.2, hv⟩
    filter_upwards [hpg, isOpen_interior.mem_nhds hi] with q h1 h2
    exact h1.trans (and_congr_left fun _ => iff_of_true (interior_subset h2)
      (h (interior_subset h2))), by
    rw [hR', Finset.coe_empty, ← disjoint_iff_inter_eq_empty, disjoint_left]
    exact fun p hp h' => h'.2 (interior_mono h (mem_interior hR O hp))⟩

/-- A surface without side edges is also one over every larger region without marked points. -/
def inclCobordism (hR : R.marked = ∅) (hR' : R'.marked = ∅) (h : R.carrier ⊆ R'.carrier)
    {O₁ O₂ : R.Curve} (X : DecoratedCobordism O₁ O₂) :
    DecoratedCobordism (inclCurve hR hR' h O₁) (inclCurve hR hR' h O₂) :=
  ⟨(X.surface, X.dots), X.isCompact, fun p hp hp2 => by
    have hi := fst_mem_interior hR X hp
    obtain ⟨g, hg, hpg, v, -, hv⟩ := X.isNeatAt p hp hp2
    refine ⟨g, hg, ?_, v, fun h' => ?_, hv⟩
    · filter_upwards [hpg, continuousAt_fst.eventually (isOpen_interior.mem_nhds hi)] with q h1 h2
      exact h1.trans (and_congr_left fun _ => iff_of_true ⟨interior_subset h2, trivial⟩
        ⟨h (interior_subset h2), trivial⟩)
    · rw [frontier_prod_univ_eq] at h'
      exact absurd (interior_mono h hi) h'.1.2, X.exists_collar, by
    rw [hR', Finset.coe_empty, empty_prod, ← disjoint_iff_inter_eq_empty, disjoint_left]
    exact fun p hp h' => h'.1.2 (interior_mono h (fst_mem_interior hR X hp)), X.finite_dots,
    X.dots_subset.trans (inter_subset_inter_right _ (prod_mono (interior_mono h) Subset.rfl))⟩

/-- The surfaces of a region as morphisms of a larger one. -/
def inclHom (hR : R.marked = ∅) (hR' : R'.marked = ∅) (h : R.carrier ⊆ R'.carrier)
    {O₁ O₂ : R.Curve} : Hom O₁ O₂ →ₗ[ZMod 2] Hom (inclCurve hR hR' h O₁) (inclCurve hR hR' h O₂) :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain _ (ZMod 2) (inclCobordism hR hR' h)) <|
    Submodule.span_le.2 fun x hx => Submodule.subset_span <| by
      let i : DecoratedCobordism O₁ O₂ → _ := inclCobordism hR hR' h
      have hs : ∀ X : DecoratedCobordism O₁ O₂, Finsupp.lmapDomain (ZMod 2) (ZMod 2)
          (inclCobordism hR hR' h) (.single X 1) = .single (i X) 1 :=
        fun X => Finsupp.mapDomain_single
      have hb : ∀ {e}, R.IsBall e → R'.IsBall e := fun he => ⟨he.1, he.2.1, he.2.2.1,
        he.2.2.2.trans (prod_mono (interior_mono h) Subset.rfl)⟩
      rcases hx with ⟨X, Y, ⟨H, hH, hXY⟩, rfl⟩ | ⟨e, he, ⟨X, h1, rfl⟩ | ⟨X, Y, p, h1, h2, h3, rfl⟩ |
        ⟨X, Y, Z, p, q, hp, hq, h1, h2, h3, h4, h5, rfl⟩⟩
      · exact Or.inl ⟨i X, i Y, ⟨H, ⟨hH.1, hH.2.1, hH.2.2.1, fun s q hq => hH.2.2.2 s q fun h' =>
          hq (interior_mono h h')⟩, hXY⟩, by simp only [hs, map_sub]⟩
      · exact Or.inr ⟨e, hb he, Or.inl ⟨i X, h1, hs X⟩⟩
      · exact Or.inr ⟨e, hb he, Or.inr (Or.inl ⟨i X, i Y, p, h1, h2, h3,
          by simp only [hs, map_sub]⟩)⟩
      · exact Or.inr ⟨e, hb he, Or.inr (Or.inr ⟨i X, i Y, i Z, p, q, hp, hq, h1, h2, h3, h4, h5,
          by simp only [hs, map_sub, map_add]⟩)⟩

theorem inclHom_mk (hR : R.marked = ∅) (hR' : R'.marked = ∅) (h : R.carrier ⊆ R'.carrier)
    {O₁ O₂ : R.Curve} (X : DecoratedCobordism O₁ O₂) :
    inclHom hR hR' h (.mk X) = .mk (inclCobordism hR hR' h X) := by
  simp [inclHom, Hom.mk]

/-- **An inclusion of regions** without marked points gives a functor. -/
def inclusion (hR : R.marked = ∅) (hR' : R'.marked = ∅) (h : R.carrier ⊆ R'.carrier) :
    CobEll R ⥤ CobEll R' where
  obj := inclCurve hR hR' h
  map f := inclHom hR hR' h f
  map_id O := inclHom_mk hR hR' h (.id O)
  map_comp f g := by
    show inclHom hR hR' h (Hom.comp f g) = Hom.comp (inclHom hR hR' h f) (inclHom hR hR' h g)
    induction f using Hom.induction with
    | zero => simp
    | add f f' hf hf' => simp [hf, hf']
    | mk X =>
      induction g using Hom.induction with
      | zero => simp
      | add g g' hg hg' => simp [hg, hg']
      | mk Y =>
        rw [Hom.comp_mk, inclHom_mk, inclHom_mk, inclHom_mk, Hom.comp_mk]
        rfl

/-! ### A circle in the plane -/

/-- The surface of revolution with the squared radius `f t` at the level `t`. -/
def revolution (f : ℝ → ℝ) : Set (ℂ × ℝ) :=
  {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ ‖q.1‖ ^ 2 = f q.2}

/-- A surface of revolution between two curves in the plane. -/
theorem isDecoratedCobordism_revolution {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ t, f t = 0 → deriv f t ≠ 0) {O₁ O₂ : plane.Curve} {ε : ℝ} (hε : 0 < ε)
    (h1 : ∀ z, ∀ t ∈ Ico 0 ε, z ∈ O₁.carrier ↔ ‖z‖ ^ 2 = f t)
    (h2 : ∀ z, ∀ t ∈ Ioc (1 - ε) 1, z ∈ O₂.carrier ↔ ‖z‖ ^ 2 = f t) {D : Set (ℂ × ℝ)}
    (hD : D.Finite) (hDf : D ⊆ revolution f ∩ univ ×ˢ Ioo 0 1) :
    IsDecoratedCobordism O₁ O₂ (revolution f) D := by
  refine ⟨?_, fun p hp hp2 => ?_, ⟨min ε 1, lt_min hε one_pos, fun z t => ⟨fun h => ?_,
    fun h => ?_⟩⟩, ?_, hD, ?_⟩
  · obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
      hf.continuous.continuousOn
    refine ((isCompact_closedBall (0 : ℂ) (√b)).prod isCompact_Icc).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_snd).inter (isClosed_eq (by fun_prop)
        (hf.continuous.comp continuous_snd))) fun q hq => ⟨?_, hq.1⟩
    rw [mem_closedBall_zero_iff]
    exact Real.le_sqrt_of_sq_le (hq.2.trans_le (hb (mem_image_of_mem f hq.1)))
  · obtain ⟨g, hg, hgp, v, hv⟩ := exists_equation_of_isSurfaceAt
      (AnnularCobordism.isSurfaceAt_revolution hf h0 hp.2)
    refine ⟨g, hg, ?_, v, fun h => ?_, hv⟩
    · filter_upwards [hgp, continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hp2)] with q h1 h2
      rw [← h1, plane_carrier]
      exact ⟨fun h => ⟨⟨trivial, trivial⟩, h.2⟩, fun h => ⟨Ioo_subset_Icc_self h2, h.2⟩⟩
    · simp [plane_carrier] at h
  · have h3 := h.trans_le (min_le_left _ _)
    have h4 := h.trans_le (min_le_right _ _)
    exact ⟨fun h => ⟨(h1 z t ⟨h.1.1, h3⟩).2 h.2, h.1.1⟩,
      fun h => ⟨⟨h.2, h4.le⟩, (h1 z t ⟨h.2, h3⟩).1 h.1⟩⟩
  · have h3 : 1 - ε < t := by linarith [min_le_left ε 1]
    have h4 : 0 < t := by linarith [min_le_right ε 1]
    exact ⟨fun h => ⟨(h2 z t ⟨h3, h.1.2⟩).2 h.2, h.1.2⟩,
      fun h => ⟨⟨h4.le, h.2⟩, (h2 z t ⟨h3, h.2⟩).1 h.1⟩⟩
  · rw [plane_carrier, frontier_univ, empty_prod, inter_empty, show plane.marked = ∅ from rfl,
      Finset.coe_empty, empty_prod]
  · rwa [plane_carrier, interior_univ]

/-- The squared radius at the level `t` of a disc with a circle of radius `r` as boundary.  For
`c = 0` the circle is at the top, for `c = -2` at the bottom. -/
def discProfile (r c t : ℝ) : ℝ :=
  r ^ 2 * capProfile (2 * t + c)

section Circle

variable {O : CobEll plane} {r c t : ℝ}

theorem mem_revolution {z : ℂ} : (z, t) ∈ revolution (discProfile r c) ↔
    t ∈ Icc (0 : ℝ) 1 ∧ ‖z‖ ^ 2 = r ^ 2 * capProfile (2 * t + c) :=
  Iff.rfl

theorem contDiff_discProfile : ContDiff ℝ ∞ (discProfile r c) :=
  contDiff_const.mul (contDiff_capProfile.comp (by fun_prop))

theorem deriv_discProfile_ne_zero (hr : 0 < r) (h : discProfile r c t = 0) :
    deriv (discProfile r c) t ≠ 0 := by
  have h1 := deriv_capProfile_ne_zero ((mul_eq_zero.1 h).resolve_left (by positivity))
  have h2 : HasDerivAt (discProfile r c) (r ^ 2 * (deriv capProfile (2 * t + c) * (2 * 1))) t :=
    (((contDiff_capProfile.differentiable (by simp) _).hasDerivAt).comp t
      (((hasDerivAt_id t).const_mul 2).add_const c)).const_mul _
  rw [h2.deriv]
  exact mul_ne_zero (by positivity) (mul_ne_zero h1 (by norm_num))

/-- Beyond its pole the disc has no points. -/
theorem mem_empty_iff_discProfile (hr : 0 < r) (z : ℂ) (h : |2 * t + c| < 1 / 4) :
    z ∈ (∅ : Set ℂ) ↔ ‖z‖ ^ 2 = discProfile r c t := by
  have h1 : (2 * t + c) ^ 2 < 1 / 16 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (2 * t + c)]
  refine iff_of_false (notMem_empty z) ?_
  rw [discProfile, capProfile_of_le (by linarith)]
  nlinarith [sq_nonneg ‖z‖, sq_pos_of_pos hr]

/-- Near its boundary the disc is a product. -/
theorem mem_circle_iff_discProfile (hr : 0 < r) (hO : O.carrier = sphere 0 r) (z : ℂ)
    (h : 1 / 2 ≤ |2 * t + c|) : z ∈ O.carrier ↔ ‖z‖ ^ 2 = discProfile r c t := by
  rw [hO, mem_sphere_zero_iff_norm, discProfile, capProfile_of_le_abs h, mul_one,
    sq_eq_sq₀ (norm_nonneg z) hr.le]

/-- The pole of the disc. -/
theorem pole_mem (h : |2 * t + c| = 1 / 4) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((0 : ℂ), t) ∈ revolution (discProfile r c) ∩ univ ×ˢ Ioo 0 1 := by
  refine ⟨⟨Ioo_subset_Icc_self ht, ?_⟩, trivial, ht⟩
  show ‖(0 : ℂ)‖ ^ 2 = r ^ 2 * capProfile (2 * t + c)
  rcases (abs_eq (by norm_num)).1 h with h | h <;> rw [h]
  · simp [capProfile_quarter, -one_div]
  · simp [capProfile_neg, capProfile_quarter, -one_div]

/-- A disc that begins the circle `O`, with a dot if `a` is true. -/
def birth (hr : 0 < r) (hO : O.carrier = sphere 0 r) (a : Bool) :
    DecoratedCobordism (emptyCurve rfl) O :=
  ⟨(revolution (discProfile r 0), if a then {(0, 1 / 8)} else ∅),
    isDecoratedCobordism_revolution (O₁ := emptyCurve rfl) contDiff_discProfile
      (fun _ => deriv_discProfile_ne_zero hr) (ε := 1 / 8) (by norm_num)
      (fun z t ht => mem_empty_iff_discProfile hr z
        (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (fun z t ht => mem_circle_iff_discProfile hr hO z (le_abs.2 (Or.inl (by linarith [ht.1]))))
      (by cases a <;> simp) (by
        cases a
        · exact empty_subset _
        · exact singleton_subset_iff.2 (pole_mem (by norm_num) (by norm_num)))⟩

/-- A disc that ends the circle `O`, with a dot if `b` is false. -/
def death (hr : 0 < r) (hO : O.carrier = sphere 0 r) (b : Bool) :
    DecoratedCobordism O (emptyCurve rfl) :=
  ⟨(revolution (discProfile r (-2)), if b then ∅ else {(0, 7 / 8)}),
    isDecoratedCobordism_revolution (O₂ := emptyCurve rfl) contDiff_discProfile
      (fun _ => deriv_discProfile_ne_zero hr) (ε := 1 / 8) (by norm_num)
      (fun z t ht => mem_circle_iff_discProfile hr hO z (le_abs.2 (Or.inr (by linarith [ht.2]))))
      (fun z t ht => mem_empty_iff_discProfile hr z
        (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (by cases b <;> simp) (by
        cases b
        · exact singleton_subset_iff.2 (pole_mem (by norm_num) (by norm_num))
        · exact empty_subset _)⟩

/-- The value of the capsule, a sphere, with dots. -/
theorem closedValue_capsule {D : Set (ℂ × ℝ)} (hD : D ⊆ capsule) :
    closedValue capsule D = closedFactor 2 D.ncard := by
  obtain ⟨e, he, hes⟩ := exists_isWindow_capsule
  have h1 : e '' (e ⁻¹' D) = D :=
    image_preimage_eq_of_subset (hD.trans (hes ▸ image_subset_range e _))
  have h2 : e ⁻¹' D ⊆ AnnularCobordism.sphere := fun q hq => by
    obtain ⟨q', h3, h4⟩ := hes.superset (hD hq)
    rwa [← he.injective h4]
  rw [← h1, ← hes, closedValue_image isCompact_sphere he.contDiff.continuous.continuousOn
    he.injective.injOn h2, closedValue_of_isConnected isConnected_sphere, inter_eq_left.2 h2,
    eulerCharacteristic_sphere, ncard_image_of_injective _ he.injective]

/-- Half of the capsule is a disc. -/
theorem norm_sq_eq_iff_oneCap (hr : 0 < r) (z : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖z‖ ^ 2 = r ^ 2 * capProfile x ↔ ‖z‖ ^ 2 = r ^ 2 * oneCap x := by
  rcases le_or_gt (1 / 8) x with h | h
  · rw [oneCap_of_ge h]
  · rw [capProfile_of_le (by nlinarith)]
    have h1 := mul_neg_of_pos_of_neg (sq_pos_of_pos hr) (oneCap_neg (s := x) (by linarith))
    have h2 := mul_neg_of_pos_of_neg (sq_pos_of_pos hr) (show 16 * x ^ 2 - 1 < 0 by nlinarith)
    exact iff_of_false (by linarith [sq_nonneg ‖z‖]) (by linarith [sq_nonneg ‖z‖])

/-- The two discs together are the capsule, up to scale. -/
theorem stack_death_birth (hr : 0 < r) (hO : O.carrier = sphere 0 r) (a b : Bool) :
    stack (death hr hO b).surface (birth hr hO a).surface =
      (fun q : ℂ × ℝ => ((2 * r) • q.1, 2 * q.2 - 1 / 2)) '' capsule := by
  have hr' : 2 * r ≠ 0 := by positivity
  rw [image_eq_preimage_of_inverse (g := fun q => ((2 * r)⁻¹ • q.1, q.2 / 2 + 1 / 4))
    (fun q => Prod.ext (inv_smul_smul₀ hr' _) (by ring))
    fun q => Prod.ext (smul_inv_smul₀ hr' _) (by ring)]
  ext ⟨z, t⟩
  have h1 : ‖(2 * r)⁻¹ • z‖ ^ 2 = capsuleProfile (t / 2 + 1 / 4) ↔
      ‖z‖ ^ 2 = r ^ 2 * (4 * capsuleProfile (t / 2 + 1 / 4)) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, inv_mul_eq_div,
      div_eq_iff (by positivity)]
    ring_nf
  refine (or_congr mem_revolution mem_revolution).trans
    (Iff.trans ?_ BarNatan.LevelSurface.mem_surface.symm)
  have h2 := capsuleProfile_le (t / 2 + 1 / 4)
  have h3 := norm_nonneg ((2 * r)⁻¹ • z)
  have h4 : ∀ s, capProfile (2 * (2 * s - 1) + -2) = capProfile (4 - 4 * s) := fun s => by
    rw [← capProfile_neg]
    ring_nf
  rw [h4, show 2 * (2 * t) + 0 = 4 * t by ring]
  constructor
  · rintro (⟨h5, h⟩ | ⟨h5, h⟩)
    · rw [norm_sq_eq_iff_oneCap hr z (by linarith [h5.1])] at h
      have h6 : ‖(2 * r)⁻¹ • z‖ ^ 2 = capsuleProfile (t / 2 + 1 / 4) := by
        rw [h1, h, capsuleProfile_of_le (by linarith [h5.2])]
        ring_nf
      exact ⟨⟨by nlinarith, by linarith [h5.1], by linarith [h5.2]⟩, h6⟩
    · rw [norm_sq_eq_iff_oneCap hr z (by linarith [h5.2])] at h
      have h6 : ‖(2 * r)⁻¹ • z‖ ^ 2 = capsuleProfile (t / 2 + 1 / 4) := by
        rw [h1, h, capsuleProfile_of_ge (by linarith [h5.1])]
        ring_nf
      exact ⟨⟨by nlinarith, by linarith [h5.1], by linarith [h5.2]⟩, h6⟩
  · rintro ⟨-, h⟩
    obtain ⟨h5, h6⟩ := not_or.1 fun h6 : t / 2 + 1 / 4 ≤ 1 / 4 ∨ 3 / 4 ≤ t / 2 + 1 / 4 => by
      linarith [capsuleProfile_neg h6, sq_nonneg ‖(2 * r)⁻¹ • z‖]
    rw [h1] at h
    rcases le_total t (1 / 2) with ht | ht
    · rw [capsuleProfile_of_le (by linarith)] at h
      refine Or.inl ⟨⟨by linarith, by linarith⟩, (norm_sq_eq_iff_oneCap hr z (by linarith)).2 ?_⟩
      rw [h]
      ring_nf
    · rw [capsuleProfile_of_ge (by linarith)] at h
      refine Or.inr ⟨⟨by linarith, by linarith⟩, (norm_sq_eq_iff_oneCap hr z (by linarith)).2 ?_⟩
      rw [h]
      ring_nf

/-- A closed surface of the two discs is a sphere with none, one or two dots. -/
theorem closedValue_stack_death_birth (hr : 0 < r) (hO : O.carrier = sphere 0 r) (a b : Bool) :
    closedValue (stack (death hr hO b).surface (birth hr hO a).surface)
      (stack (death hr hO b).dots (birth hr hO a).dots) = if a = b then 1 else 0 := by
  let h : ℂ × ℝ → ℂ × ℝ := fun q => ((2 * r) • q.1, 2 * q.2 - 1 / 2)
  have hi : Function.Injective h := fun p q hpq => Prod.ext
    (smul_right_injective ℂ (by positivity : 2 * r ≠ 0) (congrArg Prod.fst hpq :))
    (by linarith [(congrArg Prod.snd hpq :)])
  have h1 : stack (death hr hO b).dots (birth hr hO a).dots =
      h '' ((if a then {(0, 9 / 32)} else ∅) ∪ if b then ∅ else {(0, 23 / 32)}) := by
    rw [stack_eq_union, image_union]
    show (fun p : ℂ × ℝ => (p.1, p.2 / 2)) '' (if a then {(0, 1 / 8)} else ∅) ∪
      (fun p : ℂ × ℝ => (p.1, (p.2 + 1) / 2)) '' (if b then ∅ else {(0, 7 / 8)}) = _
    cases a <;> cases b <;> simp [h] <;> norm_num
  have h2 : ((0 : ℂ), (23 / 32 : ℝ)) ∈ capsule := by
    refine BarNatan.LevelSurface.mem_surface.2 ⟨by norm_num, ?_⟩
    rw [capsuleProfile_of_ge (by norm_num), oneCap_of_ge (by norm_num),
      capProfile_of_le (by norm_num)]
    norm_num
  have h3 : ((if a then {(0, 9 / 32)} else ∅) ∪ if b then ∅ else {(0, 23 / 32)}) ⊆ capsule := by
    cases a <;> cases b <;> simp [insert_subset_iff, mem_capsule, h2]
  rw [stack_death_birth, h1, closedValue_image isCobordism_capsule.2.2.1 (by fun_prop) hi.injOn h3,
    closedValue_capsule h3, closedFactor]
  cases a <;> cases b <;> simp

/-- The cylinder over a circle has a neck, and when it is cut the two discs are left. -/
theorem mk_id_eq_add (hr : 0 < r) (hO : O.carrier = sphere 0 r) :
    Hom.mk (.id O) = Hom.mk ((death hr hO true).comp (birth hr hO true)) +
      Hom.mk ((death hr hO false).comp (birth hr hO false)) := by
  obtain ⟨w, v, he, hw1, hw2, hv1, hv2⟩ := exists_unitNeck
  have he' : plane.IsBall (place 0 r ∘ Prod.map w v) := by
    have h := he.comp (O' := interior plane.carrier ×ˢ Ioo 0 1) (contDiff_place 0 r)
      (injective_place 0 hr) (bijective_fderiv_place 0 hr) fun q hq =>
        ⟨by simp [plane_carrier], hq.2⟩
    exact ⟨h.contDiff, h.injective, h.bijective_fderiv, h.range_subset⟩
  set e : ℂ × ℝ → ℂ × ℝ := place 0 r ∘ Prod.map w v
  have h1 : ∀ q, e q = (r • w q.1, v q.2) := fun q => Prod.ext (zero_add _) rfl
  have hv : ∀ t, v t ∈ Icc (0 : ℝ) 1 := fun t =>
    Ioo_subset_Icc_self (he.range_subset (mem_range_self ((0 : ℂ), t))).2
  have hw : ∀ z c, c ≤ 3 → (‖r • w z‖ ^ 2 = r ^ 2 * c ↔ ‖z‖ ^ 2 = c) := fun z c hc => by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, mul_right_inj' (by positivity)]
    rcases le_or_gt ‖z‖ (7 / 4) with h | h
    · rw [hw1 z h]
    · exact iff_of_false (by nlinarith [hw2 z h]) (by nlinarith)
  have hcap : ∀ t, capProfile (4 * v t - 2) = capProfile t := fun t => by
    rcases le_or_gt |t| 1 with h | h
    · rw [hv1 t h]
    · rw [capProfile_of_le_abs (by linarith [hv2 t h]), capProfile_of_le_abs (by linarith)]
  -- the two surfaces
  have h2 : ∀ b (z : ℂ) t, (z, t) ∈ ((death hr hO b).comp (birth hr hO b)).surface ↔
      t ∈ Icc (0 : ℝ) 1 ∧ ‖z‖ ^ 2 = r ^ 2 * capProfile (4 * t - 2) := fun b z t => by
    refine (or_congr mem_revolution mem_revolution).trans ?_
    rw [show 2 * (2 * t) + -2 = 4 * t - 2 by ring, show 2 * (2 * t - 1) + 0 = 4 * t - 2 by ring,
      ← or_and_right]
    exact and_congr_left fun _ => ⟨fun h => by
      rcases h with h | h <;> constructor <;> linarith [h.1, h.2], fun h => (le_total (2 * t) 1).imp
        (fun h' => ⟨by linarith [h.1], h'⟩) fun h' => ⟨by linarith, by linarith [h.2]⟩⟩
  have h3 : ∀ (z : ℂ) t, (z, t) ∈ (DecoratedCobordism.id O).surface ↔
      t ∈ Icc (0 : ℝ) 1 ∧ ‖z‖ ^ 2 = r ^ 2 * 1 := fun z t => by
    refine and_comm.trans (and_congr_right fun _ => ?_)
    rw [hO, mem_sphere_zero_iff_norm, mul_one, sq_eq_sq₀ (norm_nonneg z) hr.le]
  have hn : e ⁻¹' (DecoratedCobordism.id O).surface = neck := by
    ext q
    rw [mem_preimage, h1, h3, hw _ _ (by norm_num), and_iff_right (hv _)]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero
  have hc : ∀ b, e ⁻¹' ((death hr hO b).comp (birth hr hO b)).surface = caps := fun b => by
    ext q
    rw [mem_preimage, h1, h2, hcap, hw _ _ (capProfile_le_three _), and_iff_right (hv _)]
    rfl
  have hoff : ∀ b, (DecoratedCobordism.id O).surface \ range e =
      ((death hr hO b).comp (birth hr hO b)).surface \ range e := fun b => by
    ext ⟨z, t⟩
    refine and_congr_left fun hq => ?_
    rw [h2, h3]
    refine and_congr_right fun _ => ?_
    rcases le_or_gt ‖r⁻¹ • z‖ (7 / 4) with hz | hz
    · rw [capProfile_of_le_abs]
      by_contra! ht
      refine hq ⟨(r⁻¹ • z, 4 * t - 2), ?_⟩
      rw [h1, hw1 _ hz, smul_inv_smul₀ hr.ne']
      exact Prod.ext rfl (by linarith [hv1 (4 * t - 2) (by linarith)])
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, lt_div_iff₀ hr] at hz
      have := capProfile_le_three (4 * t - 2)
      exact iff_of_false (by nlinarith) (by nlinarith)
  -- their dots
  have hd : ((death hr hO true).comp (birth hr hO true)).dots = {e (0, 1 / 4)} ∧
      ((death hr hO false).comp (birth hr hO false)).dots = {e (0, -(1 / 4))} := by
    have h4 := hv1 (1 / 4) (by norm_num)
    have h5 := hv1 (-(1 / 4)) (by norm_num)
    rw [h1, h1, hw1 _ (by rw [norm_zero]; norm_num), smul_zero, show v (1 / 4) = 9 / 16 by linarith,
      show v (-(1 / 4)) = 7 / 16 by linarith]
    constructor
    · refine (stack_eq_union {(0, 1 / 8)} ∅).trans ?_
      simp
      norm_num
    · refine (stack_eq_union ∅ {(0, 7 / 8)}).trans ?_
      simp
      norm_num
  have hs : ∀ p, e ⁻¹' {e p} = {p} ∧ (∅ : Set (ℂ × ℝ)) \ range e = {e p} \ range e := fun p =>
    ⟨by rw [← image_singleton, preimage_image_eq _ he'.2.1], by
      rw [empty_sdiff, eq_comm, sdiff_eq_empty, singleton_subset_iff]
      exact mem_range_self p⟩
  exact sub_eq_zero.1 (Hom.mk_eq_zero (Or.inr ⟨e, he', Or.inr (Or.inr ⟨.id O, _, _, (0, 1 / 4),
    (0, -(1 / 4)), by norm_num, by norm_num, ⟨hn, preimage_empty⟩, ⟨hc true, hd.1 ▸ (hs _).1⟩,
      ⟨hc false, hd.2 ▸ (hs _).1⟩, ⟨hoff true, hd.1 ▸ (hs _).2⟩, ⟨hoff false, hd.2 ▸ (hs _).2⟩,
        rfl⟩)⟩))

/-- **Removing a circle**: in the plane a circle is the direct sum of two empty curves. -/
theorem exists_sum_of_circle (hr : 0 < r) (hO : O.carrier = sphere 0 r) :
    ∃ (i : Bool → (emptyCurve rfl ⟶ O)) (p : Bool → (O ⟶ emptyCurve rfl)),
      (∀ a b, i a ≫ p b = if a = b then 𝟙 _ else 0) ∧ ∑ a, p a ≫ i a = 𝟙 O := by
  refine ⟨fun a => .mk (birth hr hO a), fun b => .mk (death hr hO b), fun a b => ?_, ?_⟩
  · obtain ⟨ε, hε⟩ := exists_linearEquiv_polynomial (O := emptyCurve rfl) rfl
    have h1 : ε (𝟙 _) = 1 := (hε (.id _)).trans <| by
      show closedValue (curtain ∅) _ = 1
      rw [curtain, empty_prod, closedValue_empty]
    refine ε.injective (((congrArg ε (Hom.comp_mk _ _)).trans (hε _)).trans
      ((closedValue_stack_death_birth hr hO a b).trans ?_))
    split <;> simp [h1]
  · rw [Fintype.sum_bool]
    exact (congrArg₂ (· + ·) (Hom.comp_mk _ _) (Hom.comp_mk _ _)).trans (mk_id_eq_add hr hO).symm

/-- In the plane the identity of a circle is not zero. -/
theorem id_circle_ne_zero (hr : 0 < r) (hO : O.carrier = sphere 0 r) : 𝟙 O ≠ 0 := fun h => by
  obtain ⟨i, p, hip, -⟩ := exists_sum_of_circle hr hO
  refine id_empty_ne_zero (R := plane) rfl (O := emptyCurve rfl) rfl ?_
  rw [← (hip true true).trans (if_pos rfl), ← Category.comp_id (i true), h, Limits.comp_zero,
    Limits.zero_comp]

end Circle

/-! ### An annulus -/

/-- **A circle about the hole of an annulus bounds no surface**: it has only the zero morphism to
the empty curve. -/
theorem eq_zero_of_core {hP} {O E : CobEll (annulus ∅ hP)} {r : ℝ} (hr : 0 < r)
    (hO : O.carrier = sphere 0 r) (hE : E.carrier = ∅) (f : O ⟶ E) : f = 0 := by
  induction f using Hom.induction with
  | zero => rfl
  | add f g hf hg => rw [hf, hg, add_zero]
  | mk X =>
    obtain ⟨ε, hε, hX⟩ := X.exists_collar
    have h0 : ∀ p ∈ X.surface, p.1 ≠ 0 := fun p hp h => by
      have h1 : p.1 ∈ (annulus ∅ hP).carrier := by
        rcases (X.snd_mem p hp).1.eq_or_lt with h2 | h2
        · obtain ⟨g, -, hg, -⟩ := O.isNeatAt p.1 (((hX p.1 p.2).1 (h2 ▸ hε)).1 hp).1
          exact (hg.self_of_nhds.1 (((hX p.1 p.2).1 (h2 ▸ hε)).1 hp).1).1
        · obtain ⟨g, -, hg, -⟩ := X.isNeatAt p hp ⟨h2, snd_lt_one X hE hp⟩
          exact (hg.self_of_nhds.1 hp).1.1
      have h2 := (mem_annulus.1 h1).1
      rw [h, norm_zero] at h2
      linarith
    refine (false_of_boundary_eq_circle hr X.isCompact h0 (fun p hp => (X.snd_mem p hp).1)
      ⟨ε, hε, fun z t ht h => ?_⟩ fun p hp h => exists_equation_surface rfl X hp
        ⟨h, snd_lt_one X hE hp⟩).elim
    rw [(hX z t).1 h, hO, mem_sphere_zero_iff_norm]
    exact and_iff_left ht

/-- The identity of a circle about the hole of an annulus is not zero, as it is not zero in the
plane. -/
theorem id_core_ne_zero {hP} {O : CobEll (annulus ∅ hP)} {r : ℝ} (hr : 0 < r)
    (hO : O.carrier = sphere 0 r) : 𝟙 O ≠ 0 := fun h => by
  let F := inclusion (R := annulus ∅ hP) (R' := plane) rfl rfl (plane_carrier ▸ subset_univ _)
  refine id_circle_ne_zero (O := F.obj O) hr hO ?_
  rw [← F.map_id, h]
  exact map_zero (inclHom _ _ _)

end

end Supplements.MarkedRegion.Sanity
