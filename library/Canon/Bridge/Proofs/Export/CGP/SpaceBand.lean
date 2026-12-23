import Canon.Bridge.Proofs.Skein.Ribbon.RelationPictures
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Bridge.Proofs.Export.CGP.SpacePictures
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscBundleFraming

/-!
# A bundle picture as that of a unit framed bundle

A ribbon graph of space that consists in the cylinder of vertical segments at the lanes of the
first axis, with normals to the side of the negative second axis, is the picture of a closed graph
that is there a unit framed bundle: the band vectors are bent, near the cylinder alone, into the
common perpendicular of tangent and normal.

## Main results

* `Export.SpaceBand.exists_graph_bundle`
-/

universe v u

open CategoryTheory MonoidalCategory Set Function RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace Export.SpaceBand

open Canon (ClosedEmbeddedRibbonGraph CouponColour TangleEnd IsPositiveFrame bundleCylinder)
open Canon.Skein (lanePlace)
open RibbonSkein.OtherBridge

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

/-- The chart of all of space whose cube is the box of half side one. -/
private abbrev coordChart : SpaceChart o₃ :=
  boxSpace (M := Space) (o := o₃) (φ := id)
    (Eq.mpr (congrArg (fun O => Canon.Skein.IsPositiveEmbedding O (id : Space → Space))
      (Manifold.Orientation.toOther_euclidean 3)) Canon.Skein.Closure.isPositiveEmbedding_identity)

/-- Every point is in the image of the chart. -/
private theorem mem_coordChart (x : Space) : x ∈ coordChart.image :=
  ⟨slabInv (-1) 1 x, mem_univ _, slabChart_slabInv neg_one_lt_one'.ne x⟩

/-- The differential of the chart is linear. -/
private theorem push_coordChart (p v : ℝ × ℝ × ℝ) :
    coordChart.push p v = slabLinear (-1) 1 v := by
  refine (mfderiv_comp_slabChart (a := -1) (b := 1) (o := o₃) (φ := id) (Eq.mpr (congrArg
    (fun O => Canon.Skein.IsPositiveEmbedding O (id : Space → Space))
    (Manifold.Orientation.toOther_euclidean 3)) Canon.Skein.Closure.isPositiveEmbedding_identity)
    p v).trans ?_
  rw [mfderiv_id]
  rfl

/-- The differential of the inverse of the chart, in coordinates. -/
private theorem pull_coordChart (x w : Space) :
    coordChart.pull x w = (w 2 / 2, w 0 / 2, w 1 / 2) := by
  obtain ⟨p, hp, rfl⟩ := mem_coordChart x
  have hw : w = coordChart.push p (w 2 / 2, w 0 / 2, w 1 / 2) := by
    rw [push_coordChart, slabLinear_apply]
    ext i
    fin_cases i <;> simp <;> ring
  conv_lhs => rw [hw]
  exact coordChart.pull_push hp _

/-- The common perpendicular of two vectors of the cube, as a vector of space. -/
private def perp (u w : ℝ × ℝ × ℝ) : Space := slabLinear (-1) 1 (cross3 u w)

/-- The common perpendicular in coordinates. -/
private theorem pull_perp (x : Space) (u w : ℝ × ℝ × ℝ) :
    coordChart.pull x (perp u w) = cross3 u w := by
  rw [pull_coordChart]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [perp, slabLinear_apply]; ring

/-- The common perpendicular completes the two vectors to a positive frame, when some vector does
so with a determinant other than zero. -/
private theorem det3_cross3_pos {u w β : ℝ × ℝ × ℝ} (h : det3 w β u ≠ 0) :
    0 < det3 w (cross3 u w) u := by
  have e : det3 w (cross3 u w) u = (u.2.1 * w.2.2 - u.2.2 * w.2.1) ^ 2 +
      (u.2.2 * w.1 - u.1 * w.2.2) ^ 2 + (u.1 * w.2.1 - u.2.1 * w.1) ^ 2 := by
    simp only [det3, cross3]
    ring
  rw [e]
  by_contra hle
  obtain ⟨e1, e2, e3⟩ : u.2.1 * w.2.2 - u.2.2 * w.2.1 = 0 ∧ u.2.2 * w.1 - u.1 * w.2.2 = 0 ∧
      u.1 * w.2.1 - u.2.1 * w.1 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (u.2.1 * w.2.2 - u.2.2 * w.2.1),
      sq_nonneg (u.2.2 * w.1 - u.1 * w.2.2), sq_nonneg (u.1 * w.2.1 - u.2.1 * w.1)]
  refine h ?_
  simp only [det3]
  linear_combination β.1 * e1 + β.2.1 * e2 + β.2.2 * e3

/-- The perpendicular of a vertical tangent and a normal across the first axis lies on that axis. -/
private theorem perp_vertical {x n τ : Space} {d c u : ℝ} {ν : ℝ × ℝ × ℝ} (hd : d ≠ 0)
    (hτ : τ = u • EuclideanSpace.single 2 1) (hn : n 0 = 0)
    (h : coordChart.pull x n = d • ν + c • coordChart.pull x τ) :
    perp ν (coordChart.pull x τ) = (d⁻¹ * (n 1 * u / 2)) • EuclideanSpace.single 0 1 := by
  have e : ν = d⁻¹ • (coordChart.pull x n - c • coordChart.pull x τ) := by
    rw [h, add_sub_cancel_right, inv_smul_smul₀ hd]
  rw [e, pull_coordChart, pull_coordChart, hτ]
  ext i
  fin_cases i <;> simp [perp, slabLinear_apply, cross3, hn]; ring

/-- A band vector bent towards the unit vector of another one. -/
private def bent (χ : ℝ) (b p : Space) : Space := (1 - χ) • b + (χ * ‖p‖⁻¹) • p

/-- Nothing is bent by zero. -/
private theorem bent_zero (b p : Space) : bent 0 b p = b := by simp [bent]

/-- Bending by one gives the unit vector. -/
private theorem bent_one (b p : Space) : bent 1 b p = ‖p‖⁻¹ • p := by simp [bent]

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- **The unit framed bundle.** A ribbon graph that in the cylinder consists of vertical segments
at the lanes, framed to the side of the negative second axis, is the picture of a closed graph
that is there a unit framed bundle. -/
theorem exists_graph_bundle (A : InManifold V o₃) (s : List (TangleEnd V))
    (hc : ∀ w ∈ A.coupons, ∀ q, w.1 q ∉ bundleCylinder 2)
    (hst : ∀ z ∈ A.strands, z.1 ∈ bundleCylinder 2 → ∃ j : Fin s.length,
      z.1 0 = lanePlace s.length j ∧ z.1 1 = 0 ∧ z.2.2.2 = (s.get j).1 ∧
      (∃ v : ℝ, 0 < v ∧ (z.2.1 : Space) =
        (bif (s.get j).2 then v else -v) • EuclideanSpace.single 2 1) ∧
      WithLp.ofLp (z.2.2.1 : Space) 0 = 0 ∧ WithLp.ofLp (z.2.2.1 : Space) 1 < 0)
    (hex : ∀ j : Fin s.length, ∀ t ∈ Icc (-2 : ℝ) 2,
      ∃ z ∈ A.strands, z.1 = !₂[lanePlace s.length j, 0, t]) :
    ∃ T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space, IsPictureOf T A ∧
      T.1.IsDiscBundle 2 s ∧
      ∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
        ∃ b : ℝ, |b| = 1 ∧ ((T.1.band a u).2 : Space) = b • EuclideanSpace.single 0 1 := by
  obtain ⟨G, hG⟩ := exists_graph_isPictureOf (o := o₃) A
  have hT : G.1.image ⊆ coordChart.image := fun x _ => mem_coordChart x
  obtain ⟨L⟩ := exists_lift (φ := coordChart) hT
  -- where the coupons are
  have hcoupon : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.1.coupon c p ∉ bundleCylinder 2 := by
    intro c p hp
    have hw : ((fun q : unitSquare => G.1.coupon c q), labelArrow (G.1.label c)) ∈ A.coupons := by
      rw [hG.coupons_eq]
      exact ⟨c, rfl, IsSameCoupon.refl _⟩
    exact hc _ hw ⟨p, ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩⟩
  have hcyl : IsClosed (bundleCylinder 2) :=
    (isClosed_le (by fun_prop : Continuous fun x : Space => x 0 ^ 2 + x 1 ^ 2)
      continuous_const).inter (isClosed_le
        (by fun_prop : Continuous fun x : Space => |x 2|) continuous_const)
  have hcoup : IsClosed (⋃ c, G.1.coupon c '' Icc (0 : ℝ × ℝ) 1) :=
    isClosed_iUnion_of_finite fun c =>
      (isCompact_Icc.image (G.1.smooth_coupon c).continuous).isClosed
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤) hcoup hcyl
    (Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact hcoupon c p hp hx')
  -- tangents, normals and their common perpendicular
  set τ : G.1.Strand → ℝ → ℝ × ℝ × ℝ := fun a t => deriv (L.strand a) t with hτ
  set ν : G.1.Strand → ℝ → ℝ × ℝ × ℝ := hG.normal coordChart with hν
  set β : G.1.Strand → ℝ → ℝ × ℝ × ℝ := fun a t =>
    coordChart.pull (G.1.curve a t) (G.1.band a t).2 with hβ
  set W : G.1.Strand → ℝ → Space := fun a t =>
    bent (χ (G.1.curve a t)) (G.1.band a t).2 (perp (ν a t) (τ a t)) with hW'
  have hτ' : ∀ a, ∀ t ∈ G.1.domain a, τ a t = coordChart.pull (G.1.curve a t) (G.1.velocity a t) :=
    fun a t ht => L.deriv_strand hT a ht
  have hnorm : ∀ a, ∀ t ∈ G.1.domain a, det3 (τ a t) (β a t) (ν a t) = 1 := by
    intro a t ht
    obtain ⟨n, hn⟩ := hG.exists_normal a ht
    rw [hν, hG.normal_eq a ht hn, hτ' a t ht]
    exact det3_unitNormal (hG.det3_pos hT L a ht one_pos (n := n)
      (by rw [one_smul]; exact hn))
  have hperp : ∀ a, ∀ t ∈ G.1.domain a, 0 < det3 (τ a t) (cross3 (ν a t) (τ a t)) (ν a t) :=
    fun a t ht => det3_cross3_pos ((hnorm a t ht).trans_ne one_ne_zero)
  have hBne : ∀ a, ∀ t ∈ G.1.domain a, perp (ν a t) (τ a t) ≠ 0 := fun a t ht h0 => by
    have h1 : cross3 (ν a t) (τ a t) = 0 := by
      rw [← pull_perp (G.1.curve a t), h0]
      exact map_zero _
    have h2 := hperp a t ht
    rw [h1] at h2
    simp [det3] at h2
  -- the positive frames
  have hdet : ∀ a, ∀ t ∈ G.1.domain a,
      0 < det3 (τ a t) (coordChart.pull (G.1.curve a t) (W a t)) (ν a t) := by
    intro a t ht
    have e : det3 (τ a t) (coordChart.pull (G.1.curve a t) (W a t)) (ν a t) =
        (1 - χ (G.1.curve a t)) * det3 (τ a t) (β a t) (ν a t) +
          (χ (G.1.curve a t) * ‖perp (ν a t) (τ a t)‖⁻¹) *
            det3 (τ a t) (cross3 (ν a t) (τ a t)) (ν a t) := by
      have e0 : coordChart.pull (G.1.curve a t) (W a t) = (1 - χ (G.1.curve a t)) • β a t +
          (χ (G.1.curve a t) * ‖perp (ν a t) (τ a t)‖⁻¹) • cross3 (ν a t) (τ a t) :=
        (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _)
          ((map_smul _ _ _).trans (congrArg (_ • ·) (pull_perp _ _ _))))
      rw [e0]
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e, hnorm a t ht]
    obtain ⟨h0, h1⟩ := hχ (G.1.curve a t)
    have h2 := mul_pos (inv_pos.2 (norm_pos_iff.2 (hBne a t ht))) (hperp a t ht)
    rcases h1.lt_or_eq with h1 | h1
    · have h3 := mul_nonneg h0 h2.le
      linarith
    · rw [h1]
      linarith
  -- in the cylinder the bands are unit vectors of the first axis
  have hcylinder : ∀ a, ∀ t ∈ G.1.domain a, G.1.curve a t ∈ bundleCylinder 2 →
      ∃ j : Fin s.length, G.1.curve a t 0 = lanePlace s.length j ∧ G.1.curve a t 1 = 0 ∧
        G.1.strandColour a = (s.get j).1 ∧ ∃ v b : ℝ, v * b < 0 ∧ |b| = 1 ∧
          0 < (bif (s.get j).2 then v else -v) ∧
          (G.1.velocity a t : Space) = v • EuclideanSpace.single 2 1 ∧
          W a t = b • EuclideanSpace.single 0 1 := by
    intro a t ht hm
    obtain ⟨n, hn⟩ := hG.strand_mem a t ht 1 one_pos
    obtain ⟨j, h0, h1, hcol, ⟨v, hv, hvel⟩, hn0, hn1⟩ := hst _ hn hm
    set u : ℝ := bif (s.get j).2 then v else -v with hu
    have hvel' : (G.1.velocity a t : Space) = u • EuclideanSpace.single 2 1 :=
      (one_smul ℝ (G.1.velocity a t : Space)).symm.trans hvel
    have hu0 : u ≠ 0 := by rw [hu]; cases (s.get j).2 <;> simp [hv.ne']
    obtain ⟨d, hd, c, hdc⟩ := exists_combination_unitNormal (hG.det3_pos hT L a ht one_pos hn)
    rw [← hG.normal_eq a ht hn] at hdc
    have hk : d⁻¹ * (n 1 * u / 2) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hd.ne') (div_ne_zero (mul_ne_zero (ne_of_lt hn1) hu0) two_ne_zero)
    refine ⟨j, h0, h1, hcol, u, |d⁻¹ * (n 1 * u / 2)|⁻¹ * (d⁻¹ * (n 1 * u / 2)), ?_, ?_, ?_,
      hvel', ?_⟩
    · have h2 : u * (d⁻¹ * (n 1 * u / 2)) < 0 := by
        have h3 := mul_neg_of_neg_of_pos hn1 (mul_pos (inv_pos.2 hd) (mul_self_pos.2 hu0))
        linarith
      rw [mul_left_comm]
      exact mul_neg_of_pos_of_neg (inv_pos.2 (abs_pos.2 hk)) h2
    · rw [abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.2 hk)]
    · rw [hu]
      cases (s.get j).2 <;> simp [hv]
    · refine (congrArg (fun r => bent r _ _) (hχ1 hm)).trans ((bent_one _ _).trans ?_)
      rw [hτ' a t ht, hν, perp_vertical hd.ne' hvel' hn0 hdc, norm_smul, PiLp.norm_single,
        norm_one, mul_one, Real.norm_eq_abs, smul_smul]
  -- the new framing
  have hvs : ∀ a, ContDiffOn ℝ ∞ (fun t => ((G.1.band a t).2 : Space)) (G.1.domain a) := by
    have hq : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Space) ∞ fun b : TangentBundle (𝓡 3) Space => b.2 :=
      contMDiff_snd_tangentBundle_modelSpace Space (𝓡 3)
    rintro (i | i)
    · exact contMDiffOn_iff_contDiffOn.1 (hq.comp (G.1.isFramedLinkBand.smooth i)).contMDiffOn
    · exact contMDiffOn_iff_contDiffOn.1 (hq.comp_contMDiffOn (G.1.smooth_edge i))
  have hW : G.1.IsFramingField W := by
    refine ⟨fun a => ?_, fun i t => ?_, fun a t ht => ?_, fun i b => ?_⟩
    · have hχs : ContDiffOn ℝ ∞ (fun t => χ (G.1.curve a t)) (G.1.domain a) :=
        contMDiffOn_iff_contDiffOn.1 (χ.contMDiff.comp_contMDiffOn (contMDiffOn_curve a))
      have hBs : ContDiffOn ℝ ∞ (fun t => perp (ν a t) (τ a t)) (G.1.domain a) :=
        (slabLinear (-1) 1).toContinuousLinearMap.contDiff.comp_contDiffOn
          ((ContDiff.cross3 contDiff_fst contDiff_snd).comp_contDiffOn
            ((hG.contDiffOn_normal hT a).prodMk
              ((contDiff_infty_iff_deriv.1 (L.strand_contDiff a)).2.contDiffOn)))
      exact ((contDiffOn_const.sub hχs).smul (hvs a)).add
        ((hχs.mul ((hBs.norm ℝ (hBne a)).inv fun t ht => norm_ne_zero_iff.2 (hBne a t ht))).smul
          hBs)
    · have hband := G.1.isFramedLinkBand.periodic i t
      have h1 : G.1.curve (Sum.inl i) (t + 1) = G.1.curve (Sum.inl i) t :=
        congrArg Bundle.TotalSpace.proj hband
      have h2 : ((G.1.band (Sum.inl i) (t + 1)).2 : Space) = (G.1.band (Sum.inl i) t).2 :=
        congrArg (fun b : TangentBundle (𝓡 3) Space => (b.2 : Space)) hband
      simp only [hW', τ, ν]
      rw [h1, h2, hG.normal_periodic hT L i t, L.periodic_deriv_strand i t]
    · have h := hdet a t ht
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      have hxy' := congrArg (coordChart.pull (G.1.curve a t)) hxy
      rw [map_add, map_smul, map_smul, map_zero, ← hτ' a t ht] at hxy'
      set p := coordChart.pull (G.1.curve a t) (W a t)
      have hx : x * det3 (τ a t) p (ν a t) = det3 (x • τ a t + y • p) p (ν a t) := by
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hy : y * det3 (τ a t) p (ν a t) = det3 (τ a t) (x • τ a t + y • p) (ν a t) := by
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hxy'] at hx hy
      exact ⟨(mul_eq_zero.1 (hx.trans (by simp [det3]))).resolve_right h.ne',
        (mul_eq_zero.1 (hy.trans (by simp [det3]))).resolve_right h.ne'⟩
    · obtain ⟨p, hp⟩ | ⟨e, -⟩ : (∃ p, G.1.endpoint (i, b) = Sum.inl p) ∨
          ∃ e, G.1.endpoint (i, b) = Sum.inr e := by
        cases G.1.endpoint (i, b) <;> simp
      · obtain ⟨c, p⟩ := p
        obtain ⟨-, -, h3, -⟩ := G.1.attached i b c p hp
        have hq : (G.1.label c).portPoint p ∈ Icc (0 : ℝ × ℝ) 1 :=
          (G.1.label c).portPoint_mem p
        have h0 : χ (G.1.curve (Sum.inr i) ((b : ℕ) : ℝ)) = 0 :=
          hχ0 (mem_iUnion.2 ⟨c, _, hq, h3.symm⟩)
        exact (congrArg (fun r => bent r _ _) h0).trans (bent_zero _ _)
      · exact (Fin.cast G.2 e).elim0
  refine ⟨G.reframe hW, ⟨?_, hG.coupons_eq, fun z hz => ?_, fun a t ht r hr => ?_⟩,
    ⟨one_lt_two, hcoupon, fun a u hu hmem => ?_, fun j t ht => ?_⟩, fun a u hu hmem => ?_⟩
  · rw [hG.carrier_eq]
    exact (G.1.image_reframe hW).symm
  · obtain ⟨a, t, ht, r, hr, hz1, hz2, hz3, -⟩ := hG.exists_strand z hz
    refine ⟨a, t, by rcases a with i | i <;> exact ht, r, hr, ?_, ?_, ?_, ?_⟩
    · exact hz1.trans (G.1.curve_reframe hW a t).symm
    · exact hz2.trans (congrArg (r • ·) (G.1.velocity_reframe hW a t).symm)
    · exact hz3.trans (by rcases a with i | i <;> rfl)
    · refine (coordChart.isPositiveFrame_iff (mem_coordChart _) _ _ _).2 ?_
      obtain ⟨x, τz, n, X⟩ := z
      obtain rfl : x = G.1.curve a t := hz1
      obtain rfl : τz = r • G.1.velocity a t := hz2
      obtain ⟨d, hd, c, hdc⟩ := exists_combination_unitNormal (hG.det3_pos hT L a ht hr hz)
      rw [← hG.normal_eq a ht hz, ← hτ' a t ht] at hdc
      rw [show (((G.reframe hW).1.band a t).2 : Space) = W a t from
        congrArg (fun b : TangentBundle (𝓡 3) Space => (b.2 : Space)) (G.1.band_reframe hW a t)]
      show 0 < det3 (coordChart.pull (G.1.curve a t) (r • G.1.velocity a t))
        (coordChart.pull (G.1.curve a t) (W a t)) (coordChart.pull (G.1.curve a t) n)
      rw [map_smul, ← hτ' a t ht, hdc]
      have h := mul_pos (mul_pos hr hd) (hdet a t ht)
      refine h.trans_eq ?_
      simp only [hν, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  · obtain ⟨n, hn⟩ := hG.strand_mem a t (by rcases a with i | i <;> exact ht) r hr
    refine ⟨n, ?_⟩
    have e1 : (G.reframe hW).1.curve a t = G.1.curve a t := G.1.curve_reframe hW a t
    have e2 : (G.reframe hW).1.velocity a t = G.1.velocity a t := G.1.velocity_reframe hW a t
    have e3 : (G.reframe hW).1.strandColour a = G.1.strandColour a := by
      rcases a with i | i <;> rfl
    refine Eq.mp (congrArg (· ∈ A.strands) ?_) hn
    exact sigma_tangent_ext e1.symm (Prod.ext (congrArg (r • ·) e2.symm) (Prod.ext rfl e3.symm))
  · have hmem' : G.1.curve a u ∈ bundleCylinder 2 := G.1.curve_reframe hW a u ▸ hmem
    obtain ⟨j, h0, h1, hcol, v, b, hvb, -, hv, hvel, hWb⟩ :=
      hcylinder a u (by rcases a with i | i <;> exact hu) hmem'
    refine ⟨j, (congrArg (fun x : Space => x 0) (G.1.curve_reframe hW a u)).trans h0,
      (congrArg (fun x : Space => x 1) (G.1.curve_reframe hW a u)).trans h1,
      Eq.trans (by rcases a with i | i <;> rfl) hcol, v, b, hvb, hv,
      (G.1.velocity_reframe hW a u).trans hvel,
      (congrArg (fun b : TangentBundle (𝓡 3) Space => (b.2 : Space))
        (G.1.band_reframe hW a u)).trans hWb⟩
  · obtain ⟨z, hz, hz1⟩ := hex j t ht
    obtain ⟨a, u, hu, r, -, hz', -⟩ := hG.exists_strand z hz
    exact ⟨a, u, by rcases a with i | i <;> exact hu,
      (G.1.curve_reframe hW a u).trans (hz'.symm.trans hz1)⟩
  · have hmem' : G.1.curve a u ∈ bundleCylinder 2 := G.1.curve_reframe hW a u ▸ hmem
    obtain ⟨-, -, -, -, -, b, -, hb, -, -, hWb⟩ :=
      hcylinder a u (by rcases a with i | i <;> exact hu) hmem'
    exact ⟨b, hb, (congrArg (fun b : TangentBundle (𝓡 3) Space => (b.2 : Space))
      (G.1.band_reframe hW a u)).trans hWb⟩

end Export.SpaceBand

end
