/-
The sheet flow of the changed field for a sign notched at its exits.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.FrameSign
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.InsertHeight
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.RimHeight
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Triples
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence

/-!
# The notched sheet flow

For a sign with the rates of the changed field on the rim and a notch at each end of each strip
the changed field is a sheet flow.  Its coordinates at the new saddles are those of the strips,
which for a small width are positive there and see the sign of `Im φ`.  No orbit joins two
saddles, as one into a saddle comes along a vertical line from the rim.

## Main definitions

* `Canon.Sutured.SheetFlow.StripFamily.IsCentred`

## Main results

* `Canon.Sutured.SheetFlow.StripFamily.eventually_isCentred`
* `Canon.Sutured.SheetFlow.StripFamily.exists_isNotched`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s s' : N → ℝ}
  {φ : N → ℂ} {G : SheetFlow o P.height s φ}

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard basis of three-space, counted by its dimension. -/
private def stdBasis : Basis (Fin (finrank ℝ E3)) ℝ E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

/-- Parameters whose frame is positive give a basis that has the orientation. -/
theorem exists_positive_basis {p : N} {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) p}
    (hL : Bijective L)
    (hpos : 0 < frameVolume o p (L (point 1 0 0)) (L (point 0 1 0)) (L (point 0 0 1))) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
      (∀ k, b k = L (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) ∧
      b.orientation = o.toFun p := by
  let L' : E3 →L[ℝ] E3 := L
  let A : E3 ≃ₗ[ℝ] E3 := LinearEquiv.ofBijective (L' : E3 →ₗ[ℝ] E3) hL
  refine ⟨stdBasis.map A, fun k => ?_, ?_⟩
  · show L' (stdBasis k) = _
    simp [stdBasis]
    rfl
  show @Eq (_root_.Orientation ℝ E3 (Fin (finrank ℝ E3))) (stdBasis.map A).orientation (o.toFun p)
  rw [Basis.orientation_map]
  have hdet : 0 < o.sign stdOrientation p * LinearMap.det (A : E3 →ₗ[ℝ] E3) := by
    have h : 0 < o.sign stdOrientation p *
        det3 ![L' (point 1 0 0), L' (point 0 1 0), L' (point 0 0 1)] := hpos
    rw [det3_map L', det3_apply] at h
    have e : L'.det = LinearMap.det (A : E3 →ₗ[ℝ] E3) := rfl
    simpa [point, e] using h
  have hcard : Fintype.card (Fin (finrank ℝ E3)) = finrank ℝ E3 := by simp
  by_cases h1 : @Eq (_root_.Orientation ℝ E3 (Fin (finrank ℝ E3))) (o.toFun p) stdOrientation
  · rw [Manifold.Orientation.sign_of_eq h1, one_mul] at hdet
    exact ((_root_.Orientation.map_eq_iff_det_pos _ A hcard).2 hdet).trans h1.symm
  · rw [Manifold.Orientation.sign_of_ne h1, neg_one_mul, neg_pos] at hdet
    exact ((_root_.Orientation.map_eq_neg_iff_det_neg stdOrientation A hcard).2 hdet).trans
      ((_root_.Orientation.eq_or_eq_neg _ _ hcard).resolve_left h1).symm

/-- A function that is its own derivative after `T` and tends to zero is zero at `T`. -/
private theorem eq_zero_of_tendsto {f : ℝ → ℝ} {T : ℝ} (hlim : Tendsto f atTop (𝓝 0))
    (hf : ∀ t ≥ T, HasDerivAt f (f t) t) : f T = 0 := by
  have hd : ∀ r ≥ T, HasDerivAt (fun r => f r * Real.exp (-r)) 0 r := fun r hr =>
    ((hf r hr).mul (hasDerivAt_neg r).exp).congr_deriv (by simp)
  have hc : ∀ t ∈ Ici T, f t * Real.exp (-t) = f T * Real.exp (-T) := fun t ht =>
    (convex_Ici T).is_const_of_fderivWithin_eq_zero
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) (fun r hr => by
        rw [fderivWithin_eq_fderiv (uniqueDiffOn_Ici T r hr) (hd r hr).differentiableAt,
          (hd r hr).hasFDerivAt.fderiv]
        ext
        simp) ht self_mem_Ici
  have h := tendsto_nhds_unique ((hlim.mul Real.tendsto_exp_neg_atTop_nhds_zero).congr'
    ((eventually_ge_atTop T).mono hc)) tendsto_const_nhds
  simp only [mul_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_right (Real.exp_ne_zero _)

namespace StripFamily

variable (F : StripFamily G)

/-- The width is so small that about each new saddle the coordinates of the strip are positive
and their last one has the sign of `Im φ`. -/
def IsCentred (ε : ℝ) : Prop :=
  ∀ z k, ∀ᶠ p in 𝓝 (point (ε * centre k) 0 0),
    (0 < (φ ((F.strip z).chart p)).im ↔ 0 < p 2) ∧
      ∀ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
        L = mfderiv (𝓡 3) (𝓡 3) (F.strip z).chart p →
        0 < frameVolume o ((F.strip z).chart p) (L (point 1 0 0)) (L (point 0 1 0))
          (L (point 0 0 1))

/-- Small widths are centred. -/
theorem eventually_isCentred : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F.IsCentred ε := by
  refine eventually_all.2 fun z => eventually_all.2 fun k => ?_
  have S := F.isStrip z
  set Φ := (F.strip z).chart
  have h0 : point 0 0 0 ∈ Φ.source := S.segment_subset 0 ⟨S.neg.le, S.pos.le⟩
  have hb := S.positive
  have hvol := eventually_frameVolume_chart o S.mem_atlas (p := G.saddle z)
    (by simpa [← S.map_zero] using Φ.map_source h0) hb
  have hnear : ∀ᶠ p in 𝓝 (point 0 0 0),
      (0 < (φ (Φ p)).im ↔ 0 < p 2) ∧ ∀ L : E3 →L[ℝ] E3, L = mfderiv (𝓡 3) (𝓡 3) Φ p →
        0 < frameVolume o (Φ p) (L (point 1 0 0)) (L (point 0 1 0)) (L (point 0 0 1)) := by
    have ht : Tendsto Φ (𝓝 (point 0 0 0)) (𝓝 (G.saddle z)) := by
      rw [← S.map_zero]; exact Φ.continuousAt h0
    filter_upwards [S.im_sign, ht.eventually hvol, Φ.open_source.mem_nhds h0] with p hi hv hp
    refine ⟨hi, fun L hL => (hv _ _ _).2 ?_⟩
    have hm : Φ.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨S.toIsBranchChart.contMDiffOn.mdifferentiableOn (by simp),
        (contMDiffOn_of_mem_maximalAtlas S.mem_atlas).mdifferentiableOn (by simp)⟩
    let D : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) Φ.symm (Φ p)
    have hinv : ∀ w : E3, D (L w) = w := fun w =>
      hL ▸ DFunLike.congr_fun (hm.symm_comp_deriv hp) w
    show 0 < det3 ![D (L (point 1 0 0)), D (L (point 0 1 0)), D (L (point 0 0 1))]
    rw [hinv, hinv, hinv, det3_apply]
    simp
  have hc : Continuous fun ε : ℝ => point (ε * centre k) 0 0 :=
    (contDiff_point (n := ∞) (contDiff_id.mul contDiff_const) contDiff_const
      contDiff_const).continuous
  exact nhdsWithin_le_nhds ((hc.tendsto' 0 (point 0 0 0) (by simp)).eventually
    (eventually_eventually_nhds.2 hnear))

variable [T2Space N] [CompactSpace N]

/-- **The changed field is a sheet flow for a notched sign.** -/
theorem exists_isNotched (hφ : P.IsSheet φ) {ε : ℝ} (hε : F.Fits ε) (hc : F.IsCentred ε)
    (hs' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s')
    (hrate : ∃ c : N → ℝ, Continuous c ∧ ∀ x, P.height x = 0 → φ x = 1 →
      0 < c x ∧ rateAlong (F.field ε) P.height x = -(c x * s' x))
    (hsign : ∀ x, P.height x = 0 → φ x = 1 → s' x = 0 → 0 < rateAlong (F.field ε) s' x)
    (htop : ∀ z, ∃ α β, -(3 * ε / 4) < α ∧ α < β ∧ β < -(ε / 4) ∧
      ∀ u, |u| ≤ 2 * ε →
        (0 < s' ((F.strip z).chart (point u ((F.strip z).top u) 0)) ↔ u ∈ Ioo α β) ∧
        (s' ((F.strip z).chart (point u ((F.strip z).top u) 0)) = 0 ↔ u = α ∨ u = β))
    (hbot : ∀ z, ∃ α β, ε / 4 < α ∧ α < β ∧ β < 3 * ε / 4 ∧
      ∀ u, |u| ≤ 2 * ε →
        (0 < s' ((F.strip z).chart (point u ((F.strip z).bot u) 0)) ↔ u ∈ Ioo α β) ∧
        (s' ((F.strip z).chart (point u ((F.strip z).bot u) 0)) = 0 ↔ u = α ∨ u = β)) :
    ∃ (G' : SheetFlow o P.height s' φ) (e : Fin G.size × Fin 3 ≃ Fin G'.size),
      F.IsNotched ε G' e := by
  classical
  have hε0 := hε.1
  set e : Fin G.size × Fin 3 ≃ Fin (G.size * 3) := finProdFinEquiv
  set ctr : Fin 3 → E3 := fun k => point (ε * centre k) 0 0
  set sad : Fin G.size → Fin 3 → N := fun z k => (F.strip z).chart (ctr k)
  have hu : ∀ (z : Fin G.size) k, |ε * centre k| < (F.strip z).width := fun z k =>
    (abs_centre_le hε0 k).trans_lt (by linarith [hε.2 z])
  have hmc : ∀ (z : Fin G.size) k v, F.model z ε (ε * centre k) v = point 0 (-v) 0 :=
    fun z k v => by
    simpa using F.model_eq hε0 z k v (x := 0) (by rw [abs_zero]; linarith)
  have hbox : ∀ z k, ctr k ∈ stripBox (F.strip z).first (F.strip z).second
      (2 * (F.strip z).width) (2 * (F.strip z).margin) := fun z k => by
    have S := F.isStrip z
    exact ⟨(hu z k).le.trans (by linarith [S.width_pos]),
      by simp only [ctr, point_one]; linarith [S.margin.1, S.neg],
      by simp only [ctr, point_one]; linarith [S.margin.1, S.pos],
      by simp [ctr, S.width_pos.le]⟩
  have hmid : ∀ z k, (0 : ℝ) ∈
      Ioo ((F.strip z).bot (ε * centre k)) ((F.strip z).top (ε * centre k)) := fun z k => by
    have S := F.isStrip z
    obtain ⟨-, -, ht, hb⟩ := S.graph _ (hu z k).le
    exact ⟨by linarith [(abs_lt.1 hb).2, S.margin.2.2, S.margin.1],
      by linarith [(abs_lt.1 ht).1, S.margin.2.1, S.margin.1]⟩
  have hpos : ∀ z k, 0 < P.height (sad z k) ∧ φ (sad z k) = 1 := fun z k => by
    have S := F.isStrip z
    have h := ((S.height_iff (ε * centre k) 0 (hu z k).le
      (by linarith [S.margin.1, S.neg]) (by linarith [S.margin.1, S.pos])).1).2 (hmid z k)
    exact ⟨h, (S.sheet_iff _ (S.box_subset (hbox z k)) h.le).2 rfl⟩
  have hinj : Injective fun i : Fin (G.size * 3) => sad (e.symm i).1 (e.symm i).2 := by
    intro i j hij
    apply e.symm.injective
    change sad (e.symm i).1 (e.symm i).2 = sad (e.symm j).1 (e.symm j).2 at hij
    revert hij
    generalize e.symm i = zi
    generalize e.symm j = zj
    obtain ⟨z, k⟩ := zi
    obtain ⟨z', k'⟩ := zj
    intro hij
    by_cases hz : z = z'
    · subst hz
      have h := congrArg (fun q : E3 => q 0) ((F.strip z).chart.injOn
        ((F.isStrip z).box_subset (hbox z k)) ((F.isStrip z).box_subset (hbox z k')) hij)
      simp only [ctr, point_zero, mul_eq_mul_left_iff, hε0.ne', or_false, centre,
        sub_left_inj, Nat.cast_inj] at h
      rw [Fin.ext h]
    · exact (Set.disjoint_left.1 (F.disjoint hz) ⟨_, hbox z k, rfl⟩ ⟨_, hbox z' k', hij.symm⟩).elim
  -- the coordinates at the new saddles
  have hU : ∀ z k, ∃ U : Set E3, IsOpen U ∧ ctr k ∈ U ∧ U ⊆ (F.strip z).chart.source ∧
      ∀ p ∈ U, |p 0 - ε * centre k| < ε / 4 ∧
        p ∈ stripBox (F.strip z).first (F.strip z).second (2 * (F.strip z).width)
          (2 * (F.strip z).margin) ∧
        (F.strip z).second - (F.strip z).margin ≤ p 1 ∧
        p 1 ≤ (F.strip z).first + (F.strip z).margin ∧ 0 < P.height ((F.strip z).chart p) ∧
        (0 < (φ ((F.strip z).chart p)).im ↔ 0 < p 2) := by
    intro z k
    have S := F.isStrip z
    have hps := S.box_subset (hbox z k)
    have hcd := fun i => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).continuousAt (x := ctr k)
    have hall : ∀ᶠ p in 𝓝 (ctr k), p ∈ (F.strip z).chart.source ∧
        |p 0 - ε * centre k| < ε / 4 ∧ |p 0| < (F.strip z).width ∧ |p 1| < (F.strip z).margin ∧
        |p 2| < (F.strip z).width ∧ 0 < P.height ((F.strip z).chart p) ∧
        (0 < (φ ((F.strip z).chart p)).im ↔ 0 < p 2) := by
      refine Filter.Eventually.and ((F.strip z).chart.open_source.mem_nhds hps) <|
        Filter.Eventually.and (((hcd 0).sub continuousAt_const).abs.preimage_mem_nhds
          (Iio_mem_nhds (by simp [ctr, hε0]))) <|
        Filter.Eventually.and ((hcd 0).abs.preimage_mem_nhds (Iio_mem_nhds (hu z k))) <|
        Filter.Eventually.and ((hcd 1).abs.preimage_mem_nhds
          (Iio_mem_nhds (by simp [ctr, S.margin.1]))) <|
        Filter.Eventually.and ((hcd 2).abs.preimage_mem_nhds
          (Iio_mem_nhds (by simp [ctr, S.width_pos]))) <|
        Filter.Eventually.and ((P.isCompactSide.contMDiff.continuous.continuousAt.comp
          ((F.strip z).chart.continuousAt hps)).preimage_mem_nhds (Ioi_mem_nhds (hpos z k).1))
          ((hc z k).mono fun p hp => hp.1)
    obtain ⟨U, hUsub, hUo, hUm⟩ := mem_nhds_iff.1 hall
    refine ⟨U, hUo, hUm, fun p hp => (hUsub hp).1, fun p hp => ?_⟩
    obtain ⟨-, h0, h0', h1, h2, hH, hI⟩ := hUsub hp
    obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
    exact ⟨h0, ⟨by linarith [S.width_pos], by linarith [S.margin.1, S.neg],
      by linarith [S.margin.1, S.pos], by linarith [S.width_pos]⟩,
      by linarith [S.margin.1, S.neg], by linarith [S.margin.1, S.pos], hH, hI⟩
  choose U hUo hUc hUsub hUp using hU
  set T : Fin 3 → E3 ≃ₜ E3 := fun k => Homeomorph.addRight (-ctr k)
  set ch : Fin G.size → Fin 3 → OpenPartialHomeomorph N E3 := fun z k =>
    ((F.strip z).chart.restrOpen (U z k) (hUo z k)).symm.transHomeomorph (T k)
  have hsrc : ∀ z k q, q ∈ (ch z k).source ↔
      q ∈ (F.strip z).chart.target ∧ (F.strip z).chart.symm q ∈ U z k := fun z k q => Iff.rfl
  have hval : ∀ z k q, ch z k q = (F.strip z).chart.symm q - ctr k := fun z k q =>
    (sub_eq_add_neg _ _).symm
  have hatlas : ∀ z k, ch z k ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N := fun z k => by
    refine transHomeomorph_mem_maximalAtlas_of_contDiff ?_ (T k)
      (contDiff_id.add contDiff_const) (contDiff_id.add contDiff_const)
    exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      ((contMDiffOn_of_mem_maximalAtlas (F.isStrip z).mem_atlas).mono fun q hq => hq.1)
      ((F.isStrip z).toIsBranchChart.contMDiffOn.mono fun q hq => hq.1)
  have hmem : ∀ z k, sad z k ∈ (ch z k).source ∧ ch z k (sad z k) = 0 := fun z k => by
    have hp := (F.isStrip z).box_subset (hbox z k)
    refine ⟨(hsrc z k _).2 ⟨(F.strip z).chart.map_source hp, ?_⟩, ?_⟩
    · rw [(F.strip z).chart.left_inv hp]; exact hUc z k
    · rw [hval, (F.strip z).chart.left_inv hp, sub_self]
  -- what a point of such a source is
  have hpt : ∀ z k, ∀ q ∈ (ch z k).source, ∃ p, p ∈ U z k ∧ p ∈ (F.strip z).chart.source ∧
      (F.strip z).chart p = q ∧ ch z k q = p - ctr k := fun z k q hq => by
    obtain ⟨hqt, hqU⟩ := (hsrc z k q).1 hq
    exact ⟨_, hqU, (F.strip z).chart.map_target hqt, (F.strip z).chart.right_inv hqt, hval z k q⟩
  have hsheet : ∀ z k, ∀ q ∈ (ch z k).source, 0 < P.height q ∧ (φ q = 1 ↔ ch z k q 2 = 0) ∧
      (0 < (φ q).im ↔ 0 < ch z k q 2) := fun z k q hq => by
    obtain ⟨p, hpU, hps, rfl, hp⟩ := hpt z k q hq
    obtain ⟨-, -, -, -, hH, hI⟩ := hUp z k p hpU
    rw [hp]
    simp only [ctr, PiLp.sub_apply, point_two, sub_zero]
    exact ⟨hH, (F.isStrip z).sheet_iff p hps hH.le, hI⟩
  have hderiv : ∀ z k, ∀ p ∈ U z k, ∀ w : E3,
      mfderiv (𝓡 3) (𝓡 3) (ch z k) ((F.strip z).chart p)
        (mfderiv (𝓡 3) (𝓡 3) (F.strip z).chart p w) = w := fun z k p hp w => by
    have hps := hUsub z k hp
    have hm : MDifferentiableAt (𝓡 3) (𝓡 3) (ch z k) ((F.strip z).chart p) :=
      (contMDiffAt_of_mem_maximalAtlas (hatlas z k) ((hsrc z k _).2
        ⟨(F.strip z).chart.map_source hps, by rwa [(F.strip z).chart.left_inv hps]⟩)
        ).mdifferentiableAt (by simp)
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (F.strip z).chart p :=
      ((F.isStrip z).toIsBranchChart.contMDiffOn.contMDiffAt
        ((F.strip z).chart.open_source.mem_nhds hps)).mdifferentiableAt (by simp)
    have hev : ch z k ∘ (F.strip z).chart =ᶠ[𝓝 p] fun y => y - ctr k := by
      filter_upwards [(hUo z k).mem_nhds hp] with y hy
      rw [comp_apply, hval, (F.strip z).chart.left_inv (hUsub z k hy)]
    have h := mfderiv_comp p hm hd
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv, fderiv_sub_const, fderiv_fun_id] at h
    exact (DFunLike.congr_fun h w).symm
  have hfield : ∀ z k, ∀ q ∈ (ch z k).source, φ q = 1 →
      mfderiv (𝓡 3) (𝓡 3) (ch z k) q (F.field ε q) =
        WithLp.toLp 2 ![ch z k q 0, -(ch z k q 1), 0] := fun z k q hq hq1 => by
    obtain ⟨p, hpU, hps, rfl, hp⟩ := hpt z k q hq
    obtain ⟨h0, hbx, hb, hb', hH, -⟩ := hUp z k p hpU
    have h2 : p 2 = 0 := ((F.isStrip z).sheet_iff p hps hH.le).1 hq1
    have e : p = point (p 0) (p 1) 0 := by conv_lhs => rw [← point_eta p, h2]
    have hfl := F.field_eq_model hε z hbx.1 hb hb'
    have hml := F.model_eq hε0 z k (p 1) h0.le
    rw [add_sub_cancel] at hml
    rw [← e, hml] at hfl
    rw [hfl, hderiv z k p hpU, hp]
    simp [ctr, point]
    rfl
  -- height
  obtain ⟨g, hg, hginc⟩ := F.exists_height hε
  set Z : Set N := range fun i : Fin (G.size * 3) => sad (e.symm i).1 (e.symm i).2
  have hZ : ∀ x, x ∉ Z → ∀ z k, x ≠ (F.strip z).chart (point (ε * centre k) 0 0) :=
    fun x hx z k hxe => hx ⟨e (z, k), by simp [hxe, sad, ctr]⟩
  obtain ⟨f, hf, hfs, hfinc⟩ := hφ.exists_height_rim (F.contMDiff_field hε) hs' hg
    (Z := Z) (finite_range _).isClosed (by rintro x ⟨-, i, rfl⟩; exact (hpos _ _).1)
    (hrate.imp fun c hc' => ⟨hc'.1, fun x hx => hc'.2 x hx.1 hx.2⟩)
    (fun x hx => hsign x hx.1 hx.2)
    fun x hx => hginc x hx.1.1 hx.1.2 (hZ x hx.2)
  have hzero : ∀ z k, F.field ε (sad z k) = 0 := fun z k => by
    have S := F.isStrip z
    show F.field ε ((F.strip z).chart (point (ε * centre k) 0 0)) = 0
    rw [F.field_eq_model hε z (by linarith [hu z k, abs_nonneg (ε * centre k)])
      (by linarith [S.margin.1, S.neg]) (by linarith [S.margin.1, S.pos]),
      hmc z k 0, show point 0 (-0) 0 = (0 : E3) by ext i; fin_cases i <;> simp]
    exact map_zero _
  obtain ⟨θ, hθ⟩ := exists_isFlowOf (F.contMDiff_field hε)
  -- an orbit into a saddle on the sheet is vertical up to the rim
  have hno : ∀ i j, ∀ q ∈ unstableIn P.height (F.field ε) (sad (e.symm i).1 (e.symm i).2) ∩
      stableIn P.height (F.field ε) (sad (e.symm j).1 (e.symm j).2), φ q = 1 →
      q = sad (e.symm i).1 (e.symm i).2 := by
    intro i j
    generalize e.symm i = zi
    generalize e.symm j = zj
    obtain ⟨z, k⟩ := zj
    obtain ⟨z₁, k₁⟩ := zi
    rintro q ⟨hqu, hqs⟩ hq1
    obtain ⟨hup, hul⟩ := (mem_unstableIn_iff (F.contMDiff_field hε) hθ).1 hqu
    obtain ⟨hsp, hsl⟩ := (mem_stableIn_iff (F.contMDiff_field hε) hθ).1 hqs
    have hall : ∀ t, 0 < P.height (θ t q) := fun t => (le_total t 0).elim (hup t) (hsp t)
    have hone : ∀ t, φ (θ t q) = 1 := fun t => flow_mem_sheet_of_tangent (F.contMDiff_field hε)
      (fun x h0 h1 => F.tangent_field hφ hε h0 h1) hφ hθ hq1 fun u _ => hall u
    -- late times are in the coordinates at the saddle
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
      (hsl.eventually ((ch z k).open_source.mem_nhds (hmem z k).1))
    set T₁ := max T₀ 0
    set γ : ℝ → E3 := fun t => ch z k (θ t q)
    have hγd : ∀ t ≥ T₁, HasDerivAt γ (point (γ t 0) (-(γ t 1)) 0) t := fun t ht => by
      have hsrc' := hT₀ t ((le_max_left _ _).trans ht)
      have h1 := ((contMDiffAt_of_mem_maximalAtlas (hatlas z k) hsrc').mdifferentiableAt
        (by simp)).hasMFDerivAt.comp t (hθ.isIntegralCurve q t)
      have h2 : HasFDerivAt γ ((show E3 →L[ℝ] E3 from mfderiv (𝓡 3) (𝓡 3) (ch z k) (θ t q)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (F.field ε (θ t q) : E3))) t :=
        hasMFDerivAt_iff_hasFDerivAt.1 h1
      refine h2.hasDerivAt.congr_deriv ?_
      show mfderiv (𝓡 3) (𝓡 3) (ch z k) (θ t q) ((1 : ℝ) • F.field ε (θ t q)) = _
      rw [one_smul]
      exact hfield z k _ hsrc' (hone t)
    have hlim : Tendsto (fun t => γ t 0) atTop (𝓝 0) := by
      have h := ((ch z k).continuousAt (hmem z k).1).tendsto.comp hsl
      rw [(hmem z k).2] at h
      simpa [γ, comp_def] using ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).tendsto 0).comp h
    have hu0 : γ T₁ 0 = 0 := eq_zero_of_tendsto (f := fun t => γ t 0) hlim fun r hr =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0).hasFDerivAt.comp_hasDerivAt r (hγd r hr)
    -- from there the orbit is vertical
    have hsrc₁ := hT₀ T₁ (le_max_left _ _)
    obtain ⟨p, hpU, hps, hpq, hpch⟩ := hpt z k _ hsrc₁
    obtain ⟨-, hbx, hb, hb', hH, -⟩ := hUp z k p hpU
    have hp2 : p 2 = 0 := ((F.isStrip z).sheet_iff p hps hH.le).1 (hpq ▸ hone T₁)
    have hp0 : p 0 = ε * centre k := by
      have : γ T₁ 0 = p 0 - ε * centre k := by simp [γ, hpch, ctr]
      linarith [hu0]
    have hv : p 1 ∈ Ioo ((F.strip z).bot (ε * centre k)) ((F.strip z).top (ε * centre k)) := by
      have h := ((F.isStrip z).height_iff (ε * centre k) (p 1) (hu z k).le hbx.2.1 hbx.2.2.1).1
      rw [← hp0, show point (p 0) (p 1) 0 = p by rw [← hp2, point_eta]] at h
      rw [← hp0]
      exact h.1 hH
    by_cases hv0 : p 1 = 0
    · have hq : θ T₁ q = sad z k := by
        rw [← hpq]
        exact congrArg (F.strip z).chart (by rw [← point_eta p, hp0, hv0, hp2])
      have hfix := IsFlowOf.eq_self_of_field_eq_zero hθ (F.contMDiff_field hε) (hzero z k) (-T₁)
      rw [← hq, ← hθ.map_add, neg_add_cancel, hθ.map_zero] at hfix
      have hq' : q = sad z k := hfix.trans hq
      have hconst : ∀ t, θ t q = sad z k := fun t => by
        rw [hq']; exact IsFlowOf.eq_self_of_field_eq_zero hθ (F.contMDiff_field hε) (hzero z k) t
      simp only [hconst] at hul
      exact hq'.trans (tendsto_nhds_unique tendsto_const_nhds hul)
    exfalso
    -- backwards it reaches the rim
    obtain ⟨ve, hve, hve'⟩ : ∃ ve, (ve = (F.strip z).top (ε * centre k) ∨
        ve = (F.strip z).bot (ε * centre k)) ∧ 1 ≤ ve / p 1 := by
      rcases lt_or_gt_of_ne hv0 with hneg | hpo
      · exact ⟨_, Or.inr rfl, (le_div_iff_of_neg hneg).2 (by linarith [hv.1])⟩
      · exact ⟨_, Or.inl rfl, (le_div_iff₀ hpo).2 (by linarith [hv.2])⟩
    set τ := Real.log (ve / p 1)
    obtain ⟨-, -, hgt, hgb⟩ := (F.isStrip z).graph _ (hu z k).le
    have hve2 : ve ∈ Ioo ((F.strip z).second - (F.strip z).margin)
        ((F.strip z).first + (F.strip z).margin) := by
      rcases hve with rfl | rfl <;> constructor <;>
        linarith [(abs_lt.1 hgt).1, (abs_lt.1 hgt).2, (abs_lt.1 hgb).1, (abs_lt.1 hgb).2,
          (F.isStrip z).pos, (F.isStrip z).neg, (F.isStrip z).margin.1]
    have hexp : p 1 * Real.exp (-(-τ)) = ve := by
      rw [neg_neg, Real.exp_log (one_pos.trans_le hve'), mul_div_cancel₀ _ hv0]
    have hfl := hε.flow_eq hθ z k (x := 0) (y := p 1) (r := -τ) (by simp [hε0]) (by simp [hε0])
      ⟨by linarith [hv.1, (abs_lt.1 hgb).1], by linarith [hv.2, (abs_lt.1 hgt).2]⟩
      (hexp.symm ▸ hve2)
    rw [hexp, zero_mul, add_zero, show point (ε * centre k) (p 1) 0 = p by
      rw [← hp0, ← hp2, point_eta], hpq, ← hθ.map_add] at hfl
    refine (hall (-τ + T₁)).ne' ?_
    rw [hfl]
    exact ((F.isStrip z).graph_rim _ (hu z k).le ve hve).1
  refine ⟨{
    field := F.field ε
    height := f
    size := G.size * 3
    saddle := fun i => sad (e.symm i).1 (e.symm i).2
    chart := fun i => ch (e.symm i).1 (e.symm i).2
    contMDiff_field := F.contMDiff_field hε
    contMDiff_height := hf
    tangent := fun x h0 h1 => F.tangent_field hφ hε h0 h1
    rate_rim := hrate
    rate_sign := hsign
    height_rim := fun x h0 h1 => by rw [hfs x ⟨h0, h1⟩]; exact ⟨Iff.rfl, Iff.rfl⟩
    increases := fun x h0 h1 hx => hfinc x ⟨⟨h0, h1⟩, hx⟩
    injective := hinj
    saddle_mem := fun i => ⟨(hpos _ _).1, (hpos _ _).2, hzero _ _⟩
    chart_mem := fun i => ⟨hatlas _ _, hmem _ _⟩
    chart_positive := fun i => ?_
    chart_sheet := fun i => hsheet _ _
    chart_field := fun i => hfield _ _
    no_connection := hno }, e, ⟨hε, rfl, fun z k => ?_, fun z k q hq => ?_, htop, hbot⟩⟩
  · generalize e.symm i = zk
    obtain ⟨z, k⟩ := zk
    have hm : (F.strip z).chart.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨(F.isStrip z).toIsBranchChart.contMDiffOn.mdifferentiableOn (by simp),
        (contMDiffOn_of_mem_maximalAtlas (F.isStrip z).mem_atlas).mdifferentiableOn (by simp)⟩
    obtain ⟨b, hb, hbo⟩ := exists_positive_basis (o := o) (p := sad z k)
      (L := mfderiv (𝓡 3) (𝓡 3) (F.strip z).chart (ctr k))
      (hm.mfderiv_bijective ((F.isStrip z).box_subset (hbox z k)))
      ((hc z k).self_of_nhds.2 _ rfl)
    exact ⟨b, fun l => by rw [hb]; exact hderiv z k (ctr k) (hUc z k) _, hbo⟩
  · show sad (e.symm (e (z, k))).1 (e.symm (e (z, k))).2 = _
    rw [Equiv.symm_apply_apply]
  · change q ∈ (ch (e.symm (e (z, k))).1 (e.symm (e (z, k))).2).source at hq
    rw [Equiv.symm_apply_apply] at hq
    refine ⟨((hsrc z k q).1 hq).1, ?_⟩
    show ch (e.symm (e (z, k))).1 (e.symm (e (z, k))).2 q = _
    rw [Equiv.symm_apply_apply]
    exact hval z k q

end StripFamily

end Canon.Sutured.SheetFlow
