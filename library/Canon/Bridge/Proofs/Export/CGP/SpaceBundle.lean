import Canon.Bridge.Proofs.Export.CGP.SpaceShear
import Canon.Bridge.Proofs.Export.CGP.SpaceStrands
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscBundleExistence
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Ribbon graphs moved to straight bundles over a disc

A ribbon graph off the wall of the twist is moved by a diffeomorphism of space, isotopic to the
identity with compact support off the wall, onto a graph which in the cylinder of radius two
consists of vertical segments with constant framing: the isotopy of the other part of the library gives the
segments, and a shear along their plane straightens the framings.

## Main results

* `Export.exists_segment_image`: the segments.
* `Export.exists_straight_image`: the segments with constant framing.
-/

universe v u

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export

open Canon (IsIsotopicToIdIn twistWall bundleCylinder TangleEnd)
open Canon.Skein (lanePlace)
open SpaceImages SpaceStrands

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3
/-- The coordinates of a tangent vector of space. -/
private abbrev co (v : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ := WithLp.ofLp v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The differential of a map of space read as the derivative. -/
theorem mfderiv_space_apply (f : Space → Space) (x v : Space) :
    (mfderiv (𝓡 3) (𝓡 3) f x v : Space) = fderiv ℝ f x v := by
  rw [mfderiv_eq_fderiv]
  rfl

/-- The coordinates of a vector moved along the first axis. -/
theorem coord_add_smul_single (w : Space) (a : ℝ) (i : Fin 3) :
    (w + a • EuclideanSpace.single 0 1 : Space) i = w i + if i = 0 then a else 0 := by
  simp [PiLp.single_apply]

/-- In a positive frame of a vertical and a first horizontal vector the sign of the middle
coordinate of the last one. -/
theorem neg_of_isPositiveFrame {x : Space} {τ b n : Space} {a β : ℝ} (hab : a * β < 0)
    (hτ : τ = a • EuclideanSpace.single 2 1) (hb : b = β • EuclideanSpace.single 0 1)
    (h : Canon.IsPositiveFrame ((o₃).toFun x)
      (RibbonSkein.OtherBridge.frame3 (M := Space) (x := x) τ b n)) :
    n 1 < 0 := by
  have ho : (o₃).toFun x = Canon.euclideanOrientation 3 :=
    congrArg (fun O : Canon.ManifoldOrientation (𝓡 3) Space => O.orient x)
      (Manifold.Orientation.toOther_euclidean 3)
  rw [ho] at h
  have h' : 0 < (Matrix.of fun i j : Fin 3 => (![τ, b, n] j : Space) i).det := by
    refine lt_of_lt_of_eq ((Canon.isPositiveFrame_euclidean_det _).1 h) (congrArg Matrix.det ?_)
    ext i j
    fin_cases j <;> rfl
  rw [Matrix.det_fin_three] at h'
  simp [hτ, hb] at h'
  nlinarith

/-- **The segments.** An isotopy off the wall moves the graph so that in the cylinder it consists
of vertical segments, each framed to the side of the negative second axis. -/
theorem exists_segment_image {R : InManifold C o₃} (hR : Disjoint R.support twistWall) :
    ∃ (h : Space → Space) (s : List (TangleEnd C)), IsIsotopicToIdIn (𝓡 3) twistWallᶜ h ∧
      ∀ T : InManifold C o₃, InManifold.IsImage h R T →
        (∀ w ∈ T.coupons, ∀ q, w.1 q ∉ bundleCylinder 2) ∧
        (∀ z ∈ T.strands, z.1 ∈ bundleCylinder 2 → ∃ j : Fin s.length,
          z.1 0 = lanePlace s.length j ∧ z.1 1 = 0 ∧ z.2.2.2 = (s.get j).1 ∧
          (∃ v : ℝ, 0 < v ∧ (z.2.1 : Space) =
            (bif (s.get j).2 then v else -v) • EuclideanSpace.single 2 1) ∧
          co z.2.2.1 1 < 0) ∧
        ∀ j : Fin s.length, ∀ t ∈ Icc (-2 : ℝ) 2,
          ∃ z ∈ T.strands, z.1 = !₂[lanePlace s.length j, 0, t] := by
  obtain ⟨G, hG⟩ := RibbonSkein.OtherBridge.exists_graph_isPictureOf (o := o₃) R
  have himg : R.support = G.1.image := (InManifold.support_eq_carrier R).trans hG.carrier_eq
  obtain ⟨h, hs, hi, hm, s, hh, hb⟩ :=
    Canon.ClosedEmbeddedRibbonGraph.exists_isDiscBundle G (himg ▸ hR) one_lt_two
  refine ⟨h, s, hh, fun T hT => ⟨fun w hw q hq => ?_, fun z hz hzC => ?_, fun j t ht => ?_⟩⟩
  · rw [hT.2] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    rw [hG.coupons_eq] at hw₀
    obtain ⟨c, -, hc⟩ := hw₀
    obtain ⟨⟨p, hp⟩, hpq⟩ :=
      (hc.range_eq.symm ▸ mem_range_self q : w₀.1 q ∈ range fun p : unitSquare => G.1.coupon c p)
    exact hb.coupon_notMem c p ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩
      (by
        show h (G.1.coupon c p) ∈ _
        rw [show G.1.coupon c p = w₀.1 q from hpq]
        exact hq)
  · rw [hT.1] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    obtain ⟨e, t, ht, r, hr, hz1, hz2, hz3, hz4⟩ := hG.exists_strand z₀ hz₀
    have hcur := G.1.curve_map hs hi hm e t
    obtain ⟨j, h0, h1, hcol, v, b, hvb, hv, hvel, hband⟩ :=
      hb.exists_place e t ht (by rw [hcur, ← hz1]; exact hzC)
    have hcol' : (G.1.map hs hi hm).strandColour e = G.1.strandColour e := by
      rcases e with i | i <;> rfl
    rw [G.1.velocity_map hs hi hm e ht] at hvel
    rw [G.1.band_map hs hi hm e t] at hband
    rw [hcur, ← hz1] at h0 h1
    have hτ : (mfderiv (𝓡 3) (𝓡 3) h z₀.1 z₀.2.1 : Space) =
        (r * v) • EuclideanSpace.single 2 1 := by
      refine (mfderiv_space_apply h z₀.1 z₀.2.1).trans ?_
      show fderiv ℝ h z₀.1 z₀.2.1 = ((r * v) • EuclideanSpace.single 2 1 : Space)
      rw [show (z₀.2.1 : Space) = r • G.1.velocity e t from hz2, hz1, map_smul, mul_smul]
      exact congrArg (r • ·) ((mfderiv_space_apply h _ _).symm.trans hvel)
    have hbd : (mfderiv (𝓡 3) (𝓡 3) h z₀.1 (G.1.band e t).2 : Space) =
        b • EuclideanSpace.single 0 1 := by
      rw [hz1]
      exact hband
    refine ⟨j, h0, h1, hz3.trans (hcol'.symm.trans hcol), ⟨r * |v|, ?_, ?_⟩, ?_⟩
    · exact mul_pos hr (abs_pos.2 fun h0 => by simp [h0] at hvb)
    · refine hτ.trans ?_
      cases hd : (s.get j).2 <;> simp only [hd, cond_true, cond_false] at hv ⊢
      · rw [abs_of_neg (by linarith)]
        ring_nf
      · rw [abs_of_pos hv]
    · obtain ⟨hdim, hp⟩ := ((o₃).preservesAt_iff_other o₃ h z₀.1).1
        (preserves_of_isIsotopicToIdIn hh z₀.1)
      have hframe := (hp _).1 hz4
      refine neg_of_isPositiveFrame (x := h z₀.1) (a := r * v) (β := b)
        (by nlinarith) hτ hbd ?_
      refine Eq.mp (congrArg (Canon.IsPositiveFrame _) (funext fun i => ?_)) hframe
      simp only [Canon.frameMap, RibbonSkein.OtherBridge.frame3]
      rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast hdim i) =
        Fin.cast finrank_euclideanSpace_fin i from Fin.ext rfl]
      generalize Fin.cast finrank_euclideanSpace_fin i = k
      fin_cases k <;> rfl
  · obtain ⟨e, u, hu, heu⟩ := hb.exists_param j t ht
    obtain ⟨n, hn⟩ := hG.strand_mem e u hu 1 one_pos
    refine ⟨_, hT.1 ▸ mem_image_of_mem _ hn, ?_⟩
    exact (G.1.curve_map hs hi hm e u).symm.trans heu

/-- A real function with smooth germs and nonzero derivative at a point has a right inverse that
is smooth near the value. -/
theorem exists_smooth_rightInverse {ρ : ℝ → ℝ} {s₀ c : ℝ}
    (hρ : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ ∞ ρ s) (hd : HasDerivAt ρ c s₀) (hc : c ≠ 0) :
    ∃ σ : ℝ → ℝ, σ (ρ s₀) = s₀ ∧ ∀ᶠ t in 𝓝 (ρ s₀), ρ (σ t) = t ∧ ContDiffAt ℝ ∞ σ t := by
  have h0 := hρ.self_of_nhds
  set e := h0.toOpenPartialHomeomorph ρ (hd.hasFDerivAt_equiv hc) (by simp) with he
  have hmem : ρ s₀ ∈ e.target :=
    h0.image_mem_toOpenPartialHomeomorph_target (hd.hasFDerivAt_equiv hc) (by simp)
  have hsrc : s₀ ∈ e.source :=
    h0.mem_toOpenPartialHomeomorph_source (hd.hasFDerivAt_equiv hc) (by simp)
  have hcoe : (e : ℝ → ℝ) = ρ := h0.toOpenPartialHomeomorph_coe _ _
  have hinv : e.symm (ρ s₀) = s₀ := by rw [← hcoe]; exact e.left_inv hsrc
  have hcont : ContinuousAt e.symm (ρ s₀) := e.continuousAt_symm hmem
  have hder : ∀ᶠ s in 𝓝 s₀, deriv ρ s ≠ 0 := by
    have h : ContinuousAt (fun s => fderiv ℝ ρ s 1) s₀ :=
      ((h0.fderiv_right (m := ∞) (by simp)).continuousAt).clm_apply continuousAt_const
    refine h.eventually_ne ?_
    rw [fderiv_apply_one_eq_deriv, hd.deriv]
    exact hc
  refine ⟨e.symm, hinv, ?_⟩
  filter_upwards [e.open_target.mem_nhds hmem, hcont.eventually (hinv.symm ▸ hρ.and hder)]
    with t ht ⟨ht1, ht2⟩
  refine ⟨by rw [← hcoe]; exact e.right_inv ht, ?_⟩
  refine e.contDiffAt_symm ht (f₀' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ ht2))
    ?_ (hcoe ▸ ht1)
  rw [hcoe]
  exact ((ht1.differentiableAt (by simp)).hasDerivAt).hasFDerivAt_equiv ht2

/-- The slope of the framing over one lane is the restriction of a smooth function. -/
theorem exists_laneSlope {T : InManifold C o₃} {n : ℕ} {col : Fin n → C}
    (hc : ∀ w ∈ T.coupons, ∀ q, w.1 q ∉ bundleCylinder 2)
    (hs : ∀ z ∈ T.strands, z.1 ∈ bundleCylinder 2 → ∃ j : Fin n,
      z.1 0 = lanePlace n j ∧ z.1 1 = 0 ∧ z.2.2.2 = col j ∧
      (∃ v : ℝ, v ≠ 0 ∧ (z.2.1 : Space) = v • EuclideanSpace.single 2 1) ∧
      co z.2.2.1 1 < 0)
    (hp : ∀ j : Fin n, ∀ t ∈ Icc (-2 : ℝ) 2, ∃ z ∈ T.strands, z.1 = !₂[lanePlace n j, 0, t])
    (j : Fin n) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ∀ z ∈ T.strands, z.1 ∈ bundleCylinder 2 →
      z.1 0 = lanePlace n j → co z.2.2.1 0 + a (z.1 2) * co z.2.2.1 1 = 0 := by
  let Good : ℝ → Set ℝ := fun t => {c | ∀ z ∈ T.strands, z.1 ∈ bundleCylinder 2 →
    z.1 0 = lanePlace n j → z.1 2 = t → co z.2.2.1 0 + c * co z.2.2.1 1 = 0}
  have hconv : ∀ t, Convex ℝ (Good t) := fun t c hc' d hd p q _ _ hpq z hz h1 h2 h3 => by
    have e1 := hc' z hz h1 h2 h3
    have e2 := hd z hz h1 h2 h3
    simp only [smul_eq_mul]
    linear_combination p * e1 + q * e2 - co z.2.2.1 0 * hpq
  suffices hloc : ∀ t₀ : ℝ, ∃ U ∈ 𝓝 t₀, ∃ g : ℝ → ℝ,
      ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ g U ∧ ∀ t ∈ U, g t ∈ Good t by
    obtain ⟨a, ha⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ) (n := (⊤ : ℕ∞)) hconv hloc
    exact ⟨a, a.contMDiff.contDiff, fun z hz h1 h2 => ha (z.1 2) z hz h1 h2 rfl⟩
  intro t₀
  by_cases ht₀ : |t₀| ≤ 2
  swap
  · refine ⟨{t | 2 < |t|}, (isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.1 ht₀),
      fun _ => 0, contMDiffOn_const, fun t ht z _ h1 _ h3 => ?_⟩
    exact absurd (h3 ▸ h1.2) (not_le.2 ht)
  obtain ⟨z, hz, hz1⟩ := hp j t₀ (abs_le.1 ht₀)
  have hl := abs_lt.1 (Canon.Skein.abs_lanePlace_lt n j)
  have hzC : z.1 ∈ bundleCylinder 2 := by
    rw [hz1]
    exact ⟨by simp; nlinarith, by simpa using ht₀⟩
  obtain ⟨_, -, -, -, ⟨v, hv, hτ⟩, hneg⟩ := hs z hz hzC
  obtain ⟨p, d, N, s₀, hpN, hp0, ⟨k, hk, hpd⟩, hmem⟩ :=
    exists_local_curve hz fun w hw ⟨q, hq⟩ => hc w hw q (hq.symm ▸ hzC)
  obtain ⟨hps, hNs⟩ := hpN.self_of_nhds
  have hc' : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : Space => x i := fun i =>
    contDiff_piLp_apply (p := 2)
  have hρs : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ ∞ (fun s => p s 2) s :=
    hpN.mono fun s h => (hc' 2).contDiffAt.comp s h.1
  have hpd' : deriv p s₀ = ((k * v) • EuclideanSpace.single 2 1 : Space) := by
    exact hpd.trans ((congrArg (fun w : Space => k • w) hτ).trans (smul_smul _ _ _))
  have hρd : HasDerivAt (fun s => p s 2) (k * v) s₀ := by
    have h := ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt s₀
      (hps.differentiableAt (by simp)).hasDerivAt
    rw [hpd'] at h
    simpa [Function.comp_def] using h
  obtain ⟨σ, hσ0, hσ⟩ := exists_smooth_rightInverse hρs hρd (mul_ne_zero hk hv)
  have h00 : p s₀ 2 = t₀ := by simp [hp0, hz1]
  rw [h00] at hσ0 hσ
  have hσs : ContDiffAt ℝ ∞ σ t₀ := hσ.self_of_nhds.2
  have hright : ∀ᶠ t in 𝓝 t₀, p (σ t) 2 = t := hσ.mono fun t h => h.1
  have hsmooth : ∀ᶠ t in 𝓝 t₀, ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun t => N (σ t) i) t := by
    filter_upwards [hσ, hσs.continuousAt.eventually (hσ0.symm ▸ hpN)] with t ht hN i
    exact (hc' i).contDiffAt.comp t (hN.2.comp t ht.2)
  have hN := hsmooth.self_of_nhds
  have hN0 : N s₀ 1 < 0 := by
    have hmem' := hmem.self_of_nhds
    obtain ⟨_, -, -, -, -, h⟩ := hs _ hmem' (show p s₀ ∈ _ from hp0 ▸ hzC)
    exact h
  have hN1 : ContinuousAt (fun t => N (σ t) 1) t₀ := (hN 1).continuousAt
  set g : ℝ → ℝ := fun t => -(N (σ t) 0) / N (σ t) 1
  have hpσ : ContinuousAt (fun t => p (σ t)) t₀ :=
    (hσ0.symm ▸ hps.continuousAt : ContinuousAt p (σ t₀)).comp hσs.continuousAt
  have hinside : ∀ᶠ t in 𝓝 t₀, p (σ t) 0 ^ 2 + p (σ t) 1 ^ 2 < 2 ^ 2 := by
    refine ((((hc' 0).continuous.pow 2).add ((hc' 1).continuous.pow 2)).continuousAt.comp
      hpσ).eventually (gt_mem_nhds ?_)
    simp [hσ0, hp0, hz1]
    nlinarith
  have hnear : ∀ᶠ t in 𝓝 t₀, |p (σ t) 0 - lanePlace n j| < 1 / (n + 1) := by
    refine (((hc' 0).continuous.sub continuous_const).abs.continuousAt.comp hpσ).eventually
      (gt_mem_nhds ?_)
    simp [hσ0, hp0, hz1]
    positivity
  have hmemσ : ∀ᶠ t in 𝓝 t₀, (⟨p (σ t), d (σ t), N (σ t), z.2.2.2⟩ :
      Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands :=
    hσs.continuousAt.eventually (hσ0.symm ▸ hmem)
  have hall := (((hright.and hinside).and hnear).and hmemσ).and
    (hN1.eventually (gt_mem_nhds (show N (σ t₀) 1 < 0 by rw [hσ0]; exact hN0)))
  refine ⟨_, Filter.inter_mem hall hsmooth, g, fun t ht => ?_, ?_⟩
  · exact (((ht.2 0).neg.div (ht.2 1) ht.1.2.ne).contMDiffAt).contMDiffWithinAt
  rintro t ⟨⟨⟨⟨⟨e2, ein⟩, enear⟩, emem⟩, eneg⟩, -⟩ z' hz' hC' h0' h2'
  have hCσ : p (σ t) ∈ bundleCylinder 2 :=
    ⟨ein.le, by rw [e2, ← h2']; exact hC'.2⟩
  obtain ⟨i, hi0, hi1, -, ⟨u, -, hu⟩, -⟩ := hs _ emem hCσ
  obtain rfl : i = j := by
    by_contra hne
    have hij : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
      have h : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by
        have := Fin.val_ne_of_ne hne
        omega
      have h' := Int.one_le_abs h
      exact_mod_cast h'
    rw [show p (σ t) 0 = lanePlace n i from hi0] at enear
    simp only [lanePlace] at enear
    rw [add_sub_add_left_eq_sub, ← sub_div, add_sub_add_right_eq_sub, abs_div,
      abs_of_pos (show (0 : ℝ) < n + 1 by positivity), div_lt_div_iff_of_pos_right (by positivity)]
      at enear
    linarith
  obtain ⟨i', -, hi1', -, ⟨u', -, hu'⟩, -⟩ := hs _ hz' hC'
  have hpt : z'.1 = p (σ t) := by
    ext m
    fin_cases m
    · exact h0'.trans hi0.symm
    · exact hi1'.trans hi1.symm
    · exact h2'.trans e2.symm
  obtain ⟨-, -, b, hb, c, hbc⟩ := exists_normal_eq emem hz' hpt
  have hbc' : (z'.2.2.1 : Space) = (b • N (σ t) + (c * u) • EuclideanSpace.single 2 1 : Space) :=
    hbc.trans (congrArg (fun w : Space => (b • N (σ t) + w : Space))
      ((congrArg (fun w : Space => c • w) hu).trans (smul_smul c u _)))
  have e : ∀ i : Fin 3, i ≠ 2 → co z'.2.2.1 i = b * N (σ t) i := fun i hi => by
    rw [show co z'.2.2.1 = _ from congrArg co hbc']
    simp [hi]
  rw [e 0 (by decide), e 1 (by decide)]
  simp only [g]
  field_simp [eneg.ne]
  ring

/-- **The straight image.** An isotopy off the wall moves the graph so that in the cylinder it
consists of vertical segments framed along the negative second axis. -/
theorem exists_straight_image {R : InManifold C o₃} (hR : Disjoint R.support twistWall) :
    ∃ (h : Space → Space) (s : List (TangleEnd C)), IsIsotopicToIdIn (𝓡 3) twistWallᶜ h ∧
      ∀ T : InManifold C o₃, InManifold.IsImage h R T →
        (∀ w ∈ T.coupons, ∀ q, w.1 q ∉ bundleCylinder 2) ∧
        (∀ z ∈ T.strands, z.1 ∈ bundleCylinder 2 → ∃ j : Fin s.length,
          z.1 0 = lanePlace s.length j ∧ z.1 1 = 0 ∧ z.2.2.2 = (s.get j).1 ∧
          (∃ v : ℝ, 0 < v ∧ (z.2.1 : Space) =
            (bif (s.get j).2 then v else -v) • EuclideanSpace.single 2 1) ∧
          co z.2.2.1 0 = 0 ∧ co z.2.2.1 1 < 0) ∧
        ∀ j : Fin s.length, ∀ t ∈ Icc (-2 : ℝ) 2, ∃ z ∈ T.strands,
          z.1 = !₂[lanePlace s.length j, 0, t] ∧
            (z.2.2.1 : Space) = -EuclideanSpace.single 1 1 := by
  obtain ⟨h₁, s, hh₁, hs₁⟩ := exists_segment_image hR
  obtain ⟨T₁, hT₁, -⟩ := exists_isImage hh₁ R
  obtain ⟨hc, hst, hex⟩ := hs₁ T₁ hT₁
  choose a ha hslope using exists_laneSlope (col := fun j => (s.get j).1) hc (fun z hz hzC => by
    obtain ⟨j, h0, h1, hcol, ⟨v, hv, hτ⟩, hneg⟩ := hst z hz hzC
    refine ⟨j, h0, h1, hcol, ⟨_, ?_, hτ⟩, hneg⟩
    cases (s.get j).2 <;> simp [hv.ne']) hex
  set δ : ℝ := 1 / (2 * (s.length + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  let θ : ℝ → ℝ := fun u => (⟨δ / 2, δ, by positivity, by linarith⟩ : ContDiffBump (0 : ℝ)) u
  let χ : ℝ → ℝ := fun u => (⟨2, 3, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) u
  let F : ℝ × ℝ → ℝ := fun p => ∑ i : Fin s.length, θ (p.1 - lanePlace s.length i) * χ p.2 * a i p.2
  have hθ : ∀ u, δ ≤ |u| → θ u = 0 := fun u hu =>
    ContDiffBump.zero_of_le_dist _ (by simpa [Real.dist_eq] using hu)
  have hF : ContDiff ℝ ∞ F := ContDiff.sum fun i _ =>
    (((ContDiffBump.contDiff _).comp (contDiff_fst.sub contDiff_const)).mul
      ((ContDiffBump.contDiff _).comp contDiff_snd)).mul ((ha i).comp contDiff_snd)
  have hsupp : ∀ p : ℝ × ℝ, F p ≠ 0 → |p.1| ≤ 3 / 4 ∧ |p.2| ≤ 3 := by
    intro p hp
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    simp only [ne_eq, mul_eq_zero, not_or] at hi
    have h1 : |p.1 - lanePlace s.length i| < δ := not_le.1 fun h => hi.1.1 (hθ _ h)
    refine ⟨?_, le_of_lt (not_le.1 fun h => hi.1.2
      (ContDiffBump.zero_of_le_dist _ (by simpa [Real.dist_eq] using h)))⟩
    have hle : δ ≤ 1 / 4 := by
      rw [hδ]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (1 : ℝ) ≤ s.length := by exact_mod_cast Fin.pos i
      linarith
    have hl := abs_lt.1 (Canon.Skein.abs_lanePlace_lt s.length i)
    rw [abs_le]
    constructor <;> linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2]
  have hFlane : ∀ j t, |t| ≤ 2 → F (lanePlace s.length j, t) = a j t := by
    intro j t ht
    show ∑ i : Fin s.length, θ (lanePlace s.length j - lanePlace s.length i) * χ t * a i t = _
    rw [Finset.sum_eq_single j]
    · have e1 : θ 0 = 1 := ContDiffBump.one_of_mem_closedBall _ (by simp; positivity)
      have e2 : χ t = 1 := ContDiffBump.one_of_mem_closedBall _ (by simpa using ht)
      simp [e1, e2]
    · intro i _ hij
      rw [hθ _ ?_, zero_mul, zero_mul]
      have h1 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| := by
        have h : ((j : ℕ) : ℤ) - (i : ℕ) ≠ 0 := by
          have := Fin.val_ne_of_ne hij
          omega
        exact_mod_cast Int.one_le_abs h
      simp only [lanePlace]
      rw [add_sub_add_left_eq_sub, ← sub_div, add_sub_add_right_eq_sub, abs_div,
        abs_of_pos (show (0 : ℝ) < s.length + 1 by positivity), hδ,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨S, hS, hSx, hSin, hSplane⟩ := exists_planeShear hF hsupp
  refine ⟨S ∘ h₁, s, hS.comp hh₁, fun T hT => ?_⟩
  have hST := isImage_of_comp hT₁ hT (fun x _ => hh₁.contMDiff.mdifferentiable (by simp) x)
    fun x _ => hS.contMDiff.mdifferentiable (by simp) _
  have hback : ∀ x, S x ∈ bundleCylinder 2 → x ∈ bundleCylinder 2 := fun x hx => by
    by_cases hfix : S x = x
    · rwa [hfix] at hx
    · obtain ⟨c, hcx⟩ := hSx x
      exact ⟨by linarith [hSin x hfix], by simpa [hcx] using hx.2⟩
  have hexact : ∀ z ∈ T.strands, z.1 ∈ bundleCylinder 2 → ∃ j : Fin s.length,
      z.1 0 = lanePlace s.length j ∧ z.1 1 = 0 ∧ z.2.2.2 = (s.get j).1 ∧
      (∃ v : ℝ, 0 < v ∧ (z.2.1 : Space) =
        (bif (s.get j).2 then v else -v) • EuclideanSpace.single 2 1) ∧
      co z.2.2.1 0 = 0 ∧ co z.2.2.1 1 < 0 := by
    rw [hST.1]
    rintro _ ⟨z, hz, rfl⟩ hzC
    obtain ⟨j, h0, h1, hcol, ⟨v, hv, hτ⟩, hneg⟩ := hst z hz (hback _ hzC)
    obtain ⟨hfix, hd⟩ := hSplane z.1 h1
    refine ⟨j, ?_, ?_, hcol, ⟨v, hv, ?_⟩, ?_, ?_⟩
    · show S z.1 0 = _
      rw [hfix, h0]
    · show S z.1 1 = _
      rw [hfix, h1]
    · show (mfderiv (𝓡 3) (𝓡 3) S z.1 z.2.1 : Space) = _
      refine (mfderiv_space_apply S z.1 z.2.1).trans ?_
      show fderiv ℝ S z.1 z.2.1 = ((bif (s.get j).2 then v else -v) • EuclideanSpace.single 2 1 : Space)
      refine (hd z.2.1).trans ?_
      rw [show (z.2.1 : Space) = ((bif (s.get j).2 then v else -v) • EuclideanSpace.single 2 1 : Space) from hτ]
      simp
    · show co (mfderiv (𝓡 3) (𝓡 3) S z.1 z.2.2.1) 0 = _
      rw [show co (mfderiv (𝓡 3) (𝓡 3) S z.1 z.2.2.1) = _ from
        congrArg co ((mfderiv_space_apply S z.1 z.2.2.1).trans (hd z.2.2.1)), show F (z.1 0, z.1 2) = a j (z.1 2) by
        rw [h0]; exact hFlane j _ (hback _ hzC).2]
      refine (coord_add_smul_single z.2.2.1 _ 0).trans ?_
      rw [if_pos rfl, mul_comm]
      exact hslope j z hz (hback _ hzC) h0
    · show co (mfderiv (𝓡 3) (𝓡 3) S z.1 z.2.2.1) 1 < 0
      rw [show co (mfderiv (𝓡 3) (𝓡 3) S z.1 z.2.2.1) = _ from
        congrArg co ((mfderiv_space_apply S z.1 z.2.2.1).trans (hd z.2.2.1))]
      refine ((coord_add_smul_single z.2.2.1 _ 1).trans ?_).trans_lt hneg
      rw [if_neg (by decide), add_zero]
  refine ⟨fun w hw q hq => ?_, hexact, fun j t ht => ?_⟩
  · rw [hST.2] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    exact hc w₀ hw₀ q (hback _ hq)
  · obtain ⟨z, hz, hz1⟩ := hex j t ht
    have hzT := hST.1 ▸ mem_image_of_mem
      (fun z : Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C =>
        (⟨S z.1, mfderiv (𝓡 3) (𝓡 3) S z.1 z.2.1, mfderiv (𝓡 3) (𝓡 3) S z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C)) hz
    have hS0 : S z.1 = z.1 := (hSplane z.1 (by simp [hz1])).1
    have hzC : S z.1 ∈ bundleCylinder 2 := by
      have hl := abs_lt.1 (Canon.Skein.abs_lanePlace_lt s.length j)
      rw [hS0, hz1]
      exact ⟨by simp; nlinarith, by simpa using abs_le.2 ht⟩
    obtain ⟨i, -, -, -, ⟨v, hv, hτ⟩, hn0, hn1⟩ := hexact _ hzT hzC
    set τ : Space := mfderiv (𝓡 3) (𝓡 3) S z.1 z.2.1
    set N : Space := mfderiv (𝓡 3) (𝓡 3) S z.1 z.2.2.1
    set u : ℝ := bif (s.get i).2 then v else -v
    have hu : u ≠ 0 := by
      show (bif (s.get i).2 then v else -v) ≠ 0
      cases (s.get i).2 <;> simp [hv.ne']
    have hb : 0 < -1 / N 1 := div_pos_of_neg_of_neg (by norm_num) hn1
    refine ⟨_, smul_add_mem hzT hb (-(-1 / N 1 * N 2) / u), hS0.trans hz1, ?_⟩
    show (-1 / N 1) • N + (-(-1 / N 1 * N 2) / u) • τ = _
    rw [show τ = u • EuclideanSpace.single 2 1 from hτ, smul_smul, div_mul_cancel₀ _ hu]
    ext m
    fin_cases m
    · simp [show N 0 = 0 from hn0]
    · simp [div_mul_cancel₀ _ hn1.ne]
    · simp

end Export

end
