/-
From the coordinates of a node to those of the root, with the heights compressed into the column,
towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.BoxCrossing
import Canon.Bridge.Proofs.Clasper.RootedSlab.CapSlide
import Canon.Bridge.Proofs.Clasper.RootedSlab.NodeExchange
import Canon.Lemmas.Manifold.InverseDiffeomorph

/-!
# The frame of a node

The coordinates of a node go to those of the root by the flip of an untwisted edge, a squeeze of
the plane and a compression of the heights.  This map carries surgeries near the contents of the
node into the column and pictures in the coordinates of the node to pictures at the root.  Lines
that avoid the two ends of the edge are moved by the surgery of the edge as by an isotopy.

## Main definitions and results

* `Clasper.RootedSlab.exists_heightCompression`: the compression.
* `Clasper.RootedSlab.nodeFrame`: the map.
* `Clasper.RootedSlab.exists_frameChart`: a chart of the root read at the node.
* `Clasper.RootedSlab.exists_edgeStraight`: the surgery of the edge on such lines.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace Clasper.RootedSlab

open TreeSurgery

/-- A diffeomorphism of the line which rests up to `b` in absolute value and brings the values up
to `D` below `95/100`. -/
theorem exists_heightCompression {b D : ℝ} (hb : 0 ≤ b) (hb' : b < 95 / 100) (hD : 1 ≤ D) :
    ∃ η : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ, (∀ h, 0 < deriv η h) ∧ (∀ h, |h| ≤ b → η h = h) ∧
      ∀ h, |h| ≤ D → |η h| < 95 / 100 := by
  obtain ⟨m, hbm, hm⟩ := exists_between hb'
  obtain ⟨f, hf, hfd, hfix, hfm⟩ := Canon.exists_increasing_squeeze (l := b) (l' := m) (m := m)
    (r' := D) (r := D + 1) (δ := 95 / 100 - m) hbm le_rfl (by linarith) (by linarith) (by linarith)
  have hmono := strictMono_of_deriv_pos hfd
  have hlow : ∀ t, t ≤ b → f t = t := fun t ht => hfix t fun h => absurd h.1 (not_lt.2 ht)
  have hbd : ∀ t, t ≤ D → f t < 95 / 100 := fun t ht => by
    have h1 := abs_lt.1 (hfm D ⟨by linarith, le_rfl⟩)
    linarith [hmono.monotone ht]
  set g : ℝ → ℝ := fun t => f (-f (-t)) with hg
  have hd : ∀ t, HasDerivAt g (deriv f (-f (-t)) * deriv f (-t)) t := fun t => by
    have h1 : HasDerivAt (fun t => -f (-t)) (deriv f (-t)) t := by
      simpa [Function.comp_def] using
        ((hf.differentiable (by simp) (-t)).hasDerivAt.comp t (hasDerivAt_id' t).fun_neg).fun_neg
    exact (hf.differentiable (by simp) _).hasDerivAt.comp t h1
  have hpos : ∀ t, 0 < deriv g t := fun t => by
    rw [(hd t).deriv]
    exact mul_pos (hfd _) (hfd _)
  have hgs : ContDiff ℝ ∞ g := hf.comp (hf.comp contDiff_neg).neg
  have hfs : Surjective f := by
    refine hf.continuous.surjective ?_ ?_
    · exact Filter.tendsto_id.congr'
        ((Filter.eventually_ge_atTop (D + 1)).mono fun t ht =>
          (hfix t fun h => absurd h.2 (not_lt.2 ht)).symm)
    · exact Filter.tendsto_id.congr'
        ((Filter.eventually_le_atBot b).mono fun t ht => (hlow t ht).symm)
  have hbij : Bijective g := by
    refine ⟨(strictMono_of_deriv_pos hpos).injective, fun y => ?_⟩
    obtain ⟨u, rfl⟩ := hfs y
    obtain ⟨v, hv⟩ := hfs (-u)
    exact ⟨-v, by simp [hg, hv]⟩
  obtain ⟨η, hη⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (E := ℝ) (F := ℝ) (n := ∞)
    (f := g) (by simp) hgs.contMDiff hbij fun t => by
      rw [mfderiv_eq_fderiv]
      show Bijective fun x : ℝ => fderiv ℝ g t x
      have e : (fun x : ℝ => fderiv ℝ g t x) = fun x => x * deriv g t := funext fun x => by
        rw [(hd t).deriv, (hd t).hasFDerivAt.fderiv]
        simp
      rw [e]
      exact mulRight_bijective₀ _ (hpos t).ne'
  refine ⟨η, fun t => by rw [hη]; exact hpos t, fun t ht => ?_, fun t ht => ?_⟩ <;>
    obtain ⟨h1, h2⟩ := abs_le.1 ht <;> rw [hη]
  · simp only [hg, hlow (-t) (by linarith), neg_neg, hlow t h2]
  · refine abs_lt.2 ⟨?_, ?_⟩
    · by_contra hc
      have h3 : -f (-t) ≤ b := by
        by_contra h4
        have := hmono (not_le.1 h4)
        rw [hlow b le_rfl] at this
        simp only [hg] at hc
        linarith
      simp only [hg, hlow _ h3] at hc
      linarith [hbd (-t) (by linarith)]
    · refine hbd _ ?_
      by_cases h5 : -t ≤ b
      · rw [hlow _ h5]
        linarith
      · have := hmono (not_le.1 h5)
        rw [hlow b le_rfl] at this
        linarith

/-- The flip of the plane along an untwisted edge. -/
def edgeReflection : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun z := 26 / 5 - z
  invFun z := 26 / 5 - z
  left_inv _ := sub_sub_cancel _ _
  right_inv _ := sub_sub_cancel _ _
  contMDiff_toFun := (contDiff_const.sub contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.sub contDiff_id).contMDiff

/-- The map from the coordinates of a node into those of the root. -/
def nodeFrame (η : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (σ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
    (p : ℝ × ℂ) : ℝ × ℂ :=
  (η p.1, σ (26 / 5 - p.2))

variable {η : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ} {σ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}

/-- The frame is smooth with positive Jacobian. -/
theorem smoothPosAt_nodeFrame (hη : ∀ h, 0 < deriv η h) (hσ : ∀ z, 0 < (fderiv ℝ σ z).det)
    (p : ℝ × ℂ) : SmoothPosAt (nodeFrame η σ) p := by
  have e : Prod.map η σ ∘ stdFlip false = nodeFrame η σ :=
    funext fun q => by simp [nodeFrame, stdFlip_false_apply]
  exact e ▸ (smoothPosAt_productMap η.contMDiff.contDiff (hη _) σ.contMDiff.contDiff
    (hσ _)).comp (smoothPosAt_stdFlip p)

/-- The frame is a bijection. -/
theorem bijective_nodeFrame : Bijective (nodeFrame η σ) :=
  bijective_iff_has_inverse.2 ⟨fun q => (η.symm q.1, 26 / 5 - σ.symm q.2),
    fun p => by simp [nodeFrame], fun q => by simp [nodeFrame]⟩

/-- The surgeries near the contents of a node and the disc at the far end go into the column. -/
theorem nodeFrame_mem_column {D : ℝ} (hηD : ∀ h, |h| ≤ D → |η h| < 95 / 100)
    (hσid : ∀ z : ℂ, z.re ≤ 306 / 100 → σ z = z) (hσband : MapsTo σ nodeContent band)
    {p : ℝ × ℂ} (hp : |p.1| ≤ D)
    (hp' : p.2 ∈ slotContent ∨ ‖(stdFlip false p).2 - 1‖ ≤ 206 / 100) :
    nodeFrame η σ p ∈ column := by
  refine ⟨hηD _ hp, ?_⟩
  rcases hp' with h | h
  · exact Or.inr (hσband (mem_nodeContent_iff.2 (by rwa [sub_sub_cancel])))
  · rw [stdFlip_false_apply] at h
    have hre := (Complex.re_le_norm _).trans h
    simp only [Complex.sub_re, Complex.one_re] at hre
    refine Or.inl ?_
    show ‖σ (26 / 5 - p.2) - 1‖ ≤ _
    rw [hσid _ (by simp only [Complex.sub_re]; linarith)]
    exact h.trans (by norm_num)

/-- The conjugate of a map by the frame. -/
theorem extend_nodeFrame_apply (f : ℝ × ℂ → ℝ × ℂ) (p : ℝ × ℂ) :
    extend (nodeFrame η σ) (nodeFrame η σ ∘ f) id (nodeFrame η σ p) = nodeFrame η σ (f p) :=
  bijective_nodeFrame.injective.extend_apply _ _ _

/-- **A chart of the root read at the node.**  Its slab covers the heights that the compression
brings into the column, and a picture at the root under the conjugate of a map is a picture of
that map. -/
theorem exists_frameChart (hη : ∀ h, 0 < deriv η h) (hσ : ∀ z, 0 < (fderiv ℝ σ z).det) {D : ℝ}
    (hD : 95 / 100 ≤ D) (hηD : ∀ h, |h| ≤ D → |η h| < 95 / 100) (Θ : ProductChart) :
    ∃ Θ' : ProductChart, (∀ x, nodeFrame η σ (Θ'.map x) = Θ.map x) ∧
      (∀ ζ, Θ'.plane ζ = 26 / 5 - σ.symm (Θ.plane ζ)) ∧
      Icc (-D) D ⊆ Θ'.height '' Ioo 0 1 ∧
      ∀ (f : ℝ × ℂ → ℝ × ℂ) (n : ℕ) (p : Fin n → ℂ) (X : Canon.SlabTangle n 0),
        IsPicture Θ (extend (nodeFrame η σ) (nodeFrame η σ ∘ f) id) p X →
          IsPicture Θ' f (fun i => 26 / 5 - σ.symm (p i)) X := by
  have hcov : ∀ r, |r| ≤ D → ∃ z ∈ Ioo (0 : ℝ) 1, (Θ.height.trans η.symm) z = r := fun r hr => by
    obtain ⟨z, hz, hzr⟩ := Θ.covers (η r) (hηD r hr).le
    exact ⟨z, hz, by simp [hzr]⟩
  have hpos : ∀ ζ z, 0 < deriv (Θ.height.trans η.symm) z * LinearMap.det
      (fderiv ℝ ((Θ.plane.trans σ.symm).trans edgeReflection) ζ : ℂ →ₗ[ℝ] ℂ) := by
    intro ζ z
    have hd := Θ.pos ζ z
    have e1 : deriv (Θ.height.trans η.symm) z = deriv η.symm (Θ.height z) * deriv Θ.height z :=
      ((η.symm.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt.comp z
        (Θ.height.contMDiff.contDiff.differentiable (by simp) z).hasDerivAt).deriv
    have e2 : (fderiv ℝ ((Θ.plane.trans σ.symm).trans edgeReflection) ζ).det =
        (fderiv ℝ σ.symm (Θ.plane ζ)).det * (fderiv ℝ Θ.plane ζ).det := by
      have h1 : HasFDerivAt (fun x => (26 / 5 : ℂ) - σ.symm (Θ.plane x))
          (-((fderiv ℝ σ.symm (Θ.plane ζ)).comp (fderiv ℝ Θ.plane ζ))) ζ :=
        ((σ.symm.contMDiff.contDiff.differentiable (by simp) _).hasFDerivAt.comp ζ
          (Θ.plane.contMDiff.contDiff.differentiable (by simp) ζ).hasFDerivAt).const_sub _
      rw [show ⇑((Θ.plane.trans σ.symm).trans edgeReflection) =
        fun x => (26 / 5 : ℂ) - σ.symm (Θ.plane x) from rfl, h1.fderiv]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_neg,
        ContinuousLinearMap.toLinearMap_comp]
      rw [← neg_one_smul ℝ ((fderiv ℝ σ.symm (Θ.plane ζ)).toLinearMap ∘ₗ _), LinearMap.det_smul,
        Complex.finrank_real_complex, LinearMap.det_comp]
      norm_num
    show 0 < _ * (fderiv ℝ ((Θ.plane.trans σ.symm).trans edgeReflection) ζ).det
    rw [e1, e2]
    have h1 : 0 < deriv η.symm (Θ.height z) := by
      have h := (η.symm.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt.comp
        (η.symm (Θ.height z))
        (η.contMDiff.contDiff.differentiable (by simp) (η.symm (Θ.height z))).hasDerivAt
      rw [show (η.symm ∘ η) = id from funext η.symm_apply_apply] at h
      have := h.unique (hasDerivAt_id _)
      rw [η.apply_symm_apply] at this
      nlinarith [hη (η.symm (Θ.height z))]
    have h2 : 0 < (fderiv ℝ σ.symm (Θ.plane ζ)).det := by
      have := det_fderiv_symm_mul σ (σ.symm (Θ.plane ζ))
      rw [σ.apply_symm_apply] at this
      nlinarith [hσ (σ.symm (Θ.plane ζ))]
    have h12 := mul_pos h1 h2
    simp only [ContinuousLinearMap.det] at hd h12 ⊢
    nlinarith [mul_pos h12 hd]
  let Θ' : ProductChart := ⟨Θ.height.trans η.symm, (Θ.plane.trans σ.symm).trans edgeReflection,
    hpos, fun r hr => hcov r (hr.trans hD)⟩
  have hmap : ∀ x, nodeFrame η σ (Θ'.map x) = Θ.map x := fun x => by
    simp only [nodeFrame, ProductChart.map]
    show (η (η.symm _), σ (26 / 5 - (26 / 5 - σ.symm _))) = _
    simp
  refine ⟨Θ', hmap, fun ζ => rfl, fun r hr => hcov r (abs_le.2 hr), fun f n p X hX =>
    ⟨fun i => ?_, fun i => (bijective_nodeFrame (η := η) (σ := σ)).injective.image_injective ?_⟩⟩
  · show 26 / 5 - σ.symm (Θ.plane _) = _
    rw [hX.1 i]
  · have h := hX.2 i
    simp only [image_image] at h ⊢
    simp only [hmap]
    rw [h]
    refine image_congr fun x _ => ?_
    rw [← hmap, extend_nodeFrame_apply]

/-- Lines outside both ends of the edge miss the cores at its ends and the support of the
realisation of its surgery which is thin at the far end. -/
theorem notMem_flip_edgeSupport {u : ℂ} (h1 : 206 / 100 < ‖u - 1‖)
    (h2 : ‖21 / 5 - u‖ < 1947 / 1000 ∨ 206 / 100 < ‖21 / 5 - u‖) (h : ℝ) :
    (h, u) ∉ stdFlip false '' edgeSupport := by
  rw [mem_flip_image]
  rintro (hm | hm)
  · obtain ⟨-, b2, b3⟩ := tubeRegion_bounds hm
    rw [stdFlip_false_apply, show (26 / 5 - u - 1 : ℂ) = 21 / 5 - u by ring] at b2 b3
    rcases h2 with h2 | h2 <;> linarith
  · rw [mem_flip_image, stdFlip_false_involutive] at hm
    linarith [hm.2]

/-- **The surgery of the edge on lines away from its ends.**  A tangle which is, at the root, the
picture of such lines under the squeezed surgery of the edge exists, and it is isotopic to the
straight one. -/
theorem exists_edgeStraight (hη : ∀ h, 0 < deriv η h) (hσ : ∀ z, 0 < (fderiv ℝ σ z).det)
    (hσid : ∀ z : ℂ, z.re ≤ 306 / 100 → σ z = z) (hσband : MapsTo σ nodeContent band) {D : ℝ}
    (hD : 1 ≤ D) (hηD : ∀ h, |h| ≤ D → |η h| < 95 / 100) (Θ : ProductChart) {n : ℕ}
    {p : Fin n → ℂ} (hp : ∀ i : Fin n, Θ.plane ⟨(i : ℝ) + 1, 0⟩ = p i)
    (hfar : ∀ i, 206 / 100 < ‖26 / 5 - σ.symm (p i) - 1‖ ∧
      (‖21 / 5 - (26 / 5 - σ.symm (p i))‖ < 1947 / 1000 ∨
        206 / 100 < ‖21 / 5 - (26 / 5 - σ.symm (p i))‖)) :
    ∃ Y : Canon.SlabTangle n 0,
      IsPicture Θ (extend (nodeFrame η σ) (nodeFrame η σ ∘ claspSurgery) id) p Y ∧
        Y.IsIsotopic (Canon.SlabTangle.straight n 0) := by
  have hor : stdOr.Preserves stdOr (nodeFrame η σ) := fun p =>
    (smoothPosAt_nodeFrame hη hσ p).preservesAt
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (nodeFrame η σ) :=
    (contDiff_iff_contDiffAt.2 fun p => (smoothPosAt_nodeFrame hη hσ p).1).contMDiff
  obtain ⟨ν', hflip⟩ := exists_isSupportedExchange_edge_flip
  have hf := isSupportedExchange_edge.map hsm bijective_nodeFrame.injective hor
  have hg := hflip.map hsm bijective_nodeFrame.injective hor
  have hbox : ∀ q, q ∈ edgeSupport → |q.1| ≤ D ∧
      (q.2 ∈ slotContent ∨ ‖(stdFlip false q).2 - 1‖ ≤ 206 / 100) := by
    rintro q (hq | hq)
    · obtain ⟨b1, -, b3⟩ := tubeRegion_bounds hq
      exact ⟨by linarith, Or.inl (Or.inl (mem_closedBall_iff_norm.2 (b3.trans (by norm_num))))⟩
    · rw [mem_flip_image] at hq
      have := hq.1
      rw [stdFlip_false_apply] at this
      exact ⟨by linarith, Or.inr hq.2⟩
  have hS : nodeFrame η σ '' edgeSupport ⊆ column := by
    rintro _ ⟨q, hq, rfl⟩
    exact nodeFrame_mem_column hηD hσid hσband (hbox q hq).1 (hbox q hq).2
  have hS' : nodeFrame η σ '' (stdFlip false '' edgeSupport) ⊆ column := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hbox q hq
    refine nodeFrame_mem_column hηD hσid hσband (p := stdFlip false q)
      (by rwa [stdFlip_false_apply]) ?_
    rw [stdFlip_false_involutive]
    rcases hq with hq | hq
    · exact Or.inr ((tubeRegion_bounds hq).2.2.trans (by norm_num))
    · rw [mem_flip_image] at hq
      exact Or.inl (Or.inl (mem_closedBall_iff_norm.2 (hq.2.trans (by norm_num))))
  have hq : ∀ i r, (r, p i) = nodeFrame η σ (η.symm r, 26 / 5 - σ.symm (p i)) :=
    fun i r => by simp [nodeFrame]
  have hout : ∀ i r, (η.symm r, 26 / 5 - σ.symm (p i)) ∉ stdFlip false '' edgeSupport :=
    fun i r => notMem_flip_edgeSupport (hfar i).1 (hfar i).2 _
  have hline : ∀ i r,
      (r, p i) ∉ GraphClasper.tubeCores (fun x => nodeFrame η σ ∘ edgeTubes x) := by
    intro i r hc
    refine hout i r ((bijective_nodeFrame (η := η) (σ := σ)).injective.mem_set_image.1 ?_)
    rw [← hq]
    exact hg.cores_subset hc
  obtain ⟨Y, hY⟩ := exists_isPicture Θ hf hS hp hline
  refine ⟨Y, hY, ?_⟩
  -- compare with the realisation which is thin at the far end
  set L := Θ.map '' (Canon.SlabTangle.straight n 0).image with hL
  have hLline : ∀ x ∈ L, ∃ i r, x = (r, p i) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hy
    exact ⟨i, Θ.height t, by simp [ProductChart.map, hp]⟩
  have hfix : ∀ x ∈ L, extend (nodeFrame η σ)
      (nodeFrame η σ ∘ stdFlip false ∘ claspSurgery ∘ stdFlip false) id x = x := by
    intro x hx
    obtain ⟨i, r, rfl⟩ := hLline x hx
    rw [hq, extend_nodeFrame_apply, hflip.apply_of_notMem _ (hout i r)]
  obtain ⟨R, hR⟩ := (isCompact_map_image Θ Y).isBounded.exists_norm_le
  set c : ℝ × ℂ := (0, ((|R| + 2 : ℝ) : ℂ)) with hc
  obtain ⟨φ, hφs, hφ⟩ := IsSupportedExchange.exists_isotopy_of_convex hf hg
    (U := Ioo (-(95 / 100) : ℝ) (95 / 100) ×ˢ (univ : Set ℂ)) (isOpen_Ioo.prod isOpen_univ)
    ((convex_Ioo _ _).prod convex_univ) (fun x hx => ⟨abs_lt.1 (hS hx).1, mem_univ _⟩)
    (fun x hx => ⟨abs_lt.1 (hS' hx).1, mem_univ _⟩) (L := L)
    (fun x hx => by obtain ⟨i, r, rfl⟩ := hLline x hx; exact hline i r)
    (c := c) ⟨⟨by norm_num [hc], by norm_num [hc]⟩, mem_univ _⟩
    (Metric.ball_mem_nhds c one_pos) (by
      intro x hx hm
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨z, hz, hze⟩ := (hY.2 i).superset (mem_image_of_mem _ (mem_image_of_mem _
        (mem_image_of_mem _ ht)))
      rw [← hze, Metric.mem_ball, dist_eq_norm] at hm
      have h1 := hR _ (mem_image_of_mem _ (mem_iUnion.2 ⟨i, hz⟩))
      have h2 := (norm_snd_le _).trans_lt hm
      have h3 := norm_le_norm_add_norm_sub' c.2 ((Θ.map z).2)
      have h4 := norm_snd_le (Θ.map z)
      rw [show (Θ.map z - c).2 = (Θ.map z).2 - c.2 from rfl, norm_sub_rev] at h2
      rw [show ‖c.2‖ = |R| + 2 by
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]] at h3
      linarith [le_abs_self R])
  refine (isIsotopic_of_isotopy (X := Canon.SlabTangle.straight n 0) (g := φ.toFun 1) Θ φ
    (hφs.trans ?_) (fun x _ => rfl) fun i => ?_).symm _ _
  · refine prod_mono (fun r hr => ?_) Subset.rfl
    obtain ⟨z, hz, hzr⟩ := Θ.covers r (abs_lt.2 hr).le
    exact ⟨z, hz, hzr⟩
  · rw [hY.2 i]
    refine ((image_comp (φ.toFun 1) _ _).symm.trans
      ((image_congr (g := id) fun x hx => ?_).trans (image_id _))).symm
    have hxL : x ∈ L := image_mono (subset_iUnion
      (fun i => (Canon.SlabTangle.straight n 0).toFun i '' Icc 0 1) i) hx
    rw [id, comp_apply, hφ x hxL, hfix x hxL]

end Clasper.RootedSlab

end
