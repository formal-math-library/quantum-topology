/-
Cutting along an essential disc lowers the weight of the boundary.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.CutAlong
import Canon.Manifold3.EssentialDisc
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCap
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition

/-!
# The weight of the boundary falls along an essential disc

When a compact 3-manifold is cut along a properly embedded disc, the boundary is cut along the rim
and capped by the two copies of the disc.  Off the rim the two boundaries correspond by pushing
the open band onto the two ends, radially, so that the rim runs into the two centres.  If the rim
bounds no disc in the boundary, the weight of the boundary surface falls.

## Main results

* `LowDimensionalTopology.Tower.boundary_cutAlong`: the boundary of the cut manifold.
* `LowDimensionalTopology.Tower.surfaceWeight_boundary_lt_of_cut`

This file contains auxiliary lemmas only.
-/

open Set Function Filter Topology Metric TopManifold

noncomputable section

namespace LowDimensionalTopology.Tower

variable {Z : Type} [TopologicalSpace Z]

/-- **The boundary of a manifold cut along a collared set** is the two ends of the band and the
boundary of the manifold off the band. -/
theorem boundary_cutAlong [T2Space Z] {W : Type*} [TopologicalSpace W] [CompactSpace W]
    (hZ : IsTopologicalManifold 3 Z) {C : W × ℝ → Z} (hC : IsOpenEmbedding C) {X : Set Z}
    (hX : X = (C '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) (hXm : IsTopologicalManifold 3 X) (x : X) :
    x ∈ boundary 3 X ↔ (x : Z) ∈ boundary 3 Z ∨ ∃ p : W × ℝ, |p.2| = 1 ∧ C p = x := by
  have hclosed : IsClosed (C '' {p | |p.2| ≤ 1}) := by
    have h : {p : W × ℝ | |p.2| ≤ 1} = univ ×ˢ Icc (-1) 1 := by
      ext p
      simp [abs_le]
    rw [h]
    exact ((isCompact_univ.prod isCompact_Icc).image hC.continuous).isClosed
  by_cases hx : ∃ p : W × ℝ, |p.2| = 1 ∧ C p = x
  · refine iff_of_true ?_ (Or.inr hx)
    obtain ⟨⟨w, σ⟩, hσ, hp⟩ := hx
    rw [hXm.boundary_eq_other]
    rintro ⟨e, he⟩
    have hf : ContinuousOn (fun v => (e.symm v : Z)) e.target :=
      continuous_subtype_val.comp_continuousOn e.continuousOn_symm
    have hopen := (Canon.isOpen_image_and_subset_manifoldInterior hZ.toOther e.open_target hf
      (Subtype.val_injective.comp_injOn e.symm.injOn)).1
    have hσ' : C (w, σ) ∈ (fun v => (e.symm v : Z)) '' e.target :=
      ⟨e x, e.map_source he, by show (e.symm (e x) : Z) = _; rw [e.left_inv he]; exact hp.symm⟩
    have hcur : Tendsto (fun δ : ℝ => C (w, σ * (1 - δ))) (𝓝[>] 0) (𝓝 (C (w, σ))) :=
      ((hC.continuous.comp (by fun_prop : Continuous fun δ : ℝ => (w, σ * (1 - δ)))).tendsto' 0
        (C (w, σ)) (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, ⟨v, -, hv⟩, hδ⟩ := ((hcur.eventually (hopen.mem_nhds hσ')).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
    refine (hX.subset (e.symm v).2) ⟨(w, σ * (1 - δ)), ?_, hv.symm⟩
    refine abs_lt.1 ?_
    rw [abs_mul, show |σ| = 1 from hσ, one_mul, abs_lt]
    constructor <;> linarith [hδ.1, hδ.2]
  · have hxO : (x : Z) ∉ C '' {p | |p.2| ≤ 1} := fun ⟨p, hp, hpx⟩ => by
      rcases (show |p.2| ≤ 1 from hp).lt_or_eq with h | h
      · exact hX.subset x.2 ⟨p, abs_lt.1 h, hpx⟩
      · exact hx ⟨p, h, hpx⟩
    set O : Set Z := (C '' {p | |p.2| ≤ 1})ᶜ
    have hO : IsOpen O := hclosed.isOpen_compl
    have hOX : O ⊆ X := fun y hy => hX.superset fun ⟨p, hp, hpy⟩ =>
      hy ⟨p, (abs_lt.2 hp).le, hpy⟩
    let i : O → X := inclusion hOX
    have hi : IsOpenEmbedding i :=
      ⟨IsEmbedding.inclusion hOX, by
        rw [range_inclusion]
        exact hO.preimage continuous_subtype_val⟩
    rw [show x = i ⟨x, hxO⟩ from rfl, mem_boundary_iff_of_isOpenEmbedding hi,
      boundary_subtype_of_isOpen hO]
    exact ⟨Or.inl, fun h => h.resolve_right hx⟩

/-- **Cutting along an essential disc lowers the weight of the boundary.** -/
theorem surfaceWeight_boundary_lt_of_cut [CompactSpace Z] {D X : Set Z}
    (hZ : IsTopologicalManifold 3 Z) (hD : Manifold3.IsEssentialDisc D)
    (hcut : Manifold3.IsCutAlong D X) (hX : IsTopologicalManifold 3 X) :
    Canon.surfaceWeight (boundary 3 X) < Canon.surfaceWeight (boundary 3 Z) := by
  classical
  have := hZ.t2Space
  obtain ⟨⟨f, hf, hfD, hfb⟩, hess⟩ := hD
  obtain ⟨c, hc, hc0, hband, hXeq⟩ := hcut
  let d : closedBall (0 : ℂ) 1 ≃ₜ D := hf.toHomeomorph.trans (Homeomorph.setCongr hfD)
  let C : closedBall (0 : ℂ) 1 × ℝ → Z := fun p => c (d p.1, p.2)
  have hC : IsOpenEmbedding C :=
    hc.comp (d.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  have hCimage : ∀ s : Set ℝ, C '' {p | p.2 ∈ s} = c '' {p | p.2 ∈ s} := fun s => by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(d p.1, p.2), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(d.symm p.1, p.2), hp, by simp [C]⟩
  have hXC : X = (C '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by rw [hCimage]; exact hXeq
  have hclosed : IsClosed (C '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := hCimage _ ▸ hband
  have hC0 : ∀ z, C (z, 0) = f z := fun z => hc0 _
  -- the collar meets the boundary over the rim
  have hCb : ∀ z t, C (z, t) ∈ boundary 3 Z ↔ ‖(z : ℂ)‖ = 1 := fun z t => by
    let T : closedBall (0 : ℂ) 1 × ℝ ≃ₜ closedBall (0 : ℂ) 1 × ℝ :=
      (Homeomorph.refl _).prodCongr (Homeomorph.addRight t)
    have hT : ((z, t) ∈ boundary 3 (closedBall (0 : ℂ) 1 × ℝ)) ↔
        ((z, 0) ∈ boundary 3 (closedBall (0 : ℂ) 1 × ℝ)) := by
      simpa [T] using Set.ext_iff.1 (preimage_boundary (n := 3) T) (z, 0)
    rw [mem_boundary_iff_of_isOpenEmbedding hC, hT, ← mem_boundary_iff_of_isOpenEmbedding hC, hC0]
    exact Set.ext_iff.1 hfb z
  have hbdX := boundary_cutAlong hZ hC hXC hX
  have hXclosed : IsClosed X := by
    rw [hXC]
    exact (hC.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  have : CompactSpace X := isCompact_iff_compactSpace.1 hXclosed.isCompact
  have hBZ : boundary 3 Z = Canon.manifoldBoundary 3 Z := hZ.boundary_eq_other
  have hBX : boundary 3 X = Canon.manifoldBoundary 3 X := hX.boundary_eq_other
  have hSZ : Canon.IsClosedTopologicalManifold 2 (Canon.manifoldBoundary 3 Z) :=
    hZ.toOther.isClosedTopologicalManifold_boundary (m := 1)
  have hSX : Canon.IsClosedTopologicalManifold 2 (Canon.manifoldBoundary 3 X) :=
    hX.toOther.isClosedTopologicalManifold_boundary (m := 1)
  rw [hBZ, hBX]
  have := hSZ.compactSpace
  have := hSX.compactSpace
  have := hSX.t2Space
  have := hSZ.t2Space
  -- the collar of the rim
  let ι : Circle → closedBall (0 : ℂ) 1 := fun u =>
    ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hι : IsEmbedding ι := by
    refine IsEmbedding.codRestrict ?_ _ _
    exact IsEmbedding.subtypeVal
  have hιn : ∀ u, ‖(ι u : ℂ)‖ = 1 := Circle.norm_coe
  let e : C(Circle × ℝ, Canon.manifoldBoundary 3 Z) :=
    ⟨fun p => ⟨C (ι p.1, p.2), hBZ.subset ((hCb _ _).2 (hιn p.1))⟩,
      (hC.continuous.comp ((hι.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  have heo : IsOpenEmbedding e := by
    refine ⟨IsEmbedding.of_comp e.continuous continuous_subtype_val
      (hC.isEmbedding.comp (hι.prodMap IsEmbedding.id)), ?_⟩
    convert hC.isOpen_range.preimage
      (continuous_subtype_val (p := (· ∈ Canon.manifoldBoundary 3 Z)))
      using 1
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact mem_range_self _
    · rintro ⟨⟨z, t⟩, hzt⟩
      have hn : ‖(z : ℂ)‖ = 1 := (hCb z t).1 (by rw [hzt, hBZ]; exact y.2)
      exact ⟨(⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hn⟩, t), Subtype.ext hzt⟩
  have hwall : ∀ y : Canon.manifoldBoundary 3 Z,
      y ∈ e '' (univ ×ˢ {0}) ↔ (y : Z) ∈ D := fun y => by
    constructor
    · rintro ⟨⟨u, t⟩, ⟨-, rfl⟩, rfl⟩
      show C (ι u, 0) ∈ D
      rw [hC0]
      exact hfD.subset (mem_range_self _)
    · intro hy
      obtain ⟨z, hz⟩ := hfD.superset hy
      have hn : ‖(z : ℂ)‖ = 1 := (hCb z 0).1 (by rw [hC0, hz, hBZ]; exact y.2)
      refine ⟨(⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hn⟩, 0), ⟨trivial, rfl⟩, Subtype.ext ?_⟩
      show C (z, 0) = _
      rw [hC0, hz]
  -- pushing the open band onto the ends, radially
  have hball : ∀ (m : ℝ) (z : closedBall (0 : ℂ) 1), |m| ≤ 1 →
      m • (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun m z hm => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
    exact mul_le_one₀ hm (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)
  have hm1 : ∀ t : ℝ, |min 1 (|t|)| ≤ 1 := fun t => by
    rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg t))]
    exact min_le_left _ _
  have hunit : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖⁻¹ • (z : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    fun z => by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
  let squash : closedBall (0 : ℂ) 1 × ℝ → Z := fun p =>
    C (⟨min 1 |p.2| • (p.1 : ℂ), hball _ _ (hm1 _)⟩, p.2 / min 1 |p.2|)
  let spread : closedBall (0 : ℂ) 1 × ℝ → Z := fun p =>
    C (⟨‖(p.1 : ℂ)‖⁻¹ • (p.1 : ℂ), hunit _⟩, p.2 * ‖(p.1 : ℂ)‖)
  let sq : Z → Z := Function.extend C squash id
  let sp : Z → Z := Function.extend C spread id
  have hsq : ∀ p, sq (C p) = squash p := fun p => hC.injective.extend_apply _ _ p
  have hsp : ∀ p, sp (C p) = spread p := fun p => hC.injective.extend_apply _ _ p
  have hsqout : ∀ y ∉ range C, sq y = y := fun y hy => Function.extend_apply' _ _ y hy
  have hspout : ∀ y ∉ range C, sp y = y := fun y hy => Function.extend_apply' _ _ y hy
  have hsmall : ∀ {t : ℝ}, 1 ≤ |t| → min 1 |t| = 1 := fun h => min_eq_left h
  have hsquash1 : ∀ p : closedBall (0 : ℂ) 1 × ℝ, 1 ≤ |p.2| → squash p = C p := fun p hp => by
    show C _ = C p
    congr 1
    refine Prod.ext (Subtype.ext ?_) ?_
    · show min 1 |p.2| • (p.1 : ℂ) = _
      rw [hsmall hp, one_smul]
    · show p.2 / min 1 |p.2| = _
      rw [hsmall hp, div_one]
  have hspread1 : ∀ p : closedBall (0 : ℂ) 1 × ℝ, ‖(p.1 : ℂ)‖ = 1 → spread p = C p := fun p hp => by
    show C _ = C p
    congr 1
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ‖(p.1 : ℂ)‖⁻¹ • (p.1 : ℂ) = _
      rw [hp, inv_one, one_smul]
    · show p.2 * ‖(p.1 : ℂ)‖ = _
      rw [hp, mul_one]
  let A : Set Z := {x | x ∈ boundary 3 Z ∧ x ∉ D}
  let O : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  let B : Set Z := {x | (x ∈ X ∧ (x ∈ boundary 3 Z ∨ ∃ p, |p.2| = 1 ∧ C p = x)) ∧
    x ≠ C (O, 1) ∧ x ≠ C (O, -1)}
  have hA : ∀ {z t}, C (z, t) ∈ A → ‖(z : ℂ)‖ = 1 ∧ t ≠ 0 := fun {z t} h =>
    ⟨(hCb z t).1 h.1, fun h0 => h.2 (by rw [h0, hC0]; exact hfD.subset (mem_range_self z))⟩
  have hB : ∀ {z τ}, C (z, τ) ∈ B →
      1 ≤ |τ| ∧ (|τ| = 1 ∨ ‖(z : ℂ)‖ = 1) ∧ (z : ℂ) ≠ 0 := fun {z τ} h => by
    have hle : 1 ≤ |τ| := not_lt.1 fun hlt => hXC.subset h.1.1 ⟨(z, τ), abs_lt.1 hlt, rfl⟩
    have hor : |τ| = 1 ∨ ‖(z : ℂ)‖ = 1 := h.1.2.symm.imp
      (fun ⟨p, hp, hpz⟩ => by rw [hC.injective hpz] at hp; exact hp) (hCb z τ).1
    refine ⟨hle, hor, fun h0 => ?_⟩
    have hτ : |τ| = 1 := hor.resolve_right (by simp [h0])
    obtain rfl : z = O := Subtype.ext h0
    rcases abs_eq_abs.1 (hτ.trans abs_one.symm) with rfl | rfl
    exacts [h.2.1 rfl, h.2.2 rfl]
  have hCinX : ∀ p : closedBall (0 : ℂ) 1 × ℝ, 1 ≤ |p.2| → C p ∈ X := fun p hp =>
    hXC.superset fun ⟨q, hq, hqp⟩ =>
      absurd hp (not_le.2 (by rw [← hC.injective hqp]; exact abs_lt.2 hq))
  have houtX : ∀ y, y ∉ range C → y ∈ X := fun y hy =>
    hXC.superset fun ⟨q, _, hqy⟩ => hy ⟨q, hqy⟩
  have hCne : ∀ y, y ∉ range C → y ≠ C (O, 1) ∧ y ≠ C (O, -1) := fun y hy =>
    ⟨fun h => hy (h ▸ mem_range_self _), fun h => hy (h ▸ mem_range_self _)⟩
  have hAB : MapsTo sq A B := fun y hy => by
    by_cases hr : y ∈ range C
    · obtain ⟨⟨z, t⟩, rfl⟩ := hr
      obtain ⟨hz, ht⟩ := hA hy
      have ht0 : 0 < |t| := abs_pos.2 ht
      have habs : |t / min 1 (|t|)| = max 1 |t| := by
        rw [abs_div, abs_of_pos (lt_min one_pos ht0)]
        rcases le_total 1 |t| with h | h
        · rw [min_eq_left h, max_eq_right h, div_one]
        · rw [min_eq_right h, max_eq_left h, div_self ht0.ne']
      have hne : ∀ σ : ℝ, C (⟨min 1 |t| • (z : ℂ), hball _ _ (hm1 _)⟩, t / min 1 |t|) ≠
          C (O, σ) := fun σ h => by
        have h0 : min 1 |t| • (z : ℂ) = 0 :=
          congrArg Subtype.val (congrArg Prod.fst (hC.injective h))
        rcases smul_eq_zero.1 h0 with h0 | h0
        · exact (lt_min one_pos ht0).ne' h0
        · simp [h0] at hz
      rw [hsq]
      refine ⟨⟨hCinX _ (by rw [habs]; exact le_max_left _ _), ?_⟩, hne 1, hne (-1)⟩
      rcases le_total 1 |t| with h | h
      · refine Or.inl ((hCb _ _).2 ?_)
        show ‖min 1 |t| • (z : ℂ)‖ = 1
        rw [hsmall h, one_smul, hz]
      · exact Or.inr ⟨_, by rw [habs, max_eq_left h], rfl⟩
    · rw [hsqout y hr]
      exact ⟨⟨houtX y hr, Or.inl hy.1⟩, hCne y hr⟩
  have hBA : MapsTo sp B A := fun y hy => by
    by_cases hr : y ∈ range C
    · obtain ⟨⟨z, τ⟩, rfl⟩ := hr
      obtain ⟨hle, -, hz0⟩ := hB hy
      rw [hsp]
      refine ⟨(hCb _ _).2 ?_, fun hD' => ?_⟩
      · show ‖‖(z : ℂ)‖⁻¹ • (z : ℂ)‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
      · obtain ⟨w, hw⟩ := hfD.superset hD'
        rw [← hC0 w] at hw
        have h0 : τ * ‖(z : ℂ)‖ = 0 := (congrArg Prod.snd (hC.injective hw)).symm
        rcases mul_eq_zero.1 h0 with h0 | h0
        · rw [h0, abs_zero] at hle
          norm_num at hle
        · exact hz0 (norm_eq_zero.1 h0)
    · rw [hspout y hr]
      refine ⟨hy.1.2.resolve_right fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩, fun hyD => hr ?_⟩
      obtain ⟨w, hw⟩ := hfD.superset hyD
      exact ⟨(w, 0), (hC0 w).trans hw⟩
  have hleft : ∀ y ∈ A, sp (sq y) = y := fun y hy => by
    by_cases hr : y ∈ range C
    · obtain ⟨⟨z, t⟩, rfl⟩ := hr
      obtain ⟨hz, ht⟩ := hA hy
      have hm : 0 < min 1 |t| := lt_min one_pos (abs_pos.2 ht)
      rw [hsq, hsp]
      show C _ = C (z, t)
      congr 1
      have hn : ‖min 1 |t| • (z : ℂ)‖ = min 1 |t| := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm, hz, mul_one]
      refine Prod.ext (Subtype.ext ?_) ?_
      · show ‖min 1 |t| • (z : ℂ)‖⁻¹ • (min 1 |t| • (z : ℂ)) = z
        rw [hn, inv_smul_smul₀ hm.ne']
      · show t / min 1 |t| * ‖min 1 |t| • (z : ℂ)‖ = t
        rw [hn, div_mul_cancel₀ _ hm.ne']
    · rw [hsqout y hr, hspout y hr]
  have hright : ∀ y ∈ B, sq (sp y) = y := fun y hy => by
    by_cases hr : y ∈ range C
    · obtain ⟨⟨z, τ⟩, rfl⟩ := hr
      obtain ⟨hle, hor, hz0⟩ := hB hy
      have hn : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 hz0
      have hmin : min 1 |τ * ‖(z : ℂ)‖| = ‖(z : ℂ)‖ := by
        rw [abs_mul, abs_norm]
        rcases hor with h | h
        · rw [h, one_mul, min_eq_right (mem_closedBall_zero_iff.1 z.2)]
        · rw [h, mul_one, min_eq_left hle]
      rw [hsp, hsq]
      show C _ = C (z, τ)
      congr 1
      refine Prod.ext (Subtype.ext ?_) ?_
      · show min 1 |τ * ‖(z : ℂ)‖| • (‖(z : ℂ)‖⁻¹ • (z : ℂ)) = z
        rw [hmin, smul_inv_smul₀ hn.ne']
      · show τ * ‖(z : ℂ)‖ / min 1 |τ * ‖(z : ℂ)‖| = τ
        rw [hmin, mul_div_cancel_right₀ _ hn.ne']
    · rw [hspout y hr, hsqout y hr]
  -- off the closed band both maps are the identity
  have hoffB : ∀ y, y ∉ C '' {p | p.2 ∈ Icc (-1 : ℝ) 1} →
      (y ∈ A → sq y = y) ∧ (y ∈ B → sp y = y) := fun y hy => by
    by_cases hr : y ∈ range C
    · obtain ⟨p, rfl⟩ := hr
      have h1 : 1 < |p.2| := not_le.1 fun h => hy ⟨p, abs_le.1 h, rfl⟩
      refine ⟨fun _ => (hsq p).trans (hsquash1 p h1.le), fun hB' => (hsp p).trans (hspread1 p ?_)⟩
      exact (hB (z := p.1) (τ := p.2) hB').2.1.resolve_left h1.ne'
    · exact ⟨fun _ => hsqout y hr, fun _ => hspout y hr⟩
  have hcsq : ContinuousOn sq A := fun y hy => by
    by_cases hr : y ∈ range C
    · obtain ⟨⟨z, t⟩, rfl⟩ := hr
      refine (hC.continuousAt_iff.1 ?_).continuousWithinAt
      rw [show sq ∘ C = squash from funext hsq]
      refine hC.continuous.continuousAt.comp (ContinuousAt.prodMk ?_ ?_)
      · exact (Continuous.subtype_mk (by fun_prop) _).continuousAt
      · exact continuousAt_snd.div (by fun_prop)
          (lt_min one_pos (abs_pos.2 (hA hy).2)).ne'
    · refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (hsqout y hr)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds
        fun h => hr (image_subset_range _ _ h)), self_mem_nhdsWithin] with w hw hwA
      exact (hoffB w hw).1 hwA
  have hcsp : ContinuousOn sp B := fun y hy => by
    by_cases hr : y ∈ range C
    · obtain ⟨⟨z, t⟩, rfl⟩ := hr
      refine (hC.continuousAt_iff.1 ?_).continuousWithinAt
      rw [show sp ∘ C = spread from funext hsp]
      refine hC.continuous.continuousAt.comp (ContinuousAt.prodMk ?_ (by fun_prop))
      refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
      show ContinuousAt (fun p : closedBall (0 : ℂ) 1 × ℝ => ‖(p.1 : ℂ)‖⁻¹ • (p.1 : ℂ)) (z, t)
      exact (ContinuousAt.inv₀ (f := fun p : closedBall (0 : ℂ) 1 × ℝ => ‖(p.1 : ℂ)‖) (by fun_prop)
        (norm_ne_zero_iff.2 (hB hy).2.2)).smul (by fun_prop)
    · refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (hspout y hr)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds
        fun h => hr (image_subset_range _ _ h)), self_mem_nhdsWithin] with w hw hwB
      exact (hoffB w hw).2 hwB
  -- the two centres and the cut
  have hend : ∀ σ : ℝ, |σ| = 1 → C (O, σ) ∈ X := fun σ h => hCinX _ h.ge
  let p : Canon.manifoldBoundary 3 X :=
    ⟨⟨_, hend 1 abs_one⟩, hBX.subset ((hbdX _).2 (Or.inr ⟨(O, 1), abs_one, rfl⟩))⟩
  let q : Canon.manifoldBoundary 3 X :=
    ⟨⟨_, hend (-1) (by simp)⟩, hBX.subset ((hbdX _).2 (Or.inr ⟨(O, -1), by simp, rfl⟩))⟩
  have hrest : ∀ y : Canon.Collar.rest e, (y : Z) ∈ A := fun y =>
    ⟨hBZ.superset y.1.2, fun h => y.2 ((hwall y).2 h)⟩
  have hpq : ∀ y : ↥({p, q}ᶜ : Set (Canon.manifoldBoundary 3 X)), (y : Z) ∈ B := fun y =>
    ⟨⟨y.1.1.2, (hbdX y.1.1).1 (hBX.superset y.1.2)⟩,
      fun h => y.2 (Or.inl (Subtype.ext (Subtype.ext h))),
      fun h => y.2 (Or.inr (Subtype.ext (Subtype.ext h)))⟩
  let F : Canon.Collar.rest e → Canon.manifoldBoundary 3 X := fun y =>
    ⟨⟨sq y, (hAB (hrest y)).1.1⟩, hBX.subset ((hbdX _).2 (hAB (hrest y)).1.2)⟩
  have hF : Continuous F :=
    ((hcsq.comp_continuous (by fun_prop) hrest).subtype_mk _).subtype_mk _
  have hFmem : ∀ y, F y ∈ ({p, q}ᶜ : Set (Canon.manifoldBoundary 3 X)) := fun y => by
    rintro (h | h)
    · exact (hAB (hrest y)).2.1 (congrArg (fun w => (w.1 : Z)) h)
    · exact (hAB (hrest y)).2.2 (congrArg (fun w => (w.1 : Z)) h)
  let G : ↥({p, q}ᶜ : Set (Canon.manifoldBoundary 3 X)) → Canon.manifoldBoundary 3 Z := fun y =>
    ⟨sp y, hBZ.subset (hBA (hpq y)).1⟩
  have hG : Continuous G := (hcsp.comp_continuous (by fun_prop) hpq).subtype_mk _
  have hGmem : ∀ y, G y ∈ Canon.Collar.rest e := fun y h =>
    (hBA (hpq y)).2 ((hwall _).1 h)
  let H : Canon.Collar.rest e ≃ₜ ↥({p, q}ᶜ : Set (Canon.manifoldBoundary 3 X)) :=
    { toFun := fun y => ⟨F y, hFmem y⟩
      invFun := fun y => ⟨G y, hGmem y⟩
      left_inv := fun y => Subtype.ext (Subtype.ext (hleft _ (hrest y)))
      right_inv := fun y => Subtype.ext (Subtype.ext (Subtype.ext (hright _ (hpq y))))
      continuous_toFun := hF.subtype_mk _
      continuous_invFun := hG.subtype_mk _ }
  let j : C(Canon.Collar.rest e, Canon.manifoldBoundary 3 X) :=
    ⟨fun y => (H y).1, continuous_subtype_val.comp H.continuous⟩
  have hint : ∀ y : Canon.manifoldBoundary 3 X, y ∈ Canon.manifoldInterior 2
      (Canon.manifoldBoundary 3 X) := fun y => hSX.interior_eq_univ.superset trivial
  have hto : ∀ {J : Set ℝ} (hJ : (0 : ℝ) ∉ J) (σ : ℝ) (w : Canon.manifoldBoundary 3 X),
      (w : Z) = C (O, σ) → (∀ s ∈ J, s / |s| = σ) →
      Tendsto (fun z => j (Canon.Collar.side heo hJ z)) (Canon.towardWall J) (𝓝 w) := by
    intro J hJ σ w hw hsign
    refine tendsto_subtype_rng.2 (tendsto_subtype_rng.2 ?_)
    have hs0 : Tendsto (fun z : Circle × J => (z.2 : ℝ)) (Canon.towardWall J) (𝓝 0) :=
      tendsto_comap
    have hev : ∀ᶠ z in Canon.towardWall J, |((z.2 : J) : ℝ)| < 1 :=
      hs0.eventually (Filter.Eventually.mono (Ioo_mem_nhds (by norm_num) one_pos)
        fun s hs => abs_lt.2 hs)
    rw [hw]
    refine Tendsto.congr (f₁ := fun z : Circle × J => squash (ι z.1, z.2)) (fun z => (hsq _).symm)
      ((hC.continuous.tendsto _).comp ?_)
    refine Tendsto.prodMk_nhds (tendsto_subtype_rng.2 ?_) ?_
    · refine squeeze_zero_norm (fun z => ?_) (show Tendsto (fun z : Circle × J => |(z.2 : ℝ)|)
        (Canon.towardWall J) (𝓝 0) by simpa using hs0.abs)
      show ‖min 1 |(z.2 : ℝ)| • (ι z.1 : ℂ)‖ ≤ _
      rw [norm_smul, hιn, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_right _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with z hz
      show σ = (z.2 : ℝ) / min 1 |(z.2 : ℝ)|
      rw [min_eq_right hz.le, hsign _ z.2.2]
  have hcap : Canon.IsCutAndCap heo j p q :=
    { isOpenEmbedding := (Set.toFinite {p, q}).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp
        H.isOpenEmbedding
      ne := fun h => by
        have h' := congrArg Prod.snd (hC.injective (congrArg (fun w => (w.1 : Z)) h))
        norm_num at h'
      mem_interior_left := hint p
      mem_interior_right := hint q
      range_eq := (range_comp Subtype.val H).trans
        (by rw [H.surjective.range_eq, image_univ, Subtype.range_coe])
      tendsto_left := hto _ 1 p rfl fun s hs => by
        rw [abs_of_pos (mem_Ioi.1 hs), div_self (mem_Ioi.1 hs).ne']
      tendsto_right := hto _ (-1) q rfl fun s hs => by
        rw [abs_of_neg (mem_Iio.1 hs), div_neg, div_self (mem_Iio.1 hs).ne] }
  refine hcap.surfaceWeight_lt hSZ.isTopologicalManifoldWithBoundary
    hSX.isTopologicalManifoldWithBoundary (fun hd => hess ?_) fun y hb h1 => ?_
  · obtain ⟨g, hg, -, hgw⟩ := hd
    let L : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
        simp only [mem_closedBall_zero_iff]
        exact iff_of_eq (congrArg (· ≤ 1) (Complex.orthonormalBasisOneI.repr.norm_map z).symm)
    unfold Surface.BoundsDisk
    refine ⟨Homeomorph.setCongr hBZ.symm ∘ g ∘ L,
      (Homeomorph.setCongr hBZ.symm).isEmbedding.comp (hg.comp L.isEmbedding), ?_⟩
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine (hwall (g (L z))).1 (hgw.subset ⟨L z, ?_, rfl⟩)
      exact (Complex.orthonormalBasisOneI.repr.norm_map (z : ℂ)).trans hz
    · intro hy
      obtain ⟨a, ha, hay⟩ := hgw.superset ((hwall ((Homeomorph.setCongr hBZ.symm).symm y)).2 hy)
      refine ⟨L.symm a, ?_, ?_⟩
      · show ‖(L.symm a : ℂ)‖ = 1
        exact (LinearIsometryEquiv.norm_map Complex.orthonormalBasisOneI.repr.symm _).trans ha
      · show Homeomorph.setCongr hBZ.symm (g (L (L.symm a))) = y
        rw [L.apply_symm_apply, hay, Homeomorph.apply_symm_apply]
  · have := hSX.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
    have : ConnectedSpace (connectedComponent y) :=
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have : CompactSpace (connectedComponent y) :=
      isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    exact Canon.nonempty_homeomorph_sphere_of_homTwoCard_eq_one
      (hSX.isTopologicalManifoldWithBoundary.of_isOpenEmbedding
        isOpen_connectedComponent.isOpenEmbedding_subtypeVal) hb h1

end LowDimensionalTopology.Tower
