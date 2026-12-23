/-
A planar spine that fills the plane less its points becomes unnested.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Attach
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Topology.Sides
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Unnesting a planar spine

A diffeomorphism of the plane less the points carries a spine that fills it to another one.  At
most one loop has an unbounded side, and then a point is on no side; moving that point to infinity
makes every side bounded, and with the points numbered by the sides the spine is unnested.

## Main results

* `Standardisation.PlanarSpine.Fills.exists_transport`.
* `Standardisation.PlanarSpine.exists_isUnnested`.
-/

noncomputable section

open Set Filter Complex ContinuousLog
open scoped Manifold ContDiff Topology Real

namespace Standardisation

/-- A translated inversion, the point it moves to infinity sent to zero. -/
def invSub (c : ℂ) : ℂ ≃ ℂ where
  toFun z := (z - c)⁻¹
  invFun w := w⁻¹ + c
  left_inv z := by simp
  right_inv w := by simp

/-- The translated inversion keeps the orientation away from its centre. -/
theorem det_fderiv_invSub_pos {c z : ℂ} (hz : z ≠ c) : 0 < (fderiv ℝ (invSub c) z).det := by
  have h : HasDerivAt (fun z : ℂ => (z - c)⁻¹) (-1 / (z - c) ^ 2) z :=
    ((hasDerivAt_id z).sub_const c).fun_inv (sub_ne_zero.2 hz)
  have h' : fderiv ℝ (invSub c) z =
      (ContinuousLinearMap.toSpanSingleton ℂ (-1 / (z - c) ^ 2)).restrictScalars ℝ :=
    (h.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [h', ContinuousLinearMap.det]
  rw [show (((ContinuousLinearMap.toSpanSingleton ℂ (-1 / (z - c) ^ 2)).restrictScalars ℝ :
      ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = LinearMap.restrictScalars ℝ
      ((ContinuousLinearMap.toSpanSingleton ℂ (-1 / (z - c) ^ 2) : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ) from rfl,
    LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_pos,
    LinearMap.det_ring]
  simpa using sub_ne_zero.2 hz

/-- The translated inversion is smooth away from its centre. -/
theorem contDiffOn_invSub {c : ℂ} {s : Set ℂ} (hc : c ∉ s) : ContDiffOn ℝ ∞ (invSub c) s :=
  (contDiffOn_id.sub contDiffOn_const).inv fun z hz =>
    sub_ne_zero.2 fun h : z = c => hc (h ▸ hz)

/-- The Jacobian of a composite is positive when both are. -/
theorem det_fderiv_comp_pos {f h : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (h z))
    (hh : DifferentiableAt ℝ h z) (h1 : 0 < (fderiv ℝ f (h z)).det)
    (h2 : 0 < (fderiv ℝ h z).det) : 0 < (fderiv ℝ (f ∘ h) z).det := by
  rw [fderiv_comp z hf hh, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]
  exact mul_pos h1 h2

namespace PlanarSpine

variable {nV nE g : ℕ} {S : PlanarSpine nV nE g}

namespace Fills

variable (h : S.Fills)
include h

/-- Two loops with unbounded sides are one. -/
theorem eq_of_not_isBounded {i j : Fin g} (hi : ¬ Bornology.IsBounded (S.sideRegion i))
    (hj : ¬ Bornology.IsBounded (S.sideRegion j)) : i = j := by
  by_contra hij
  obtain ⟨R, hR⟩ := ((S.isCompact_outerCurve i).union
    (S.isCompact_outerCurve j)).isBounded.subset_closedBall 0
  obtain ⟨x, hx⟩ := Jordan.nonempty_compl_closedBall 0 R
  exact disjoint_left.1 (h.disjoint_sideRegion hij)
    (Jordan.mem_connectedComponentIn_of_not_isBounded (S.isCompact_outerCurve i) hi
      (Jordan.compl_closedBall_subset_outside (subset_union_left.trans hR) hx).2)
    (Jordan.mem_connectedComponentIn_of_not_isBounded (S.isCompact_outerCurve j) hj
      (Jordan.compl_closedBall_subset_outside (subset_union_right.trans hR) hx).2)

/-- **Transport.**  A diffeomorphism of the plane less the points carries a spine that fills it
to one that fills its image. -/
theorem exists_transport (θ : ℂ ≃ ℂ) (hθ : ContDiffOn ℝ ∞ θ (range S.puncture)ᶜ)
    (hdet : ∀ z ∈ (range S.puncture)ᶜ, 0 < (fderiv ℝ θ z).det)
    (hinv : ContinuousOn θ.symm (θ '' (range S.puncture)ᶜ)) {P' : Fin g → ℂ}
    (hP' : Function.Injective P') (hr : range P' = θ '' range S.puncture) :
    ∃ S' : PlanarSpine nV nE g,
      S'.ends = S.ends ∧ S'.loop = S.loop ∧ S'.slot = S.slot ∧ S'.puncture = P' ∧
      (∀ v, ∀ z ∈ stdSquare, S'.chart v =ᶠ[𝓝 z] θ ∘ S.chart v) ∧
      (∀ e, S'.band e = θ ∘ S.band e) ∧ S'.Fills := by
  set X : Set ℂ := (range S.puncture)ᶜ with hXdef
  have hX : IsOpen X := (finite_range S.puncture).isClosed.isOpen_compl
  have hd : ∀ z ∈ X, DifferentiableAt ℝ θ z := fun z hz =>
    (hθ.contDiffAt (hX.mem_nhds hz)).differentiableAt (by simp)
  have hchart : ∀ v, ∃ D : ℂ ≃ₘ[ℝ] ℂ, (∀ z, 0 < (fderiv ℝ D z).det) ∧
      ∀ z ∈ stdSquare, D =ᶠ[𝓝 z] θ ∘ S.chart v := by
    intro v
    have hsub : stdSquare ⊆ S.chart v ⁻¹' X := fun z hz => h.square_subset v ⟨z, hz, rfl⟩
    have hsq : IsSqueezable X (S.chart v '' stdSquare) :=
      isSqueezable_square hX (by norm_num) (by norm_num) (hX.preimage (S.chart v).continuous)
        hsub (S.chart v).contDiff.contDiffOn (S.chart v).injective.injOn
        (fun z _ => det_fderiv_ne_zero (S.chart v) z) (image_preimage_subset _ _)
    obtain ⟨Ψ, O, hO, hsO, hΨ⟩ := hsq.exists_diffeomorph_eventuallyEq hX (h.square_subset v) hθ
      θ.injective.injOn fun z hz => (hdet z hz).ne'
    have hev : ∀ z ∈ stdSquare, (S.chart v).trans Ψ =ᶠ[𝓝 z] θ ∘ S.chart v := fun z hz =>
      eventually_of_mem ((hO.preimage (S.chart v).continuous).mem_nhds (hsO ⟨z, hz, rfl⟩))
        fun w hw => hΨ hw
    have h0 : (0 : ℂ) ∈ stdSquare := by
      rw [stdSquare, mem_reProdIm]
      norm_num
    refine ⟨(S.chart v).trans Ψ, det_fderiv_pos_of_exists _ (z₀ := 0) ?_, hev⟩
    rw [(hev 0 h0).fderiv_eq]
    exact det_fderiv_comp_pos (hd _ (hsub h0)) ((S.chart v).contDiff.differentiable (by simp) 0)
      (hdet _ (hsub h0)) (S.det_chart v 0)
  choose D hDdet hDev using hchart
  have himage : ∀ v (T : Set ℂ), T ⊆ stdSquare → D v '' T = θ '' (S.chart v '' T) := fun v T hT => by
    rw [image_image]
    exact image_congr fun z hz => (hDev v z (hT hz)).eq_of_nhds
  have hsquare : ∀ v, D v '' stdSquare = θ '' (S.chart v '' stdSquare) := fun v =>
    himage v _ Subset.rfl
  have hband : ∀ e (T : Set ℂ), (θ ∘ S.band e) '' T = θ '' (S.band e '' T) := fun e T =>
    image_comp _ _ _
  obtain ⟨S', he, hl, hs, hp, hch, hb⟩ : ∃ S' : PlanarSpine nV nE g, S'.ends = S.ends ∧
      S'.loop = S.loop ∧ S'.slot = S.slot ∧ S'.puncture = P' ∧ S'.chart = D ∧
      ∀ e, S'.band e = θ ∘ S.band e := ⟨{
    ends := S.ends
    loop := S.loop
    slot := S.slot
    chart := D
    band := fun e => θ ∘ S.band e
    puncture := P'
    det_chart := hDdet
    band_embedded := fun e => by
      obtain ⟨O, hO, hRO, hb, hbi, hbd⟩ := S.band_embedded e
      have hO' : IsOpen (O ∩ S.band e ⁻¹' X) := hb.continuousOn.isOpen_inter_preimage hO hX
      refine ⟨_, hO', fun z hz => ⟨hRO hz, h.band_subset e ⟨z, hz, rfl⟩⟩,
        hθ.comp (hb.mono inter_subset_left) fun z hz => hz.2,
        θ.injective.comp_injOn (hbi.mono inter_subset_left), fun z hz => ?_⟩
      exact det_fderiv_comp_pos (hd _ hz.2)
        ((hb.contDiffAt (hO.mem_nhds hz.1)).differentiableAt (by simp)) (hdet _ hz.2) (hbd _ hz.1)
    band_eq := fun e b z hz hre => by
      have hmem : arm (S.slot e b) b z ∈ stdSquare := by
        refine arm_endSegment_mem _ _ ⟨?_, hz.2⟩
        cases b <;> simpa [endRe] using hre
      have h1 := (S.band_eq e b z hz hre).fun_comp θ
      have h2 := (contDiff_arm (S.slot e b) b).continuous.continuousAt.eventually
        (hDev (S.ends e b) _ hmem)
      exact h1.trans (h2.mono fun w hw => hw.symm)
    disjoint_band := fun e e' hne => by
      rw [hband, hband]
      exact (disjoint_image_iff θ.injective).2 (S.disjoint_band e e' hne)
    disjoint_square := fun v w hne => by
      rw [hsquare, hsquare]
      exact (disjoint_image_iff θ.injective).2 (S.disjoint_square v w hne)
    band_inter_square := fun e v z hz hmem => by
      rw [hsquare] at hmem
      exact S.band_inter_square e v z hz (θ.injective.mem_set_image.1 hmem)
    loop_injective := S.loop_injective
    ends_loop := S.ends_loop
    slot_loop := S.slot_loop }, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  refine ⟨S', he, hl, hs, hp, fun v z hz => hch ▸ hDev v z hz, hb, ?_⟩
  have hcompl : (range P')ᶜ = θ '' X := by
    rw [hr, hXdef, θ.image_compl]
  have hcore : S'.core = θ '' S.core := by
    simp only [core, image_union, image_iUnion, he, hs, hch, hb, hband]
    exact congrArg₂ _ (congrArg₂ _ (iUnion_congr fun v => himage v _ stateRect_subset)
      (iUnion₂_congr fun e b => himage _ _ (armRect_subset _))) rfl
  refine ⟨hp ▸ hP', fun v => ?_, fun e => ?_, hcore ▸ h.nonempty.image _,
    hcore ▸ h.preconnected.image _ (hθ.continuousOn.mono h.core_subset_compl), fun e => ?_,
    fun f hfc hf0 hlog => ?_⟩
  · rw [hp, hr, hch, hsquare]
    exact (disjoint_image_iff θ.injective).2 (h.square_avoid v)
  · rw [hp, hr, hb, hband]
    exact (disjoint_image_iff θ.injective).2 (h.band_avoid e)
  · obtain ⟨f, φ, hfc, hf0, hφc, hφ0, hφ1, hf1, hfb⟩ := h.squash e
    rw [hp, hcompl, hcore, hb]
    have hmaps : MapsTo θ.symm (θ '' X) X := by
      rintro _ ⟨z, hz, rfl⟩
      rwa [θ.symm_apply_apply]
    refine ⟨f ∘ θ.symm, φ, hfc.comp hinv hmaps, fun w hw => hf0 _ (hmaps hw), hφc, hφ0, hφ1,
      ?_, fun z hz => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ hn
      simp only [Function.comp_apply, θ.symm_apply_apply]
      exact hf1 z hz fun hm => hn (hband e bandCore ▸ ⟨z, hm, rfl⟩)
    · simp only [Function.comp_apply, θ.symm_apply_apply]
      exact hfb z hz
  · rw [hp, hcompl] at hfc hf0 ⊢
    rw [hcore] at hlog
    have h1 : HasLogOn (fun z => f (θ z)) X :=
      h.log _ (hfc.comp hθ.continuousOn (mapsTo_image θ X)) (fun z hz => hf0 _ ⟨z, hz, rfl⟩)
        (hlog.comp (hθ.continuousOn.mono h.core_subset_compl) (mapsTo_image θ _))
    refine (h1.comp hinv fun w hw => ?_).congr fun w _ => by simp
    obtain ⟨z, hz, rfl⟩ := hw
    rwa [θ.symm_apply_apply]

omit h in
/-- A point near the image of a side is on the side of the image. -/
theorem mem_sideRegion_image {S' : PlanarSpine nV nE g} {θ : ℂ → ℂ} (he : S'.ends = S.ends)
    (hl : S'.loop = S.loop) (hs : S'.slot = S.slot)
    (hc : ∀ v, ∀ z ∈ stdSquare, S'.chart v =ᶠ[𝓝 z] θ ∘ S.chart v)
    (hb : ∀ e, S'.band e = θ ∘ S.band e) (hinj : Function.Injective θ) {i : Fin g}
    (hθ : ContinuousOn θ (S.sideRegion i)) {w : ℂ} (hw : w ∈ closure (θ '' S.sideRegion i))
    (hw' : w ∉ θ '' S.outerCurve i) : w ∈ S'.sideRegion i := by
  have hleaf : S'.leaf i = S.leaf i := by simp [leaf, he, hl]
  have hcurve : S'.outerCurve i = θ '' S.outerCurve i := by
    simp only [outerCurve, hleaf, hl, hs, hb, image_union, image_image]
    refine congrArg₂ _ rfl (image_congr fun z hz => ?_)
    exact (hc _ z (mem_stdSquare_of_outerGauge hz.2.le hz.1)).eq_of_nhds
  have hcentre : S'.chart (S'.leaf i) 0 = θ (S.chart (S.leaf i) 0) := by
    rw [hleaf]
    exact (hc _ 0 (by rw [stdSquare, mem_reProdIm]; norm_num)).eq_of_nhds
  rw [sideRegion, hcurve, hcentre]
  have hpre : IsPreconnected (insert w (θ '' S.sideRegion i)) :=
    (isPreconnected_connectedComponentIn.image _ hθ).subset_closure (subset_insert _ _)
      (insert_subset hw subset_closure)
  refine hpre.subset_connectedComponentIn (Or.inr ⟨_, S.centre_mem_sideRegion i, rfl⟩) ?_
    (mem_insert _ _)
  rintro x (rfl | ⟨z, hz, rfl⟩)
  · exact hw'
  · exact fun hm => connectedComponentIn_subset _ _ hz (hinj.mem_set_image.1 hm)

/-- Some numbering of the points and some change of coordinates put each point near the image of
a side. -/
theorem exists_numbering :
    ∃ (σ : Fin g → Fin g) (θ : ℂ ≃ ℂ), Function.Bijective σ ∧
      ContDiffOn ℝ ∞ θ (range S.puncture)ᶜ ∧
      (∀ z ∈ (range S.puncture)ᶜ, 0 < (fderiv ℝ θ z).det) ∧
      ContinuousOn θ.symm (θ '' (range S.puncture)ᶜ) ∧
      ∀ i, ContinuousOn θ (S.sideRegion i) ∧
        θ (S.puncture (σ i)) ∈ closure (θ '' S.sideRegion i) := by
  classical
  by_cases hall : ∀ i, Bornology.IsBounded (S.sideRegion i)
  · choose σ hσ using fun i => h.exists_mem_sideRegion (hall i)
    have hi : Function.Injective σ := fun i j hij => by
      by_contra hne
      exact disjoint_left.1 (h.disjoint_sideRegion hne) (hσ i) (hij ▸ hσ j)
    exact ⟨σ, Equiv.refl ℂ, Finite.injective_iff_bijective.1 hi, contDiffOn_id,
      fun z _ => by simp [ContinuousLinearMap.det],
      continuousOn_id, fun i => ⟨continuousOn_id, subset_closure ⟨_, hσ i, rfl⟩⟩⟩
  obtain ⟨i₀, hi₀⟩ := not_forall.1 hall
  have hbd : ∀ i : {i // i ≠ i₀}, Bornology.IsBounded (S.sideRegion i.1) := fun i => by
    by_contra hb
    exact i.2 (h.eq_of_not_isBounded hb hi₀)
  choose a ha using fun i => h.exists_mem_sideRegion (hbd i)
  obtain ⟨q, hq⟩ : ∃ q, ∀ i, a i ≠ q := by
    by_contra hcon
    simp only [not_exists, not_forall, not_not] at hcon
    have hle := Fintype.card_le_of_surjective a hcon
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin] at hle
    have := i₀.pos
    omega
  have hqside : ∀ i, S.puncture q ∉ S.sideRegion i := fun i hm => by
    rcases eq_or_ne i i₀ with rfl | hne
    · exact hi₀ (h.isBounded_of_mem_sideRegion hm)
    · exact hq ⟨i, hne⟩ (h.eq_of_mem_sideRegion (ha ⟨i, hne⟩) hm)
  let σ : Fin g → Fin g := fun i => if hi : i = i₀ then q else a ⟨i, hi⟩
  have hi : Function.Injective σ := fun i j hij => by
    by_cases h1 : i = i₀ <;> by_cases h2 : j = i₀
    · exact h1.trans h2.symm
    · simp only [σ, dif_pos h1, dif_neg h2] at hij
      exact absurd hij.symm (hq _)
    · simp only [σ, dif_pos h2, dif_neg h1] at hij
      exact absurd hij (hq _)
    · simp only [σ, dif_neg h1, dif_neg h2] at hij
      by_contra hne
      exact disjoint_left.1 (h.disjoint_sideRegion hne) (ha ⟨i, h1⟩) (hij ▸ ha ⟨j, h2⟩)
  have hcX : S.puncture q ∉ (range S.puncture)ᶜ := fun hm => hm ⟨q, rfl⟩
  refine ⟨σ, invSub (S.puncture q), Finite.injective_iff_bijective.1 hi, contDiffOn_invSub hcX,
    fun z hz => det_fderiv_invSub_pos fun hzq => hcX (hzq ▸ hz), ?_, fun i => ⟨?_, ?_⟩⟩
  · refine (continuousOn_id.inv₀ fun w hw => ?_).add continuousOn_const
    obtain ⟨z, hz, rfl⟩ := hw
    exact inv_ne_zero (sub_ne_zero.2 fun hzq => hcX (hzq ▸ hz))
  · exact (contDiffOn_invSub (hqside i)).continuousOn
  · by_cases hi' : i = i₀
    · have h0 : invSub (S.puncture q) (S.puncture (σ i)) = 0 := by simp [σ, hi', invSub]
      rw [h0, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨z, hz, hzR⟩ := not_subset.1 fun hsub : S.sideRegion i ⊆
        Metric.closedBall (S.puncture q) ε⁻¹ => hi₀ (hi' ▸ Metric.isBounded_closedBall.subset hsub)
      refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hzR
      show dist 0 (z - S.puncture q)⁻¹ < ε
      rw [dist_zero_left, norm_inv]
      exact inv_lt_of_inv_lt₀ hε hzR
    · refine subset_closure ⟨_, ha ⟨i, hi'⟩, ?_⟩
      simp [σ, hi']

end Fills

/-- **Unnesting.**  A planar spine that avoids the points, has a connected core, squashes each
edge and carries the logarithms of the plane less the points is a tree with loops and becomes,
under a diffeomorphism of the plane less the points, an unnested spine. -/
theorem exists_isUnnested (S : PlanarSpine nV nE g) (hP : Function.Injective S.puncture)
    (hsquare : ∀ v, Disjoint (S.chart v '' stdSquare) (range S.puncture))
    (hband : ∀ e, Disjoint (S.band e '' bandRect) (range S.puncture))
    (hne : S.core.Nonempty) (hconn : IsPreconnected S.core)
    (hsquash : ∀ e, ∃ (f : ℂ → ℂ) (φ : ℝ → ℝ), ContinuousOn f (range S.puncture)ᶜ ∧
      (∀ z ∈ (range S.puncture)ᶜ, f z ≠ 0) ∧ Continuous φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      (∀ z ∈ S.core, z ∉ S.band e '' bandCore → f z = 1) ∧
      ∀ z ∈ bandCore, f (S.band e z) = exp (2 * π * φ z.re * I))
    (hlog : ∀ f : ℂ → ℂ, ContinuousOn f (range S.puncture)ᶜ →
      (∀ z ∈ (range S.puncture)ᶜ, f z ≠ 0) → HasLogOn f S.core →
        HasLogOn f (range S.puncture)ᶜ) :
    S.IsTree ∧ ∃ (θ : ℂ → ℂ) (S' : PlanarSpine nV nE g),
      S'.ends = S.ends ∧ S'.loop = S.loop ∧ S'.slot = S.slot ∧ Function.Injective S'.puncture ∧
      ContDiffOn ℝ ∞ θ (range S.puncture)ᶜ ∧
      (∀ z ∈ (range S.puncture)ᶜ, 0 < (fderiv ℝ θ z).det) ∧
      BijOn θ (range S.puncture)ᶜ (range S'.puncture)ᶜ ∧
      (∀ v, ∀ z ∈ stdSquare, S'.chart v =ᶠ[𝓝 z] θ ∘ S.chart v) ∧
      (∀ e, ∀ z ∈ bandRect, S'.band e =ᶠ[𝓝 z] θ ∘ S.band e) ∧ S'.IsUnnested := by
  have h : S.Fills := ⟨hP, hsquare, hband, hne, hconn, hsquash, hlog⟩
  refine ⟨h.isTree, ?_⟩
  obtain ⟨σ, θ, hσ, hθ, hdet, hinv, hmem⟩ := h.exists_numbering
  have hr : range (θ ∘ S.puncture ∘ σ) = θ '' range S.puncture := by
    rw [range_comp θ (S.puncture ∘ σ), hσ.surjective.range_comp]
  obtain ⟨S', he, hl, hs, hp, hc, hb, h'⟩ :=
    h.exists_transport θ hθ hdet hinv (θ.injective.comp (hP.comp hσ.injective)) hr
  refine ⟨θ, S', he, hl, hs, h'.injective, hθ, hdet, ?_, hc,
    fun e z _ => Eventually.of_forall fun w => congrFun (hb e) w, h'.isUnnested fun i => ?_⟩
  · rw [hp, hr, ← θ.image_compl]
    exact θ.injective.injOn.bijOn_image
  · rw [hp]
    refine Fills.mem_sideRegion_image he hl hs hc hb θ.injective (hmem i).1 (hmem i).2 ?_
    intro hm
    exact h.loopPiece_subset i
      ((S.curves_subset_loopPiece i).1 (θ.injective.mem_set_image.1 hm)) ⟨σ i, rfl⟩

end PlanarSpine

end Standardisation
