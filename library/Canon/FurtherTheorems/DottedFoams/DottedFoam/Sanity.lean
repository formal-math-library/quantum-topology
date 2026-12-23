/-
Tests for foams with dots.
-/
import Canon.InstantonFloer.Webs.Foam.Sanity
import Canon.Lemmas.InstantonFloer.Webs.CircleWeb
import Canon.Lemmas.FurtherTheorems.DottedFoams.CircleMoves
import Canon.Lemmas.FurtherTheorems.DottedFoams.FacetPoints
import Canon.Lemmas.FurtherTheorems.DottedFoams.SlabFamilies
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.Colourings
import Canon.FurtherTheorems.DottedFoams.DottedFoam

/-!
# Tests for foams with dots

Dots lie on facets, never on seams, and there may be any number of them.  Stacking adds the numbers
of dots; isotopy is an equivalence relation that keeps their number and, on a cylinder, the edge
below a dot, while a dot may be moved along its facet.
-/

noncomputable section

namespace FurtherTheorems.DottedFoams.DottedFoamSanity

open scoped ContDiff
open Set InstantonWeb CircleWeb FurtherProofs.EmbeddedBridge

variable {K₀ K₁ K₂ : Web}

/-! ### Where dots may be -/

/-- The foams with a given set of dots are the foams of type `Foam` with these dots. -/
theorem exists_equiv_foam (D : Set SpaceTime) :
    ∃ e : {F : DottedFoam K₀ K₁ // F.dots = D} ≃ Foam K₀ K₁ D,
      ∀ F, (e F).carrier = F.1.foam.carrier :=
  have ⟨e, he⟩ := FoamSanity.exists_equiv_dottedFoam (K₀ := K₀) (K₁ := K₁) D
  ⟨e.symm, fun F => (he (e.symm F)).symm.trans
    (congrArg (fun G => G.1.foam.carrier) (e.apply_symm_apply F))⟩

/-- Dots are points of the foam. -/
theorem dots_subset_carrier (F : DottedFoam K₀ K₁) : F.dots ⊆ F.foam.carrier := fun q hq => by
  obtain ⟨-, -, φ, hq', h0, -, -, hm⟩ := F.isFacetPoint q hq
  exact (hm q hq').2 (by rw [h0]; exact ⟨rfl, rfl⟩)

/-- **No dot on a seam.** -/
theorem not_mem_dots_of_seam (F : DottedFoam K₀ K₁) {q : SpaceTime} {d : Fin 3 → Space}
    (hd : ∀ i, d i ≠ 0) (hne : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j))
    (h : HasLocalModel F.foam.carrier q (seamModel d)) : q ∉ F.dots := fun hq =>
  not_hasLocalModel_facet_of_seam hd hne h (F.isFacetPoint q hq).2.2

/-- No dot at a tetrahedral point. -/
theorem not_mem_dots_of_tetrahedral (F : DottedFoam K₀ K₁) {q : SpaceTime}
    (h : HasLocalModel F.foam.carrier q
      (tetrahedralModel Tetrahedron.corner Tetrahedron.middleArc)) : q ∉ F.dots := fun hq =>
  (FoamSanity.tetrahedral_point_third_model.2.2 _ _ F.foam q (dots_subset_carrier F hq) h).1
    (F.isFacetPoint q hq).2.2

/-- **A cylinder with one dot:** the dot may be over each point of an edge, at each inner time. -/
def edgeDot {K : Web} (e : K.Edge) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x : Space}
    (hx : x ∈ e.points) : DottedFoam K K where
  foam := Foam.cylinder K
  dots := {(t, x)}
  finite_dots := finite_singleton _
  isFacetPoint := by
    rintro _ rfl
    exact ⟨ht.1, ht.2, cylinder_facet (points_subset e hx) ht⟩

/-- Its dot is over the edge. -/
theorem isEdgeDot_edgeDot {K : Web} (e : K.Edge) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x : Space}
    (hx : x ∈ e.points) : (edgeDot e ht hx).IsEdgeDot e :=
  ⟨rfl, (t, x), hx, rfl⟩

/-- A cylinder has no dot over a vertex. -/
theorem not_mem_dots_cylinder {K : Web} (F : DottedFoam K K) (hF : F.foam = Foam.cylinder K)
    {v : Space} (hv : v ∈ K.vertices) (t : ℝ) : (t, v) ∉ F.dots := fun hq => by
  obtain ⟨h0, h1, -⟩ := F.isFacetPoint _ hq
  obtain ⟨d, hd, hne, hm⟩ := cylinder_seam hv ⟨h0, h1⟩
  exact not_mem_dots_of_seam F hd hne (hF ▸ hm) hq

/-- **A sphere with dots:** a round sphere may carry any finite set of dots. -/
def dottedSphere {D : Set SpaceTime} (hD : D.Finite) (hs : D ⊆ FoamSphere.sphereSet) :
    DottedFoam Web.empty Web.empty where
  foam := FoamSanity.sphereFoam
  dots := D
  finite_dots := hD
  isFacetPoint q hq := by
    obtain ⟨h0, h1⟩ := FoamSphere.time_mem_Icc (hs hq)
    exact ⟨by linarith, by linarith, FoamSphere.hasLocalModel_sphereSet (hs hq)⟩

/-- There are closed foams with each number of dots. -/
theorem exists_closed_ncard_dots (n : ℕ) :
    ∃ F : DottedFoam Web.empty Web.empty, F.dots.ncard = n := by
  have hi : FoamSphere.sphereSet.Infinite :=
    FoamSanity.isPreconnected_sphereSet.infinite_of_nontrivial
      ⟨_, FoamSphere.quarter_mem_sphereSet, (3 / 4, 0), by norm_num [FoamSphere.sphereSet],
        fun e => by norm_num at e⟩
  obtain ⟨D, hs, hD⟩ := hi.exists_subset_card_eq n
  exact ⟨dottedSphere D.finite_toSet hs, hD ▸ ncard_coe_finset D⟩

/-- The edge under the dot is determined. -/
theorem edge_unique {K : Web} {F : DottedFoam K K} {e e' : K.Edge} (h : F.IsEdgeDot e)
    (h' : F.IsEdgeDot e') : e = e' := by
  obtain ⟨-, q, hq, hF⟩ := h
  obtain ⟨-, q', hq', hF'⟩ := h'
  obtain rfl : q = q' := singleton_injective (hF.symm.trans hF')
  exact Subtype.ext ((points_eq e hq).trans (points_eq e' hq').symm)

/-! ### Composition -/

/-- **Stacking adds the numbers of dots.** -/
theorem ncard_dots_stack (G : DottedFoam K₁ K₂) (F : DottedFoam K₀ K₁) :
    (G.stack F).dots.ncard = F.dots.ncard + G.dots.ncard := by
  have h (c : ℝ) (D : Set SpaceTime) : (Foam.rescale c ⁻¹' D).ncard = D.ncard :=
    ncard_preimage_of_injective_subset_range (Foam.rescale c).injective
      ((Foam.rescale c).surjective.range_eq ▸ subset_univ D)
  rw [← h 0 F.dots, ← h 1 G.dots]
  refine ncard_union_eq (disjoint_left.2 fun q hF hG => ?_)
    (F.finite_dots.preimage (Foam.rescale 0).injective.injOn)
    (G.finite_dots.preimage (Foam.rescale 1).injective.injOn)
  have h1 := (F.isFacetPoint _ hF).2.1
  have h2 := (G.isFacetPoint _ hG).1
  rw [Foam.rescale_apply] at h1 h2
  linarith

/-- **In a composite the dots of the first foam come first:** over a cylinder with one dot, at time
`t` over `x`, the cylinder with one dot at time `t'` over `x'` gives a cylinder with two dots, at
the times `t / 2` and `(1 + t') / 2`. -/
theorem stack_edgeDot {K : Web} {e e' : K.Edge} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) {x x' : Space} (hx : x ∈ e.points) (hx' : x' ∈ e'.points) :
    ((edgeDot e' ht' hx').stack (edgeDot e ht hx)).foam = Foam.cylinder K ∧
      ((edgeDot e' ht' hx').stack (edgeDot e ht hx)).dots =
        {(t / 2, x), ((1 + t') / 2, x')} := by
  refine ⟨FoamSanity.stack_cylinder K, Set.ext fun q => or_congr ?_ ?_⟩ <;>
    simp only [edgeDot, mem_preimage, mem_singleton_iff, Foam.rescale_apply, Prod.ext_iff] <;>
    exact and_congr_left fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

/-- Stacking foams without dots gives none. -/
theorem dots_stack_eq_empty {G : DottedFoam K₁ K₂} {F : DottedFoam K₀ K₁} (hG : G.dots = ∅)
    (hF : F.dots = ∅) : (G.stack F).dots = ∅ := by
  simp [DottedFoam.stack, hG, hF]

/-! ### Isotopy -/

open GaugeAnalysis.FoamIsotopy

/-- Dots lie in the slab. -/
theorem dots_subset_slab (F : DottedFoam K₀ K₁) : F.dots ⊆ Foam.slab := fun _ hq =>
  F.foam.subset_slab (dots_subset_carrier F hq)

/-- Two foams with dots are isotopic if some family of diffeomorphisms of the slab carries points
of the foam to points of the foam, dots to dots, and nothing else to them. -/
theorem isIsotopic_iff {F F' : DottedFoam K₀ K₁} : F.IsIsotopic F' ↔
    ∃ h k, IsSlabFamily h k ∧ (∀ q ∈ Foam.slab, h (0, q) = q) ∧
      (∀ q ∈ Foam.slab, h (1, q) ∈ F'.foam.carrier ↔ q ∈ F.foam.carrier) ∧
      ∀ q ∈ Foam.slab, h (1, q) ∈ F'.dots ↔ q ∈ F.dots := by
  constructor
  · rintro ⟨h, k, hh, hk, hs, h0, hC, hD⟩
    have H : IsSlabFamily h k :=
      ⟨hh, hk, fun s _ hq => (hs s).1 hq, fun s _ hq => (hs s).2.1 hq,
        fun s q hq => ((hs s).2.2 q hq).1, fun s q hq => ((hs s).2.2 q hq).2.1,
        fun s q hq => ((hs s).2.2 q hq).2.2⟩
    exact ⟨h, k, H, h0, (image_eq_iff H F.foam.subset_slab F'.foam.subset_slab).1 hC,
      (image_eq_iff H (dots_subset_slab F) (dots_subset_slab F')).1 hD⟩
  · rintro ⟨h, k, H, h0, hC, hD⟩
    exact ⟨h, k, H.smooth_left, H.smooth_right, fun s => ⟨H.mapsTo_left s, H.mapsTo_right s,
      fun q hq => ⟨H.left_inv s q hq, H.right_inv s q hq, H.fixed s q hq⟩⟩, h0,
      (image_eq_iff H F.foam.subset_slab F'.foam.subset_slab).2 hC,
      (image_eq_iff H (dots_subset_slab F) (dots_subset_slab F')).2 hD⟩

/-- **Isotopy is an equivalence relation.** -/
theorem equivalence_isIsotopic (K₀ K₁ : Web) :
    Equivalence (DottedFoam.IsIsotopic (K₀ := K₀) (K₁ := K₁)) where
  refl F := isIsotopic_iff.2 ⟨_, _, isSlabFamily_id, fun _ _ => rfl, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl⟩
  symm {F F'} hi := by
    obtain ⟨h, k, H, h0, hC, hD⟩ := isIsotopic_iff.1 hi
    refine isIsotopic_iff.2 ⟨_, _, isSlabFamily_reverse H, fun q hq => ?_, fun q hq => ?_,
      fun q hq => ?_⟩
    · simp only [sub_zero, H.right_inv 1 q hq]
    · simp only [sub_self, h0 _ (H.mapsTo_right 1 q hq)]
      rw [← hC _ (H.mapsTo_right 1 q hq), H.right_inv 1 q hq]
    · simp only [sub_self, h0 _ (H.mapsTo_right 1 q hq)]
      rw [← hD _ (H.mapsTo_right 1 q hq), H.right_inv 1 q hq]
  trans {F F' F''} hi hi' := by
    obtain ⟨h, k, H, h0, hC, hD⟩ := isIsotopic_iff.1 hi
    obtain ⟨h', k', H', h0', hC', hD'⟩ := isIsotopic_iff.1 hi'
    exact isIsotopic_iff.2 ⟨_, _, isSlabFamily_comp H' H, fun q hq => by
        simp only [h0 q hq, h0' q hq],
      fun q hq => (hC' _ (H.mapsTo_left 1 q hq)).trans (hC q hq),
      fun q hq => (hD' _ (H.mapsTo_left 1 q hq)).trans (hD q hq)⟩

/-- **Isotopic foams have equally many dots.** -/
theorem ncard_dots_of_isIsotopic {F F' : DottedFoam K₀ K₁} (h : F.IsIsotopic F') :
    F.dots.ncard = F'.dots.ncard := by
  obtain ⟨g, k, -, -, hs, -, -, hD⟩ := h
  rw [← hD]
  refine (InjOn.ncard_image fun q hq r hr e => ?_).symm
  have e' := congrArg (fun y => k (1, y)) (show g (1, q) = g (1, r) from e)
  rwa [((hs 1).2.2 q (dots_subset_slab F hq)).1, ((hs 1).2.2 r (dots_subset_slab F hr)).1] at e'

/-- Without dots this is isotopy of foams. -/
theorem isIsotopic_iff_of_dots_eq_empty {F F' : DottedFoam K₀ K₁} (h : F.dots = ∅)
    (h' : F'.dots = ∅) : F.IsIsotopic F' ↔ F.foam.IsIsotopic F'.foam :=
  exists_congr fun g => exists_congr fun k => by simp [h, h']

/-- **The edge under a dot is kept by isotopies:** cylinders with a dot over different edges are not
isotopic. -/
theorem edge_eq_of_isIsotopic {K : Web} {F F' : DottedFoam K K} {e e' : K.Edge}
    (h : F.IsEdgeDot e) (h' : F'.IsEdgeDot e') (hi : F.IsIsotopic F') : e = e' := by
  obtain ⟨g, k, H, -, hC, hD⟩ := isIsotopic_iff.1 hi
  obtain ⟨hF, q, hq, hFd⟩ := h
  obtain ⟨hF', q', hq', hFd'⟩ := h'
  have hqs := dots_subset_slab F (hFd ▸ mem_singleton q)
  have hqi := F.isFacetPoint q (hFd ▸ mem_singleton q)
  have hgq : g (1, q) = q' := by
    rw [← mem_singleton_iff, ← hFd', hD q hqs, hFd]
    rfl
  -- on the way from `q` to the start of the cylinder the images stay over edges
  let γ : ℝ → Space := fun t => (g (1, (t, q.2))).2
  have hslab : ∀ t ∈ Icc 0 q.1, (t, q.2) ∈ Foam.slab := fun t ht =>
    ⟨⟨ht.1, ht.2.trans hqi.2.1.le⟩, mem_univ _⟩
  have hγ : ∀ t ∈ Icc 0 q.1, γ t ∈ K.carrier \ K.vertices := by
    intro t ht
    have hc : g (1, (t, q.2)) ∈ F'.foam.carrier := by
      rw [hC _ (hslab t ht), hF]
      exact ⟨(hslab t ht).1, (points_subset e hq).1⟩
    refine ⟨(hF' ▸ hc).2, fun hv => ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · rw [show γ 0 = q.2 by simp only [γ, H.fixed 1 _ (hslab 0 ht) (Or.inl rfl)]] at hv
      exact (points_subset e hq).2 hv
    · have hi : t ∈ Ioo (0 : ℝ) 1 := ⟨h0, ht.2.trans_lt hqi.2.1⟩
      obtain ⟨d, hd, hne, hm⟩ := cylinder_seam hv (mapsTo_inner H 1 (q := (t, q.2)) hi)
      exact not_hasLocalModel_facet_of_seam hd hne
        (hasLocalModel_of_isSlabFamily H 1 hC (q := (t, q.2)) hi (hF' ▸ hm))
        (hF ▸ cylinder_facet (points_subset e hq) hi)
  have hcont : ContinuousOn γ (Icc 0 q.1) :=
    continuous_snd.comp_continuousOn (H.smooth_left.continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ => ((1 : ℝ), (t, q.2))).continuousOn
      fun t ht => ⟨mem_univ _, hslab t ht⟩)
  have hpre := isPreconnected_Icc.image γ hcont
  have h0 : γ 0 = q.2 := by
    simp only [γ]
    rw [H.fixed 1 _ (hslab 0 ⟨le_rfl, hqi.1.le⟩) (Or.inl rfl)]
  have h1 : γ q.1 = q'.2 := congrArg Prod.snd hgq
  have hsub := hpre.subset_connectedComponentIn ⟨0, ⟨le_rfl, hqi.1.le⟩, h0⟩
    (image_subset_iff.2 hγ)
  have hm : q'.2 ∈ e.points := points_eq e hq ▸ hsub ⟨q.1, ⟨hqi.1.le, le_rfl⟩, h1⟩
  exact Subtype.ext ((points_eq e hm).trans (points_eq e' hq').symm)

/-- **A dot may be moved in time:** cylinders with one dot over the same point of a web are
isotopic. -/
theorem isIsotopic_edgeDot {K : Web} {e : K.Edge} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) {x : Space} (hx : x ∈ e.points) :
    (edgeDot e ht hx).IsIsotopic (edgeDot e ht' hx) := by
  obtain ⟨a, ha⟩ := exists_timeFlow_eq ht ht'
  have H := isSlabFamily_hurry a
  refine isIsotopic_iff.2 ⟨_, _, H, fun q _ => by simp [hurry, timeFlow], fun q hq =>
    and_congr_left fun _ => iff_of_true (timeFlow_mem hq.1 _) hq.1, fun q hq => ?_⟩
  have hq' : hurry a (1, (t, x)) = (t', x) := by simp only [hurry, one_mul, ha]
  change hurry a (1, q) = (t', x) ↔ q = (t, x)
  rw [← hq']
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have e' := congrArg (fun y => hurry (-a) (1, y)) e
  exact (H.left_inv 1 q hq).symm.trans (e'.trans (H.left_inv 1 (t, x)
    ⟨Ioo_subset_Icc_self ht, mem_univ _⟩))

/-- **On a circle a dot may be anywhere:** two cylinders on the round circle with one dot each are
isotopic. -/
theorem isIsotopic_circle {F F' : DottedFoam circle circle}
    {e e' : circle.Edge} (h : F.IsEdgeDot e) (h' : F'.IsEdgeDot e') : F.IsIsotopic F' := by
  obtain ⟨hF, ⟨t, x⟩, hx, hFd⟩ := h
  obtain ⟨hF', ⟨t', x'⟩, hx', hFd'⟩ := h'
  have ht := F.isFacetPoint _ (hFd ▸ mem_singleton _)
  have ht' := F'.isFacetPoint _ (hFd' ▸ mem_singleton _)
  obtain ⟨a, ha⟩ := exists_timeFlow_eq (t := t) (t' := t') ⟨ht.1, ht.2.1⟩ ⟨ht'.1, ht'.2.1⟩
  obtain ⟨θ, hθ⟩ := exists_spin_eq (points_subset e hx).1 (points_subset e' hx').1
  have H := isSlabFamily_comp (isSlabFamily_hurry a) (isSlabFamily_twist (θ / (t * (1 - t))))
  have hq : hurry a (1, twist (θ / (t * (1 - t))) (1, (t, x))) = (t', x') := by
    have h1 : t * (1 - t) ≠ 0 := mul_ne_zero ht.1.ne' (sub_ne_zero.2 ht.2.1.ne')
    simp only [hurry, twist, one_mul, div_mul_cancel₀ _ h1, ha, hθ]
  refine isIsotopic_iff.2 ⟨_, _, H, fun q _ => ?_, fun q hq => ?_, fun q hqs => ?_⟩
  · refine Prod.ext (by simp [hurry, twist, timeFlow]) (space_ext ?_ ?_ ?_) <;>
      simp [hurry, twist, spin]
  · rw [hF, hF']
    exact and_congr (iff_of_true (timeFlow_mem hq.1 _) hq.1) (spin_mem_circleSet _ _)
  · rw [hFd, hFd', mem_singleton_iff, mem_singleton_iff, ← hq]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have e' := congrArg (fun y => twist (-(θ / (t * (1 - t)))) (1, hurry (-a) (1, y))) e
    have h1 := H.left_inv 1 q hqs
    have h2 := H.left_inv 1 (t, x) ⟨⟨ht.1.le, ht.2.1.le⟩, mem_univ _⟩
    exact h1.symm.trans (e'.trans h2)

end FurtherTheorems.DottedFoams.DottedFoamSanity

end
