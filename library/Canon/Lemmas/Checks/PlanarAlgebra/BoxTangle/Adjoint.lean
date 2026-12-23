import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Words
import Canon.PlanarAlgebra.Star

/-!
# Adjoints of labelled tangles in the standard box

Jones reflects a labelled tangle in the horizontal line through the middle of the standard box and
replaces the labels by their adjoints. The list of slices of the tangle is reflected with it.

## Main definitions

* `PlanarAlgebra.LabelledBoxTangle.IsAdjoint`: a tangle is the adjoint of another one.

## Main results

* `Checks.BoxTangle.HasWord.adjoint`: the list of slices of the adjoint.
* `Checks.BoxTangle.exists_isAdjoint`: every list of slices has a drawing with an adjoint.

## See more

* V. F. R. Jones, *Planar algebras, I*, section 1, Positivity.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open ShadedPlanar (discs Slice)
open Checks.LabelledTangle
open scoped ContDiff ComplexConjugate

noncomputable section

universe u

namespace PlanarAlgebra

/-- The reflection of the plane in the line at half the height of the standard boxes. -/
def upsideDown : ℂ ≃ₜ ℂ :=
  Complex.conjCLE.toHomeomorph.trans (Homeomorph.addRight Complex.I)

/-- The tangle `T'` is the adjoint of `T`: it is `T` reflected in the horizontal line through the
middle of the standard box, with the adjoint labels. The marked points of a box are counted in the
opposite order, so that the first one was the last one before.

See more: jones-planar-algebras-i p.25 -/
structure LabelledBoxTangle.IsAdjoint {L : ℕ → Type u} {k : ℕ} [∀ k, Star (L k)]
    (T T' : LabelledBoxTangle L k) : Prop where
  strings : T'.strings = upsideDown '' T.strings
  boxes : ∃ σ : T.Boxes ≃ T'.Boxes, ∀ i,
    T'.boxLabel (σ i) = ⟨(T.boxLabel i).1, star (T.boxLabel i).2⟩ ∧
    T'.box (σ i) = upsideDown '' T.box i ∧
    ∀ (j : Fin (2 * T.size i.1)) (j' : Fin (2 * T'.size (σ i).1)), (j + j' + 1 : ℕ) =
      2 * T.size i.1 → T'.mark (σ i) j' = upsideDown (T.mark i j)

end PlanarAlgebra

namespace Checks.BoxTangle

/-! ### The reflection -/

/-- The reflection in coordinates. -/
theorem upsideDown_apply (z : ℂ) : upsideDown z = ⟨z.re, 1 - z.im⟩ :=
  Complex.ext (by simp [upsideDown]) (by simp [upsideDown]; ring)

/-- The real part of the reflected point. -/
theorem upsideDown_re (z : ℂ) : (upsideDown z).re = z.re := by rw [upsideDown_apply]

/-- The imaginary part of the reflected point. -/
theorem upsideDown_im (z : ℂ) : (upsideDown z).im = 1 - z.im := by rw [upsideDown_apply]

/-- The reflection is an involution. -/
theorem upsideDown_upsideDown (z : ℂ) : upsideDown (upsideDown z) = z :=
  Complex.ext (by simp [upsideDown_apply]) (by simp [upsideDown_apply])

/-- The points of a reflected set. -/
theorem mem_image_upsideDown {S : Set ℂ} {z : ℂ} : z ∈ upsideDown '' S ↔ upsideDown z ∈ S := by
  refine ⟨?_, fun h => ⟨_, h, upsideDown_upsideDown z⟩⟩
  rintro ⟨w, hw, rfl⟩
  rwa [upsideDown_upsideDown]

/-- A set that is reflected twice. -/
theorem image_upsideDown_image (S : Set ℂ) : upsideDown '' (upsideDown '' S) = S :=
  ext fun z => by rw [mem_image_upsideDown, mem_image_upsideDown, upsideDown_upsideDown]

/-- The standard boxes are symmetric. -/
theorem upsideDown_mem_standardBox {m : ℕ} {z : ℂ} :
    upsideDown z ∈ standardBox m ↔ z ∈ standardBox m := by
  simp only [standardBox, mem_ofPred_eq, upsideDown_re, upsideDown_im, mem_Icc]
  constructor <;> rintro ⟨h, h1, h2⟩ <;> exact ⟨h, by linarith, by linarith⟩

/-- The reflected standard box. -/
theorem image_upsideDown_standardBox (m : ℕ) : upsideDown '' standardBox m = standardBox m :=
  ext fun _ => mem_image_upsideDown.trans upsideDown_mem_standardBox

/-- The reflection reverses the order of the marked points. -/
theorem upsideDown_standardBoxMark {m : ℕ} {i j : Fin (2 * m)} (h : (i + j + 1 : ℕ) = 2 * m) :
    upsideDown (standardBoxMark m i) = standardBoxMark m j := by
  rw [upsideDown_apply, standardBoxMark, standardBoxMark]
  by_cases hi : (i : ℕ) < m
  · rw [if_pos hi, if_neg (by omega), show 2 * m - (j : ℕ) = i + 1 by omega]
    simp
  · rw [if_neg hi, if_pos (by omega), show 2 * m - (i : ℕ) = j + 1 by omega]
    simp

/-- The map `φ` between two reflections. -/
def reflected (φ : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ :=
  (upsideDown.trans φ).trans upsideDown

/-- The image of a set under a reflected map. -/
theorem image_reflected (φ : ℂ ≃ₜ ℂ) (S : Set ℂ) :
    reflected φ '' S = upsideDown '' (φ '' (upsideDown '' S)) := by
  rw [image_image, image_image]
  rfl

/-- Reflected diffeomorphisms preserve the orientation. -/
theorem isOrientedDiffeo_reflected {φ : ℂ ≃ₜ ℂ} (h : IsOrientedDiffeo φ) :
    IsOrientedDiffeo (reflected φ) := by
  have hr : ContDiff ℝ ∞ upsideDown := Complex.conjCLE.contDiff.add contDiff_const
  have hr' : ∀ z, HasFDerivAt upsideDown (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := fun z =>
    Complex.conjCLE.hasFDerivAt.add_const _
  have hs : (upsideDown.symm : ℂ → ℂ) = upsideDown := funext fun z =>
    upsideDown.symm_apply_eq.2 (upsideDown_upsideDown z).symm
  refine ⟨hr.comp (h.1.comp hr), ?_, fun z => ?_⟩
  · change ContDiff ℝ ∞ fun z => upsideDown.symm (φ.symm (upsideDown.symm z))
    rw [hs]
    exact hr.comp (h.2.1.comp hr)
  · have h1 : HasFDerivAt (reflected φ) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        ((fderiv ℝ φ (upsideDown z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))) z :=
      (hr' _).comp z (((h.1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z (hr' z))
    rw [h1.fderiv]
    have h2 := h.2.2 (upsideDown z)
    have h3 : LinearMap.det (Complex.conjCLE : ℂ →ₗ[ℝ] ℂ) = -1 := Complex.det_conjAe
    change 0 < LinearMap.det ((Complex.conjCLE : ℂ →ₗ[ℝ] ℂ) ∘ₗ
      ((fderiv ℝ φ (upsideDown z) : ℂ →ₗ[ℝ] ℂ) ∘ₗ (Complex.conjCLE : ℂ →ₗ[ℝ] ℂ)))
    rw [LinearMap.det_comp, LinearMap.det_comp, h3]
    linarith

variable {L : ℕ → Type u} {k : ℕ} {T T' T₁ T₁' : LabelledBoxTangle L k}
  {w : List (PlanarAlgebraB.Slice L)} {ι : Type} {f : ι → Sigma L} {c : ι → ℂ ≃ₜ ℂ} {A : Set ℂ}

/-- Reflected isotopies fix the boundary of the standard box. -/
theorem isBoxIsotopy_reflected {Φ : ℝ → ℂ ≃ₜ ℂ} (h : IsBoxIsotopy k Φ) :
    IsBoxIsotopy k fun t => reflected (Φ t) where
  smooth := by
    have hr : ContDiff ℝ ∞ upsideDown := Complex.conjCLE.contDiff.add contDiff_const
    exact hr.comp (h.smooth.comp (contDiff_fst.prodMk (hr.comp contDiff_snd)))
  diffeo t := isOrientedDiffeo_reflected (h.diffeo t)
  zero z := (congrArg _ (h.zero _)).trans (upsideDown_upsideDown z)
  boundary t z hz := by
    refine (congrArg _ (h.boundary t _ ?_)).trans (upsideDown_upsideDown z)
    rw [← mem_image_upsideDown, upsideDown.image_frontier, image_upsideDown_standardBox]
    exact hz

/-! ### Adjoint tangles -/

section Adjoint

variable [∀ k, Star (L k)]

/-- The adjoint labels. -/
def starLabel (f : ι → Sigma L) (i : ι) : Sigma L := ⟨(f i).1, star (f i).2⟩

/-- The adjoint of a tangle consists of its reflected parts. -/
theorem IsAdjoint.consistsOf_iff (h : ConsistsOf T f c A) : T.IsAdjoint T' ↔
    ConsistsOf T' (starLabel f) (fun i => reflected (c i)) (upsideDown '' A) := by
  obtain ⟨rfl, τ, hτ⟩ := h
  have key : ∀ i i', (T'.boxLabel i' = ⟨(T.boxLabel (τ i)).1, star (T.boxLabel (τ i)).2⟩ ∧
      T'.box i' = upsideDown '' T.box (τ i) ∧
      ∀ (j : Fin (2 * T.size (τ i).1)) (j' : Fin (2 * T'.size i'.1)), (j + j' + 1 : ℕ) =
        2 * T.size (τ i).1 → T'.mark i' j' = upsideDown (T.mark (τ i) j)) ↔
      IsBoxOf T' i' (starLabel f i) (reflected (c i)) := by
    intro i i'
    obtain ⟨h1, h2, h3⟩ := hτ i
    have hs : T.size (τ i).1 = (f i).1 := congrArg Sigma.fst h1
    rw [IsBoxOf, starLabel, h1, h2]
    refine and_congr_right fun h4 => and_congr ?_ ⟨fun h j j' hj => ?_, fun h j j' hj => ?_⟩
    · rw [image_reflected, image_upsideDown_standardBox]
    · have h5 : (j' : ℕ) < 2 * (f i).1 := hj ▸ j.2
      have h6 := h (j.rev.cast (by rw [hs])) j' (by simp [hs, ← hj, Fin.val_rev]; omega)
      rw [h6, h3 j.rev (j.rev.cast (by rw [hs])) rfl]
      exact congrArg _ (congrArg _ (upsideDown_standardBoxMark (by simp [Fin.val_rev]; omega)).symm)
    · have hs' : T'.size i'.1 = (f i).1 := congrArg Sigma.fst h4
      rw [h (j'.cast (by rw [hs'])) j' rfl, h3 (j.cast (by rw [hs])) j rfl]
      exact congrArg (fun z => upsideDown (c i z)) (upsideDown_standardBoxMark
        (i := j'.cast (by rw [hs'])) (j := j.cast (by rw [hs])) (by simp; omega))
  constructor
  · rintro ⟨h2, σ, h3⟩
    exact ⟨h2, τ.trans σ, fun i => (key i _).1 (h3 (τ i))⟩
  · rintro ⟨h2, σ, h3⟩
    refine ⟨h2, τ.symm.trans σ, fun i => ?_⟩
    obtain ⟨i, rfl⟩ := τ.surjective i
    rw [Equiv.trans_apply, τ.symm_apply_apply]
    exact (key i _).2 (h3 i)

/-- **Adjoints of isotopic tangles are isotopic.** -/
theorem IsAdjoint.isotopic (h : T.IsAdjoint T') (h₁ : T₁.IsAdjoint T₁') (hT : T.Isotopic T₁) :
    T'.Isotopic T₁' := by
  obtain ⟨Φ, hΦ, h1⟩ := (ConsistsOf.self T).exists_of_isotopic hT
  refine ((IsAdjoint.consistsOf_iff (.self T)).1 h).isotopic
    ((IsAdjoint.consistsOf_iff h1).1 h₁) (isBoxIsotopy_reflected hΦ) ?_ (fun i => ?_) fun i j => ?_
  · rw [image_reflected, image_upsideDown_image]
  · rw [image_reflected, image_reflected, image_reflected, image_upsideDown_image,
      ← image_comp (Φ 1)]
    rfl
  · exact congrArg (fun z => upsideDown (Φ 1 z)) (upsideDown_upsideDown _)

end Adjoint

/-! ### Reflected drawings -/

/-- A slice that is turned upside down. -/
def upend : Slice ι → Slice ι
  | .min p => .max p
  | .max p => .min p
  | .disc p i => .disc p i

variable {m : ι → ℕ} {v : ι → ℂ} {l : ι → ℝ} {s t r : ℝ} {B C : Set ℝ} {x : List (Slice ι)}
  {S : Set ℂ} {z : ℂ}

/-- The rays from the centre of a box to its marked points are symmetric. -/
theorem conj_mem_cross {m : ℕ} {w : ℂ} : conj w ∈ cross m ↔ w ∈ cross m := by
  have key : ∀ w, w ∈ cross m → conj w ∈ cross m := by
    rintro w (rfl | hw)
    · exact .inl (map_zero _)
    · obtain ⟨j, t, ht, h⟩ := mem_iUnion.1 hw
      refine .inr (mem_iUnion.2 ⟨j.rev, t, ht, ?_⟩)
      rw [← upsideDown_standardBoxMark (i := j) (by simp [Fin.val_rev]; omega)]
      replace h := congrArg upsideDown h
      rw [upsideDown_apply, upsideDown_apply] at *
      refine Complex.ext ?_ ?_
      · simpa [centre] using congrArg Complex.re h
      · have := congrArg Complex.im h
        simp [centre] at this ⊢
        linarith
  exact ⟨fun h => by simpa using key _ h, key w⟩

/-- The strings on the left stay on the left. -/
theorem leftCount_upsideDown : leftCount (upsideDown '' S) (upsideDown z) = leftCount S z := by
  rw [leftCount, leftCount, ← ncard_image_of_injective {w ∈ S | _} upsideDown.injective]
  congr 1
  ext w
  rw [mem_image_upsideDown, mem_ofPred_eq, mem_ofPred_eq, mem_image_upsideDown, upsideDown_re,
    upsideDown_im, upsideDown_im, upsideDown_re]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor <;> intro <;> linarith

/-- The neighbourhoods of a reflected point. -/
theorem eventually_upsideDown {p : ℂ → Prop} (h : ∀ᶠ w in 𝓝 z, p w) :
    ∀ᶠ w in 𝓝 (upsideDown z), p (upsideDown w) := by
  rw [← upsideDown.map_nhds_eq, eventually_map]
  simpa only [upsideDown_upsideDown] using h

/-- A string that goes up and down does so after the reflection. -/
theorem isRegularAt_upsideDown (h : IsRegularAt S z) :
    IsRegularAt (upsideDown '' S) (upsideDown z) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨fun y => g (1 - y), hg.comp (contDiff_const.sub contDiff_id), ?_⟩
  filter_upwards [eventually_upsideDown h] with w hw
  rw [mem_image_upsideDown, hw, upsideDown_re, upsideDown_im]

/-- A minimum becomes a maximum. -/
theorem isMaxAt_upsideDown (h : IsMinAt S z) : IsMaxAt (upsideDown '' S) (upsideDown z) := by
  obtain ⟨g, hg, h1, h2, h⟩ := h
  refine ⟨fun y => 1 - g y, contDiff_const.sub hg, ?_, ?_, ?_⟩
  · simp [upsideDown_re, h1]
  · simpa [upsideDown_re, deriv_const_sub] using h2
  · filter_upwards [eventually_upsideDown h] with w hw
    rw [mem_image_upsideDown, hw, upsideDown_re, upsideDown_im]
    constructor <;> intro <;> linarith

/-- A maximum becomes a minimum. -/
theorem isMinAt_upsideDown (h : IsMaxAt S z) : IsMinAt (upsideDown '' S) (upsideDown z) := by
  obtain ⟨g, hg, h1, h2, h⟩ := h
  refine ⟨fun y => 1 - g y, contDiff_const.sub hg, ?_, ?_, ?_⟩
  · simp [upsideDown_re, h1]
  · simpa [upsideDown_re, deriv_const_sub] using h2
  · filter_upwards [eventually_upsideDown h] with w hw
    rw [mem_image_upsideDown, hw, upsideDown_re, upsideDown_im]
    constructor <;> intro <;> linarith

/-- The difference of two reflected points. -/
theorem upsideDown_sub (z z' : ℂ) : upsideDown z - upsideDown z' = conj (z - z') :=
  Complex.ext (by simp [upsideDown_apply]) (by simp [upsideDown_apply]; ring)

/-- The events of a reflected drawing. -/
theorem isUprightEvent_upend {g : Slice ι} (h : IsUprightEvent m v S g z) :
    IsUprightEvent m (fun i => upsideDown (v i)) (upsideDown '' S) (upend g) (upsideDown z) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨mem_image_of_mem _ h1, ?_, ?_⟩
  · rw [leftCount_upsideDown, h2]
    cases g <;> rfl
  · cases g with
    | min p => exact isMaxAt_upsideDown h3
    | max p => exact isMinAt_upsideDown h3
    | disc p i =>
      refine ⟨congrArg _ h3.1, ?_⟩
      filter_upwards [eventually_upsideDown h3.2] with w hw
      rw [mem_image_upsideDown, hw, ← conj_mem_cross, ← upsideDown_sub, upsideDown_upsideDown]

/-- A reflected drawing is one of the reflected list of slices. -/
theorem isUprightDrawing_upend (h : IsUprightDrawing m v s t r B x C S) :
    IsUprightDrawing m (fun i => upsideDown (v i)) (1 - t) (1 - s) r C (x.map upend).reverse B
      (upsideDown '' S) := by
  obtain ⟨e, h1, h2, h3⟩ := h.events
  refine ⟨upsideDown.isClosed_image.2 h.isClosed, ?_, fun z hz => ?_, fun z hz => ?_,
    (e.map upsideDown).reverse, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [upsideDown_re]
    exact h.abs_re_lt z hz
  · rw [mem_image_upsideDown, h.above _ (by rw [upsideDown_im]; linarith), upsideDown_re]
  · rw [mem_image_upsideDown, h.below _ (by rw [upsideDown_im]; linarith), upsideDown_re]
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine h1.imp fun hab => ?_
    rw [upsideDown_im, upsideDown_im]
    linarith
  · rw [List.forall₂_reverse_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h2.imp fun _ _ => isUprightEvent_upend
  · rintro _ ⟨z, hz, rfl⟩
    exact (h3 z hz).imp (fun h => List.mem_reverse.2 (List.mem_map_of_mem h)) isRegularAt_upsideDown

/-- **A reflected drawing in the standard box** is one of the reflected list of slices. -/
theorem isUprightBoxDrawing_upend {m : ι → ℕ} (h : IsUprightBoxDrawing m k x v l S) :
    IsUprightBoxDrawing m k (x.map upend).reverse (fun i => upsideDown (v i)) l
      (upsideDown '' S) := by
  have hb : ∀ a b ρ, upsideDown a ∈ closedBall b ρ ↔ a ∈ closedBall (upsideDown b) ρ := by
    intro a b ρ
    rw [mem_closedBall, mem_closedBall, Complex.dist_eq, Complex.dist_eq,
      ← upsideDown_upsideDown b, upsideDown_sub, upsideDown_upsideDown, Complex.norm_conj]
  have ha : ∀ (a : ℝ) z, upsideDown (z - a) = upsideDown z - a := fun a z =>
    Complex.ext (by simp [upsideDown_apply]) (by simp [upsideDown_apply])
  refine ⟨?_, h.pos, fun i z hz => ?_, fun i j hij => ?_, fun i z hz => ?_⟩
  · obtain ⟨δ, hδ, h1⟩ := h.isDrawing
    have h2 := isUprightDrawing_upend h1
    rw [sub_sub_cancel, image_image] at h2
    simp only [ha] at h2
    exact ⟨δ, hδ, by rwa [image_image]⟩
  · have h1 := h.subset i ((hb _ _ _).2 hz)
    rw [mem_interior_standardBox, upsideDown_re, upsideDown_im] at h1
    exact mem_interior_standardBox.2 ⟨h1.1, by linarith [h1.2.2], by linarith [h1.2.1]⟩
  · refine disjoint_left.2 fun z hz hz' => disjoint_left.1 (h.disjoint hij) ((hb _ _ _).2 hz)
      ((hb _ _ _).2 hz')
  · rw [mem_image_upsideDown, h.mem_iff i _ ((hb _ _ _).2 hz), ← conj_mem_cross, ← upsideDown_sub,
      upsideDown_upsideDown]

/-! ### The list of slices of the adjoint -/

variable [∀ k, Star (L k)]

/-- The labels of a reflected list of slices are replaced by their adjoints. -/
theorem label_upend (f : ι → Sigma L) (x : List (Slice ι)) :
    label (starLabel f) (x.map upend).reverse = PlanarAlgebraB.starWord (label f x) := by
  rw [label, label, PlanarAlgebraB.starWord, List.map_reverse, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun g _ => ?_)
  cases g <;> rfl

/-- The boxes of a reflected list of slices come in the opposite order. -/
theorem discs_upend (x : List (Slice ι)) : discs (x.map upend).reverse = (discs x).reverse := by
  rw [discs, discs, List.filterMap_reverse, List.filterMap_map]
  refine congrArg _ (List.filterMap_congr fun g _ => ?_)
  cases g <;> rfl

/-- **Every list of slices has a drawing with an adjoint**, which is a drawing of the reflected
list. -/
theorem exists_isAdjoint (hw : PlanarAlgebraB.Valid false k w k) : ∃ T T' : LabelledBoxTangle L k,
    IsDrawnAs T w ∧ IsDrawnAs T' (PlanarAlgebraB.starWord w) ∧ T.IsAdjoint T' := by
  obtain ⟨n, f, x, rfl, hxd, hxm⟩ := exists_label_eq w
  obtain ⟨v, l, S, hS⟩ := exists_isUprightBoxDrawing hw hxd hxm
  obtain ⟨T, c, hT, hc⟩ := hS.exists_consistsOf hw hxm
  have hS' := isUprightBoxDrawing_upend hS
  have hxd' : (discs (x.map upend).reverse).Nodup := discs_upend x ▸ List.nodup_reverse.2 hxd
  have hxm' : ∀ i, i ∈ discs (x.map upend).reverse := fun i =>
    discs_upend x ▸ List.mem_reverse.2 (hxm i)
  obtain ⟨T', c', hT', hc'⟩ := IsUprightBoxDrawing.exists_consistsOf (f := starLabel f) hS'
    ((label_upend f x).symm ▸ hw.star) hxm'
  refine ⟨T, T', hT.isDrawnAs hS hc hxd hxm, label_upend f x ▸ hT'.isDrawnAs hS' hc' hxd' hxm',
    (IsAdjoint.consistsOf_iff hT).2 ?_⟩
  have hcc : ∀ i, ∀ z ∈ standardBox (f i).1, reflected (c i) z = c' i z := fun i z hz => by
    refine Eq.trans ?_ (hc' i z hz).symm
    change upsideDown (c i (upsideDown z)) = _
    rw [hc i _ (upsideDown_mem_standardBox.2 hz)]
    refine Complex.ext ?_ ?_ <;> simp [upsideDown_apply, starLabel, centre]
    ring
  convert hT'.congr (c' := fun i => reflected (c i)) (fun i => image_congr (hcc i))
    fun i j => hcc i _ (standardBoxMark_mem j) using 1
  ext z
  have h1 : ∀ i, upsideDown z ∈ c i '' interior (standardBox (f i).1) ↔
      z ∈ c' i '' interior (standardBox (f i).1) := fun i => by
    rw [← mem_image_upsideDown, ← image_congr fun z hz => hcc i z (interior_subset hz),
      image_reflected, upsideDown.image_interior, image_upsideDown_standardBox]
  simp only [mem_image_upsideDown, mem_ofPred_eq, mem_inter_iff, upsideDown_mem_standardBox, h1]
  rfl

/-- **The adjoint of a tangle belongs to the reflected list of slices.** -/
theorem HasWord.adjoint (h : HasWord T w) (hw : PlanarAlgebraB.Valid false k w k)
    (h' : T.IsAdjoint T') : HasWord T' (PlanarAlgebraB.starWord w) :=
  let ⟨_, _, h1, h2, h3⟩ := exists_isAdjoint hw
  ⟨_, IsAdjoint.isotopic h' h3 (h.isotopic ⟨_, .refl _, h1⟩ hw), h2⟩

end Checks.BoxTangle

end
