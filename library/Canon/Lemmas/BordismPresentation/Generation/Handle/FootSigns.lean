/-
The two feet of a handle of index one have opposite orientations.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.BoxChart
import Canon.Lemmas.BordismPresentation.Generation.Handle.Collared
import Mathlib.LinearAlgebra.Determinant

/-!
# The feet of a handle of index one

The injective map of a box of space which runs up the cylinder over the first foot, along the
solid cylinder and down the cylinder over the second foot has one local sign; near its two ends it
is the map of a cylinder over a disc, the second time after a reflection of space.  So the two
feet are not both positive discs of the incoming end.

## Main results

* `BordismPresentation.Handle.IsOneHandle.not_preservesAt_both`: the feet are not both positive.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Filter Metric BordismB Manifold

noncomputable section

namespace BordismPresentation.Handle

/-- The reflection of space in the first coordinate. -/
def boxFlip : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearEquiv.ofInvolutive
    { toFun := fun x => boxPoint (-x 0) (boxTail x)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [boxPoint, boxTail]; ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [boxPoint, boxTail] }
    fun x => by simp).toContinuousLinearEquiv

/-- The reflection reverses space. -/
theorem det_boxFlip_neg : LinearMap.det boxFlip.toLinearEquiv.toLinearMap < 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, boxFlip, boxPoint, boxTail, EuclideanSpace.basisFun_apply]

/-- The reflection after a shift, in coordinates. -/
theorem boxFlip_add (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boxFlip x + boxPoint a 0 = boxPoint (a - x 0) (boxTail x) := by
  ext i; fin_cases i <;> simp [boxFlip, boxPoint, boxTail]; ring

variable {L L' : ClosedOrientedManifold 2} {W : BordismB L L'}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}

/-- The feet of a handle of index one are not both positive at their centres. -/
theorem IsOneHandle.not_preservesAt_both (hW : IsOneHandle W d) :
    ¬((Manifold.Orientation.euclidean 2).PreservesAt L.orientation (d false) 0 ∧
      (Manifold.Orientation.euclidean 2).PreservesAt L.orientation (d true) 0) := by
  rintro ⟨hf, ht⟩
  have hd := hW.1
  obtain ⟨c, h, hcc, hci, hhc, hhi, h0, h1, hm, hcol⟩ := hW.exists_collared
  obtain ⟨s, hs⟩ := exists_sign_box hcol
  let g : Bool → EuclideanSpace ℝ (Fin 3) → W.carrier := fun i x =>
    c (d i (boxTail x), projIcc 0 1 zero_le_one (x 0))
  have hsign : ∀ i, W.orientation.HasLocalSign (g i) (boxPoint (1 / 4) 0) s := fun i => by
    cases i
    exacts [hs _ (hd.isLocalDiffeomorph _) hf, hs _ (hd.isLocalDiffeomorph _) ht]
  -- the map of the long box
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {x | ‖boxTail x‖ < 1 ∧ x 0 ∈ Ioo (0 : ℝ) 3}
  have hx0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have hU : IsOpen U :=
    (isOpen_lt boxTail.continuous.norm continuous_const).inter (isOpen_Ioo.preimage hx0)
  have hUc : IsPreconnected U := by
    have : U = boxTail ⁻¹' ball 0 1 ∩
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) ⁻¹' Ioo (0 : ℝ) 3 := by
      ext x
      simp [U]
    rw [this]
    exact (((convex_ball _ _).linear_preimage boxTail.toLinearMap).inter
      ((convex_Ioo _ _).linear_preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap)).isPreconnected
  let hext : ℝ × EuclideanSpace ℝ (Fin 2) → W.carrier :=
    Function.extend (fun q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      ((q.1 : ℝ), (q.2 : EuclideanSpace ℝ (Fin 2)))) h fun _ => c (d false 0, 0)
  have hval : ∀ q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      hext ((q.1 : ℝ), (q.2 : EuclideanSpace ℝ (Fin 2))) = h q := fun q =>
    Injective.extend_apply (f := fun q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      ((q.1 : ℝ), (q.2 : EuclideanSpace ℝ (Fin 2)))) (fun a b e => Prod.ext
      (Subtype.ext (Prod.ext_iff.1 e).1) (Subtype.ext (Prod.ext_iff.1 e).2)) _ _ q
  have hextc : ContinuousOn hext (Icc 0 1 ×ˢ closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hhc.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
      fun q => q.2.1).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk
        fun q => q.2.2))).congr fun q => (hval (⟨_, q.2.1⟩, ⟨_, q.2.2⟩)).symm
  let R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    boxFlip x + boxPoint 3 0
  let f : EuclideanSpace ℝ (Fin 3) → W.carrier := fun x =>
    if x 0 ≤ 1 then g false x else if x 0 ≤ 2 then hext (x 0 - 1, boxTail x) else g true (R x)
  have hgc : ∀ i, Continuous (g i) := fun i => hcc.comp
    (((hd.isLocalDiffeomorph i).contMDiff.continuous.comp boxTail.continuous).prodMk
      (continuous_projIcc.comp hx0))
  have hRc : Continuous R := boxFlip.continuous.add continuous_const
  have hball : ∀ x ∈ U, boxTail x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x hx =>
    mem_closedBall_zero_iff.2 hx.1.le
  have hgtrue : ∀ x, g true (R x) =
      c (d true (boxTail x), projIcc 0 1 zero_le_one (3 - x 0)) := fun x => by
    simp [g, R, boxFlip_add]
  have hglue1 : ∀ x ∈ U, x 0 = 1 → g false x = hext (x 0 - 1, boxTail x) := fun x hx e => by
    have e' : x 0 - 1 = ((0 : I) : ℝ) := by simp [e]
    rw [e', hval (0, ⟨boxTail x, hball x hx⟩), h0]
    simp [g, e]
  have hglue2 : ∀ x ∈ U, x 0 = 2 → hext (x 0 - 1, boxTail x) = g true (R x) := fun x hx e => by
    have e' : x 0 - 1 = ((1 : I) : ℝ) := by rw [e]; norm_num
    rw [e', hval (1, ⟨boxTail x, hball x hx⟩), h1, hgtrue, e]
    norm_num
  have hfc : ContinuousOn f U := by
    refine ContinuousOn.if (fun x hx => ?_) (hgc false).continuousOn ?_
    · have : x 0 = 1 := frontier_le_subset_eq hx0 continuous_const hx.2
      rw [if_pos (by linarith)]
      exact hglue1 x hx.1 this
    · have hcl : closure {x : EuclideanSpace ℝ (Fin 3) | ¬x 0 ≤ 1} ⊆ {x | 1 ≤ x 0} :=
        closure_minimal (fun x hx => le_of_lt (not_le.1 hx)) (isClosed_le continuous_const hx0)
      refine ContinuousOn.if (fun x hx => hglue2 x hx.1.1
        (frontier_le_subset_eq hx0 continuous_const hx.2)) ?_
        ((hgc true).comp hRc).continuousOn
      refine hextc.comp ((hx0.sub continuous_const).prodMk boxTail.continuous).continuousOn
        fun x hx => ⟨⟨?_, ?_⟩, hball x hx.1.1⟩
      · linarith [show 1 ≤ x 0 from hcl hx.1.2]
      · have h2 : closure {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 2} ⊆ {y | y 0 ≤ 2} :=
          (isClosed_le hx0 continuous_const).closure_subset
        linarith [show x 0 ≤ 2 from h2 hx.2]
  -- the values of the three pieces
  have hfalse : ∀ x ∈ U, x 0 ≤ 1 →
      ∃ t : I, f x = c (d false (boxTail x), t) ∧ (t : ℝ) = x 0 := by
    intro x hx hx1
    refine ⟨⟨x 0, hx.2.1.le, hx1⟩, ?_, rfl⟩
    simp only [f, if_pos hx1, g,
      projIcc_of_mem _ (show x 0 ∈ Icc (0 : ℝ) 1 from ⟨hx.2.1.le, hx1⟩)]
  have hmid : ∀ x ∈ U, 1 < x 0 → x 0 ≤ 2 →
      ∃ q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        f x = h q ∧ (q.1 : ℝ) = x 0 - 1 ∧ (q.2 : EuclideanSpace ℝ (Fin 2)) = boxTail x := by
    intro x hx h1x h2x
    refine ⟨(⟨x 0 - 1, by linarith, by linarith⟩, ⟨boxTail x, hball x hx⟩), ?_, rfl, rfl⟩
    simp only [f, if_neg (not_le.2 h1x), if_pos h2x]
    exact hval (⟨x 0 - 1, by linarith, by linarith⟩, ⟨boxTail x, hball x hx⟩)
  have htrue : ∀ x ∈ U, 2 < x 0 →
      ∃ t : I, f x = c (d true (boxTail x), t) ∧ (t : ℝ) = 3 - x 0 := by
    intro x hx hx2
    have hm' : 3 - x 0 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2.2], by linarith⟩
    refine ⟨⟨3 - x 0, hm'⟩, ?_, rfl⟩
    simp only [f, if_neg (not_le.2 (show 1 < x 0 by linarith)), if_neg (not_le.2 hx2), hgtrue,
      projIcc_of_mem _ hm']
  have hdinj : ∀ i j z w, d i z = d j w → i = j ∧ z = w := fun i j z w e =>
    Prod.ext_iff.1 (@hd.injective (i, z) (j, w) e)
  have hxe : ∀ x y : EuclideanSpace ℝ (Fin 3), boxTail x = boxTail y → x 0 = y 0 → x = y :=
    fun x y e e0 => by rw [← boxPoint_boxTail x, ← boxPoint_boxTail y, e, e0]
  -- a point of the middle piece is no other point
  have hsep : ∀ x ∈ U, ∀ y ∈ U, (x 0 ≤ 1 ∨ 2 < x 0) → 1 < y 0 → y 0 ≤ 2 → f x ≠ f y := by
    intro x hx y hy hxr hy1 hy2 e
    obtain ⟨q, hq, hq1, hq2⟩ := hmid y hy hy1 hy2
    have hne0 : q.1 ≠ 0 := fun e0 => by rw [e0, Icc.coe_zero] at hq1; linarith
    have hq_mem : h q ∈ range c := by
      rcases hxr with hx1 | hx2
      · obtain ⟨t, ht, -⟩ := hfalse x hx hx1
        exact ⟨_, ht.symm.trans (e.trans hq)⟩
      · obtain ⟨t, ht, -⟩ := htrue x hx hx2
        exact ⟨_, ht.symm.trans (e.trans hq)⟩
    have hq1' : q.1 = 1 := (hm q hq_mem).resolve_left hne0
    have hv : f y = c (d true (q.2 : EuclideanSpace ℝ (Fin 2)), 1) := by
      rw [hq, ← h1 q.2, ← hq1']
    rw [hv] at e
    rcases hxr with hx1 | hx2
    · obtain ⟨t, ht, -⟩ := hfalse x hx hx1
      rw [ht] at e
      exact Bool.false_ne_true (hdinj _ _ _ _ (congrArg Prod.fst (hci e))).1
    · obtain ⟨t, ht, ht'⟩ := htrue x hx hx2
      rw [ht] at e
      have : (t : ℝ) = 1 := congrArg Subtype.val (congrArg Prod.snd (hci e))
      linarith
  have hfi : InjOn f U := by
    intro x hx y hy e
    rcases le_or_gt (x 0) 1 with hx1 | hx1
    · obtain ⟨t, ht, ht'⟩ := hfalse x hx hx1
      rcases le_or_gt (y 0) 1 with hy1 | hy1
      · obtain ⟨t', hu, hu'⟩ := hfalse y hy hy1
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hci (ht.symm.trans (e.trans hu)))
        exact hxe x y (hdinj _ _ _ _ e1).2 (ht'.symm.trans ((congrArg Subtype.val e2).trans hu'))
      rcases le_or_gt (y 0) 2 with hy2 | hy2
      · exact absurd e (hsep x hx y hy (.inl hx1) hy1 hy2)
      · obtain ⟨t', hu, -⟩ := htrue y hy hy2
        exact absurd (hdinj _ _ _ _ (congrArg Prod.fst (hci (ht.symm.trans (e.trans hu))))).1
          Bool.false_ne_true
    rcases le_or_gt (x 0) 2 with hx2 | hx2
    · rcases le_or_gt (y 0) 1 with hy1 | hy1
      · exact absurd e.symm (hsep y hy x hx (.inl hy1) hx1 hx2)
      rcases le_or_gt (y 0) 2 with hy2 | hy2
      · obtain ⟨q, hq, hq1, hq2⟩ := hmid x hx hx1 hx2
        obtain ⟨q', hu, hu1, hu2⟩ := hmid y hy hy1 hy2
        obtain rfl := hhi (hq.symm.trans (e.trans hu))
        exact hxe x y (hq2.symm.trans hu2) (by linarith)
      · exact absurd e.symm (hsep y hy x hx (.inr hy2) hx1 hx2)
    · obtain ⟨t, ht, ht'⟩ := htrue x hx hx2
      rcases le_or_gt (y 0) 1 with hy1 | hy1
      · obtain ⟨t', hu, -⟩ := hfalse y hy hy1
        exact absurd (hdinj _ _ _ _ (congrArg Prod.fst (hci (hu.symm.trans (e.symm.trans ht))))).1
          Bool.false_ne_true
      rcases le_or_gt (y 0) 2 with hy2 | hy2
      · exact absurd e (hsep x hx y hy (.inr hx2) hy1 hy2)
      · obtain ⟨t', hu, hu'⟩ := htrue y hy hy2
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hci (ht.symm.trans (e.trans hu)))
        refine hxe x y (hdinj _ _ _ _ e1).2 ?_
        have := congrArg Subtype.val e2
        linarith
  -- the signs at the two ends
  set p₀ := boxPoint (1 / 4) 0 with hp₀
  set p₁ := boxPoint (11 / 4) 0 with hp₁
  have hp₀U : p₀ ∈ U := by
    refine ⟨by simp [hp₀], by simp [hp₀], by simp [hp₀]; norm_num⟩
  have hp₁U : p₁ ∈ U := by
    refine ⟨by simp [hp₁], by simp [hp₁], by simp [hp₁]; norm_num⟩
  have hs₀ : W.orientation.HasLocalSign f p₀ s := by
    refine (hsign false).congr ?_
    filter_upwards [(isOpen_Iio.preimage hx0).mem_nhds
      (show p₀ 0 ∈ Iio (1 : ℝ) by simp [hp₀]; norm_num)] with x hx
    exact (if_pos (le_of_lt hx)).symm
  have hs₁ : W.orientation.HasLocalSign f p₁ (-1 * s) := by
    have h' := hsign true
    have hp : boxFlip p₁ + boxPoint 3 0 = p₀ := by
      rw [boxFlip_add]
      simp [hp₁, hp₀]
      norm_num
    rw [← hp] at h'
    refine (h'.comp_linear_add boxFlip (boxPoint 3 0) (d := -1)
      (Or.inr ⟨rfl, det_boxFlip_neg⟩)).congr ?_
    filter_upwards [(isOpen_Ioi.preimage hx0).mem_nhds
      (show p₁ 0 ∈ Ioi (2 : ℝ) by simp [hp₁]; norm_num)] with x hx
    simp only [mem_preimage, mem_Ioi] at hx
    simp only [f, R, if_neg (not_le.2 (show 1 < x 0 by linarith)), if_neg (not_le.2 hx)]
  have heq := (hs₀.of_isPreconnected (by norm_num) hU hfc hfi hUc subset_rfl hp₀U hp₁U).unique
    hU hfc hfi hp₁U hs₁
  rcases hs₀.eq_one_or_neg_one with hs' | hs' <;> rw [hs'] at heq <;> norm_num at heq

end BordismPresentation.Handle

end
