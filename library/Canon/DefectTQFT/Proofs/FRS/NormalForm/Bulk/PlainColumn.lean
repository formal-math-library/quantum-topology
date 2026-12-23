/-
The vertical ribbons of the prescription in frames.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Frame
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameChart
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Vertical ribbons which do not wind

In a frame the vertical ribbons of the prescription do not wind: over the insertion a framing is
not vertical, since the velocity is, and where it is vertical the segment is run forwards.

## Main results

* `DefectTQFT.FRS.isPlainColumn_of_isColumn`: this.
-/

open CategoryTheory Set Function
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}

omit [RightRigidCategory C] in
/-- The segments to the slots lie in the rectangle of a frame. -/
theorem segment_mem_frameRect (above : Bool) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ((columnSlot above * y, y) : ℝ × ℝ) ∈ frameRect := by
  cases above <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [columnSlot, Bool.false_eq_true,
    ↓reduceIte] <;> linarith [hy.1, hy.2]

omit [RightRigidCategory C] in
/-- **A vertical ribbon of the prescription does not wind** in the frame. -/
theorem isPlainColumn_of_isColumn {h : X.carrier → ℝ} (F : BulkFrame X b) {above : Bool}
    {f : ℝ → X.carrier × ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1))
    (hind : ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![curveVelocity f s, ν s])
    (hcol : IsColumn h (X.bulkPt b) F above f ν) : IsPlainColumn h F above f ν := by
  obtain ⟨g, hg, hg0, hg1, hpt, hstart, hside, hfr⟩ := hcol
  have hgI : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨hg0 ▸ hg (left_mem_Icc.2 zero_le_one) hs hs.1,
      hg1 ▸ hg hs (right_mem_Icc.2 zero_le_one) hs.2⟩
  have hdom : ∀ s ∈ Icc (0 : ℝ) 1, ((columnSlot above * g s, g s) : ℝ × ℝ) ∈ F.dom :=
    fun s hs => F.rect_subset (segment_mem_frameRect above (hgI s hs))
  have hpt' : ∀ s ∈ Icc (0 : ℝ) 1, (f s).1 = F (columnSlot above * g s, g s) := hpt
  refine ⟨Prod.ext ?_ hstart, hside, g, hg, hg0, hg1, hpt', fun s hs => ?_⟩
  · rw [hpt' 0 (left_mem_Icc.2 zero_le_one), hg0, mul_zero]
    exact F.map_zero
  have hs' := Ioo_subset_Icc_self hs
  -- the profile is smooth
  have hgd : ContDiffOn ℝ ∞ g (Icc 0 1) := contMDiffOn_iff_contDiffOn.1 fun t ht => by
    have h1 := Clasper.SupportedIsotopy.contMDiffAt_invFunOn (I := 𝓡∂ 2) F.isOpen_dom
      (fun _ _ => BoundarylessManifold.isInteriorPoint) F.contMDiffOn F.injOn
      (fun q hq => F.bijective_diff hq) (hdom t ht)
    have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun t => (invFunOn F.toFun F.dom (f t).1).2) (Icc 0 1) t := by
      rw [← hpt' t ht] at h1
      exact (contDiff_snd.contMDiff.contMDiffAt.comp_contMDiffWithinAt t
        (h1.comp_contMDiffWithinAt t (contMDiffAt_fst.comp_contMDiffWithinAt t (hsm t ht))))
    refine h2.congr (fun u hu => ?_) ?_ <;>
      rw [hpt' _ (by assumption), F.injOn.leftInvOn_invFunOn (hdom _ (by assumption))]
  set κ := derivWithin g (Icc 0 1) s
  have hvel : (curveVelocity f s).1 =
      κ • F.diff (columnSlot above * g s, g s) (columnSlot above, 1) := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
      (uniqueDiffOn_Icc zero_lt_one s hs').uniqueMDiffWithinAt
    have h1 := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (I'' := 𝓡∂ 2) (g := Prod.fst) (f := f) (s := Icc (0 : ℝ) 1) s mdifferentiableAt_fst
      ((hsm s hs').mdifferentiableWithinAt (by simp)) hu
    rw [mfderiv_fst] at h1
    have h2 := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓡∂ 2)
      (g := F.toFun) (f := fun t => ((columnSlot above * g t, g t) : ℝ × ℝ))
      (s := Icc (0 : ℝ) 1) s
      ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds (hdom s hs'))).mdifferentiableAt
        (by simp))
      (((contDiffOn_const.mul hgd).prodMk hgd).differentiableOn (by simp) s hs'
        ).mdifferentiableWithinAt hu
    have h3 := mfderivWithin_congr (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2)
      (f := F.toFun ∘ fun t => ((columnSlot above * g t, g t) : ℝ × ℝ))
      (f₁ := fun t => (f t).1) hpt' (hpt' s hs')
    refine (congrArg (fun L => L (1 : ℝ)) (h1.symm.trans (h3.trans h2))).trans ?_
    have hd := ((hgd.differentiableOn (by simp) s hs').hasDerivWithinAt)
    have hd' : HasDerivWithinAt (fun t => ((columnSlot above * g t, g t) : ℝ × ℝ))
        ((columnSlot above * κ, κ) : ℝ × ℝ) (Icc 0 1) s :=
      (hd.const_mul _).prodMk hd
    show F.diff _ ((mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun t => ((columnSlot above * g t, g t) : ℝ × ℝ)) (Icc 0 1) s) (1 : ℝ)) = _
    rw [mfderivWithin_eq_fderivWithin, ← map_smul]
    refine congrArg _ ((hd'.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs')).trans ?_)
    ext <;> simp [mul_comm]
  have hκ : 0 ≤ κ := hg.derivWithin_nonneg
  obtain ⟨a, c, hν, hc, hc0, hga⟩ := hfr s hs
  change (ν s).1 = (columnSide above * c) • F.diff (columnSlot above * g s, g s) (1, 0) +
    a • F.diff (columnSlot above * g s, g s) (0, 1) at hν
  refine ⟨columnSide above * c, a, κ, ?_, hvel, fun h0 => ?_, fun h0 => ?_⟩
  · rw [hν, F.diff_apply _ ((columnSide above * c, a) : ℝ × ℝ)]
  · have hσ : columnSide above * (columnSide above * c) = c := by
      cases above <;> simp [columnSide]
    rw [hσ]
    refine hc.lt_of_ne' fun hz => ?_
    obtain ⟨ha, -⟩ := hc0 hz
    have hmin : IsLocalMin g s := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
      rw [h0]
      exact (hgI t ht).1
    have hκ0 : κ = 0 := by
      show derivWithin g (Icc 0 1) s = 0
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
      exact hmin.deriv_eq_zero
    have hν1 : (ν s).1 = 0 := by rw [hν, hz, ha]; simp
    have hv1 : (curveVelocity f s).1 = 0 := by rw [hvel, hκ0, zero_smul]
    obtain ⟨-, h2⟩ := LinearIndependent.pair_iff.1 (hind s hs') (ν s).2 (-(curveVelocity f s).2)
      (Prod.ext (by simp [hν1, hv1]) (by simp; ring))
    have hzero : (curveVelocity f s) = 0 := Prod.ext hv1 (neg_eq_zero.1 h2)
    exact (hind s hs').ne_zero 0 hzero
  · have ha := hga h0
    subst ha
    refine ⟨?_, fun hz => ?_⟩
    · cases above <;> simpa [columnSide] using hc
    have hz' : c = 0 := by cases above <;> simpa [columnSide] using hz
    obtain ⟨-, hpos⟩ := hc0 hz'
    rw [zero_mul, sub_zero]
    refine mul_pos (hκ.lt_of_ne' fun hκ0 => ?_) hpos
    have hν1 : (ν s).1 = 0 := by rw [hν, hz']; simp
    have hv1 : (curveVelocity f s).1 = 0 := by rw [hvel, hκ0, zero_smul]
    obtain ⟨-, h2⟩ := LinearIndependent.pair_iff.1 (hind s hs') (ν s).2 (-(curveVelocity f s).2)
      (Prod.ext (by simp [hν1, hv1]) (by simp; ring))
    exact (hind s hs').ne_zero 0 (Prod.ext hv1 (neg_eq_zero.1 h2))

end DefectTQFT.FRS

end
