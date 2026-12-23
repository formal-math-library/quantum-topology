/-
A set stays homeomorphic to itself when a strip in a chart is pushed away from one side.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Compressing a strip

Let an injective open map read an open subset `W` of the plane into a set `R`, and let a
homeomorphism of `W` onto a smaller set `W'` be the identity off a part whose image is closed in
`R`.  Then `R` is homeomorphic to what is left of it without the image of `W \ W'`.  The example
used for finger moves pushes one coordinate from a side of a strip up to the graph of a function.

## Main definitions

* `FloerAnalysis.BP.compressCoord`, `FloerAnalysis.BP.expandCoord`: the push and its inverse.

## Main results

* `FloerAnalysis.BP.nonempty_homeomorph_compress`: the homeomorphism.
* `FloerAnalysis.BP.compressCoord_spec`: the two maps of a coordinate are inverse to each other.
-/

open Set Function Filter Topology

noncomputable section

namespace FloerAnalysis.BP

variable {X : Type*} [TopologicalSpace X] {φ : ℂ → X} {W V P : Set ℂ} {R T : Set X}

open scoped Classical in
/-- The map `θ` of the plane read through `φ` on the image of `W` and the identity elsewhere. -/
def readThrough (φ : ℂ → X) (W : Set ℂ) (θ : ℂ → ℂ) (x : X) : X :=
  if x ∈ φ '' W then φ (θ (invFunOn φ W x)) else x

omit [TopologicalSpace X] in
theorem readThrough_apply (hinj : InjOn φ W) (θ : ℂ → ℂ) {z : ℂ} (hz : z ∈ W) :
    readThrough φ W θ (φ z) = φ (θ z) := by
  rw [readThrough, if_pos (mem_image_of_mem φ hz), hinj.leftInvOn_invFunOn hz]

omit [TopologicalSpace X] in
theorem readThrough_of_notMem (θ : ℂ → ℂ) {x : X} (hx : x ∉ φ '' W) :
    readThrough φ W θ x = x := by
  rw [readThrough, if_neg hx]

/-- A map read through a chart is continuous on a set if, off a part that is closed in it, the
map is the identity. -/
theorem continuousOn_readThrough (hW : IsOpen W) (hc : ContinuousOn φ W) (hinj : InjOn φ W)
    (hopen : ∀ U ⊆ W, IsOpen U → IsOpen (φ '' U)) {θ : ℂ → ℂ} (hθ : ContinuousOn θ V)
    (hθW : MapsTo θ V W) (hT : T ∩ φ '' W ⊆ φ '' V) (hV : V ⊆ W)
    (hP : closure (φ '' P) ∩ T ⊆ φ '' W) (hfix : ∀ z ∈ V, z ∉ P → θ z = z) :
    ContinuousOn (readThrough φ W θ) T := by
  intro x hx
  by_cases hxW : x ∈ φ '' W
  · have hinv : ContinuousOn (invFunOn φ W) (φ '' W) := by
      rw [continuousOn_open_iff (hopen W subset_rfl hW)]
      intro t ht
      rw [show φ '' W ∩ invFunOn φ W ⁻¹' t = φ '' (W ∩ t) from Subset.antisymm
        (by rintro _ ⟨⟨z, hz, rfl⟩, hzt⟩
            exact mem_image_of_mem φ ⟨hz, by rwa [mem_preimage, hinj.leftInvOn_invFunOn hz] at hzt⟩)
        (by rintro _ ⟨z, ⟨hz, hzt⟩, rfl⟩
            exact ⟨mem_image_of_mem φ hz, by rwa [mem_preimage, hinj.leftInvOn_invFunOn hz]⟩)]
      exact hopen _ inter_subset_left (hW.inter ht)
    have hmaps : MapsTo (invFunOn φ W) (T ∩ φ '' W) V := fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hT hy
      rwa [hinj.leftInvOn_invFunOn (hV hz)]
    have hon : ContinuousOn (fun y => φ (θ (invFunOn φ W y))) (T ∩ φ '' W) :=
      hc.comp (hθ.comp (hinv.mono inter_subset_right) hmaps) (hθW.comp hmaps)
    refine (continuousWithinAt_inter ((hopen W subset_rfl hW).mem_nhds hxW)).1
      ((hon x ⟨hx, hxW⟩).congr (fun y hy => ?_) ?_) <;> rw [readThrough, if_pos]
    exacts [hy.2, hxW]
  · have hxP : x ∈ (closure (φ '' P))ᶜ := fun h => hxW (hP ⟨h, hx⟩)
    have hid : ∀ y ∈ T ∩ (closure (φ '' P))ᶜ, readThrough φ W θ y = y := fun y hy => by
      by_cases hyW : y ∈ φ '' W
      · obtain ⟨z, hz, rfl⟩ := hT ⟨hy.1, hyW⟩
        rw [readThrough_apply hinj θ (hV hz),
          hfix z hz fun h => hy.2 (subset_closure (mem_image_of_mem φ h))]
      · exact readThrough_of_notMem θ hyW
    exact (continuousWithinAt_inter (isClosed_closure.isOpen_compl.mem_nhds hxP)).1
      (continuousWithinAt_id.congr hid (hid x ⟨hx, hxP⟩))

/-- **Compressing.**  A homeomorphism of a chart onto a part of it that is the identity off a
piece closed in `R` makes `R` homeomorphic to what it leaves of `R`. -/
theorem nonempty_homeomorph_compress (hW : IsOpen W) (hc : ContinuousOn φ W) (hinj : InjOn φ W)
    (hopen : ∀ U ⊆ W, IsOpen U → IsOpen (φ '' U)) (hWR : φ '' W ⊆ R) (hV : V ⊆ W)
    (hP : closure (φ '' P) ∩ R ⊆ φ '' W) {θ η : ℂ → ℂ} (hθ : ContinuousOn θ W)
    (hη : ContinuousOn η V) (hθV : MapsTo θ W V) (hηW : MapsTo η V W)
    (hl : LeftInvOn η θ W) (hr : LeftInvOn θ η V) (hfix : ∀ z ∈ W, z ∉ P → θ z = z) :
    Nonempty (R ≃ₜ ↥(R \ φ '' (W \ V))) := by
  have hsub : (R \ φ '' (W \ V)) ∩ φ '' W ⊆ φ '' V := by
    rintro _ ⟨⟨-, hn⟩, z, hz, rfl⟩
    by_contra h
    exact hn (mem_image_of_mem φ ⟨hz, fun hzV => h (mem_image_of_mem φ hzV)⟩)
  have hfixη : ∀ z ∈ V, z ∉ P → η z = z := fun z hz hzP => by
    conv_lhs => rw [← hfix z (hV hz) hzP]
    exact hl (hV hz)
  have hcθ := continuousOn_readThrough hW hc hinj hopen hθ (hθV.mono_right hV)
    (inter_subset_right : R ∩ φ '' W ⊆ φ '' W) subset_rfl hP hfix
  have hcη := continuousOn_readThrough hW hc hinj hopen hη hηW hsub hV
    ((inter_subset_inter_right _ sdiff_subset).trans hP) hfixη
  have hto : MapsTo (readThrough φ W θ) R (R \ φ '' (W \ V)) := fun x hx => by
    by_cases hxW : x ∈ φ '' W
    · obtain ⟨z, hz, rfl⟩ := hxW
      rw [readThrough_apply hinj θ hz]
      refine ⟨hWR (mem_image_of_mem φ (hV (hθV hz))), ?_⟩
      rintro ⟨u, ⟨hu, huV⟩, he⟩
      exact huV (hinj hu (hV (hθV hz)) he ▸ hθV hz)
    · rw [readThrough_of_notMem θ hxW]
      exact ⟨hx, fun h => hxW (image_mono sdiff_subset h)⟩
  have hfrom : MapsTo (readThrough φ W η) (R \ φ '' (W \ V)) R := fun x hx => by
    by_cases hxW : x ∈ φ '' W
    · obtain ⟨z, hz, rfl⟩ := hsub ⟨hx, hxW⟩
      rw [readThrough_apply hinj η (hV hz)]
      exact hWR (mem_image_of_mem φ (hηW hz))
    · rw [readThrough_of_notMem η hxW]
      exact hx.1
  have hli : LeftInvOn (readThrough φ W η) (readThrough φ W θ) R := fun x _ => by
    by_cases hxW : x ∈ φ '' W
    · obtain ⟨z, hz, rfl⟩ := hxW
      rw [readThrough_apply hinj θ hz, readThrough_apply hinj η (hV (hθV hz)), hl hz]
    · rw [readThrough_of_notMem θ hxW, readThrough_of_notMem η hxW]
  have hri : LeftInvOn (readThrough φ W θ) (readThrough φ W η) (R \ φ '' (W \ V)) := fun x hx => by
    by_cases hxW : x ∈ φ '' W
    · obtain ⟨z, hz, rfl⟩ := hsub ⟨hx, hxW⟩
      rw [readThrough_apply hinj η (hV hz), readThrough_apply hinj θ (hηW hz), hr hz]
    · rw [readThrough_of_notMem η hxW, readThrough_of_notMem θ hxW]
  exact ⟨{
    toFun := hto.restrict _ _ _
    invFun := hfrom.restrict _ _ _
    left_inv := fun x => Subtype.ext (hli x.2)
    right_inv := fun x => Subtype.ext (hri x.2)
    continuous_toFun := hcθ.mapsToRestrict hto
    continuous_invFun := hcη.mapsToRestrict hfrom }⟩

/-- The coordinate `t` of the segment from `a` on is pushed up to the segment from `r` on; from
`m` on it stays. -/
def compressCoord (a m r t : ℝ) : ℝ :=
  max t (r + (t - a) * ((m - r) / (m - a)))

/-- The inverse of the push. -/
def expandCoord (a m r t : ℝ) : ℝ :=
  min t (a + (t - r) * ((m - a) / (m - r)))

/-- The two maps of a coordinate are inverse to each other between the half lines from `a` and
from `r` on, and the identity from `m` on. -/
theorem compressCoord_spec {a m r : ℝ} (har : a ≤ r) (hrm : r < m) :
    (∀ t, a < t → r < compressCoord a m r t ∧ t ≤ compressCoord a m r t ∧
      compressCoord a m r t ≤ max t m ∧ expandCoord a m r (compressCoord a m r t) = t) ∧
    (∀ t, r < t → a < expandCoord a m r t ∧ expandCoord a m r t ≤ t ∧
      compressCoord a m r (expandCoord a m r t) = t) ∧
    ∀ t, (m ≤ t ∨ r = a) → compressCoord a m r t = t := by
  have hma : 0 < m - a := by linarith
  have hmr : 0 < m - r := by linarith
  set q : ℝ := (m - r) / (m - a) with hq
  have hq0 : 0 < q := div_pos hmr hma
  have hqi : (m - a) / (m - r) = q⁻¹ := by rw [hq, inv_div]
  have hq1 : q ≤ 1 := (div_le_one hma).2 (by linarith)
  have hqm : (m - a) * q = m - r := by rw [hq, mul_div_cancel₀ _ hma.ne']
  have hdiff : ∀ t : ℝ, r + (t - a) * q - t = (1 - q) * (m - t) := fun t => by
    linear_combination hqm
  have hpos : ∀ t, t ≤ m → t ≤ r + (t - a) * q := fun t ht => by
    nlinarith [hdiff t, mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 ht)]
  have hneg : ∀ t, m ≤ t → r + (t - a) * q ≤ t := fun t ht => by
    nlinarith [hdiff t, mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 ht)]
  simp only [compressCoord, expandCoord, ← hq, hqi]
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_total t m with h | h
    · rw [max_eq_right (hpos t h), add_sub_cancel_left, mul_inv_cancel_right₀ hq0.ne',
        add_sub_cancel, min_eq_right (hpos t h)]
      refine ⟨by linarith [mul_pos (sub_pos.2 ht) hq0], hpos t h, le_max_of_le_right ?_, rfl⟩
      nlinarith [mul_le_mul_of_nonneg_right (sub_le_sub_right h a) hq0.le]
    · rw [max_eq_left (hneg t h), min_eq_left]
      · exact ⟨by linarith, le_rfl, le_max_left _ _, rfl⟩
      · rw [← sub_le_iff_le_add', le_mul_inv_iff₀ hq0]
        linarith [hneg t h]
  · set s : ℝ := a + (t - r) * q⁻¹ with hs
    have hst : r + (s - a) * q = t := by
      rw [hs, add_sub_cancel_left, inv_mul_cancel_right₀ hq0.ne', add_sub_cancel]
    rcases le_total s t with h | h
    · rw [min_eq_right h, hst, max_eq_right h]
      exact ⟨by rw [hs]; linarith [mul_pos (sub_pos.2 ht) (inv_pos.2 hq0)], h, rfl⟩
    · rw [min_eq_left h]
      refine ⟨by linarith, le_rfl, max_eq_left ?_⟩
      calc r + (t - a) * q ≤ r + (s - a) * q := by gcongr
        _ = t := hst
  · refine max_eq_left (ht.elim (hneg t) fun h => ?_)
    have : q = 1 := by rw [hq, h, div_self hma.ne']
    rw [this, h]
    linarith

end FloerAnalysis.BP

end
