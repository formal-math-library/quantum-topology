/-
The intertwiner of a branched system.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.PowerPieces
import Canon.Lemmas.BorderedFloer.Strips.Index.PushTransfers

/-!
# Pushing a branched system down to the strip

The readings of the vectors over a point, cut off in each chart, are fixed by both systems; away
from the branch values the columns undo them through transfers that sum over the preimages.

## Main results

* `BorderedFloer.Strips.Index.PushFrame.exists_fibrePush`: transfers with prescribed values.
* `BorderedFloer.Strips.Index.PushFrame.exists_intertwiner`: the intertwiner.
-/

open scoped Manifold ContDiff Topology Matrix ComplexConjugate
open Set Filter Function FloerAnalysis HeegaardFloer StripCover MeasureTheory
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

open Linear

/-- The zero field along the change of a transfer. -/
def zeroTransfer {d : ℕ} (τ : Transfer d) : Transfer d :=
  { τ with
    mult := 0
    smooth := contDiff_const
    support_subset := fun x hx => absurd hx.1 (by simp [tsupport])
    real := fun _ _ _ _ _ => zero_mem _
    bounded := fun x hx => absurd hx.1 (by simp [tsupport]) }

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ}

namespace BranchedCharts

variable (C : BranchedCharts X ι g)

/-- A plateau is one where its cut-off function is not zero. -/
theorem psi_mul_chi {i : ι} {q : X} (hq : q ∉ C.bot ∪ C.top) :
    C.psi i q * C.chi i q = C.psi i q := by
  by_cases h : C.psi i q = 0
  · simp [h]
  · rw [C.chi_eq_one i q hq (subset_tsupport _ h), mul_one]

/-- A cut-off function vanishes off its chart. -/
theorem psi_eq_zero {i : ι} {q : X} (hq : q ∉ C.bot ∪ C.top) (hi : q ∉ (C.chart i).source) :
    C.psi i q = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hi ((C.support_subset i).1 ⟨h, hq⟩)

/-- Above the height the cut-off functions and plateaus of the end charts are one, the others
zero. -/
theorem seen_top {i : ι} {x : ℝ × ℝ} (hx : x ∈ strip) (hH : C.height ≤ x.2) :
    (i ∈ range C.endTop → x ∈ C.dom i ∧ C.psi i (C.point i x) = 1 ∧ C.chi i (C.point i x) = 1) ∧
      (i ∉ range C.endTop → i ∉ C.branched → x ∈ C.dom i →
        C.psi i (C.point i x) = 0 ∧ C.chi i (C.point i x) = 0) := by
  refine ⟨?_, fun hi hib hxd => ?_⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨hd, hpsi, -⟩ := C.end_top j (equivRealProdCLM.symm x) (symm_mem_closedStrip hx)
      (by simpa [Complex.equivRealProdCLM_symm_apply] using hH)
    exact ⟨hd, hpsi, C.chi_eq_one _ _ (C.point_notMem (k := C.endTop j) (x := x) hd)
      (subset_tsupport _ (by rw [mem_support, point, hpsi]; exact one_ne_zero))⟩
  · obtain ⟨j, -, -, hj⟩ := C.eq_endTop (C.point_notMem hxd) (by
      rw [C.proj_point hxd, read, if_neg hib]
      simpa [Complex.equivRealProdCLM_symm_apply] using hH)
    constructor <;> refine image_eq_zero_of_notMem_tsupport fun h => hi ⟨j, (hj i ?_).symm⟩
    · exact .inl h
    · exact .inr h

/-- So below the opposite height. -/
theorem seen_bot {i : ι} {x : ℝ × ℝ} (hx : x ∈ strip) (hH : x.2 ≤ -C.height) :
    (i ∈ range C.endBot → x ∈ C.dom i ∧ C.psi i (C.point i x) = 1 ∧ C.chi i (C.point i x) = 1) ∧
      (i ∉ range C.endBot → i ∉ C.branched → x ∈ C.dom i →
        C.psi i (C.point i x) = 0 ∧ C.chi i (C.point i x) = 0) := by
  refine ⟨?_, fun hi hib hxd => ?_⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨hd, hpsi, -⟩ := C.end_bot j (equivRealProdCLM.symm x) (symm_mem_closedStrip hx)
      (by simpa [Complex.equivRealProdCLM_symm_apply] using hH)
    exact ⟨hd, hpsi, C.chi_eq_one _ _ (C.point_notMem (k := C.endBot j) (x := x) hd)
      (subset_tsupport _ (by rw [mem_support, point, hpsi]; exact one_ne_zero))⟩
  · obtain ⟨j, -, -, hj⟩ := C.eq_endBot (C.point_notMem hxd) (by
      rw [C.proj_point hxd, read, if_neg hib]
      simpa [Complex.equivRealProdCLM_symm_apply] using hH)
    constructor <;> refine image_eq_zero_of_notMem_tsupport fun h => hi ⟨j, (hj i ?_).symm⟩
    · exact .inl h
    · exact .inr h

/-- An extension by zero of a field that does not depend on the height in the end charts does not
depend on it far up and down. -/
theorem isFarConstant_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {i : ι}
    (hi : i ∉ C.branched) {φ : ι → X → ℝ} (hφ : φ = C.psi ∨ φ = C.chi) {G : ℝ × ℝ → E} {R : ℝ}
    (hR : C.height ≤ R)
    (ht : i ∈ range C.endTop → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', R ≤ t → R ≤ t' → G (s, t) = G (s, t'))
    (hb : i ∈ range C.endBot →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', t ≤ -R → t' ≤ -R → G (s, t) = G (s, t')) :
    IsFarConstant (C.extend i (φ i) G) R := by
  intro s hs t t' h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hj : i ∈ range C.endTop
    · have he : ∀ u, R ≤ u → C.extend i (φ i) G (s, u) = G (s, u) := fun u hu => by
        obtain ⟨hd, hp, hc⟩ := (C.seen_top (i := i) (x := (s, u)) ⟨hs, trivial⟩
          (hR.trans hu)).1 hj
        rw [C.extend_of_mem hd]
        rcases hφ with rfl | rfl <;> simp [hp, hc]
      rw [he t h1, he t' h2, ht hj s hs t t' h1 h2]
    · have he : ∀ u, R ≤ u → C.extend i (φ i) G (s, u) = 0 := fun u hu => by
        by_cases hd : (s, u) ∈ C.dom i
        · obtain ⟨hp, hc⟩ := (C.seen_top (i := i) (x := (s, u)) ⟨hs, trivial⟩
            (hR.trans hu)).2 hj hi hd
          rw [C.extend_of_mem hd]
          rcases hφ with rfl | rfl <;> simp [hp, hc]
        · exact C.extend_of_notMem hd
      rw [he t h1, he t' h2]
  · by_cases hj : i ∈ range C.endBot
    · have he : ∀ u, u ≤ -R → C.extend i (φ i) G (s, u) = G (s, u) := fun u hu => by
        obtain ⟨hd, hp, hc⟩ := (C.seen_bot (i := i) (x := (s, u)) ⟨hs, trivial⟩
          (hu.trans (neg_le_neg hR))).1 hj
        rw [C.extend_of_mem hd]
        rcases hφ with rfl | rfl <;> simp [hp, hc]
      rw [he t h1, he t' h2, hb hj s hs t t' h1 h2]
    · have he : ∀ u, u ≤ -R → C.extend i (φ i) G (s, u) = 0 := fun u hu => by
        by_cases hd : (s, u) ∈ C.dom i
        · obtain ⟨hp, hc⟩ := (C.seen_bot (i := i) (x := (s, u)) ⟨hs, trivial⟩
            (hu.trans (neg_le_neg hR))).2 hj hi hd
          rw [C.extend_of_mem hd]
          rcases hφ with rfl | rfl <;> simp [hp, hc]
        · exact C.extend_of_notMem hd
      rw [he t h1, he t' h2]

/-- A point over a regular value is regular. -/
theorem mem_regularDom {k : ι} {x : ℝ × ℝ} (hx : x ∈ C.dom k)
    (hs : holoMap (C.read k) x ∉ C.sing) : x ∈ C.regularDom k := by
  refine ⟨hx, fun hk h => hs (Finset.mem_image.2 ⟨k, hk, ?_⟩)⟩
  rw [holoMap, h, read, if_pos hk, powerMap, sub_self,
    zero_pow (by have := (C.nondegenerate k hk).1; omega), mul_zero, add_zero]

end BranchedCharts

variable {S S' : GluingSystem ι 1}

namespace BranchedSystem

variable (D : BranchedSystem X g S S')

/-- The change of frame and of coordinates carries points to their coordinates. -/
theorem glue_point {k i : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (hi : D.toBranchedCharts.point k x ∈ (D.chart i).source) :
    holoMap (S.glue k i).map x = D.toBranchedCharts.coords i (D.toBranchedCharts.point k x) ∧
      holoMap (S'.glue k i).map x = D.toBranchedCharts.coords i (D.toBranchedCharts.point k x) :=
  ⟨(D.glue_map k i x hx hi _ (by simp)).2, (D.glue_map k i x hx hi _ (by simp)).2⟩

/-- The derivatives of the readings change by that of the change of coordinates. -/
theorem deriv_read_glue {k i : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (hi : D.toBranchedCharts.point k x ∈ (D.chart i).source) :
    deriv (D.toBranchedCharts.read i)
        (equivRealProdCLM.symm (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x))) *
      deriv (S'.glue k i).map (equivRealProdCLM.symm x) =
        deriv (D.toBranchedCharts.read k) (equivRealProdCLM.symm x) := by
  set T := (S'.glue k i).map
  obtain ⟨hxs, he⟩ := D.glue_map k i x hx hi (S'.glue k i) (by simp)
  by_cases hb : k ∈ D.branched ∨ i ∈ D.branched
  swap
  · push Not at hb
    have h1 : deriv T (equivRealProdCLM.symm x) = 1 :=
      ((hasDerivAt_id _).congr_of_eventuallyEq (eventually_of_mem (T.open_source.mem_nhds hxs)
        fun z hz => D.glue_map_id k i hb.1 hb.2 hz)).deriv
    rw [h1, mul_one, BranchedCharts.read, if_neg hb.2, BranchedCharts.read, if_neg hb.1, deriv_id,
      deriv_id]
  obtain ⟨U, hU, hxU, hUd⟩ : ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ D.dom k := by
    rcases hb with hk | hib
    · exact ⟨_, D.isOpen_dom hk, hx, subset_rfl⟩
    · have hb' : D.point k x ∉ (𝓡∂ 2).boundary X := by
        rw [(D.chart i).mem_boundary_iff _ hi]
        exact not_not_intro ((D.region_branched i hib).2.1 ((D.chart i).mem_region hi).1)
      rw [(D.chart k).mem_boundary_iff _ (D.point_mem_source hx), not_not, BranchedCharts.point,
        (D.chart k).right_inv' hx] at hb'
      obtain ⟨U, hU, hUd⟩ := D.exists_open_dom k
      exact ⟨U ∩ interior strip, hU.inter isOpen_interior,
        ⟨(hUd.subset hx).1, mem_interior_strip_iff.2 hb'⟩,
        fun z hz => hUd.symm.subset ⟨hz.1, interior_subset hz.2⟩⟩
  have hev : ∀ᶠ z in 𝓝 (equivRealProdCLM.symm x), D.read i (T z) = D.read k z := by
    have h2 : ∀ᶠ z in 𝓝 x, D.read i (T (equivRealProdCLM.symm z)) =
        D.read k (equivRealProdCLM.symm z) := by
      filter_upwards [hU.mem_nhds hxU, (((D.continuousOn_point k).mono hUd).continuousAt
        (hU.mem_nhds hxU)).preimage_mem_nhds ((D.chart i).open_source.mem_nhds hi)] with z hz hzi
      have h := D.holoMap_read_coords (hUd hz) hzi
      rw [← (D.glue_map k i z (hUd hz) hzi (S'.glue k i) (by simp)).2] at h
      have h' := congrArg equivRealProdCLM.symm h
      simpa only [holoMap, ContinuousLinearEquiv.symm_apply_apply] using h'
    have h3 := (equivRealProdCLM.continuous.tendsto (equivRealProdCLM.symm x))
    rw [ContinuousLinearEquiv.apply_symm_apply] at h3
    exact (h3.eventually h2).mono fun z hz => by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
  have hd := ((D.differentiable_read i _).hasDerivAt.comp (equivRealProdCLM.symm x)
    (((S'.glue k i).differentiableOn.differentiableAt
      (T.open_source.mem_nhds hxs)).hasDerivAt)).congr_of_eventuallyEq
        (hev.mono fun z hz => hz.symm)
  rw [hd.deriv, ← he, holoMap, ContinuousLinearEquiv.symm_apply_apply]

/-- **Changes of frame in the coordinates of the shapes**, of vectors and of forms. -/
theorem change_glue {k i : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (hi : D.toBranchedCharts.point k x ∈ (D.chart i).source)
    (hks : D.toBranchedCharts.point k x ∈ tsupport (D.psi k) ∪ tsupport (D.chi k))
    (his : D.toBranchedCharts.point k x ∈ tsupport (D.psi i) ∪ tsupport (D.chi i))
    (v : Fin 1 → ℂ) :
    D.change k i (D.toBranchedCharts.point k x) v = lineFrame (D.shape k x)
      (D.factor k i (D.toBranchedCharts.point k x) *
        lineCoord (D.shape i (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x))) v) ∧
    D.change k i (D.toBranchedCharts.point k x)
        (cplxSMul (D.lead i (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x)))
          (conj (deriv (S'.glue k i).map (equivRealProdCLM.symm x))) v) =
      lineFrame (D.shape k x) (D.factor k i (D.toBranchedCharts.point k x) *
        (conj (deriv (S'.glue k i).map (equivRealProdCLM.symm x)) *
          lineCoord (D.shape i (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x))) v)) :=
      by
  have hci := D.coords_mem_dom hi
  by_cases hb : D.blend (holoMap (D.read k) x) = 0
  · have hsk := D.shape_eq_lead (k := k) (x := x) hb
    have hsi : D.shape i (D.coords i (D.point k x)) = D.lead i (D.coords i (D.point k x)) :=
      D.shape_eq_lead (by rwa [D.holoMap_read_coords hx hi])
    have hch : ∀ c, D.change k i (D.point k x) (lineFrame (D.lead i (D.coords i (D.point k x))) c) =
        lineFrame (D.lead k x) (D.factor k i (D.point k x) * c) := fun c => by
      have h := D.change_lineFrame (D.point_mem_source hx) hi c
      rw [frameAt, frameAt, D.coords_point hx] at h
      exact h
    rw [hsk, hsi, ← lineFrame_lineCoord (D.positive i _ hci) v,
      cplxSMul_lineFrame (D.lead_sq i _ hci), hch, hch,
      lineCoord_lineFrame (D.positive i _ hci)]
    exact ⟨rfl, rfl⟩
  · have hik : i = k := D.eq_of_blend_ne_zero hx hb hks his
    subst hik
    have hid : deriv (S'.glue i i).map (equivRealProdCLM.symm x) = 1 := by
      have h := D.deriv_read_glue hx hi
      rw [D.coords_point hx] at h
      refine mul_left_cancel₀ (D.deriv_read_ne_zero fun hib hc => ?_) (h.trans (mul_one _).symm)
      have hH := D.value_lt i hib
      refine hb (D.blend_eq_zero ?_)
      have hlt := (le_max_left D.height 0).trans_lt D.lt_cut
      rw [holoMap, hc, BranchedCharts.read, if_pos hib, powerMap, sub_self,
        zero_pow (by have := (D.nondegenerate i hib).1; omega), mul_zero, add_zero]
      simpa [Complex.equivRealProdCLM_apply] using (hH.trans hlt).le
    rw [D.coords_point hx, D.factor_self hi, D.change_self i _ hi, hid, map_one, one_mul, one_mul,
      lineFrame_lineCoord (D.shape_pos hx)]
    simp [cplxSMul]

end BranchedSystem

variable [DecidableEq ι] {D : BranchedSystem X g S S'} [CompactSpace X]

namespace PushFrame

variable (F : PushFrame D)

omit [CompactSpace X] in
/-- The reading does not depend on the height far up and down in the end charts. -/
theorem reading_far {j : Fin g} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ t t', F.far ≤ t → F.far ≤ t' →
      F.reading (D.endTop j) (s, t) = F.reading (D.endTop j) (s, t')) ∧
    ∀ t t', t ≤ -F.far → t' ≤ -F.far →
      F.reading (D.endBot j) (s, t) = F.reading (D.endBot j) (s, t') := by
  obtain ⟨hH, hT, hc⟩ := F.le_far
  have hshape : ∀ (i : ι) (u : ℝ), i ∉ D.branched → F.far ≤ |u| →
      D.shape i (s, u) = Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := fun i u hi hu => by
    have hb : D.toBranchedCharts.blend (s, u) = 1 :=
      D.toBranchedCharts.blend_eq_one (hc.trans hu)
    simp [BranchedSystem.shape, holoMap, BranchedCharts.read, hi, hb,
      zero_smul ℝ (D.lead i (s, u))]
  constructor <;> intro t t' ht ht' <;> refine ContinuousLinearMap.ext fun c => ?_
  · rw [reading_apply, reading_apply, hshape _ _ (D.end_unbranched j).1 (ht.trans (le_abs_self _)),
      hshape _ _ (D.end_unbranched j).1 (ht'.trans (le_abs_self _)),
      F.value_endTop ⟨hs, trivial⟩ (hH.trans ht), F.value_endTop ⟨hs, trivial⟩ (hH.trans ht')]
    simp only [Matrix.mulVec, dotProduct, F.frame_top (s, t) ⟨hs, trivial⟩ (hT.trans ht),
      F.frame_top (s, t') ⟨hs, trivial⟩ (hT.trans ht')]
  · rw [reading_apply, reading_apply,
      hshape _ _ (D.end_unbranched j).2 ((le_neg.1 ht).trans (neg_le_abs _)),
      hshape _ _ (D.end_unbranched j).2 ((le_neg.1 ht').trans (neg_le_abs _)),
      F.value_endBot ⟨hs, trivial⟩ (ht.trans (neg_le_neg hH)),
      F.value_endBot ⟨hs, trivial⟩ (ht'.trans (neg_le_neg hH))]
    simp only [Matrix.mulVec, dotProduct,
      F.frame_bot (s, t) ⟨hs, trivial⟩ (ht.trans (neg_le_neg hT)),
      F.frame_bot (s, t') ⟨hs, trivial⟩ (ht'.trans (neg_le_neg hT))]

open Classical in
/-- Columns that are real over the edges and do not depend on the height far up and down. -/
theorem exists_columns :
    ∃ B : ι → ℝ × ℝ → Fin g → ℂ, ∀ i,
      ContDiffOn ℝ ∞ (B i) (D.toBranchedCharts.regularDom i) ∧
      (∀ x ∈ D.toBranchedCharts.regularDom i,
        holoMap (D.toBranchedCharts.read i) x ∉ D.toBranchedCharts.sing →
        ∀ k, ∀ x' ∈ D.toBranchedCharts.dom k,
          holoMap (D.toBranchedCharts.read k) x' = holoMap (D.toBranchedCharts.read i) x →
          F.value k x' (B i x) =
            if D.toBranchedCharts.point k x' = D.toBranchedCharts.point i x then
              D.factor k i (D.toBranchedCharts.point i x) else 0) ∧
      (∀ x ∈ D.toBranchedCharts.dom i, x.1 = 0 ∨ x.1 = 1 → B i x ∈ CR.realSubspace g) ∧
      (i ∈ range D.endTop → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', F.far ≤ t → F.far ≤ t' →
        B i (s, t) = B i (s, t')) ∧
      (i ∈ range D.endBot → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', t ≤ -F.far → t' ≤ -F.far →
        B i (s, t) = B i (s, t')) := by
  choose B hB hBv using F.exists_column
  refine ⟨B, fun i => ⟨hB i, hBv i, fun x hx he => ?_, ?_, ?_⟩⟩
  · -- the conjugate has the same values
    have hib : i ∉ D.branched := (D.notMem_branched_of_edge hx he (D.point_mem_source hx)).1
    have hT : holoMap (D.read i) x = x := by
      rw [holoMap, BranchedCharts.read, if_neg hib, id, ContinuousLinearEquiv.apply_symm_apply]
    have hxs : x ∈ strip := D.dom_subset i hx
    have hns : x ∉ D.sing := fun h => by
      obtain ⟨k, hk, he'⟩ := Finset.mem_image.1 h
      have hv := D.value_mem k hk
      rw [← equivRealProdCLM.symm_apply_apply (D.value k), he'] at hv
      rcases he with he | he <;>
        simp [openStrip, Complex.equivRealProdCLM_symm_apply, he] at hv
    have hreg : x ∈ D.regularDom i := ⟨hx, fun h => absurd h hib⟩
    suffices h : (fun j => conj (B i x j)) = B i x by
      exact fun j => Complex.conj_eq_iff_im.1 (congrFun h j)
    refine sub_eq_zero.1 (F.eq_zero_of_value hxs hns fun k x' hx' hr => ?_)
    rw [map_sub, sub_eq_zero]
    have hkb := D.notMem_branched_of_read hx' hr he
    have hx'e : x'.1 = 0 ∨ x'.1 = 1 := by
      have : x' = x := by
        rw [← hr, holoMap, BranchedCharts.read, if_neg hkb, id,
          ContinuousLinearEquiv.apply_symm_apply]
      rwa [this]
    have hrow : ∀ l, (F.valueRow k x' l).im = 0 := fun l => by
      have h := F.value_im hx' hx'e (c := Pi.single l 1) fun j => by
        by_cases hj : j = l <;> simp [hj]
      simpa [value, sum_apply, Pi.single_apply] using h
    have hsum : F.value k x' (fun j => conj (B i x j)) = conj (F.value k x' (B i x)) := by
      simp only [value, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        map_sum, map_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [Complex.conj_eq_iff_im.2 (hrow l)]
    rw [hsum, hBv i x hreg (by rwa [hT]) k x' hx' (by rw [hT, hr]), Complex.conj_eq_iff_im]
    split_ifs with hp
    · have hk' : D.point i x ∈ (D.chart k).source := hp ▸ D.point_mem_source hx'
      refine D.factor_im hk' (D.point_mem_source hx) ?_
      rw [D.proj_point hx, BranchedCharts.read, if_neg hib]
      simpa [Complex.equivRealProdCLM_symm_apply] using he
    · exact Complex.zero_im
  all_goals
    rintro ⟨j, rfl⟩ s hs t t' ht ht'
    obtain ⟨hH, hT, -⟩ := F.le_far
  · have key : ∀ u, F.far ≤ u → ∀ l,
        (F.endFrame D.endTop (s, u) *ᵥ B (D.endTop j) (s, u)) l = if l = j then 1 else 0 := by
      intro u hu l
      have hy : ((s, u) : ℝ × ℝ) ∈ strip := ⟨hs, trivial⟩
      obtain ⟨he, -⟩ := F.end_frame_top hy (hH.trans hu)
      have hread : ∀ l, holoMap (D.read (D.endTop l)) (s, u) = (s, u) := fun l => by
        rw [holoMap, BranchedCharts.read, if_neg (D.end_unbranched l).1, id,
          ContinuousLinearEquiv.apply_symm_apply]
      have hns : holoMap (D.read (D.endTop j)) (s, u) ∉ D.sing := by
        rw [hread]
        intro h
        obtain ⟨k, hk, he'⟩ := Finset.mem_image.1 h
        have hv := D.value_lt k hk
        rw [← equivRealProdCLM.symm_apply_apply (D.value k), he'] at hv
        simp [Complex.equivRealProdCLM_symm_apply] at hv
        linarith [le_abs_self u, hH.trans hu]
      have h := hBv (D.endTop j) (s, u) (D.mem_regularDom (he j).2 hns) hns (D.endTop l) (s, u)
        (he l).2 (by rw [hread, hread])
      rw [F.value_endTop hy (hH.trans hu)] at h
      refine Eq.trans h ?_
      by_cases hlj : l = j
      · subst hlj
        rw [if_pos rfl, if_pos rfl, D.factor_self (D.point_mem_source (he l).2)]
      · rw [if_neg hlj, if_neg fun hp => ?_]
        obtain ⟨-, hpsi, hother⟩ := D.end_top l (equivRealProdCLM.symm (s, u))
          (BranchedCharts.symm_mem_closedStrip hy)
          (by simpa [Complex.equivRealProdCLM_symm_apply] using hH.trans hu)
        refine hother (D.endTop j) (fun h => hlj (D.end_injective.1 h).symm) (.inl ?_)
        rw [show (D.chart (D.endTop l)).invFun (equivRealProdCLM.symm (s, u)) =
          D.point (D.endTop l) (s, u) from rfl, hp]
        exact subset_tsupport _ (by
          rw [mem_support, ((D.seen_top (i := D.endTop j) hy (hH.trans hu)).1 ⟨j, rfl⟩).2.1]
          exact one_ne_zero)
    have hE : F.endFrame D.endTop (s, t) = F.endFrame D.endTop (s, t') := by
      ext a b
      simp [endFrame, F.frame_top (s, t) ⟨hs, trivial⟩ (hT.trans ht),
        F.frame_top (s, t') ⟨hs, trivial⟩ (hT.trans ht')]
    obtain ⟨-, hdet⟩ := F.end_frame_top (y := (s, t')) ⟨hs, trivial⟩ (hH.trans ht')
    have h : F.endFrame D.endTop (s, t') *ᵥ B (D.endTop j) (s, t) =
        F.endFrame D.endTop (s, t') *ᵥ B (D.endTop j) (s, t') :=
      funext fun l => by
        rw [← hE, key t ht, hE, key t' ht']
    exact Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 hdet.isUnit) h
  · have key : ∀ u, u ≤ -F.far → ∀ l,
        (F.endFrame D.endBot (s, u) *ᵥ B (D.endBot j) (s, u)) l = if l = j then 1 else 0 := by
      intro u hu l
      have hy : ((s, u) : ℝ × ℝ) ∈ strip := ⟨hs, trivial⟩
      have hu' : u ≤ -D.height := hu.trans (neg_le_neg hH)
      obtain ⟨he, -⟩ := F.end_frame_bot hy hu'
      have hread : ∀ l, holoMap (D.read (D.endBot l)) (s, u) = (s, u) := fun l => by
        rw [holoMap, BranchedCharts.read, if_neg (D.end_unbranched l).2, id,
          ContinuousLinearEquiv.apply_symm_apply]
      have hns : holoMap (D.read (D.endBot j)) (s, u) ∉ D.sing := by
        rw [hread]
        intro h
        obtain ⟨k, hk, he'⟩ := Finset.mem_image.1 h
        have hv := D.value_lt k hk
        rw [← equivRealProdCLM.symm_apply_apply (D.value k), he'] at hv
        simp [Complex.equivRealProdCLM_symm_apply] at hv
        linarith [neg_le_abs u, hu']
      have h := hBv (D.endBot j) (s, u) (D.mem_regularDom (he j).2 hns) hns (D.endBot l) (s, u)
        (he l).2 (by rw [hread, hread])
      rw [F.value_endBot hy hu'] at h
      refine Eq.trans h ?_
      by_cases hlj : l = j
      · subst hlj
        rw [if_pos rfl, if_pos rfl, D.factor_self (D.point_mem_source (he l).2)]
      · rw [if_neg hlj, if_neg fun hp => ?_]
        obtain ⟨-, hpsi, hother⟩ := D.end_bot l (equivRealProdCLM.symm (s, u))
          (BranchedCharts.symm_mem_closedStrip hy)
          (by simpa [Complex.equivRealProdCLM_symm_apply] using hu')
        refine hother (D.endBot j) (fun h => hlj (D.end_injective.2 h).symm) (.inl ?_)
        rw [show (D.chart (D.endBot l)).invFun (equivRealProdCLM.symm (s, u)) =
          D.point (D.endBot l) (s, u) from rfl, hp]
        exact subset_tsupport _ (by
          rw [mem_support, ((D.seen_bot (i := D.endBot j) hy hu').1 ⟨j, rfl⟩).2.1]
          exact one_ne_zero)
    have hE : F.endFrame D.endBot (s, t) = F.endFrame D.endBot (s, t') := by
      ext a b
      simp [endFrame, F.frame_bot (s, t) ⟨hs, trivial⟩ (ht.trans (neg_le_neg hT)),
        F.frame_bot (s, t') ⟨hs, trivial⟩ (ht'.trans (neg_le_neg hT))]
    obtain ⟨-, hdet⟩ := F.end_frame_bot (y := (s, t')) ⟨hs, trivial⟩ (ht'.trans (neg_le_neg hH))
    have h : F.endFrame D.endBot (s, t') *ᵥ B (D.endBot j) (s, t) =
        F.endFrame D.endBot (s, t') *ᵥ B (D.endBot j) (s, t') :=
      funext fun l => by
        rw [← hE, key t ht, hE, key t' ht']
    exact Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 hdet.isUnit) h

open Classical in
/-- **Transfers with prescribed values on the fibres:** the coordinates of a family weighted by
`w` and the plateaus. -/
theorem exists_fibrePush (hg : 0 < g) (w : ι → ℝ × ℝ → ℂ)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) (D.toBranchedCharts.dom i))
    (hctr : ∀ i ∈ D.branched, ∀ᶠ x in 𝓝 (equivRealProdCLM (D.center i)), w i x = 0)
    (hfar : ∃ (R : ℝ) (c : ℂ), ∀ i ∉ D.branched, ∀ x ∈ strip, R ≤ |x.2| → w i x = c)
    (hreal : ∀ i, ∀ x ∈ D.toBranchedCharts.dom i, x.1 = 0 ∨ x.1 = 1 → (w i x).im = 0) :
    ∃ (n : ℕ) (src : Fin n → ι) (ρ : Fin n → Transfer g), ∀ f : ι → ℝ × ℝ → Fin 1 → ℂ,
      ∀ y ∈ strip,
      ((∀ i, ∀ x ∈ D.toBranchedCharts.dom i, holoMap (D.toBranchedCharts.read i) x = y →
          w i x = 0) → push src ρ f y = 0) ∧
      (y ∉ D.toBranchedCharts.sing → ∀ k, ∀ x ∈ D.toBranchedCharts.dom k,
        holoMap (D.toBranchedCharts.read k) x = y → F.value k x (push src ρ f y) =
          ∑ i, if D.toBranchedCharts.point k x ∈ (D.chart i).source then
            (D.chi i (D.toBranchedCharts.point k x) : ℂ) *
              (w i (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x)) *
                D.factor k i (D.toBranchedCharts.point k x) *
                lineCoord (D.shape i (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x)))
                  (f i (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x))))
          else 0) := by
  obtain ⟨B, hB⟩ := F.exists_columns
  obtain ⟨R₀, c₀, hR₀⟩ := hfar
  set R := max (max R₀ F.far) 0
  let G : ι → ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) := fun i x =>
    ((coordMap (D.shape i x)).comp (head hg)).smulRight (w i x • B i x)
  have hG : ∀ i, ContDiffOn ℝ ∞ (G i) (D.dom i) := fun i => by
    refine contDiffOn_clm_apply.2 fun z => ?_
    simp only [G, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      coordMap_apply]
    refine (contDiffOn_lineCoord (D.smooth_shape i) contDiffOn_const
      fun x hx => D.shape_pos hx).smul fun x hx => ?_
    by_cases hreg : x ∈ D.regularDom i
    · obtain ⟨U, hU, hUd⟩ := D.exists_open_dom i
      have hO : D.regularDom i ∈ 𝓝[D.dom i] x := by
        by_cases hi : i ∈ D.branched
        · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
            ((isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const).mem_nhds
              (hreg.2 hi))] with z hz hzc
          exact ⟨hz, fun _ => hzc⟩
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact ⟨hz, fun h => absurd h hi⟩
      exact ((((hw i).mono fun z hz => hz.1).smul (hB i).1) x hreg).mono_of_mem_nhdsWithin hO
    · obtain ⟨hi, hc⟩ : i ∈ D.branched ∧ x = equivRealProdCLM (D.center i) := by
        simp only [BranchedCharts.regularDom, mem_ofPred_eq, hx, true_and, not_forall,
          not_not] at hreg
        obtain ⟨hi, hc⟩ := hreg
        exact ⟨hi, by rw [← hc, ContinuousLinearEquiv.apply_symm_apply]⟩
      have hev : ∀ᶠ z in 𝓝 x, w i z = 0 := by rw [hc]; exact hctr i hi
      refine (contDiffWithinAt_const (c := (0 : Fin g → ℂ))).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_eventually_nhds (hev.mono fun z hz => ?_)) ?_
      · simp only [hz, zero_smul]
      · simp only [hev.self_of_nhds, zero_smul]
  have hGt : ∀ {i}, i ∈ range D.endTop → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', R ≤ t → R ≤ t' →
      G i (s, t) = G i (s, t') := fun {i} => by
    rintro ⟨j, rfl⟩ s hs t t' ht ht'
    have hRf : F.far ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    have hR0 : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    obtain ⟨-, -, hcut⟩ := F.le_far
    have hsh : ∀ u, R ≤ u → D.shape (D.endTop j) (s, u) =
        Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := fun u hu => by
      have hb : D.blend (s, u) = 1 :=
        D.blend_eq_one ((hcut.trans (hRf.trans hu)).trans (le_abs_self _))
      simp [BranchedSystem.shape, holoMap, BranchedCharts.read, (D.end_unbranched j).1, hb,
        zero_smul ℝ (D.lead (D.endTop j) (s, u))]
    simp only [G, hsh t ht, hsh t' ht',
      hR₀ _ (D.end_unbranched j).1 (s, t) ⟨hs, trivial⟩ ((hR0.trans ht).trans (le_abs_self _)),
      hR₀ _ (D.end_unbranched j).1 (s, t') ⟨hs, trivial⟩ ((hR0.trans ht').trans (le_abs_self _)),
      (hB (D.endTop j)).2.2.2.1 ⟨j, rfl⟩ s hs t t' (hRf.trans ht) (hRf.trans ht')]
  have hGb : ∀ {i}, i ∈ range D.endBot → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', t ≤ -R → t' ≤ -R →
      G i (s, t) = G i (s, t') := fun {i} => by
    rintro ⟨j, rfl⟩ s hs t t' ht ht'
    have hRf : F.far ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    have hR0 : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    obtain ⟨-, -, hcut⟩ := F.le_far
    have hneg : ∀ u, u ≤ -R → R ≤ |u| := fun u hu => (le_neg.1 hu).trans (neg_le_abs _)
    have hsh : ∀ u, u ≤ -R → D.shape (D.endBot j) (s, u) =
        Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := fun u hu => by
      have hb : D.blend (s, u) = 1 := D.blend_eq_one ((hcut.trans hRf).trans (hneg u hu))
      simp [BranchedSystem.shape, holoMap, BranchedCharts.read, (D.end_unbranched j).2, hb,
        zero_smul ℝ (D.lead (D.endBot j) (s, u))]
    simp only [G, hsh t ht, hsh t' ht',
      hR₀ _ (D.end_unbranched j).2 (s, t) ⟨hs, trivial⟩ (hR0.trans (hneg t ht)),
      hR₀ _ (D.end_unbranched j).2 (s, t') ⟨hs, trivial⟩ (hR0.trans (hneg t' ht')),
      (hB (D.endBot j)).2.2.2.2 ⟨j, rfl⟩ s hs t t' (ht.trans (neg_le_neg hRf))
        (ht'.trans (neg_le_neg hRf))]
  have hGr : ∀ i, ∀ x ∈ D.dom i, x.1 = 0 ∨ x.1 = 1 →
      ∀ v ∈ CR.realSubspace g, G i x v ∈ CR.realSubspace g := fun i x hx he v hv => by
    have hcv := lineCoord_im_eq_zero (a := D.shape i x) (head_mem_realSubspace hg hv)
    intro l
    simp only [G, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      coordMap_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_im, hcv, hreal i x hx he,
      (hB i).2.2.1 x hx he l]
    simp
  obtain ⟨n, src, ρ, hρ⟩ := D.exists_sumTransfers D.chi (fun i => (D.support_subset i).2)
    (fun i hi => (D.support_branched i hi).2) (fun i => (D.smooth_cut i i).2) G hG
    (fun i hi => ⟨R, D.isFarConstant_extend hi (.inr rfl)
      ((F.le_far.1.trans (le_max_right _ _)).trans (le_max_left _ _))
      hGt hGb⟩)
    (fun i hi => (hctr i hi).mono fun z hz => by
      refine ContinuousLinearMap.ext fun a => ?_
      simp [G, hz])
    hGr
  refine ⟨n, src, ρ, fun f y hy => ⟨fun h0 => ?_, fun hys k x hx he => ?_⟩⟩
  · rw [hρ f y hy]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨hxd, hxy⟩ := D.mem_preimages.1 hx
    simp [G, h0 i x hxd hxy]
  rw [hρ f y hy, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  have hterm : ∀ x' ∈ D.preimages i y,
      F.value k x (D.chi i (D.point i x') • G i x' (pad g (f i x'))) =
        if D.point k x = D.point i x' then
          (D.chi i (D.point i x') : ℂ) * (w i x' * D.factor k i (D.point i x') *
            lineCoord (D.shape i x') (f i x'))
        else 0 := fun x' hx' => by
    obtain ⟨hxd, hxy⟩ := D.mem_preimages.1 hx'
    have hs' : holoMap (D.read i) x' ∉ D.sing := by rwa [hxy]
    rw [← Complex.coe_smul, map_smul]
    simp only [G, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      coordMap_apply, head_pad, map_smul, smul_eq_mul,
      (hB i).2.1 x' (D.mem_regularDom hxd hs') hs' k x hx (he.trans hxy.symm)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hq : D.point k x ∈ (D.chart i).source
  · rw [if_pos hq]
    have hmem : D.coords i (D.point k x) ∈ D.preimages i y :=
      D.mem_preimages.2 ⟨D.coords_mem_dom hq, (D.holoMap_read_coords hx hq).trans he⟩
    rw [Finset.sum_eq_single _ (fun x' hx' hne => if_neg fun h => hne ?_)
      fun h => absurd hmem h, if_pos (D.point_coords hq).symm, D.point_coords hq]
    rw [h, D.coords_point (D.mem_preimages.1 hx').1]
  · rw [if_neg hq]
    refine Finset.sum_eq_zero fun x' hx' => if_neg fun h => hq ?_
    rw [h]
    exact D.point_mem_source (D.mem_preimages.1 hx').1

omit [CompactSpace X] in
/-- A cut-off reading in a chart. -/
theorem extend_reading_apply {k : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (c : Fin g → ℂ) :
    D.toBranchedCharts.extend k (D.psi k) (F.reading k) x c =
      D.psi k (D.toBranchedCharts.point k x) • lineFrame (D.shape k x) (F.value k x c) := by
  rw [D.toBranchedCharts.extend_of_mem hx, smul_apply, reading_apply]

/-- The fields of the intertwiner. -/
theorem exists_fields : ∃ M : ι → ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin 1 → ℂ),
    (∀ k, EqOn (M k) (D.toBranchedCharts.extend k (D.psi k) (F.reading k)) strip) ∧
    ∀ k, (D.toBranchedCharts.read k = id ∧ ContDiff ℝ ∞ (M k) ∧ (∃ C, ∀ x ∈ strip,
        ‖M k x‖ ≤ C ∧ ‖fderiv ℝ (M k) x‖ ≤ C) ∧
        ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ v ∈ CR.realSubspace g,
          M k x v ∈ CR.realSubspace 1) ∨
      ∃ σ : BranchPull g 1, σ.map = D.toBranchedCharts.read k ∧ σ.mult = M k := by
  classical
  have hsm : ∀ k, ContDiffOn ℝ ∞ (D.extend k (D.psi k) (F.reading k)) strip := fun k =>
    D.smooth_extend (D.support_subset k).1 (D.smooth_cut k k).1 (F.smooth_reading k)
  suffices h : ∀ k, ∃ M, EqOn M (D.extend k (D.psi k) (F.reading k)) strip ∧
      ((D.read k = id ∧ ContDiff ℝ ∞ M ∧ (∃ B, ∀ x ∈ strip,
        ‖M x‖ ≤ B ∧ ‖fderiv ℝ M x‖ ≤ B) ∧
        ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ v ∈ CR.realSubspace g,
          M x v ∈ CR.realSubspace 1) ∨
        ∃ σ : BranchPull g 1, σ.map = D.read k ∧ σ.mult = M) by
    choose M h1 h2 using h
    exact ⟨M, h1, h2⟩
  intro k
  by_cases hk : k ∈ D.branched
  · -- a chart about a branch point
    set K₀ : Set (ℝ × ℝ) := equivRealProdCLM '' ((D.chart k).toFun '' tsupport (D.psi k))
    have hKs := (D.support_branched k hk).1
    have hK₀ : IsCompact K₀ := (((isClosed_tsupport _).isCompact).image_of_continuousOn
      ((D.chart k).continuousOn_toFun.mono hKs)).image equivRealProdCLM.continuous
    have hK₀d : K₀ ⊆ D.dom k := by
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact D.coords_mem_dom (hKs hq)
    set M := D.extend k (D.psi k) (F.reading k)
    have hsupp : support M ⊆ K₀ := fun x hx => by
      by_cases hxd : x ∈ D.dom k
      · refine ⟨_, ⟨D.point k x, subset_tsupport _ fun h0 => hx ?_, rfl⟩, D.coords_point hxd⟩
        simp only [M, D.extend_of_mem hxd, h0]
        exact zero_smul ℝ (F.reading k x)
      · exact absurd (D.extend_of_notMem hxd) hx
    have htsupp : tsupport M ⊆ K₀ := closure_minimal hsupp hK₀.isClosed
    have hMs : ContDiff ℝ ∞ M := contDiff_iff_contDiffAt.2 fun x => by
      by_cases hx : x ∈ K₀
      · exact ((hsm k).mono (D.dom_subset k)).contDiffAt ((D.isOpen_dom hk).mem_nhds (hK₀d hx))
      · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
        filter_upwards [hK₀.isClosed.isOpen_compl.mem_nhds hx] with z hz
        exact notMem_support.1 fun h => hz (hsupp h)
    obtain ⟨hm, hc⟩ := D.nondegenerate k hk
    obtain ⟨A, hAm, hAd, hAc, hAi, hAe⟩ := exists_powerPieces
      (show 0 < D.order k by omega) (D.center k) (D.value k) hc
    have hread : D.read k = powerMap (D.order k) (D.center k) (D.value k) (D.scale k) := if_pos hk
    have htgt : ∀ z ∈ (D.chart k).region, z ∈ (D.chart k).target := fun z hz =>
      (D.chart k).target_eq.symm.subset
        ⟨hz, openStrip_subset_closedStrip ((D.region_branched k hk).2.1 hz)⟩
    refine ⟨M, fun x _ => rfl, .inr ⟨{
      map := D.read k
      source := (D.chart k).region
      isOpen_source := (D.chart k).open_region
      source_subset := (D.region_branched k hk).2.1
      differentiableOn := (D.differentiable_read k).differentiableOn
      mapsTo := fun z hz => ?_
      mult := M
      smooth := hMs
      compact := hK₀.of_isClosed_subset (isClosed_tsupport _) htsupp
      support_subset := fun x hx =>
        ((D.chart k).target_eq.subset (hK₀d (htsupp hx))).1
      count := D.order k
      piece := fun l => A l ∩ D.dom k
      measurable := fun l => (hAm l).inter (D.isOpen_dom hk).measurableSet
      disjoint := fun l l' h => (hAd h).mono inter_subset_left inter_subset_left
      piece_subset := fun l x hx => ⟨((D.chart k).target_eq.subset hx.2).1,
        D.deriv_read_ne_zero fun _ => hAc l x hx.1⟩
      injOn := fun l => hread ▸ (hAi l).mono inter_subset_left
      cover := hAe.mono fun x ⟨l, hl⟩ hx => ⟨l, hl, hK₀d (htsupp hx)⟩ }, rfl, rfl⟩⟩
    have h := D.read_mem_closedStrip (k := k) (x := equivRealProdCLM z) (by
      rw [BranchedCharts.dom, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
      exact htgt z hz)
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h
  · obtain ⟨Mx, hM1, hM2, B, hB⟩ := exists_bounded_extension (hsm k) (R := max F.far 0)
      (D.isFarConstant_extend hk (.inl rfl) (F.le_far.1.trans (le_max_left _ _))
        (by
          rintro ⟨j, rfl⟩ s hs t t' ht ht'
          exact (F.reading_far hs).1 t t' ((le_max_left _ _).trans ht)
            ((le_max_left _ _).trans ht'))
        (by
          rintro ⟨j, rfl⟩ s hs t t' ht ht'
          exact (F.reading_far hs).2 t t' (ht.trans (neg_le_neg (le_max_left _ _)))
            (ht'.trans (neg_le_neg (le_max_left _ _)))))
    refine ⟨Mx, hM2, .inl ⟨if_neg hk, hM1, ⟨B, hB⟩, fun x hx he v hv => ?_⟩⟩
    rw [hM2 hx]
    by_cases hxd : x ∈ D.dom k
    · rw [F.extend_reading_apply hxd]
      exact Submodule.smul_mem _ _ (lineFrame_mem_realSubspace (F.value_im hxd he hv))
    · rw [D.extend_of_notMem hxd, zero_apply]
      exact zero_mem _

/-- **The intertwiner.** -/
theorem exists_intertwiner (hg : 0 < g) :
    ∃ I : Intertwiner S S' g, I.sing = D.toBranchedCharts.sing ∧
      I.read = D.toBranchedCharts.read ∧
      ∀ k, EqOn (I.field k) (D.toBranchedCharts.extend k (D.psi k) (F.reading k)) strip := by
  classical
  obtain ⟨M, hM, hkind⟩ := F.exists_fields
  have hpull : ∀ (c : ℝ × ℝ → Fin g → ℂ) i, ∀ x ∈ D.dom i,
      pullFun (D.read i) (M i) c x =
        D.psi i (D.point i x) • lineFrame (D.shape i x) (F.value i x (c (holoMap (D.read i) x))) :=
    fun c i x hx => by
      rw [pullFun, hM i (D.dom_subset i hx), F.extend_reading_apply hx]
  have hpullc : ∀ (c : ℝ × ℝ → Fin g → ℂ) i, ∀ x ∈ D.dom i,
      pullConj (D.read i) (M i) c x = D.psi i (D.point i x) • lineFrame (D.shape i x)
        (conj (deriv (D.read i) (equivRealProdCLM.symm x)) *
          F.value i x (c (holoMap (D.read i) x))) := fun c i x hx => by
    rw [pullConj, hM i (D.dom_subset i hx), F.extend_reading_apply hx, map_smul, smul_eq_mul]
  have hpull0 : ∀ (c : ℝ × ℝ → Fin g → ℂ) i, ∀ x ∈ strip, x ∉ D.dom i →
      pullFun (D.read i) (M i) c x = 0 ∧ pullConj (D.read i) (M i) c x = 0 := fun c i x hx hxd => by
    constructor <;> simp [pullFun, pullConj, hM i hx, D.extend_of_notMem hxd]
  have hglue : ∀ {k i : ι} {x : ℝ × ℝ}, x ∈ strip → (S'.glue k i).mult x ≠ 0 →
      x ∈ D.dom k ∧ D.point k x ∈ (D.chart i).source := by
    intro k i x hx h0
    rw [D.glue_field' k i x hx, glueField] at h0
    split_ifs at h0 with h
    · exact h
    · exact absurd rfl h0
  -- both sums over the charts, with the weights of the transfers
  have hsumpsi : ∀ {q : X}, q ∉ D.bot ∪ D.top →
      ∑ i, (if q ∈ (D.chart i).source then D.psi i q else 0) = 1 := fun {q} hq => by
    rw [← D.sum_psi q hq]
    exact Finset.sum_congr rfl fun i _ => by
      split_ifs with h
      · rfl
      · exact (D.psi_eq_zero hq h).symm
  -- one term of a transfer
  have hterm : ∀ {k i : ι} {x : ℝ × ℝ}, x ∈ D.dom k → D.point k x ∈ (D.chart i).source →
      ∀ v : Fin 1 → ℂ,
      (D.psi k (D.point k x) * D.chi i (D.point k x)) • D.change k i (D.point k x) v =
        (D.psi k (D.point k x) * D.chi i (D.point k x)) • lineFrame (D.shape k x)
          (D.factor k i (D.point k x) *
            lineCoord (D.shape i (D.coords i (D.point k x))) v) ∧
      (D.psi k (D.point k x) * D.chi i (D.point k x)) • D.change k i (D.point k x)
          (cplxSMul (D.lead i (D.coords i (D.point k x)))
            (conj (deriv (S'.glue k i).map (equivRealProdCLM.symm x))) v) =
        (D.psi k (D.point k x) * D.chi i (D.point k x)) • lineFrame (D.shape k x)
          (D.factor k i (D.point k x) * (conj (deriv (S'.glue k i).map (equivRealProdCLM.symm x)) *
            lineCoord (D.shape i (D.coords i (D.point k x))) v)) := by
    intro k i x hx hi v
    by_cases h0 : D.psi k (D.point k x) * D.chi i (D.point k x) = 0
    · simp [h0]
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
    obtain ⟨e1, e2⟩ := D.change_glue hx hi (.inl (subset_tsupport _ h1))
      (.inr (subset_tsupport _ h2)) v
    exact ⟨congrArg _ e1, congrArg _ e2⟩
  have hlc : ∀ {i : ι} {x : ℝ × ℝ}, x ∈ D.dom i → ∀ (r : ℝ) (z : ℂ),
      lineCoord (D.shape i x) (r • lineFrame (D.shape i x) z) = r • z := fun hx r z => by
    rw [← map_smul, lineCoord_lineFrame (D.shape_pos hx)]
  refine ⟨{
    sing := D.sing
    sing_subset := fun y hy => ?_
    read := D.read
    measurable_read := fun k => (D.differentiable_read k).continuous.measurable
    field := M
    kind := hkind
    fixed := fun c k x hx => ?_
    fixed' := fun c k x hx => ?_
    compat := fun k i x hx h0 => ?_
    null := fun k => ?_
    recon := fun χ hχ => ?_ }, rfl, rfl, hM⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    rw [mem_interior_strip_iff, ContinuousLinearEquiv.symm_apply_apply]
    exact D.value_mem k hk
  · -- sections
    beta_reduce
    by_cases hxd : x ∈ D.dom k
    swap
    · rw [(hpull0 c k x hx hxd).1]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [D.glue_field k i x hx, glueField, if_neg fun h => hxd h.1, zero_apply]
    have hq := D.point_notMem hxd
    rw [hpull c k x hxd, ← one_smul ℝ (lineFrame _ _), ← hsumpsi hq, Finset.sum_smul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D.glue_field k i x hx, glueField]
    by_cases hi : D.point k x ∈ (D.chart i).source
    · have hci := D.coords_mem_dom hi
      rw [if_pos ⟨hxd, hi⟩, if_pos hi, (D.glue_point hxd hi).1, hpull c i _ hci,
        D.point_coords hi, D.holoMap_read_coords hxd hi, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, (hterm hxd hi _).1,
        hlc hci, mul_smul_comm, map_smul, ← F.value_eq_factor_mul hxd hi, smul_smul, smul_smul,
        mul_assoc, mul_comm (D.chi i _), D.psi_mul_chi hq]
    · rw [if_neg fun h => hi h.2, if_neg hi, zero_apply, zero_smul, smul_zero]
  · -- forms
    beta_reduce
    by_cases hxd : x ∈ D.dom k
    swap
    · rw [(hpull0 c k x hx hxd).2]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [D.glue_field' k i x hx, glueField, if_neg fun h => hxd h.1, zero_apply]
    have hq := D.point_notMem hxd
    rw [hpullc c k x hxd, ← one_smul ℝ (lineFrame _ _), ← hsumpsi hq, Finset.sum_smul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D.glue_field' k i x hx, glueField]
    by_cases hi : D.point k x ∈ (D.chart i).source
    · have hci := D.coords_mem_dom hi
      have hd : conj (deriv (D.read k) (equivRealProdCLM.symm x)) =
          conj (deriv (S'.glue k i).map (equivRealProdCLM.symm x)) *
            conj (deriv (D.read i) (equivRealProdCLM.symm (D.coords i (D.point k x)))) := by
        rw [← map_mul, mul_comm, D.deriv_read_glue hxd hi]
      rw [if_pos ⟨hxd, hi⟩, if_pos hi, (D.glue_point hxd hi).2, hpullc c i _ hci,
        D.point_coords hi, D.holoMap_read_coords hxd hi, smul_apply,
        ContinuousLinearMap.comp_apply, (hterm hxd hi _).2, hlc hci, mul_smul_comm,
        mul_smul_comm, map_smul, F.value_eq_factor_mul hxd hi, hd, smul_smul, smul_smul,
        mul_assoc (D.psi k _), mul_comm (D.chi i _), D.psi_mul_chi hq]
      congr 2
      ring
    · rw [if_neg fun h => hi h.2, if_neg hi, zero_apply, zero_smul, smul_zero]
  · obtain ⟨hxd, hi⟩ := hglue hx h0
    rw [(D.glue_point hxd hi).2, D.holoMap_read_coords hxd hi]
  · have hfin : {x | x ∈ D.dom k ∧ holoMap (D.read k) x ∈ D.sing}.Finite :=
      (D.sing.finite_toSet.biUnion fun b _ => D.finite_preimages k b).subset
        fun x hx => mem_biUnion hx.2 ⟨hx.1, rfl⟩
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
      (hfin.measure_zero volume)), ae_restrict_mem CR.measurableSet_strip] with x hx hxs h i
    by_contra h0
    exact hx ⟨(hglue hxs h0).1, h⟩
  · -- undoing
    obtain ⟨T, hT⟩ := hχ.compact.isCompact.bddAbove_image continuous_snd.abs.continuousOn
    have hfar : ∀ y : ℝ × ℝ, T < |y.2| → χ y = 0 := fun y hy =>
      image_eq_zero_of_notMem_tsupport fun h => hy.not_ge (hT ⟨y, h, rfl⟩)
    let w₁ : ι → ℝ × ℝ → ℂ := fun i x => ((1 - χ (holoMap (D.read i) x) : ℝ) : ℂ)
    let w₂ : ι → ℝ × ℝ → ℂ := fun i x => w₁ i x /
      conj (deriv (D.read i) (equivRealProdCLM.symm x))
    have hw₁ : ∀ i, ContDiff ℝ ∞ (w₁ i) := fun i => Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub (hχ.smooth.comp (D.contDiff_holoMap_read i)))
    have hctr : ∀ i ∈ D.branched, ∀ᶠ x in 𝓝 (equivRealProdCLM (D.center i)), w₁ i x = 0 := by
      intro i hi
      have hv : holoMap (D.read i) (equivRealProdCLM (D.center i)) =
          equivRealProdCLM (D.value i) := by
        rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, BranchedCharts.read, if_pos hi,
          powerMap, sub_self, zero_pow (by have := (D.nondegenerate i hi).1; omega), mul_zero,
          add_zero]
      filter_upwards [(hv ▸ (D.contDiff_holoMap_read i).continuous.tendsto _).eventually
        (hχ.eventually_one _ (Finset.mem_image.2 ⟨i, hi, rfl⟩))] with z hz
      simp [w₁, hz]
    have hunb : ∀ i ∉ D.branched, ∀ x : ℝ × ℝ, holoMap (D.read i) x = x ∧
        deriv (D.read i) (equivRealProdCLM.symm x) = 1 := fun i hi x => by
      rw [BranchedCharts.read, if_neg hi]
      exact ⟨equivRealProdCLM.apply_symm_apply x, deriv_id _⟩
    have hfar₁ : ∀ i ∉ D.branched, ∀ x ∈ strip, T + 1 ≤ |x.2| → w₁ i x = 1 := fun i hi x _ h => by
      simp [w₁, (hunb i hi x).1, hfar x (by linarith)]
    have hreal₁ : ∀ i, ∀ x ∈ D.dom i, x.1 = 0 ∨ x.1 = 1 → (w₁ i x).im = 0 := fun i x _ _ => by
      simp [w₁]
    have hw₂ : ∀ i, ContDiffOn ℝ ∞ (w₂ i) (D.dom i) := fun i x hx => by
      by_cases h : deriv (D.read i) (equivRealProdCLM.symm x) = 0
      · have hc : i ∈ D.branched ∧ x = equivRealProdCLM (D.center i) := by
          by_contra hne
          refine D.deriv_read_ne_zero (fun hi he => hne ⟨hi, ?_⟩) h
          rw [← he, ContinuousLinearEquiv.apply_symm_apply]
        have hev : ∀ᶠ z in 𝓝 x, w₁ i z = 0 := by rw [hc.2]; exact hctr i hc.1
        refine (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_eventually_nhds (hev.mono fun z hz => ?_)) ?_
        · simp [w₂, hz]
        · simp [w₂, hev.self_of_nhds]
      · have hd : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
            conj (deriv (D.read i) (equivRealProdCLM.symm z)) :=
          Complex.conjCLE.contDiff.comp ((((differentiableOn_univ.1
            ((D.differentiable_read i).differentiableOn.deriv isOpen_univ)).contDiff
              ).restrict_scalars ℝ).comp equivRealProdCLM.symm.contDiff)
        simp only [w₂, div_eq_mul_inv]
        exact ((hw₁ i).contDiffAt.mul
          (hd.contDiffAt.inv ((map_ne_zero (starRingEnd ℂ)).2 h))).contDiffWithinAt
    obtain ⟨n, src, ρ, hρ⟩ := F.exists_fibrePush hg w₁ (fun i => (hw₁ i).contDiffOn) hctr
      ⟨T + 1, 1, hfar₁⟩ hreal₁
    obtain ⟨n', src', σ, hσ⟩ := F.exists_fibrePush hg w₂ hw₂
      (fun i hi => (hctr i hi).mono fun z hz => by simp [w₂, hz])
      ⟨T + 1, 1, fun i hi x hx h => by simp [w₂, hfar₁ i hi x hx h, (hunb i hi x).2]⟩
      fun i x hx he => by
        simp [w₂, (hunb i (D.notMem_branched_of_edge hx he (D.point_mem_source hx)).1 x).2,
          hreal₁ i x hx he]
    let e := finSumFinEquiv (m := n) (n := n')
    let src₀ : Fin (n + n') → ι := fun l => Sum.elim src src' (e.symm l)
    -- the two families of transfers are padded to one list
    let ρ₀ : Fin (n + n') → Transfer g := fun l =>
      Sum.elim ρ (fun l' => zeroTransfer (σ l')) (e.symm l)
    let σ₀ : Fin (n + n') → Transfer g := fun l =>
      Sum.elim (fun l' => zeroTransfer (ρ l')) σ (e.symm l)
    have hpush₁ : ∀ f y, push src₀ ρ₀ f y = push src ρ f y := fun f y => by
      simp only [push]
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp [src₀, ρ₀, zeroTransfer]
    have hpush₂ : ∀ f y, push src₀ σ₀ f y = push src' σ f y := fun f y => by
      simp only [push]
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp [src₀, σ₀, zeroTransfer]
    have hzero : ∀ i, ∀ x ∈ D.dom i, ∀ y ∈ D.sing, holoMap (D.read i) x = y →
        w₁ i x = 0 ∧ w₂ i x = 0 := fun i x _ y hy he => by
      simp [w₁, w₂, he, (hχ.eventually_one y hy).self_of_nhds]
    refine ⟨n + n', src₀, ρ₀, σ₀, fun c y hy => ?_, fun c y hy => ?_, fun f hf k x hx => ?_,
      fun f hf k x hx => ?_⟩
    · rw [hpush₁]
      by_cases hys : y ∈ D.sing
      · rw [(hρ _ y hy).1 fun i x hxd he => (hzero i x hxd y hys he).1,
          (hχ.eventually_one y hys).self_of_nhds, sub_self, zero_smul]
      refine sub_eq_zero.1 (F.eq_zero_of_value hy hys fun m x hxd he => ?_)
      have hq := D.point_notMem hxd
      rw [map_sub, (hρ _ y hy).2 hys m x hxd he, ← Complex.coe_smul, map_smul, smul_eq_mul,
        sub_eq_zero]
      rw [show ((1 - χ y : ℝ) : ℂ) * F.value m x (c y) =
          ∑ i, ((if D.point m x ∈ (D.chart i).source then D.psi i (D.point m x) else 0 : ℝ) : ℂ) *
            (((1 - χ y : ℝ) : ℂ) * F.value m x (c y)) by
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsumpsi hq, Complex.ofReal_one, one_mul]]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : D.point m x ∈ (D.chart i).source
      · have hci := D.coords_mem_dom hi
        rw [if_pos hi, if_pos hi, hpull c i _ hci, hlc hci, D.point_coords hi,
          F.value_eq_factor_mul hxd hi, D.holoMap_read_coords hxd hi, he, Complex.real_smul]
        simp only [w₁, D.holoMap_read_coords hxd hi, he]
        conv_rhs => rw [← D.psi_mul_chi (i := i) hq]
        push_cast
        ring
      · rw [if_neg hi, if_neg hi, Complex.ofReal_zero, zero_mul]
    · rw [hpush₂]
      by_cases hys : y ∈ D.sing
      · rw [(hσ _ y hy).1 fun i x hxd he => (hzero i x hxd y hys he).2,
          (hχ.eventually_one y hys).self_of_nhds, sub_self, zero_smul]
      refine sub_eq_zero.1 (F.eq_zero_of_value hy hys fun m x hxd he => ?_)
      have hq := D.point_notMem hxd
      rw [map_sub, (hσ _ y hy).2 hys m x hxd he, ← Complex.coe_smul, map_smul, smul_eq_mul,
        sub_eq_zero]
      rw [show ((1 - χ y : ℝ) : ℂ) * F.value m x (c y) =
          ∑ i, ((if D.point m x ∈ (D.chart i).source then D.psi i (D.point m x) else 0 : ℝ) : ℂ) *
            (((1 - χ y : ℝ) : ℂ) * F.value m x (c y)) by
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsumpsi hq, Complex.ofReal_one, one_mul]]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : D.point m x ∈ (D.chart i).source
      · have hci := D.coords_mem_dom hi
        have hne : conj (deriv (D.read i)
            (equivRealProdCLM.symm (D.coords i (D.point m x)))) ≠ 0 := by
          refine (map_ne_zero _).2 (D.deriv_read_ne_zero (D.mem_regularDom hci ?_).2)
          rwa [D.holoMap_read_coords hxd hi, he]
        rw [if_pos hi, if_pos hi, hpullc c i _ hci, hlc hci, D.point_coords hi,
          F.value_eq_factor_mul hxd hi, D.holoMap_read_coords hxd hi, he, Complex.real_smul]
        simp only [w₂, w₁, D.holoMap_read_coords hxd hi, he]
        conv_rhs => rw [← D.psi_mul_chi (i := i) hq]
        push_cast
        field_simp
      · rw [if_neg hi, if_neg hi, Complex.ofReal_zero, zero_mul]
    · -- fixed families of sections
      by_cases hxd : x ∈ D.dom k
      swap
      · rw [(hpull0 _ k x hx hxd).1, ← hf k x hx, Finset.sum_eq_zero fun i _ => ?_, smul_zero]
        rw [D.glue_field k i x hx, glueField, if_neg fun h => hxd h.1, zero_apply]
      rw [hpull _ k x hxd, hpush₁]
      by_cases hys : holoMap (D.read k) x ∈ D.sing
      · rw [(hρ _ _ (D.holoMap_read_mem hxd)).1 fun i x hxd he => (hzero i x hxd _ hys he).1,
          (hχ.eventually_one _ hys).self_of_nhds, map_zero, map_zero, smul_zero, sub_self,
          zero_smul]
      rw [(hρ _ _ (D.holoMap_read_mem hxd)).2 hys k x hxd rfl, ← hf k x hx, map_sum,
        Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [D.glue_field k i x hx, glueField]
      by_cases hi : D.point k x ∈ (D.chart i).source
      · rw [if_pos hi, if_pos ⟨hxd, hi⟩, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, (D.glue_point hxd hi).1, (hterm hxd hi _).1, smul_smul]
        simp only [w₁, D.holoMap_read_coords hxd hi]
        rw [← map_smul, ← map_smul]
        congr 1
        simp only [Complex.real_smul]
        push_cast
        ring
      · rw [if_neg hi, if_neg fun h => hi h.2, zero_apply, map_zero, smul_zero, smul_zero]
    · -- fixed families of forms
      by_cases hxd : x ∈ D.dom k
      swap
      · rw [(hpull0 _ k x hx hxd).2, ← hf k x hx, Finset.sum_eq_zero fun i _ => ?_, smul_zero]
        rw [D.glue_field' k i x hx, glueField, if_neg fun h => hxd h.1, zero_apply]
      rw [hpullc _ k x hxd, hpush₂]
      by_cases hys : holoMap (D.read k) x ∈ D.sing
      · rw [(hσ _ _ (D.holoMap_read_mem hxd)).1 fun i x hxd he => (hzero i x hxd _ hys he).2,
          (hχ.eventually_one _ hys).self_of_nhds, map_zero, mul_zero, map_zero, smul_zero,
          sub_self, zero_smul]
      rw [(hσ _ _ (D.holoMap_read_mem hxd)).2 hys k x hxd rfl, ← hf k x hx, Finset.mul_sum,
        map_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [D.glue_field' k i x hx, glueField]
      by_cases hi : D.point k x ∈ (D.chart i).source
      · have hne : conj (deriv (D.read i)
            (equivRealProdCLM.symm (D.coords i (D.point k x)))) ≠ 0 := by
          refine (map_ne_zero _).2
            (D.deriv_read_ne_zero (D.mem_regularDom (D.coords_mem_dom hi) ?_).2)
          rwa [D.holoMap_read_coords hxd hi]
        have hd := congrArg conj (D.deriv_read_glue hxd hi)
        rw [map_mul] at hd
        rw [if_pos hi, if_pos ⟨hxd, hi⟩, smul_apply, ContinuousLinearMap.comp_apply,
          (D.glue_point hxd hi).2, (hterm hxd hi _).2, smul_smul]
        simp only [w₂, w₁, D.holoMap_read_coords hxd hi, ← hd]
        rw [← map_smul, ← map_smul]
        congr 1
        simp only [Complex.real_smul]
        push_cast
        field_simp
      · rw [if_neg hi, if_neg fun h => hi h.2, zero_apply, mul_zero, map_zero, smul_zero,
          smul_zero]

end PushFrame

end BorderedFloer.Strips.Index
