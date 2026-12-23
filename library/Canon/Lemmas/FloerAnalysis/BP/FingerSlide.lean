/-
A lower circle crossing a straight finger is slid over the small circle.
-/
import Canon.Lemmas.FloerAnalysis.BP.BandPants
import Canon.Lemmas.FloerAnalysis.BP.FingerDiffeo
import Canon.Lemmas.FloerAnalysis.BP.FingerMoves
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.FloerAnalysis.BP.BandTranslate.Band

/-!
# Sliding one lower circle over the small circle of a finger

In a straight finger disc the leftmost vertical of the lower circles is passed by the small circle:
the left part of the disc is pressed against the vertical, the lower circle is translated a little
to the right, the small circle is pushed into the strip between the circle and its translate, and
there the two differ by a handleslide over the small circle.

## Main results

* `FloerAnalysis.BP.IsFingerDisc.moveStep_slide`: the handleslide.
* `FloerAnalysis.BP.IsStraightFinger.exists_slide_step`: one vertical fewer.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

open Isotopy (IsBand)

/-- An increasing map that fixes the points outside `(lo, hi)` maps intervals to intervals. -/
theorem mapsTo_coordMap_box {h : ℝ → ℝ} (hh : StrictMono h) {a b : ℝ} (ha : a ≤ h a)
    (hb : h b ≤ b) (J : Set ℝ) : MapsTo (coordMap h) (Ioo a b ×ℂ J) (Ioo a b ×ℂ J) :=
  fun _ hz => ⟨⟨ha.trans_lt (hh hz.1.1), (hh hz.1.2).trans_le hb⟩, hz.2⟩

/-- A disc after a translation of the parameter. -/
theorem IsDisc.comp_add {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {φ : ℂ → S} {O : Set ℂ} (hφ : IsDisc φ O) (c : ℂ) :
    IsDisc (fun z => φ (c + z)) ((fun z => c + z) ⁻¹' O) := by
  have hs : ContDiff ℝ ∞ fun z : ℂ => c + z := contDiff_const.add contDiff_id
  refine ⟨hφ.isOpen.preimage hs.continuous,
    hφ.contMDiffOn.comp hs.contMDiff.contMDiffOn (mapsTo_preimage _ _),
    fun a ha b hb e => add_left_cancel (hφ.injOn ha hb e), fun z hz => ?_⟩
  refine det_mfderiv_comp_pos (g := φ) (hs.contMDiff.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt hz) ?_ (hφ.det_pos _ hz)
  refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det (mfderiv_eq_fderiv.trans
    (((hasFDerivAt_id z).const_add c).fderiv) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c + ·) z = _)).symm
  show 0 < (ContinuousLinearMap.id ℝ ℂ).det
  simp [ContinuousLinearMap.det]

/-- A change of the first coordinate in a disc extends to a diffeomorphism of the surface that
fixes the points whose first coordinate is outside `(lo, hi)` or whose second is outside
`(lo', hi')`. -/
theorem exists_diffeomorph_coordMap {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] {φ : ℂ → S} {O : Set ℂ}
    (hφ : IsDisc φ O) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hh' : ∀ t, 0 < deriv h t)
    {lo hi lo' hi' a b : ℝ} (hlh : lo ≤ hi) (hfix : ∀ t ∉ Ioo lo hi, h t = t) (ha : lo' < a)
    (hb : b < hi') (hO : Icc lo hi ×ℂ Icc lo' hi' ⊆ O) :
    ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ z ∈ O, z.im ∈ Icc a b → e (φ z) = φ (coordMap h z)) ∧
      ∀ x, (∀ z ∈ Icc lo hi ×ℂ Icc lo' hi', z.re ∈ Ioo lo hi → φ z ≠ x) → e x = x := by
  obtain ⟨Θ, hΘ, h1, -, h2⟩ := exists_supportedFamily_coordinate Complex.equivRealProdCLM hh hh'
    hlh hfix ha hb (O := O) fun z h1 h2 => hO ⟨h1, h2⟩
  obtain ⟨e, he, hap, hout⟩ := exists_diffeomorph_of_supportedFamily hφ subset_rfl hΘ
  refine ⟨e, he, fun z hz hr => ?_, fun x hx => ?_⟩
  · rw [hap z hz]
    have h := h1 z hr
    exact congrArg φ (Complex.equivRealProdCLM.injective (h.trans rfl))
  · by_cases hmem : x ∈ φ '' O
    · obtain ⟨z, hz, rfl⟩ := hmem
      rw [hap z hz]
      refine congrArg φ (h2 1 z ?_)
      by_contra hcon
      simp only [not_or, not_not] at hcon
      exact hx z ⟨Ioo_subset_Icc_self hcon.1, Ioo_subset_Icc_self hcon.2⟩ hcon.1 rfl
    · exact hout x hmem

namespace IsFingerDisc

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {O O' : Set ℂ}
  {γ : Fin D.d → Circle → D.Surface} {hγ : IsLowerFamily D γ}

/-- **The handleslide over the small circle.**  The lower circles of `D` and a second family agree
but for the circle `j`; pants between the two circles and the small circle give a move. -/
theorem moveStep_slide (h : IsFingerDisc (withLower D γ hγ) R φ O) (h' : IsFingerDisc D R φ O')
    {j : Fin D.d} (hne : ∀ i, i ≠ j → γ i = D.lower i) {U : Set ℂ} {P : ℂ → D.Surface}
    (hU : IsOpen U) (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hd : ∀ ζ ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ))
    (h3 : P '' sphere 0 3 = range (γ j)) (h4 : P '' sphere 0 (1 / 4) = range (D.lower j))
    (h5 : P '' sphere 1 (1 / 4) = range (discCircle φ (-(1 / 2))))
    (hav : Disjoint (P '' Manifold3.discWithHoles 2) (range h.stabilised.w ∪ h.points))
    (hdis : ∀ i, i ≠ j → Disjoint (P '' Manifold3.discWithHoles 2) (range (D.lower i))) :
    MoveStep ⟨h.stabilised, h.points⟩ ⟨h'.stabilised, h'.points⟩ := by
  refine Or.inr (Or.inr (Or.inl ⟨Diffeomorph.refl 𝓘(ℂ) _ _, by simp; rfl, by simp; rfl,
    Or.inr ⟨rfl, ?_⟩⟩))
  refine ⟨Equiv.refl _, 0, j.succ, (Fin.succ_ne_zero j).symm, ?_, U, P, hU, hsub, hinj, hP, hd,
    hav, ?_, ?_⟩
  · refine Fin.cases (fun _ => rfl) fun i hi => ?_
    show range (D.lower i) = range (γ i)
    rw [hne i fun e => hi (congrArg Fin.succ e)]
  · refine Fin.cases (fun h0 => absurd rfl h0) fun i _ hi => ?_
    show Disjoint _ (range (γ i))
    rw [hne i fun e => hi (congrArg Fin.succ e)]
    exact hdis i fun e => hi (congrArg Fin.succ e)
  · show _ = ({range (discCircle φ (-(1 / 2))), range (γ j), range (D.lower j)} : Set (Set _))
    rw [h3, h4, h5]
    ext A
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto

end IsFingerDisc

namespace IsStraightFinger

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {C : Finset ℝ}

/-- A straight finger after a change of the first coordinate. -/
theorem comp_coordMap (hφ : IsStraightFinger D R φ C) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hh' : ∀ t, 0 < deriv h t) (hmap : MapsTo (coordMap h) fingerBox fingerBox) {C' : Finset ℝ}
    (hsub : C' ⊆ C) (hC : ∀ x ∈ Ioo (-(11 / 5) : ℝ) 3, h x ∈ C ↔ x ∈ C') :
    IsStraightFinger D R (φ ∘ coordMap h) C' where
  finite := hφ.finite
  isDisc := hφ.isDisc.comp_coordMap isOpen_fingerBox hh hh' hmap
  avoids := hφ.avoids.mono_left (by rw [image_comp]; exact image_mono hmap.image_subset)
  mem_lower z hz := (hφ.mem_lower _ (hmap hz)).trans (hC z.re hz.1)
  lt c hc := hφ.lt c (hsub hc)
  one_notMem h1 := hφ.one_notMem (hsub h1)
  three_halves_notMem h1 := hφ.three_halves_notMem (hsub h1)

/-- A vertical of the lower circles in a straight finger lies in one of them. -/
theorem exists_lower_vertical (hφ : IsStraightFinger D R φ C) {c : ℝ} (hc : c ∈ C)
    (hc1 : c < 1) :
    ∃ j, ∀ z ∈ ({c} : Set ℝ) ×ℂ Icc (-(29 / 10)) (29 / 10), φ z ∈ range (D.lower j) := by
  set V : Set ℂ := ({c} : Set ℝ) ×ℂ Icc (-(29 / 10)) (29 / 10)
  have hlt := hφ.lt c hc
  have hVbox : V ⊆ fingerBox := fun z hz => by
    have h1 : z.re = c := hz.1
    exact ⟨⟨by linarith, by linarith⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hsub : φ '' V ⊆ ⋃ i, range (D.lower i) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hφ.mem_lower z (hVbox hz)).2 ((show z.re = c from hz.1) ▸ hc)
  have hVp : IsPreconnected V := (((convex_singleton c).linear_preimage Complex.reLm).inter
    ((convex_Icc (-(29 / 10) : ℝ) (29 / 10)).linear_preimage Complex.imLm)).isPreconnected
  have hpre : IsPreconnected (φ '' V) :=
    hVp.image _ (hφ.isDisc.contMDiffOn.continuousOn.mono hVbox)
  have h0 : (⟨c, 0⟩ : ℂ) ∈ V := ⟨rfl, by norm_num, by norm_num⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub (mem_image_of_mem φ h0))
  refine ⟨j, fun z hz => ?_⟩
  by_contra hzj
  set A : Set D.Surface := ⋃ i, ⋃ (_ : i ≠ j), range (D.lower i)
  have hA : IsClosed A := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
    (D.isClosed_circles i).1
  have hzA : φ z ∈ A := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub (mem_image_of_mem φ hz))
    exact mem_iUnion₂.2 ⟨i, fun e => hzj (e ▸ hi), hi⟩
  obtain ⟨x, -, hx1, hx2⟩ := isPreconnected_closed_iff.1 hpre _ A (D.isClosed_circles j).1 hA
    (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
      rcases eq_or_ne i j with rfl | hij
      · exact Or.inl hi
      · exact Or.inr (mem_iUnion₂.2 ⟨i, hij, hi⟩))
    ⟨_, mem_image_of_mem φ h0, hj⟩ ⟨_, mem_image_of_mem φ hz, hzA⟩
  obtain ⟨i, hij, hi⟩ := mem_iUnion₂.1 hx2
  exact disjoint_left.1 (D.lower_disjoint hij) hi hx1

set_option maxHeartbeats 400000 in
/-- **One vertical is passed.**  If some vertical of a straight finger lies left of `1`, the
finger is joined by moves to a straight finger with the same tip and one vertical fewer. -/
theorem exists_slide_step (hφ : IsStraightFinger D R φ C)
    (hR : Disjoint R ((⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j))) {c : ℝ} (hc : c ∈ C)
    (hc1 : c < 1) (hmin : ∀ x ∈ C, c ≤ x) :
    ∃ (φ' : ℂ → D.Surface) (hφ' : IsStraightFinger D R φ' (C.erase c)), φ' 1 = φ 1 ∧
      Relation.ReflTransGen MoveStep ⟨hφ.isFingerDisc.stabilised, hφ.isFingerDisc.points⟩
        ⟨hφ'.isFingerDisc.stabilised, hφ'.isFingerDisc.points⟩ := by
  have hc9 := hφ.lt c hc
  obtain ⟨j, hj⟩ := hφ.exists_lower_vertical hc hc1
  -- a gap about the vertical
  obtain ⟨w, hw, hwlo, hwhi, hgap⟩ : ∃ w > 0, 9 / 10 < c - w ∧ c + w < 1 ∧
      ∀ x ∈ C, x ∈ Icc (c - w) (c + w) → x = c := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (C.erase c).finite_toSet.isClosed.isOpen_compl c (by simp)
    have h := min_le_left (ε / 2) (min ((c - 9 / 10) / 2) ((1 - c) / 2))
    have h' := (min_le_right (ε / 2) _).trans (min_le_left ((c - 9 / 10) / 2) ((1 - c) / 2))
    have h'' := (min_le_right (ε / 2) _).trans (min_le_right ((c - 9 / 10) / 2) ((1 - c) / 2))
    refine ⟨min (ε / 2) (min ((c - 9 / 10) / 2) ((1 - c) / 2)),
      lt_min (half_pos hε) (lt_min (by linarith) (by linarith)), by linarith,
      by linarith, fun x hx hx' => ?_⟩
    by_contra hne
    refine hball ?_ (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hx⟩))
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx'.1, hx'.2]
  -- the band of the lower circle
  have hKc : IsClosed (R ∪ {φ 1}) := (hφ.finite.union (finite_singleton _)).isClosed
  have hjK : Disjoint (range (D.lower j)) (R ∪ {φ 1}) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    rcases hx' with hx' | hx'
    · exact disjoint_left.1 hR hx' (Or.inl (mem_iUnion.2 ⟨j, hx⟩))
    · rw [mem_singleton_iff] at hx'
      exact hφ.isFingerDisc.tip (mem_iUnion.2 ⟨j, hx' ▸ hx⟩)
  obtain ⟨G₁, hG₁, hcore₁, hoff₁⟩ := exists_band_of_lower D j hKc hjK
  have hbox : Icc (c - w) (c + w) ×ℂ Icc (-(29 / 10)) (29 / 10) ⊆ fingerBox := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hseg : ∀ z ∈ Icc (c - w) (c + w) ×ℂ Icc (-(29 / 10)) (29 / 10),
      φ z ∈ (range fun s => G₁ (s, 0)) ↔ z.re = c := fun z hz => by
    rw [hcore₁]
    exact ⟨fun h => hgap _ ((hφ.mem_lower z (hbox hz)).1 (mem_iUnion.2 ⟨j, h⟩)) hz.1,
      fun h => hj z ⟨h, hz.2⟩⟩
  obtain ⟨G, hGG, hG, η, hη, hηw, hside⟩ := exists_band_side hG₁ hφ.isDisc hw (by norm_num)
    hbox hseg
  have hcore : (range fun s => G (s, 0)) = range (D.lower j) := by
    rcases hGG with rfl | rfl <;> simpa using hcore₁
  have hoff : ∀ p : ℝ × ℝ, |p.2| < 1 →
      G p ∉ R ∪ {φ 1} ∧ G p ∉ range D.w ∧ ∀ i, i ≠ j → G p ∉ range (D.lower i) := by
    rcases hGG with rfl | rfl
    · exact hoff₁
    · exact fun p hp => hoff₁ (p.1, -p.2) (by simpa using hp)
  -- pressing the left part against the vertical
  set δ : ℝ := min (η / 4) ((c - 9 / 10) / 8)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδη : 4 * δ ≤ η := by linarith [min_le_left (η / 4) ((c - 9 / 10) / 8)]
  have hδc : 8 * δ ≤ c - 9 / 10 := by linarith [min_le_right (η / 4) ((c - 9 / 10) / 8)]
  obtain ⟨hl, hls, hl', hl_aff, hl_fix⟩ := exists_increasing_fix (lo := -(43 / 20))
    (hi := c - δ / 4) (a := -(21 / 10)) (b := 9 / 10) (m := 2 * δ / 3) (d := c - 8 * δ / 5)
    (by linarith) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
  have hlm : StrictMono hl := strictMono_of_deriv_pos hl'
  have hla : hl (-(21 / 10)) = c - 3 * δ := by
    rw [hl_aff _ ⟨le_rfl, by norm_num⟩]; ring
  have hlb : hl (9 / 10) = c - δ := by rw [hl_aff _ ⟨by norm_num, le_rfl⟩]; ring
  have hCfix : ∀ x ∈ C, hl x = x := fun x hx =>
    hl_fix x fun h => by linarith [h.2, hmin x hx]
  have hlmap : MapsTo (coordMap hl) fingerBox fingerBox :=
    mapsTo_coordMap_box hlm (hl_fix _ fun h => by linarith [h.1]).ge
      (hl_fix _ fun h => by linarith [h.2]).le _
  have hφL : IsStraightFinger D R (φ ∘ coordMap hl) C :=
    hφ.comp_coordMap hls hl' hlmap subset_rfl fun x _ =>
      ⟨fun h => by rwa [hlm.injective (hCfix _ h)] at h, fun h => (hCfix x h).symm ▸ h⟩
  have hL1 : φ (coordMap hl 1) = φ 1 :=
    congrArg φ (Complex.ext (hl_fix 1 fun h => by linarith [h.2]) rfl)
  have hleft : ∀ z ∈ closedBall (-(1 / 2) : ℂ) (7 / 5),
      coordMap hl z ∈ Icc (c - 3 * δ) (c - δ) ×ℂ Icc (-(7 / 5)) (7 / 5) := fun z hz => by
    rw [mem_closedBall_iff_norm] at hz
    have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hz)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hz)
    simp at h1 h2
    refine ⟨⟨?_, ?_⟩, h2⟩
    · exact hla ▸ hlm.monotone (by linarith [h1.1])
    · exact hlb ▸ hlm.monotone (by linarith [h1.2])
  have hneg : ∀ z ∈ closedBall (-(1 / 2) : ℂ) (7 / 5),
      bandHeight G ((φ ∘ coordMap hl) z) < 0 := fun z hz => by
    obtain ⟨h1, h2⟩ := hleft z hz
    exact (hside _ ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
      by linarith [h2.1], by linarith [h2.2]⟩).2.2 (by linarith [h1.2])
  have step1 : MoveStep ⟨hφ.isFingerDisc.stabilised, hφ.isFingerDisc.points⟩
      ⟨hφL.isFingerDisc.stabilised, hφL.isFingerDisc.points⟩ := by
    obtain ⟨e, he, heq, hfix⟩ := exists_diffeomorph_coordMap hφ.isDisc hls hl'
      (lo' := -(14 / 5)) (hi' := 14 / 5) (a := -(5 / 2)) (b := 5 / 2)
      (by linarith) hl_fix (by norm_num) (by norm_num) fun z hz =>
        ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    refine Or.inl (hφ.isFingerDisc.areDiffeomorphic_of_fixes hφL.isFingerDisc e he
      (fun x hx => hfix x ?_) fun z hz => ?_)
    · rintro z ⟨hz1, hz2⟩ hzr rfl
      have hzb : z ∈ fingerBox :=
        ⟨⟨by linarith [hz1.1], by linarith [hz1.2]⟩, by linarith [hz2.1], by linarith [hz2.2]⟩
      rcases hx with ((hx | hx) | hx) | hx
      · linarith [hzr.2, hmin _ ((hφ.mem_lower z hzb).1 hx)]
      · exact disjoint_left.1 hφ.avoids (mem_image_of_mem φ hzb) (Or.inl (Or.inl hx))
      · exact disjoint_left.1 hφ.avoids (mem_image_of_mem φ hzb) (Or.inl (Or.inr hx))
      · exact disjoint_left.1 hφ.avoids (mem_image_of_mem φ hzb) (Or.inr hx)
    · rw [mem_closedBall_zero_iff] at hz
      have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
      exact heq z (closedBall_subset_fingerBox (mem_closedBall_zero_iff.2 hz))
        ⟨by linarith [h2.1], by linarith [h2.2]⟩
  -- the translate
  obtain ⟨σ, hσ, hσt⟩ := exists_small_height hG
    (b := hφL.isFingerDisc.stabilised.upper)
    (fun l => (hφL.isFingerDisc.stabilised.upper_isSmoothEmbedding l).contMDiff)
    (σ₀ := 1 / 4) (by norm_num) (by norm_num)
  have hσ1 : σ < 1 := hσ.2.trans (by norm_num)
  have hσabs : |σ| < 1 := by rwa [abs_of_pos hσ.1]
  have hσ4 : |σ| < 1 / 4 := by rw [abs_of_pos hσ.1]; exact hσ.2
  set γ : Fin D.d → Circle → D.Surface := update D.lower j (bandTranslate hG σ)
  have hγ : IsLowerFamily D γ :=
    isLowerFamily_translate hG hcore (fun p hp => (hoff p hp).2) hσ4 fun l => hσt l.succ
  have hγmem : ∀ x ∈ ⋃ i, range (γ i),
      (∃ i, i ≠ j ∧ x ∈ range (D.lower i)) ∨ ∃ θ, G (θ, σ) = x := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rcases eq_or_ne i j with rfl | hij
    · simp only [γ, update_self, range_bandTranslate] at hi
      exact Or.inr hi
    · simp only [γ, update_of_ne hij] at hi
      exact Or.inl ⟨i, hij, hi⟩
  have hheight : ∀ θ, bandHeight G (G (θ, σ)) = σ := fun θ =>
    bandHeight_apply hG (q := (θ, σ)) hσabs
  have htip : φ 1 ∉ ⋃ i, range (γ i) := fun h => by
    rcases hγmem _ h with ⟨i, -, hi⟩ | ⟨θ, hθ⟩
    · exact hφ.isFingerDisc.tip (mem_iUnion.2 ⟨i, hi⟩)
    · exact (hoff (θ, σ) hσabs).1 (Or.inr hθ)
  have hfL : IsFingerDisc (withLower D γ hγ) R (φ ∘ coordMap hl) fingerBox :=
    { finite := hφ.finite
      isDisc := hφL.isDisc
      subset := closedBall_subset_fingerBox
      avoids := hφL.isFingerDisc.avoids
      avoids_lower := by
        refine disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ hx
        rcases hγmem _ hx with ⟨i, -, hi⟩ | ⟨θ, hθ⟩
        · exact disjoint_left.1 hφL.isFingerDisc.avoids_lower (mem_image_of_mem _ hz)
            (mem_iUnion.2 ⟨i, hi⟩)
        · have := hneg z hz
          rw [← hθ, hheight] at this
          linarith [hσ.1]
      tip := fun h => htip (by rw [← hL1]; exact h)
      transverse := fun i s t hst => by
        show ((starRingEnd ℂ) (HeegaardFloer.velocity (γ i) s) * _).im ≠ 0
        replace hst : γ i s = _ := hst
        rcases eq_or_ne i j with hij | hij
        · simp only [hij, γ, update_self] at hst ⊢
          exact im_velocity_bandTranslate_ne_zero hG hσabs
            (hφL.isFingerDisc.stabilised.upper_isSmoothEmbedding 0).contMDiff (hσt 0) hst
        · simp only [γ, update_of_ne hij] at hst ⊢
          exact hφL.isFingerDisc.transverse i s t hst }
  have step2 : MoveStep ⟨hφL.isFingerDisc.stabilised, hφL.isFingerDisc.points⟩
      ⟨hfL.stabilised, hfL.points⟩ := by
    refine hφL.isFingerDisc.moveStep_lower hfL (hR.mono_right subset_union_right)
      (isSmoothCircleIsotopy_translate hG hcore (fun p hp => (hoff p hp).2.2) hσ.1 hσ1 ?_ ?_)
    · intro θ a ha hmem
      have hab : |a| < 1 := by rw [abs_of_nonneg ha.1]; linarith [ha.2]
      have hball : ∀ z ∈ closedBall (-(1 / 2) : ℂ) (7 / 5),
          (φ ∘ coordMap hl) z ≠ G (θ, a) := fun z hz he => by
        have := hneg z hz
        rw [he, bandHeight_apply hG (q := (θ, a)) hab] at this
        linarith [ha.1]
      rcases hmem with (hm | (hm | hm) | hm) | hm
      · rw [hφL.isFingerDisc.range_w] at hm
        rcases hm with hm | hm
        · exact hball 0 (by simp; norm_num) hm.symm
        · exact (hoff (θ, a) hab).2.1 hm
      · exact (hoff (θ, a) hab).1 (Or.inr (hm.trans hL1))
      · exact hball (-1) (by simp; norm_num [dist_eq_norm]) hm.symm
      · exact (hoff (θ, a) hab).1 (Or.inl hm)
      · rw [range_discCircle] at hm
        obtain ⟨z, hz, he⟩ := hm
        exact hball z (IsFingerDisc.left_subset (sphere_subset_closedBall hz)) he
    · intro i _
      refine disjoint_right.2 fun x hx hxi => ?_
      have hxl : x ∈ ⋃ i, range (D.lower i) := mem_iUnion.2 ⟨i, hxi⟩
      have hball : ∀ z ∈ closedBall (-(1 / 2) : ℂ) (7 / 5), (φ ∘ coordMap hl) z ≠ x :=
        fun z hz he => disjoint_left.1 hφL.isFingerDisc.avoids_lower
          (mem_image_of_mem _ hz) (he ▸ hxl)
      rcases hx with (hm | (hm | hm) | hm) | hm
      · rw [hφL.isFingerDisc.range_w] at hm
        rcases hm with hm | ⟨m, rfl⟩
        · exact hball 0 (by simp; norm_num) hm.symm
        · exact D.w_notMem m (Or.inl hxl)
      · exact hφL.isFingerDisc.tip (hm ▸ hxl)
      · exact hball (-1) (by simp; norm_num [dist_eq_norm]) hm.symm
      · exact disjoint_left.1 hR hm (Or.inl hxl)
      · rw [range_discCircle] at hm
        obtain ⟨z, hz, he⟩ := hm
        exact hball z (IsFingerDisc.left_subset (sphere_subset_closedBall hz)) he
  -- the strip right of the vertical lies below the translate
  obtain ⟨η₂, hη₂, hη₂η, hlow⟩ : ∃ η₂ > 0, η₂ ≤ η ∧
      ∀ z ∈ Icc (c - η) (c + η₂) ×ℂ Icc (-(14 / 5)) (14 / 5), bandHeight G (φ z) < σ := by
    set N : Set ℂ := Icc (c - η) (c + η) ×ℂ Icc (-(29 / 10)) (29 / 10)
    have hNO : N ⊆ fingerBox := fun z hz =>
      hbox ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
    set W : Set ℂ := (fingerBox ∩ φ ⁻¹' (G '' {q | |q.2| < 1})) ∩
      (fun z => bandHeight G (φ z)) ⁻¹' Iio σ
    have hV : IsOpen (fingerBox ∩ φ ⁻¹' (G '' {q | |q.2| < 1})) :=
      hφ.isDisc.contMDiffOn.continuousOn.isOpen_inter_preimage isOpen_fingerBox (isOpen_band hG)
    have hW : IsOpen W :=
      ((continuousOn_bandHeight hG).comp (hφ.isDisc.contMDiffOn.continuousOn.mono
        inter_subset_left) fun z hz => hz.2).isOpen_inter_preimage hV isOpen_Iio
    have hsegW : ({c} : Set ℝ) ×ℂ Icc (-(14 / 5)) (14 / 5) ⊆ W := fun z hz => by
      have hzc : z.re = c := hz.1
      have hzN : z ∈ N := ⟨⟨by linarith, by linarith⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      refine ⟨⟨hNO hzN, (hside z hzN).1⟩, ?_⟩
      obtain ⟨s, hs⟩ : φ z ∈ range fun s => G (s, 0) :=
        hcore ▸ hj z ⟨hzc, hzN.2⟩
      show bandHeight G (φ z) < σ
      rw [← hs, bandHeight_apply hG (q := (s, 0)) (by simp)]
      exact hσ.1
    obtain ⟨r, hr, hrW⟩ :=
      (isCompact_singleton.reProdIm isCompact_Icc).exists_cthickening_subset_open hW hsegW
    refine ⟨min r η, lt_min hr hη, min_le_right _ _, fun z hz => ?_⟩
    rcases lt_or_ge z.re c with hlt | hge
    · exact ((hside z ⟨⟨hz.1.1, by linarith⟩,
        by linarith [hz.2.1], by linarith [hz.2.2]⟩).2.2 hlt).trans hσ.1
    · refine (hrW (mem_cthickening_of_dist_le z ⟨c, z.im⟩ r _ ⟨rfl, hz.2⟩ ?_)).2
      have h1 : z - ⟨c, z.im⟩ = ((z.re - c : ℝ) : ℂ) := Complex.ext (by simp) (by simp)
      rw [dist_eq_norm, h1, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hz.1.2, min_le_left r η]
  have hη₂w : η₂ ≤ w := hη₂η.trans hηw
  -- pushing the left part into the strip
  obtain ⟨he, hes, he', he_aff, he_fix⟩ := exists_increasing_fix (lo := c - 4 * δ)
    (hi := c + η₂) (a := c - 3 * δ) (b := c - δ) (m := η₂ / (8 * δ))
    (d := c + η₂ / 4 - η₂ / (8 * δ) * (c - 3 * δ))
    (div_pos hη₂ (by linarith)) (by linarith) (by linarith) (by linarith)
    (by
      rw [show η₂ / (8 * δ) * (c - 3 * δ) + (c + η₂ / 4 - η₂ / (8 * δ) * (c - 3 * δ)) =
        c + η₂ / 4 by ring]
      linarith)
    (by
      rw [show η₂ / (8 * δ) * (c - δ) + (c + η₂ / 4 - η₂ / (8 * δ) * (c - 3 * δ)) =
        c + η₂ / 2 by field_simp; ring]
      linarith)
  have hem : StrictMono he := strictMono_of_deriv_pos he'
  have hea : he (c - 3 * δ) = c + η₂ / 4 := by
    rw [he_aff _ ⟨le_rfl, by linarith⟩]; ring
  have heb : he (c - δ) = c + η₂ / 2 := by
    rw [he_aff _ ⟨by linarith, le_rfl⟩]; field_simp; ring
  obtain ⟨h, hhs, hh', hh_lo, hh_hi⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (f := fun x => c + η₂ / 8 + (x + 11 / 5) * (η₂ / 8)) (g := he ∘ hl)
    (by fun_prop) (hes.comp hls)
    (fun t => by
      rw [((((hasDerivAt_id' t).add_const _).mul_const _).const_add _).deriv]
      linarith)
    (fun t => by
      rw [deriv_comp t (hes.differentiable (by simp) _) (hls.differentiable (by simp) _)]
      exact mul_pos (he' _) (hl' t))
    (a := -(41 / 20)) (b := -2) (by norm_num) (by
      have h1 : c + η₂ / 4 ≤ he (hl (-2)) := hea ▸ hem.monotone (hla ▸ hlm.monotone (by norm_num))
      show c + η₂ / 8 + (-(41 / 20) + 11 / 5) * (η₂ / 8) < he (hl (-2))
      linarith)
  have hhm : StrictMono h := strictMono_of_deriv_pos hh'
  have hh_start : h (-(11 / 5)) = c + η₂ / 8 := by rw [hh_lo _ (by norm_num)]; ring
  have hh_gt : ∀ x, -(11 / 5) < x → c + η₂ / 8 < h x := fun x hx => hh_start ▸ hhm hx
  have hh_fix : ∀ x, c + η₂ ≤ x → h x = x := fun x hx => by
    rw [hh_hi x (by linarith)]
    show he (hl x) = x
    rw [hl_fix x fun h => by linarith [h.2], he_fix x fun h => by linarith [h.2]]
  have hmap : MapsTo (coordMap h) fingerBox fingerBox :=
    mapsTo_coordMap_box hhm (by linarith [hh_start]) (hh_fix 3 (by linarith)).le _
  have hgt : ∀ x ∈ C, x ≠ c → c + η₂ ≤ x := fun x hx hne => by
    by_contra hlt
    exact hne (hgap x hx ⟨by linarith [hmin x hx], by linarith⟩)
  have hφ' : IsStraightFinger D R (φ ∘ coordMap h) (C.erase c) :=
    hφ.comp_coordMap hhs hh' hmap (Finset.erase_subset _ _) fun x hx => by
      refine ⟨fun hxC => ?_, fun hxC => ?_⟩
      · have h2 := hgt _ hxC (by linarith [hh_gt x hx.1] : h x ≠ c)
        have h3 : h x = x := hhm.injective (hh_fix _ h2)
        rw [h3] at hxC h2
        exact Finset.mem_erase.2 ⟨by linarith, hxC⟩
      · obtain ⟨hne, hxC⟩ := Finset.mem_erase.1 hxC
        rw [hh_fix x (hgt x hxC hne)]
        exact hxC
  have h11 : φ (coordMap h 1) = φ 1 :=
    congrArg φ (Complex.ext (hh_fix 1 (by linarith)) rfl)
  have hh_left : ∀ z ∈ closedBall (-(1 / 2) : ℂ) (7 / 5),
      coordMap h z ∈ Icc (c + η₂ / 4) (c + η₂ / 2) ×ℂ Icc (-(7 / 5)) (7 / 5) := fun z hz => by
    obtain ⟨h1, h2⟩ := hleft z hz
    have hz' : -2 ≤ z.re := by
      rw [mem_closedBall_iff_norm] at hz
      have := abs_le.1 ((Complex.abs_re_le_norm _).trans hz)
      simp at this
      linarith
    have h3 : h z.re = he (hl z.re) := hh_hi _ hz'
    refine ⟨⟨?_, ?_⟩, h2⟩
    · show _ ≤ h z.re
      rw [h3, ← hea]
      exact hem.monotone h1.1
    · show h z.re ≤ _
      rw [h3, ← heb]
      exact hem.monotone h1.2
  have hinside : ∀ z ∈ closedBall (-(1 / 2) : ℂ) (7 / 5),
      (φ ∘ coordMap h) z ∈ G '' (univ ×ˢ Ioo 0 σ) := fun z hz => by
    obtain ⟨h1, h2⟩ := hh_left z hz
    obtain ⟨⟨q, hq, he⟩, hpos, -⟩ := hside (coordMap h z)
      ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
    have h3 := hlow (coordMap h z)
      ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
    have h4 := hpos (by linarith [h1.1])
    rw [← he, bandHeight_apply hG hq] at h3 h4
    exact ⟨q, ⟨mem_univ _, h4, h3⟩, he⟩
  have hf' : IsFingerDisc (withLower D γ hγ) R (φ ∘ coordMap h) fingerBox :=
    { finite := hφ.finite
      isDisc := hφ'.isDisc
      subset := closedBall_subset_fingerBox
      avoids := hφ'.isFingerDisc.avoids
      avoids_lower := by
        refine disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ hx
        rcases hγmem _ hx with ⟨i, -, hi⟩ | ⟨θ, hθ⟩
        · exact disjoint_left.1 hφ'.isFingerDisc.avoids_lower (mem_image_of_mem _ hz)
            (mem_iUnion.2 ⟨i, hi⟩)
        · obtain ⟨q, hq, he⟩ := hinside z hz
          have hlt := hq.2.2
          rw [← (hG.injective q (θ, σ) (by rw [abs_of_pos hq.2.1]; linarith) hσabs
            (he.trans hθ.symm)).1.symm] at hlt
          exact lt_irrefl _ hlt
      tip := fun hx => htip (by rw [← h11]; exact hx)
      transverse := fun i s t hst => by
        show ((starRingEnd ℂ) (HeegaardFloer.velocity (γ i) s) * _).im ≠ 0
        replace hst : γ i s = _ := hst
        rcases eq_or_ne i j with hij | hij
        · simp only [hij, γ, update_self] at hst ⊢
          set z : ℂ := 1 / 2 + t with hz_def
          have hz2 : z ∈ closedBall (0 : ℂ) 2 :=
            (ball_half_subset (c := 1 / 2) (by simp)).2.1 (by simp [hz_def, Circle.norm_coe])
          have hzb : z ∈ fingerBox := closedBall_subset_fingerBox hz2
          have hre : -(1 / 2) ≤ z.re := by
            have := abs_le.1 ((Complex.abs_re_le_norm (t : ℂ)).trans (Circle.norm_coe t).le)
            simp [hz_def]
            linarith
          have him : z.im ∈ Icc (-1 : ℝ) 1 := by
            have := abs_le.1 ((Complex.abs_im_le_norm (t : ℂ)).trans (Circle.norm_coe t).le)
            simp [hz_def]
            exact ⟨by linarith, this.2⟩
          have hbig : c + η₂ < hl z.re := by
            by_contra hle
            obtain ⟨θ, hθ⟩ : bandTranslate hG σ s ∈ range fun θ => G (θ, σ) :=
              range_bandTranslate hG σ ▸ mem_range_self s
            have h3 : h z.re = he (hl z.re) := hh_hi _ (by linarith)
            have h4 : h z.re ≤ c + η₂ := by
              rw [h3, ← he_fix (c + η₂) fun h => lt_irrefl _ h.2]
              exact hem.monotone (not_lt.1 hle)
            have := hlow (coordMap h z) ⟨⟨by
              show c - η ≤ h z.re
              linarith [hh_gt z.re (by linarith)], h4⟩, by
              show -(14 / 5) ≤ z.im
              linarith [him.1], by show z.im ≤ 14 / 5; linarith [him.2]⟩
            rw [show φ (coordMap h z) = G (θ, σ) from hst.symm.trans hθ.symm, hheight] at this
            exact lt_irrefl _ this
          have hev : (φ ∘ coordMap h) =ᶠ[𝓝 z] φ ∘ coordMap hl := by
            have h1 : ∀ᶠ y in 𝓝 z, c + η₂ < hl y.re ∧ -2 < y.re :=
              ((hls.continuous.comp Complex.continuous_re).continuousAt.eventually_const_lt
                hbig).and (Complex.continuous_re.continuousAt.eventually_const_lt (by linarith))
            filter_upwards [h1] with y hy
            refine congrArg φ (Complex.ext ?_ rfl)
            show h y.re = hl y.re
            rw [hh_hi y.re hy.2.le]
            exact he_fix _ fun h => by linarith [h.2]
          have hst' : bandTranslate hG σ s = discCircle (φ ∘ coordMap hl) (1 / 2) t :=
            hst.trans hev.self_of_nhds
          have hv : HeegaardFloer.velocity (discCircle (φ ∘ coordMap h) (1 / 2)) t =
              HeegaardFloer.velocity (discCircle (φ ∘ coordMap hl) (1 / 2)) t := by
            rw [hφ'.isDisc.velocity_discCircle hzb, hφL.isDisc.velocity_discCircle hzb,
              hev.mfderiv_eq]
            rfl
          rw [hv]
          exact im_velocity_bandTranslate_ne_zero hG hσabs
            (hφL.isFingerDisc.stabilised.upper_isSmoothEmbedding 0).contMDiff (hσt 0) hst'
        · simp only [γ, update_of_ne hij] at hst ⊢
          exact hφ'.isFingerDisc.transverse i s t hst }
  have step3 : MoveStep ⟨hfL.stabilised, hfL.points⟩ ⟨hf'.stabilised, hf'.points⟩ := by
    obtain ⟨e, hep, heq, hfix⟩ := exists_diffeomorph_coordMap hφ.isDisc hes he'
      (lo' := -(14 / 5)) (hi' := 14 / 5) (a := -(5 / 2)) (b := 5 / 2)
      (by linarith) he_fix (by norm_num) (by norm_num) fun z hz =>
        ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    refine Or.inl (hfL.areDiffeomorphic_of_fixes hf' e hep (fun x hx => hfix x ?_) fun z hz => ?_)
    · rintro z ⟨hz1, hz2⟩ hzr rfl
      have hzb : z ∈ fingerBox :=
        ⟨⟨by linarith [hz1.1], by linarith [hz1.2]⟩, by linarith [hz2.1], by linarith [hz2.2]⟩
      rcases hx with ((hx | hx) | hx) | hx
      · rcases hγmem _ hx with ⟨i, hij, hi⟩ | ⟨θ, hθ⟩
        · have hzc : z.re = c := hgap _ ((hφ.mem_lower z hzb).1 (mem_iUnion.2 ⟨i, hi⟩))
            ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
          exact disjoint_left.1 (D.lower_disjoint hij) hi
            (hj z ⟨hzc, by linarith [hz2.1], by linarith [hz2.2]⟩)
        · have := hlow z ⟨⟨by linarith [hz1.1], hz1.2⟩, hz2⟩
          rw [← hθ, hheight] at this
          exact lt_irrefl _ this
      · exact disjoint_left.1 hφ.avoids (mem_image_of_mem φ hzb) (Or.inl (Or.inl hx))
      · exact disjoint_left.1 hφ.avoids (mem_image_of_mem φ hzb) (Or.inl (Or.inr hx))
      · exact disjoint_left.1 hφ.avoids (mem_image_of_mem φ hzb) (Or.inr hx)
    · rw [mem_closedBall_zero_iff] at hz
      have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
      have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
      show e (φ (coordMap hl z)) = φ (coordMap h z)
      rw [heq (coordMap hl z) (hlmap (closedBall_subset_fingerBox (mem_closedBall_zero_iff.2 hz)))
        ⟨by show _ ≤ z.im; linarith [h2.1], by show z.im ≤ _; linarith [h2.2]⟩]
      refine congrArg φ (Complex.ext ?_ rfl)
      show he (hl z.re) = h z.re
      rw [hh_hi z.re h1.1]
      rfl
  -- the slide
  have step4 : MoveStep ⟨hf'.stabilised, hf'.points⟩
      ⟨hφ'.isFingerDisc.stabilised, hφ'.isFingerDisc.points⟩ := by
    set ψ : ℂ → D.Surface := fun z => (φ ∘ coordMap h) (-(1 / 2) + z) with hψ_def
    have hmem : ∀ z ∈ closedBall (0 : ℂ) 1,
        -(1 / 2) + z ∈ closedBall (-(1 / 2) : ℂ) (7 / 5) := fun z hz => by
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_closedBall_iff_norm, add_sub_cancel_left]
      linarith
    have hball2 : closedBall (-(1 / 2) : ℂ) (7 / 5) ⊆ fingerBox :=
      (closedBall_subset_closedBall' (by simp; norm_num)).trans closedBall_subset_fingerBox
    obtain ⟨U, P, hU, hUsub, hinj, hP, hd, h3, h4, h5, hPsub⟩ :=
      exists_band_pants hG hσ.1 hσ1 (hφ'.isDisc.comp_add (-(1 / 2)))
        (fun z hz => hball2 (hmem z hz))
        (image_subset_iff.2 fun z hz => hinside _ (hmem z hz))
    have hψs : ψ '' sphere 0 1 = range (discCircle (φ ∘ coordMap h) (-(1 / 2))) := by
      rw [range_discCircle]
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨_, by simpa using hz, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨z + 1 / 2, by simpa [dist_eq_norm] using hz, by simp [hψ_def]⟩
    refine hf'.moveStep_slide hφ'.isFingerDisc (j := j) (fun i hi => update_of_ne hi _ _)
      hU hUsub hinj hP hd ?_ ?_ (h5.trans hψs) ?_ fun i hi => ?_
    · rw [h3]
      exact ((congrArg range (update_self j _ D.lower)).trans (range_bandTranslate hG σ)).symm
    · rw [h4, hcore]
    · refine disjoint_left.2 fun x hx hm => ?_
      obtain ⟨⟨q, hq, rfl⟩, hnotball⟩ := hPsub hx
      have hq1 : |q.2| < 1 := by rw [abs_of_nonneg hq.2.1]; linarith [hq.2.2]
      rcases hm with hm | (hm | hm) | hm
      · rw [hf'.range_w] at hm
        rcases hm with hm | hm
        · exact hnotball ⟨1 / 2, by simp; norm_num, by simp [hm]⟩
        · exact (hoff q hq1).2.1 hm
      · exact (hoff q hq1).1 (Or.inr (hm.trans h11))
      · refine hnotball ⟨-(1 / 2), by simp; norm_num, ?_⟩
        rw [hm]
        show (φ ∘ coordMap h) (-(1 / 2) + -(1 / 2)) = (φ ∘ coordMap h) (-1)
        norm_num
      · exact (hoff q hq1).1 (Or.inl hm)
    · refine disjoint_left.2 fun x hx hxi => ?_
      obtain ⟨⟨q, hq, rfl⟩, -⟩ := hPsub hx
      exact (hoff q (by rw [abs_of_nonneg hq.2.1]; linarith [hq.2.2])).2.2 i hi hxi
  exact ⟨_, hφ', h11,
    (((Relation.ReflTransGen.single step1).tail step2).tail step3).tail step4⟩

end IsStraightFinger

end FloerAnalysis.BP

end
