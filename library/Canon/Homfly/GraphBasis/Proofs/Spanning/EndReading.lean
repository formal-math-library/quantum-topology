/-
A drawing read in another chart near a marked point.
-/
import Canon.DGGPR.Proofs.LawsHold.GraphCollar
import Canon.Homfly.GraphBasis.Proofs.Spanning.ChartLift
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# A chart in another near a marked point

Near a common marked point one chart is, in the other, the product of a map of the plane and an
increasing height.  The height is changed near the face so that it is smooth up to the face, and
this changes no figure.

## Main definitions

* `SkeinStructure.GraphBasis.EndLift`: the product near a marked point.

## Main results

* `SkeinStructure.GraphBasis.exists_endLift`: the product exists.
* `SkeinStructure.GraphBasis.exists_height_extension`: a height continued up to the face.
* `SkeinStructure.GraphBasis.EndLift.image_segment_eq`: the change keeps the figure.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR DGGPR.Gluing RibbonGraphB Set Filter Manifold
open CGP (nearLevel mem_nearLevel_iff isOpen_nearLevel)
open CGP.GluingExists (area)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- The near levels of the upper face. -/
theorem nearLevel_true {η z : ℝ} : z ∈ nearLevel true η ↔ 0 < z ∧ z < 1 ∧ 1 - η < z := by
  simp [mem_nearLevel_iff]

/-- **A height continued up to the face.** -/
theorem exists_height_extension {κ : ℝ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hκ : ContDiffOn ℝ ∞ κ (Ioo r 1)) (hκd : ∀ z ∈ Ioo r 1, 0 < deriv κ z)
    (hκ1 : ∀ z ∈ Ioo r 1, κ z < 1) (hsup : ∀ w < 1, ∃ z ∈ Ioo r 1, w < κ z) {m : ℝ}
    (hm : m ∈ Ioo r 1) :
    ∃ k : ℝ → ℝ, ContDiffOn ℝ ∞ k (Ioi r) ∧ (∀ z, r < z → 0 < deriv k z) ∧ k 1 = 1 ∧
      (∀ z ≤ m, k z = κ z) ∧ (∀ z ∈ Ioo r 1, ∃ z' ∈ Ioo r 1, k z = κ z') ∧
      ∀ z ∈ Ioo r 1, ∃ z' ∈ Ioo r 1, κ z = k z' := by
  obtain ⟨m', hm'⟩ := exists_between hm.2
  have hm'I : m' ∈ Ioo r 1 := ⟨hm.1.trans hm'.1, hm'.2⟩
  have hκdiff : ∀ z ∈ Ioo r 1, DifferentiableAt ℝ κ z := fun z hz =>
    (hκ.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have hmono : StrictMonoOn κ (Ioo r 1) := strictMonoOn_of_deriv_pos (convex_Ioo r 1)
    hκ.continuousOn fun z hz => hκd z (interior_subset hz)
  set ε := min 1 (1 - κ m')
  have hε : 0 < ε := lt_min one_pos (sub_pos.2 (hκ1 m' hm'I))
  set σ := SmoothReparam.step m m'
  set k : ℝ → ℝ := fun z => 1 - ((1 - σ z) * (1 - κ z) + σ z * (ε * (1 - z))) with hkdef
  have hright : ∀ z, m' ≤ z → k z = 1 - ε * (1 - z) := fun z hz => by
    simp [hkdef, σ, SmoothReparam.step_of_ge hm'.1 hz]
  have hleft : ∀ z ≤ m, k z = κ z := fun z hz => by
    simp [hkdef, σ, SmoothReparam.step_of_le hm'.1 hz]
  have hσs : ContDiff ℝ ∞ σ := SmoothReparam.contDiff_step m m'
  have hks : ContDiffOn ℝ ∞ k (Ioi r) := fun z hz => by
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge z 1 with h1 | h1
    · have hκz : ContDiffAt ℝ ∞ κ z := hκ.contDiffAt (isOpen_Ioo.mem_nhds ⟨hz, h1⟩)
      exact contDiffAt_const.sub (((contDiffAt_const.sub hσs.contDiffAt).mul
        (contDiffAt_const.sub hκz)).add (hσs.contDiffAt.mul
        (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id))))
    · refine (show ContDiffAt ℝ ∞ (fun z => 1 - ε * (1 - z)) z by fun_prop).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (hm'.2.trans_le h1)] with y hy using hright y hy.le
  have hkd : ∀ z, r < z → 0 < deriv k z := fun z hz => by
    rcases lt_or_ge z 1 with h1 | h1
    · have hd := ((((hσs.differentiable (by simp) z).hasDerivAt.const_sub 1).mul
        ((hκdiff z ⟨hz, h1⟩).hasDerivAt.const_sub 1)).add
        ((hσs.differentiable (by simp) z).hasDerivAt.mul
          (((hasDerivAt_id z).const_sub 1).const_mul ε))).const_sub 1
      have e : deriv k z = (1 - σ z) * deriv κ z + σ z * ε +
          deriv σ z * (1 - κ z - ε * (1 - z)) := by
        rw [show deriv k z = _ from hd.deriv]
        simp only [id]
        ring
      rw [e]
      have ha : 0 ≤ deriv σ z * (1 - κ z - ε * (1 - z)) := by
        rcases le_or_gt z m with h | h
        · simp [σ, SmoothReparam.deriv_step_of_le hm'.1 h]
        rcases le_or_gt m' z with h' | h'
        · simp [σ, SmoothReparam.deriv_step_of_ge hm'.1 h']
        refine mul_nonneg (SmoothReparam.deriv_step_nonneg hm'.1 z) ?_
        have h2 := hmono ⟨hz, h1⟩ hm'I h'
        have h3 : ε * (1 - z) ≤ ε * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [hr0.trans hz.le]) hε.le
        have h4 : ε ≤ 1 - κ m' := min_le_right _ _
        linarith
      rcases eq_or_lt_of_le (SmoothReparam.step_nonneg m m' z) with h | h
      · have h' : σ z = 0 := h.symm
        rw [h'] at *
        linarith [hκd z ⟨hz, h1⟩]
      · have h6 : 0 ≤ (1 - σ z) * deriv κ z :=
          mul_nonneg (sub_nonneg.2 (SmoothReparam.step_le_one m m' z)) (hκd z ⟨hz, h1⟩).le
        linarith [mul_pos h hε]
    · have : k =ᶠ[𝓝 z] fun z => 1 - ε * (1 - z) := by
        filter_upwards [Ioi_mem_nhds (hm'.2.trans_le h1)] with y hy using hright y hy.le
      rw [this.deriv_eq]
      simp [hε]
  have hk1 : k 1 = 1 := by rw [hright 1 hm'.2.le]; ring
  have hkmono : StrictMonoOn k (Ioi r) := strictMonoOn_of_deriv_pos (convex_Ioi r)
    hks.continuousOn fun z hz => hkd z (interior_subset hz)
  refine ⟨k, hks, hkd, hk1, hleft, fun z hz => ?_, fun z hz => ?_⟩
  · rcases le_or_gt z m with h | h
    · exact ⟨z, hz, hleft z h⟩
    · have hlo : κ m < k z := hleft m le_rfl ▸ hkmono hm.1 hz.1 h
      obtain ⟨z₁, hz₁, h1⟩ := hsup (k z) (hk1 ▸ hkmono hz.1 hr hz.2)
      obtain ⟨y, hy, e⟩ := isPreconnected_Ioo.intermediate_value hm hz₁ hκ.continuousOn
        ⟨hlo.le, h1.le⟩
      exact ⟨y, hy, e.symm⟩
  · rcases le_or_gt z m with h | h
    · exact ⟨z, hz, (hleft z h).symm⟩
    · obtain ⟨y, hy, e⟩ := intermediate_value_Icc hm.2.le
        (hks.continuousOn.mono fun y hy => hm.1.trans_le hy.1)
        (show κ z ∈ Icc (k m) (k 1) by
          rw [hleft m le_rfl, hk1]
          exact ⟨(hmono hm hz h).le, (hκ1 z hz).le⟩)
      refine ⟨y, ⟨hm.1.trans_le hy.1, lt_of_le_of_ne hy.2 fun e1 => ?_⟩, e.symm⟩
      rw [e1, hk1] at e
      exact (hκ1 z hz).ne e.symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {G T : CobordismGraph (S := S) (S' := S') W} {hG : G.nhd.Nonempty} {h : T.nhd.Nonempty}
  {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C S'.surface}

/-- The map `L` near the point `a` of the upper face, over which the germs `GT` and `GM` have one
marked point, is the product of a map of the plane and an increasing height. -/
structure EndLift (GT : FaceGerm W.outCollar T.nhd (T.chart h) true a p)
    (GM : FaceGerm W.outCollar G.nhd (G.chart hG) true b p) (V : Set (ℝ × ℝ × ℝ))
    (L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) where
  /-- The neighbourhood of the position. -/
  dom : Set (ℝ × ℝ)
  /-- The height from which on `L` is the product. -/
  start : ℝ
  /-- The map of the plane. -/
  map : ℝ × ℝ → ℝ × ℝ
  /-- The height. -/
  height : ℝ → ℝ
  isOpen_dom : IsOpen dom
  mem_dom : a.1 ∈ dom
  dom_subset : dom ⊆ GT.dom
  start_mem : start ∈ Ioo (0 : ℝ) 1
  subset_nearLevel : Ioo start 1 ⊆ nearLevel true GT.width
  map_eq : map a.1 = b.1
  contDiffOn_map : ContDiffOn ℝ ∞ map dom
  fderiv_map : fderiv ℝ map a.1 a.2.1 = b.2.1
  area_pos : ∀ q ∈ dom, 0 < area (fderiv ℝ map q (1, 0)) (fderiv ℝ map q (0, 1))
  map_mem : ∀ q ∈ dom, map q ∈ GM.dom ∧ GM.map (map q) = GT.map q
  contDiffOn_height : ContDiffOn ℝ ∞ height (Ioo start 1)
  height_deriv : ∀ z ∈ Ioo start 1, 0 < deriv height z
  height_mem : ∀ z ∈ Ioo start 1, height z ∈ nearLevel true GM.width ∧
    GM.height (height z) = GT.height z
  height_sup : ∀ w < 1, ∃ z ∈ Ioo start 1, w < height z
  lift_eq : ∀ q ∈ dom, ∀ z ∈ Ioo start 1,
    ((q.1, q.2, z) : ℝ × ℝ × ℝ) ∈ T.nhd ∩ openCube ∩ T.chart h ⁻¹' (G.chart hG '' V) ∧
      L (q.1, q.2, z) = ((map q).1, (map q).2, height z)

/-- **The product near a marked point exists.** -/
theorem exists_endLift (GT : FaceGerm W.outCollar T.nhd (T.chart h) true a p)
    (GM : FaceGerm W.outCollar G.nhd (G.chart hG) true b p) {V : Set (ℝ × ℝ × ℝ)}
    (hVG : V ⊆ G.nhd) {Q : Set (ℝ × ℝ)} (hQ : IsOpen Q) (hbQ : b.1 ∈ Q) {δ : ℝ} (hδ : 0 < δ)
    (hQV : ∀ q ∈ Q, ∀ z ∈ Ioo (1 - δ) 1, ((q.1, q.2, z) : ℝ × ℝ × ℝ) ∈ V)
    {L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hO : IsOpen (T.nhd ∩ openCube ∩ T.chart h ⁻¹' (G.chart hG '' V)))
    (hL : ContDiffOn ℝ ∞ L (T.nhd ∩ openCube ∩ T.chart h ⁻¹' (G.chart hG '' V)))
    (hLs : ∀ x ∈ T.nhd ∩ openCube ∩ T.chart h ⁻¹' (G.chart hG '' V),
      L x ∈ V ∧ G.chart hG (L x) = T.chart h x ∧
        0 < det3 (fderiv ℝ L x (1, 0, 0)) (fderiv ℝ L x (0, 1, 0)) (fderiv ℝ L x (0, 0, 1))) :
    Nonempty (EndLift GT GM V L) := by
  set O := T.nhd ∩ openCube ∩ T.chart h ⁻¹' (G.chart hG '' V)
  -- heights of the germs decrease
  have hanti : ∀ {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → W.carrier}
      {x : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (H : FaceGerm W.outCollar N φ true x p),
      StrictAntiOn H.height (nearLevel true H.width) := fun H =>
    strictAntiOn_of_deriv_neg (CGP.convex_nearLevel _ _) H.contDiffOn_height.continuousOn
      fun z hz => by
        have := H.height_deriv z (interior_subset hz)
        simp only [outward, if_true, one_mul] at this
        linarith
  have hdiff : ∀ {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → W.carrier}
      {x : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (H : FaceGerm W.outCollar N φ true x p),
      ∀ z ∈ nearLevel true H.width, DifferentiableAt ℝ H.height z := fun H z hz =>
    (H.contDiffOn_height.contDiffAt ((isOpen_nearLevel _ _).mem_nhds hz)).differentiableAt (by simp)
  -- a height of the second germ within `V`
  obtain ⟨z₂, hz₂, -⟩ := GM.height_small 1 one_pos
  obtain ⟨h20, h21, h22⟩ := nearLevel_true.1 hz₂
  set z₁ := max z₂ (1 - δ / 2) with hz₁def
  have hz₁ : z₁ ∈ nearLevel true GM.width := nearLevel_true.2
    ⟨lt_max_of_lt_left h20, max_lt h21 (by linarith), lt_max_of_lt_left h22⟩
  obtain ⟨z₀, hz₀, hz₀'⟩ := GT.height_small _ (GM.height_pos z₁ hz₁)
  obtain ⟨h00, h01, h02⟩ := nearLevel_true.1 hz₀
  have hI : Ioo z₀ 1 ⊆ nearLevel true GT.width := fun z hz =>
    nearLevel_true.2 ⟨h00.trans hz.1, hz.2, h02.trans hz.1⟩
  have hκ : ∀ z ∈ Ioo z₀ 1, ∃ w ∈ nearLevel true GM.width,
      GM.height w = GT.height z ∧ z₁ < w := fun z hz => by
    have hlt : GT.height z < GM.height z₁ := (hanti GT hz₀ (hI hz) hz.1).trans hz₀'
    obtain ⟨w, hw, e⟩ := GM.exists_height_eq hz₁ (GT.height_pos z (hI hz)) hlt.le
    refine ⟨w, hw, e, lt_of_not_ge fun hle => ?_⟩
    exact (((hanti GM).antitoneOn hw hz₁ hle).trans_lt (e ▸ hlt)).false
  choose! κ hκm hκe hκ₁ using hκ
  have hq₁ : ∀ z ∈ Ioo z₀ 1, κ z ∈ Ioo (1 - δ) 1 := fun z hz =>
    ⟨(by linarith [le_max_right z₂ (1 - δ / 2)] : (1 - δ : ℝ) < z₁).trans (hκ₁ z hz),
      (nearLevel_true.1 (hκm z hz)).2.1⟩
  have hkey : ∀ q ∈ GT.dom, ∀ z ∈ Ioo z₀ 1, ∀ q' ∈ GM.dom ∩ Q, GM.map q' = GT.map q →
      ((q.1, q.2, z) : ℝ × ℝ × ℝ) ∈ O ∧ L (q.1, q.2, z) = (q'.1, q'.2, κ z) := by
    intro q hq z hz q' hq' e
    obtain ⟨hTm, hTe⟩ := GT.product q hq z (hI hz)
    obtain ⟨hGm, hGe⟩ := GM.product q' hq'.1 (κ z) (hκm z hz)
    have he : G.chart hG (q'.1, q'.2, κ z) = T.chart h (q.1, q.2, z) := by
      rw [hGe, hTe, hκe z hz, e]
    have hmem : ((q.1, q.2, z) : ℝ × ℝ × ℝ) ∈ O := ⟨⟨hTm, GT.dom_subset hq,
      ⟨h00.trans hz.1, hz.2⟩⟩, _, hQV q' hq'.2 _ (hq₁ z hz), he⟩
    exact ⟨hmem, G.injOn_chart hG (hVG (hLs _ hmem).1) hGm ((hLs _ hmem).2.1.trans he.symm)⟩
  -- the map of the plane is read at one height
  obtain ⟨zs, hzs⟩ := exists_between h01
  set f : ℝ × ℝ → ℝ × ℝ := fun q => ((L (q.1, q.2, zs)).1, (L (q.1, q.2, zs)).2.1)
  have hline : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, q.2, zs) : ℝ × ℝ × ℝ) := by fun_prop
  set P : Set (ℝ × ℝ × ℝ) :=
    {x | (x.1, x.2.1) ∈ GM.dom ∩ Q ∧ x.2.2 ∈ nearLevel true GM.width}
  have hP : IsOpen P := ((GM.isOpen_dom.inter hQ).preimage (by fun_prop)).inter
    ((isOpen_nearLevel true GM.width).preimage (by fun_prop))
  set D : Set (ℝ × ℝ) :=
    GT.dom ∩ (fun q : ℝ × ℝ => ((q.1, q.2, zs) : ℝ × ℝ × ℝ)) ⁻¹' (O ∩ L ⁻¹' P)
  have hD : IsOpen D :=
    GT.isOpen_dom.inter ((hL.continuousOn.isOpen_inter_preimage hO hP).preimage hline.continuous)
  have ha0 : ((a.1.1, a.1.2, zs) : ℝ × ℝ × ℝ) ∈ O ∧
      L (a.1.1, a.1.2, zs) = (b.1.1, b.1.2, κ zs) :=
    hkey a.1 GT.mem_dom zs hzs b.1 ⟨GM.mem_dom, hbQ⟩ (GM.map_eq.trans GT.map_eq.symm)
  have haD : a.1 ∈ D :=
    ⟨GT.mem_dom, ha0.1, by
      show L _ ∈ P
      rw [ha0.2]
      exact ⟨⟨GM.mem_dom, hbQ⟩, hκm zs hzs⟩⟩
  have hfmem : ∀ q ∈ D, f q ∈ GM.dom ∩ Q := fun q hq => hq.2.2.1
  have hfmap : ∀ q ∈ D, GM.map (f q) = GT.map q := fun q hq => by
    have e1 := (GM.product (f q) (hfmem q hq).1 _ hq.2.2.2).2
    have e2 := (GT.product q hq.1 zs (hI hzs)).2
    have e3 := (hLs _ hq.2.1).2.1
    rw [show ((f q).1, (f q).2, (L (q.1, q.2, zs)).2.2) = L (q.1, q.2, zs) from rfl] at e1
    exact (Prod.mk.inj (W.injective_outCollar (e1.symm.trans (e3.trans e2)))).2
  have hlift : ∀ q ∈ D, ∀ z ∈ Ioo z₀ 1, ((q.1, q.2, z) : ℝ × ℝ × ℝ) ∈ O ∧
      L (q.1, q.2, z) = ((f q).1, (f q).2, κ z) := fun q hq z hz =>
    hkey q hq.1 z hz (f q) (hfmem q hq) (hfmap q hq)
  have hLd : ∀ x ∈ O, DifferentiableAt ℝ L x := fun x hx =>
    (hL.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hfs : ContDiffOn ℝ ∞ f D :=
    (show ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) by fun_prop).comp_contDiffOn
      (hL.comp hline.contDiffOn fun q hq => hq.2.1)
  have hfd : ∀ q ∈ D, DifferentiableAt ℝ f q := fun q hq =>
    (hfs.contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp)
  have hκs : ContDiffOn ℝ ∞ κ (Ioo z₀ 1) := by
    refine ((show ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.2 by fun_prop).comp_contDiffOn
      (hL.comp (show ContDiff ℝ ∞ fun z : ℝ => ((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ) by
        fun_prop).contDiffOn fun z hz => (hlift a.1 haD z hz).1)).congr fun z hz => ?_
    exact (congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (hlift a.1 haD z hz).2).symm
  have hκdiff : ∀ z ∈ Ioo z₀ 1, DifferentiableAt ℝ κ z := fun z hz =>
    (hκs.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have hκd : ∀ z ∈ Ioo z₀ 1, 0 < deriv κ z := fun z hz => by
    have hd : HasDerivAt GT.height (deriv GM.height (κ z) * deriv κ z) z :=
      ((hdiff GM (κ z) (hκm z hz)).hasDerivAt.comp z (hκdiff z hz).hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy using (hκe y hy).symm)
    have h1 := GT.height_deriv z (hI hz)
    have h2 := GM.height_deriv (κ z) (hκm z hz)
    simp only [outward, if_true, one_mul] at h1 h2
    rw [hd.deriv] at h1
    nlinarith
  have harea : ∀ q ∈ D, 0 < area (fderiv ℝ f q (1, 0)) (fderiv ℝ f q (0, 1)) := fun q hq => by
    obtain ⟨hmem, -⟩ := hlift q hq zs hzs
    have hev : L =ᶠ[𝓝 ((q.1, q.2, zs) : ℝ × ℝ × ℝ)]
        fun y => ((f (y.1, y.2.1)).1, (f (y.1, y.2.1)).2, κ y.2.2) := by
      filter_upwards [((show Continuous fun y : ℝ × ℝ × ℝ => (y.1, y.2.1) by fun_prop).continuousAt
        ).eventually_mem (hD.mem_nhds hq),
        ((show Continuous fun y : ℝ × ℝ × ℝ => y.2.2 by fun_prop).continuousAt).eventually_mem
          (isOpen_Ioo.mem_nhds hzs)] with y h1 h2
      exact (hlift _ h1 _ h2).2
    have h3 := (fderiv_planeLine (x := (q.1, q.2, zs)) (hfd q hq) (hκdiff zs hzs) hev).2.2
    have h4 := (hLs _ hmem).2.2
    rw [h3] at h4
    exact pos_of_mul_pos_left h4 (hκd zs hzs).le
  have hfa : f a.1 = b.1 := by
    show ((L (a.1.1, a.1.2, zs)).1, (L (a.1.1, a.1.2, zs)).2.1) = b.1
    rw [ha0.2]
  refine ⟨{
    dom := D
    start := z₀
    map := f
    height := κ
    isOpen_dom := hD
    mem_dom := haD
    dom_subset := inter_subset_left
    start_mem := ⟨h00, h01⟩
    subset_nearLevel := hI
    map_eq := hfa
    contDiffOn_map := hfs
    fderiv_map := ?_
    area_pos := harea
    map_mem := fun q hq => ⟨(hfmem q hq).1, hfmap q hq⟩
    contDiffOn_height := hκs
    height_deriv := hκd
    height_mem := fun z hz => ⟨hκm z hz, hκe z hz⟩
    height_sup := fun w hw => ?_
    lift_eq := hlift }⟩
  · refine GM.bijective_map.injective ?_
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) GM.map (f a.1) := by
      rw [hfa]
      exact (GM.contMDiffOn_map.contMDiffAt
        (GM.isOpen_dom.mem_nhds GM.mem_dom)).mdifferentiableAt (by simp)
    have hev : GT.map =ᶠ[𝓝 a.1] GM.map ∘ f := by
      filter_upwards [hD.mem_nhds haD] with q hq using (hfmap q hq).symm
    refine Eq.trans ?_ GM.mfderiv_map.symm
    have h1 := GT.mfderiv_map
    rw [hev.mfderiv_eq, mfderiv_comp a.1 hg (hfd a.1 haD).mdifferentiableAt, mfderiv_eq_fderiv,
      hfa] at h1
    exact h1
  · obtain ⟨z', hz'⟩ := exists_between h01
    rcases lt_or_ge (max w (κ z')) 1 with h1 | h1
    swap
    · exact absurd h1 (not_le.2 (max_lt hw (nearLevel_true.1 (hκm z' hz')).2.1))
    set w' := max w (κ z')
    have hw'm : w' ∈ nearLevel true GM.width := nearLevel_true.2
      ⟨lt_max_of_lt_right (nearLevel_true.1 (hκm z' hz')).1, h1,
        lt_max_of_lt_right (nearLevel_true.1 (hκm z' hz')).2.2⟩
    obtain ⟨z, hz, hzu⟩ := GT.height_small _ (GM.height_pos w' hw'm)
    have hzz : z' < z := lt_of_not_ge fun hle => by
      have h5 := (hanti GT).antitoneOn hz (hI hz') hle
      have h6 := (hanti GM).antitoneOn (hκm z' hz') hw'm (le_max_right w (κ z'))
      rw [hκe z' hz'] at h6
      linarith
    have hzI : z ∈ Ioo z₀ 1 := ⟨hz'.1.trans hzz, (nearLevel_true.1 hz).2.1⟩
    refine ⟨z, hzI, (le_max_left w (κ z')).trans_lt (lt_of_not_ge fun hle => ?_)⟩
    have h5 := (hanti GM).antitoneOn (hκm z hzI) hw'm hle
    rw [hκe z hzI] at h5
    linarith

namespace EndLift

variable {GT : FaceGerm W.outCollar T.nhd (T.chart h) true a p}
  {GM : FaceGerm W.outCollar G.nhd (G.chart hG) true b p} {V : Set (ℝ × ℝ × ℝ)}
  {L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **The figure over a marked point.** A map that near the segment over `a` is the product with
a height of the same range pushes the figure there to the same set as the chart. -/
theorem image_segment_eq (E : EndLift GT GM V L) {ε : ℝ} (hgood : IsGoodGerm T.diagram GT ε)
    (ha : a ∈ T.top.pts) (hcol : a.2.2.1 = p.colour) (hpos : a.2.2.2 = p.positive) {r : ℝ}
    (hr : r ∈ Ico E.start 1) {k : ℝ → ℝ} (hk : ContDiffOn ℝ ∞ k (Ioi r))
    (hkd : ∀ z, r < z → 0 < deriv k z)
    (hk' : ∀ z ∈ Ioo r 1, ∃ z' ∈ Ioo r 1, k z = E.height z')
    (hk'' : ∀ z ∈ Ioo r 1, ∃ z' ∈ Ioo r 1, E.height z = k z')
    {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : ∀ z ∈ Ioo r 1, Θ =ᶠ[𝓝 ((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ)]
      fun y => ((E.map (y.1, y.2.1)).1, (E.map (y.1, y.2.1)).2, k y.2.2)) :
    pushPoint (G.chart hG ∘ Θ) ''
        {w ∈ T.diagram.figure.1 | ∃ z ∈ Ioo r 1, w.1 = (a.1.1, a.1.2, z)} =
      pushPoint (T.chart h) ''
        {w ∈ T.diagram.figure.1 | ∃ z ∈ Ioo r 1, w.1 = (a.1.1, a.1.2, z)} := by
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun y => ((E.map (y.1, y.2.1)).1, (E.map (y.1, y.2.1)).2, k y.2.2)
  have hI : Ioo r 1 ⊆ Ioo E.start 1 := Ioo_subset_Ioo_left hr.1
  have hlev : nearLevel true (1 - r) = Ioo r 1 := Set.ext fun z => by
    rw [nearLevel_true, sub_sub_cancel]
    exact ⟨fun hz => ⟨hz.2.2, hz.2.1⟩, fun hz => ⟨E.start_mem.1.trans (hI hz).1, hz.2, hz.1⟩⟩
  have hkm : ∀ z ∈ Ioo r 1, k z ∈ nearLevel true GM.width := fun z hz => by
    obtain ⟨z', hz', e⟩ := hk' z hz
    exact e ▸ (E.height_mem z' (hI hz')).1
  have hanti : StrictAntiOn GM.height (nearLevel true GM.width) :=
    strictAntiOn_of_deriv_neg (CGP.convex_nearLevel _ _) GM.contDiffOn_height.continuousOn
      fun z hz => by
        have := GM.height_deriv z (interior_subset hz)
        simp only [outward, if_true, one_mul] at this
        linarith
  have hmono : StrictMonoOn E.height (Ioo E.start 1) := strictMonoOn_of_deriv_pos
    (convex_Ioo _ _) E.contDiffOn_height.continuousOn fun z hz =>
      E.height_deriv z (interior_subset hz)
  -- the new map has a germ at the point
  let H : FaceGerm W.outCollar univ (G.chart hG ∘ Φ) true a p :=
    { dom := E.dom
      map := GT.map
      width := 1 - r
      height := GM.height ∘ k
      isOpen_dom := E.isOpen_dom
      mem_dom := E.mem_dom
      dom_subset := E.dom_subset.trans GT.dom_subset
      map_eq := GT.map_eq
      mfderiv_map := GT.mfderiv_map
      contMDiffOn_map := GT.contMDiffOn_map.mono E.dom_subset
      bijective_map := GT.bijective_map
      contDiffOn_height := by
        rw [hlev]
        exact GM.contDiffOn_height.comp (hk.mono Ioo_subset_Ioi_self) hkm
      height_pos := fun z hz => GM.height_pos _ (hkm z (hlev ▸ hz))
      height_deriv := fun z hz => by
        rw [hlev] at hz
        have h1 : DifferentiableAt ℝ k z :=
          (hk.contDiffAt (Ioi_mem_nhds hz.1)).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ GM.height (k z) :=
          (GM.contDiffOn_height.contDiffAt
            ((isOpen_nearLevel _ _).mem_nhds (hkm z hz))).differentiableAt (by simp)
        have h3 := GM.height_deriv _ (hkm z hz)
        rw [deriv_comp z h2 h1]
        simp only [outward, if_true, one_mul] at h3 ⊢
        have := mul_pos h3 (hkd z hz.1)
        linarith
      height_small := fun e he => by
        obtain ⟨w, hw, hwe⟩ := GM.height_small e he
        obtain ⟨z₀, hz₀⟩ := exists_between hr.2
        obtain ⟨z, hz, hlt⟩ := E.height_sup (max w (E.height z₀))
          (max_lt (nearLevel_true.1 hw).2.1 (nearLevel_true.1 (E.height_mem z₀ (hI hz₀)).1).2.1)
        have hrz : r < z := by
          by_contra hle
          exact (((le_max_right w (E.height z₀)).trans_lt hlt).trans
            (hmono hz (hI hz₀) ((not_lt.1 hle).trans_lt hz₀.1))).false
        obtain ⟨z', hz', e'⟩ := hk'' z ⟨hrz, hz.2⟩
        refine ⟨z', hlev ▸ hz', ?_⟩
        show GM.height (k z') < e
        rw [← e']
        exact (hanti hw (E.height_mem z hz).1 ((le_max_left _ _).trans_lt hlt)).trans hwe
      product := fun q hq z hz => by
        refine ⟨trivial, ?_⟩
        show G.chart hG ((E.map q).1, (E.map q).2, k z) = _
        rw [(GM.product _ (E.map_mem q hq).1 _ (hkm z (hlev ▸ hz))).2, (E.map_mem q hq).2]
        rfl }
  set Ψ := collarLine W.outCollar true with hΨdef
  have hjc : ∀ u : ℝ, 0 ≤ u → ∀ y,
      id (W.outCollar (halfLineMk u, y)) = Ψ (-outward true * u, y) := fun u _ y => by
    simp only [id_eq, hΨdef, collarLine, DGGPR.outward_mul_self]
  have hΨd : ∀ u > (0 : ℝ), MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ
      (-outward true * u, p.pt) := fun u hu =>
    mdifferentiableAt_collarLine W.isLocalDiffeomorph_outCollar
      (by rw [DGGPR.outward_mul_self]; exact hu) _
  have hT : ∀ z ∈ Ioo r 1,
      pushPoint (T.chart h) '' {w ∈ T.diagram.figure.1 | w.1 = (a.1.1, a.1.2, z)} =
        coreFigure Ψ p (-outward true * GT.height z) := fun z hz =>
    GT.image_eq_coreFigure (j := id) hjc hgood.2.1 hgood.2.2.1 ha hcol hpos
      (E.subset_nearLevel (hI hz)) (hΨd _ (GT.height_pos _ (E.subset_nearLevel (hI hz))))
      (T.mdifferentiableAt_chart h (E.lift_eq a.1 E.mem_dom z (hI hz)).1.1.1)
  have hM : ∀ z ∈ Ioo r 1,
      pushPoint (G.chart hG ∘ Θ) '' {w ∈ T.diagram.figure.1 | w.1 = (a.1.1, a.1.2, z)} =
        coreFigure Ψ p (-outward true * GM.height (k z)) := fun z hz => by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hG ∘ Φ)
        (a.1.1, a.1.2, z) := by
      have hmd : DifferentiableAt ℝ E.map ((a.1.1, a.1.2, z).1, (a.1.1, a.1.2, z).2.1) :=
        (E.contDiffOn_map.contDiffAt (E.isOpen_dom.mem_nhds E.mem_dom)).differentiableAt (by simp)
      have hkd' : DifferentiableAt ℝ k z :=
        (hk.contDiffAt (Ioi_mem_nhds hz.1)).differentiableAt (by simp)
      refine (G.mdifferentiableAt_chart hG
        (GM.product _ (E.map_mem _ E.mem_dom).1 _ (hkm z hz)).1).comp
        ((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ) (DifferentiableAt.mdifferentiableAt ?_)
      have h1 : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => E.map (y.1, y.2.1)) (a.1.1, a.1.2, z) :=
        hmd.comp (f := fun y : ℝ × ℝ × ℝ => (y.1, y.2.1)) (a.1.1, a.1.2, z) (by fun_prop)
      have h2 : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => k y.2.2) (a.1.1, a.1.2, z) :=
        hkd'.comp (f := fun y : ℝ × ℝ × ℝ => y.2.2) (a.1.1, a.1.2, z) (by fun_prop)
      exact h1.fst.prodMk (h1.snd.prodMk h2)
    refine (image_congr fun w hw => pushPoint_congr w ?_).trans
      (H.image_eq_coreFigure (j := id)
        hjc (fun ρ s hs y hy => hgood.2.1 ρ s hs y (E.subset_nearLevel (hI (hlev ▸ hy))))
        (fun y hy => hgood.2.2.1 y (E.subset_nearLevel (hI (hlev ▸ hy)))) ha hcol hpos
        (hlev.symm ▸ hz) (hΨd _ (GM.height_pos _ (hkm z hz))) hd)
    rw [hw.2]
    exact (hΘ z hz).fun_comp (G.chart hG)
  ext x
  constructor
  · rintro ⟨w, ⟨hw, z, hz, e⟩, rfl⟩
    obtain ⟨z', hz', e'⟩ := hk' z hz
    have hx := (hM z hz).subset
      (mem_image_of_mem (pushPoint (G.chart hG ∘ Θ)) (show w ∈ {w ∈ T.diagram.figure.1 |
        w.1 = (a.1.1, a.1.2, z)} from ⟨hw, e⟩))
    rw [e', (E.height_mem z' (hI hz')).2, ← hT z' hz'] at hx
    obtain ⟨w', hw', ew⟩ := hx
    exact ⟨w', ⟨hw'.1, z', hz', hw'.2⟩, ew⟩
  · rintro ⟨w, ⟨hw, z, hz, e⟩, rfl⟩
    obtain ⟨z', hz', e'⟩ := hk'' z hz
    have hx := (hT z hz).subset
      (mem_image_of_mem (pushPoint (T.chart h)) (show w ∈ {w ∈ T.diagram.figure.1 |
        w.1 = (a.1.1, a.1.2, z)} from ⟨hw, e⟩))
    rw [← (E.height_mem z (hI hz)).2, e', ← hM z' hz'] at hx
    obtain ⟨w', hw', ew⟩ := hx
    exact ⟨w', ⟨hw'.1, z', hz', hw'.2⟩, ew⟩

end EndLift

end SkeinStructure.GraphBasis

end
