/-
Solutions near the branch values are pulled back from sections of the strip.
-/
import Canon.Lemmas.Analysis.Complex.PowerSplitting
import Canon.Lemmas.BorderedFloer.Strips.Index.PushCore

/-!
# Preimages near the branch values

Over a small neighbourhood of a branch value a section is the sum of its part on the sheets, which
transfers push down to a section of the strip, and of its parts near the branch points.  If the
operator takes it to a value vanishing there the latter are holomorphic in the frames, so they are
polynomials in the coordinates over holomorphic functions of the point of the strip, and the vector
with these prescribed values is smooth.

## Main results

* `BorderedFloer.Strips.Index.PushFrame.exists_sheetPart`,
  `BorderedFloer.Strips.Index.PushFrame.exists_corePart`: the two parts.
* `BorderedFloer.Strips.Index.PushFrame.exists_localPreimage`: the section of the strip.
-/

open scoped ENNReal Manifold ContDiff Topology Matrix ComplexConjugate
open Set Filter Function FloerAnalysis HeegaardFloer StripCover MeasureTheory
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

open Linear

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ} {S S' : GluingSystem ι 1}
  {D : BranchedSystem X g S S'}
  {r : ι → ι → Transfer 1} {ν : ι → Transfer 1} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Jc Ac : ι → ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}

namespace BranchedCharts

variable {C : BranchedCharts X ι g} {W : Set (ℝ × ℝ)} (M : C.Sheets W)

/-- The points about the branch points of sheets. -/
def Sheets.coreSet : Set X := ⋃ k : M.centres, M.nbhd (.inr k)

/-- A branch point over a point of the sheets is one of theirs. -/
theorem Sheets.mem_centres {i : ι} (hi : i ∈ C.branched)
    (hW : equivRealProdCLM (C.value i) ∈ W ∩ strip) : i ∈ M.centres := by
  obtain ⟨hsrc, hval, ht⟩ := C.proj_center hi
  have hfib : (C.chart i).invFun (C.center i) ∈
      C.fibre (equivRealProdCLM.symm (equivRealProdCLM (C.value i))) :=
    ⟨Set.disjoint_left.1 (C.disjoint_punctures i) hsrc, by
      rw [ContinuousLinearEquiv.symm_apply_apply, hval]⟩
  rcases M.cover _ hW _ hfib with ⟨j, hj⟩ | ⟨k, hk⟩
  · obtain ⟨hd, -, -, hne⟩ := M.sheet_mem j _ hW
    have hji : M.sheetChart j = i := by
      by_contra h
      exact C.center_notMem hi h (hj ▸ C.point_mem_source hd)
    subst hji
    refine absurd ?_ (hne hi)
    have h := congrArg (C.chart (M.sheetChart j)).toFun hj
    rwa [(C.chart _).right_inv' ht, point, (C.chart _).right_inv' hd, eq_comm] at h
  · by_contra h
    exact (M.core k _ hk).2.2 i (fun he => h (he ▸ k.2)) hsrc

/-- Over the sheets the points about the branch points are open and closed in each domain. -/
theorem Sheets.eventually_coreSet {i : ι} {x : ℝ × ℝ} (hx : x ∈ C.dom i)
    (hW : holoMap (C.read i) x ∈ W) :
    ∀ᶠ z in 𝓝[C.dom i] x, C.point i z ∈ M.coreSet ↔ C.point i x ∈ M.coreSet := by
  have hmem : ∃ a, C.point i x ∈ M.nbhd a := by
    rcases M.cover _ ⟨hW, C.holoMap_read_mem hx⟩ _ (C.point_mem_fibre hx) with ⟨j, hj⟩ | ⟨k, hk⟩
    · exact ⟨.inl j, hj ▸ (M.sheet_mem j _ ⟨hW, C.holoMap_read_mem hx⟩).2.2.1⟩
    · exact ⟨.inr k, hk⟩
  obtain ⟨a, ha⟩ := hmem
  filter_upwards [(C.continuousOn_point i x hx).preimage_mem_nhdsWithin
    ((M.nbhd_open a).mem_nhds ha)] with z hz
  simp only [coreSet, mem_iUnion]
  refine exists_congr fun k => ?_
  by_cases hka : a = .inr k
  · subst hka
    exact iff_of_true hz ha
  · exact iff_of_false (fun h => Set.disjoint_left.1 (M.nbhd_disjoint hka) hz h)
      fun h => Set.disjoint_left.1 (M.nbhd_disjoint hka) ha h

/-- The branch points of sheets are about themselves. -/
theorem Sheets.center_mem_coreSet {i : ι} (hi : i ∈ M.centres)
    (hW : equivRealProdCLM (C.value i) ∈ W ∩ strip) :
    C.point i (equivRealProdCLM (C.center i)) ∈ M.coreSet := by
  refine mem_iUnion.2 ⟨⟨i, hi⟩, ?_⟩
  have hib := M.centres_subset hi
  have hr : C.read i (C.center i) = equivRealProdCLM.symm (equivRealProdCLM (C.value i)) := by
    rw [ContinuousLinearEquiv.symm_apply_apply, read, if_pos hib, powerMap, sub_self,
      zero_pow (by have := (C.nondegenerate i hib).1; omega), mul_zero, add_zero]
  have h := (M.roots ⟨i, hi⟩ _ hW _ hr).2
  rwa [point, ContinuousLinearEquiv.symm_apply_apply]

end BranchedCharts

/-- Near a branch value a solution is a polynomial in the coordinate over the values. -/
theorem BranchedSystem.exists_coreSplit (hex : D.IsExact) (hr : D.IsReading r ν) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hc : D.IsCoeffs Jc Ac) (η : S.sections p) {k : ι}
    (hk : k ∈ D.branched) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hkU : equivRealProdCLM (D.value k) ∈ U)
    (h0 : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
      holoMap (D.toBranchedCharts.read k) x ∈ U →
        (S.operator S' p r ν Jc Ac η).1 k x = 0) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ equivRealProdCLM (D.value k) ∈ V ∧
      ∃ a : Fin (D.toBranchedCharts.mult k) → ℝ × ℝ → ℂ, (∀ l, ContDiffOn ℝ ∞ (a l) V) ∧
        ∀ y ∈ V, ∀ z, D.toBranchedCharts.read k z = equivRealProdCLM.symm y →
          CR.rep (η.1 k) (equivRealProdCLM z) = lineFrame (D.lead k (equivRealProdCLM z))
            (∑ l, a l y * (z - D.center k) ^ (l : ℕ)) := by
  obtain ⟨ρ, hρ, u, hu, hrep⟩ := exists_holomorphic_coord hex hr hp hp' hc η hk hU hkU h0
  obtain ⟨hm, hsc⟩ := D.nondegenerate k hk
  have hmo : D.toBranchedCharts.mult k = D.order k := D.toBranchedCharts.mult_branched hk
  obtain ⟨c, hcd, hcs⟩ := PowerSplitting.exists_split (m := D.toBranchedCharts.mult k)
    (r := ρ) (by omega) hρ (f := fun ζ => u (D.center k + ζ))
    (hu.comp (differentiableOn_id.const_add _) fun ζ hζ => by
      simpa [mem_ball_iff_norm] using hζ)
  let w : ℝ × ℝ → ℂ := fun y => (equivRealProdCLM.symm y - D.value k) / D.scale k
  have hw : ContDiff ℝ ∞ w := by
    simp only [w, div_eq_mul_inv]
    exact (equivRealProdCLM.symm.contDiff.sub contDiff_const).mul contDiff_const
  refine ⟨w ⁻¹' Metric.ball 0 (ρ ^ D.toBranchedCharts.mult k), Metric.isOpen_ball.preimage
    hw.continuous, ?_, fun l y => c l (w y), fun l => ?_, fun y hy z hz => ?_⟩
  · rw [mem_preimage, Metric.mem_ball, show w (equivRealProdCLM (D.value k)) = 0 by
      simp only [w, ContinuousLinearEquiv.symm_apply_apply, sub_self, zero_div],
      dist_self]
    exact pow_pos hρ _
  · exact (((hcd l).contDiffOn Metric.isOpen_ball).restrict_scalars ℝ).comp hw.contDiffOn
      fun y hy => hy
  have hwz : w y = (z - D.center k) ^ D.toBranchedCharts.mult k := by
    simp only [w, ← hz, BranchedCharts.read, if_pos hk, powerMap, add_sub_cancel_left, hmo]
    rw [mul_div_cancel_left₀ _ hsc]
  have hzρ : z ∈ Metric.ball (D.center k) ρ := by
    rw [mem_ball_iff_norm]
    rw [mem_preimage, mem_ball_zero_iff, hwz, norm_pow] at hy
    exact lt_of_pow_lt_pow_left₀ _ hρ.le hy
  rw [hrep z hzρ]
  refine congrArg _ ?_
  have h := hcs (z - D.center k) (mem_ball_zero_iff.2 (mem_ball_iff_norm.1 hzρ))
  rw [add_sub_cancel] at h
  rw [h]
  exact Finset.sum_congr rfl fun l _ => by simp only [hwz]

/-- Off the domain of a chart a section vanishes. -/
theorem BranchedSystem.rep_eq_zero (hp : 2 < p) (hp' : p ≠ ⊤) (f : S.sections p) {k : ι}
    {x : ℝ × ℝ} (hxs : x ∈ strip) (hx : x ∉ D.toBranchedCharts.dom k) :
    CR.rep (f.1 k) x = 0 := by
  classical
  rw [← (S.mem_sections_iff hp hp').1 f.2, rep_combine hp' _ _ _ hxs]
  exact Finset.sum_eq_zero fun i _ => by
    rw [D.glue_field k i x hxs, glueField, if_neg fun h => hx h.1, zero_apply]

open Classical in
/-- A summand of gluing, in the frames. -/
theorem BranchedSystem.glue_coords_term {k : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (i : ι) (f : ℝ × ℝ → Fin 1 → ℂ) :
    (S.glue k i).mult x (f (holoMap (S.glue k i).map x)) =
      D.psi k (D.toBranchedCharts.point k x) • lineFrame (D.shape k x)
        (if D.toBranchedCharts.point k x ∈ (D.chart i).source then
          (D.chi i (D.toBranchedCharts.point k x) : ℂ) *
            (D.factor k i (D.toBranchedCharts.point k x) *
              lineCoord (D.shape i (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x)))
                (f (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x))))
          else 0) := by
  rw [D.glue_field k i x (D.dom_subset k hx), glueField]
  by_cases hi : D.toBranchedCharts.point k x ∈ (D.chart i).source
  swap
  · rw [if_neg hi, if_neg (show ¬(x ∈ D.toBranchedCharts.dom k ∧
      D.toBranchedCharts.point k x ∈ (D.chart i).source) from fun h => hi h.2), zero_apply,
      map_zero, smul_zero]
  rw [if_pos hi, if_pos (show x ∈ D.toBranchedCharts.dom k ∧
    D.toBranchedCharts.point k x ∈ (D.chart i).source from ⟨hx, hi⟩), smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, (D.glue_point hx hi).1]
  by_cases h0 : D.psi k (D.toBranchedCharts.point k x) *
      D.chi i (D.toBranchedCharts.point k x) = 0
  · rcases mul_eq_zero.1 h0 with h | h <;> simp [h]
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
  rw [(D.change_glue hx hi (.inl (subset_tsupport _ h1)) (.inr (subset_tsupport _ h2)) _).1,
    ← map_smul, ← map_smul]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  ring

open Classical in
/-- The values of a glued section in the other charts, transported with one scalar, are this
scalar times its value. -/
theorem BranchedSystem.sum_glue_coords (hp : 2 < p) (hp' : p ≠ ⊤) (f : S.sections p) {k : ι}
    {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k) (t : ℝ) (w : ι → ℝ × ℝ → ℂ)
    (hw : ∀ i, D.toBranchedCharts.point k x ∈ (D.chart i).source →
      w i (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x)) = t) :
    ∑ i, D.psi k (D.toBranchedCharts.point k x) • lineFrame (D.shape k x)
        (if D.toBranchedCharts.point k x ∈ (D.chart i).source then
          (D.chi i (D.toBranchedCharts.point k x) : ℂ) *
            (w i (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x)) *
              D.factor k i (D.toBranchedCharts.point k x) *
              lineCoord (D.shape i (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x)))
                (CR.rep (f.1 i)
                  (D.toBranchedCharts.coords i (D.toBranchedCharts.point k x))))
          else 0) =
      t • CR.rep (f.1 k) x := by
  have hxs := D.dom_subset k hx
  have hfix : CR.rep (f.1 k) x =
      ∑ i, (S.glue k i).mult x (CR.rep (f.1 i) (holoMap (S.glue k i).map x)) := by
    rw [← rep_combine hp' _ _ _ hxs, (S.mem_sections_iff hp hp').1 f.2]
  rw [hfix, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (congrArg (t • ·) (D.glue_coords_term hx i _).symm)
  by_cases hi : D.toBranchedCharts.point k x ∈ (D.chart i).source
  · rw [if_pos hi, if_pos hi, hw i hi, ← map_smul, ← map_smul, ← map_smul]
    congr 1
    simp only [Complex.real_smul]
    ring
  · rw [if_neg hi, if_neg hi, map_zero, smul_zero, smul_zero]

/-- The data near a branch value: sheets, a cut-off function supported over them, and the values
about the branch points. -/
theorem BranchedSystem.exists_localData [CompactSpace X] (hex : D.IsExact) (hr : D.IsReading r ν)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hc : D.IsCoeffs Jc Ac) {b : ℝ × ℝ}
    (hb : b ∈ D.toBranchedCharts.sing) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hbU : b ∈ U)
    (f : S.sections p) (h0 : ∀ k, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
      holoMap (D.toBranchedCharts.read k) x ∈ U →
        (S.operator S' p r ν Jc Ac f).1 k x = 0) :
    ∃ (W : Set (ℝ × ℝ)) (M : D.toBranchedCharts.Sheets W) (V : Set (ℝ × ℝ)) (θ : ℝ × ℝ → ℝ)
      (a : (Σ k : M.centres, Fin (D.toBranchedCharts.mult k)) → ℝ × ℝ → ℂ),
      IsOpen V ∧ ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ W ∩ interior strip ∧
      tsupport θ ⊆ V ∧ (∀ᶠ y in 𝓝 b, θ y = 1) ∧
      (∀ b' ∈ D.toBranchedCharts.sing, b' ≠ b → ∀ᶠ y in 𝓝 b', θ y = 0) ∧
      (∀ kl, ContDiffOn ℝ ∞ (a kl) V) ∧
      ∀ (k : M.centres) (x : ℝ × ℝ), holoMap (D.toBranchedCharts.read k) x ∈ V →
        CR.rep (f.1 k) x = lineFrame (D.shape k x)
          (∑ l : Fin (D.toBranchedCharts.mult k),
            a ⟨k, l⟩ (holoMap (D.toBranchedCharts.read k) x) *
              (equivRealProdCLM.symm x - D.center k) ^ (l : ℕ)) := by
  classical
  obtain ⟨k₀, hk₀, hk₀b⟩ := Finset.mem_image.1 hb
  have hbi : b ∈ interior strip := by
    rw [← hk₀b, mem_interior_strip_iff, ContinuousLinearEquiv.symm_apply_apply]
    exact D.value_mem k₀ hk₀
  obtain ⟨W, hbW, M, hM⟩ := D.toBranchedCharts.exists_sheetsAt (interior_subset hbi)
  have hMb : ∀ k : M.centres, equivRealProdCLM (D.value k) = b := fun k => by
    rw [hM k k.2, ContinuousLinearEquiv.apply_symm_apply]
  choose Vc hVc hbVc a ha hrep using fun k : M.centres =>
    D.exists_coreSplit hex hr hp hp' hc f (M.centres_subset k.2) hU ((hMb k).symm ▸ hbU) (h0 k)
  let V : Set (ℝ × ℝ) := W ∩ interior strip ∩ (⋂ k, Vc k) ∩
    {y | |y.2| < D.cut} ∩ ((↑(D.sing.erase b) : Set (ℝ × ℝ)))ᶜ
  have hV : IsOpen V := (((M.isOpen.inter isOpen_interior).inter
    (isOpen_iInter_of_finite hVc)).inter
      (isOpen_lt continuous_snd.abs continuous_const)).inter
        (Finset.finite_toSet _).isClosed.isOpen_compl
  have hbV : b ∈ V := by
    refine ⟨⟨⟨⟨hbW, hbi⟩, mem_iInter.2 fun k => ?_⟩, ?_⟩, by simp⟩
    · exact hMb k ▸ hbVc k
    · show |b.2| < D.cut
      have h := (D.value_lt k₀ hk₀).trans ((le_max_left D.height 0).trans_lt D.lt_cut)
      rw [← hk₀b]
      simpa [Complex.equivRealProdCLM_apply] using h
  obtain ⟨θ, hθ, hθV⟩ := exists_isCutoff {b} hV (by simpa using hbV) fun y hy => hy.1.1.1.2
  refine ⟨W, M, V, θ, fun kl => a kl.1 kl.2, hV, hθ.smooth, hθ.compact,
    fun y hy => (hθV hy).1.1.1, hθV, hθ.eventually_one b (Finset.mem_singleton_self b),
    fun b' hb' hne => ?_, fun kl => (ha kl.1 kl.2).mono fun y hy => mem_iInter.1 hy.1.1.2 kl.1,
    fun k x hxV => ?_⟩
  · refine ((isClosed_tsupport θ).isOpen_compl.mem_nhds fun h => ?_ : _ ∈ 𝓝 b') |>
      eventually_of_mem <| fun y hy => image_eq_zero_of_notMem_tsupport hy
    exact (hθV h).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hb'⟩))
  have h := hrep k _ (mem_iInter.1 hxV.1.1.2 k) (equivRealProdCLM.symm x) (by
    rw [holoMap, ContinuousLinearEquiv.symm_apply_apply])
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h, D.shape_eq_lead (D.blend_eq_zero hxV.1.2.le)]

variable [DecidableEq ι] [CompactSpace X]

namespace PushFrame

variable (F : PushFrame D) (I : Intertwiner S S' g) (hread : I.read = D.toBranchedCharts.read)
  (hfield : ∀ k, EqOn (I.field k) (D.toBranchedCharts.extend k (D.psi k) (F.reading k)) strip)
include hread hfield

open Classical in
/-- **The part on the sheets** of a section is pulled from a section of the strip. -/
theorem exists_sheetPart (hg : 0 < g) (hp : 2 < p) (hp' : p ≠ ⊤) {W : Set (ℝ × ℝ)}
    (M : D.toBranchedCharts.Sheets W) {θ : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθW : tsupport θ ⊆ W ∩ strip) (f : S.sections p) :
    ∃ ξ : TR.StripSections g p, ∀ k, ∀ x ∈ D.toBranchedCharts.dom k,
      holoMap (D.toBranchedCharts.read k) x ∉ D.toBranchedCharts.sing →
        pullFun (I.read k) (I.field k) (CR.rep ξ) x =
          (if D.toBranchedCharts.point k x ∈ M.coreSet then 0
            else θ (holoMap (D.toBranchedCharts.read k) x)) • CR.rep (f.1 k) x := by
  let w₀ : ι → ℝ × ℝ → ℝ := fun i x =>
    if D.toBranchedCharts.point i x ∈ M.coreSet then 0
    else θ (holoMap (D.toBranchedCharts.read i) x)
  have hw₀ : ∀ i, ContDiffOn ℝ ∞ (w₀ i) (D.dom i) := fun i x hx => by
    have hT := D.contDiff_holoMap_read i
    by_cases hts : holoMap (D.read i) x ∈ tsupport θ
    · have hev := M.eventually_coreSet hx (hθW hts).1
      by_cases hq : D.point i x ∈ M.coreSet
      · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (hev.mono fun z hz => if_pos (hz.2 hq)) (if_pos hq)
      · exact ((hθ.comp hT).contDiffWithinAt).congr_of_eventuallyEq
          (hev.mono fun z hz => if_neg fun h => hq (hz.1 h)) (if_neg hq)
    · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (hT.continuous.continuousAt.eventually_mem
          ((isClosed_tsupport θ).isOpen_compl.mem_nhds hts))] with z hz
        simp [w₀, image_eq_zero_of_notMem_tsupport hz]
      · simp [w₀, image_eq_zero_of_notMem_tsupport hts]
  obtain ⟨T, hT⟩ := hθc.isCompact.bddAbove_image continuous_snd.abs.continuousOn
  let w : ι → ℝ × ℝ → ℂ := fun i x => ((w₀ i x : ℝ) : ℂ)
  have hctr : ∀ i ∈ D.branched, ∀ᶠ x in 𝓝 (equivRealProdCLM (D.center i)), w i x = 0 := by
    intro i hi
    let xc := equivRealProdCLM (D.center i)
    have hTc : holoMap (D.read i) xc = equivRealProdCLM (D.value i) := by
      rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, BranchedCharts.read, if_pos hi,
        powerMap, sub_self, zero_pow (by have := (D.nondegenerate i hi).1; omega), mul_zero,
        add_zero]
    by_cases hts : equivRealProdCLM (D.value i) ∈ tsupport θ
    · have hxc : xc ∈ D.dom i := by
        rw [BranchedCharts.dom, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
        exact (D.proj_center hi).2.2
      have hcore := M.center_mem_coreSet (M.mem_centres hi (hθW hts)) (hθW hts)
      have hev := M.eventually_coreSet hxc (hTc ▸ (hθW hts).1)
      rw [nhdsWithin_eq_nhds.2 ((D.isOpen_dom hi).mem_nhds hxc)] at hev
      exact hev.mono fun z hz => by simp [w, w₀, hz.2 hcore]
    · filter_upwards [(D.contDiff_holoMap_read i).continuous.continuousAt.eventually_mem
        ((isClosed_tsupport θ).isOpen_compl.mem_nhds (hTc ▸ hts))] with z hz
      simp [w, w₀, image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨n, src, ρ, hρ⟩ := F.exists_fibrePush hg w
    (fun i => Complex.ofRealCLM.contDiff.comp_contDiffOn (hw₀ i)) hctr
    ⟨T + 1, 0, fun i hi x hx h => by
      have h0 : θ (holoMap (D.read i) x) = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
        have h1 := hT ⟨_, h', rfl⟩
        simp [holoMap, BranchedCharts.read, hi] at h1
        linarith
      simp [w, w₀, h0]⟩
    fun i x _ _ => Complex.ofReal_im _
  have hQ' := Intertwiner.exists_pushSection (p := p) hp hp' src ρ
  obtain ⟨Q, hQ⟩ := hQ'
  refine ⟨Q f.1, fun k x hx hys => ?_⟩
  have hxs := D.dom_subset k hx
  rw [F.pullFun_eq I hread hfield _ k hx, hQ _ _ (D.holoMap_read_mem hx),
    (hρ _ _ (D.holoMap_read_mem hx)).2 hys k x hx rfl, map_sum, Finset.smul_sum]
  exact D.sum_glue_coords hp hp' f hx (w₀ k x) w fun i hi => by
    simp only [w, w₀, D.point_coords hi, D.holoMap_read_coords hx hi]

omit [CompactSpace X] in
open Classical in
/-- **The part about the branch points:** prescribed polynomials are pulled from a section of the
strip. -/
theorem exists_corePart {W : Set (ℝ × ℝ)} (M : D.toBranchedCharts.Sheets W) {θ : ℝ × ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθW : tsupport θ ⊆ W ∩ interior strip)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hθV : tsupport θ ⊆ V)
    (a : (Σ k : M.centres, Fin (D.toBranchedCharts.mult k)) → ℝ × ℝ → ℂ)
    (ha : ∀ kl, ContDiffOn ℝ ∞ (a kl) V) :
    ∃ ξ : TR.StripSections g p, ∀ k, ∀ x ∈ D.toBranchedCharts.dom k,
      (D.toBranchedCharts.point k x ∉ M.coreSet → pullFun (I.read k) (I.field k) (CR.rep ξ) x = 0) ∧
      ∀ k' : M.centres, k = k' → D.toBranchedCharts.point k x ∈ M.nbhd (.inr k') →
        pullFun (I.read k) (I.field k) (CR.rep ξ) x = θ (holoMap (D.toBranchedCharts.read k) x) •
          lineFrame (D.shape k x) (∑ l : Fin (D.toBranchedCharts.mult k'),
            a ⟨k', l⟩ (holoMap (D.toBranchedCharts.read k) x) *
              (equivRealProdCLM.symm x - D.center k') ^ (l : ℕ)) := by
  let u : ℝ × ℝ → Fin M.count ⊕ (Σ k : M.centres, Fin (D.toBranchedCharts.mult k)) → ℂ :=
    fun y => Sum.elim (fun _ => 0) fun kl => a kl y
  let c : ℝ × ℝ → Fin g → ℂ := fun y => θ y • F.solve M y (u y)
  have hcs : ContDiff ℝ ∞ c := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ tsupport θ
    · have hO : IsOpen (V ∩ (W ∩ interior strip)) :=
        hV.inter (M.isOpen.inter isOpen_interior)
      refine hθ.contDiffAt.smul ((F.smooth_solve M (f := fun y => y) (s := V ∩ (W ∩ interior strip))
        contDiffOn_id (fun z hz => ⟨hz.2.1, interior_subset hz.2.2⟩) fun b => ?_).contDiffAt
          (hO.mem_nhds ⟨hθV hy, hθW hy⟩))
      rcases b with j | kl
      · exact contDiffOn_const
      · exact (ha kl).mono inter_subset_left
    · refine (contDiffAt_const (c := (0 : Fin g → ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hy] with z hz
      simp [c, image_eq_zero_of_notMem_tsupport hz]
  have hcc : HasCompactSupport c := hθc.smul_right
  have hedge : ∀ z : ℝ × ℝ, z.1 = 0 ∨ z.1 = 1 → θ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := mem_interior_strip_iff.1 (hθW h).2
      rcases hz with hz | hz <;>
        simp [complexStrip, Complex.equivRealProdCLM_symm_apply, hz] at this
  obtain ⟨ξ, hξ⟩ := exists_section_of_compactSupport (p := p) (hcs.of_le (by simp)) hcc
    (F₀ := fun _ => CR.realSubspace g) (F₁ := fun _ => CR.realSubspace g) fun t =>
      ⟨by simp [c, hedge (0, t) (.inl rfl)], by simp [c, hedge (1, t) (.inr rfl)]⟩
  have hrep : EqOn (CR.rep ξ) c strip :=
    CR.rep_eqOn ξ hcs.continuous.continuousOn (hξ.mono fun x hx => congrArg Prod.fst hx)
  refine ⟨ξ, fun k x hx => ?_⟩
  rw [F.pullFun_eq I hread hfield _ k hx, hrep (D.holoMap_read_mem hx)]
  obtain ⟨y, hy⟩ : ∃ y, holoMap (D.read k) x = y := ⟨_, rfl⟩
  rw [hy]
  by_cases hθy : θ y = 0
  · have hc0 : c y = 0 := by simp only [c, hθy, zero_smul]
    refine ⟨fun _ => ?_, fun k' _ _ => ?_⟩ <;> simp [hc0, hθy]
  have hyW : y ∈ W ∩ strip :=
    ⟨(hθW (subset_tsupport _ hθy)).1, hy ▸ D.holoMap_read_mem hx⟩
  have hcy : F.value k x (c y) = (θ y : ℂ) * F.value k x (F.solve M y (u y)) := by
    show F.value k x (θ y • F.solve M y (u y)) = _
    rw [← Complex.coe_smul, map_smul, smul_eq_mul]
  rcases F.value_solve M hyW hx hy (u y) with ⟨j, hj, hval⟩ | ⟨k', hk', hq, hval⟩
  · refine ⟨fun _ => ?_, fun k'' _ h => ?_⟩
    · rw [hcy, hval]
      simp [u]
    · exact absurd h (Set.disjoint_left.1 (M.nbhd_disjoint Sum.inl_ne_inr)
        (hj ▸ (M.sheet_mem j y hyW).2.2.1))
  · refine ⟨fun h => absurd (mem_iUnion.2 ⟨k', hq⟩) h, fun k'' hk'' h => ?_⟩
    obtain rfl : k' = k'' := Subtype.ext (hk'.symm.trans hk'')
    subst hk'
    rw [(M.core k' _ hq).1, one_smul, hcy, hval, ← Complex.real_smul, map_smul]
    rfl

open Classical in
/-- **Near a branch value a solution is pulled from a section of the strip.** -/
theorem exists_localPart (hg : 0 < g) (hp : 2 < p) (hp' : p ≠ ⊤) (hex : D.IsExact)
    (hr : D.IsReading r ν) (hc : D.IsCoeffs Jc Ac) {b : ℝ × ℝ}
    (hb : b ∈ D.toBranchedCharts.sing) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hbU : b ∈ U)
    (f : S.sections p) (h0 : ∀ k, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
      holoMap (D.toBranchedCharts.read k) x ∈ U →
        (S.operator S' p r ν Jc Ac f).1 k x = 0) :
    ∃ θ : ℝ × ℝ → ℝ, (∀ᶠ y in 𝓝 b, θ y = 1) ∧
      (∀ b' ∈ D.toBranchedCharts.sing, b' ≠ b → ∀ᶠ y in 𝓝 b', θ y = 0) ∧
      ∃ ξ : TR.StripSections g p, ∀ k, ∀ x ∈ D.toBranchedCharts.dom k,
        holoMap (D.toBranchedCharts.read k) x ∉ D.toBranchedCharts.sing →
          pullFun (I.read k) (I.field k) (CR.rep ξ) x =
            θ (holoMap (D.toBranchedCharts.read k) x) • CR.rep (f.1 k) x := by
  obtain ⟨W, M, V, θ, a, hV, hθ, hθc, hθW, hθV, hθ1, hθ0, ha, hrep⟩ :=
    D.exists_localData hex hr hp hp' hc hb hU hbU f h0
  obtain ⟨ξ₁, hξ₁⟩ := F.exists_sheetPart I hread hfield hg hp hp' M hθ hθc
    (hθW.trans (inter_subset_inter_right _ interior_subset)) f
  obtain ⟨ξ₂, hξ₂⟩ :=
    F.exists_corePart I hread hfield (p := p) M hθ hθc hθW hV hθV a ha
  refine ⟨θ, hθ1, hθ0, ξ₁ + ξ₂, fun k x hx hys => ?_⟩
  obtain ⟨h2, h2'⟩ := hξ₂ k x hx
  have hadd : pullFun (I.read k) (I.field k) (CR.rep (ξ₁ + ξ₂)) x =
      pullFun (I.read k) (I.field k) (CR.rep ξ₁) x +
        pullFun (I.read k) (I.field k) (CR.rep ξ₂) x := by
    rw [map_add CR.rep ξ₁ ξ₂]
    exact map_add _ _ _
  rw [hadd, hξ₁ k x hx hys]
  by_cases hq : D.point k x ∈ M.coreSet
  swap
  · rw [if_neg hq, h2 hq, add_zero]
  obtain ⟨k', hk'⟩ := mem_iUnion.1 hq
  obtain rfl : k = k' := by
    by_contra hne
    exact (M.core k' _ hk').2.2 k hne (D.point_mem_source hx)
  rw [if_pos hq, zero_smul, zero_add, h2' k' rfl hk']
  by_cases hθy : θ (holoMap (D.read k') x) = 0
  · rw [hθy, zero_smul, zero_smul]
  rw [hrep k' x (hθV (subset_tsupport _ hθy))]

/-- **Over a neighbourhood of the branch values a solution is pulled from one section.** -/
theorem exists_localPreimage (hg : 0 < g) (hp : 2 < p) (hp' : p ≠ ⊤) (hex : D.IsExact)
    (hr : D.IsReading r ν) (hc : D.IsCoeffs Jc Ac) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hBU : ↑D.toBranchedCharts.sing ⊆ U)
    {η : Lp (Fin g → ℂ) p (volume.restrict strip)}
    (hη : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x ∈ U → η x = 0) (f : S.sections p)
    (hf : ∀ k, ((S.operator S' p r ν Jc Ac f).1 k : ℝ × ℝ → Fin 1 → ℂ)
      =ᵐ[volume.restrict strip] pullConj (I.read k) (I.field k) η) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ ↑D.toBranchedCharts.sing ⊆ V ∧
      ∃ ξ : TR.StripSections g p, ∀ k, ∀ x ∈ strip, holoMap (I.read k) x ∈ V →
        CR.rep (f.1 k) x = pullFun (I.read k) (I.field k) (CR.rep ξ) x := by
  classical
  have h0 : ∀ k, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
      holoMap (D.toBranchedCharts.read k) x ∈ U →
        (S.operator S' p r ν Jc Ac f).1 k x = 0 := fun k => by
    have hind : (η : ℝ × ℝ → Fin g → ℂ) =ᵐ[volume.restrict strip] Uᶜ.indicator η := by
      filter_upwards [hη] with x hx
      by_cases hxU : x ∈ U
      · rw [indicator_of_notMem (not_not.2 hxU), hx hxU]
      · rw [indicator_of_mem hxU]
    filter_upwards [hf k, I.ae_pullConj_congr hind k] with x h1 h2 hxU
    rw [h1, h2, pullConj, hread, indicator_of_notMem (not_not.2 hxU), smul_zero, map_zero]
  choose! θ hθ1 hθ0 ξ hξ using fun b (hb : b ∈ D.toBranchedCharts.sing) =>
    F.exists_localPart I hread hfield hg hp hp' hex hr hc hb hU (hBU hb) f h0
  let Θ : ℝ × ℝ → ℝ := fun y => ∑ b ∈ D.sing, θ b y
  refine ⟨interior {y | Θ y = 1}, isOpen_interior, fun b hb => mem_interior_iff_mem_nhds.2 ?_,
    ∑ b ∈ D.sing, ξ b, fun k x hxs hxV => ?_⟩
  · filter_upwards [hθ1 b hb, (Finset.eventually_all D.sing).2 fun b' hb' =>
      (show ∀ᶠ y in 𝓝 b, b' ≠ b → θ b' y = 0 by
        by_cases hne : b' = b
        · exact .of_forall fun y h => absurd hne h
        · exact (hθ0 b' hb' b hb (Ne.symm hne)).mono fun y hy _ => hy)] with y h1 h0'
    show ∑ b' ∈ D.sing, θ b' y = 1
    rw [Finset.sum_eq_single_of_mem b hb fun b' hb' hne => h0' b' hb' hne, h1]
  by_cases hx : x ∈ D.dom k
  swap
  · rw [(F.pull_eq_zero I hfield _ k hxs hx).1,
      D.rep_eq_zero hp hp' f hxs hx]
  let G : ℝ × ℝ → Fin 1 → ℂ :=
    fun z => pullFun (I.read k) (I.field k) (CR.rep (∑ b ∈ D.sing, ξ b)) z
  have hxV' : x ∈ holoMap (D.read k) ⁻¹' interior {y | Θ y = 1} := by
    rw [← hread]
    exact hxV
  let O := holoMap (D.read k) ⁻¹' interior {y | Θ y = 1}
  have hO : IsOpen O := isOpen_interior.preimage (D.contDiff_holoMap_read k).continuous
  let R := D.dom k ∩ O ∩ {z | holoMap (D.read k) z ∉ D.sing}
  have hEq : EqOn (CR.rep (f.1 k)) G R := fun z hz => by
    have hsum : G z = ∑ b ∈ D.sing, pullFun (I.read k) (I.field k) (CR.rep (ξ b)) z := by
      simp only [G, pullFun]
      rw [map_sum, Finset.sum_apply, map_sum]
    rw [hsum, Finset.sum_congr rfl fun b hb => hξ b hb k z hz.1.1 hz.2, ← Finset.sum_smul,
      show ∑ b ∈ D.sing, θ b (holoMap (D.read k) z) = 1 from
        interior_subset (s := {y | Θ y = 1}) hz.1.2, one_smul]
  have hG : ContinuousOn G (D.dom k ∩ O) := by
    have hd : ContinuousOn (fun z => D.psi k (D.point k z) •
        F.reading k z (CR.rep (∑ b ∈ D.sing, ξ b) (holoMap (D.read k) z))) (D.dom k) :=
      (D.smooth_cut k k).1.continuousOn.smul ((F.smooth_reading k).continuousOn.clm_apply
        ((CR.continuousOn_rep _).comp (D.contDiff_holoMap_read k).continuous.continuousOn
          fun z hz => D.holoMap_read_mem hz))
    refine (hd.congr fun z hz => ?_).mono inter_subset_left
    rw [show G z = _ from F.pullFun_eq I hread hfield _ k hz, reading_apply]
  refine hEq.of_subset_closure ((CR.continuousOn_rep _).mono fun z hz => D.dom_subset k hz.1)
    hG inter_subset_left (fun z hz => ?_) ⟨hx, hxV'⟩
  have hcl := D.dom_subset_closure k hz.1
  exact closure_mono (fun w hw => (⟨⟨hw.2.1.1, hw.1⟩, hw.2.2⟩ : w ∈ R))
    (hO.inter_closure ⟨hz.2, hcl⟩)

end PushFrame

end BorderedFloer.Strips.Index
