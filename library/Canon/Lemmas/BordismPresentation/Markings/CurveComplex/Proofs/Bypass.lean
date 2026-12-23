/-
Surgery along a free segment, with a parallel bypassing the surgered curve.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.MinimalPosition
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.Proofs.LiftedSegment

/-!
# A surgery with a bypass

Let an arc of a curve `b` meet a curve `a` just at its ends, which lie on one lift of `a`, and
let a closed set miss both `a` and the arc.  Both ends of the arc leave `a` on one side, so a
parallel `w` of `a` on the other side misses the arc.  The surgered curve `γ` is homotopic to
`a` and misses `w` and the closed set, and it crosses a parallel of `b` in fewer points than `a`
crosses `b`.

## Main results

* `Canon.SimpleClosedCurve.exists_bypass`: the curves `w`, `γ` and the parallel of `b`.
-/

noncomputable section

open Set Function Filter Surface Topology
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

omit [T2Space F] in
/-- The parallels of a band are homotopic. -/
theorem IsAnnularBand.isHomotopicTo_parallel {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (r s : ℝ) : (he.parallel r).IsHomotopicTo (he.parallel s) :=
  ⟨1, .inl rfl, fun q => e (q.2, (1 - q.1) * r + q.1 * s),
    he.contMDiff.continuous.comp (by fun_prop), fun t => by simp; rfl, fun t => by simp; rfl,
    fun _ t => he.periodic t _⟩

namespace SimpleClosedCurve

variable [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] {E : Type} [TopologicalSpace E]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → F}

omit [ConnectedSpace F] [IsManifold (𝓡 2) ∞ F] in
/-- Some parallel of the core of a band misses an arc which meets the core just at its ends,
both on one lift: it lies on the side which the arc does not enter at either end. -/
private theorem exists_disjoint_parallel {a b : SimpleClosedCurve (𝓡 2) F} {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) (hea : he.parallel 0 = a) (hp : IsCoveringMap p)
    {β A : C(ℝ, E)} (hβ : ∀ t, p (β t) = b t) (hA : ∀ t, p (A t) = a t) {φ₀ φ₁ u v : ℝ}
    (hφ : φ₀ < φ₁) (hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range) (hu : A u = β φ₀)
    (hv : A v = β φ₁) :
    ∃ s, s ≠ 0 ∧ Disjoint (he.parallel s).range (b.toFun '' Icc φ₀ φ₁) := by
  obtain ⟨W, hWp, hWset, hheight⟩ := exists_twoSidedFamily hp he
  subst hWp
  have hea' : (he.parallel 0).range = a.range := by rw [hea]
  obtain ⟨D, -, hD⟩ := TwoSidedFamily.exists_wall (F := W) (i := ()) (y := β φ₀)
    (by rw [hWset, hea', hβ, ← hβ φ₀, ← hu, hA]; exact ⟨u, rfl⟩)
  have hD₁ : β φ₁ ∈ D.1.2 := by
    rw [D.eq_connectedComponentIn hD, hWset, hea', ← hu,
      a.component_eq_range hp A.continuous hA, ← hv]
    exact ⟨v, rfl⟩
  have hoff : ∀ t ∈ Ioo φ₀ φ₁, β t ∉ D.1.2 := fun t htI h => hfree t htI <| by
    have := D.proj_mem h
    rwa [hβ, hWset, hea'] at this
  set h := fun t => bandHeight e (b t) with hh
  have hsgn : ∀ {φ}, β φ ∈ D.1.2 →
      ∀ᶠ t in 𝓝 φ, SignType.sign (D.sideFun (β t)) = SignType.sign (h t) := by
    intro φ hφD
    obtain ⟨hr, h0⟩ := he.mem_range_parallel_iff.1 (show b φ ∈ (he.parallel 0).range by
      have := D.proj_mem hφD
      rwa [hβ, hWset] at this)
    have h1 := β.continuous.continuousAt.eventually (D.eventually_sign_sideFun hφD)
    have h2 : ∀ᶠ t in 𝓝 φ, b t ∈ Set.range e := b.contMDiff_toFun.continuous.continuousAt.eventually
      (he.isOpen_range.mem_nhds hr)
    have h3 : ∀ᶠ t in 𝓝 φ, |h t| < 1 :=
      ((he.contDiffAt_height_comp b hr).continuousAt.abs).eventually
        (gt_mem_nhds (by simp [h0]))
    filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
    obtain ⟨q, hq⟩ := ht2
    have hyq : h t = q.2 := by rw [hh]; dsimp only; rw [← hq, he.bandHeight_apply]
    rw [ht1, hβ, ← hq, hyq, show D.1.1 = () from Subsingleton.elim _ _,
      hheight q (hyq ▸ ht3)]
  -- the sign of the side along the arc
  obtain ⟨σ, hσ, hside⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ t ∈ Icc φ₀ φ₁, 0 ≤ σ * D.sideFun (β t) := by
    have hcon : ∀ {x y : ℝ}, x ∈ Ioo φ₀ φ₁ → y ∈ Ioo φ₀ φ₁ →
        (0 < D.sideFun (β x) ↔ 0 < D.sideFun (β y)) := fun hx hy =>
      TwoSidedLift.pos_iff_of_isPreconnected ((map_continuous D.sideFun).comp β.continuous)
        isPreconnected_Ioo (fun t htI e => hoff t htI ((D.sideFun_eq_zero _).1 e)) hx hy
    obtain ⟨c, hc⟩ := nonempty_Ioo.2 hφ
    have hz : ∀ t ∈ Icc φ₀ φ₁, t ∈ Ioo φ₀ φ₁ ∨ D.sideFun (β t) = 0 := fun t htI => by
      rcases eq_or_lt_of_le htI.1 with rfl | h1
      · exact .inr ((D.sideFun_eq_zero _).2 hD)
      rcases eq_or_lt_of_le htI.2 with rfl | h2
      · exact .inr ((D.sideFun_eq_zero _).2 hD₁)
      exact .inl ⟨h1, h2⟩
    by_cases hpos : 0 < D.sideFun (β c)
    · refine ⟨1, .inl rfl, fun t htI => ?_⟩
      rcases hz t htI with htO | h0
      · rw [one_mul]; exact ((hcon hc htO).1 hpos).le
      · simp [h0]
    · refine ⟨-1, .inr rfl, fun t htI => ?_⟩
      rcases hz t htI with htO | h0
      · rw [neg_one_mul, neg_nonneg]
        exact not_lt.1 fun h => hpos ((hcon hc htO).2 h)
      · simp [h0]
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc φ₀ φ₁,
      t ∈ Icc φ₀ φ₁ → σ * s < 0 → b t ∉ (he.parallel s).range := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t htI => ?_
    set C := e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) with hC
    by_cases htC : b t ∈ C
    · obtain ⟨q, -, hq⟩ := htC
      have htr : b t ∈ Set.range e := ⟨q, hq⟩
      have hcont : ContinuousAt h t := (he.contDiffAt_height_comp b htr).continuousAt
      by_cases h0 : h t = 0
      · have htD : β t ∈ D.1.2 := by
          have hta : b t ∈ a.range := hea' ▸ he.mem_range_parallel_iff.2 ⟨htr, h0⟩
          rcases eq_or_lt_of_le htI.1 with rfl | h1
          · exact hD
          rcases eq_or_lt_of_le htI.2 with rfl | h2
          · exact hD₁
          exact absurd hta (hfree t ⟨h1, h2⟩)
        refine ((continuous_snd.tendsto ((0 : ℝ), t)).eventually (hsgn htD)).mono
          fun z hz hzI hσz hmem => ?_
        have hzs : h z.2 = z.1 := (he.mem_range_parallel_iff.1 hmem).2
        rw [hzs] at hz
        have := hside z.2 hzI
        rcases hσ with rfl | rfl
        · rw [one_mul] at hσz this
          rw [sign_neg hσz, sign_eq_neg_one_iff] at hz
          linarith
        · rw [neg_one_mul] at hσz this
          rw [sign_pos (neg_lt_zero.1 hσz), sign_eq_one_iff] at hz
          linarith
      · refine ((continuous_fst.tendsto ((0 : ℝ), t)).prodMk_nhds
          (hcont.tendsto.comp (continuous_snd.tendsto ((0 : ℝ), t)))).eventually
          (isClosed_eq continuous_fst continuous_snd |>.isOpen_compl.mem_nhds
            (show ((0 : ℝ), h t) ∉ {w : ℝ × ℝ | w.1 = w.2} from Ne.symm h0)) |>.mono
          fun z hz _ _ hmem => hz ?_
        exact (he.mem_range_parallel_iff.1 hmem).2.symm
    · have hclosed : IsClosed C :=
        ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed
      refine ((((continuous_fst.tendsto ((0 : ℝ), t)).eventually
        (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos))).and
          ((b.contMDiff_toFun.continuous.comp continuous_snd).continuousAt.eventually
            (hclosed.isOpen_compl.mem_nhds (show (b.toFun ∘ Prod.snd) ((0 : ℝ), t) ∉ C from htC)))
        ).mono fun z hz _ _ hmem => hz.2 ?_
      obtain ⟨τ, hτ⟩ := hmem
      refine ⟨(Int.fract τ, z.1), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hz.1⟩, ?_⟩
      show e (Int.fract τ, z.1) = b z.2
      rw [← show e (τ, z.1) = b z.2 from hτ, show Int.fract τ = τ - ⌊τ⌋ * 1 by
        rw [mul_one, Int.self_sub_floor]]
      exact (show Periodic (fun x => e (x, z.1)) 1 from fun x => he.periodic x _).sub_int_mul_eq
        ⌊τ⌋
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨-σ * (δ / 2), mul_ne_zero ?_ (by linarith), disjoint_right.2 ?_⟩
  · rcases hσ with rfl | rfl <;> norm_num
  · rintro _ ⟨t, htI, rfl⟩
    refine hball ?_ t htI htI ?_
    · rw [Real.dist_eq, sub_zero]
      rcases hσ with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith
    · rcases hσ with rfl | rfl <;> linarith

/-- An arc of `b` which meets the curve `a` just at its ends, on one lift of `a`, gives a curve
`γ` homotopic to `a` and crossing a parallel of `b` in fewer points, together with a parallel of
`a` which misses both `a` and `γ`; both miss a closed set missed by `a` and the arc, and the
parallel of `b` crosses finitely many curves as often as `b` does. -/
theorem exists_bypass (o : ManifoldOrientation (𝓡 2) F) {a b : SimpleClosedCurve (𝓡 2) F}
    (ht : a.IsTransverse b) (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) (hp : IsCoveringMap p)
    (hps : Surjective p) {β A : C(ℝ, E)} (hβ : ∀ t, p (β t) = b t) (hA : ∀ t, p (A t) = a t)
    {φ₀ φ₁ u v : ℝ} (hφ : φ₀ < φ₁) (hφ' : φ₁ < φ₀ + 1)
    (hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range) (hu : A u = β φ₀) (hv : A v = β φ₁) {K₀ : Set F}
    (hK₀ : IsClosed K₀) (hKa : Disjoint K₀ a.range) (hKb : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ K₀)
    {κ : Type*} [Finite κ] {c : κ → SimpleClosedCurve (𝓡 2) F} (hc : ∀ k, (c k).IsTransverse b) :
    ∃ w γ b' : SimpleClosedCurve (𝓡 2) F, w.IsHomotopicTo a ∧ γ.IsHomotopicTo a ∧
      b'.IsHomotopicTo b ∧ Disjoint w.range a.range ∧ Disjoint w.range γ.range ∧
      Disjoint K₀ w.range ∧ Disjoint K₀ γ.range ∧ γ.IsTransverse b' ∧
      (γ.range ∩ b'.range).ncard < (a.range ∩ b.range).ncard ∧ Disjoint b.range b'.range ∧
      ∀ k, (c k).IsTransverse b' ∧
        ((c k).range ∩ b'.range).ncard = ((c k).range ∩ b.range).ncard := by
  obtain ⟨e, he, hea, heK⟩ := exists_annularBand_subset o hK₀.isOpen_compl
    (γ := a) (subset_compl_iff_disjoint_right.2 hKa.symm)
  obtain ⟨s, hs, hsarc⟩ :=
    exists_disjoint_parallel he hea hp hβ hA hφ hfree hu hv
  set w := he.parallel s with hw
  have hwK : Disjoint K₀ w.range := disjoint_right.2 fun z ⟨τ, hτ⟩ => heK ⟨(τ, s), hτ⟩
  have hwa : Disjoint w.range a.range := hea ▸ he.disjoint_parallel hs
  obtain ⟨a', A', x₀, x₁, ε, hε, hAr, hAfun, hA', hx, hx', he₀, he₁⟩ :=
    exists_segment_of_return o ht hp hps ha hβ hA hφ hφ' hfree hu hv
  have ht' : a'.IsTransverse b := ht.of_range_eq hAr rfl
  have hA₀b : a' x₀ = b φ₀ := by rw [← hA', ← he₀, hβ]
  have hA₁b : a' x₁ = b φ₁ := by
    rw [← hβ, he₁, hA', show a'.toFun (x₁ - 1) = a' x₁ from a'.periodic.sub_eq x₁]
  obtain ⟨f, hf, hfb, -⟩ := exists_annularBand_subset o isOpen_univ (subset_univ b.range)
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ k, (hf.parallel r).IsTransverse (c k) ∧
      ((hf.parallel r).range ∩ (c k).range).ncard = (b.range ∩ (c k).range).ncard := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [hf.eventually_ncard_eq o (g := c k) (hfb.symm ▸ (hc k).symm)] with r hr
    rwa [hfb] at hr
  obtain ⟨δ, hδ, hδev⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨r, hr, hrδ, hrA, hrcard⟩ := hf.exists_parallel_arc o (g := a')
    (hfb.symm ▸ ht'.symm) hx hx' (hfb.symm ▸ ⟨φ₀, hA₀b.symm⟩) hδ
  have hcount := hδev (show dist r 0 < δ by rwa [Real.dist_eq, sub_zero])
  set b' := hf.parallel r with hb'
  have hbb' : Disjoint b.range b'.range := hfb ▸ hf.disjoint_parallel (Ne.symm hr)
  set K := b'.range ∪ (K₀ ∪ w.range) with hKdef
  have hK : IsClosed K :=
    b'.isCompact_range.isClosed.union (hK₀.union w.isCompact_range.isClosed)
  have hoff : ∀ {x φ}, a' x = b φ → a' x ∉ K := by
    intro x φ hxφ h
    have hxa : a' x ∈ a.range := hAr ▸ ⟨x, rfl⟩
    rcases h with h | h | h
    · exact disjoint_left.1 hbb' ⟨φ, hxφ.symm⟩ h
    · exact disjoint_left.1 hKa h hxa
    · exact disjoint_left.1 hwa h hxa
  obtain ⟨γ, -, hγK, hγt, j, hj, hγA, -⟩ := exists_surgery_loopHomotopic_pow o isOpen_univ
    (subset_univ a'.range) (subset_univ b.range) ht' hp hps hβ hA' (m := 1) hx hx' hφ hφ' he₀
    (by simpa using he₁) (hAr.symm ▸ hfree) hK (hoff hA₀b) (hoff hA₁b)
  have hres : ∀ S ⊆ K,
      γ.range ∩ S = (a'.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ S := fun S hS => by
    have := congrArg (· ∩ S) hγK
    simpa only [inter_assoc, inter_eq_right.2 hS] using this
  have hmiss : ∀ S ⊆ K, Disjoint S a.range → Disjoint S (b.toFun '' Ioo φ₀ φ₁) →
      Disjoint S γ.range := fun S hS h1 h2 => by
    rw [disjoint_iff_inter_eq_empty, inter_comm, hres S hS, ← disjoint_iff_inter_eq_empty,
      disjoint_union_left]
    exact ⟨h1.symm.mono_left (hAr ▸ image_subset_range _ _), h2.symm⟩
  refine ⟨w, γ, b', hea ▸ he.isHomotopicTo_parallel s 0, ?_, hfb ▸ hf.isHomotopicTo_parallel r 0,
    hwa, ?_, hwK, ?_, ?_, ?_, hbb', fun k => ⟨(hcount k).1.symm, ?_⟩⟩
  · rw [Int.natAbs_one] at hj
    obtain rfl | rfl := show j = 1 ∨ j = -1 by omega
    · exact ⟨ε, hε, by simpa [hAfun] using hγA⟩
    · refine ⟨-ε, ?_, by simpa [hAfun] using hγA⟩
      rcases hε with rfl | rfl <;> norm_num
  · exact hmiss _ (subset_union_of_subset_right subset_union_right _) hwa
      (hsarc.mono_right (image_mono Ioo_subset_Icc_self))
  · refine hmiss _ (subset_union_of_subset_right subset_union_left _) hKa ?_
    exact disjoint_right.2 fun z ⟨t, htI, htz⟩ => htz ▸ hKb t htI
  · exact hγt b' subset_union_left hrA.symm (isTransverse_of_disjoint hbb')
  · rw [hres _ subset_union_left, union_inter_distrib_right,
      (hbb'.mono_left (image_subset_range b.toFun _)).inter_eq, union_empty, inter_comm]
    refine hrcard.trans_lt ?_
    rw [hfb, ← hAr]
    refine ncard_lt_ncard ⟨fun z hz => ⟨image_subset_range _ _ hz.2, hz.1⟩, fun h => ?_⟩
      (finite_inter_range o ht')
    obtain ⟨t, htI, hta⟩ := (h ⟨⟨x₀, rfl⟩, φ₀, hA₀b.symm⟩).2
    linarith [a'.injOn_Ico x₀ ⟨le_rfl, by linarith⟩ ⟨htI.1.le, htI.2.trans_lt hx'⟩ hta.symm,
      htI.1]
  · rw [inter_comm, (hcount k).2, inter_comm]

end SimpleClosedCurve

end Canon
