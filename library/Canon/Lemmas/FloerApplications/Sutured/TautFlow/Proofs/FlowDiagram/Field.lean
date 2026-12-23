/-
A gradient-like field from a side flow on a copy with narrow annuli.
-/
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Pullback
import Canon.Lemmas.Sutured.BoundaryHeight
import Canon.Lemmas.Sutured.DiagramOfField.Push
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush

/-!
# The gradient-like field of a side flow

On a copy of a side whose annuli lie in a region without orbits at zeros and carry an increasing
height, the lifted field is blended near the annuli with a field that is vertical on them.  The
height of the flow is pushed to `±1` near `R±` by a function of a height with these values on the
boundary, and the blend increases it.

## Main results

* `FarFloer.Sutured.TautFlow.exists_flowField`
-/

noncomputable section

open Set Filter Function Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The derivative of a function along a vector at a point of a manifold with boundary. -/
private abbrev rate {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (G : M → ℝ) (q : M) (v : TangentSpace (𝓡∂ 3) q) : ℝ :=
  mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q v

/-- A smooth function of a real variable that is zero up to `a`, increases from there to `1` at
`1`, with positive derivative. -/
theorem exists_endProfile {a : ℝ} (ha : a < 1) :
    ∃ K : ℝ → ℝ, ContDiff ℝ ∞ K ∧ (∀ x, x ≤ a → K x = 0 ∧ deriv K x = 0) ∧
      (∀ x, 0 ≤ deriv K x) ∧ (∀ x, a < x → x ≤ 1 → 0 < deriv K x) ∧ K 1 = 1 ∧
      ∀ x, x ≤ 1 → 0 ≤ K x ∧ K x ≤ 1 ∧ (x < 1 → K x < 1) := by
  set S := Real.smoothTransition
  have hc : 0 < S (1 / 2) := Real.smoothTransition.pos_of_pos one_half_pos
  have hl : 0 < 2 * (1 - a) := by linarith
  set K : ℝ → ℝ := fun x => S ((x - a) / (2 * (1 - a))) / S (1 / 2) with hK
  have hs : ContDiff ℝ ∞ K := (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).div_const _
  have hd : ∀ x, HasDerivAt K
      (deriv S ((x - a) / (2 * (1 - a))) * (1 / (2 * (1 - a))) / S (1 / 2)) x := fun x =>
    ((Real.smoothTransition.contDiff.differentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
      _).hasDerivAt.comp x (((hasDerivAt_id x).sub_const a).div_const _)).div_const _
  have h0 : ∀ x, x ≤ a → K x = 0 := fun x hx => by
    simp only [hK, S, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) hl.le), zero_div]
  have hnn : ∀ x, 0 ≤ deriv K x := fun x => by
    rw [(hd x).deriv]
    exact div_nonneg (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
      (div_nonneg zero_le_one hl.le)) hc.le
  have hpos : ∀ x, a < x → x ≤ 1 → 0 < deriv K x := fun x h1 h2 => by
    rw [(hd x).deriv]
    refine div_pos (mul_pos (_root_.Sutured.Profile.deriv_smoothTransition_pos
      (div_pos (sub_pos.2 h1) hl) ?_) (div_pos one_pos hl)) hc
    rw [div_lt_one hl]
    linarith
  have hK1 : K 1 = 1 := by
    simp only [hK]
    rw [show (1 - a) / (2 * (1 - a)) = 1 / 2 by field_simp [sub_ne_zero.2 ha.ne']]
    exact div_self hc.ne'
  have hmono : Monotone K := monotone_of_deriv_nonneg (hs.differentiable (by simp)) hnn
  refine ⟨K, hs, fun x hx => ⟨h0 x hx, ?_⟩, hnn, hpos, hK1, fun x hx =>
    ⟨div_nonneg (Real.smoothTransition.nonneg _) hc.le, (hmono hx).trans_eq hK1, fun hx1 => ?_⟩⟩
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by
      rw [h0 x hx]
      exact div_nonneg (Real.smoothTransition.nonneg _) hc.le)
  · rcases le_or_gt x a with h | h
    · rw [h0 x h]; exact one_pos
    · exact ((strictMonoOn_of_deriv_pos (convex_Icc a 1) hs.continuous.continuousOn
        fun y hy => by
          rw [interior_Icc] at hy
          exact hpos y hy.1 hy.2.le) ⟨h.le, hx⟩ ⟨ha.le, le_rfl⟩ hx1).trans_eq hK1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : _root_.Sutured.SuturedManifold o} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N} (F : SideFlow oN h s)

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- Off the annuli a field that points out along `R₊` and in along `R₋` increases a height that is
`±1` there, if a field with the same sign does. -/
theorem rate_pos_of_sameSign {g : M → ℝ} {q : M} (hq : q ∈ (𝓡∂ 3).boundary M)
    (hg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) g q)
    (hconst : ∀ᶠ r in 𝓝 q, r ∈ (𝓡∂ 3).boundary M → g r = g q)
    {v v' : TangentSpace (𝓡∂ 3) q} (hv : 0 < rate g q v)
    (hs : 0 < (show E3 from v) 0 * (show E3 from v') 0) : 0 < rate g q v' := by
  obtain ⟨k, hk, -⟩ := exists_mfderiv_eq_mul hq hg hconst
  replace hv : 0 < k * (show E3 from v) 0 := hv.trans_eq (hk v)
  refine lt_of_lt_of_eq ?_ (hk v').symm
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_pos (pos_of_mul_pos_left hv h1.le) h2
  · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left hv h1.le) h2

/-- **The field.**  On a copy with annuli in a region that the orbits at zeros miss, along which
the height increases, a gradient-like field is the lifted one off a closed part of the region. -/
theorem exists_flowField (hc : γ.IsSideCopy oN h s e) (hh : Canon.Chartwise.IsCompactSide h)
    {U : Set N} (hU : IsOpen U) (hZU : ∀ x ∈ U, ∀ p,
      x ∉ unstableIn h F.field p ∪ stableIn h F.field p)
    (hA : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, e (γ.collar i (z, t)) ∈ U ∧
      0 < deriv (fun r => F.height (e (γ.collar i (z, r)))) t) :
    ∃ (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (a b : Fin F.size → M) (W : Set M),
      _root_.Sutured.IsGradientLike γ w f a b ∧
      (∀ q ∈ (𝓡∂ 3).interior M, f q ∈ Ioo (-1 : ℝ) 1) ∧ IsClosed W ∧ γ.annuli ⊆ W ∧ e '' W ⊆ U ∧
      (∀ q ∉ W, w q = liftField e F.field q) ∧ (∀ i, e (a i) = F.low i) ∧
      ∀ j, e (b j) = F.high j := by
  classical
  have hT := hc.tori_eq
  have hi := hc.injective_mfderiv
  set w₀ : ∀ q : M, TangentSpace (𝓡∂ 3) q := liftField e F.field
  have hw₀s := contMDiff_liftField hi hc.contMDiff F.contMDiff_field
  obtain ⟨g, wb, Ub, hUbo, hUbb, hgs, hwbs, ⟨hgm, hgp, hgsut⟩, hgI, hgint, hbvb, -, hgpos⟩ :=
    γ.exists_boundaryHeight hT
  -- the scaled height of the flow
  set u : M → ℝ := F.height ∘ e
  have hus : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u := F.contMDiff_height.comp hc.contMDiff
  obtain ⟨C, hC⟩ := (isCompact_range hus.continuous).bddAbove
  obtain ⟨C', hC'⟩ := (isCompact_range hus.continuous).bddBelow
  set ε : ℝ := 1 / (2 * (|C| + |C'| + 1)) with hε
  have hεpos : 0 < ε := by positivity
  set E : M → ℝ := fun q => ε * u q
  have hEs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ E := contMDiff_const.mul hus
  have hEI : ∀ q, |E q| < 1 := fun q => by
    have h1 : |u q| ≤ |C| + |C'| := abs_le.2
      ⟨by linarith [hC' (mem_range_self q), neg_abs_le C', abs_nonneg C],
        by linarith [hC (mem_range_self q), le_abs_self C, abs_nonneg C']⟩
    rw [abs_mul, abs_of_pos hεpos, hε, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith [abs_nonneg C, abs_nonneg C']
  have hEd : ∀ q (v : TangentSpace (𝓡∂ 3) q), (rate E q v) =
      ε * (rate u q v) := fun q v => by
    have h1 := const_smul_mfderiv ((hus q).mdifferentiableAt (by simp)) ε
    exact DFunLike.congr_fun h1 v
  have hsign : ∀ q, (𝓡∂ 3).IsInteriorPoint q ↔ 0 < h (e q) := fun q => (isSideCopy_signs hc q).2
  have hnn : ∀ q, 0 ≤ h (e q) := fun q => hc.range_eq.subset (mem_range_self q)
  have hE₀ : ∀ q, w₀ q ≠ 0 → 0 < (rate E q (w₀ q)) := fun q hq => by
    rw [hEd]
    refine mul_pos hεpos ?_
    exact (F.increases _ (hnn q) fun h0 => hq ((liftField_eq_zero_iff hi q).2 h0)).trans_eq
      (rate_liftField hi hc.contMDiff F.contMDiff_height q).symm
  -- the zeros
  have hpre : ∀ y, 0 < h y → ∃ q, e q = y := fun y hy =>
    hc.range_eq.superset (le_of_lt hy : 0 ≤ h y)
  choose a ha using fun i => hpre _ (F.low_zero i).1
  choose b hb using fun j => hpre _ (F.high_zero j).1
  have hzero₀ : ∀ q, w₀ q = 0 ↔ q ∈ range a ∪ range b := fun q => by
    rw [liftField_eq_zero_iff hi]
    refine ⟨fun h0 => ?_, ?_⟩
    · rcases F.zeros _ (hnn q) h0 with ⟨i, hi'⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨i, hc.isEmbedding.injective ((ha i).trans hi')⟩
      · exact Or.inr ⟨j, hc.isEmbedding.injective ((hb j).trans hj)⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · rw [ha]; exact Canon.IsLinearZero.field_eq_zero (F.low_zero i).2.1
      · rw [hb]; exact Canon.IsLinearZero.field_eq_zero (F.high_zero j).2.1
  have hzU : ∀ q, w₀ q = 0 → e q ∉ U := fun q hq hqU => by
    have h0 := (liftField_eq_zero_iff hi q).1 hq
    refine hZU _ hqU _ (Or.inl (mem_unstableIn_self ?_ h0).1)
    rcases F.zeros _ (hnn q) h0 with ⟨i, hi'⟩ | ⟨j, hj⟩
    · exact hi' ▸ (F.low_zero i).1
    · exact hj ▸ (F.high_zero j).1
  -- the region of the blend
  have hdE : Continuous fun q => (rate E q (wb q)) :=
    (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hEs hwbs.contMDiffOn)).continuous
  set V : Set M := Ub ∩ e ⁻¹' U ∩ {q | 0 < (rate E q (wb q))}
  have hVo : IsOpen V := (hUbo.inter (hU.preimage hc.contMDiff.continuous)).inter
    (isOpen_lt continuous_const hdE)
  have hAc : IsClosed γ.annuli := isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      (isClosed_Icc.preimage continuous_snd) fun p hp => ⟨mem_univ _, hp⟩).image
      (γ.collar i).contMDiff.continuous |>.isClosed
  have hAV : γ.annuli ⊆ V := fun q hq => by
    obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨hqU, hd⟩ := hA i z t ht
    refine ⟨⟨hUbb (γ.collar_subset i (mem_range_self _)), hqU⟩, ?_⟩
    obtain ⟨r, hr, hreq⟩ := (hbvb _).2.2 i z t ht rfl
    have hline : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r : ℝ => γ.collar i (z, r)) t :=
      (((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt
        (by simp)
    have hcomp := mfderiv_comp_apply t ((hus _).mdifferentiableAt (by simp)) hline (1 : ℝ)
    rw [mfderiv_eq_fderiv] at hcomp
    show 0 < (rate E _ (wb _))
    rw [hEd]
    refine mul_pos hεpos (lt_of_lt_of_eq (mul_pos hr hd) ?_)
    refine Eq.trans ?_ (congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) u _) hreq).symm
    rw [← fderiv_apply_one_eq_deriv]
    refine Eq.trans ?_ (map_smul (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) u _) r _).symm
    exact congrArg (r * ·) hcomp
  obtain ⟨V₁, hV₁o, hAV₁, hV₁V⟩ := normal_exists_closure_subset hAc hVo hAV
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (𝓡∂ 3) (t := closure V₁) hAc (hAV₁.trans (interior_maximal subset_closure hV₁o))
  set w : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => χ q • wb q + (1 - χ q) • w₀ q
  have hws : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) :=
    (χ.contMDiff.smul_section hwbs).add_section
      ((contMDiff_const.sub χ.contMDiff).smul_section hw₀s)
  have hoff : ∀ q ∉ closure V₁, w q = w₀ q := fun q hq => by
    simp [w, hχ0 q hq]
  have hrate : ∀ (G : M → ℝ) q, (rate G q (w q)) =
      χ q * (rate G q (wb q)) +
        (1 - χ q) * (rate G q (w₀ q)) := fun G q => by
    let D : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q
    show D (χ q • (show E3 from wb q) + (1 - χ q) • (show E3 from w₀ q)) = _
    rw [map_add, map_smul, map_smul]
    rfl
  have hEw : ∀ q, (χ q = 0 ∧ w₀ q = 0) ∨
      0 < (rate E q (w q)) := fun q => by
    obtain ⟨h0, h1⟩ := hχI q
    rw [hrate]
    rcases h0.eq_or_lt with hz | hz
    · by_cases hw0 : w₀ q = 0
      · exact Or.inl ⟨hz.symm, hw0⟩
      · right
        rw [← hz, zero_mul, zero_add, sub_zero, one_mul]
        exact hE₀ q hw0
    · right
      have hqc : q ∈ closure V₁ := by_contra fun hn => hz.ne' (hχ0 q hn)
      refine add_pos_of_pos_of_nonneg (mul_pos hz (hV₁V hqc).2) ?_
      refine mul_nonneg (sub_nonneg.2 h1) (le_of_lt ?_)
      exact hE₀ q fun hw0 => hzU q hw0 (hV₁V hqc).1.2
  -- the part near the boundary where the boundary height increases
  have hdg : Continuous fun q => (rate g q (w₀ q)) :=
    (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hgs hw₀s.contMDiffOn)).continuous
  have hsides : ∀ q ∈ (𝓡∂ 3).boundary M, q ∉ γ.annuli →
      q ∈ γ.rPlus \ γ.annuli ∨ q ∈ γ.rMinus \ γ.annuli := fun q hq hqA => by
    rw [γ.boundary_eq, hT, union_empty] at hq
    rcases hq with (hp | hm) | hi'
    · exact Or.inl ⟨hp, hqA⟩
    · exact Or.inr ⟨hm, hqA⟩
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hi'
      exact (hqA (mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩)).elim
  have hsignv : ∀ q ∈ (𝓡∂ 3).boundary M, q ∉ γ.annuli →
      0 < (show E3 from wb q) 0 * (show E3 from w₀ q) 0 := fun q hq hqA => by
    obtain ⟨δ, hδ, -, hδP, hδm⟩ := hc.exists_width
    obtain ⟨c, hcp, hc0⟩ := outward_liftField F hc hh hq
    rcases hsides q hq hqA with h' | h'
    · have hneg := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ((hbvb q).1 h')).2
      refine mul_pos_of_neg_of_neg hneg (hc0.trans_lt (neg_lt_zero.2 (mul_pos hcp ?_)))
      exact hδ.1.trans_le (hδP q h'.1)
    · have hneg : -((show E3 from wb q) 0) < 0 :=
        ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ((hbvb q).2.1 h')).2
      refine mul_pos (neg_lt_zero.1 hneg) ((neg_pos.2 ?_).trans_eq hc0.symm)
      exact mul_neg_of_pos_of_neg hcp ((hδm q h'.1).trans_lt (neg_lt_zero.2 hδ.1))
  have hnotEdge : ∀ q, q ∉ γ.annuli → q ∉ γ.edges := fun q hq ⟨i, z, he⟩ => hq <| by
    rcases he with rfl | rfl <;>
      exact mem_iUnion.2 ⟨i, mem_image_of_mem _ (show _ ∈ {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} by
        norm_num [mem_ofPred_eq])⟩
  have hg₀ : ∀ q ∈ (𝓡∂ 3).boundary M, q ∉ γ.annuli →
      0 < (rate g q (w₀ q)) := fun q hq hqA => by
    refine rate_pos_of_sameSign hq ((hgs q).mdifferentiableAt (by simp)) ?_
      (hgpos q (hUbb hq) (hnotEdge q hqA)) (hsignv q hq hqA)
    rcases hsides q hq hqA with h' | h'
    · filter_upwards [(γ.isClosed_rMinus.union hAc).isOpen_compl.mem_nhds (show q ∉ γ.rMinus ∪
        γ.annuli from fun hh' => hh'.elim (disjoint_left.1 γ.disjoint_rPlus_rMinus h'.1) h'.2)]
        with r hr hrb
      rcases hsides r hrb (fun hA' => hr (Or.inr hA')) with h'' | h''
      · rw [hgp r h''.1, hgp q h'.1]
      · exact absurd (Or.inl h''.1) hr
    · filter_upwards [(γ.isClosed_rPlus.union hAc).isOpen_compl.mem_nhds (show q ∉ γ.rPlus ∪
        γ.annuli from fun hh' => hh'.elim (disjoint_right.1 γ.disjoint_rPlus_rMinus h'.1) h'.2)]
        with r hr hrb
      rcases hsides r hrb (fun hA' => hr (Or.inr hA')) with h'' | h''
      · exact absurd (Or.inl h''.1) hr
      · rw [hgm r h''.1, hgm q h'.1]
  obtain ⟨O, hOo, hAO, hO1⟩ : ∃ O : Set M, IsOpen O ∧ γ.annuli ⊆ O ∧ ∀ q ∈ O, χ q = 1 := by
    obtain ⟨O, hOo, hAO, hO1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
    exact ⟨O, hOo, hAO, hO1⟩
  set Ω : Set M := Ub ∩ (O ∪ {q | 0 < (rate g q (w₀ q))})
  have hΩo : IsOpen Ω := hUbo.inter (hOo.union (isOpen_lt continuous_const hdg))
  have hΩb : (𝓡∂ 3).boundary M ⊆ Ω := fun q hq => ⟨hUbb hq, by
    by_cases hqA : q ∈ γ.annuli
    · exact Or.inl (hAO hqA)
    · exact Or.inr (hg₀ q hq hqA)⟩
  have hgΩ : ∀ q ∈ Ω, q ∉ γ.edges → 0 < (rate g q (w q)) := by
    intro q ⟨hqb, hq⟩ hqe
    rw [hrate]
    rcases hq with hq | hq
    · rw [hO1 q hq, one_mul, sub_self, zero_mul, add_zero]
      exact hgpos q hqb hqe
    · obtain ⟨h0, h1⟩ := hχI q
      rcases h1.eq_or_lt with hz | hz
      · rw [hz, one_mul, sub_self, zero_mul, add_zero]
        exact hgpos q hqb hqe
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h0 (hgpos q hqb hqe).le)
          (mul_pos (sub_pos.2 hz) hq)
  -- the level beyond which the height is pushed
  obtain ⟨a₀, ha₀, ha₀1, hlev, hlevz⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ < 1 ∧
      (∀ q, a₀ < |g q| → q ∈ Ω) ∧ ∀ q, w₀ q = 0 → |g q| < a₀ := by
    set Z : Set M := Ωᶜ ∪ (range a ∪ range b)
    have hZ : IsCompact Z := (hΩo.isClosed_compl.union
      ((finite_range a).union (finite_range b)).isClosed).isCompact
    have hZint : ∀ q ∈ Z, (𝓡∂ 3).IsInteriorPoint q := fun q hq => by
      rcases hq with hq | ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [(𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint]
        exact fun hb' => hq (hΩb hb')
      · exact (hsign _).2 ((ha i).symm ▸ (F.low_zero i).1)
      · exact (hsign _).2 ((hb j).symm ▸ (F.high_zero j).1)
    obtain ⟨m, hm1, hm⟩ : ∃ m < (1 : ℝ), ∀ q ∈ Z, |g q| ≤ m := by
      rcases Z.eq_empty_or_nonempty with hne | hne
      · exact ⟨0, one_pos, fun q hq => absurd (hne ▸ hq) (notMem_empty q)⟩
      · obtain ⟨q, hq, hmax⟩ := hZ.exists_isMaxOn hne hgs.continuous.abs.continuousOn
        exact ⟨|g q|, abs_lt.2 (hgint q (hZint q hq)), fun r hr => hmax hr⟩
    refine ⟨(max m 0 + 1) / 2, by linarith [le_max_right m 0],
      by linarith [max_lt hm1 one_pos], fun q hq => ?_, fun q hq => ?_⟩
    · by_contra hn
      linarith [hm q (Or.inl hn), le_max_left m 0, max_lt hm1 one_pos]
    · linarith [hm q (Or.inr ((hzero₀ q).1 hq)), le_max_left m 0, max_lt hm1 one_pos]
  obtain ⟨K, hKs, hK0, hKd, hKpos, hK1, hKI⟩ := exists_endProfile ha₀1
  set f : M → ℝ := fun q => E q * (1 - K (g q) - K (-g q)) + K (g q) - K (-g q)
  have hfs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f :=
    ((hEs.mul ((contMDiff_const.sub (hKs.contMDiff.comp hgs)).sub
      (hKs.contMDiff.comp hgs.neg))).add (hKs.contMDiff.comp hgs)).sub
        (hKs.contMDiff.comp hgs.neg)
  have hfd : ∀ q (v : TangentSpace (𝓡∂ 3) q), (rate f q v) =
      (1 - K (g q) - K (-g q)) * (rate E q v) +
        (deriv K (g q) * (1 - E q) + deriv K (-g q) * (1 + E q)) *
          (rate g q v) := fun q v => by
    obtain ⟨DE, hDE, hDE'⟩ : ∃ DE : E3 →L[ℝ] ℝ, HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) E q DE ∧
        DE v = (rate E q v) :=
      ⟨_, ((hEs q).mdifferentiableAt (by simp)).hasMFDerivAt, rfl⟩
    obtain ⟨Dg, hDg, hDg'⟩ : ∃ Dg : E3 →L[ℝ] ℝ, HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) g q Dg ∧
        Dg v = (rate g q v) :=
      ⟨_, ((hgs q).mdifferentiableAt (by simp)).hasMFDerivAt, rfl⟩
    have hKp : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun r => K (g r)) q (deriv K (g q) • Dg) := by
      have h1 := (hKs.differentiable (by simp) (g q)).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp q hDg
      refine h1.congr_mfderiv ?_
      ext x
      show Dg x * deriv K (g q) = deriv K (g q) * Dg x
      exact mul_comm _ _
    have hKm : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun r => K (-g r)) q (-(deriv K (-g q)) • Dg) := by
      have h1 := (hKs.differentiable (by simp) (-g q)).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp q
        hDg.neg
      refine h1.congr_mfderiv ?_
      ext x
      show (-(Dg x)) * deriv K (-g q) = -(deriv K (-g q)) * Dg x
      ring
    have hF := ((hDE.mul ((((hasMFDerivAt_const (1 : ℝ) q).sub hKp).sub hKm))).add hKp).sub hKm
    refine (DFunLike.congr_fun (show HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f q _ from hF).mfderiv v).trans ?_
    rw [← hDE', ← hDg']
    change E3 at v
    show ((E q • ((0 : E3 →L[ℝ] ℝ) - deriv K (g q) • Dg - -(deriv K (-g q)) • Dg) +
      (1 - K (g q) - K (-g q)) • DE) + deriv K (g q) • Dg - -(deriv K (-g q)) • Dg) v = _
    simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul]
    ring
  have hKnn : ∀ q, 0 ≤ 1 - K (g q) - K (-g q) := fun q => by
    rcases le_or_gt (g q) 0 with h' | h'
    · rw [(hK0 _ (h'.trans ha₀.le)).1]
      linarith [(hKI (-g q) (by linarith [(hgI q).1])).2.1]
    · rw [(hK0 (-g q) (by linarith)).1]
      linarith [(hKI (g q) (hgI q).2).2.1]
  have hfpos : ∀ q, q ∉ γ.edges → ¬(χ q = 0 ∧ w₀ q = 0) →
      0 < (rate f q (w q)) := by
    intro q hqe hnz
    obtain ⟨hE1, hE2⟩ := abs_lt.1 (hEI q)
    have hdEw := (hEw q).resolve_left hnz
    rw [hfd]
    rcases le_or_gt |g q| a₀ with h' | h'
    · obtain ⟨h1, h2⟩ := abs_le.1 h'
      rw [(hK0 _ h2).1, (hK0 _ h2).2, (hK0 (-g q) (by linarith)).1,
        (hK0 (-g q) (by linarith)).2]
      simpa using hdEw
    · refine add_pos_of_nonneg_of_pos (mul_nonneg (hKnn q) hdEw.le)
        (mul_pos ?_ (hgΩ q (hlev q h') hqe))
      rcases lt_abs.1 h' with h'' | h''
      · exact add_pos_of_pos_of_nonneg (mul_pos (hKpos _ h'' (hgI q).2) (by linarith))
          (mul_nonneg (hKd _) (by linarith))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (hKd _) (by linarith))
          (mul_pos (hKpos _ h'' (by linarith [(hgI q).1])) (by linarith))
  have hwz : ∀ q, w q = 0 ↔ χ q = 0 ∧ w₀ q = 0 := fun q => by
    refine ⟨fun h0 => (hEw q).resolve_right fun hp => hp.ne' ?_, fun ⟨h1, h2⟩ => ?_⟩
    · rw [h0]
      exact map_zero (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) E q)
    · simp [w, h1, h2]
  have hzV : ∀ q, w₀ q = 0 → q ∉ closure V₁ := fun q hq hc' => hzU q hq (hV₁V hc').1.2
  have hfz : ∀ q, w₀ q = 0 → f q = E q := fun q hq => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hlevz q hq)
    simp [f, (hK0 _ h2.le).1, (hK0 (-g q) (by linarith)).1]
  have hcomb : ∀ q x, (g q = 1 → x = 1) → (g q = -1 → x = -1) → |g q| = 1 → f q = x := by
    intro q x h1 h2 hq
    rcases (abs_eq one_pos.le).1 hq with hg1 | hg1
    · simp [f, hg1, hK1, (hK0 (-1) (by linarith)).1, h1 hg1]
    · simp [f, hg1, hK1, (hK0 (-1) (by linarith)).1, h2 hg1]
  have hfI : ∀ q, f q ∈ Icc (-1 : ℝ) 1 ∧ (|g q| < 1 → f q ∈ Ioo (-1 : ℝ) 1) := fun q => by
    obtain ⟨hE1, hE2⟩ := abs_lt.1 (hEI q)
    rcases le_or_gt (g q) 0 with h' | h'
    · obtain ⟨hk1, hk2, hk3⟩ := hKI (-g q) (by linarith [(hgI q).1])
      simp only [f, (hK0 _ (h'.trans ha₀.le)).1]
      refine ⟨⟨by nlinarith, by nlinarith⟩, fun hlt => ?_⟩
      have := hk3 (by linarith [(abs_lt.1 hlt).1])
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨hk1, hk2, hk3⟩ := hKI (g q) (hgI q).2
      simp only [f, (hK0 (-g q) (by linarith)).1]
      refine ⟨⟨by nlinarith, by nlinarith⟩, fun hlt => ?_⟩
      have := hk3 (abs_lt.1 hlt).2
      exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨w, f, a, b, closure V₁, ⟨hws, hfs, ⟨?_, ?_, ?_⟩, fun q => ?_, fun i => ?_, fun j => ?_,
    ⟨fun q => (hfI q).1, fun q hq => ?_, fun q hq => ?_, fun i z => ?_⟩, fun q hqe hne => ?_,
    fun q => ?_⟩, fun q hq => (hfI q).2 (abs_lt.2 (hgint q hq)), isClosed_closure,
    hAV₁.trans subset_closure,
    (image_mono hV₁V).trans (image_subset_iff.2 fun q hq => hq.1.2), hoff, ha, hb⟩
  · exact fun i j hij => Sum.inl_injective (F.injective (a₁ := .inl i) (a₂ := .inl j)
      (by simp only [Sum.elim_inl, ← ha, hij]))
  · exact fun i j hij => Sum.inr_injective (F.injective (a₁ := .inr i) (a₂ := .inr j)
      (by simp only [Sum.elim_inr, ← hb, hij]))
  · rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact Sum.inl_ne_inr (F.injective (a₁ := .inl i) (a₂ := .inr j)
      (by simp only [Sum.elim_inl, Sum.elim_inr, ← ha, ← hb, hj]))
  · rw [hwz, ← hzero₀]
    exact ⟨And.right, fun h0 => ⟨hχ0 q (hzV q h0), h0⟩⟩
  · have h0 : w₀ (a i) = 0 := (hzero₀ _).2 (Or.inl ⟨i, rfl⟩)
    refine ⟨((hasStandardZero_liftField hi hc.contMDiff
      ((hsign _).2 ((ha i).symm ▸ (F.low_zero i).1))
      (k := 1) (by rw [ha]; exact (F.low_zero i).2.1))).congr_on_open
        isClosed_closure.isOpen_compl (hzV _ h0) fun q hq => hoff q hq, ?_⟩
    rw [hfz _ h0]
    exact mul_neg_of_pos_of_neg hεpos ((congrArg F.height (ha i)).trans_lt (F.low_zero i).2.2)
  · have h0 : w₀ (b j) = 0 := (hzero₀ _).2 (Or.inr ⟨j, rfl⟩)
    refine ⟨((hasStandardZero_liftField hi hc.contMDiff
      ((hsign _).2 ((hb j).symm ▸ (F.high_zero j).1))
      (k := 2) (by rw [hb]; exact (F.high_zero j).2.1))).congr_on_open
        isClosed_closure.isOpen_compl (hzV _ h0) fun q hq => hoff q hq, ?_⟩
    rw [hfz _ h0]
    exact mul_pos hεpos ((F.high_zero j).2.2.trans_eq (congrArg F.height (hb j)).symm)
  · exact hcomb q (-1) (fun hg1 => absurd hg1 (by rw [hgm q hq]; norm_num)) (fun _ => rfl)
      (by rw [hgm q hq]; norm_num)
  · exact hcomb q 1 (fun _ => rfl) (fun hg1 => absurd hg1 (by rw [hgp q hq]; norm_num))
      (by rw [hgp q hq]; norm_num)
  · have hu0 : u (γ.suture i z) = 0 := by
      obtain ⟨δ, -, hδA, -, -⟩ := hc.exists_width
      refine (F.height_edge _ ((isSideCopy_signs hc _).1.1
        (γ.collar_subset i (mem_range_self (z, 0))))).2.2 ?_
      exact (hδA i z 0 (by norm_num)).trans (mul_zero δ)
    simp [f, E, hu0, hgsut i z, (hK0 0 ha₀.le).1]
  · exact hfpos q hqe fun hz => hne ((hwz q).2 hz)
  · refine ⟨fun hq => (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ?_,
      fun hq => (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ?_, fun i z t ht hq => ?_⟩
    · have hqb : q ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hq.1)))
      have h1 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ((hbvb q).1 hq)).2
      have h2 := neg_of_mul_pos_right (hsignv q hqb hq.2) h1.le
      refine ⟨hqb, ?_⟩
      show (χ q • (show E3 from wb q) + (1 - χ q) • (show E3 from w₀ q)) 0 < 0
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      rcases (hχI q).2.eq_or_lt with hz | hz
      · rw [hz, one_mul, sub_self, zero_mul, add_zero]; exact h1
      · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (hχI q).1 h1.le)
          (mul_neg_of_pos_of_neg (sub_pos.2 hz) h2)
    · have hqb : q ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hq.1)))
      have h1 : 0 < (show E3 from wb q) 0 :=
        neg_lt_zero.1 ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ((hbvb q).2.1 hq)).2
      have h2 := pos_of_mul_pos_right (hsignv q hqb hq.2) h1.le
      refine ⟨hqb, ?_⟩
      show (-(χ q • (show E3 from wb q) + (1 - χ q) • (show E3 from w₀ q))) 0 < 0
      rw [PiLp.neg_apply, neg_lt_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      rcases (hχI q).2.eq_or_lt with hz | hz
      · rw [hz, one_mul, sub_self, zero_mul, add_zero]; exact h1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (hχI q).1 h1.le)
          (mul_pos (sub_pos.2 hz) h2)
    · have hqA : q ∈ γ.annuli := mem_iUnion.2 ⟨i, (z, t), ht, hq⟩
      obtain ⟨r, hr, hreq⟩ := (hbvb q).2.2 i z t ht hq
      refine ⟨r, hr, ?_⟩
      show χ q • (show E3 from wb q) + (1 - χ q) • (show E3 from w₀ q) = _
      rw [hO1 q (hAO hqA), one_smul, sub_self, zero_smul, add_zero]
      exact hreq

end FarFloer.Sutured.TautFlow

end
