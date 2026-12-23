/-
A levelled height for the field of a side flow.
-/
import Canon.Bridge.Proofs.Sutured.GradientLikeExistence
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Field
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Lifts

/-!
# The levelled height

No orbit of a side flow joins two zeros of one index, so the branches into the zeros of index one
of its field on a copy come from `R₋` and those out of the zeros of index two go to `R₊`.  So on a
balanced copy there is a height along this field with one level for each index.

## Main results

* `FarFloer.Sutured.TautFlow.exists_levelledFlowField`
-/

noncomputable section

open Set Filter Function Topology Canon.Sutured Sutured.EndFlow
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : _root_.Sutured.SuturedManifold o} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N}

omit [CompactSpace M] [T2Space M] in
/-- The flow of an end pair is a height flow. -/
theorem isHeightFlow_of_pairFlow {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M} {v : M → E3}
    {f : M → ℝ} (hp : IsEndPair ι v f) {Θ : Flow ℝ M} {φ : ℝ → P → P}
    (hF : IsPairFlow ι v Θ φ) :
    _root_.Sutured.IsHeightFlow (fun q => v q) f fun t q => Θ t q where
  contMDiff_field := hp.contMDiff_field
  contMDiff_height := hp.contMDiff_height
  continuous_flow := Θ.cont'
  map_zero := Θ.map_zero_apply
  map_add s t q := Θ.map_add s t q
  isMIntegralCurve := hF.isIntegralCurve
  field_eq_zero q hq := hp.eq_zero_of_abs (le_antisymm (hp.abs_le q) hq)
  mfderiv_pos q hq := hp.increases q hq
  abs_lt_one q hq := by
    obtain ⟨y, rfl⟩ := hp.isInteriorModel.range_eq.ge hq
    exact hp.abs_lt y

/-- If no orbit of the side joins two of the zeros below, the branches of a pair into its zeros of
index one come from the bottom end. -/
theorem hasLowBranches_of_flow {P : Type} [TopologicalSpace P] [T2Space P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M} {v : M → E3}
    {f : M → ℝ} (hp : IsEndPair ι v f) (hc : γ.IsSideCopy oN h s e) {U : Set N} {W : Set M}
    (hU : IsOpen U) (hW : IsClosed W) (hWU : e '' W ⊆ U) {X : N → E3}
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : ∀ q ∉ W, (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) e q (w q)) = X (e q)) {μ : M → ℝ}
    (hv : ∀ q, v q = μ q • (show E3 from w q)) (hμ : Continuous μ)
    (hμpos : ∀ q, (𝓡∂ 3).IsInteriorPoint q → 0 < μ q) {d : ℕ} {a b : Fin d → M}
    (hzero : ∀ y, pullField ι v y = 0 → ι y ∈ range a ∪ range b)
    (hone : ∀ q, Canon.IsLinearZero (pullField ι v) q 1 → ι q ∈ range a)
    (hμ1 : ∀ i, ∀ᶠ r in 𝓝 (a i), μ r = 1) (haW : ∀ i, a i ∉ W)
    (hfa : ∀ i, f (a i) < 0) (hfb : ∀ j, 0 < f (b j))
    (hZU : ∀ x ∈ U, ∀ i, x ∉ unstableIn h X (e (a i)) ∪ stableIn h X (e (a i)))
    (hno : ∀ i k, i ≠ k → Disjoint (unstableIn h X (e (a i))) (stableIn h X (e (a k)))) :
    HasLowBranches ι v f := by
  intro Θ φ hF q y hq hne hlim
  have hι := hp.isInteriorModel
  have hΘ := isHeightFlow_of_pairFlow hp hF
  rcases hF.exists_tendsto_atBot hp y with hbot | ⟨z, hz, hzlim⟩
  · exact Or.inl hbot
  exfalso
  have hq0 := pullField_eq_zero_of_isLinearZero hq
  have hy0 : v (ι y) ≠ 0 := fun h0 => hne <| by
    refine hι.isOpenEmbedding.injective (tendsto_nhds_unique
      (tendsto_const_nhds.congr' (Eventually.of_forall fun t => ?_))
      ((hι.contMDiff.continuous.tendsto q).comp hlim))
    rw [comp_apply, hF.map_flow, hΘ.flow_of_eq_zero h0]
  have hup : Tendsto (fun t => Θ t (ι y)) atTop (𝓝 (ι q)) :=
    ((hι.contMDiff.continuous.tendsto q).comp hlim).congr fun t => hF.map_flow t y
  have hdown : Tendsto (fun t => Θ t (ι y)) atBot (𝓝 (ι z)) :=
    ((hι.contMDiff.continuous.tendsto z).comp hzlim).congr fun t => hF.map_flow t y
  have hlt : f (ι z) < f (ι q) := by
    have hm := hΘ.strictMono_height (show (fun r => v r) (ι y) ≠ 0 from hy0)
    exact (hm.monotone.le_of_tendsto ((hp.contMDiff_height.continuous.tendsto _).comp hdown) 0)
      |>.trans_lt ((hm zero_lt_one).trans_le
        (hm.monotone.ge_of_tendsto ((hp.contMDiff_height.continuous.tendsto _).comp hup) 1))
  obtain ⟨k, hk⟩ := hone q hq
  rcases hzero z hz with ⟨i, hi⟩ | ⟨j, hj⟩
  swap
  · rw [← hj, ← hk] at hlt
    exact lt_irrefl _ ((hfb j).trans (hlt.trans (hfa k)))
  have hik : i ≠ k := fun h' => hlt.ne (by rw [← hi, ← hk, h'])
  have hyi : (𝓡∂ 3).IsInteriorPoint (ι y) := hι.mem_interior y
  have h1 : e (ι y) ∈ unstableIn h X (e (a i)) :=
    (mem_unstableIn_iff_tendsto hc hWU hw hΘ hv hμ hμpos hW hU
      (fun x hx hx' => hZU x hx i (Or.inl hx')) (haW i) (hμ1 i) hyi).2 (hi ▸ hdown)
  exact disjoint_left.1 (hno i k hik) h1
    ((mem_stableIn_iff_tendsto hc hWU hw hΘ hv hμ hμpos hW hU
      (fun x hx hx' => hZU x hx k (Or.inr hx')) (haW k) (hμ1 k) hyi).2 (hk ▸ hup))

variable (F : SideFlow oN h s)

/-- **The levelled field.**  On a balanced copy with annuli in a region that the orbits at zeros
miss, along which the height increases, the lifted field off a closed part of the region has a
height with one level for each index and a flow with a positive speed. -/
theorem exists_levelledFlowField (hb : γ.IsBalanced) (hc : γ.IsSideCopy oN h s e)
    (hh : Canon.Chartwise.IsCompactSide h) {U : Set N} (hU : IsOpen U)
    (hZU : ∀ x ∈ U, ∀ p, x ∉ unstableIn h F.field p ∪ stableIn h F.field p)
    (hA : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, e (γ.collar i (z, t)) ∈ U ∧
      0 < deriv (fun r => F.height (e (γ.collar i (z, r)))) t) :
    ∃ (w v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f μ : M → ℝ) (Θ : ℝ → M → M)
      (a b : Fin F.size → M) (W : Set M) (α β : ℝ),
      _root_.Sutured.IsGradientLike γ w f a b ∧ α ∈ Ioo (-1 : ℝ) 0 ∧ β ∈ Ioo (0 : ℝ) 1 ∧
      (∀ i, f (a i) = α) ∧ (∀ j, f (b j) = β) ∧
      _root_.Sutured.IsHeightFlow v f Θ ∧ (∀ q, v q = μ q • w q) ∧ Continuous μ ∧
      (∀ q, |f q| < 1 → 0 < μ q) ∧ (∀ q, w q = 0 → ∀ᶠ r in 𝓝 q, μ r = 1) ∧
      IsClosed W ∧ γ.annuli ⊆ W ∧ e '' W ⊆ U ∧
      (∀ q ∉ W, (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) e q (w q)) = F.field (e q)) ∧
      (∀ i, e (a i) = F.low i) ∧ ∀ j, e (b j) = F.high j := by
  classical
  have hT := hb.tori_eq_empty
  obtain ⟨w, f, a, b, W, hgl, hint, hWc, hAW, hWU, hwW, ha, hb'⟩ :=
    exists_flowField F hc hh hU hZU hA
  obtain ⟨hws, hfs, hinj, hzero, hlz, huz, ⟨hI, hm, hp, hs0⟩, hinc, hbv⟩ := id hgl
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel M
  have hfin : {q | w q = 0}.Finite :=
    ((finite_range a).union (finite_range b)).subset fun q hq => (hzero q).1 hq
  have hz : ∀ q, w q = 0 → ∃ k ≤ 3, _root_.Sutured.HasStandardZero w q k := fun q hq => by
    rcases (hzero q).1 hq with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨1, by norm_num, (hlz i).1⟩
    · exact ⟨2, by norm_num, (huz j).1⟩
  obtain ⟨ρ, hρs, -, hρpos, hρ1, hpair, hmiff, hpiff⟩ :=
    γ.exists_isEndPair_slowed hT hι hfs hws hm hp hI hint hbv hfin hz hinc
  set v₀ : M → E3 := fun q => ρ (f q) • (show E3 from w q)
  have hμ : Continuous fun q => ρ (f q) := hρs.continuous.comp hfs.continuous
  have hμint : ∀ q, (𝓡∂ 3).IsInteriorPoint q → 0 < ρ (f q) := fun q hq =>
    (hρpos _).2 (abs_lt.2 (hint q hq))
  have hzw : ∀ y, pullField ι v₀ y = 0 → w (ι y) = 0 := fun y hy =>
    (smul_eq_zero.1 ((hι.pullField_eq_zero_iff _ y).1 hy)).resolve_left
      (hμint _ (hι.mem_interior y)).ne'
  have hk : ∀ y k, k ≤ 3 → _root_.Sutured.HasStandardZero w (ι y) k → w (ι y) = 0 →
      Canon.IsLinearZero (pullField ι v₀) y k := fun y k hk hsz h0 =>
    hsz.isLinearZero_pullField hι hk ((hρ1 _ h0).mono fun r hr => by
      simp only [v₀, hr]; exact one_smul ℝ _)
  have hsad : ∀ y, pullField ι v₀ y = 0 →
      Canon.IsLinearZero (pullField ι v₀) y 1 ∨ Canon.IsLinearZero (pullField ι v₀) y 2 :=
    fun y hy => by
      rcases (hzero _).1 (hzw y hy) with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Or.inl (hk y 1 (by norm_num) (hi ▸ (hlz i).1) (hzw y hy))
      · exact Or.inr (hk y 2 (by norm_num) (hj ▸ (huz j).1) (hzw y hy))
  have hwd : ∀ q ∉ W, (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) e q (w q)) = F.field (e q) :=
    fun q hq => by rw [hwW q hq]; exact mfderiv_liftField hc.injective_mfderiv q
  have hone : ∀ q, Canon.IsLinearZero (pullField ι v₀) q 1 → ι q ∈ range a := fun q hq => by
    have h0 := hzw q (pullField_eq_zero_of_isLinearZero hq)
    refine ((hzero _).1 h0).resolve_right fun ⟨j, hj⟩ => ?_
    exact absurd (Canon.IsLinearZero.unique hq (hk q 2 (by norm_num) (hj ▸ (huz j).1) h0))
      (by norm_num)
  have haz : ∀ i, w (a i) = 0 := fun i => (hzero _).2 (Or.inl ⟨i, rfl⟩)
  have hbz : ∀ j, w (b j) = 0 := fun j => (hzero _).2 (Or.inr ⟨j, rfl⟩)
  have hposA : ∀ i, 0 < h (e (a i)) := fun i => ha i ▸ (F.low_zero i).1
  have hposB : ∀ j, 0 < h (e (b j)) := fun j => hb' j ▸ (F.high_zero j).1
  have haW : ∀ i, a i ∉ W := fun i hi => hZU _ (hWU (mem_image_of_mem e hi)) (e (a i))
    (Or.inl (mem_unstableIn_self (hposA i) (by
      rw [ha]; exact Canon.IsLinearZero.field_eq_zero (F.low_zero i).2.1)).1)
  have hbW : ∀ j, b j ∉ W := fun j hj => hZU _ (hWU (mem_image_of_mem e hj)) (e (b j))
    (Or.inl (mem_unstableIn_self (hposB j) (by
      rw [hb']; exact Canon.IsLinearZero.field_eq_zero (F.high_zero j).2.1)).1)
  have hlow : HasLowBranches ι v₀ f := hasLowBranches_of_flow hpair hc hU hWc hWU hwd
    (fun q => rfl) hμ hμint (fun y hy => (hzero _).1 (hzw y hy)) hone
    (fun i => hρ1 _ (haz i)) haW (fun i => (hlz i).2) (fun j => (huz j).2)
    (fun x hx i => hZU x hx _) fun i k hik => by rw [ha, ha]; exact F.no_low_low i k hik
  have hhigh : HasLowBranches ι (fun q => -v₀ q) fun q => -f q := by
    refine hasLowBranches_of_flow (X := fun y => -F.field y) (w := fun q => -w q) hpair.neg hc hU
      hWc hWU (fun q hq => (map_neg (mfderiv (𝓡∂ 3) (𝓡 3) e q) (w q)).trans
        (congrArg Neg.neg (hwd q hq))) (fun q => (smul_neg (ρ (f q)) (show E3 from w q)).symm)
      hμ hμint (a := b) (b := a) (fun y hy => ?_) (fun q hq => ?_)
      (fun j => hρ1 _ (hbz j)) hbW (fun j => neg_lt_zero.2 (huz j).2)
      (fun i => neg_pos.2 (hlz i).2) (fun x hx j => ?_) fun j l hjl => ?_
    · rw [hι.pullField_neg, neg_eq_zero] at hy
      exact ((hzero _).1 (hzw y hy)).symm
    · have h0 : pullField ι v₀ q = 0 := by
        have := pullField_eq_zero_of_isLinearZero hq
        rwa [hι.pullField_neg, neg_eq_zero] at this
      rcases hsad q h0 with h1 | h1
      · have h2 := h1.neg
        rw [← show pullField ι (fun r => -v₀ r) = fun r => -pullField ι v₀ r from
          funext fun r => hι.pullField_neg v₀ r] at h2
        exact absurd (Canon.IsLinearZero.unique hq h2) (by norm_num)
      · refine ((hzero _).1 (hzw q h0)).resolve_left fun ⟨i, hi⟩ => ?_
        exact absurd (Canon.IsLinearZero.unique h1 (hk q 1 (by norm_num) (hi ▸ (hlz i).1)
          (hzw q h0))) (by norm_num)
    · rw [unstableIn_neg, stableIn_neg, union_comm]
      exact hZU x hx _
    · rw [unstableIn_neg, stableIn_neg, hb', hb']
      exact (F.no_high_high l j hjl.symm).symm
  obtain ⟨f₂, α, β, h₂, hch, hα, hβ, hfa, hfb⟩ := hpair.exists_levelled_height hsad hlow hhigh
  obtain ⟨d, w₂, a', b', hgl₂, -, -, ⟨hw₂v, hw₂b⟩, hm₂, hp₂⟩ :=
    hb.exists_isGradientLike_of_levelled hρs hρpos hws hbv hz hinc hρ1 hpair hmiff hpiff hs0 h₂
      hch hsad hα hβ hfa hfb
  have hw₂ : w₂ = w := funext fun q => by
    by_cases hq : q ∈ range ι
    · obtain ⟨y, rfl⟩ := hq
      rw [hw₂v]
      exact inv_smul_smul₀ (hμint _ (hι.mem_interior y)).ne' (show E3 from w (ι y))
    · exact hw₂b q hq
  subst hw₂
  obtain ⟨-, hf₂s, -, -, -, -, hval, hinc₂, -⟩ := hgl₂
  obtain ⟨Θ, φ, hF⟩ := h₂.exists_isPairFlow
  have hla : ∀ i, f₂ (a i) = α := fun i => by
    obtain ⟨y, hy⟩ := hι.range_eq.ge (show a i ∈ (𝓡∂ 3).interior M from (hlz i).1.1)
    rw [← hy]
    exact hfa y (hk y 1 (by norm_num) (hy.symm ▸ (hlz i).1) (hy.symm ▸ haz i))
  have hlb : ∀ j, f₂ (b j) = β := fun j => by
    obtain ⟨y, hy⟩ := hι.range_eq.ge (show b j ∈ (𝓡∂ 3).interior M from (huz j).1.1)
    rw [← hy]
    exact hfb y (hk y 2 (by norm_num) (hy.symm ▸ (huz j).1) (hy.symm ▸ hbz j))
  refine ⟨w₂, fun q => v₀ q, f₂, fun q => ρ (f q), fun t q => Θ t q, a, b, W, α, β,
    ⟨hws, hf₂s, hinj, hzero, fun i => ⟨(hlz i).1, (hla i).trans_lt hα.2⟩,
      fun j => ⟨(huz j).1, hβ.1.trans_eq (hlb j).symm⟩, hval, hinc₂, hbv⟩,
    hα, hβ, hla, hlb, isHeightFlow_of_pairFlow h₂ hF, fun q => rfl, hμ, fun q hq => ?_, hρ1,
    hWc, hAW, hWU, hwd, ha, hb'⟩
  refine (hρpos _).2 (lt_of_le_of_ne (abs_le.2 (hI q)) fun he => ?_)
  rcases (abs_eq one_pos.le).1 he with h1 | h1
  · rw [(hp₂ q).2 ((hpiff q).1 h1)] at hq; norm_num at hq
  · rw [(hm₂ q).2 ((hmiff q).1 h1)] at hq; norm_num at hq

end FarFloer.Sutured.TautFlow

end
