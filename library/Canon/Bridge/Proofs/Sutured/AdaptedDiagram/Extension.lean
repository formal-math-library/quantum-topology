/-
A gradient-like field that is given on an invariant set and near the boundary.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.MorseExtension
import Canon.Bridge.Proofs.Sutured.GradientLikeExistence

/-!
# Gradient-like fields with a given part

A height and a field are given near the boundary of a balanced sutured manifold and near a closed
invariant set which contains the zeros there: saddles of index one at one negative level and of
index two at one positive level, whose branches lie in the set.  They extend to a height with
saddles only, all at two levels, and a gradient-like field that is the given one on the set and
near the boundary.

## Main results

* `Sutured.SuturedManifold.IsBalanced.exists_isGradientLike_eqOn`: the extension.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured

open EndFlow

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- An orbit that meets a closed set near which its field is a multiple of one preserving the set
lies in the set. -/
theorem forall_mem_of_isMIntegralCurve {w₀ v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {ρ : M → ℝ}
    {K V : Set M} (hρ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ ρ) (hK : IsClosed K) (hV : IsOpen V)
    (hKV : K ⊆ V) (hv : ∀ q ∈ V, v q = ρ q • w₀ q)
    (hinv : ∀ ρ : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ ρ → ∀ (c : ℝ → M) (J : Set ℝ),
      IsOpen J → IsPreconnected J → IsMIntegralCurveOn c (fun q => ρ q • w₀ q) J →
      ∀ t ∈ J, c t ∈ K → ∀ s ∈ J, c s ∈ K)
    {c : ℝ → M} (hc : IsMIntegralCurve c v) {t : ℝ} (ht : c t ∈ K) (s : ℝ) : c s ∈ K := by
  have hcc : Continuous c := hc.continuous
  have hopen : IsOpen (c ⁻¹' K) := Metric.isOpen_iff.2 fun a ha => by
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 (hV.preimage hcc) a (hKV ha)
    refine ⟨ε, hε, fun b hb => hinv ρ hρ c _ Metric.isOpen_ball
      (convex_ball a ε).isPreconnected (fun r hr => ?_) a (Metric.mem_ball_self hε) ha b hb⟩
    have hr' := (hc r).hasMFDerivWithinAt (s := Metric.ball a ε)
    rwa [hv _ (hεV hr)] at hr'
  exact (IsClopen.eq_univ ⟨hK.preimage hcc, hopen⟩ ⟨t, ht⟩).ge (mem_univ s)

variable [CompactSpace M] [T2Space M] {P : Type} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin 3)} {f : M → ℝ} {Θ : Flow ℝ M} {φ : ℝ → P → P}

/-- An orbit into a zero that lies in a closed set with no zero below that one comes from the
bottom end. -/
theorem comesFromBottom_of_mem (h : IsEndPair ι v f) (hF : IsPairFlow ι v Θ φ) {K : Set M}
    (hK : IsClosed K) {p x : P} (hmem : ∀ t, ι (φ t x) ∈ K)
    (hlev : ∀ z, ι z ∈ K → pullField ι v z = 0 → f (ι p) ≤ f (ι z)) (hne : x ≠ p)
    (hlim : Tendsto (fun t => φ t x) atTop (𝓝 p)) : ComesFromBottom ι f φ x := by
  refine (hF.exists_tendsto_atBot h x).resolve_right ?_
  rintro ⟨z, hz, hzlim⟩
  have hx : v (ι x) ≠ 0 := fun h0 => hne <| tendsto_nhds_unique
    (tendsto_const_nhds.congr fun t =>
      (hF.flow_eq_self h ((h.isInteriorModel.pullField_eq_zero_iff v x).2 h0) t).symm) hlim
  have hc : Continuous fun y => f (ι y) :=
    h.contMDiff_height.continuous.comp h.isInteriorModel.contMDiff.continuous
  have hmono : StrictMono fun t => f (ι (φ t x)) := by
    simp only [hF.map_flow]
    exact hF.strictMono_height h hx
  have h1 := hmono.monotone.le_of_tendsto ((hc.tendsto z).comp hzlim) (-1)
  have h2 := hmono.monotone.ge_of_tendsto ((hc.tendsto p).comp hlim) 0
  have h3 := hlev z (hK.mem_of_tendsto ((h.isInteriorModel.contMDiff.continuous.tendsto z).comp
    hzlim) (Eventually.of_forall hmem)) hz
  have h4 : f (ι (φ (-1) x)) < f (ι (φ 0 x)) := hmono (by norm_num)
  linarith

namespace SuturedManifold

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

/-- A height and a field given near the boundary and an invariant closed set with saddles at two
levels extend to a gradient-like field with the saddles at two levels, which is the given field
on the set. -/
theorem IsBalanced.exists_isGradientLike_eqOn (hγ : γ.IsBalanced) {g : M → ℝ}
    {w₀ : ∀ q : M, TangentSpace (𝓡∂ 3) q} {U K : Set M} {α β : ℝ} (hα : α < 0) (hβ : 0 < β)
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g)
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w₀ q⟩ : TangentBundle (𝓡∂ 3) M))
    (hU : IsOpen U) (hUb : (𝓡∂ 3).boundary M ⊆ U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hm : ∀ q ∈ γ.rMinus, g q = -1) (hp : ∀ q ∈ γ.rPlus, g q = 1)
    (hs : ∀ i z, g (γ.suture i z) = 0)
    (hle : ∀ q, g q ∈ Icc (-1 : ℝ) 1) (hlt : ∀ q ∈ (𝓡∂ 3).interior M, g q ∈ Ioo (-1 : ℝ) 1)
    (hbv : ∀ q, γ.IsBoundaryVector q (w₀ q))
    (hd : ∀ q ∈ U, w₀ q ≠ 0 → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q ≠ 0)
    (hinc : ∀ q ∈ U, q ∉ γ.edges → w₀ q ≠ 0 →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (w₀ q)))
    (hfin : {q | q ∈ U ∧ w₀ q = 0}.Finite)
    (hzero : ∀ q ∈ U, w₀ q = 0 → q ∈ K ∧
      (HasStandardZero w₀ q 1 ∧ g q = α ∨ HasStandardZero w₀ q 2 ∧ g q = β))
    (hinv : ∀ ρ : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ ρ → ∀ (c : ℝ → M) (J : Set ℝ),
      IsOpen J → IsPreconnected J → IsMIntegralCurveOn c (fun q => ρ q • w₀ q) J →
      ∀ t ∈ J, c t ∈ K → ∀ s ∈ J, c s ∈ K)
    (hlow : ∀ p ∈ K, HasStandardZero w₀ p 1 → ∃ N ∈ 𝓝 p, ∀ c : ℝ → M,
      IsMIntegralCurveOn c w₀ (Ici 0) → (∀ t, 0 ≤ t → c t ∈ N) → c 0 ∈ K)
    (hhigh : ∀ p ∈ K, HasStandardZero w₀ p 2 → ∃ N ∈ 𝓝 p, ∀ c : ℝ → M,
      IsMIntegralCurveOn c w₀ (Iic 0) → (∀ t, t ≤ 0 → c t ∈ N) → c 0 ∈ K) :
    ∃ (d : ℕ) (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (a b : Fin d → M) (α' β' : ℝ),
      IsGradientLike γ w f a b ∧ α' ∈ Ioo (-1 : ℝ) 0 ∧ β' ∈ Ioo (0 : ℝ) 1 ∧
      (∀ i, f (a i) = α') ∧ (∀ j, f (b j) = β') ∧
      (∀ q ∈ K, w q = w₀ q) ∧
      ∀ q ∈ (𝓡∂ 3).boundary M, ∀ᶠ r in 𝓝 q, f r = g r ∧ w r = w₀ r := by
  classical
  have hT := hγ.tori_eq_empty
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel M
  have hEb : γ.edges ⊆ (𝓡∂ 3).boundary M := by
    rintro q ⟨i, z, rfl | rfl⟩ <;> exact γ.collar_subset i (mem_range_self _)
  obtain ⟨f, w, V, hVo, hVs, hVeq, hfs, hws, hfle, hfint, -, hwfin, hwlin, hwinc⟩ :=
    exists_morseExtension hι hg hw hU hUb hK hKU hEb (fun q => abs_le.2 (hle q))
      (fun q hq => abs_lt.2 (hlt q hq)) hfin
      (fun q hq => (hbv q).ne_zero hq (by simp [hT])) hd fun q hq hne he => hinc q hq he hne
  have hVb : (𝓡∂ 3).boundary M ⊆ V := subset_union_left.trans hVs
  have hKV : K ⊆ V := subset_union_right.trans hVs
  have hbd : ∀ q, q ∈ range ι ∨ q ∈ (𝓡∂ 3).boundary M := fun q => by
    rw [hι.range_eq, ← mem_union, ModelWithCorners.interior_union_boundary_eq_univ]
    trivial
  have hin : ∀ y, ι y ∉ (𝓡∂ 3).boundary M := fun y =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hι.mem_interior y)
  set W : ∀ q : M, TangentSpace (𝓡∂ 3) q := w
  have hWbv : ∀ q, γ.IsBoundaryVector q (W q) := fun q => by
    by_cases hq : q ∈ (𝓡∂ 3).boundary M
    · rw [show W q = w₀ q from (hVeq q (hVb hq)).2]
      exact hbv q
    · exact ⟨fun h => absurd (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl h.1)))) hq,
        fun h => absurd (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr h.1)))) hq,
        fun i z t _ h => absurd (h ▸ γ.collar_subset i (mem_range_self (z, t))) hq⟩
  have hWy : ∀ q, W q = 0 → ∃ y, pullField ι w y = 0 ∧ ι y = q := fun q hq => by
    rcases hbd q with ⟨y, rfl⟩ | hb
    · exact ⟨y, (hι.pullField_eq_zero_iff w y).2 hq, rfl⟩
    · exact absurd hq ((hWbv q).ne_zero hb (by simp [hT]))
  have hWfin : {q | W q = 0}.Finite := (hwfin.image ι).subset fun q hq => hWy q hq
  have hWz : ∀ q, W q = 0 → ∃ k ≤ 3, HasStandardZero W q k := fun q hq => by
    obtain ⟨y, hy, rfl⟩ := hWy q hq
    rcases hwlin y hy with ⟨hyU, hyV, hy0⟩ | ⟨i, hi⟩
    · rcases (hzero _ hyU hy0).2 with ⟨h1, -⟩ | ⟨h2, -⟩
      · exact ⟨1, by norm_num, h1.congr_on_open hVo hyV fun r hr => (hVeq r hr).2⟩
      · exact ⟨2, by norm_num, h2.congr_on_open hVo hyV fun r hr => (hVeq r hr).2⟩
    · obtain ⟨e, he, hye, -, hread⟩ := exists_linearChart hι hi (Eventually.of_forall fun r => rfl)
      exact ⟨i, hi.1, hι.mem_interior y, e, he, hye, hread⟩
  have hWinc : IncreasesAlong W f γ.edges := fun q hq hne => hwinc q hne hq
  obtain ⟨ρ, hρs, -, hρpos, hρ1, hpair, hmiff, hpiff⟩ :=
    γ.exists_isEndPair_slowed hT hι hfs hws
      (fun q hq => (hVeq q (hVb (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hq)))))).1.trans
        (hm q hq))
      (fun q hq => (hVeq q (hVb (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hq)))))).1.trans
        (hp q hq))
      (fun q => abs_le.1 (hfle q))
      (fun q hq => by
        obtain ⟨y, rfl⟩ := hι.range_eq.ge hq
        exact abs_lt.1 (hfint y))
      hWbv hWfin hWz hWinc
  set v : M → EuclideanSpace ℝ (Fin 3) := fun q => ρ (f q) • w q
  have hnear : ∀ q ∈ K, w₀ q = 0 → V ∩ {r | ρ (f r) = 1} ∈ 𝓝 q := fun q hq h0 =>
    inter_mem (hVo.mem_nhds (hKV hq)) (hρ1 q ((hVeq q (hKV hq)).2.trans h0))
  -- the zeros in the set
  have hlev : ∀ z, ι z ∈ K → pullField ι v z = 0 →
      w₀ (ι z) = 0 ∧
      (Canon.IsLinearZero (pullField ι v) z 1 ∧ HasStandardZero w₀ (ι z) 1 ∧ f (ι z) = α ∨
        Canon.IsLinearZero (pullField ι v) z 2 ∧ HasStandardZero w₀ (ι z) 2 ∧ f (ι z) = β) :=
    fun z hz h0 => by
      have hw0 : w₀ (ι z) = 0 := (hVeq _ (hKV hz)).2.symm.trans
        ((smul_eq_zero.1 ((hι.pullField_eq_zero_iff v z).1 h0)).resolve_left
          ((hρpos _).2 (hfint z)).ne')
      have hev : ∀ᶠ r in 𝓝 (ι z), v r = w₀ r := by
        filter_upwards [hnear _ hz hw0] with r hr
        show ρ (f r) • w r = w₀ r
        rw [hr.2, one_smul]
        exact (hVeq r hr.1).2
      have hfz := (hVeq _ (hKV hz)).1
      exact ⟨hw0, (hzero _ (hKU hz) hw0).2.imp
        (fun h => ⟨h.1.isLinearZero_pullField hι (by norm_num) hev, h.1, hfz.trans h.2⟩)
        fun h => ⟨h.1.isLinearZero_pullField hι (by norm_num) hev, h.1, hfz.trans h.2⟩⟩
  have hrange : ∀ z, ι z ∈ K → pullField ι v z = 0 → α ≤ f (ι z) ∧ f (ι z) ≤ β := fun z hz h0 => by
    rcases (hlev z hz h0).2 with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> constructor <;> linarith
  have hinvK : ∀ Θ φ, IsPairFlow ι v Θ φ → ∀ q s, Θ s q ∈ K → ∀ t, Θ t q ∈ K :=
    fun Θ φ hF q s hs => forall_mem_of_isMIntegralCurve (hρs.contMDiff.comp hfs) hK hVo hKV
      (fun r hr => show ρ (f r) • w r = ρ (f r) • w₀ r from
        congrArg (fun a : EuclideanSpace ℝ (Fin 3) => ρ (f r) • a) (hVeq r hr).2) hinv
      (hF.isIntegralCurve q) hs
  have hprot : IsProtected ι v f (ι ⁻¹' K) := by
    refine ⟨hK.preimage hι.contMDiff.continuous, fun Θ φ hF t y hy => ?_, fun z hz h0 => ?_,
      fun Θ φ hF p hp hp1 x hne hx => ?_, fun Θ φ hF p hp hp2 x hne hx => ?_⟩
    · show ι (φ t y) ∈ K
      rw [hF.map_flow]
      exact hinvK Θ φ hF (ι y) 0 (by rwa [Θ.map_zero_apply]) t
    · exact (hlev z hz h0).2.imp (fun h => ⟨h.1, h.2.2.trans_lt hα⟩)
        fun h => ⟨h.1, hβ.trans_eq h.2.2.symm⟩
    · obtain ⟨hp0, ⟨-, hst, hfp⟩ | ⟨h2, -⟩⟩ := hlev p hp (pullField_eq_zero_of_isLinearZero hp1)
      swap
      · exact absurd (hp1.unique h2) (by norm_num)
      obtain ⟨N, hN, hNK⟩ := hlow _ hp hst
      obtain ⟨T, hT'⟩ := eventually_atTop.1 (((hι.contMDiff.continuous.tendsto p).comp hx).eventually
        (inter_mem hN (hnear _ hp hp0)))
      have hT'' : ∀ t, 0 ≤ t → Θ (t + T) (ι x) ∈ N ∩ (V ∩ {r | ρ (f r) = 1}) := fun t ht =>
        hF.map_flow (t + T) x ▸ hT' (t + T) (by linarith)
      have h0 : Θ (0 + T) (ι x) ∈ K := hNK (fun t => Θ (t + T) (ι x))
        (fun t ht => by
          have hd := ((hF.isIntegralCurve (ι x)).comp_add T t).hasMFDerivWithinAt (s := Ici (0 : ℝ))
          have e : v (Θ (t + T) (ι x)) = w₀ (Θ (t + T) (ι x)) := by
            obtain ⟨-, hV', hρ'⟩ := hT'' t ht
            show ρ _ • w _ = _
            rw [hρ', one_smul]
            exact (hVeq _ hV').2
          simp only [comp_apply, e] at hd
          exact hd)
        fun t ht => (hT'' t ht).1
      have hall : ∀ t, ι (φ t x) ∈ K := fun t =>
        (hF.map_flow t x).symm ▸ hinvK Θ φ hF _ _ h0 t
      exact ⟨(hF.isFlowOf.map_zero x) ▸ hall 0, comesFromBottom_of_mem hpair hF hK hall
        (fun z hz h' => hfp ▸ (hrange z hz h').1) hne hx⟩
    · obtain ⟨hp0, ⟨h1, -⟩ | ⟨-, hst, hfp⟩⟩ := hlev p hp (pullField_eq_zero_of_isLinearZero hp2)
      · exact absurd (hp2.unique h1) (by norm_num)
      obtain ⟨N, hN, hNK⟩ := hhigh _ hp hst
      obtain ⟨T, hT'⟩ := eventually_atBot.1 (((hι.contMDiff.continuous.tendsto p).comp hx).eventually
        (inter_mem hN (hnear _ hp hp0)))
      have hT'' : ∀ t, t ≤ 0 → Θ (t + T) (ι x) ∈ N ∩ (V ∩ {r | ρ (f r) = 1}) := fun t ht =>
        hF.map_flow (t + T) x ▸ hT' (t + T) (by linarith)
      have h0 : Θ (0 + T) (ι x) ∈ K := hNK (fun t => Θ (t + T) (ι x))
        (fun t ht => by
          have hd := ((hF.isIntegralCurve (ι x)).comp_add T t).hasMFDerivWithinAt (s := Iic (0 : ℝ))
          have e : v (Θ (t + T) (ι x)) = w₀ (Θ (t + T) (ι x)) := by
            obtain ⟨-, hV', hρ'⟩ := hT'' t ht
            show ρ _ • w _ = _
            rw [hρ', one_smul]
            exact (hVeq _ hV').2
          simp only [comp_apply, e] at hd
          exact hd)
        fun t ht => (hT'' t ht).1
      have hall : ∀ t, ι (φ t x) ∈ K := fun t =>
        (hF.map_flow t x).symm ▸ hinvK Θ φ hF _ _ h0 t
      refine ⟨(hF.isFlowOf.map_zero x) ▸ hall 0, ?_⟩
      have hb : ComesFromBottom ι (fun q => -f q) (fun t => φ (-t)) x :=
        comesFromBottom_of_mem hpair.neg (hF.neg hpair) hK (fun t => hall (-t))
          (fun z hz h' => by
            rw [hι.pullField_neg, neg_eq_zero] at h'
            linarith [(hrange z hz h').2])
          hne (hx.comp tendsto_neg_atTop_atBot)
      simpa [ComesFromBottom, Function.comp_def] using (hb.comp tendsto_neg_atTop_atBot).neg
  -- the changes of the pair
  obtain ⟨v₁, f₁, h₁, hc₁, ⟨hv₁, -⟩, hlo, hhi, hsad⟩ := hpair.exists_no_extremum_off
    (fun z => (hγ.exists_mem_connectedComponent z).1.imp fun b hb => ⟨hb.1, (hmiff b).2 hb.2⟩)
    (fun z => (hγ.exists_mem_connectedComponent z).2.imp fun b hb => ⟨hb.1, (hpiff b).2 hb.2⟩)
    hprot
  obtain ⟨f₂, α', β', h₂, hc₂, hα', hβ', hfa, hfb⟩ := h₁.exists_levelled_height hsad hlo hhi
  obtain ⟨d, w₂, a, b, hgl, ha, hb, ⟨hw₂, hw₂b⟩, -⟩ := hγ.exists_isGradientLike_of_levelled hρs
    hρpos hws hWbv hWz hWinc hρ1 hpair hmiff hpiff
    (fun i z => (hVeq _ (hVb (γ.collar_subset i (mem_range_self (z, 0))))).1.trans (hs i z))
    h₂ (hc₁.trans hc₂) hsad hα' hβ' hfa hfb
  have hkeep : ∀ y, v₁ (ι y) = v (ι y) → w₂ (ι y) = w (ι y) := fun y e => by
    rw [hw₂, e]
    exact inv_smul_smul₀ ((hρpos _).2 (hfint y)).ne' _
  refine ⟨d, w₂, f₂, fun i => ι (a i), fun j => ι (b j), α', β', hgl, hα', hβ',
    fun i => hfa _ (ha.subset (mem_range_self i)), fun j => hfb _ (hb.subset (mem_range_self j)),
    fun q hq => ?_, fun q hq => ?_⟩
  · refine Eq.trans ?_ (hVeq q (hKV hq)).2
    rcases hbd q with ⟨y, rfl⟩ | hqb
    · exact hkeep y (by rw [← hι.mfderiv_pullField v₁ y, hv₁ hq, hι.mfderiv_pullField])
    · exact hw₂b q fun ⟨y, hy⟩ => hin y (hy ▸ hqb)
  · obtain ⟨C, hC, hCe⟩ := (hc₁.trans hc₂).exists_compact
    filter_upwards [hVo.mem_nhds (hVb hq),
      (hC.image hι.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨y, _, hy⟩ => hin y (hy ▸ hq)] with r hr hrC
    refine ⟨(hCe r hrC).2.trans (hVeq r hr).1, Eq.trans ?_ (hVeq r hr).2⟩
    by_cases hri : r ∈ range ι
    · obtain ⟨y, rfl⟩ := hri
      exact hkeep y (hCe _ hrC).1
    · exact hw₂b r hri

end SuturedManifold

end Sutured
