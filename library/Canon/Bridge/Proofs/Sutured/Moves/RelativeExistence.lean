/-
Cuts with a given set of zeros below and a standard end.
-/
import Canon.Bridge.Proofs.Sutured.Moves.RelativeLimits
import Canon.Bridge.Proofs.Sutured.Moves.StepTime

/-!
# Cuts relative to the boundary

If no orbit of a relative field runs from a zero outside a set `L` into one in `L`, some cut has
exactly the zeros in `L` below it and outside a compact set the sign of the given height.  The
step from which the time is made is the symmetric one about the level of the height near the
boundary, so there the time is the time since the crossing of that level.

## Main results

* `Sutured.Moves.IsRelField.exists_cut`: the cut.
* `Sutured.Moves.IsRelField.exists_isRelSplittingSet`: a splitting set from the field.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon Canon.IsFlowCut EndFlow

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {P : Type u} [TopologicalSpace P]
  [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v₀ v : M → EuclideanSpace ℝ (Fin 3)} {g f : M → ℝ} {φ : ℝ → P → P} {Θ : Flow ℝ M}

namespace IsRelField

variable (hB : IsBoundaryPair ι v₀ g) (hf : IsRelFunction ι g f) (hv : IsRelField ι v₀ f v)
include hB hf hv

/-- A function equal to the height outside a compact set with a regular level zero along the
field. -/
theorem exists_regular_shift :
    ∃ k : P → ℝ, IsFlowCut (pullField ι v) k ∧ ∀ᶠ y in cocompact P, k y = f (ι y) := by
  obtain ⟨hloc, hsig⟩ := locallyCompact_and_sigmaCompact (P := P) hB.isInteriorModel
  set X := pullField ι v
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) P) :=
    hv.isPseudoGradient.contMDiff_field
  have hC := hf.finite_critical hB
  set C := {y | IsCriticalPoint (𝓡 3) (f ∘ ι) y}
  obtain ⟨K, hK, hCK⟩ := exists_compact_superset hC.isCompact
  obtain ⟨b, hb1, hb0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3)
    (n := (⊤ : ℕ∞)) hC.isClosed hCK
  obtain ⟨N, hNo, hCN, hbN⟩ := mem_nhdsSet_iff_exists.1 hb1
  have hdf : Continuous fun y => differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ι) y (X y) :=
    continuous_differential_apply hX hf.isMorse.1
  have hdb : Continuous fun y => differential (𝓡 3) 𝓘(ℝ, ℝ) (b : P → ℝ) y (X y) :=
    continuous_differential_apply hX b.contMDiff
  have hcK : IsCompact (K \ N) := hK.diff hNo
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ K \ N,
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ι) y (X y) +
        ε * differential (𝓡 3) 𝓘(ℝ, ℝ) (b : P → ℝ) y (X y) :=
    hcK.eventually_forall_of_forall_eventually (P := fun ε y =>
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ι) y (X y) +
        ε * differential (𝓡 3) 𝓘(ℝ, ℝ) (b : P → ℝ) y (X y)) fun y hy => by
      refine (((hdf.comp continuous_snd).add
        (continuous_fst.mul (hdb.comp continuous_snd))).tendsto (0, y)).eventually ?_
      refine eventually_gt_nhds ?_
      show (0 : ℝ) < _ + (0 : ℝ) * _
      rw [zero_mul, add_zero]
      exact hv.isPseudoGradient.pos y fun hc => hy.2 (hCN hc)
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ C, f (ι p) + ε ≠ 0 := by
    refine (hC.eventually_all).2 fun p _ => ?_
    rcases eq_or_ne (f (ι p)) 0 with h0 | h0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [h0, zero_add]
      exact ne_of_gt hε
    · exact mem_nhdsWithin_of_mem_nhds (((continuous_const.add continuous_id).tendsto'
        (0 : ℝ) (f (ι p)) (by simp)).eventually (eventually_ne_nhds h0))
  obtain ⟨ε, hε, hεne⟩ := ((hsmall.filter_mono nhdsWithin_le_nhds).and hne).exists
  refine ⟨fun y => f (ι y) + ε * b y,
    ⟨hf.isMorse.1.add (contMDiff_const.mul b.contMDiff), fun y hy => ?_⟩, ?_⟩
  · have hd : differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => f (ι y) + ε * b y) y (X y) =
        differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ι) y (X y) +
          ε * differential (𝓡 3) 𝓘(ℝ, ℝ) (b : P → ℝ) y (X y) := by
      have h1 := (hf.isMorse.1.mdifferentiable (by simp) y).hasMFDerivAt.add
        ((b.contMDiff.mdifferentiable (by simp) y).hasMFDerivAt.const_smul ε)
      exact DFunLike.congr_fun h1.mfderiv (X y)
    rw [hd]
    by_cases hyN : y ∈ N
    · have hb : differential (𝓡 3) 𝓘(ℝ, ℝ) (b : P → ℝ) y = 0 := by
        have he : (b : P → ℝ) =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
          (eventually_of_mem (hNo.mem_nhds hyN) fun z hz => hbN hz)
        exact he.mfderiv_eq.trans mfderiv_const
      have hyC : ¬IsCriticalPoint (𝓡 3) (f ∘ ι) y := fun hc => hεne y hc (by
        rw [show b y = 1 from hbN hyN, mul_one] at hy
        exact hy)
      rw [hb]
      simpa using hv.isPseudoGradient.pos y hyC
    · by_cases hyK : y ∈ K
      · exact hε y ⟨hyK, hyN⟩
      · have hb : differential (𝓡 3) 𝓘(ℝ, ℝ) (b : P → ℝ) y = 0 := by
          have he : (b : P → ℝ) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
            eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hyK) fun z hz => hb0 z hz
          exact he.mfderiv_eq.trans mfderiv_const
        rw [hb]
        simpa using hv.isPseudoGradient.pos y fun hc => hyK (interior_subset (hCK hc))
  · exact mem_cocompact.2 ⟨K, hK, fun y hy => by simp [hb0 y hy]⟩

/-- If no orbit runs from a zero outside `L` into one in `L`, a cut has exactly the zeros in `L`
below, is constant of absolute value `1/2` near every zero, never decreases along the field, and
outside a compact set has the sign of the given height. -/
theorem exists_cut (hF : IsPairFlow ι v Θ φ) {L : Set P}
    (hno : HasNoConnection (pullField ι v) φ L) :
    ∃ h, IsFlowCut (pullField ι v) h ∧ (∀ p, pullField ι v p = 0 → (h p < 0 ↔ p ∈ L)) ∧
      (∀ x, 0 ≤ differential (𝓡 3) 𝓘(ℝ, ℝ) h x (pullField ι v x)) ∧
      (∀ p, pullField ι v p = 0 → |h p| = 1 / 2 ∧ h =ᶠ[𝓝 p] fun _ => h p) ∧
      HasStandardEnd ι g h := by
  classical
  have hι := hB.isInteriorModel
  obtain ⟨hloc, hsig⟩ := locallyCompact_and_sigmaCompact (P := P) hι
  have := Ends.t2Space (f := f) hf.contMDiff.continuous
  set X := pullField ι v
  have hφ := hF.isFlowOf
  have hfc := hf.contMDiff.continuous
  set j : P → Ends f := fun y => Ends.mk f (ι y)
  have hj : Topology.IsOpenEmbedding j := isOpenEmbedding_mk hB hf
  set ψ : ℝ → Ends f → Ends f :=
    fun t c => endFlow hfc Θ (hv.eq_self_of_abs hB hf hF) t c
  have hψ : IsLyapunovFlow ψ (Ends.height (f := f)) (restEnds ι f) := hv.isLyapunovFlow hB hf hF
  have hψm : ∀ t x, ψ t (Ends.mk f x) = Ends.mk f (Θ t x) := fun t x => rfl
  have hψj : ∀ t y, ψ t (j y) = j (φ t y) := fun t y => by
    rw [hψm, ← hF.map_flow]
  have hX0 : ∀ p, X p = 0 ↔ IsCriticalPoint (𝓡 3) (f ∘ ι) p := fun p =>
    hv.isPseudoGradient.eq_zero_iff
  -- the rest points below and above
  set K : Set (Ends f) := {c | Ends.height c = -1} ∪
    j '' ({y | IsCriticalPoint (𝓡 3) (f ∘ ι) y} ∩ L)
  set K' : Set (Ends f) := {c | Ends.height c = 1} ∪
    j '' ({y | IsCriticalPoint (𝓡 3) (f ∘ ι) y} \ L)
  have hK : K ∪ K' = restEnds ι f := by
    ext c
    simp only [K, K', restEnds, mem_union, mem_ofPred_eq, abs_eq (zero_le_one (α := ℝ))]
    constructor
    · rintro ((h | ⟨y, hy, rfl⟩) | (h | ⟨y, hy, rfl⟩))
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨y, hy.1, rfl⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨y, hy.1, rfl⟩
    · rintro ((h | h) | ⟨y, hy, rfl⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inl h)
      · by_cases hyL : y ∈ L
        · exact Or.inl (Or.inr ⟨y, ⟨hy, hyL⟩, rfl⟩)
        · exact Or.inr (Or.inr ⟨y, ⟨hy, hyL⟩, rfl⟩)
  have hK' : K' ∪ K = restEnds ι f := (union_comm _ _).trans hK
  set ψr : ℝ → Ends f → Ends f := fun t => ψ (-t)
  -- an orbit near which an inner rest point is reached is inner
  have hinner : ∀ {x : M} {t : ℝ}, Ends.mk f (Θ t x) ∈ range j → x ∈ range ι := by
    rintro x t ⟨y, hy⟩
    have e : ι y = Θ t x := Ends.eq_of_mk_eq (hf.abs_lt y).ne hy
    refine ⟨φ (-t) y, ?_⟩
    rw [hF.map_flow, e, ← Θ.map_add, neg_add_cancel, Θ.map_zero_apply]
  have hd : Disjoint (basin ψ K) (basin ψr K') := by
    rw [disjoint_left]
    rintro c ⟨p, hp, hpl⟩ ⟨q, hq, hql⟩
    by_cases hc : c ∈ restEnds ι f
    · have hpc : p = c := tendsto_nhds_unique hpl (by simp [hψ.fixed c hc])
      have hqc : q = c := tendsto_nhds_unique hql (by simp [ψr, hψ.fixed c hc])
      subst hpc
      subst hqc
      rcases hp with hp | ⟨y, hy, hyq⟩ <;> rcases hq with hq | ⟨z, hz, hzq⟩
      · have e₁ : Ends.height q = -1 := hp
        have e₂ : Ends.height q = 1 := hq
        linarith
      · rw [← hzq] at hp
        exact (hf.abs_lt z).ne (by show |f (ι z)| = 1; rw [show f (ι z) = -1 from hp]; norm_num)
      · rw [← hyq] at hq
        exact (hf.abs_lt y).ne (by show |f (ι y)| = 1; rw [show f (ι y) = 1 from hq]; norm_num)
      · exact hz.2 (hj.injective (hyq.trans hzq.symm) ▸ hy.2)
    · have h₁ := hψ.height_lt hc hpl
      have h₂ := hψ.reverse.height_lt hc hql
      obtain ⟨x, rfl⟩ := Ends.mk_surjective c
      have hx := _root_.abs_le.1 (IsRelField.abs_le hB hf x)
      rw [Ends.height_mk] at h₁ h₂
      obtain ⟨b, hb, rfl⟩ : p ∈ j '' ({y | IsCriticalPoint (𝓡 3) (f ∘ ι) y} ∩ L) :=
        hp.resolve_left fun (h : Ends.height p = -1) => h₁.not_ge (h.le.trans hx.1)
      obtain ⟨a, ha, rfl⟩ : q ∈ j '' ({y | IsCriticalPoint (𝓡 3) (f ∘ ι) y} \ L) :=
        hq.resolve_left fun (h : Ends.height q = 1) => h₂.not_ge (neg_le_neg (hx.2.trans h.ge))
      obtain ⟨t, ht⟩ := (hpl.eventually (hj.isOpen_range.mem_nhds (mem_range_self b))).exists
      obtain ⟨y, rfl⟩ := hinner (x := x) (t := t) (by rw [← hψm]; exact ht)
      have htb : Tendsto (fun t => φ t y) atTop (𝓝 b) :=
        hj.isEmbedding.tendsto_nhds_iff.2 (hpl.congr fun t => hψj t y)
      have hta : Tendsto (fun t => φ t y) atBot (𝓝 a) :=
        hj.isEmbedding.tendsto_nhds_iff.2 ((hql.comp tendsto_neg_atBot_atTop).congr fun t => by
          simp only [ψr, Function.comp_apply, neg_neg]; exact hψj t y)
      exact hno y a b ((hX0 a).2 ha.1) ((hX0 b).2 hb.1) ha.2 hb.2 hta htb
  have hrr : (fun t => ψr (-t)) = ψ := by simp [ψr]
  have hd' : Disjoint (basin ψr K') (basin (fun t => ψr (-t)) K) := hrr.symm ▸ hd.symm
  set A := basin ψ K
  set B := basin ψr K'
  have hAc : IsClosed A := hψ.isClosed_basin hK hd
  have hBc : IsClosed B := hψ.reverse.isClosed_basin hK' hd'
  have hAinv : ∀ c ∈ A, ∀ t, ψ t c ∈ A := fun c hc t => hψ.mem_basin_flow hc t
  have hBinv : ∀ c ∈ B, ∀ t, ψ t c ∈ B := fun c hc t => by
    have := hψ.reverse.mem_basin_flow hc (-t)
    simpa [ψr] using this
  have hend : ∀ x, f x = -1 → Ends.mk f x ∈ A := fun x hx =>
    hψ.subset_basin (K := K) (hK ▸ subset_union_left) (Or.inl hx)
  have hend' : ∀ x, f x = 1 → Ends.mk f x ∈ B := fun x hx =>
    hψ.reverse.subset_basin (K := K') (hK ▸ subset_union_right) (Or.inl hx)
  -- on the boundary the basins are the ends
  have hbdA : ∀ x ∈ (𝓡∂ 3).boundary M, Ends.mk f x ∈ A → f x = -1 := by
    rintro x hxb ⟨p, hp, hpl⟩
    by_contra hne
    by_cases hx1 : f x = 1
    · exact disjoint_left.1 hd ⟨p, hp, hpl⟩ (hend' x hx1)
    have hxr : x ∉ range ι := fun h => by
      rw [hι.range_eq, ← ModelWithCorners.compl_boundary] at h
      exact h hxb
    have hrest : Ends.mk f x ∉ restEnds ι f := by
      rintro (h | ⟨y, -, hy⟩)
      · exact ((abs_eq (zero_le_one (α := ℝ))).1 h).elim hx1 hne
      · exact hxr ⟨y, Ends.eq_of_mk_eq (hf.abs_lt y).ne hy⟩
    have h₁ := hψ.height_lt hrest hpl
    rcases hp with hp | ⟨b, -, rfl⟩
    · rw [Ends.height_mk, show Ends.height p = -1 from hp] at h₁
      exact (_root_.abs_le.1 (IsRelField.abs_le hB hf x)).1.not_gt h₁
    · obtain ⟨t, ht⟩ := (hpl.eventually (hj.isOpen_range.mem_nhds (mem_range_self b))).exists
      exact hxr (hinner (t := t) (by rw [← hψm]; exact ht))
  have hbdB : ∀ x ∈ (𝓡∂ 3).boundary M, Ends.mk f x ∈ B → f x = 1 := by
    rintro x hxb ⟨p, hp, hpl⟩
    by_contra hne
    by_cases hx1 : f x = -1
    · exact disjoint_left.1 hd (hend x hx1) ⟨p, hp, hpl⟩
    have hxr : x ∉ range ι := fun h => by
      rw [hι.range_eq, ← ModelWithCorners.compl_boundary] at h
      exact h hxb
    have hrest : Ends.mk f x ∉ restEnds ι f := by
      rintro (h | ⟨y, -, hy⟩)
      · exact ((abs_eq (zero_le_one (α := ℝ))).1 h).elim hne hx1
      · exact hxr ⟨y, Ends.eq_of_mk_eq (hf.abs_lt y).ne hy⟩
    have h₁ := hψ.reverse.height_lt hrest hpl
    rcases hp with hp | ⟨b, -, rfl⟩
    · rw [Ends.height_mk, show Ends.height p = 1 from hp] at h₁
      exact h₁.not_ge (neg_le_neg (_root_.abs_le.1 (IsRelField.abs_le hB hf x)).2)
    · obtain ⟨t, ht⟩ := (hpl.eventually (hj.isOpen_range.mem_nhds (mem_range_self b))).exists
      exact hxr (hinner (t := -t) (by rw [← hψm]; exact ht))
  -- the symmetric step about the level of the height near the boundary
  obtain ⟨k, hk, hkend⟩ := hv.exists_regular_shift hB hf
  obtain ⟨Kk, hKk, hKke⟩ := mem_cocompact.1 hkend
  set W : Set M := (ι '' Kk)ᶜ
  have hWo : IsOpen W := (hKk.image hι.contMDiff.continuous).isClosed.isOpen_compl
  have hWb : (𝓡∂ 3).boundary M ⊆ W := fun x hx ⟨y, _, hy⟩ => by
    have := hι.mem_interior y
    rw [hy, ← ModelWithCorners.compl_boundary] at this
    exact this hx
  have hkW : ∀ y, ι y ∈ W → k y = f (ι y) := fun y hy =>
    hKke fun hyK => hy ⟨y, hyK, rfl⟩
  have hkc := hk.contMDiff.continuous
  set c : P → ℝ := crossTime φ k
  set sg : P → ℝ :=
    fun y => if y ∈ crossed φ k then symStep (c y) else if k y < 0 then 1 else 0
  have hlow : ∀ y, k (φ 1 y) < 0 → sg y = 1 := by
    intro y hy
    by_cases hyc : y ∈ crossed φ k
    · rw [show sg y = symStep (c y) from if_pos hyc]
      refine symStep_of_le (not_lt.1 fun hlt => hy.asymm ?_)
      exact hk.pos_of_lt hφ (s := -c y) (apply_crossTime hyc).ge (show -c y < 1 from neg_lt.2 hlt)
    · rw [show sg y = _ from if_neg hyc]
      refine if_pos (not_le.1 fun hle => hy.asymm ?_)
      have := hk.pos_of_lt hφ (x := y) (s := 0) (t := 1) (by rw [hφ.map_zero]; exact hle) one_pos
      exact this
  have hhigh : ∀ y, 0 < k (φ (-1) y) → sg y = 0 := by
    intro y hy
    by_cases hyc : y ∈ crossed φ k
    · rw [show sg y = symStep (c y) from if_pos hyc]
      refine symStep_of_ge (not_lt.1 fun hlt => ?_)
      have := hk.pos_of_lt hφ (s := -1) (t := -c y) (x := y) hy.le (neg_lt_neg hlt)
      exact this.ne' (apply_crossTime hyc)
    · rw [show sg y = _ from if_neg hyc]
      refine if_neg (not_lt.2 ?_)
      have := hk.pos_of_lt hφ (x := y) (s := -1) (t := 0) hy.le (by norm_num)
      rw [hφ.map_zero] at this
      exact this.le
  have hφt : ∀ t, Continuous fun y => φ t y := fun t =>
    hφ.continuous.comp (continuous_const.prodMk continuous_id)
  have hsg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ sg := by
    intro y
    by_cases hy1 : k (φ 1 y) < 0
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      exact eventually_of_mem ((isOpen_lt (hkc.comp (hφt 1)) continuous_const).mem_nhds hy1) hlow
    by_cases hy2 : 0 < k (φ (-1) y)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      exact eventually_of_mem ((isOpen_lt continuous_const (hkc.comp (hφt (-1)))).mem_nhds hy2)
        hhigh
    have hyc : y ∈ crossed φ k := intermediate_value_univ (-1 : ℝ) 1
      (hkc.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const)))
      ⟨not_lt.1 hy2, not_lt.1 hy1⟩
    obtain ⟨hn, hs⟩ := hk.contMDiffAt_crossTime hφ hyc
    refine (contDiff_symStep.contMDiff.contMDiffAt.comp y hs).congr_of_eventuallyEq ?_
    exact eventually_of_mem hn fun z hz => if_pos hz
  have hsg01 : ∀ y, sg y ∈ Icc (0 : ℝ) 1 := fun y => by
    simp only [sg]
    split_ifs
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  -- glued with a step between the basins
  set AM : Set M := Ends.mk f ⁻¹' A
  set BM : Set M := Ends.mk f ⁻¹' B
  have hAMc : IsClosed AM := hAc.preimage Ends.continuous_mk
  have hBMc : IsClosed BM := hBc.preimage Ends.continuous_mk
  set O₁ : Set M := {x | Θ 1 x ∈ W ∧ f (Θ 1 x) < 0}
  set O₀ : Set M := {x | Θ (-1) x ∈ W ∧ 0 < f (Θ (-1) x)}
  have hΘt : ∀ t, Continuous fun x => Θ t x := fun t =>
    Θ.continuous continuous_const continuous_id
  have hO₁ : IsOpen O₁ := (hWo.preimage (hΘt 1)).inter
    (isOpen_lt (hfc.comp (hΘt 1)) continuous_const)
  have hO₀ : IsOpen O₀ := (hWo.preimage (hΘt (-1))).inter
    (isOpen_lt continuous_const (hfc.comp (hΘt (-1))))
  have hsgO₁ : ∀ y, ι y ∈ O₁ → sg y = 1 := fun y hy => hlow y (by
    have h := hy
    simp only [O₁, mem_ofPred_eq, ← hF.map_flow] at h
    rw [hkW _ h.1]; exact h.2)
  have hsgO₀ : ∀ y, ι y ∈ O₀ → sg y = 0 := fun y hy => hhigh y (by
    have h := hy
    simp only [O₀, mem_ofPred_eq, ← hF.map_flow] at h
    rw [hkW _ h.1]; exact h.2)
  have hbA : (𝓡∂ 3).boundary M ⊆ ((AM \ O₁) ∪ (BM \ O₀))ᶜ := by
    rintro x hxb (⟨hxA, hxO⟩ | ⟨hxB, hxO⟩)
    · have hx := hbdA x hxb hxA
      refine hxO ?_
      show Θ 1 x ∈ W ∧ f (Θ 1 x) < 0
      rw [hv.eq_self_of_abs hB hf hF x (by rw [hx]; norm_num)]
      exact ⟨hWb hxb, by rw [hx]; norm_num⟩
    · have hx := hbdB x hxb hxB
      refine hxO ?_
      show Θ (-1) x ∈ W ∧ 0 < f (Θ (-1) x)
      rw [hv.eq_self_of_abs hB hf hF x (by rw [hx]; norm_num)]
      exact ⟨hWb hxb, by rw [hx]; norm_num⟩
  have hbdc : IsClosed ((𝓡∂ 3).boundary M) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)
  obtain ⟨V, hVo, hbV, hVsub⟩ := normal_exists_closure_subset hbdc
    (((hAMc.sdiff hO₁).union (hBMc.sdiff hO₀)).isOpen_compl) hbA
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
    (n := (⊤ : ℕ∞)) hbdc (t := closure V) (hbV.trans (hVo.subset_interior_iff.2 subset_closure))
  obtain ⟨Z, hZo, hbZ, hZχ⟩ := mem_nhdsSet_iff_exists.1 hχ1
  obtain ⟨g', hg'0, hg'1, hg'I⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 3)
    (n := (⊤ : ℕ∞)) hBMc hAMc (Disjoint.preimage _ hd.symm)
  obtain ⟨U₀', hU₀', hBU, hU₀g⟩ := mem_nhdsSet_iff_exists.1 hg'0
  obtain ⟨U₁', hU₁', hAU, hU₁g⟩ := mem_nhdsSet_iff_exists.1 hg'1
  set g₀ : P → ℝ := fun y => (1 - χ (ι y)) * g' (ι y) + χ (ι y) * sg y
  have hg₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g₀ :=
    ((contMDiff_const.sub (χ.contMDiff.comp hι.contMDiff)).mul
      (g'.contMDiff.comp hι.contMDiff)).add ((χ.contMDiff.comp hι.contMDiff).mul hsg)
  have hg₀I : ∀ y, g₀ y ∈ Icc (0 : ℝ) 1 := fun y => by
    obtain ⟨a₁, a₂⟩ := hχI (ι y)
    exact convex_Icc (0 : ℝ) 1 (hg'I (ι y)) (hsg01 y) (sub_nonneg.2 a₂) a₁ (sub_add_cancel _ _)
  set Q₁ : Set M := U₁' ∩ (O₁ ∪ (closure V)ᶜ)
  set Q₀ : Set M := U₀' ∩ (O₀ ∪ (closure V)ᶜ)
  have hQ₁ : IsOpen Q₁ := hU₁'.inter (hO₁.union isClosed_closure.isOpen_compl)
  have hQ₀ : IsOpen Q₀ := hU₀'.inter (hO₀.union isClosed_closure.isOpen_compl)
  have hAQ : AM ⊆ Q₁ := fun x hx => ⟨hAU hx, or_iff_not_imp_right.2 fun hxV => by_contra fun hxO =>
    hVsub (not_not.1 hxV) (Or.inl ⟨hx, hxO⟩)⟩
  have hBQ : BM ⊆ Q₀ := fun x hx => ⟨hBU hx, or_iff_not_imp_right.2 fun hxV => by_contra fun hxO =>
    hVsub (not_not.1 hxV) (Or.inr ⟨hx, hxO⟩)⟩
  have hgQ₁ : ∀ y, ι y ∈ Q₁ → g₀ y = 1 := fun y hy => by
    rcases hy.2 with hO | hV
    · simp [g₀, show g' (ι y) = 1 from hU₁g hy.1, hsgO₁ y hO]
    · simp [g₀, show g' (ι y) = 1 from hU₁g hy.1, hχ0 _ hV]
  have hgQ₀ : ∀ y, ι y ∈ Q₀ → g₀ y = 0 := fun y hy => by
    rcases hy.2 with hO | hV
    · simp [g₀, show g' (ι y) = 0 from hU₀g hy.1, hsgO₀ y hO]
    · simp [g₀, show g' (ι y) = 0 from hU₀g hy.1, hχ0 _ hV]
  set U₁ : Set (Ends f) := (Ends.mk f '' Q₁ᶜ)ᶜ
  set U₀ : Set (Ends f) := (Ends.mk f '' Q₀ᶜ)ᶜ
  have hU₁ : IsOpen U₁ := (Ends.isClosedMap_mk hfc _ hQ₁.isClosed_compl).isOpen_compl
  have hU₀ : IsOpen U₀ := (Ends.isClosedMap_mk hfc _ hQ₀.isClosed_compl).isOpen_compl
  have hAU₁ : A ⊆ U₁ := by
    rintro _ ha ⟨x, hx, rfl⟩
    exact hx (hAQ ha)
  have hBU₀ : B ⊆ U₀ := by
    rintro _ ha ⟨x, hx, rfl⟩
    exact hx (hBQ ha)
  have hjQ₁ : ∀ y, j y ∈ U₁ → g₀ y = 1 := fun y hy =>
    hgQ₁ y (by_contra fun h => hy ⟨ι y, h, rfl⟩)
  have hjQ₀ : ∀ y, j y ∈ U₀ → g₀ y = 0 := fun y hy =>
    hgQ₀ y (by_contra fun h => hy ⟨ι y, h, rfl⟩)
  -- the time
  set D : Set P := j ⁻¹' (A ∪ B)ᶜ
  have hDo : IsOpen D := (hAc.union hBc).isOpen_compl.preimage hj.continuous
  have hstepE : ∀ S : Set (Ends f), IsCompact S → Disjoint S (A ∪ B) →
      ∃ R, ∀ c ∈ S, ∀ u, R ≤ u → ψ u c ∈ U₀ ∧ ψ (-u) c ∈ U₁ := by
    intro S hS hSd
    obtain ⟨R₀, hR₀⟩ := hψ.exists_time_mapsTo hK hd hS (hSd.mono_right subset_union_left) hU₀ hBU₀
    obtain ⟨R₁, hR₁⟩ := hψ.reverse.exists_time_mapsTo hK' hd' hS (hSd.mono_right subset_union_right)
      hU₁ (by rw [hrr]; exact hAU₁)
    exact ⟨max R₀ R₁, fun c hc u hu => ⟨hR₀ u ((le_max_left _ _).trans hu) c hc,
      hR₁ u ((le_max_right _ _).trans hu) c hc⟩⟩
  obtain ⟨τ, hτs, hτflow, hτval⟩ := exists_time_with_value hφ hg₀ hDo fun C hC hCD => by
    obtain ⟨R, hR⟩ := hstepE (j '' C) (hC.image hj.continuous)
      (disjoint_left.2 fun _ ⟨y, hy, e⟩ h => hCD hy (e ▸ h))
    refine ⟨R, fun y hy u hu => ?_⟩
    obtain ⟨r₀, r₁⟩ := hR (j y) ⟨y, hy, rfl⟩ u hu
    exact ⟨hjQ₀ _ (hψj u y ▸ r₀), hjQ₁ _ (hψj (-u) y ▸ r₁)⟩
  have hgc : ∀ y, Continuous fun u => g₀ (φ u y) := fun y =>
    hg₀.continuous.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  have hstep1 : ∀ y ∈ D, ∃ R, 1 ≤ R ∧ ∀ u, R ≤ u → g₀ (φ u y) = 0 ∧ g₀ (φ (-u) y) = 1 := by
    intro y hy
    obtain ⟨R, hR⟩ := hstepE {j y} isCompact_singleton (disjoint_singleton_left.2 hy)
    exact ⟨max R 1, le_max_right _ _, fun u hu =>
      ⟨hjQ₀ _ (hψj u y ▸ (hR _ rfl u ((le_max_left _ _).trans hu)).1),
        hjQ₁ _ (hψj (-u) y ▸ (hR _ rfl u ((le_max_left _ _).trans hu)).2)⟩⟩
  -- near the basins the time is beyond one
  have hnearA : ∀ c₀ ∈ A, ∀ᶠ c in 𝓝 c₀, ∀ y ∈ D, j y = c → τ y ≤ -1 := by
    intro c₀ hc₀
    have hS : IsCompact U₁ᶜ := hU₁.isClosed_compl.isCompact
    have hSA : Disjoint U₁ᶜ A := disjoint_left.2 fun c hc hA => hc (hAU₁ hA)
    have h1 := hψ.disjoint_closure_orbit hK hd hS hSA
    have h2 : ∀ᶠ c in 𝓝 c₀, ∀ u ∈ Icc (0 : ℝ) 1, ψ u c ∈ U₁ :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun u _ =>
        ((hψ.continuous.comp continuous_swap).tendsto (c₀, u)).eventually
          (hU₁.mem_nhds (hAU₁ (hAinv c₀ hc₀ u)))
    filter_upwards [h2, isClosed_closure.isOpen_compl.mem_nhds fun h =>
      disjoint_left.1 h1 h hc₀] with c hc hcback y hyD hjy
    subst hjy
    obtain ⟨R, hR1, hR⟩ := hstep1 y hyD
    have hone : ∀ u ≤ 1, g₀ (φ u y) = 1 := by
      intro u hu
      refine hjQ₁ _ (hψj u y ▸ ?_)
      rcases le_or_gt 0 u with h0 | h0
      · exact hc u ⟨h0, hu⟩
      · by_contra hmem
        refine hcback (subset_closure ⟨-u, neg_nonneg.2 h0.le, _, hmem, ?_⟩)
        rw [← hψ.map_add, neg_add_cancel, hψ.map_zero]
    rw [hτval y R hR, ← intervalIntegral.integral_add_adjacent_intervals
      ((hgc y).intervalIntegrable _ 1) ((hgc y).intervalIntegrable 1 _),
      intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun u hu =>
        hone u (by rw [uIcc_of_le (neg_le.2 (le_trans (by norm_num) hR1))] at hu; exact hu.2),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hR1
      (f := fun u => g₀ (φ u y)) fun u _ => (hg₀I _).1
    linarith
  have hnearB : ∀ c₀ ∈ B, ∀ᶠ c in 𝓝 c₀, ∀ y ∈ D, j y = c → 1 ≤ τ y := by
    intro c₀ hc₀
    have hS : IsCompact U₀ᶜ := hU₀.isClosed_compl.isCompact
    have hSB : Disjoint U₀ᶜ B := disjoint_left.2 fun c hc hB => hc (hBU₀ hB)
    have h1 := hψ.reverse.disjoint_closure_orbit hK' hd' hS hSB
    have h2 : ∀ᶠ c in 𝓝 c₀, ∀ u ∈ Icc (-1 : ℝ) 0, ψ u c ∈ U₀ :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun u _ =>
        ((hψ.continuous.comp continuous_swap).tendsto (c₀, u)).eventually
          (hU₀.mem_nhds (hBU₀ (hBinv c₀ hc₀ u)))
    filter_upwards [h2, isClosed_closure.isOpen_compl.mem_nhds fun h =>
      disjoint_left.1 h1 h hc₀] with c hc hcfwd y hyD hjy
    subst hjy
    obtain ⟨R, hR1, hR⟩ := hstep1 y hyD
    have hzero : ∀ u, -1 ≤ u → g₀ (φ u y) = 0 := by
      intro u hu
      refine hjQ₀ _ (hψj u y ▸ ?_)
      rcases le_or_gt u 0 with h0 | h0
      · exact hc u ⟨hu, h0⟩
      · by_contra hmem
        refine hcfwd (subset_closure ⟨u, h0.le, _, hmem, ?_⟩)
        show ψ (-u) (ψ u (j y)) = j y
        rw [← hψ.map_add, neg_add_cancel, hψ.map_zero]
    rw [hτval y R hR, ← intervalIntegral.integral_add_adjacent_intervals
      ((hgc y).intervalIntegrable _ (-1)) ((hgc y).intervalIntegrable (-1) _),
      intervalIntegral.integral_congr (a := -1) (g := fun _ => (0 : ℝ)) fun u hu =>
        hzero u (by rw [uIcc_of_le (le_trans (by norm_num) hR1)] at hu; exact hu.1),
      intervalIntegral.integral_zero, add_zero]
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (show -R ≤ -1 from neg_le_neg hR1) ((hgc y).intervalIntegrable _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) fun u _ => (hg₀I _).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    linarith
  -- the cut
  let h : P → ℝ :=
    fun y => if j y ∈ A then -(1 / 2) else if j y ∈ B then 1 / 2 else levelProfile (τ y)
  have hhD : ∀ y ∈ D, h y = levelProfile (τ y) := fun y hy => by
    simp only [D, mem_preimage, mem_compl_iff, mem_union, not_or] at hy
    simp [h, hy.1, hy.2]
  have hhA : ∀ y, j y ∈ A → h y = -(1 / 2) := fun y hy => by simp [h, hy]
  have hhB : ∀ y, j y ∈ B → h y = 1 / 2 := fun y hy => by
    simp [h, hy, disjoint_right.1 hd hy]
  have hconstA : ∀ c₀ ∈ A, ∀ᶠ c in 𝓝 c₀, ∀ y, j y = c → h y = -(1 / 2) := by
    intro c₀ hc₀
    filter_upwards [hnearA c₀ hc₀, hBc.isOpen_compl.mem_nhds (disjoint_left.1 hd hc₀)]
      with c hc hcB y hjy
    by_cases hA : j y ∈ A
    · exact hhA y hA
    · have hyD : y ∈ D := fun hh => hh.elim hA (hjy ▸ hcB)
      rw [hhD y hyD, levelProfile_of_le (hc y hyD hjy)]
  have hconstB : ∀ c₀ ∈ B, ∀ᶠ c in 𝓝 c₀, ∀ y, j y = c → h y = 1 / 2 := by
    intro c₀ hc₀
    filter_upwards [hnearB c₀ hc₀, hAc.isOpen_compl.mem_nhds (disjoint_right.1 hd hc₀)]
      with c hc hcA y hjy
    by_cases hBy : j y ∈ B
    · exact hhB y hBy
    · have hyD : y ∈ D := fun hh => hh.elim (hjy ▸ hcA) hBy
      rw [hhD y hyD, levelProfile_of_ge (hc y hyD hjy)]
  have hcA : ∀ y, j y ∈ A → h =ᶠ[𝓝 y] fun _ => h y := fun y hy => by
    filter_upwards [(hj.continuous.tendsto y).eventually (hconstA _ hy)] with z hz
    rw [hhA y hy, hz z rfl]
  have hcB : ∀ y, j y ∈ B → h =ᶠ[𝓝 y] fun _ => h y := fun y hy => by
    filter_upwards [(hj.continuous.tendsto y).eventually (hconstB _ hy)] with z hz
    rw [hhB y hy, hz z rfl]
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := by
    intro x
    by_cases hxA : j x ∈ A
    · exact contMDiffAt_const.congr_of_eventuallyEq (hcA x hxA)
    by_cases hxB : j x ∈ B
    · exact contMDiffAt_const.congr_of_eventuallyEq (hcB x hxB)
    · have hx : x ∈ D := fun h => h.elim hxA hxB
      exact (contDiff_levelProfile.contMDiff.contMDiffAt.comp x
        (hτs.contMDiffAt (hDo.mem_nhds hx))).congr_of_eventuallyEq
        (eventually_of_mem (hDo.mem_nhds hx) hhD)
  have hDm : ∀ x ∈ D, ∀ t, φ t x ∈ D := by
    intro x hx t ht
    rcases ht with ht | ht
    · exact hx (Or.inl (by simpa [hψj, hφ.neg_apply] using hAinv _ ht (-t)))
    · exact hx (Or.inr (by simpa [hψj, hφ.neg_apply] using hBinv _ ht (-t)))
  have hd1 : ∀ x ∈ D, HasDerivAt (fun s => levelProfile (τ x + s))
      (differential (𝓡 3) 𝓘(ℝ, ℝ) h x (X x)) 0 := fun x hx => by
    have h1 := hφ.hasDerivAt_comp (hsm.mdifferentiable (by simp)) x 0
    rw [show (fun s => h (φ s x)) = fun s => levelProfile (τ x + s) from funext fun s => by
      rw [hhD _ (hDm x hx s), hτflow x hx], hφ.map_zero] at h1
    exact h1
  refine ⟨h, ⟨hsm, fun x hx => ?_⟩, fun p hp => ?_, fun x => ?_, fun p hp => ?_, ?_⟩
  · have hxD : x ∈ D := fun h' => by
      rcases h' with h' | h'
      · rw [hhA x h'] at hx; norm_num at hx
      · rw [hhB x h'] at hx; norm_num at hx
    rw [hhD x hxD] at hx
    have := hd1 x hxD
    rw [eq_zero_of_levelProfile hx] at this
    simp only [zero_add] at this
    rw [this.unique hasDerivAt_levelProfile]
    exact one_pos
  · have hc := (hX0 p).1 hp
    by_cases hpL : p ∈ L
    · simp [hhA p (hψ.subset_basin (K := K) (hK ▸ subset_union_left)
        (Or.inr ⟨p, ⟨hc, hpL⟩, rfl⟩)), hpL]
    · simp [hhB p (hψ.reverse.subset_basin (K := K') (hK ▸ subset_union_right)
        (Or.inr ⟨p, ⟨hc, hpL⟩, rfl⟩)), hpL]
  · by_cases hxD : x ∈ D
    · rw [← (hd1 x hxD).deriv]
      exact Monotone.deriv_nonneg fun s t hst => monotone_levelProfile (add_le_add le_rfl hst)
    · have he : h =ᶠ[𝓝 x] fun _ => h x := (not_not.1 hxD).elim (hcA x) (hcB x)
      have h0 : differential (𝓡 3) 𝓘(ℝ, ℝ) h x = 0 := he.mfderiv_eq.trans mfderiv_const
      rw [h0]
      exact le_rfl
  · have hc := (hX0 p).1 hp
    by_cases hpL : p ∈ L
    · have hA' : j p ∈ A := hψ.subset_basin (K := K) (hK ▸ subset_union_left)
        (Or.inr ⟨p, ⟨hc, hpL⟩, rfl⟩)
      exact ⟨by rw [hhA p hA']; norm_num, hcA p hA'⟩
    · have hB' : j p ∈ B := hψ.reverse.subset_basin (K := K') (hK ▸ subset_union_right)
        (Or.inr ⟨p, ⟨hc, hpL⟩, rfl⟩)
      exact ⟨by rw [hhB p hB']; norm_num, hcB p hB'⟩
  -- the sign near the boundary
  have hfg : ∀ᶠ y in cocompact P, f (ι y) = g (ι y) :=
    eventually_cocompact_of_boundary hι hf.eventuallyEq
  suffices hM : ∀ᶠ x in 𝓝ˢ ((𝓡∂ 3).boundary M), ∀ y, ι y = x →
      (h y < 0 ↔ f x < 0) ∧ (h y = 0 ↔ f x = 0) by
    filter_upwards [hfg, eventually_cocompact_of_boundary hι hM] with y hy hy'
    rw [← hy]
    exact hy' y rfl
  refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
  by_cases hm : f q = -1
  · filter_upwards [(Ends.continuous_mk.tendsto q).eventually (hconstA _ (hend q hm)),
      (hfc.tendsto q).eventually (eventually_lt_nhds (show f q < 0 from hm.trans_lt (by norm_num)))]
          with x hx hxf
    rintro y rfl
    rw [hx y rfl]
    exact ⟨iff_of_true (by norm_num) hxf, iff_of_false (by norm_num) hxf.ne⟩
  by_cases hp : f q = 1
  · filter_upwards [(Ends.continuous_mk.tendsto q).eventually (hconstB _ (hend' q hp)),
      (hfc.tendsto q).eventually (eventually_gt_nhds (show 0 < f q from zero_lt_one.trans_eq
          hp.symm))] with x hx hxf
    rintro y rfl
    rw [hx y rfl]
    exact ⟨iff_of_false (by norm_num) hxf.asymm, iff_of_false (by norm_num) hxf.ne'⟩
  -- a point between the ends
  set c₀ : Ends f := Ends.mk f q
  have hq₀ : c₀ ∉ A ∪ B := fun hh => hh.elim (fun h' => hm (hbdA q hq h'))
    fun h' => hp (hbdB q hq h')
  obtain ⟨S, hSn, hSd, hSc⟩ := local_compact_nhds ((hAc.union hBc).isOpen_compl.mem_nhds hq₀)
  obtain ⟨R₀, hR₀⟩ := hstepE S hSc (subset_compl_iff_disjoint_right.1 hSd)
  have hqr : q ∉ range ι := fun h' => by
    rw [hι.range_eq, ← ModelWithCorners.compl_boundary] at h'
    exact h' hq
  have hlimit : ∀ p ∈ restEnds ι f, ∀ σ : ℝ → ℝ,
      Tendsto (fun t => Ends.mk f (Θ (σ t) q)) atTop (𝓝 p) → |Ends.height p| = 1 := by
    rintro p (hp' | ⟨y, -, rfl⟩) σ hlim
    · exact hp'
    · obtain ⟨t, ht⟩ := (hlim.eventually (hj.isOpen_range.mem_nhds (mem_range_self y))).exists
      exact absurd (hinner ht) hqr
  have hrest : c₀ ∉ restEnds ι f := by
    rintro (h' | ⟨y, -, hy⟩)
    · exact ((abs_eq (zero_le_one (α := ℝ))).1 h').elim hp hm
    · exact hqr ⟨y, Ends.eq_of_mk_eq (hf.abs_lt y).ne hy⟩
  obtain ⟨p, hpC, hpl⟩ := hψ.exists_tendsto c₀
  obtain ⟨p', hpC', hpl'⟩ := hψ.reverse.exists_tendsto c₀
  have hp1 : Ends.height p = 1 := by
    have h1 := hψ.height_lt hrest hpl
    rcases (abs_eq (zero_le_one (α := ℝ))).1 (hlimit p hpC (fun t => t) hpl) with e | e
    · exact e
    · rw [Ends.height_mk] at h1
      linarith [(_root_.abs_le.1 (IsRelField.abs_le hB hf q)).1]
  have hp1' : Ends.height p' = -1 := by
    have h1 := hψ.reverse.height_lt hrest hpl'
    rcases (abs_eq (zero_le_one (α := ℝ))).1 (hlimit p' hpC' (fun t => -t) hpl') with e | e
    · rw [Ends.height_mk] at h1
      linarith [(_root_.abs_le.1 (IsRelField.abs_le hB hf q)).2]
    · exact e
  have ht1 : ∀ᶠ t in atTop, 0 < f (Θ t q) :=
    ((hψ.continuous_height.tendsto p).comp hpl).eventually
      (eventually_gt_nhds (by rw [hp1]; exact one_pos))
  have ht2 : ∀ᶠ t in atTop, f (Θ (-t) q) < 0 :=
    ((hψ.continuous_height.tendsto p').comp hpl').eventually
      (eventually_lt_nhds (by rw [hp1']; norm_num))
  obtain ⟨R', hR'0, hR'1, hR'2⟩ :=
    ((eventually_ge_atTop (max R₀ 0)).and (ht1.and ht2)).exists
  set R := R' + 1 with hRdef
  have hseg : ∀ᶠ x in 𝓝 q, ∀ u ∈ Icc (-R) R, Θ u x ∈ Z ∩ W := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
    have hc : Continuous fun z : M × ℝ => Θ z.2 z.1 := Θ.continuous continuous_snd continuous_fst
    refine (hc.tendsto (q, u)).eventually ((hZo.inter hWo).mem_nhds ?_)
    have hub : Θ u q ∈ (𝓡∂ 3).boundary M := by
      by_contra hnb
      obtain ⟨y, hy⟩ := hι.range_eq.ge (show Θ u q ∈ (𝓡∂ 3).interior M by
        rw [← ModelWithCorners.compl_boundary]; exact hnb)
      refine hqr ⟨φ (-u) y, ?_⟩
      rw [hF.map_flow, hy, ← Θ.map_add, neg_add_cancel, Θ.map_zero_apply]
    exact ⟨hbZ hub, hWb hub⟩
  filter_upwards [hseg, (Ends.continuous_mk.tendsto q).eventually hSn,
    ((hfc.comp (hΘt R')).tendsto q).eventually (eventually_gt_nhds hR'1),
    ((hfc.comp (hΘt (-R'))).tendsto q).eventually (eventually_lt_nhds hR'2)] with x hx hxS hx1 hx2
  rintro y rfl
  have hyD : y ∈ D := hSd hxS
  have hk0 : k y = f (ι y) := hkW y (by
    have := (hx 0 ⟨by linarith [le_of_max_le_right hR'0], add_nonneg (le_of_max_le_right hR'0)
        zero_le_one⟩).2
    rwa [Θ.map_zero_apply] at this)
  have hkR : ∀ u ∈ Icc (-R) R, k (φ u y) = f (Θ u (ι y)) := fun u hu => by
    rw [hkW _ (by rw [hF.map_flow]; exact (hx u hu).2), hF.map_flow]
  have hR'pos : 0 ≤ R' := le_of_max_le_right hR'0
  obtain ⟨t₁, ht₁, hkt₁⟩ := intermediate_value_Icc (neg_le_self hR'pos : -R' ≤ R')
    (show ContinuousOn (fun u => k (φ u y)) (Icc (-R') R') from
      (hkc.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn)
    (show (0 : ℝ) ∈ Icc (k (φ (-R') y)) (k (φ R' y)) from
      ⟨by rw [hkR _ ⟨by linarith, le_add_of_le_of_nonneg (neg_le_self hR'pos) zero_le_one⟩]; exact
          hx2.le,
        by rw [hkR _ ⟨by linarith, le_add_of_nonneg_right zero_le_one⟩]; exact hx1.le⟩)
  replace hkt₁ : k (φ t₁ y) = 0 := hkt₁
  have hcy : ∀ u, c (φ u y) = u - t₁ := fun u => hk.crossTime_eq hφ (by
    rw [← hφ.map_add, show -(u - t₁) + u = t₁ from eq_sub_iff_add_eq.1 (neg_sub _ _)]
    exact hkt₁)
  have hval : ∀ u ∈ Icc (-R) R, g₀ (φ u y) = symStep (u - t₁) := fun u hu => by
    have hmem : φ u y ∈ crossed φ k := ⟨t₁ - u, by rw [← hφ.map_add, sub_add_cancel]; exact hkt₁⟩
    have hχu : χ (ι (φ u y)) = 1 := hZχ (by rw [hF.map_flow]; exact (hx u hu).1)
    simp only [g₀, hχu]
    simp [show sg (φ u y) = symStep (c (φ u y)) from if_pos hmem, hcy u]
  have hτy : τ y = -t₁ := by
    have hstep : ∀ u, R ≤ u → g₀ (φ u y) = 0 ∧ g₀ (φ (-u) y) = 1 := fun u hu => by
      obtain ⟨r₀, r₁⟩ := hR₀ _ hxS u
          ((le_add_of_le_of_nonneg (le_of_max_le_left hR'0) zero_le_one).trans hu)
      exact ⟨hjQ₀ _ (hψj u y ▸ r₀), hjQ₁ _ (hψj (-u) y ▸ r₁)⟩
    rw [hτval y R hstep, intervalIntegral.integral_congr (g := fun u => symStep (u - t₁))
      fun u hu => hval u (by rwa [uIcc_of_le (neg_le_self (add_nonneg hR'pos zero_le_one))] at hu),
      integral_symStep (by linarith [ht₁.1]) (add_le_add ht₁.2 (by norm_num))]
    exact sub_add_cancel_left _ _
  have hky : ∀ s, t₁ < s → 0 < k (φ s y) := fun s hs => hk.pos_of_lt hφ (Eq.ge hkt₁) hs
  rw [hhD y hyD, hτy, levelProfile_neg_iff, ← hk0]
  refine ⟨⟨fun hlt => ?_, fun hlt => ?_⟩, ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · by_contra hle
    have := hk.pos_of_lt hφ (x := y) (s := 0) (t := t₁) (by rw [hφ.map_zero]; exact not_lt.1 hle)
      (sub_neg.1 (sub_lt_iff_lt_add.2 (neg_lt_iff_pos_add.1 hlt)))
    exact this.ne' hkt₁
  · by_contra hle
    rcases (show t₁ ≤ 0 by linarith).eq_or_lt with e | e
    · rw [e, hφ.map_zero] at hkt₁; exact hlt.ne hkt₁
    · have := hky 0 e
      rw [hφ.map_zero] at this
      exact hlt.asymm this
  · have e : t₁ = 0 := by linarith [eq_zero_of_levelProfile h0]
    rwa [e, hφ.map_zero] at hkt₁
  · have e : t₁ = 0 := hk.eq_of_zero hφ hkt₁ (by rwa [hφ.map_zero])
    rw [e, neg_zero, levelProfile_zero]

/-- A field without connections into the critical points of index at most one gives a splitting
set. -/
theorem exists_isRelSplittingSet (hF : IsPairFlow ι v Θ φ)
    (hno : HasNoConnection (pullField ι v) φ {p | IsLowCritical (f ∘ ι) p}) :
    ∃ U, IsRelSplittingSet ι v₀ g f U := by
  obtain ⟨h, hh, hz, -, -, hend⟩ := hv.exists_cut hB hf hF hno
  exact ⟨_, v, h, hv, ⟨hv.isPseudoGradient, hh,
    fun p hp => hz p (hv.isPseudoGradient.eq_zero p hp)⟩, hend, rfl⟩

end IsRelField

end Sutured.Moves
