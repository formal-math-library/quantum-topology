/-
A fold surface that crosses the line of cusps on which it ends.
-/
import Canon.Lemmas.ComplementaryLemmas.GenericMap.CuspPlane
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A fold surface that crosses the line of cusps on which it ends

In the graphic `ComplementaryLemmas.CuspPlane.graphic` a fold plane crosses a line of cusps, and also the
two fold surfaces that end there.  One of them has the index of the plane.  Here it is joined with
the plane to a single connected fold surface, which crosses the line of cusps on which it ends.

* `ComplementaryLemmas.CuspPlane.joinedGraphic`: the graphic with this surface.
* `ComplementaryLemmas.CuspPlane.exists_crosses_own_end`: such a surface may occur in a graphic.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CuspPlane

open GenericMap

/-- Near a point where two graphs over the slab cross in lines of different slopes, a smooth graph
that lies in their union is one of them. -/
theorem eventually_eq_or_eventually_eq {g f₀ f₁ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    {g' f₀' f₁' : ℝ × ℝ →L[ℝ] ℝ} (hg : HasStrictFDerivAt g g' z) (h₀ : HasStrictFDerivAt f₀ f₀' z)
    (h₁ : HasStrictFDerivAt f₁ f₁' z) (hgc : ∀ᶠ u in 𝓝 z, ContinuousAt g u) (hc₀ : Continuous f₀)
    (hc₁ : Continuous f₁) (hne : f₀' (1, 0) ≠ f₁' (1, 0))
    (h : ∀ᶠ u in 𝓝 z, u.2 ∈ Icc (0 : ℝ) 1 → g u = f₀ u ∨ g u = f₁ u) :
    (∀ᶠ u in 𝓝 z, u.2 ∈ Icc (0 : ℝ) 1 → g u = f₀ u) ∨
      ∀ᶠ u in 𝓝 z, u.2 ∈ Icc (0 : ℝ) 1 → g u = f₁ u := by
  -- if the slope of `g` is not that of `f₁`, then `g` meets `f₁` in isolated points of each line
  have key {f₀ f₁ : ℝ × ℝ → ℝ} {f₁' : ℝ × ℝ →L[ℝ] ℝ} (h₁ : HasStrictFDerivAt f₁ f₁' z)
      (hc₀ : Continuous f₀) (hne : g' (1, 0) ≠ f₁' (1, 0))
      (h : ∀ᶠ u in 𝓝 z, u.2 ∈ Icc (0 : ℝ) 1 → g u = f₀ u ∨ g u = f₁ u) :
      ∀ᶠ u in 𝓝 z, u.2 ∈ Icc (0 : ℝ) 1 → g u = f₀ u := by
    have hd : 0 < ‖(g' - f₁') (1, 0)‖₊ := nnnorm_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨s, hs, ha⟩ := HasStrictFDerivAt.approximates_deriv_on_nhds (hg.sub h₁)
      (Or.inr (half_pos hd))
    filter_upwards [eventually_mem_nhds_iff.2 hs, hgc, h.eventually_nhds] with u hu hgu hu' hu2
    by_contra hn
    have hl : Tendsto (fun r : ℝ => (u.1 + r, u.2)) (𝓝[≠] 0) (𝓝 u) :=
      (((continuous_const.add continuous_id).prodMk continuous_const).tendsto' _ _
        (by simp)).mono_left nhdsWithin_le_nhds
    have hn' : ∀ᶠ v in 𝓝 u, g v - f₀ v ≠ 0 :=
      (hgu.sub hc₀.continuousAt).eventually_ne (sub_ne_zero.2 hn)
    obtain ⟨r, ⟨hr0, hrs, hr, hrn⟩⟩ := (eventually_mem_nhdsWithin.and
      ((hl.eventually hu).and ((hl.eventually hu').and (hl.eventually hn')))).exists
    have e₀ : g u = f₁ u := (hu'.self_of_nhds hu2).resolve_left hn
    have e₁ : g (u.1 + r, u.2) = f₁ (u.1 + r, u.2) := (hr hu2).resolve_left (sub_ne_zero.1 hrn)
    have hle := ha _ hrs _ (mem_of_mem_nhds hu)
    have er : (u.1 + r, u.2) - u = r • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [er, map_smul, norm_smul, Pi.sub_apply, Pi.sub_apply, e₀, e₁, sub_self, sub_self, sub_self,
      zero_sub, norm_neg, norm_smul, show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp, mul_one, mul_comm,
      NNReal.coe_div, coe_nnnorm, NNReal.coe_ofNat] at hle
    have hd' : 0 < ‖(g' - f₁') (1, 0)‖ := hd
    linarith [le_of_mul_le_mul_right hle (norm_pos_iff.2 hr0)]
  by_cases hg1 : g' (1, 0) = f₁' (1, 0)
  · exact Or.inr (key h₀ hc₁ (fun e => hne (e.symm.trans hg1)) (h.mono fun u hu h2 => (hu h2).symm))
  · exact Or.inl (key h₁ hc₀ hg1 h)

theorem sqrt_pow_three (x : ℝ) : √x ^ 3 = x ^ (3 / 2 : ℝ) := by
  rcases le_or_gt 0 x with h | h
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h]
    norm_num
  · rw [Real.sqrt_eq_zero_of_nonpos h.le, Real.rpow_def_of_neg h,
      show (3 / 2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two]
    simp

/-- The functions whose graphs are the fold surfaces are continuously differentiable everywhere,
also beyond the cusps. -/
theorem hasStrictFDerivAt_height (s : Option ℤˣ) (u : ℝ × ℝ) :
    HasStrictFDerivAt (fun u : ℝ × ℝ => height u.2 s u.1) (diff s u.1) u := by
  cases s with
  | none =>
    simp only [height, diff, slope, speed, one_smul]
    exact hasStrictFDerivAt_fst.add (hasStrictFDerivAt_snd.sub_const _)
  | some ε =>
    have hc : ContDiff ℝ 1 fun x : ℝ => -((ε : ℤ) : ℝ) * (2 * (-x / 3) ^ (3 / 2 : ℝ)) :=
      contDiff_const.mul (contDiff_const.mul ((Real.contDiff_rpow_const_of_le (n := 1)
        (by norm_num)).comp (contDiff_id.neg.div_const 3)))
    have hd : HasDerivAt (fun x : ℝ => -((ε : ℤ) : ℝ) * (2 * (-x / 3) ^ (3 / 2 : ℝ)))
        (slope (some ε) u.1) u.1 := by
      have h := (((Real.hasDerivAt_rpow_const (x := -u.1 / 3) (p := 3 / 2)
        (Or.inr (by norm_num))).comp u.1 ((hasDerivAt_id u.1).neg.div_const 3)).const_mul
          2).const_mul (-((ε : ℤ) : ℝ))
      refine h.congr_deriv ?_
      rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, slope]
      ring
    have h := (hc.contDiffAt.hasStrictFDerivAt' hd.hasFDerivAt one_ne_zero).comp u
      (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    · ext <;> simp [diff, speed]
    · exact congrArg (fun r => -((ε : ℤ) : ℝ) * (2 * r)) (sqrt_pow_three _).symm

/-- The fold surfaces of index `ε` together.  For `ε = 1` they are the plane and one of the two
surfaces that end at the cusps. -/
def joined (ε : ℤˣ) : Set (Fin 3 → ℝ) := ⋃ (s) (_ : index s = ε), sheet s

theorem mem_joined_iff {ε : ℤˣ} {y : Fin 3 → ℝ} :
    y ∈ joined ε ↔ (ε = 1 ∧ y ∈ sheet none) ∨ y ∈ sheet (some ε) := by
  rw [joined, mem_iUnion₂]
  constructor
  · rintro ⟨_ | ε', h, hy⟩
    · exact Or.inl ⟨h.symm, hy⟩
    · exact Or.inr ((show ε' = ε from h) ▸ hy)
  · rintro (⟨rfl, hy⟩ | hy)
    exacts [⟨none, rfl, hy⟩, ⟨some ε, rfl, hy⟩]

theorem iUnion_joined : ⋃ ε, joined ε = ⋃ s, sheet s := by
  ext y
  simp only [joined, mem_iUnion]
  exact ⟨fun ⟨_, s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨_, s, rfl, h⟩⟩

theorem slope_lt_one (ε : ℤˣ) {u : ℝ} (hu : -(1 / 2) < u) : slope (some ε) u < 1 := by
  have h : √(-u / 3) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [slope] using h
  · have h0 := Real.sqrt_nonneg (-u / 3)
    rw [slope]
    push_cast
    linarith

theorem height_of_nonneg (ε : ℤˣ) {t u : ℝ} (hu : 0 ≤ u) : height t (some ε) u = 0 := by
  rw [height, Real.sqrt_eq_zero_of_nonpos (by linarith)]
  ring

/-- A smooth branch of the joined surface is a branch of the plane or of the other surface. -/
theorem isLocalBranchAt_of_joined {p : Fin 3 → ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsLocalBranchAt joined p g) : IsLocalBranchAt sheet p g := by
  obtain ⟨hg, hp0, ε, hp, U, hU, hb⟩ := h
  obtain ⟨s₀, hs₀, hps₀⟩ := mem_iUnion₂.1 hp
  have hp1 : -(1 / 2) < p 1 := lt_of_mem_dom hps₀.1
  have hpt : ∀ c : ℝ × ℝ → ℝ, Tendsto c (𝓝 (p 1, p 2)) (𝓝 (p 0)) →
      Tendsto (fun u : ℝ × ℝ => ![c u, u.1, u.2]) (𝓝 (p 1, p 2)) (𝓝 p) := by
    intro c hc
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    exacts [hc, continuous_fst.tendsto (p 1, p 2), continuous_snd.tendsto (p 1, p 2)]
  have hgc : Tendsto g (𝓝 (p 1, p 2)) (𝓝 (p 0)) := hp0 ▸ hg.continuousAt
  -- near `p` the graph of `g` lies in the joined surface
  have hj : ∀ᶠ u in 𝓝 (p 1, p 2), u.2 ∈ Icc (0 : ℝ) 1 → ![g u, u.1, u.2] ∈ joined ε := by
    have hr := hpt _ ((continuous_height s₀).tendsto' _ _ hps₀.2.1.symm)
    have hd : ∀ᶠ u in 𝓝 (p 1, p 2), u.1 ∈ dom s₀ :=
      ((isOpen_dom s₀).preimage continuous_fst).mem_nhds hps₀.1
    filter_upwards [hpt g hgc hU, hr hU, hd] with u hu hu' hu1 hu2
    exact hb _ hu _ ⟨mem_iUnion₂.2 ⟨s₀, hs₀, hu1, rfl, hu2⟩, hu'⟩ rfl rfl rfl
  -- so it lies in one of the two surfaces
  obtain ⟨s, hs, hev⟩ : ∃ s, p ∈ sheet s ∧
      ∀ᶠ u in 𝓝 (p 1, p 2), u.2 ∈ Icc (0 : ℝ) 1 → g u = height u.2 s u.1 := by
    have hg' : ContDiffAt ℝ 1 g (p 1, p 2) := hg.of_le (mod_cast le_top)
    rcases eventually_eq_or_eventually_eq (hg'.hasStrictFDerivAt one_ne_zero)
      (hasStrictFDerivAt_height none _) (hasStrictFDerivAt_height (some ε) _)
      ((hg'.eventually (by simp)).mono fun u hu => hu.continuousAt) (continuous_height none)
      (continuous_height (some ε)) (by
        have := slope_lt_one ε hp1
        simpa [diff_apply, slope] using this.ne') (hj.mono fun u hu h2 => by
          rcases mem_joined_iff.1 (hu h2) with ⟨-, h⟩ | h
          exacts [Or.inl h.2.1, Or.inr h.2.1]) with h | h
    · exact ⟨none, ⟨hp1, hp0.symm.trans (h.self_of_nhds hps₀.2.2), hps₀.2.2⟩, h⟩
    · have h0 := hp0.symm.trans (h.self_of_nhds hps₀.2.2)
      refine ⟨some ε, ⟨⟨hp1, lt_of_not_ge fun h1 => ?_⟩, h0, hps₀.2.2⟩, h⟩
      -- beyond the cusps only the plane is left
      have hl : Tendsto (fun r : ℝ => (p 1 + r, p 2)) (𝓝[>] 0) (𝓝 (p 1, p 2)) :=
        (((continuous_const.add continuous_id).prodMk continuous_const).tendsto' _ _
          (by simp)).mono_left nhdsWithin_le_nhds
      obtain ⟨r, hr, hr', hr0⟩ := ((hl.eventually hj).and ((hl.eventually h).and
        eventually_mem_nhdsWithin)).exists
      have hr0 : 0 < r := hr0
      have hn {q : Fin 3 → ℝ} (hq : q ∈ joined ε) (hq1 : 0 ≤ q 1) :
          q 0 = q 1 + (q 2 - 1 / 2) := by
        rcases mem_joined_iff.1 hq with ⟨-, h⟩ | h
        exacts [h.2.1, absurd h.1.2 hq1.not_gt]
      have e₀ := hn hp h1
      have e₁ : g (p 1 + r, p 2) = p 1 + r + (p 2 - 1 / 2) :=
        hn (hr hps₀.2.2) (add_nonneg h1 hr0.le)
      rw [h0, height_of_nonneg ε h1] at e₀
      rw [hr' hps₀.2.2, height_of_nonneg ε (add_nonneg h1 hr0.le)] at e₁
      linarith
  have ht : Tendsto (fun q : Fin 3 → ℝ => (q 1, q 2)) (𝓝 p) (𝓝 (p 1, p 2)) :=
    ((continuous_apply 1).prodMk (continuous_apply 2)).tendsto p
  refine ⟨hg, hp0, s, hs, _, ht.eventually hev, fun q hq r hr h1 h2 h0 => ?_⟩
  have hq2 : q 2 ∈ Icc (0 : ℝ) 1 := h2 ▸ hr.1.2.2
  exact ⟨h1 ▸ hr.1.1, h0.trans (hq hq2), hq2⟩

theorem joined_index : (fun ε : ℤˣ => ⋃ (δ) (_ : id δ = ε), joined δ) =
    fun ε => ⋃ (s) (_ : index s = ε), sheet s :=
  funext fun _ => iUnion_iUnion_eq_left

theorem joined_one : joined 1 = sheet none ∪ sheet (some 1) := by
  ext y
  simp [mem_joined_iff]

theorem joined_neg_one : joined (-1) = sheet (some (-1)) := by
  ext y
  simp [mem_joined_iff, (by decide : (-1 : ℤˣ) ≠ 1)]

/-- The plane crosses the surface of its index. -/
theorem isPreconnected_joined (ε : ℤˣ) : IsPreconnected (joined ε) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [joined_one]
    have hr : √(- -(3 / 16) / 3 : ℝ) = 1 / 4 := by
      rw [show (- -(3 / 16) / 3 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine (graphic.sheet_isPreconnected none).union ![-(1 / 32), -(3 / 16), 21 / 32] ?_ ?_
      (graphic.sheet_isPreconnected (some 1))
    · refine ⟨show -(1 / 2) < (-(3 / 16) : ℝ) by norm_num, ?_, show (21 / 32 : ℝ) ∈ Icc (0 : ℝ) 1 by
        norm_num⟩
      show (-(1 / 32) : ℝ) = -(3 / 16) + (21 / 32 - 1 / 2)
      norm_num
    · refine ⟨show (-(3 / 16) : ℝ) ∈ Ioo (-(1 / 2) : ℝ) 0 by norm_num, ?_,
        show (21 / 32 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num⟩
      show (-(1 / 32) : ℝ) = -((1 : ℤˣ) : ℤ) * (2 * √(- -(3 / 16) / 3) ^ 3)
      rw [hr]
      norm_num
  · rw [joined_neg_one]
    exact graphic.sheet_isPreconnected (some (-1))

/-- Off the cusps the joined surface consists of one or two graphs near each of its points. -/
theorem exists_graph_joined {ε : ℤˣ} {p : Fin 3 → ℝ} (hp : p ∈ joined ε) (hc : p ∉ cusps) :
    ∃ (n : ℕ) (g : Fin n → ℝ × ℝ → ℝ), (∀ i, ContDiffAt ℝ ∞ (g i) (p 1, p 2)) ∧
      (∀ i j, i ≠ j → g i (p 1, p 2) = g j (p 1, p 2) →
        fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2)) ∧
      ∃ U ∈ 𝓝 p, joined ε ∩ U =
        (⋃ i, {q | q 0 = g i (q 1, q 2)}) ∩ U ∩ prism half (Icc 0 1) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [joined_one] at hp ⊢
    have hp1 : -(1 / 2) < p 1 := hp.elim (fun h => lt_of_mem_dom h.1) fun h => lt_of_mem_dom h.1
    by_cases h : p ∈ closure (sheet (some 1))
    · have h1 : p ∈ sheet (some 1) := (closure_sheet h hp1).resolve_right hc
      have hne : diff none (p 1) ≠ diff (some 1) (p 1) := fun e => (slope_lt_one 1 hp1).ne' (by
        simpa [diff_apply, slope] using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) e)
      have h₀ : p 1 ∈ dom none := hp1
      have e₀ := (hasFDerivAt_height (u := (p 1, p 2)) h₀).fderiv
      have e₁ := (hasFDerivAt_height (u := (p 1, p 2)) h1.1).fderiv
      refine ⟨2, ![fun u => height u.2 none u.1, fun u => height u.2 (some 1) u.1], fun i => ?_,
        fun i j hij _ => ?_, {q | q 1 ∈ dom (some 1)},
        ((isOpen_dom _).preimage (continuous_apply 1)).mem_nhds h1.1, ?_⟩
      · fin_cases i
        exacts [contDiffAt_height (u := (p 1, p 2)) h₀, contDiffAt_height (u := (p 1, p 2)) h1.1]
      · fin_cases i <;> fin_cases j
        exacts [(hij rfl).elim, fun e => hne (e₀.symm.trans (e.trans e₁)),
          fun e => hne (e₀.symm.trans (e.symm.trans e₁)), (hij rfl).elim]
      · ext q
        constructor
        · rintro ⟨hq | hq, hq1⟩
          exacts [⟨⟨mem_iUnion.2 ⟨0, hq.2.1⟩, hq1⟩, hq.1, hq.2.2⟩,
            ⟨⟨mem_iUnion.2 ⟨1, hq.2.1⟩, hq1⟩, lt_of_mem_dom hq.1, hq.2.2⟩]
        · rintro ⟨⟨hq, hq1⟩, hq'⟩
          obtain ⟨i, hi⟩ := mem_iUnion.1 hq
          refine ⟨?_, hq1⟩
          fin_cases i
          exacts [Or.inl ⟨hq'.1, hi, hq'.2⟩, Or.inr ⟨hq1, hi, hq'.2⟩]
    · obtain ⟨n, g, hg, hg', U, hU, e⟩ :=
        exists_graph (hp.resolve_right fun h' => h (subset_closure h'))
      refine ⟨n, g, hg, hg', U ∩ (closure (sheet (some 1)))ᶜ,
        inter_mem hU (isClosed_closure.isOpen_compl.mem_nhds h), ?_⟩
      rw [← inter_assoc, ← inter_assoc, inter_right_comm _ _ (prism _ _), ← e,
        union_inter_distrib_right, union_inter_distrib_right, union_eq_left]
      exact fun q hq => (hq.2 (subset_closure hq.1.1)).elim
  · rw [joined_neg_one] at hp ⊢
    exact exists_graph hp

theorem closure_joined {ε : ℤˣ} {y : Fin 3 → ℝ} (hy : y ∈ closure (joined ε))
    (h : -(1 / 2) < y 1) : y ∈ joined ε ∪ cusps := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [joined_one] at hy ⊢
    rw [closure_union] at hy
    rcases hy with hy | hy
    · exact (closure_sheet hy h).imp_left Or.inl
    · exact (closure_sheet hy h).imp_left Or.inr
  · rw [joined_neg_one] at hy ⊢
    exact closure_sheet hy h

/-- The two fold surfaces have different tangent cones where they meet. -/
theorem tangentConeAt_joined_ne {p : Fin 3 → ℝ} (h : p ∈ joined 1) (h' : p ∈ joined (-1)) :
    tangentConeAt ℝ (joined 1) p ≠ tangentConeAt ℝ (joined (-1)) p := by
  intro e
  obtain ⟨s, hs, hp⟩ := mem_iUnion₂.1 h
  have hm := tangentConeAt_mono (𝕜 := ℝ)
    (subset_iUnion₂ (s := fun s (_ : index s = 1) => sheet s) s hs) (tangent_mem_sheet hp)
  rw [joined_neg_one] at e h'
  have hm' : ![slope s (p 1), 1, 0] ∈ tangentConeAt ℝ (sheet (some (-1))) p := e.subset hm
  have hv := eq_of_mem_tangentConeAt_sheet h' hm'
  obtain rfl := eq_of_slope_eq hp h' (by simpa using hv)
  exact absurd hs (by decide)

/-- The graphic with the joined surface. -/
def joinedGraphic : Graphic3D half where
  Sheet := ℤˣ
  sheet := joined
  sheetIndex := id
  Arc := Unit
  arc := fun _ => cusps
  arcLabel := fun _ => .inr 1
  point := ∅
  pointLabel := fun p => (Finset.notMem_empty _ p.2).elim
  ends := ends
  subset := by
    rw [iUnion_joined]
    exact graphic.subset
  sheet_isPreconnected := isPreconnected_joined
  arc_isPreconnected := graphic.arc_isPreconnected
  sheet_isLocalGraph := fun _ _ hp => exists_graph_joined hp.1 fun h => hp.2 (mem_iUnion.2 ⟨(), h⟩)
  arc_isLocalGraph := graphic.arc_isLocalGraph
  closure_sheet := fun ε y hy => Or.inl
    ((closure_joined hy.1 hy.2.1).imp_right fun h => mem_iUnion.2 ⟨(), h⟩)
  closure_arc := graphic.closure_arc
  disjoint_arc := graphic.disjoint_arc
  disjoint_point := by simp
  transverse := fun s s' h p hp e => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or s' with rfl | rfl
    exacts [h rfl, tangentConeAt_joined_ne hp.1 hp.2 e, tangentConeAt_joined_ne hp.2 hp.1 e.symm,
      h rfl]
  transverse_branch := fun p g g' h h' e => by
    rw [iUnion_joined]
    exact graphic.transverse_branch p g g' (isLocalBranchAt_of_joined h)
      (isLocalBranchAt_of_joined h') e
  transverse_arc := fun ε a p hp => by
    obtain ⟨s, rfl, hs⟩ := mem_iUnion₂.1 hp.1
    obtain ⟨ψ, hψ, h0, g, hg, hg0, h1, h2, U, hU, hT, hS⟩ := graphic.transverse_arc s a p ⟨hs, hp.2⟩
    rw [iUnion_joined, joined_index]
    exact ⟨ψ, hψ, h0, g, hg, hg0, h1, h2, U, hU, fun y hy => mem_iUnion₂.2 ⟨s, rfl, hT hy⟩, hS⟩
  no_quadruple := fun p g hg => graphic.no_quadruple p g fun i => isLocalBranchAt_of_joined (hg i)
  finite_events := graphic.finite_events.subset fun p ⟨g, g', h, h', hv⟩ =>
    ⟨g, g', isLocalBranchAt_of_joined h, isLocalBranchAt_of_joined h', hv⟩
  transverse_triple := fun p g hg =>
    graphic.transverse_triple p g fun i => isLocalBranchAt_of_joined (hg i)
  nondegenerate_inversion := fun p g g' h h' hne v hv hv2 h₁ h₂ => by
    obtain ⟨hb, hh⟩ := graphic.nondegenerate_inversion p g g' (isLocalBranchAt_of_joined h)
      (isLocalBranchAt_of_joined h') hne v hv hv2 h₁ h₂
    exact ⟨hb, fun k hk => hh k (isLocalBranchAt_of_joined hk)⟩
  arc_model := fun a p hp => by
    rw [iUnion_joined] at hp ⊢
    rw [joined_index]
    exact graphic.arc_model a p hp
  point_model := fun p => (Finset.notMem_empty _ p.2).elim
  point_interior := by simp
  ends_fold := fun j ε => by
    rw [show (⋃ (δ) (_ : id δ = ε), joined δ) = _ from congrFun joined_index ε]
    exact graphic.ends_fold j ε
  ends_morse := graphic.ends_morse
  ends_cusp := graphic.ends_cusp

/-- The surfaces `some ε` end at the cusps. -/
theorem cusps_subset_closure (ε : ℤˣ) : cusps ⊆ closure (sheet (some ε)) := by
  intro y hy
  have hl : Tendsto (fun r : ℝ => ![height (y 2) (some ε) r, r, y 2]) (𝓝[<] 0) (𝓝 y) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    exacts [(continuous_height_apply (y 2) (some ε)).tendsto' _ _
        ((height_zero (y 2) ε).trans hy.1.symm),
      continuous_id.tendsto' _ _ hy.2.1.symm, tendsto_const_nhds]
  refine mem_closure_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsLT (show -(1 / 2) < (0 : ℝ) by norm_num)] with r hr
  exact ⟨hr, rfl, hy.2.2⟩

/-- **A fold surface may cross a line of cusps on which it ends.** -/
theorem exists_crosses_own_end : ∃ (G : Graphic3D half) (s : G.Sheet) (a : G.Arc) (p : Fin 3 → ℝ),
    (G.arcLabel a).isRight ∧ p ∈ G.sheet s ∩ G.arc a ∧ G.arc a ⊆ closure (G.sheet s) := by
  refine ⟨joinedGraphic, (1 : ℤˣ), (), centre, rfl, ⟨mem_joined_iff.2 (Or.inl ⟨rfl, ?_, ?_, ?_⟩),
    rfl, rfl, ?_⟩, (cusps_subset_closure 1).trans (closure_mono fun y hy =>
      mem_joined_iff.2 (Or.inr hy))⟩
  · show -(1 / 2) < (0 : ℝ)
    norm_num
  · show (0 : ℝ) = 0 + (1 / 2 - 1 / 2)
    norm_num
  · show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1
    norm_num
  · show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1
    norm_num

end ComplementaryLemmas.CuspPlane
