/-
The algebraic number of crossings of a line of `X × ℝ` with a collared compact set, in coverings.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Crossings of lines with a collared compact set

Let `c : S × (-1, 1) → X × ℝ` be an open embedding with `S` compact and let `ρ` go from `0` to
`1` across `(-1/2, 1/2)`. The collar step is the circle-valued map that is `exp (2 π ρ)` on the
collar and `1` off it. On a line `{x} × ℝ` it lifts to a real function starting at `0`, whose
final value is `2 π` times the algebraic number of crossings of the line with the collar.

This number does not depend on the line, and in a covering it is shared among the sheets. So a
collar that is crossed once lifts only to coverings with one sheet.

## Main results

* `CrossingLine.exists_collarStep`: the collar step.
* `CrossingLine.exists_lift`: its lift to `X × ℝ`, with the same final value on all lines.
* `CrossingLine.exists_mem_collar`: if a line is crossed algebraically, all lines meet the collar.
* `CrossingLine.subsingleton_fiber`: a collar crossed once lifts only to one-sheeted coverings.
* `CrossingLine.exists_step_of_separates`: a collar that separates the two ends of a line is
  crossed once.
-/

noncomputable section

open Set Function Topology Filter
open scoped Real unitInterval

namespace CrossingLine

variable {S X : Type*} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace X]

/-- The compact core of a collar. -/
theorem isCompact_core {Y : Type*} [TopologicalSpace Y] {c : S × Ioo (-1 : ℝ) 1 → Y}
    (hc : Continuous c) : IsCompact (c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}) := by
  refine IsCompact.image ?_ hc
  have h : IsCompact {u : Ioo (-1 : ℝ) 1 | (u : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)} := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have he : Subtype.val '' {u : Ioo (-1 : ℝ) 1 | (u : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)} =
        Icc (-(1 / 2) : ℝ) (1 / 2) := Subset.antisymm (image_subset_iff.2 fun u hu => hu)
      fun t ht => ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, ht, rfl⟩
    rw [he]
    exact isCompact_Icc
  have he : {z : S × Ioo (-1 : ℝ) 1 | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)} =
      univ ×ˢ {u : Ioo (-1 : ℝ) 1 | (u : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)} := by
    ext z; simp
  rw [he]
  exact isCompact_univ.prod h

/-- **The collar step.** -/
theorem exists_collarStep {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {c : S × Ioo (-1 : ℝ) 1 → Y} (hc : IsOpenEmbedding c) (ρ : C(ℝ, ℝ))
    (h0 : ∀ t ≤ -(1 / 2 : ℝ), ρ t = 0) (h1 : ∀ t ≥ (1 / 2 : ℝ), ρ t = 1) :
    ∃ θ : C(Y, Circle), (∀ z, θ (c z) = Circle.exp (2 * π * ρ z.2)) ∧
      ∀ y ∉ c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}, θ y = 1 := by
  classical
  set K := c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}
  let θ : Y → Circle := extend c (fun z => Circle.exp (2 * π * ρ z.2)) 1
  have hin : ∀ z, θ (c z) = Circle.exp (2 * π * ρ z.2) := fun z => hc.injective.extend_apply ..
  have hout : ∀ y ∉ K, θ y = 1 := fun y hy => by
    by_cases h : ∃ z, c z = y
    · obtain ⟨z, rfl⟩ := h
      rw [hin]
      by_cases hz : (z.2 : ℝ) ≤ -(1 / 2)
      · rw [h0 _ hz, mul_zero, Circle.exp_zero]
      · have : ρ z.2 = 1 := h1 _ (le_of_not_gt fun h => hy ⟨z, ⟨(not_le.1 hz).le, h.le⟩, rfl⟩)
        rw [this, mul_one, Circle.exp_two_pi]
    · exact extend_apply' _ _ _ h
  refine ⟨⟨θ, continuous_iff_continuousAt.2 fun y => ?_⟩, hin, hout⟩
  by_cases hy : y ∈ range c
  · obtain ⟨z, rfl⟩ := hy
    refine (hc.continuousAt_iff).1 ?_
    rw [show θ ∘ c = fun z => Circle.exp (2 * π * ρ z.2) from funext hin]
    fun_prop
  · have hK : IsClosed K := (isCompact_core hc.continuous).isClosed
    exact (continuousAt_const (y := (1 : Circle))).congr (eventually_of_mem
      (hK.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h))
      fun w hw => (hout w hw).symm)

/-- A circle-valued map on `X × ℝ` which is `1` far down lifts to a real function which is `0`
there. -/
theorem exists_lift_eq_zero_of_le {R : ℝ} (θ : C(X × ℝ, Circle))
    (h : ∀ x, ∀ t ≤ R, θ (x, t) = 1) :
    ∃ Θ : C(X × ℝ, ℝ), (∀ y, Circle.exp (Θ y) = θ y) ∧ ∀ x, ∀ t ≤ R, Θ (x, t) = 0 := by
  let H : C(I × (X × ℝ), Circle) :=
    ⟨fun p => θ (p.2.1, R + (p.1 : ℝ) * (p.2.2 - R)), by fun_prop⟩
  have hH0 : ∀ a, H (0, a) = Circle.exp ((ContinuousMap.const (X × ℝ) (0 : ℝ)) a) := fun a => by
    simp [H, h a.1 R le_rfl]
  let L := Circle.isCoveringMap_exp.liftHomotopy H (.const _ 0) hH0
  refine ⟨L.comp ((ContinuousMap.const _ (1 : I)).prodMk (.id _)), fun y => ?_, fun x t ht => ?_⟩
  · have := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H (.const _ 0) hH0) (1, y)
    simpa [H, L] using this
  · show L (1, (x, t)) = 0
    refine (Circle.isCoveringMap_exp.const_of_comp (g := fun u : I => L (u, (x, t))) (by fun_prop)
      (fun u v => ?_) 1 0).trans 
        (Circle.isCoveringMap_exp.liftHomotopy_zero H (.const _ 0) hH0 (x, t))
    have hl : ∀ u : I, Circle.exp (L (u, (x, t))) = 1 := fun u =>
      (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H (.const _ 0) hH0) (u, (x, t))).trans
        (h x _ (by nlinarith [u.2.1, u.2.2]))
    rw [hl u, hl v]

/-- **The lift of the collar step.** It vanishes far down, and far up it is constant. -/
theorem exists_lift [T2Space X] [PreconnectedSpace X] [Nonempty X]
    {c : S × Ioo (-1 : ℝ) 1 → X × ℝ} (hc : IsOpenEmbedding c) {θ : C(X × ℝ, Circle)}
    (hθ : ∀ y ∉ c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}, θ y = 1) :
    ∃ (Θ : C(X × ℝ, ℝ)) (R m : ℝ), (∀ y, Circle.exp (Θ y) = θ y) ∧
      (∀ z : S × Ioo (-1 : ℝ) 1, (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → |(c z).2| < R) ∧
      (∀ x, ∀ t ≤ -R, Θ (x, t) = 0) ∧ ∀ x, ∀ t ≥ R, Θ (x, t) = m := by
  obtain ⟨R, hR⟩ := ((isCompact_core hc.continuous).image continuous_snd).isBounded.exists_norm_le
  have hR' : ∀ z : S × Ioo (-1 : ℝ) 1, (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) →
      |(c z).2| < R + 1 := fun z hz =>
    (hR _ (mem_image_of_mem _ (mem_image_of_mem c hz))).trans_lt (lt_add_one R)
  have hout : ∀ x t, R + 1 ≤ |t| → θ (x, t) = 1 := fun x t ht => hθ _ fun ⟨z, hz, he⟩ => by
    have := hR' z hz
    rw [he] at this
    exact absurd this (not_lt.2 ht)
  obtain ⟨Θ, hΘ, hlow⟩ := exists_lift_eq_zero_of_le (R := -(R + 1)) θ fun x t ht => hout x t
    (le_abs.2 (Or.inr (by linarith)))
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨Θ, R + 1, Θ (x₀, R + 1), hΘ, hR', hlow, fun x t ht => ?_⟩
  have : PreconnectedSpace (Ici (R + 1)) :=
    Subtype.preconnectedSpace isPreconnected_Ici
  exact Circle.isCoveringMap_exp.const_of_comp
    (g := fun a : X × Ici (R + 1) => Θ (a.1, a.2)) (by fun_prop) (fun a b => by
      rw [hΘ, hΘ, hout _ _ (le_abs.2 (Or.inl a.2.2)), hout _ _ (le_abs.2 (Or.inl b.2.2))])
    (x, ⟨t, ht⟩) (x₀, ⟨R + 1, mem_Ici.2 le_rfl⟩)

/-- Two lifts of one circle-valued map on the line which vanish far down are equal. -/
theorem lift_unique {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, Circle.exp (f t) = Circle.exp (g t)) (hf0 : ∀ᶠ t in atBot, f t = 0)
    (hg0 : ∀ᶠ t in atBot, g t = 0) : f = g := by
  obtain ⟨t, h1, h2⟩ := (hf0.and hg0).exists
  exact Circle.isCoveringMap_exp.eq_of_comp_eq hf hg (funext h) t (h1.trans h2.symm)

variable [T2Space X] [PreconnectedSpace X] {c : S × Ioo (-1 : ℝ) 1 → X × ℝ}
  (hc : IsOpenEmbedding c) {ρ : C(ℝ, ℝ)} (h0 : ∀ t ≤ -(1 / 2 : ℝ), ρ t = 0)
  (h1 : ∀ t ≥ (1 / 2 : ℝ), ρ t = 1) {x : X} {a : C(ℝ, ℝ)}
  (ha : ∀ t z, c z = (x, t) → Circle.exp (a t) = Circle.exp (2 * π * ρ z.2))
  (ha' : ∀ t, (x, t) ∉ range c → Circle.exp (a t) = 1) (habot : ∀ᶠ t in atBot, a t = 0)

omit [TopologicalSpace S] [CompactSpace S] [T2Space X] [PreconnectedSpace X] in
include ha ha' in
/-- A real function on a line that follows the collar is a lift of the collar step. -/
theorem exp_eq_step {θ : C(X × ℝ, Circle)} (hθc : ∀ z, θ (c z) = Circle.exp (2 * π * ρ z.2))
    (hθ : ∀ y ∉ c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}, θ y = 1) (t : ℝ) :
    Circle.exp (a t) = θ (x, t) := by
  by_cases hy : (x, t) ∈ range c
  · obtain ⟨z, hz⟩ := hy
    rw [ha t z hz, ← hz, hθc]
  · rw [ha' t hy, hθ _ fun h => hy (image_subset_range _ _ h)]

include hc h0 h1 ha ha' habot in
/-- **If a line is crossed algebraically, every line meets the core of the collar.** -/
theorem exists_mem_collar {e : ℝ} (he : e ≠ 0) (hatop : ∀ᶠ t in atTop, a t = e) (x' : X) :
    ∃ z : S × Ioo (-1 : ℝ) 1, (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧ (c z).1 = x' := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨θ, hθc, hθ⟩ := exists_collarStep hc ρ h0 h1
  obtain ⟨Θ, R, m, hΘ, -, hlow, hup⟩ := exists_lift hc hθ
  have hline : ⇑a = fun t => Θ (x, t) := lift_unique a.continuous (by fun_prop)
    (fun t => by rw [exp_eq_step ha ha' hθc hθ, hΘ]) habot
    (eventually_atBot.2 ⟨-R, fun t ht => hlow x t ht⟩)
  obtain ⟨t, ht, htR⟩ := (hatop.and (eventually_ge_atTop R)).exists
  have hm : m = e := by rw [← hup x t htR, ← ht, hline]
  by_contra hno
  push Not at hno
  have hconst := Circle.isCoveringMap_exp.const_of_comp (g := fun s : ℝ => Θ (x', s))
    (by fun_prop) (fun s s' => by
      rw [hΘ, hΘ, hθ, hθ]
      all_goals exact fun ⟨z, hz, hzy⟩ => hno z hz (congrArg Prod.fst hzy)) (-R) R
  exact he (by rw [← hm, ← hup x' R le_rfl, ← hconst, hlow x' (-R) le_rfl])

omit [PreconnectedSpace X] in
include hc h0 h1 ha ha' habot in
/-- **A collar crossed once lifts only to one-sheeted coverings.** -/
theorem subsingleton_fiber {X' : Type*} [TopologicalSpace X'] [T2Space X'] [PreconnectedSpace X']
    {q : X' → X} (hq : IsCoveringMap q) {c' : S × Ioo (-1 : ℝ) 1 → X' × ℝ}
    (hc' : IsOpenEmbedding c') (hlift : ∀ z, Prod.map q id (c' z) = c z) {e : ℝ}
    (he : |e| = 2 * π) (hatop : ∀ᶠ t in atTop, a t = e) : Subsingleton (q ⁻¹' {x}) := by
  classical
  refine ⟨fun u v => ?_⟩
  have : Nonempty X' := ⟨u.1⟩
  have : Nonempty X := ⟨x⟩
  obtain ⟨θ, hθc, hθ⟩ := exists_collarStep hc ρ h0 h1
  obtain ⟨θ', hθc', hθ'⟩ := exists_collarStep hc' ρ h0 h1
  obtain ⟨Θ, R, m, hΘ, hR, hlow, hup⟩ := exists_lift hc' hθ'
  set K := c' '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}
  -- the points of the fibre whose lines meet the core
  have hfin : {y : q ⁻¹' {x} | y.1 ∈ Prod.fst '' K}.Finite := by
    have : DiscreteTopology (q ⁻¹' {x}) := (hq x).1
    exact ((isClosed_singleton.preimage
      hq.continuous).isClosedEmbedding_subtypeVal.isCompact_preimage
      ((isCompact_core hc'.continuous).image continuous_fst)).finite_of_discrete
  set F := hfin.toFinset
  have hmem : ∀ y, y ∉ F → ∀ t, θ' (y.1, t) = 1 := fun y hy t =>
    hθ' _ fun h => hy (hfin.mem_toFinset.2 ⟨_, h, rfl⟩)
  have hprod : ∀ t, ∏ y ∈ F, θ' (y.1, t) = θ (x, t) := fun t => by
    by_cases hy : (x, t) ∈ range c
    · obtain ⟨z, hz⟩ := hy
      rw [← hlift z, Prod.ext_iff] at hz
      obtain ⟨hz1, hz2⟩ := hz
      have hval : θ (x, t) = θ' (c' z) := by
        rw [hθc', ← hθc, ← hlift]
        exact congrArg θ (Prod.ext hz1.symm hz2.symm)
      let y₀ : q ⁻¹' {x} := ⟨(c' z).1, hz1⟩
      have hy₀ : (y₀.1, t) = c' z := Prod.ext rfl hz2.symm
      rw [hval, ← hy₀]
      refine Finset.prod_eq_single y₀ (fun y _ hne => hθ' _ ?_) fun h => hmem _ h t
      rintro ⟨z', -, hz'⟩
      have : z' = z := hc.injective (by
        rw [← hlift, ← hlift, hz', ← hy₀]
        exact Prod.ext (y.2.trans y₀.2.symm) rfl)
      exact hne (Subtype.ext (congrArg Prod.fst
        (hz'.symm.trans ((congrArg c' this).trans hy₀.symm))))
    · rw [hθ _ fun h => hy (image_subset_range _ _ h)]
      refine Finset.prod_eq_one fun y _ => hθ' _ ?_
      rintro ⟨z, -, hz⟩
      exact hy ⟨z, by rw [← hlift, hz]; exact Prod.ext y.2 rfl⟩
  have hexp : ∀ (s : Finset (q ⁻¹' {x})) (t : ℝ),
      Circle.exp (∑ y ∈ s, Θ (y.1, t)) = ∏ y ∈ s, θ' (y.1, t) := fun s t => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert y s hy ih =>
      rw [Finset.sum_insert hy, Finset.prod_insert hy, Circle.exp_add, ih, hΘ]
  have hline : ⇑a = fun t => ∑ y ∈ F, Θ (y.1, t) := lift_unique a.continuous (by fun_prop)
    (fun t => by rw [exp_eq_step ha ha' hθc hθ, hexp, hprod]) habot
    (eventually_atBot.2 ⟨-R, fun t ht => Finset.sum_eq_zero fun y _ => hlow _ t ht⟩)
  obtain ⟨t, ht, htR⟩ := (hatop.and (eventually_ge_atTop R)).exists
  have hcard : e = F.card * m := by
    rw [← ht, congrFun hline t, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun y _ => hup y.1 t htR
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [hcard, mul_zero, abs_zero] at he
    linarith [Real.pi_pos]
  have hall : ∀ y, y ∈ F := fun y => by
    by_contra hy
    refine hm0 ?_
    have := Circle.isCoveringMap_exp.const_of_comp (g := fun s : ℝ => Θ (y.1, s)) (by fun_prop)
      (fun s s' => by rw [hΘ, hΘ, hmem y hy, hmem y hy]) R (-R)
    rw [← hup y.1 R le_rfl, this, hlow y.1 (-R) le_rfl]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, m = k * (2 * π) := by
    refine Circle.exp_eq_one.1 ?_
    rw [← hup u.1 R le_rfl, hΘ]
    refine hθ' _ fun ⟨z, hz, hzy⟩ => ?_
    have := hR z hz
    rw [hzy] at this
    exact (le_abs_self R).not_gt this
  have : (F.card : ℤ) * |k| = 1 := by
    have h2 : (F.card : ℝ) * |(k : ℝ)| * (2 * π) = 1 * (2 * π) := by
      conv_rhs =>
        rw [one_mul, ← he, hcard, hk, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, Nat.abs_cast]
      rw [mul_assoc]
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h2
  have hF : F.card ≤ 1 := by
    have := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) this
    omega
  exact Finset.card_le_one.1 hF u (hall u) v (hall v)

/-- **A collar that separates the two ends of a line is crossed once.** -/
theorem exists_step_of_separates {Y : Type*} [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [PreconnectedSpace S] [Nonempty S]
    {c : S × Ioo (-1 : ℝ) 1 → Y} (hc : IsOpenEmbedding c) {ρ : C(ℝ, ℝ)}
    (h0 : ∀ t ≤ -(1 / 2 : ℝ), ρ t = 0) (h1 : ∀ t ≥ (1 / 2 : ℝ), ρ t = 1) {A B : Set Y}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) {y₀ : Y} (hy₀ : y₀ ∈ B)
    (hy₁ : A.Nonempty) (hcov : (c '' {z | (z.2 : ℝ) = 0})ᶜ ⊆ A ∪ B)
    (hA₀ : Disjoint A (c '' {z | (z.2 : ℝ) = 0})) (hB₀ : Disjoint B (c '' {z | (z.2 : ℝ) = 0})) :
    ∃ (w : C(Y, ℝ)) (e : ℝ), |e| = 2 * π ∧
      (∀ z, Circle.exp (w (c z)) = Circle.exp (2 * π * ρ z.2)) ∧
      (∀ y ∉ range c, Circle.exp (w y) = 1) ∧
      (∀ y ∈ A \ c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}, w y = 0) ∧
      ∀ y ∈ B \ c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}, w y = e := by
  classical
  set Z := c '' {z | (z.2 : ℝ) = 0}
  set K := c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}
  set P := c '' {z | (0 : ℝ) < z.2}
  set N := c '' {z | (z.2 : ℝ) < 0}
  have hprod : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Ioo (-1) 1 →
      IsPreconnected (c '' {z | (z.2 : ℝ) ∈ J}) := fun J hJ hJ' => by
    have h : IsPreconnected {u : Ioo (-1 : ℝ) 1 | (u : ℝ) ∈ J} := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [show Subtype.val '' {u : Ioo (-1 : ℝ) 1 | (u : ℝ) ∈ J} = J from
        Subset.antisymm (image_subset_iff.2 fun u hu => hu) fun t ht => ⟨⟨t, hJ' ht⟩, ht, rfl⟩]
      exact hJ
    rw [show {z : S × Ioo (-1 : ℝ) 1 | (z.2 : ℝ) ∈ J} = 
        univ ×ˢ {u : Ioo (-1 : ℝ) 1 | (u : ℝ) ∈ J}
      by ext; simp]
    exact (isPreconnected_univ.prod h).image _ hc.continuous.continuousOn
  have hside : ∀ M ⊆ Zᶜ, IsPreconnected M → M ⊆ A ∨ M ⊆ B := fun M hM hp =>
    isPreconnected_iff_subset_of_disjoint.1 hp A B hA hB (hM.trans hcov)
      (by rw [hAB.inter_eq, inter_empty])
  have hP : P ⊆ A ∨ P ⊆ B := hside P (fun _ ⟨z, hz, e⟩ ⟨z', hz', e'⟩ =>
      (ne_of_gt hz) (hc.injective (e.trans e'.symm) ▸ hz' : (z.2 : ℝ) = 0)) (by
    convert hprod (Ioo 0 1) isPreconnected_Ioo (Ioo_subset_Ioo (by norm_num) le_rfl) using 2
    ext z; exact ⟨fun h => ⟨h, z.2.2.2⟩, And.left⟩)
  have hN : N ⊆ A ∨ N ⊆ B := hside N (fun _ ⟨z, hz, e⟩ ⟨z', hz', e'⟩ =>
      (ne_of_lt hz) (hc.injective (e.trans e'.symm) ▸ hz' : (z.2 : ℝ) = 0)) (by
    convert hprod (Ioo (-1) 0) isPreconnected_Ioo (Ioo_subset_Ioo le_rfl (by norm_num)) using 2
    ext z; exact ⟨fun h => ⟨z.2.2.1, h⟩, And.right⟩)
  -- the two sides do not lie in the same set: that set with the middle would be clopen
  have hboth : ∀ U V : Set Y, IsOpen U → IsOpen V → Disjoint U V → Zᶜ ⊆ U ∪ V → Disjoint V Z →
      V.Nonempty → ¬ (P ⊆ U ∧ N ⊆ U) := fun U V hUo hVo hUV hcov hVZ hVne ⟨hPU, hNU⟩ => by
    have hcl : IsClosed V := by
      refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
      by_cases hyZ : y ∈ Z
      · refine mem_of_superset (hc.isOpen_range.mem_nhds (image_subset_range _ _ hyZ)) ?_
        rintro _ ⟨z, rfl⟩
        rcases lt_trichotomy (z.2 : ℝ) 0 with h | h | h
        · exact disjoint_left.1 hUV (hNU ⟨z, h, rfl⟩)
        · exact disjoint_right.1 hVZ ⟨z, h, rfl⟩
        · exact disjoint_left.1 hUV (hPU ⟨z, h, rfl⟩)
      · exact mem_of_superset (hUo.mem_nhds ((hcov hyZ).resolve_right hy))
          fun w hw => disjoint_left.1 hUV hw
    obtain ⟨s⟩ := ‹Nonempty S›
    exact disjoint_right.1 hVZ ⟨(s, ⟨0, by norm_num⟩), rfl, rfl⟩
      ((IsClopen.eq_univ ⟨hcl, hVo⟩ hVne).ge (mem_univ _))
  -- the two admissible values
  obtain ⟨e, v, he, hPv, hNv⟩ : ∃ (e : ℝ) (v : ℝ → ℝ), |e| = 2 * π ∧
      (Continuous v ∧ ∀ t, Circle.exp (v t) = Circle.exp (2 * π * ρ t)) ∧
      ((P ⊆ B ∧ N ⊆ A ∧ e = 2 * π ∧ v = fun t => 2 * π * ρ t) ∨
        (P ⊆ A ∧ N ⊆ B ∧ e = -(2 * π) ∧ v = fun t => 2 * π * ρ t - 2 * π)) := by
    rcases hP with hPA | hPB
    · refine ⟨-(2 * π), fun t => 2 * π * ρ t - 2 * π, by rw [abs_neg, abs_of_pos Real.two_pi_pos],
        ⟨by fun_prop, fun t => Circle.periodic_exp.sub_eq _⟩,
        Or.inr ⟨hPA, hN.resolve_left fun h => hboth A B hA hB hAB hcov hB₀ ⟨y₀, hy₀⟩ ⟨hPA, h⟩,
          rfl, rfl⟩⟩
    · exact ⟨2 * π, fun t => 2 * π * ρ t, abs_of_pos Real.two_pi_pos,
        ⟨by fun_prop, fun t => rfl⟩,
        Or.inl ⟨hPB, hN.resolve_right fun h => hboth B A hB hA hAB.symm
          (by rwa [union_comm]) hA₀ hy₁ ⟨hPB, h⟩, rfl, rfl⟩⟩
  let f : Y → ℝ := extend c (fun z => v z.2) (B.indicator fun _ => e)
  have hfc : ∀ z, f (c z) = v z.2 := fun z => hc.injective.extend_apply ..
  -- off the core the function is the indicator
  have hoff : ∀ y ∉ K, f y = B.indicator (fun _ => e) y := fun y hy => by
    by_cases h : ∃ z, c z = y
    · obtain ⟨z, rfl⟩ := h
      have hz : (1 / 2 : ℝ) < z.2 ∨ (z.2 : ℝ) < -(1 / 2) := by
        by_contra h
        push Not at h
        exact hy ⟨z, ⟨h.2, h.1⟩, rfl⟩
      rw [hfc]
      rcases hNv with ⟨hPB, hNA, he', rfl⟩ | ⟨hPA, hNB, he', rfl⟩ <;> rcases hz with hz | hz
        <;> dsimp only
      · rw [indicator_of_mem (hPB ⟨z, show (0 : ℝ) < z.2 by linarith, rfl⟩), h1 _ hz.le, he']
        ring
      · rw [indicator_of_notMem (disjoint_left.1 hAB
          (hNA ⟨z, show (z.2 : ℝ) < 0 by linarith, rfl⟩)),
          h0 _ hz.le, mul_zero]
      · rw [indicator_of_notMem (disjoint_left.1 hAB
          (hPA ⟨z, show (0 : ℝ) < z.2 by linarith, rfl⟩)),
          h1 _ hz.le]
        ring
      · rw [indicator_of_mem (hNB ⟨z, show (z.2 : ℝ) < 0 by linarith, rfl⟩), h0 _ hz.le, he']
        ring
    · exact extend_apply' _ _ _ h
  refine ⟨⟨f, continuous_iff_continuousAt.2 fun y => ?_⟩, e, he, fun z => ?_, fun y hy => ?_,
    fun y hy => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ range c
    · obtain ⟨z, rfl⟩ := hy
      refine hc.continuousAt_iff.1 ?_
      rw [show f ∘ c = fun z => v z.2 from funext hfc]
      exact (hPv.1.comp (continuous_subtype_val.comp continuous_snd)).continuousAt
    · have hK : IsClosed K := (isCompact_core hc.continuous).isClosed
      have hyK : y ∉ K := fun h => hy (image_subset_range _ _ h)
      rcases hcov (fun h => hy (image_subset_range _ _ h)) with hyA | hyB
      · refine (continuousAt_const (y := (0 : ℝ))).congr (eventually_of_mem
          (inter_mem (hA.mem_nhds hyA) (hK.isOpen_compl.mem_nhds hyK)) fun w hw => ?_)
        rw [hoff w hw.2, indicator_of_notMem (disjoint_left.1 hAB hw.1)]
      · refine (continuousAt_const (y := e)).congr (eventually_of_mem
          (inter_mem (hB.mem_nhds hyB) (hK.isOpen_compl.mem_nhds hyK)) fun w hw => ?_)
        rw [hoff w hw.2, indicator_of_mem hw.1]
  · show Circle.exp (f (c z)) = _
    rw [hfc, hPv.2]
  · show Circle.exp (f y) = 1
    rw [hoff y fun h => hy (image_subset_range _ _ h)]
    by_cases hyB : y ∈ B
    · rw [indicator_of_mem hyB]
      rcases abs_choice e with h | h
      · rw [← h, he, Circle.exp_two_pi]
      · rw [show e = -(2 * π) by linarith, Circle.exp_neg, Circle.exp_two_pi, inv_one]
    · rw [indicator_of_notMem hyB, Circle.exp_zero]
  · show f y = 0
    rw [hoff y hy.2, indicator_of_notMem (disjoint_left.1 hAB hy.1)]
  · show f y = e
    rw [hoff y hy.2, indicator_of_mem hy.1]

end CrossingLine
