/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Middle

/-!
# Convex rims in the plate

Between two rectangles, one inside the other, runs the level set of a smooth convex function, and
this may be the rim of a surface at a middle level.

## Main definitions

* `AdditionalLemmas.CircleCore.box c`, `AdditionalLemmas.CircleCore.openBox c`: rectangles in the plane.
* `AdditionalLemmas.CircleCore.Middle.ofBox`: a middle level with a rim between two boxes.

## Main results

* `AdditionalLemmas.CircleCore.exists_convex`: a smooth convex function between two boxes.
* `AdditionalLemmas.CircleCore.Middle.exists_surface`: there are sheets with such a rim.
-/

open CategoryTheory HigherBord HigherCat HigherFusion Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The sides of a rectangle are bounds for four linear functions. -/
def boxSide : Fin 4 → ℝ × ℝ → ℝ := ![fun q => -q.1, Prod.fst, fun q => -q.2, Prod.snd]

theorem contDiff_boxSide (i : Fin 4) : ContDiff ℝ ∞ (boxSide i) := by
  fin_cases i
  · exact contDiff_fst.neg
  · exact contDiff_fst
  · exact contDiff_snd.neg
  · exact contDiff_snd

theorem convexOn_boxSide (i : Fin 4) : ConvexOn ℝ univ (boxSide i) := by
  fin_cases i
  · exact (-LinearMap.fst ℝ ℝ ℝ).convexOn convex_univ
  · exact (LinearMap.fst ℝ ℝ ℝ).convexOn convex_univ
  · exact (-LinearMap.snd ℝ ℝ ℝ).convexOn convex_univ
  · exact (LinearMap.snd ℝ ℝ ℝ).convexOn convex_univ

/-- A rectangle. -/
def box (c : Fin 4 → ℝ) : Set (ℝ × ℝ) := {q | ∀ i, boxSide i q ≤ c i}

/-- The interior of a rectangle. -/
def openBox (c : Fin 4 → ℝ) : Set (ℝ × ℝ) := {q | ∀ i, boxSide i q < c i}

theorem isClosed_box (c : Fin 4 → ℝ) : IsClosed (box c) := by
  rw [box, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (contDiff_boxSide i).continuous continuous_const

theorem isOpen_openBox (c : Fin 4 → ℝ) : IsOpen (openBox c) := by
  rw [openBox, ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (contDiff_boxSide i).continuous continuous_const

theorem box_eq (c : Fin 4 → ℝ) : box c = Icc (-c 0) (c 1) ×ˢ Icc (-c 2) (c 3) := by
  ext q
  refine ⟨fun h => ⟨⟨neg_le.1 (h 0), h 1⟩, neg_le.1 (h 2), h 3⟩, fun h i => ?_⟩
  fin_cases i
  exacts [neg_le.1 h.1.1, h.1.2, neg_le.1 h.2.1, h.2.2]

theorem interior_box (c : Fin 4 → ℝ) : interior (box c) = openBox c := by
  refine subset_antisymm (fun q hq i => ?_)
    (interior_maximal (fun q hq i => (hq i).le) (isOpen_openBox c))
  rw [box_eq, interior_prod_eq, interior_Icc, interior_Icc] at hq
  fin_cases i
  exacts [neg_lt.1 hq.1.1, hq.1.2, neg_lt.1 hq.2.1, hq.2.2]

theorem plate_eq : plate = box ![1 / 5, 1 / 5, -3 / 10, 7 / 10] := by
  rw [box_eq]
  change _ = Icc (-(1 / 5)) (1 / 5) ×ˢ Icc (-(-3 / 10)) (7 / 10)
  norm_num [plate]

/-- A rectangle round a compact set may be made smaller. -/
theorem exists_lt_of_isCompact {K : Set (ℝ × ℝ)} (hK : IsCompact K) {m : Fin 4 → ℝ}
    (h : K ⊆ openBox m) : ∃ k : Fin 4 → ℝ, (∀ i, k i < m i) ∧ K ⊆ openBox k := by
  have H (i : Fin 4) : ∃ a < m i, ∀ q ∈ K, boxSide i q < a := by
    obtain ⟨a, ha, ha'⟩ := hK.exists_forall_le' (contDiff_boxSide i).continuous.neg.continuousOn
      fun q hq => neg_lt_neg (h hq i)
    obtain ⟨a', h₁, h₂⟩ := exists_between ha
    exact ⟨-a', neg_lt.1 h₁, fun q hq => lt_neg.1 (h₂.trans_le (ha' q hq))⟩
  choose k hk hk' using H
  exact ⟨k, hk, fun q hq i => hk' i q hq⟩

/-- **A convex function between two boxes.** -/
theorem exists_convex {k l : Fin 4 → ℝ} (h : ∀ i, k i < l i) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ ConvexOn ℝ univ g ∧ (∀ q ∈ box k, g q < 0) ∧
      ∀ q ∉ openBox l, 1 < g q := by
  let e (i : Fin 4) (q : ℝ × ℝ) : ℝ := Real.exp (15 / (l i - k i) * (boxSide i q - l i))
  have hpos (i : Fin 4) : 0 < 15 / (l i - k i) := div_pos (by norm_num) (sub_pos.2 (h i))
  have h₁ (i : Fin 4) : ConvexOn ℝ univ (e i) := by
    have h := ((convexOn_boxSide i).add_const (-l i)).smul (hpos i).le
    exact ⟨convex_univ, fun x hx y hy a b ha hb hab =>
      (Real.exp_le_exp.2 (h.2 hx hy ha hb hab)).trans
        (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)⟩
  have h₂ : 16 * Real.exp (-15) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (15 : ℝ)]
  refine ⟨fun q => 4 * ∑ i, e i q - 2, ?_, ?_, fun q hq => ?_, fun q hq => ?_⟩
  · exact ((ContDiff.sum fun i _ => Real.contDiff_exp.comp
      (contDiff_const.mul ((contDiff_boxSide i).sub contDiff_const))).const_smul (4 : ℝ)).sub
        contDiff_const
  · have h := ((Finset.univ.sum_induction e (ConvexOn ℝ univ) (fun _ _ => ConvexOn.add)
      (convexOn_const 0 convex_univ) fun i _ => h₁ i).smul (show (0 : ℝ) ≤ 4 by norm_num)).add_const
        (-2)
    refine h.congr fun q _ => ?_
    simp [sub_eq_add_neg]
  · have h₃ (i : Fin 4) : e i q ≤ Real.exp (-15) := by
      refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left (sub_le_sub_right (hq i) (l i))
        (hpos i).le).trans_eq ?_)
      rw [← neg_sub (l i) (k i), mul_neg, div_mul_cancel₀ _ (sub_pos.2 (h i)).ne']
    have h₄ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h₃ i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₄
    push_cast at h₄
    linarith
  · obtain ⟨i, hi⟩ : ∃ i, l i ≤ boxSide i q := by
      by_contra! hc
      exact hq hc
    have h₃ : 1 ≤ e i q := Real.one_le_exp (mul_nonneg (hpos i).le (sub_nonneg.2 hi))
    have h₄ := Finset.single_le_sum (f := fun i => e i q) (fun i _ => (Real.exp_pos _).le)
      (Finset.mem_univ i)
    linarith

variable {a b : ℕ} {X : Site a} {lo mid hi : ℝ} {k₀ k l l₀ : Fin 4 → ℝ}

/-- **A middle level with a rim between two boxes.** -/
def Middle.ofBox (hlo : lo < mid) (hhi : mid < hi) (hX : ∀ q ∈ X.pit, q.1 < lo ∨ hi < q.1)
    (hk : k₀ ≤ k) (hl : l ≤ l₀) (hl₀ : openBox l₀ ⊆ X.pit ∩ {q | q.1 < lo})
    (hne : (box k).Nonempty) : Middle X where
  lo := lo
  mid := mid
  hi := hi
  lo_lt := hlo
  lt_hi := hhi
  split := hX
  below := box k
  above := (openBox l)ᶜ
  rim := openBox l₀ \ box k₀
  isOpen_rim := (isOpen_openBox l₀).sdiff (isClosed_box k₀)
  rim_subset _ hq := hl₀ hq.1
  cover q _ := by
    by_cases h : q ∈ openBox l
    · by_cases h' : q ∈ box k
      · exact .inl (.inl h')
      · exact .inr ⟨fun i => (h i).trans_le (hl i), fun e => h' fun i => (e i).trans (hk i)⟩
    · exact .inl (.inr h)
  nonempty := hne

/-- **There are sheets with a given rim.** -/
theorem Middle.exists_surface {Z : Stack b} (hlo : lo < mid) (hhi : mid < hi)
    (hX : ∀ q ∈ X.pit, q.1 < lo ∨ hi < q.1) (hk : k₀ ≤ k) (hl : l ≤ l₀)
    (hl₀ : openBox l₀ ⊆ X.pit ∩ {q | q.1 < lo}) (hne : (box k).Nonempty) (hkl : ∀ i, k i < l i)
    (hbox : box l₀ ⊆ interior X.pit) (hR : -X.R < mid) (hR' : hi < X.R) (hZ : Z.IsInside X.pit)
    (hs : ∀ q ∈ X.pit, q.1 < lo → Z.M q ≤ Z.c (Fin.last b) + 1 → q ∈ openBox k₀)
    {d : Fin (a + 1) → ℝ × ℝ} (hd : X.IsBetween d) :
    ∃ C u, (Z.pair (ofBox hlo hhi hX hk hl hl₀ hne)).IsSurface (cuts d C, u) := by
  obtain ⟨g, hg, hg', hgk, hgl⟩ := exists_convex hkl
  obtain ⟨ρ, hρ, h0, hXρ⟩ := X.bounded
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ q ∈ X.pit, |Z.M q| ≤ T :=
    X.isCompact.exists_bound_of_continuousOn Z.contDiff.continuous.continuousOn
  obtain ⟨G, hG⟩ : ∃ G : ℝ, ∀ q ∈ X.pit, |g q| ≤ G :=
    X.isCompact.exists_bound_of_continuousOn hg.continuous.continuousOn
  set B := Z.c (Fin.last b) + 1 with hB
  have hW : IsCompact {q | Z.M q ≤ B} := X.isCompact.of_isClosed_subset
    (isClosed_le Z.contDiff.continuous continuous_const) fun q hq => interior_subset (hZ q hq)
  obtain ⟨K, hK, hK', hK''⟩ := exists_compact_between hW isOpen_interior hZ
  have hgt {α : ℝ} (hα : 0 < α) (y : ℝ) : ∀ᶠ r : ℝ in Filter.atTop, y < r * α :=
    (Filter.tendsto_id.atTop_mul_const hα).eventually_gt_atTop y
  let Q : ℝ := |Z.c 0| + |T| + |G| + |B| + 1
  obtain ⟨r, hr, h₁, h₂, h₃, h₄⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and
    ((hgt (sub_pos.2 hρ) (|B| + |Z.c 0| + 1)).and ((hgt (half_pos (sub_pos.2 hhi)) 1).and
      ((hgt (show 0 < X.R - (mid + hi) / 2 by linarith) Q).and
        (hgt (show 0 < X.R + (mid + hi) / 2 by linarith) Q))))).exists
  -- the levels
  set m' : ℝ := Z.c 0 + r * (X.R - (mid + hi) / 2) with hm'
  have hG0 : 0 ≤ |G| := abs_nonneg G
  have a₁ := neg_abs_le (Z.c 0)
  have a₂ := le_abs_self (Z.c 0)
  have a₃ := le_abs_self T
  have a₄ := le_abs_self G
  have a₅ := le_abs_self B
  have a₆ := abs_nonneg T
  have a₇ := abs_nonneg B
  have e₁ : T < m' := by linarith
  have e₂ : B < m' - G := by linarith
  have e₃ : m' + G < Z.c 0 + 2 * X.R * r - 1 := by linarith
  -- the surface inside the rim
  obtain ⟨χ, hχ₁, hχ₀, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    𝓘(ℝ, ℝ × ℝ) (s := {q | Z.M q ≤ B} ∩ {q | q.1 ≤ lo} ∪ {q | mid ≤ q.1})
    (t := box k₀ ∪ {q | lo < q.1})
    ((hW.isClosed.inter (isClosed_le continuous_fst continuous_const)).union
      (isClosed_le continuous_const continuous_fst)) (by
        refine Subset.trans ?_ (interior_maximal (union_subset_union_left _ fun q hq i => (hq i).le)
          ((isOpen_openBox k₀).union (isOpen_lt continuous_const continuous_fst)))
        rintro q (⟨hq, hq'⟩ | hq)
        · have hq'' := interior_subset (hZ q hq)
          exact .inl (hs q hq''
            ((hX q hq'').resolve_right (hq'.trans_lt (hlo.trans hhi)).not_gt) hq)
        · exact .inr (hlo.trans_le hq))
  let F (q : ℝ × ℝ) : ℝ := (m' + g q) + χ q * (Z.M q - (m' + g q))
  have hF : ContDiff ℝ ∞ F := (contDiff_const.add hg).add
    (χ.contMDiff.contDiff.mul (Z.contDiff.sub (contDiff_const.add hg)))
  obtain ⟨u, hu⟩ := exists_glue hF (hK.isClosed.union (isClosed_box l₀)) (union_subset hK'' hbox)
    (Z.c 0 + X.R * r) r
  have f₁ {q : ℝ × ℝ} (hq : Z.M q ≤ B ∨ mid ≤ q.1) : F =ᶠ[𝓝 q] Z.M := by
    have h : q ∈ {q | Z.M q ≤ B} ∩ {q | q.1 ≤ lo} ∪ {q | mid ≤ q.1} := by
      rcases hq with h | h
      · exact (hX q (interior_subset (hZ q h))).imp (fun h' => ⟨h, h'.le⟩)
          fun h' => (hhi.trans h').le
      · exact .inr h
    filter_upwards [hχ₁.filter_mono (nhds_le_nhdsSet h)] with p hp
    change (m' + g p) + χ p * (Z.M p - (m' + g p)) = Z.M p
    rw [hp, one_mul, add_sub_cancel]
  have f₂ {q : ℝ × ℝ} (hq : q ∉ box k₀) (hq' : q.1 < lo) : F q = m' + g q := by
    have h : χ q = 0 := hχ₀ q fun h => h.elim hq fun h => hq'.not_gt h
    change (m' + g q) + χ q * (Z.M q - (m' + g q)) = m' + g q
    rw [h, zero_mul, add_zero]
  have f₃ {q : ℝ × ℝ} {c : ℝ} (h : Z.M q < c) (h' : m' + g q < c) : F q < c :=
    (convex_Iio c).add_smul_sub_mem h' h (hχ q)
  have f₄ {q : ℝ × ℝ} {c : ℝ} (h : c < Z.M q) (h' : c < m' + g q) : c < F q :=
    (convex_Ioi c).add_smul_sub_mem h' h (hχ q)
  have hx {q : ℝ × ℝ} (hq : q ∈ X.ground) : |r * q.1| ≤ r * ρ := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (hXρ q hq) hr.le
  have hhigh {q : ℝ × ℝ} (hq : q ∈ X.ground) : B < Z.c 0 + X.R * r - r * q.1 := by
    have h := (abs_le.1 (hx hq)).2
    linarith
  have hlow {q : ℝ × ℝ} (hq : q ∈ X.ground) :
      Z.c 0 + X.R * r - r * q.1 < Z.c 0 + 2 * X.R * r - 1 := by
    have h := (abs_le.1 (hx hq)).1
    linarith
  have hM {q : ℝ × ℝ} (hq : q ∈ X.pit) : Z.M q < m' := ((abs_le.1 (hT q hq)).2).trans_lt e₁
  have hv {q : ℝ × ℝ} (hq : q ∈ X.pit) : B < m' + g q := by linarith [(abs_le.1 (hG q hq)).1]
  have hv' {q : ℝ × ℝ} (hq : q ∈ X.pit) : m' + g q < Z.c 0 + 2 * X.R * r - 1 := by
    linarith [(abs_le.1 (hG q hq)).2]
  have hAB : Z.c 0 ≤ B := (Z.mono (Fin.zero_le _)).trans (lt_add_one _).le
  have hF₁ : Agree X.pit Z.M (Z.c 0) B F :=
    ⟨fun q _ h => (f₁ (.inl h.2)).self_of_nhds, fun q _ h =>
      ((Z.contDiff.differentiable (by simp)) q).hasFDerivAt.congr_of_eventuallyEq (f₁ (.inl h.2)),
      fun q _ h => (f₁ (.inl (h.le.trans hAB))).self_of_nhds.trans_lt h, fun q hq h => f₄ h (hv hq)⟩
  have hF₂ : Agree X.pit F (Z.c 0) B u := by
    refine hu.agree (hF.differentiable (by simp)) hAB (fun q hq h => ?_) fun q hq _ =>
      hhigh (X.subset hq)
    exact interior_mono subset_union_left (hK' (show Z.M q ≤ B from
      not_lt.1 fun h' => h.not_gt (f₄ h' (hv hq))))
  -- the plain sheet at the middle level
  have g₁ {q : ℝ × ℝ} (hq : hi ≤ q.1) : Z.c 0 + X.R * r - r * q.1 < m' := by
    have h := mul_lt_mul_of_pos_left (show (mid + hi) / 2 < q.1 by linarith) hr
    linarith
  have g₂ {q : ℝ × ℝ} (hq : q.1 ≤ mid) : m' + 1 < Z.c 0 + X.R * r - r * q.1 := by
    have h := mul_le_mul_of_nonneg_left hq hr.le
    linarith
  -- the surface
  let C' : Fin (b + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) Z.c m'
  let C : Fin (b + 3) → ℝ := Fin.snoc (α := fun _ => ℝ) C' (Z.c 0 + 2 * X.R * r - 1)
  have i₁ (j : Fin (b + 1)) : C j.castSucc.castSucc = Z.c j :=
    (Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _).trans (Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _)
  have i₂ : C (Fin.last (b + 1)).castSucc = m' :=
    (Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _).trans (Fin.snoc_last (α := fun _ => ℝ) _ _)
  have i₃ : C (Fin.last (b + 2)) = Z.c 0 + 2 * X.R * r - 1 := Fin.snoc_last (α := fun _ => ℝ) _ _
  have hcG : ∀ q ∈ box k, q ∈ X.pit := fun q hq =>
    interior_subset (hbox fun i => (hq i).trans ((hkl i).le.trans (hl i)))
  have hG' : 0 ≤ G := (abs_nonneg _).trans (hG _ (hcG _ hne.some_mem))
  have hC : Monotone C := Stack.monotone_snoc (Stack.monotone_snoc Z.mono (by linarith))
    ((Fin.snoc_last (α := fun _ => ℝ) _ _).trans_le (by linarith))
  refine ⟨C, u,
    { contDiff := hu.contDiff
      lt := hd.lt
      mono := hd.mono
      two := rfl
      one := fun _ => rfl
      mono_one := fun i j h => ⟨hC h, add_le_add_left (hC h) 1⟩
      left := hd.left
      right := hd.right
      sheet := ⟨Z.c 0 + X.R * r, r, hr, ?_, ?_, hu.eq_sheet, ?_⟩
      level := ?_ }⟩
  · change Z.c 0 + X.R * r - C 0 ≤ X.R * r
    rw [show C 0 = Z.c 0 from i₁ 0, add_sub_cancel_left]
  · change C (Fin.last _) + 1 - (Z.c 0 + X.R * r) ≤ X.R * r
    rw [i₃]
    exact le_of_eq (by ring)
  · have key (j : Fin (b + 3)) :
        (∀ q ∈ (Z.pair (ofBox hlo hhi hX hk hl hl₀ hne)).low j,
          Z.c 0 + X.R * r - r * q.1 < C j) ∧
        ∀ q ∈ (Z.pair (ofBox hlo hhi hX hk hl hl₀ hne)).high j,
          C j + 1 < Z.c 0 + X.R * r - r * q.1 := by
      induction j using Fin.lastCases with
      | last =>
        rw [Stack.pair_low_last, Stack.pair_high_last, i₃]
        exact ⟨fun q hq => hlow hq, fun q hq => hq.elim⟩
      | cast j =>
        induction j using Fin.lastCases with
        | last =>
          rw [Stack.pair_low_mid, Stack.pair_high_mid, i₂]
          exact ⟨fun q hq => g₁ hq, fun q hq => g₂ hq⟩
        | cast j =>
          rw [Stack.pair_low_castSucc, Stack.pair_high_castSucc, i₁]
          exact ⟨fun q hq => hq.elim, fun q hq =>
            (add_le_add_left (Z.mono (Fin.le_last j)) 1).trans_lt (hhigh hq)⟩
    exact key
  · have key (j : Fin (b + 3)) :
        (C j, u) ∈ ((Z.pair (ofBox hlo hhi hX hk hl hl₀ hne)).level j).carrier := by
      induction j using Fin.lastCases with
      | last =>
        rw [Stack.pair_level_last, i₃]
        exact fun q hq => hu.lt (hlow (X.subset hq)) (f₃ ((hM hq).trans (by linarith)) (hv' hq))
      | cast j =>
        induction j using Fin.lastCases with
        | last =>
          rw [Stack.pair_level_mid, i₂]
          have hk' {q : ℝ × ℝ} (hq : q ∈ box k) : q ∈ box l₀ :=
            fun i => (hq i).trans ((hkl i).le.trans (hl i))
          refine ⟨fun q hq => ?_, fun q hq => ?_, fun q => m' + g q, ?_, ?_, fun q hq => ?_,
            fun q hq => ?_⟩
          · rcases hX q hq.1 with h | h
            · have h' : q ∈ box k := hq.2 h
              exact (hu.eq q (.inr (hk' h'))).trans_lt (f₃ (hM hq.1) (by linarith [hgk q h']))
            · refine hu.lt (g₁ h.le) ?_
              exact (f₁ (.inr (hhi.trans h).le)).self_of_nhds.trans_lt (hM hq.1)
          · obtain ⟨h, h'⟩ := hq.2
            refine hu.gt (g₂ (h.trans hlo).le) ?_
            rw [f₂ (fun e => h' fun i => ((e i).trans (hk i)).trans_lt (hkl i)) h]
            linarith [hgl q h']
          · exact (convexOn_const m' convex_univ).add hg'
          · exact (differentiable_const m').add (hg.differentiable (by simp))
          · linarith [hgk q hq]
          · exact (hu.eq q (.inr fun i => (hq.1 i).le)).trans (f₂ hq.2 (hl₀ hq.1).2)
        | cast j =>
          rw [Stack.pair_level_castSucc, i₁]
          exact ⟨rfl, hF₁.trans hF₂⟩
    exact key

end AdditionalLemmas.CircleCore

end
