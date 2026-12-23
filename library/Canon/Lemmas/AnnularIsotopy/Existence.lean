/-
Every word of cups and caps is realized by an annular Temperley–Lieb tangle in the plane.
-/
import Canon.Lemmas.AnnularIsotopy.Drawing
import Canon.Lemmas.AnnularIsotopy.TangleOfEquation

/-!
# Every word of cups and caps is realized by a curve

The parts of a word above and below the hole are drawn as the zeros of smooth functions in the
strips above and below the inner rectangle of the annulus.  Between these strips the strings are
vertical lines.  The sign of the function is the shading.

## Main results

* `ComparisonTheorems.AnnularIsotopy.exists_realizes`: every word is realized by some tangle.
-/

namespace ComparisonTheorems.AnnularIsotopy

open Set Filter AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB Examples
open scoped ContDiff Topology

namespace Drawing

/-! ### Shadings -/

/-- The regions far to the right of two rows that a word joins are shaded alike. -/
theorem shade_eq_of_plainValid {m n : ℕ} {l : List (ℕ × Bool)} (h : PlainValid m l n) (s : Bool) :
    shade s m = shade s n := by
  induction l generalizing m with
  | nil => exact congrArg _ h
  | cons g l ih =>
    obtain ⟨p, _ | _⟩ := g
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 :=
        ⟨m - 2, (Nat.sub_add_cancel (le_trans le_add_self h.1)).symm⟩
      exact (shade_add_two s m).trans (ih h.2)
    · exact (shade_add_two s m).symm.trans (ih h.2)

/-- The sign of the product of the signed distances to the points of a row changes at each of
them. -/
theorem decide_prod_sub_pos {S : Finset ℝ} {x : ℝ} (hx : x ∉ S) (s : Bool) :
    decide (0 < (if s then 1 else -1) * ∏ a ∈ S, (x - a)) = shade s {a ∈ S | x < a}.card := by
  induction S using Finset.induction_on with
  | empty => cases s <;> simp [shade]
  | insert a S ha ih =>
    rw [Finset.mem_insert, not_or] at hx
    have h₁ : (if s then 1 else -1) * ∏ a ∈ S, (x - a) ≠ 0 := by
      refine mul_ne_zero (by cases s <;> simp) (Finset.prod_ne_zero_iff.2 fun b hb => ?_)
      exact sub_ne_zero.2 fun h => hx.2 (h ▸ hb)
    rw [Finset.prod_insert ha, mul_left_comm, Finset.filter_insert]
    rcases lt_or_gt_of_ne hx.1 with h | h
    · rw [if_pos h, Finset.card_insert_of_notMem fun h => ha (Finset.mem_of_mem_filter _ h), shade,
        ← ih hx.2, ← decide_not, decide_eq_decide, not_lt, h₁.le_iff_lt]
      exact smul_pos_iff_of_neg_left (sub_neg.2 h)
    · rw [if_neg h.not_gt, ← ih hx.2, decide_eq_decide, mul_pos_iff_of_pos_left (sub_pos.2 h)]

/-! ### Rows of points -/

/-- The values of an injective sequence at `1, …, n`. -/
theorem exists_row {f : ℕ → ℝ} (hf : Function.Injective f) (n : ℕ) :
    ∃ X : Finset ℝ, X.card = n ∧ ∀ x, x ∈ X ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ x = f i :=
  ⟨(Finset.Icc 1 n).map ⟨f, hf⟩, by simp, fun x => by simp [and_assoc, eq_comm]⟩

/-- A row of points that has `l` points on the left of the inner rectangle, the marked points of
this rectangle, and `r` points on its right. -/
theorem exists_inner_row (j l r : ℕ) {α β : ℝ} (hα : α < 0) (hβ : (j : ℝ) + 1 < β) :
    ∃ Z : Finset ℝ, ↑Z ⊆ Ioo α β ∧ Z.card = l + j + r ∧ {x ∈ Z | x < 0}.card = l ∧
      {x ∈ Z | 0 < x}.card = j + r ∧ {x ∈ Z | (j : ℝ) + 1 < x}.card = r ∧
      ∀ x ∈ Icc (0 : ℝ) (j + 1), x ∈ Z ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ x = i := by
  obtain ⟨N, hN, hN'⟩ := exists_row Nat.cast_injective j
  obtain ⟨L, hL, hL'⟩ := (Ioo_infinite hα).exists_subset_card_eq l
  obtain ⟨R, hR, hR'⟩ := (Ioo_infinite hβ).exists_subset_card_eq r
  have hN₀ : ∀ x ∈ N, 0 < x ∧ x < j + 1 := fun x hx => by
    obtain ⟨i, h₁, h₂, rfl⟩ := (hN' x).1 hx
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast Nat.lt_succ_of_le h₂⟩
  have hL₀ : ∀ x ∈ L, α < x ∧ x < 0 := fun x hx => hL hx
  have hR₀ : ∀ x ∈ R, j + 1 < x ∧ x < β := fun x hx => hR hx
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h₁ : {x ∈ L ∪ N ∪ R | x < 0} = L := by grind
  have h₂ : {x ∈ L ∪ N ∪ R | 0 < x} = N ∪ R := by grind
  have h₃ : {x ∈ L ∪ N ∪ R | (j : ℝ) + 1 < x} = R := by grind
  have h₄ : Disjoint N R := Finset.disjoint_left.2 (by grind)
  have h₅ : Disjoint L (N ∪ R) := Finset.disjoint_left.2 (by grind)
  refine ⟨L ∪ N ∪ R, fun x hx => ?_, ?_, by rw [h₁, hL'], ?_, by rw [h₃, hR'], fun x hx => ?_⟩
  · rw [mem_Ioo]
    grind
  · rw [Finset.union_assoc, Finset.card_union_of_disjoint h₅, Finset.card_union_of_disjoint h₄, hL',
      hN, hR', add_assoc]
  · rw [h₂, Finset.card_union_of_disjoint h₄, hN, hR']
  · rw [← hN']
    rw [mem_Icc] at hx
    grind

end Drawing

/-! ### Realizations -/

open Drawing

variable {a b : ShadedObj}

/-- Every word of cups and caps is realized by an annular Temperley–Lieb tangle in the plane. -/
theorem exists_realizes (w : AnnularTLTangle a b) : ∃ T : GeometricTangle a b, T.Realizes w := by
  have hj : (0 : ℝ) ≤ a.weight := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ b.weight := Nat.cast_nonneg _
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (a.weight + 2) * (b.weight + 1) - 1 / 2 := ⟨_, rfl⟩
  have hβ' : (a.weight : ℝ) + 1 < β := by nlinarith
  obtain ⟨X, hXc, hX⟩ := exists_row (f := fun i => ((a.weight : ℝ) + 2) * i - 1 / 2)
    (fun i i' h => by
      have h₁ : ((a.weight : ℝ) + 2) * i = (a.weight + 2) * i' := by simpa using h
      exact_mod_cast mul_left_cancel₀ (by positivity) h₁) b.weight
  obtain ⟨Z, hZ, hZc, hZl, hZp, hZr, hZi⟩ := exists_inner_row a.weight w.left w.right
    (show (-(1 / 2) : ℝ) < 0 by norm_num) hβ'
  have hXs : ↑X ⊆ Ioo (-(1 / 2)) β := fun x hx => by
    obtain ⟨i, h₁, h₂, rfl⟩ := (hX x).1 hx
    have h₃ : (1 : ℝ) ≤ i := by exact_mod_cast h₁
    have h₄ : (i : ℝ) ≤ b.weight := by exact_mod_cast h₂
    constructor <;> nlinarith
  obtain ⟨G₁, u, h₁, h₂, h₃, h₄⟩ := exists_draws (s := 1) (t := a.weight + 3 / 2) (by linarith)
    (by linarith) hXs hZ (l := w.above) (by rw [hXc, hZc]; exact w.above_valid)
  obtain ⟨G₂, v, h₅, h₆, h₇, h₈⟩ := exists_draws (s := -(1 / 2)) (t := 0) (by norm_num)
    (by linarith) hZ hXs (l := w.below) (by rw [hXc, hZc]; exact w.below_valid)
  obtain ⟨G, hG, hG₁, hG₂⟩ := exists_glue (h := 1 / 2) h₁ h₅ fun z hz =>
    (h₄ z (by linarith)).trans (h₇ z (by linarith)).symm
  have hGZ : ∀ z, z.im ∈ Icc (0 : ℝ) 1 → G z = ∏ a ∈ Z, (z.re - a) := fun z hz => by
    rcases le_total (1 / 2) z.im with h | h
    · exact (hG₁ z h).eq_of_nhds.symm.trans (h₄ z hz.2).eq_of_nhds
    · exact (hG₂ z h).eq_of_nhds.symm.trans (h₇ z hz.1).eq_of_nhds
  have hGX : ∀ z : ℂ, z.im = -(1 / 2) ∨ z.im = (a.weight : ℝ) + 3 / 2 →
      G z = ∏ a ∈ X, (z.re - a) := by
    rintro z (h | h)
    · exact (hG₂ z (by linarith)).eq_of_nhds.symm.trans (h₈ z h.le).eq_of_nhds
    · exact (hG₁ z (by linarith)).eq_of_nhds.symm.trans (h₃ z h.ge).eq_of_nhds
  have hu : Draws (-(1 / 2)) β G 1 (a.weight + 3 / 2) u w.above :=
    h₂.congr fun z hz => hG₁ z (by linarith [hz.1])
  have hv : Draws (-(1 / 2)) β G (-(1 / 2)) 0 v w.below :=
    h₆.congr fun z hz => hG₂ z (by linarith [hz.2])
  have hD : Draws (-(1 / 2)) β G (-(1 / 2)) (a.weight + 3 / 2) (u ++ v) (w.above ++ w.below) :=
    hu.append ⟨by norm_num, by linarith⟩ ((draws_nil (fun _ => injOn_id _) (fun _ => hZ)
      (hG.differentiable (by simp)) hGZ).append ⟨by norm_num, by norm_num⟩ hv)
  have hfr : ∀ p ∈ frontier (annulus a.weight b.weight),
      G p = 0 ↔ p ∈ annulusMarks a.weight b.weight := by
    intro p hp
    rw [mem_annulusMarks, ← hX]
    constructor
    · intro h
      rcases mem_frontier_annulus.1 hp with ⟨-, h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
      · have h₃ := hD.re_mem p h₁ h
        rw [← hβ] at h₂
        have h₄ := (h₂.resolve_left h₃.1.ne').resolve_left h₃.2.ne
        exact .inr ⟨prod_sub_eq_zero.1 ((hGX p h₄).symm.trans h), h₄⟩
      · obtain ⟨i, h₄, h₅, h₆⟩ := (hZi _ h₁).1 (prod_sub_eq_zero.1 ((hGZ p h₂).symm.trans h))
        refine .inl ⟨⟨i, h₄, h₅, h₆⟩, (h₃.resolve_left ?_).resolve_left ?_⟩
        · rw [h₆]
          exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
        · rw [h₆]
          exact_mod_cast (Nat.lt_succ_of_le h₅).ne
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · have h₁ : p.re ∈ Icc (0 : ℝ) (a.weight + 1) := by
          obtain ⟨i, -, h₁, h₂⟩ := h
          rw [h₂]
          exact ⟨by positivity, by exact_mod_cast h₁.trans (Nat.le_succ _)⟩
        rw [hGZ p (by rcases h' with h' | h' <;> rw [h'] <;> constructor <;> norm_num)]
        exact prod_sub_eq_zero.2 ((hZi _ h₁).2 h)
      · rw [hGX p h']
        exact prod_sub_eq_zero.2 h
  have hA : ∀ p ∈ annulus a.weight b.weight, p.im ∈ Icc (-(1 / 2) : ℝ) (a.weight + 3 / 2) :=
    fun p hp => ((mem_annulus' rfl rfl rfl).1 hp).1.2
  have hm : ∀ p ∈ annulusMarks a.weight b.weight, p ∉ u ++ v := by
    intro p hp hp'
    have h : p.im = 0 ∨ p.im = 1 ∨ p.im = -(1 / 2) ∨ p.im = (a.weight : ℝ) + 3 / 2 := by
      rcases mem_annulusMarks.1 hp with ⟨-, h⟩ | ⟨-, h⟩ <;> tauto
    rcases List.mem_append.1 hp' with hp' | hp'
    · have := hu.im_mem p hp'
      rw [mem_Ioo] at this
      grind
    · have := hv.im_mem p hp'
      rw [mem_Ioo] at this
      grind
  obtain ⟨s, hs⟩ : ∃ s, shade s b.weight = markShade b := ⟨_, shade_shade _ _⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = if s then 1 else -1 := ⟨_, rfl⟩
  have hσ' : σ ≠ 0 := by rw [hσ]; split_ifs <;> norm_num
  have ha : decide (0 < σ * G 0) = markShade a := by
    have h₁ : (0 : ℝ) ∉ Z := by
      rw [hZi 0 ⟨le_rfl, by linarith⟩]
      rintro ⟨i, h₁, -, h₂⟩
      exact Nat.one_le_iff_ne_zero.1 h₁ (by exact_mod_cast h₂.symm)
    rw [hGZ 0 (by simp), hσ, Complex.zero_re, decide_prod_sub_pos h₁, hZp, ← w.shade_left, ← hs,
      shade_eq_of_plainValid w.above_valid, add_assoc, add_comm w.left, shade_add _ _ w.left,
      shade_shade]
  have hb : decide (0 < σ * G ⟨-1 / 2, -1 / 2⟩) = markShade b := by
    have h₁ : ∀ x ∈ X, -1 / 2 < x := fun x hx => by linarith [(hXs hx).1]
    rw [hGX _ (.inl (by norm_num)), hσ, decide_prod_sub_pos fun h => (h₁ _ h).false,
      Finset.filter_true_of_mem h₁, hXc, hs]
  let T : GeometricTangle a b := ofZeros (fun z => σ * G z) (contDiff_const.mul hG)
    (fun p hp => by rw [mul_eq_zero, or_iff_right hσ', hfr p hp]) (fun p hp h => by
      rw [fderiv_const_mul (hG.differentiable (by simp) p)]
      have h₁ := (mul_eq_zero.1 h).resolve_left hσ'
      refine ⟨smul_ne_zero hσ' fun h₂ => ?_, fun h₂ => mul_ne_zero hσ' ?_⟩
      · by_cases h₃ : p ∈ u ++ v
        · exact hD.fderiv_ne p h₃ h₂
        · exact hD.fderiv_one_ne p (hA p hp) h₁ h₃ (by rw [h₂]; rfl)
      · exact hD.fderiv_one_ne p (hA p hp) h₁ (hm p h₂)) ha hb
  have hT : ∀ z, z ∈ T.curve ↔ z ∈ annulus a.weight b.weight ∧ G z = 0 := fun z =>
    and_congr_right fun _ => by rw [mul_eq_zero, or_iff_right hσ']
  have hT' : ∀ z, z.im ∈ Icc (-(1 / 2) : ℝ) (a.weight + 3 / 2) → z.im ∉ Ioo (0 : ℝ) 1 →
      (G z = 0 ↔ z ∈ T.curve) := fun z hz hz' => by
    rw [hT, iff_and_self]
    refine fun h => (mem_annulus' rfl rfl rfl).2 ⟨⟨?_, hz⟩, fun h => hz' h.2⟩
    rw [← hβ]
    exact Ioo_subset_Icc_self (hD.re_mem z hz h)
  have hI : ∀ {c d : ℝ}, -(1 / 2) ≤ c → d ≤ a.weight + 3 / 2 → Disjoint (Ioo c d) (Ioo 0 1) →
      ∀ q : ℂ, q.im ∈ Ioo c d → (∀ z, z.im = q.im → (z ∈ {z | G z = 0} ↔ z ∈ T.curve)) ∧
        ∀ᶠ z in 𝓝 q, z ∈ {z | G z = 0} ↔ z ∈ T.curve := fun hc hd h q hq => by
    have h₁ : ∀ z : ℂ, z.im ∈ Ioo _ _ → (G z = 0 ↔ z ∈ T.curve) := fun z hz =>
      hT' z ⟨hc.trans hz.1.le, hz.2.le.trans hd⟩ (disjoint_left.1 h hz)
    exact ⟨fun z hz => h₁ z (hz ▸ hq),
      (Complex.continuous_im.continuousAt.eventually (isOpen_Ioo.mem_nhds hq)).mono h₁⟩
  have hrow : ∀ y ∈ Icc (0 : ℝ) 1, ∀ (P : ℝ → Prop) [DecidablePred P],
      (∀ x, P x → x ∉ Ioo (0 : ℝ) (a.weight + 1)) →
      {z | z ∈ T.curve ∧ z.im = y ∧ P z.re}.encard = {x ∈ Z | P x}.card := by
    intro y hy P _ hP
    have h : {z | z ∈ T.curve ∧ z.im = y ∧ P z.re} =
        (fun x : ℝ => (⟨x, y⟩ : ℂ)) '' ({x ∈ Z | P x} : Finset ℝ) := by
      ext ⟨x, y'⟩
      simp only [mem_ofPred_eq, mem_image, Complex.mk.injEq, hT, Finset.coe_filter]
      constructor
      · rintro ⟨⟨-, h₁⟩, rfl, h₂⟩
        exact ⟨x, ⟨prod_sub_eq_zero.1 ((hGZ ⟨x, y'⟩ hy).symm.trans h₁), h₂⟩, rfl, rfl⟩
      · rintro ⟨x, ⟨h₁, h₂⟩, rfl, rfl⟩
        refine ⟨⟨(mem_annulus' hβ rfl rfl).2 ⟨⟨Ioo_subset_Icc_self (hZ h₁), by linarith [hy.1],
          by linarith [hy.2]⟩, fun h => hP x h₂ h.1⟩, ?_⟩, rfl, h₂⟩
        exact (hGZ ⟨x, y⟩ hy).trans (prod_sub_eq_zero.2 h₁)
    rw [h, Function.Injective.encard_image (fun x x' h => congrArg Complex.re h),
      encard_coe_eq_coe_finsetCard]
  refine ⟨T, u, v, hD.pairwise, fun q hq => (hu.im_mem q hq).1,
    forall₂_turnsAs_congr hu.turnsAs fun q hq => hI (by norm_num) le_rfl ?_ q (hu.im_mem q hq),
    fun q hq => (hv.im_mem q hq).2,
    forall₂_turnsAs_congr hv.turnsAs fun q hq => hI le_rfl (by positivity) ?_ q (hv.im_mem q hq),
    fun p hp hp' => ?_, fun y hy => ⟨?_, ?_⟩⟩
  · exact disjoint_left.2 fun y hy hy' => hy.1.not_gt hy'.2
  · exact disjoint_left.2 fun y hy hy' => hy.2.not_gt hy'.1
  · have h₁ := (hT p).1 hp.1
    refine isSubmersiveOnAt_im_of_scalar hp.1 hG (hD.fderiv_one_ne p (hA p h₁.1) h₁.2 hp') ?_
    have h₂ : annulus a.weight b.weight ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 (by
      by_contra h₂
      exact hp.2 ((hfr p ⟨subset_closure h₁.1, h₂⟩).1 h₁.2))
    filter_upwards [h₂] with z hz
    rw [hT, and_iff_right hz]
  · rw [hrow y hy (· < 0) fun x hx hx' => hx'.1.not_gt hx, hZl]
  · rw [hrow y hy ((a.weight : ℝ) + 1 < ·) fun x hx hx' => hx'.2.not_gt hx, hZr]

end ComparisonTheorems.AnnularIsotopy
