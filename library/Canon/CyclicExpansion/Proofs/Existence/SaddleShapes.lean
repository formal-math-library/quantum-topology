import Canon.CyclicExpansion.Proofs.Existence.SaddleProfile
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.EulerCount
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Euler

/-!
# The parts into which two turns cut the window, and their Euler characteristics

The middle strip between the strands is, with the turns in their place, an upper and a lower half
strip and an open middle part joining the two outer half planes. Taking the middle part out of the
strip raises the Euler characteristic of a set crossed by the strip by one; adding it to a set
holding the outer half planes lowers it by one.

## Main results

* `Canon.Saddle.hasEulerChar_diff_core`: the strip without the middle part.
* `Canon.Saddle.hasEulerChar_union_bridge`: the half planes with the middle part.
-/

noncomputable section

open Set Filter Topology Function Real

namespace Canon.Saddle

/-- The open strip between the strands. -/
def strip : Set (ℝ × ℝ) := {p | 4 * p.1 ^ 2 < 1}

/-- The two outer half planes. -/
def outside : Set (ℝ × ℝ) := {p | 1 < 4 * p.1 ^ 2}

/-- The half strips inside the turns. -/
def insideTurns : Set (ℝ × ℝ) := {p | 4 * p.1 ^ 2 < saddleProfile p.2}

/-- The part between the turns, with the half planes. -/
def betweenTurns : Set (ℝ × ℝ) := {p | saddleProfile p.2 < 4 * p.1 ^ 2}

/-- The closed middle part that is taken out of the strip. -/
def core : Set (ℝ × ℝ) := {p | saddleProfile p.2 ≤ 4 * p.1 ^ 2 ∧ 4 * p.1 ^ 2 ≤ 1} ∩ {p | |p.2| ≤ 1}

theorem continuous_saddleProfile : Continuous saddleProfile := by
  unfold saddleProfile
  have := smoothTransition.continuous
  fun_prop

theorem saddleProfile_le_one (y : ℝ) : saddleProfile y ≤ 1 := by
  linarith [smoothTransition.le_one (2 * y ^ 2), show saddleProfile y =
    2 * smoothTransition (2 * y ^ 2) - 1 from rfl]

theorem saddleProfile_eq_one {y : ℝ} (h : 3 / 4 ≤ |y|) : saddleProfile y = 1 := by
  rw [saddleProfile, smoothTransition.one_of_one_le (by nlinarith [sq_abs y])]
  norm_num

theorem saddleProfile_zero : saddleProfile 0 = -1 := by
  rw [saddleProfile, smoothTransition.zero_of_nonpos (by norm_num)]
  norm_num

theorem saddleProfile_half : saddleProfile (1 / 2) = 0 := by
  have h := smoothTransition.pos_denom (1 / 2)
  rw [saddleProfile, show 2 * (1 / 2 : ℝ) ^ 2 = 1 / 2 by norm_num, smoothTransition]
  norm_num at h ⊢
  field_simp
  ring

theorem saddleProfile_pos_iff {y : ℝ} : 0 < saddleProfile y ↔ 1 / 2 < |y| := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hle
    have := saddleProfile_mono (a := y) (b := 1 / 2) (by nlinarith [sq_abs y, abs_nonneg y])
    rw [saddleProfile_half] at this
    linarith
  · have hlt := smoothTransition_lt_half (x := 1 - 2 * y ^ 2) (by nlinarith [sq_abs y])
    have hadd : smoothTransition (1 - 2 * y ^ 2) = 1 - smoothTransition (2 * y ^ 2) := by
      have hd := (smoothTransition.pos_denom (2 * y ^ 2)).ne'
      rw [smoothTransition, smoothTransition, sub_sub_cancel,
        add_comm (expNegInvGlue (1 - 2 * y ^ 2)), eq_sub_iff_add_eq, ← add_div,
        add_comm (expNegInvGlue (1 - 2 * y ^ 2)), div_self hd]
    rw [saddleProfile]
    linarith

/-- A set which slides inside itself along segments onto a retraction and from there to a point is
contractible. -/
theorem contractibleSpace_of_segments {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f)
    {c : ℝ × ℝ} (hc : c ∈ S) (h₁ : ∀ p ∈ S, segment ℝ p (f p) ⊆ S)
    (h₂ : ∀ p ∈ S, segment ℝ (f p) c ⊆ S) : ContractibleSpace S := by
  have hmem : ∀ p ∈ S, f p ∈ S := fun p hp => h₁ p hp (right_mem_segment ℝ _ _)
  let g : C(S, S) := ⟨fun p => ⟨f p, hmem p p.2⟩, by fun_prop⟩
  have hseg : ∀ {a b : ℝ × ℝ} (t : unitInterval),
      (1 - (t : ℝ)) • a + (t : ℝ) • b ∈ segment ℝ a b := fun {a b} t =>
    ⟨1 - t, t, sub_nonneg.2 t.2.2, t.2.1, sub_add_cancel _ _, rfl⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id S) g :=
    { toFun := fun q => ⟨(1 - (q.1 : ℝ)) • q.2.1 + (q.1 : ℝ) • f q.2.1, h₁ _ q.2.2 (hseg _)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun p => Subtype.ext (by simp)
      map_one_left := fun p => Subtype.ext (by simp [g]) }
  let H₂ : ContinuousMap.Homotopy g (ContinuousMap.const S ⟨c, hc⟩) :=
    { toFun := fun q => ⟨(1 - (q.1 : ℝ)) • f q.2.1 + (q.1 : ℝ) • c, h₂ _ q.2.2 (hseg _)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun p => Subtype.ext (by simp [g])
      map_one_left := fun p => Subtype.ext (by simp) }
  exact (contractible_iff_id_nullhomotopic S).2 ⟨⟨c, hc⟩, ⟨H₁.trans H₂⟩⟩

/-- An inner half strip cut off below the height one is contractible. -/
theorem contractibleSpace_halfStrip {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ContractibleSpace ↥(insideTurns ∩ {p | ε * p.2 ∈ Ioo (0 : ℝ) 1}) := by
  have hlow : ∀ p : ℝ × ℝ, p ∈ insideTurns → 1 / 2 < |p.2| := fun p hp =>
    saddleProfile_pos_iff.1 (lt_of_le_of_lt (by positivity) (show 4 * p.1 ^ 2 < _ from hp))
  have habs : ∀ p : ℝ × ℝ, 0 < ε * p.2 → |p.2| = ε * p.2 := fun p h => by
    rcases hε with rfl | rfl <;> rw [← abs_of_pos h] <;> simp
  refine contractibleSpace_of_segments (f := fun p => (0, p.2)) (by fun_prop)
    (c := (0, ε * (3 / 4))) ⟨?_, ?_⟩ ?_ ?_
  · change 4 * (0 : ℝ) ^ 2 < saddleProfile (ε * (3 / 4))
    rw [saddleProfile_eq_one (by rcases hε with rfl | rfl <;> norm_num)]
    norm_num
  · rcases hε with rfl | rfl <;> norm_num
  · rintro p ⟨hp, hp'⟩ q ⟨a, b, ha, hb, hab, rfl⟩
    have h2 : (a • p + b • ((0 : ℝ), p.2)).2 = p.2 := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [← add_mul, hab, one_mul]
    refine ⟨?_, by rwa [mem_ofPred_eq, h2]⟩
    change 4 * (a • p + b • ((0 : ℝ), p.2)).1 ^ 2 < saddleProfile _
    rw [h2]
    refine lt_of_le_of_lt ?_ (show 4 * p.1 ^ 2 < saddleProfile p.2 from hp)
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 1 - a by linarith) (show 0 ≤ 1 + a by linarith))
      (sq_nonneg p.1)]
  · rintro p ⟨hp, hp'⟩ q ⟨a, b, ha, hb, hab, rfl⟩
    have h1 := habs p hp'.1
    have hl := hlow p hp
    rw [h1] at hl
    have hy : ε * (a • ((0 : ℝ), p.2) + b • ((0 : ℝ), ε * (3 / 4))).2 =
        a * (ε * p.2) + b * (3 / 4) := by
      rcases hε with rfl | rfl
      · simp
      · simp
        ring
    have hb' : ε * (a • ((0 : ℝ), p.2) + b • ((0 : ℝ), ε * (3 / 4))).2 ∈ Ioo (1 / 2 : ℝ) 1 := by
      rw [hy]
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_mul, zero_add, show b = 1 by linarith]
        norm_num
      · constructor <;>
          nlinarith [mul_lt_mul_of_pos_left hl ha', mul_lt_mul_of_pos_left hp'.2 ha']
    refine ⟨?_, ⟨lt_trans (by norm_num) hb'.1, hb'.2⟩⟩
    change 4 * (a • ((0 : ℝ), p.2) + b • ((0 : ℝ), ε * (3 / 4))).1 ^ 2 < saddleProfile _
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
    rw [sq, zero_mul, mul_zero, saddleProfile_pos_iff]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hb'
    exact lt_of_lt_of_le hb'.1 (by
      rcases hε with rfl | rfl <;> [exact (one_mul _).trans_le (le_abs_self _);
      exact (neg_one_mul _).trans_le (neg_le_abs _)])

/-- The part between the turns within the window `|x| < 1` is contractible. -/
theorem contractibleSpace_bridge :
    ContractibleSpace ↥(betweenTurns ∩ {p | |p.1| < 1}) := by
  refine contractibleSpace_of_segments (f := fun p => (p.1, 0)) (by fun_prop) (c := (0, 0))
    ⟨?_, by simp⟩ ?_ ?_
  · change saddleProfile (0 : ℝ) < 4 * (0 : ℝ) ^ 2
    rw [saddleProfile_zero]
    norm_num
  · rintro p ⟨hp, hp'⟩ q ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : (a • p + b • (p.1, (0 : ℝ))).1 = p.1 := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [← add_mul, hab, one_mul]
    refine ⟨?_, by rwa [mem_ofPred_eq, h1]⟩
    change saddleProfile _ < 4 * _ ^ 2
    rw [h1]
    refine lt_of_le_of_lt (saddleProfile_mono ?_) hp
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 1 - a by linarith) (show 0 ≤ 1 + a by linarith))
      (sq_nonneg p.2)]
  · rintro p ⟨-, hp'⟩ q ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨?_, ?_⟩
    · change saddleProfile _ < 4 * _ ^ 2
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, saddleProfile_zero]
      linarith [sq_nonneg (a • (p.1, (0 : ℝ)) + b • ((0 : ℝ), (0 : ℝ))).1]
    · simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero,
        abs_mul, abs_of_nonneg ha]
      rcases ha.eq_or_lt with rfl | ha'
      · simp
      · exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (by linarith)) hp'

/-- The middle part is compact. -/
theorem isCompact_core : IsCompact core := by
  refine (isCompact_Icc (a := ((-1 : ℝ), (-1 : ℝ))) (b := (1, 1))).of_isClosed_subset ?_ ?_
  · exact ((isClosed_le (continuous_saddleProfile.comp continuous_snd)
      (continuous_const.mul (continuous_fst.pow 2))).inter
      (isClosed_le (continuous_const.mul (continuous_fst.pow 2)) continuous_const)).inter
      (isClosed_le continuous_snd.abs continuous_const)
  · rintro ⟨x, y⟩ ⟨⟨-, hx : 4 * x ^ 2 ≤ 1⟩, hy : |y| ≤ 1⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hy
    exact ⟨⟨by nlinarith, h1⟩, ⟨by nlinarith, h2⟩⟩

/-- The strip less the middle part is the half strips inside the turns. -/
theorem strip_diff_core : strip \ core = insideTurns := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx : 4 * x ^ 2 < 1, hc⟩
    change 4 * x ^ 2 < saddleProfile y
    by_contra hle
    refine hc ⟨⟨not_lt.1 hle, hx.le⟩, show |y| ≤ 1 from ?_⟩
    by_contra hy
    rw [saddleProfile_eq_one (by linarith [not_le.1 hy])] at hle
    exact hle hx
  · intro (h : 4 * x ^ 2 < saddleProfile y)
    exact ⟨h.trans_le (saddleProfile_le_one y), fun hc =>
      (show saddleProfile y ≤ 4 * x ^ 2 from hc.1.1).not_gt h⟩

variable {X : Type} [TopologicalSpace X] {w : ℝ × ℝ → X}

/-- The image of a contractible set has Euler characteristic one. -/
theorem hasEulerChar_image (hw : IsEmbedding w) (S : Set (ℝ × ℝ)) [ContractibleSpace S] :
    HasEulerChar ↥(w '' S) 1 :=
  hasEulerChar_of_contractible.of_homeomorph
    ((hw.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe])))

/-- The strip without its middle part: one more. -/
theorem hasEulerChar_diff_core [T2Space X] (hw : IsOpenEmbedding w) {A : Set X} (hA : IsOpen A)
    (hAw : A ∩ range w = w '' strip) {a : ℤ} (ha : HasEulerChar A a) :
    HasEulerChar ↥(A \ w '' core) (a + 1) := by
  set U := A \ w '' core
  have hU : IsOpen U := hA.sdiff (isCompact_core.image hw.continuous).isClosed
  set M : Set (ℝ × ℝ) := strip ∩ {p | |p.2| < 1}
  set V := w '' M
  have hV : IsOpen V := hw.isOpenMap _ ((isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const))
  have hsub : w '' strip ⊆ A := hAw ▸ inter_subset_left
  set N : ℝ → Set (ℝ × ℝ) := fun ε => insideTurns ∩ {p | ε * p.2 ∈ Ioo (0 : ℝ) 1}
  have hN : ∀ ε, IsOpen (N ε) := fun ε =>
    (isOpen_lt (by fun_prop) (continuous_saddleProfile.comp continuous_snd)).inter
      (isOpen_Ioo.preimage (by fun_prop))
  have hI : U ∩ V = w '' N 1 ∪ w '' N (-1) := by
    rw [← image_union]
    ext x
    constructor
    · rintro ⟨⟨-, hc⟩, ⟨p, ⟨hp, hp2⟩, rfl⟩⟩
      have hin : p ∈ insideTurns :=
        strip_diff_core ▸ ⟨hp, fun h => hc ⟨p, h, rfl⟩⟩
      have hy : 1 / 2 < |p.2| := saddleProfile_pos_iff.1
        (lt_of_le_of_lt (by positivity) (show 4 * p.1 ^ 2 < saddleProfile p.2 from hin))
      refine ⟨p, ?_, rfl⟩
      simp only [mem_ofPred_eq] at hp2
      rcases le_or_gt 0 p.2 with h | h
      · rw [abs_of_nonneg h] at hy hp2
        exact .inl ⟨hin, by simp only [mem_ofPred_eq, one_mul, mem_Ioo]; constructor <;> linarith⟩
      · have e := abs_of_neg h
        rw [e] at hy hp2
        exact .inr ⟨hin, by
          simp only [mem_ofPred_eq, neg_mul, one_mul, mem_Ioo]; constructor <;> linarith⟩
    · rintro ⟨p, hp, rfl⟩
      have hin : p ∈ insideTurns := hp.elim (fun h => h.1) fun h => h.1
      have hp' := strip_diff_core.symm ▸ hin
      have hy : |p.2| < 1 := by
        rcases hp with ⟨-, h⟩ | ⟨-, h⟩ <;> simp only [mem_ofPred_eq, mem_Ioo] at h <;>
          rw [abs_lt] <;> constructor <;> linarith [h.1, h.2]
      exact ⟨⟨hsub ⟨p, hp'.1, rfl⟩, fun h => hp'.2 (hw.injective.mem_set_image.1 h)⟩,
        p, ⟨hp'.1, hy⟩, rfl⟩
  have := contractibleSpace_halfStrip (Or.inl rfl : (1 : ℝ) = 1 ∨ _)
  have := contractibleSpace_halfStrip (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
  have : ContractibleSpace M := by
    have e : M = Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioo (-1 : ℝ) 1 := by
      ext p
      simp only [M, strip, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioo, abs_lt]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨by nlinarith, by nlinarith⟩, h2⟩,
        fun ⟨⟨h1, h1'⟩, h2⟩ => ⟨by nlinarith, h2⟩⟩
    rw [e]
    exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).contractibleSpace ⟨(0, 0), by norm_num⟩
  have hc2 : HasEulerChar ↥(U ∩ V) 2 := by
    rw [hI]
    refine (hasEulerChar_image hw.isEmbedding (N 1)).union (hw.isOpenMap _ (hN _))
      (hw.isOpenMap _ (hN _)) ((disjoint_image_iff hw.injective).2 (disjoint_left.2 ?_))
      (hasEulerChar_image hw.isEmbedding (N (-1)))
    rintro p ⟨-, h⟩ ⟨-, h'⟩
    simp only [mem_ofPred_eq, mem_Ioo] at h h'
    linarith [h.1, h'.1]
  have hAUV : A = U ∪ V := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset sdiff_subset
      ((image_mono inter_subset_left).trans hsub))
    by_cases hc : x ∈ w '' core
    · obtain ⟨p, hp, rfl⟩ := hc
      obtain ⟨q, hq, hqp⟩ := hAw.subset ⟨hx, ⟨p, rfl⟩⟩
      obtain rfl := hw.injective hqp
      refine .inr ⟨q, ⟨hq, show |q.2| < 1 from ?_⟩, rfl⟩
      by_contra hy
      refine (show saddleProfile q.2 ≤ 4 * q.1 ^ 2 from hp.1.1).not_gt ?_
      rw [saddleProfile_eq_one (by linarith [not_lt.1 hy])]
      exact hq
    · exact .inl ⟨hx, hc⟩
  obtain ⟨u, v, hu, hv, huv⟩ := ha.exists_split hU hV hAUV.le
    (hc2.of_homeomorph (Homeomorph.setCongr (inter_eq_right.2
      (hAUV ▸ inter_subset_left.trans subset_union_left)).symm))
  rw [inter_eq_right.2 (hAUV ▸ subset_union_left : U ⊆ A)] at hu
  rw [inter_eq_right.2 (hAUV ▸ subset_union_right : V ⊆ A)] at hv
  obtain rfl := hv.unique (hasEulerChar_image hw.isEmbedding M)
  rwa [show a + 1 = u by omega]

/-- The outer half planes with the middle part: one less. -/
theorem hasEulerChar_union_bridge (hw : IsOpenEmbedding w) {A : Set X} (hA : IsOpen A)
    (hAw : A ∩ range w = w '' outside) {a : ℤ} (ha : HasEulerChar A a) :
    HasEulerChar ↥(A ∪ w '' betweenTurns) (a - 1) := by
  set B : Set (ℝ × ℝ) := betweenTurns ∩ {p | |p.1| < 1}
  have hbt : IsOpen betweenTurns :=
    isOpen_lt (continuous_saddleProfile.comp continuous_snd) (by fun_prop)
  have hB : IsOpen B := hbt.inter (isOpen_lt (by fun_prop) continuous_const)
  have hout : outside ⊆ betweenTurns := fun p (hp : 1 < 4 * p.1 ^ 2) =>
    show saddleProfile p.2 < 4 * p.1 ^ 2 from lt_of_le_of_lt (saddleProfile_le_one _) hp
  have hsub : w '' outside ⊆ A := hAw ▸ inter_subset_left
  have heq : A ∪ w '' betweenTurns = A ∪ w '' B := by
    refine Subset.antisymm (union_subset subset_union_left ?_)
      (union_subset_union_right _ (image_mono inter_subset_left))
    rintro _ ⟨p, hp, rfl⟩
    by_cases h : |p.1| < 1
    · exact .inr ⟨p, ⟨hp, h⟩, rfl⟩
    · exact .inl (hsub ⟨p, show 1 < 4 * p.1 ^ 2 by nlinarith [sq_abs p.1, not_lt.1 h], rfl⟩)
  set R : ℝ → Set (ℝ × ℝ) := fun ε => {p | ε * p.1 ∈ Ioo (1 / 2 : ℝ) 1}
  have hI : A ∩ w '' B = w '' R 1 ∪ w '' R (-1) := by
    rw [← image_union]
    ext x
    constructor
    · rintro ⟨hx, p, ⟨-, hp⟩, rfl⟩
      obtain ⟨q, hq, hqp⟩ := hAw.subset ⟨hx, ⟨p, rfl⟩⟩
      obtain rfl := hw.injective hqp
      refine ⟨q, ?_, rfl⟩
      simp only [outside, mem_ofPred_eq] at hq hp
      obtain ⟨h1, h2⟩ := abs_lt.1 hp
      rcases le_or_gt 0 q.1 with h | h
      · exact .inl (show 1 * q.1 ∈ Ioo (1 / 2 : ℝ) 1 by constructor <;> nlinarith)
      · exact .inr (show -1 * q.1 ∈ Ioo (1 / 2 : ℝ) 1 by constructor <;> nlinarith)
    · rintro ⟨p, hp, rfl⟩
      have h : 1 / 2 < |p.1| ∧ |p.1| < 1 := by
        rcases hp with h | h <;> simp only [R, mem_ofPred_eq, mem_Ioo] at h
        · rw [one_mul] at h
          rwa [abs_of_pos (by linarith [h.1])]
        · rw [neg_one_mul] at h
          rwa [abs_of_neg (by linarith [h.1])]
      have ho : p ∈ outside := show 1 < 4 * p.1 ^ 2 by nlinarith [sq_abs p.1]
      exact ⟨hsub ⟨p, ho, rfl⟩, p, ⟨hout ho, h.2⟩, rfl⟩
  have := contractibleSpace_bridge
  have hR : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → IsOpen (R ε) ∧ ContractibleSpace (R ε) := fun ε hε => by
    refine ⟨isOpen_Ioo.preimage (by fun_prop), Convex.contractibleSpace ?_ ⟨(ε * (3 / 4), 0), ?_⟩⟩
    · exact (convex_Ioo _ _).linear_preimage (ε • LinearMap.fst ℝ ℝ ℝ)
    · rcases hε with rfl | rfl <;> norm_num [R]
  obtain ⟨h1o, h1c⟩ := hR 1 (.inl rfl)
  obtain ⟨h2o, h2c⟩ := hR (-1) (.inr rfl)
  have hc2 : HasEulerChar ↥(A ∩ w '' B) 2 := by
    rw [hI]
    refine (hasEulerChar_image hw.isEmbedding (R 1)).union (hw.isOpenMap _ h1o)
      (hw.isOpenMap _ h2o) ((disjoint_image_iff hw.injective).2 (disjoint_left.2 ?_))
      (hasEulerChar_image hw.isEmbedding (R (-1)))
    intro p h h'
    simp only [R, mem_ofPred_eq, mem_Ioo] at h h'
    linarith [h.1, h'.1]
  rw [heq, show a - 1 = a + 1 - 2 by ring]
  exact ha.union_of_inter hA (hw.isOpenMap _ hB) (hasEulerChar_image hw.isEmbedding B) hc2

end Canon.Saddle

end
