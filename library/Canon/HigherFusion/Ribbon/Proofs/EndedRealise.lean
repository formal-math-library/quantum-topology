import Canon.Lemmas.HigherFusion.Ribbon.LineEnds
import Canon.HigherFusion.Ribbon.Proofs.LongTangle
import Canon.Lemmas.Tangle.FramedNormalForm
import Canon.Lemmas.Tangle.FramedStraighten
import Canon.Lemmas.Tangle.ProductClass
import Canon.Lemmas.Tangle.ProductUnit
import Canon.Lemmas.Tangle.ProductFreeIsotopy

/-!
# Every morphism is the class of a family with straightened ends

A class of framed tangles between the words of two configurations on the line has a member in the
unit box with the points of the configurations as end points, straight vertical ends and the
standard framing below the height `1/4` and above `3/4`.  Its long tangle is a family that does not
depend on the parameter, is the vertical lines next to the faces and has the given class.

## Main results

* `HigherFusion.Ribbon.exists_member_line`: members over the line.
* `HigherFusion.Ribbon.exists_isEndsClass_line`: every morphism is realised.
-/

open Set Filter Topology Function TangleB
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace HigherFusion.Ribbon

variable {m n a c : ℕ}

/-- The end points on a face with their signs are carried onto the points of a configuration on
the line with the same word by an increasing diffeomorphism that fixes the sides. -/
theorem exists_diffeo_face (T : TangleB a c) (hw : T.width = 1) (top : Bool) {P : PointConfig m}
    (hP : P.IsLine) (h : T.faceWord top = hP.straightening.word) :
    ∃ g : ℝ → ℝ, IsIncrDiffeo g ∧ g 0 = 0 ∧ g 1 = 1 ∧ ∀ x s,
      (∃ i x', T.arc i (if s = top then 0 else 1) = (x', 0, if top = true then T.height else 0) ∧
          g x' = x) ↔
        (x, s) ∈ linePairs (fun i => (P.point i).1) P.speed := by
  obtain ⟨L, hs, hm, hword⟩ := T.exists_list_faceWord_eq_map_snd top
  set Q := linePairs (fun i => (P.point i).1) P.speed
  have hQ : Q.Pairwise fun p q => p.1 < q.1 := pairwise_linePairs fun i j e =>
    P.point_injective (Prod.ext e ((hP i).1.trans (hP j).1.symm))
  have hsnd : L.map Prod.snd = Q.map Prod.snd := by
    rw [← hword, h, hP.word_straightening]
    rfl
  have hlen : L.length = Q.length := by simpa using congrArg List.length hsnd
  have hposL : ∀ p ∈ L, 0 < p.1 ∧ p.1 < T.width := fun p hp => by
    obtain ⟨i, hi⟩ := (hm p.1 p.2).1 hp
    exact T.fst_mem_Ioo_of_arc_eq hi
  have hposQ : ∀ p ∈ Q, 0 < p.1 ∧ p.1 < 1 := fun p hp => by
    obtain ⟨i, rfl⟩ := mem_linePairs.1 hp
    exact (P.point_mem i).1
  obtain ⟨g, hg, hg0, hgm⟩ := exists_isIncrDiffeo_map_eq (L.map Prod.fst ++ [T.width])
    (Q.map Prod.fst ++ [1]) 0 (by simp [hlen]) (pairwise_cons_map_fst_append T.width_pos hs hposL)
    (pairwise_cons_map_fst_append one_pos hQ hposQ)
  rw [List.map_append] at hgm
  obtain ⟨e1, e2⟩ := List.append_inj hgm (by simp [hlen])
  have hg1 : g 1 = 1 := by simpa [hw] using e2
  have hL : Q = L.map fun p => (g p.1, p.2) := by
    have z : List.zip (Q.map Prod.fst) (Q.map Prod.snd) = Q := by
      rw [List.zip_map']
      simp
    rw [← z, ← e1, ← hsnd, List.map_map, List.zip_map']
    rfl
  refine ⟨g, hg, hg0 0 le_rfl, hg1, fun x s => ?_⟩
  rw [hL, List.mem_map]
  constructor
  · rintro ⟨i, x', hi, rfl⟩
    exact ⟨(x', s), (hm x' s).2 ⟨i, hi⟩, rfl⟩
  · rintro ⟨⟨x', s'⟩, hp, e⟩
    obtain ⟨ex, rfl⟩ := Prod.mk.inj e
    obtain ⟨i, hi⟩ := (hm x' s').1 hp
    exact ⟨i, x', hi, ex⟩

/-- The end points on a face are the points of the configuration, with its signs. -/
def HasLineFace (T : TangleB a c) (top : Bool) (P : PointConfig m) : Prop :=
  ∀ x s, (∃ i, T.arc i (if s = top then 0 else 1) = (x, 0, if top = true then T.height else 0)) ↔
    (x, s) ∈ linePairs (fun i => (P.point i).1) P.speed

/-- On such a face the oriented image is vertical with the signs of the speeds. -/
theorem HasLineFace.mem_orientedCarrier {T : TangleB a c} {top : Bool} {P : PointConfig m}
    (hF : HasLineFace T top P) (hs : T.HasStraightEnds) (hv : T.HasVerticalEnds) (x : ℝ)
    (u : ℝ × ℝ × ℝ) :
    ((x, 0, if top = true then T.height else 0), u) ∈ T.orientedCarrier ↔
      ∃ i, x = (P.point i).1 ∧ ∃ k : ℝ, 0 < k ∧ u = (0, 0, k * P.speed i) := by
  set z := (if top = true then T.height else 0) with hz
  have hz' : ((x, 0, z) : ℝ × ℝ × ℝ).2.2 = 0 ∨ ((x, 0, z) : ℝ × ℝ × ℝ).2.2 = T.height := by
    cases top <;> simp [z]
  rw [T.mem_orientedCarrier_face_iff hz']
  have hd : ∀ i t, (t = 0 ∨ t = 1) → deriv (T.arc i) t = (0, 0, (deriv (T.arc i) t).2.2) := by
    rintro i t (rfl | rfl)
    · exact Prod.ext (hv.deriv_ends i).1.1 (Prod.ext (hv.deriv_ends i).1.2 rfl)
    · exact Prod.ext (hv.deriv_ends i).2.1 (Prod.ext (hv.deriv_ends i).2.2 rfl)
  have key : ∀ i (s : Bool), T.arc i (if s = top then 0 else 1) = (x, 0, z) → ∀ j,
      s = decide (P.speed j < 0) →
        0 < P.speed j * (deriv (T.arc i) (if s = top then 0 else 1)).2.2 := by
    intro i s e j hj
    obtain ⟨d00, d01, d10, d11⟩ := hs.deriv_snd_snd i
    have hzz : (T.arc i (if s = top then 0 else 1)).2.2 = z := by rw [e]
    rcases (P.speed_ne j).lt_or_gt with h | h
    · obtain rfl : s = true := by simp [hj, h]
      cases top <;> simp [z] at hzz ⊢
      · exact mul_pos_of_neg_of_neg h (d10 hzz)
      · exact mul_pos_of_neg_of_neg h (d01 hzz)
    · obtain rfl : s = false := by simp [hj, h.le]
      cases top <;> simp [z] at hzz ⊢
      · exact mul_pos h (d00 hzz)
      · exact mul_pos h (d11 hzz)
  constructor
  · rintro ⟨i, t, ht, e, k, hk, rfl⟩
    obtain ⟨s, hst⟩ : ∃ s : Bool, (if s = top then (0 : ℝ) else 1) = t := by
      rcases ht with rfl | rfl
      · exact ⟨top, by simp⟩
      · exact ⟨!top, by cases top <;> simp⟩
    obtain ⟨j, hj⟩ := mem_linePairs.1 ((hF x s).1 ⟨i, by rw [hst]; exact e⟩)
    obtain ⟨hx, hsj⟩ := Prod.mk.inj hj
    have hpos := key i s (by rw [hst]; exact e) j hsj
    rw [hst] at hpos
    refine ⟨j, hx, k * (deriv (T.arc i) t).2.2 / P.speed j, ?_, ?_⟩
    · rw [mul_div_assoc]
      refine mul_pos hk ?_
      rcases (P.speed_ne j).lt_or_gt with h | h
      · exact div_pos_of_neg_of_neg (by nlinarith) h
      · exact div_pos (by nlinarith) h
    · rw [hd i t ht, div_mul_cancel₀ _ (P.speed_ne j)]
      simp
  · rintro ⟨j, hx, k, hk, rfl⟩
    obtain ⟨i, hi⟩ := (hF x (decide (P.speed j < 0))).2 (mem_linePairs.2 ⟨j, by rw [hx]⟩)
    set t : ℝ := if decide (P.speed j < 0) = top then 0 else 1 with ht
    have ht' : t = 0 ∨ t = 1 := ite_zero_one_eq _
    have hpos := key i _ hi j rfl
    rw [← ht] at hpos
    refine ⟨i, t, ht', hi, k * P.speed j / (deriv (T.arc i) t).2.2, ?_, ?_⟩
    · rw [mul_div_assoc]
      refine mul_pos hk ?_
      rcases (P.speed_ne j).lt_or_gt with h | h
      · exact div_pos_of_neg_of_neg h (by nlinarith)
      · exact div_pos h (by nlinarith)
    · have hne : (deriv (T.arc i) t).2.2 ≠ 0 := fun e => by simp [e] at hpos
      conv_rhs => rw [hd i t ht']
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, div_mul_cancel₀ _ hne]

/-- **Members over the line.**  A class between the words of two configurations on the line has a
member in the unit box with their points as end points, straight vertical ends and the standard
framing below `1/4` and above `3/4`, where it consists of vertical segments. -/
theorem exists_member_line {P₀ : PointConfig m} {P₁ : PointConfig n} (h₀ : P₀.IsLine)
    (h₁ : P₁.IsLine) (f : FramedHom h₀.straightening.word h₁.straightening.word) :
    ∃ (a c : ℕ) (T : FramedTangleB a c), f.IsClassOf T ∧ T.width = 1 ∧ T.height = 1 ∧
      T.toTangleB.HasStraightEnds ∧ T.toTangleB.HasVerticalEnds ∧
      HasLineFace T.toTangleB false P₀ ∧ HasLineFace T.toTangleB true P₁ ∧
      ∀ top : Bool, ∀ z : ℝ, z = (if top = true then 1 else 0) →
        (∀ x u ζ, ((x, 0, z), u) ∈ T.orientedCarrier → ζ ∈ Icc (0 : ℝ) 1 → |ζ - z| < 1 / 4 →
          ∃ k : ℝ, 0 < k ∧ ((x, 0, ζ), k • u) ∈ T.orientedCarrier) ∧
        (∀ q u, (q, u) ∈ T.orientedCarrier → |q.2.2 - z| < 1 / 4 →
          q.2.1 = 0 ∧ ∃ k : ℝ, 0 < k ∧ ((q.1, 0, z), k • u) ∈ T.orientedCarrier) ∧
        ∀ q ∈ T.framing, |q.1.2.2 - z| < 1 / 4 → q.2 = (0, -1, 0) := by
  obtain ⟨a, c, T₀, hT₀⟩ := f.exists_isClassOf
  -- the unit box
  have hlin : ∀ {w : ℝ}, 0 < w → IsIncrDiffeo fun t : ℝ => t / w := fun {w} hw =>
    ⟨contDiff_id.div_const w, fun t => by simpa using hw,
      fun y => ⟨y * w, mul_div_cancel_right₀ y hw.ne'⟩⟩
  set T₁ := T₀.rescale (fun t => t / T₀.width) (fun t => t / T₀.height) (hlin T₀.width_pos)
    (hlin T₀.height_pos) (zero_div _) (zero_div _)
  have w₁ : T₁.width = 1 := div_self T₀.width_pos.ne'
  have z₁ : T₁.height = 1 := div_self T₀.height_pos.ne'
  have c₁ : f.IsClassOf T₁ := hT₀.of_freeEndIsotopic
    (FramedTangleB.isRescaling_rescale T₀ _ _ _ _).isotopic.freeEndIsotopic
  -- the normal form
  obtain ⟨T₂, i₂, v₂, b₂⟩ := T₁.exists_fixedEndIsotopic_normal
  have w₂ : T₂.width = 1 := i₂.toTangleB.width_eq.symm.trans w₁
  have z₂ : T₂.height = 1 := i₂.toTangleB.height_eq.symm.trans z₁
  have c₂ : f.IsClassOf T₂ := c₁.of_freeEndIsotopic i₂.isotopic.freeEndIsotopic
  -- the end points
  obtain ⟨g₀, hg₀, g₀0, g₀1, hg₀m⟩ := exists_diffeo_face T₂.toTangleB w₂ false h₀ c₂.1.1
  obtain ⟨g₁, hg₁, g₁0, g₁1, hg₁m⟩ := exists_diffeo_face T₂.toTangleB w₂ true h₁ c₂.1.2
  let r : ℝ → ℝ := fun y => g₁ (invFun g₀ y)
  have hr : IsIncrDiffeo r := hg₁.comp hg₀.invFun
  have hr0 : r 0 = 0 := by
    show g₁ (invFun g₀ 0) = 0
    conv_lhs => rw [← g₀0, hg₀.invFun_apply]
    exact g₁0
  have hr1 : r 1 = 1 := by
    show g₁ (invFun g₀ 1) = 1
    conv_lhs => rw [← g₀1, hg₀.invFun_apply]
    exact g₁1
  let σ : ℝ → ℝ := fun z => Real.smoothTransition (3 * z - 1)
  let χ : ℝ × ℝ → ℝ := fun p => g₀ p.1 + σ p.2 * (r (g₀ p.1) - g₀ p.1)
  have hχ : IsXShear χ T₂.width :=
    ⟨(hg₀.contDiff.comp contDiff_fst).add ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_snd).sub contDiff_const)).mul
        ((hr.contDiff.comp (hg₀.contDiff.comp contDiff_fst)).sub
          (hg₀.contDiff.comp contDiff_fst))),
      fun z => ((hr.lerp_id (Real.smoothTransition.nonneg (3 * z - 1))
        (Real.smoothTransition.le_one (3 * z - 1))).comp hg₀ :
          IsIncrDiffeo fun x => g₀ x +
            Real.smoothTransition (3 * z - 1) * (r (g₀ x) - g₀ x)),
      fun z => by simp [χ, g₀0, hr0], fun z => by simp [χ, w₂, g₀1, hr1]⟩
  have hlo : ∀ x z, z ≤ (1 / 3 : ℝ) → χ (x, z) = g₀ x := fun x z hz => by
    simp [χ, σ, Real.smoothTransition.zero_of_nonpos (show 3 * z - 1 ≤ 0 by linarith)]
  have hhi : ∀ x z, (2 / 3 : ℝ) ≤ z → χ (x, z) = g₁ x := fun x z hz => by
    simp [χ, σ, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * z - 1 by linarith), r,
      hg₀.invFun_apply]
  set T₃ := T₂.xShear χ hχ
  have w₃ : T₃.width = 1 := w₂
  have z₃ : T₃.height = 1 := z₂
  have c₃ : f.IsClassOf T₃ :=
    c₂.of_freeEndIsotopic (FramedTangleB.freeEndIsotopic_xShear T₂ hχ)
  have v₃ : T₃.toTangleB.HasVerticalEnds := v₂.xShear hχ (δ := 1 / 3) (by norm_num)
    (fun x z hz => (hlo x z hz).trans (hlo x 0 (by norm_num)).symm)
    fun x z hz => by
      rw [z₂] at hz ⊢
      exact (hhi x z (by linarith)).trans (hhi x 1 (by norm_num)).symm
  have b₃ : T₃.HasBlackboardEnds := b₂.xShear hχ
  obtain ⟨F₀, F₁⟩ : HasLineFace T₃.toTangleB false P₀ ∧ HasLineFace T₃.toTangleB true P₁ := by
    constructor <;> intro x s
    · refine Iff.trans ⟨?_, ?_⟩ (hg₀m x s)
      · rintro ⟨i, hi⟩
        have e : xShearMap χ (T₂.arc i (if s = false then 0 else 1)) = (x, 0, 0) := hi
        have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
        have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
        refine ⟨i, (T₂.arc i (if s = false then 0 else 1)).1, Prod.ext rfl (Prod.ext hy hz), ?_⟩
        have hx := congrArg Prod.fst e
        simp only [xShearMap] at hx hz
        rwa [hz, hlo _ 0 (by norm_num)] at hx
      · rintro ⟨i, x', hi, rfl⟩
        refine ⟨i, ?_⟩
        show xShearMap χ (T₂.arc i (if s = false then 0 else 1)) = (g₀ x', 0, 0)
        rw [hi]
        simp [xShearMap, hlo x' 0 (by norm_num)]
    · refine Iff.trans ⟨?_, ?_⟩ (hg₁m x s)
      · rintro ⟨i, hi⟩
        have e : xShearMap χ (T₂.arc i (if s = true then 0 else 1)) =
            (x, 0, if true = true then T₂.height else 0) := hi
        have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
        have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
        refine ⟨i, (T₂.arc i (if s = true then 0 else 1)).1, Prod.ext rfl (Prod.ext hy hz), ?_⟩
        have hx := congrArg Prod.fst e
        simp only [xShearMap, if_true] at hx hz
        rwa [hz, z₂, hhi _ 1 (by norm_num)] at hx
      · rintro ⟨i, x', hi, rfl⟩
        refine ⟨i, ?_⟩
        show xShearMap χ (T₂.arc i (if s = true then 0 else 1)) = _
        rw [hi]
        simp [xShearMap, z₂, hhi x' 1 (by norm_num), show (T₂.xShear χ hχ).height = 1 from z₂, T₃]
  -- straight ends, then squeezing
  obtain ⟨T₄, r₄, s₄, v₄, b₄, e₄⟩ := T₃.exists_isReparam_hasStraightEnds v₃ b₃
  have z₄ : T₄.height = 1 := r₄.toTangleB.height_eq.symm.trans z₃
  have hde : ∀ i, ((deriv (T₄.arc i) 0).1 = 0 ∧ (deriv (T₄.arc i) 0).2.1 = 0) ∧
      (deriv (T₄.arc i) 1).1 = 0 ∧ (deriv (T₄.arc i) 1).2.1 = 0 := fun i => v₄.deriv_ends i
  obtain ⟨ε₀, hε₀, -, hA₀, hB₀⟩ :=
    s₄.exists_collar hde (z₀ := 0) (.inl rfl)
  obtain ⟨ε₁, hε₁, -, hA₁, hB₁⟩ :=
    s₄.exists_collar hde (z₀ := T₄.height) (.inr rfl)
  obtain ⟨ρ', hρ', hC⟩ := b₄.exists_pos_forall_mem_framing
  rw [z₄] at hA₁ hB₁ hC
  obtain ⟨ρ, hρ, hρ0, hρ1, hρ2, hρ3⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε₀ ∧ ρ ≤ ε₁ ∧ ρ ≤ ρ' ∧ ρ < 1 / 2 :=
    ⟨min (min ε₀ ε₁) (min ρ' (1 / 3)), lt_min (lt_min hε₀ hε₁) (lt_min hρ' (by norm_num)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)⟩
  obtain ⟨g, hg, hg0, hgm⟩ := exists_isIncrDiffeo_map_eq [ρ, 1 - ρ, 1] [1 / 4, 3 / 4, 1] 0 rfl
    (by simp [List.pairwise_cons]; refine ⟨?_, ?_, ?_⟩ <;> (repeat' constructor) <;> linarith)
    (by norm_num [List.pairwise_cons])
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hgm
  obtain ⟨gρ, gρ', g1⟩ := hgm
  set T₅ := T₄.rescale (fun t => t) g isIncrDiffeo_id hg rfl (hg0 0 le_rfl)
  have z₅ : T₅.height = 1 := by
    show g T₄.height = 1
    rw [z₄, g1]
  have v₅ : T₅.toTangleB.HasVerticalEnds := v₄.rescale isIncrDiffeo_id hg rfl (hg0 0 le_rfl)
  have b₅ : T₅.HasBlackboardEnds := b₄.rescale isIncrDiffeo_id hg rfl (hg0 0 le_rfl)
  obtain ⟨T, r₆, s₆, v₆, -, e₆⟩ := T₅.exists_isReparam_hasStraightEnds v₅ b₅
  have hoC : T.orientedCarrier = _ :=
    r₆.toTangleB.orientedCarrier_eq.trans
      (TangleB.orientedCarrier_rescale T₄.toTangleB isIncrDiffeo_id hg rfl (hg0 0 le_rfl))
  have hfr : T.framing = _ :=
    r₆.framing_eq.symm.trans
      (T₄.framing_rescale isIncrDiffeo_id hg rfl (hg0 0 le_rfl))
  have hid : ∀ x : ℝ, deriv (fun x : ℝ => x) x = 1 := fun x => deriv_id x
  have hends : ∀ (i : Fin a) (t : ℝ), t = 0 ∨ t = 1 → T.arc i t = T₃.arc i t := by
    intro i t ht
    have h5 : T.arc i t = T₅.arc i t := by
      rcases ht with rfl | rfl
      exacts [(e₆ i).1, (e₆ i).2]
    have h4 : T₄.arc i t = T₃.arc i t := by
      rcases ht with rfl | rfl
      exacts [(e₄ i).1, (e₄ i).2]
    have hz : (T₄.arc i t).2.2 = 0 ∨ (T₄.arc i t).2.2 = 1 := by
      rcases ht with rfl | rfl
      exacts [z₄ ▸ (T₄.arc_zero_mem i).2.2.2, z₄ ▸ (T₄.arc_one_mem i).2.2.2]
    rw [h5]
    show ((T₄.arc i t).1, (T₄.arc i t).2.1, g (T₄.arc i t).2.2) = _
    rw [← h4]
    rcases hz with hz | hz <;> rw [hz]
    · rw [hg0 0 le_rfl]
      exact Prod.ext rfl (Prod.ext rfl hz.symm)
    · rw [g1]
      exact Prod.ext rfl (Prod.ext rfl hz.symm)
  have z₆ : T.height = 1 := r₆.toTangleB.height_eq.symm.trans z₅
  have hface : ∀ (top : Bool) {k : ℕ} (P : PointConfig k), HasLineFace T₃.toTangleB top P →
      HasLineFace T.toTangleB top P := by
    intro top k P hP x s
    refine Iff.trans (exists_congr fun i => ?_) (hP x s)
    rw [show T.toTangleB.arc i _ = T₃.toTangleB.arc i _ from hends i _ (ite_zero_one_eq _)]
    rw [show T.toTangleB.height = T₃.toTangleB.height from z₆.trans z₃.symm]
  refine ⟨a, c, T, ?_, ?_, z₆, s₆, v₆, hface _ _ F₀, hface _ _ F₁, fun top z hz => ?_⟩
  · exact ((c₃.of_freeEndIsotopic r₄.fixedEndIsotopic.isotopic.freeEndIsotopic).of_freeEndIsotopic
      (FramedTangleB.isRescaling_rescale T₄ _ _ _ _).isotopic.freeEndIsotopic).of_freeEndIsotopic
      r₆.fixedEndIsotopic.isotopic.freeEndIsotopic
  · exact r₆.toTangleB.width_eq.symm.trans (r₄.toTangleB.width_eq.symm.trans w₃)
  have hinv : ∀ ζ, g (invFun g ζ) = ζ := hg.apply_invFun
  -- the slab that is squeezed onto the quarter
  have hnear : ∀ ζ ∈ Icc (0 : ℝ) 1, |g ζ - z| < 1 / 4 → |ζ - z| < ρ := by
    intro ζ hζ h
    rw [abs_lt] at h ⊢
    cases top <;> simp at hz <;> subst hz
    · refine ⟨by linarith [hζ.1], ?_⟩
      by_contra hc
      have := hg.strictMono.monotone (show ρ ≤ ζ by linarith)
      linarith [gρ]
    · refine ⟨?_, by linarith [hζ.2]⟩
      by_contra hc
      have := hg.strictMono.monotone (show ζ ≤ 1 - ρ by linarith)
      linarith [gρ']
  have hgz : g z = z := by
    cases top <;> simp at hz <;> subst hz
    exacts [hg0 0 le_rfl, g1]
  have hA : ∀ x v ζ, ((x, 0, z), v) ∈ T₄.orientedCarrier → ζ ∈ Icc (0 : ℝ) 1 → |ζ - z| < ρ →
      ((x, 0, ζ), v) ∈ T₄.orientedCarrier := by
    intro x v ζ h hζ hn
    cases top <;> simp at hz <;> subst hz
    · exact hA₀ x v ζ h (z₄ ▸ hζ) (hn.trans_le hρ0)
    · exact hA₁ x v ζ h hζ (hn.trans_le hρ1)
  have hB : ∀ q u, (q, u) ∈ T₄.orientedCarrier → |q.2.2 - z| < ρ →
      q.2.1 = 0 ∧ ((q.1, 0, z), u) ∈ T₄.orientedCarrier := by
    intro q u h hn
    cases top <;> simp at hz <;> subst hz
    · exact hB₀ q u h (hn.trans_le hρ0)
    · exact hB₁ q u h (hn.trans_le hρ1)
  have hvert : ∀ x v, ((x, 0, z), v) ∈ T₄.orientedCarrier → v = (0, 0, v.2.2) := by
    intro x v h
    obtain ⟨i, t, ht, -, k, -, rfl⟩ := (T₄.toTangleB.mem_orientedCarrier_face_iff (by
      cases top <;> simp at hz <;> subst hz
      exacts [.inl rfl, .inr z₄.symm])).1 h
    rcases ht with rfl | rfl
    · simp [Prod.ext_iff, (hde i).1.1, (hde i).1.2]
    · simp [Prod.ext_iff, (hde i).2.1, (hde i).2.2]
  refine ⟨fun x u ζ h hζ hn => ?_, fun q u h hn => ?_, fun q h hn => ?_⟩
  · rw [hoC] at h
    obtain ⟨⟨⟨px, py, pz⟩, v⟩, hp, e⟩ := h
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl, hpz⟩, rfl⟩ := e
    obtain rfl : pz = z := hg.strictMono.injective (hpz.trans hgz.symm)
    have h01 : invFun g 0 = 0 ∧ invFun g 1 = 1 :=
      ⟨by conv_lhs => rw [← hg0 0 le_rfl, hg.invFun_apply],
        by conv_lhs => rw [← g1, hg.invFun_apply]⟩
    have hp' := hA px v (invFun g ζ) hp (hg.invFun.mem_Icc h01.1 h01.2 hζ)
      (hnear _ (hg.invFun.mem_Icc h01.1 h01.2 hζ) (by rwa [hinv]))
    refine ⟨deriv g (invFun g ζ) / deriv g pz, div_pos (hg.deriv_pos _) (hg.deriv_pos _), ?_⟩
    rw [hoC]
    refine ⟨_, hp', ?_⟩
    have hne := (hg.deriv_pos pz).ne'
    rw [hvert px v hp]
    simp only [hid, hinv, Prod.smul_mk, smul_eq_mul, mul_zero]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    field_simp
  · rw [hoC] at h
    obtain ⟨⟨p, v⟩, hp, e⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨hy, hp'⟩ := hB p v hp
      (hnear _ (z₄ ▸ T₄.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hp) hn)
    refine ⟨hy, deriv g z / deriv g p.2.2, div_pos (hg.deriv_pos _) (hg.deriv_pos _), ?_⟩
    rw [hoC]
    refine ⟨_, hp', ?_⟩
    have hne := (hg.deriv_pos p.2.2).ne'
    rw [hvert _ _ hp']
    simp only [hid, hgz, Prod.smul_mk, smul_eq_mul, mul_zero]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    field_simp
  · rw [hfr] at h
    obtain ⟨⟨p, v⟩, hp, rfl⟩ := h
    have hn' := abs_lt.1 (hnear _ (z₄ ▸ T₄.snd_snd_mem_Icc_of_mem_framing hp) hn)
    have hv : v = (0, -1, 0) := hC (p, v) hp (by
      cases top <;> simp at hz <;> subst hz
      · exact .inl (by simp only; linarith)
      · exact .inr (by simp only; linarith))
    simp [hv]

/-- The unit vector of a vertical vector. -/
theorem normalize_vertical {k s : ℝ} (hk : 0 < k) (hs : |s| = 1) :
    ‖toBox.symm (0, 0, k * s)‖⁻¹ • toBox.symm (0, 0, k * s) = s • toBox.symm (0, 0, 1) := by
  have e1 : ‖toBox.symm ((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, toBox]
  have e : ((0 : ℝ), (0 : ℝ), k * s) = (k * s) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
  rw [e, map_smul, norm_smul, e1, mul_one, Real.norm_eq_abs, abs_mul, hs, mul_one, abs_of_pos hk,
    smul_smul, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]

/-- **Every morphism is realised.**  Every class between the words of configurations on the line
with unit speeds is that of a family that does not depend on the parameter and is the vertical
lines over them next to the faces. -/
theorem exists_isEndsClass_line {P₀ : PointConfig m} {P₁ : PointConfig n} (h₀ : P₀.IsLine)
    (h₁ : P₁.IsLine) (s₀ : ∀ i, |P₀.speed i| = 1) (s₁ : ∀ i, |P₁.speed i| = 1)
    (f : FramedHom h₀.straightening.word h₁.straightening.word) :
    ∃ (M : Set (EuclideanThree × ℝ)) (v ν : EuclideanThree × ℝ → EuclideanThree),
      IsStill M v ν ∧ IsEndsClass M v ν h₀.straightening h₁.straightening 0 f := by
  obtain ⟨a, c, T, hcl, hw, hh, hs, hv, F₀, F₁, hprop⟩ := exists_member_line h₀ h₁ f
  obtain ⟨M, v, ν, hM, hst, hmem, hval⟩ := exists_isRawFamily_long hs hv hw hh
  set L := longCurve T.toTangleB with hL
  -- the long curves in the box are the tangle
  have hin : ∀ j t, (L j t).2.2 ∈ Icc (0 : ℝ) 1 →
      (L j t, deriv (L j) t) ∈ T.orientedCarrier ∧ (L j t, longFrame T j t) ∈ T.framing := by
    intro j t h
    induction j using Fin.addCases with
    | left i =>
      simp only [L, longCurve, longFrame, Fin.append_left] at h ⊢
      have ht := (height_longArc_mem hs hh hv i t).1 h
      rw [longArc_of_mem _ i ht, (deriv_longArc hs i t).2.1 ht, min_eq_right ht.2,
        max_eq_right ht.1]
      exact ⟨by simpa using T.toTangleB.mem_orientedCarrier_arc i ht one_pos,
        T.mem_framing_arc i ht⟩
    | right k =>
      simp only [L, longCurve, longFrame, Fin.append_right]
      exact ⟨by simpa using T.toTangleB.mem_orientedCarrier_circle k t one_pos,
        T.mem_framing_circle k t⟩
  have hcar : ∀ p ∈ T.carrier, p.2.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ j t, p = L j t := by
    rintro p (hp | hp)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact ⟨hh ▸ T.toTangleB.arc_snd_snd_mem_Icc i ht, Fin.castAdd c i, t,
        by simp [L, longCurve, longArc_of_mem _ i ht]⟩
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hp
      exact ⟨hh ▸ Ioo_subset_Icc_self (T.toTangleB.circle_snd_snd_mem_Ioo k t),
        Fin.natAdd a k, t, by simp [L, longCurve]⟩
  have hpres : IsPresentation T (slice M 0) 1 1 (fun x => v (x, 0)) fun x => ν (x, 0) := by
    have hpt : ∀ j t, (L j t).2.2 ∈ Icc (0 : ℝ) 1 →
        v (toBox.symm (L j t), 0) =
            ‖toBox.symm (deriv (L j) t)‖⁻¹ • toBox.symm (deriv (L j) t) ∧
          ν (toBox.symm (L j t), 0) = toBox.symm (longFrame T j t) := fun j t h =>
      hval j t _ 0 (toBox.apply_symm_apply _) (by
        rw [← toBox_snd_snd, toBox.apply_symm_apply]
        exact ⟨by linarith [h.1], by linarith [h.2]⟩)
    have hA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (L (Fin.castAdd c i) t).2.2 ∈ Icc (0 : ℝ) 1 ∧
        L (Fin.castAdd c i) t = T.arc i t ∧ deriv (L (Fin.castAdd c i)) t = deriv (T.arc i) t ∧
        longFrame T (Fin.castAdd c i) t = T.arcFrame i t := fun i t ht => by
      simp only [L, longCurve, longFrame, Fin.append_left]
      rw [longArc_of_mem _ i ht, (deriv_longArc hs i t).2.1 ht, min_eq_right ht.2,
        max_eq_right ht.1]
      exact ⟨hh ▸ T.toTangleB.arc_snd_snd_mem_Icc i ht, rfl, rfl, rfl⟩
    have hC : ∀ k t, (L (Fin.natAdd a k) t).2.2 ∈ Icc (0 : ℝ) 1 ∧
        L (Fin.natAdd a k) t = T.circle k t ∧
        deriv (L (Fin.natAdd a k)) t = deriv (T.circle k) t ∧
        longFrame T (Fin.natAdd a k) t = T.circleFrame k t := fun k t => by
      simp only [L, longCurve, longFrame, Fin.append_right]
      exact ⟨hh ▸ Ioo_subset_Icc_self (T.toTangleB.circle_snd_snd_mem_Ioo k t),
        trivial, trivial, trivial⟩
    have hfwd : ∀ w : EuclideanThree, w ≠ 0 → 0 < ⟪w, ‖w‖⁻¹ • w⟫ := fun w hw => by
      rw [real_inner_smul_right]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 hw)) (real_inner_self_pos.2 hw)
    refine ⟨hw, hh, Set.ext fun p => ⟨fun hp => ?_, ?_⟩, fun i t ht => ?_, fun k t => ?_,
      fun i t ht u hu => ?_, fun k t u hu => ?_⟩
    · obtain ⟨h, j, t, rfl⟩ := hcar p hp
      refine ⟨toBox.symm (L j t), ⟨(hmem _ 0).2 ⟨?_, j, t, toBox.apply_symm_apply _⟩, ?_⟩,
        toBox.apply_symm_apply _⟩
      all_goals simp only [mem_preimage, ← toBox_snd_snd, toBox.apply_symm_apply]
      · exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · exact h
    · rintro ⟨x, ⟨hx, hxh⟩, rfl⟩
      obtain ⟨-, j, t, e⟩ := (hmem x 0).1 hx
      have := (hin j t (by rw [← e]; exact hxh)).1
      rw [e, ← T.toTangleB.image_fst_orientedCarrier]
      exact ⟨_, this, rfl⟩
    · obtain ⟨h, e1, e2, -⟩ := hA i t ht
      rw [← e1, (hpt _ _ h).1, ← e2]
      exact hfwd _ fun h0 => deriv_longCurve_ne hs _ t (toBox.symm.injective (h0.trans
        (map_zero _).symm))
    · obtain ⟨h, e1, e2, -⟩ := hC k t
      rw [← e1, (hpt _ _ h).1, ← e2]
      exact hfwd _ fun h0 => deriv_longCurve_ne hs _ t (toBox.symm.injective (h0.trans
        (map_zero _).symm))
    · obtain ⟨h, e1, -, e3⟩ := hA i t ht
      rw [← e1, (hpt _ _ h).2, toBox.apply_symm_apply, e3, segment_same, mem_singleton_iff] at hu
      subst hu
      exact T.arcFrame_not_tangent i t ht
    · obtain ⟨h, e1, -, e3⟩ := hC k t
      rw [← e1, (hpt _ _ h).2, toBox.apply_symm_apply, e3, segment_same, mem_singleton_iff] at hu
      subst hu
      exact T.circleFrame_not_tangent k t
  -- next to the faces
  have along : ∀ (top : Bool) {k : ℕ} (P : PointConfig k), P.IsLine → (∀ i, |P.speed i| = 1) →
      HasLineFace T.toTangleB top P →
      P.IsAlong (if top = true then Ioo (3 / 4) 2 else Ioo (-1) (1 / 4)) M v ν := by
    intro top k P hP hsp hF
    set z : ℝ := if top = true then 1 else 0 with hz
    obtain ⟨hA, hB, hC⟩ := hprop top z rfl
    have hface : ∀ x u, ((x, 0, z), u) ∈ T.orientedCarrier ↔
        ∃ i, x = (P.point i).1 ∧ ∃ r : ℝ, 0 < r ∧ u = (0, 0, r * P.speed i) := fun x u => by
      simpa [hh, z] using hF.mem_orientedCarrier hs hv x u
    have hJ : ∀ h ∈ (if top = true then Ioo (3 / 4 : ℝ) 2 else Ioo (-1) (1 / 4)),
        h ∈ Ioo (-1 : ℝ) 2 ∧ (h ∈ Icc (0 : ℝ) 1 → |h - z| < 1 / 4) ∧
          (h ∉ Icc (0 : ℝ) 1 → (top = true → 1 < h) ∧ (top = false → h < 0)) := by
      intro h hh'
      cases top <;> simp [z] at hh' ⊢
      · refine ⟨⟨hh'.1, by linarith [hh'.2]⟩, fun h0 _ => ?_, fun hn => ?_⟩
        · rw [abs_of_nonneg h0]; linarith [hh'.2]
        · by_contra hc; linarith [hn (not_lt.1 hc), hh'.2]
      · refine ⟨⟨by linarith [hh'.1], hh'.2⟩, fun _ h1 => ?_, fun hn => ?_⟩
        · rw [abs_of_nonpos (by linarith)]; linarith [hh'.1]
        · exact hn (by linarith [hh'.1])
    have key : ∀ x j t, height x ∈ (if top = true then Ioo (3 / 4 : ℝ) 2 else Ioo (-1) (1 / 4)) →
        toBox x = L j t → ∃ i, x = P.above i (height x) ∧
          (∃ r : ℝ, 0 < r ∧ deriv (L j) t = (0, 0, r * P.speed i)) ∧
          longFrame T j t = (0, -1, 0) := by
      intro x j t hx e
      obtain ⟨-, hnear, hfar⟩ := hJ _ hx
      have hxh : (L j t).2.2 = height x := by rw [← e]; rfl
      have habove : ∀ i, (L j t).1 = (P.point i).1 → (L j t).2.1 = 0 →
          x = P.above i (height x) := fun i h1 h2 => toBox.injective (by
        rw [PointConfig.above, toBox.apply_symm_apply, e, ← hxh, (hP i).1, ← h1, ← h2])
      by_cases hI : height x ∈ Icc (0 : ℝ) 1
      · obtain ⟨ho, hf⟩ := hin j t (hxh ▸ hI)
        have hn : |(L j t).2.2 - z| < 1 / 4 := hxh ▸ hnear hI
        obtain ⟨hy, r, hr, hr'⟩ := hB _ _ ho hn
        obtain ⟨i, hx', r', hr'', hu⟩ := (hface _ _).1 hr'
        refine ⟨i, habove i hx' hy, ⟨r' / r, div_pos hr'' hr, ?_⟩, hC _ hf hn⟩
        rw [← inv_smul_smul₀ hr.ne' (deriv (L j) t), hu]
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
        exact Prod.ext rfl (Prod.ext rfl (by ring))
      · obtain ⟨htop, hbot⟩ := hfar hI
        induction j using Fin.addCases with
        | right q =>
          simp only [L, longCurve, Fin.append_right] at hxh
          exact absurd (hxh ▸ hh ▸ Ioo_subset_Icc_self (T.toTangleB.circle_snd_snd_mem_Ioo q t)) hI
        | left i =>
          simp only [L, longCurve, longFrame, Fin.append_left] at hxh e habove ⊢
          have ht : t ∉ Icc (0 : ℝ) 1 := fun h =>
            hI (hxh ▸ (height_longArc_mem hs hh hv i t).2 h)
          obtain ⟨b, hb, hx', hy', hzz⟩ := longArc_outside hs hh hv i ht
          have he : T.toTangleB.endPoint (i, b) = ((T.toTangleB.endPoint (i, b)).1, 0, z) := by
            refine Prod.ext rfl (Prod.ext (T.toTangleB.endPoint_mem_endLines _).2.2.1 ?_)
            rw [hxh] at hzz
            rcases hzz with ⟨hz', hlt⟩ | ⟨hz', hlt⟩ <;> cases top <;>
              simp [z, hz'] at htop hbot ⊢ <;> linarith
          set t₀ : ℝ := if b then 1 else 0 with ht₀
          have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [t₀]
          have ho := T.toTangleB.mem_orientedCarrier_arc i ht₀' one_pos
          rw [one_smul, show T.toTangleB.arc i t₀ = _ from he] at ho
          obtain ⟨i', hx'', r, hr, hu⟩ := (hface _ _).1 ho
          refine ⟨i', habove i' (hx'.trans hx'') hy', ⟨r, hr, ?_⟩, ?_⟩
          · rw [← hu]
            cases b
            · exact (deriv_longArc hs i t).1 (hb.1 rfl).le
            · refine (deriv_longArc hs i t).2.2 (le_of_not_gt fun h => ht ⟨?_, h.le⟩)
              by_contra hc
              simpa using hb.2 (not_le.1 hc)
          · cases b
            · have := hb.1 rfl
              rw [min_eq_right (by linarith), max_eq_left this.le]
              exact T.arcFrame_zero i
            · have h1 : 1 ≤ t := le_of_not_gt fun h => ht ⟨le_of_not_gt fun hc => by
                simpa using hb.2 hc, h.le⟩
              rw [min_eq_left h1, max_eq_right zero_le_one]
              exact T.arcFrame_one i
    refine ⟨fun y hy => ⟨fun hyM => ?_, fun ⟨i, hi⟩ => ?_⟩, fun y hyM hy i hi => ?_⟩
    · obtain ⟨-, j, t, e⟩ := (hmem y.1 y.2).1 hyM
      obtain ⟨i, hi, -⟩ := key y.1 j t hy e
      exact ⟨i, hi⟩
    · obtain ⟨hrange, hnear, hfar⟩ := hJ _ hy
      refine (hmem y.1 y.2).2 ⟨hrange, ?_⟩
      have hyb : toBox y.1 = ((P.point i).1, 0, height y.1) := by
        conv_lhs => rw [hi, PointConfig.above, toBox.apply_symm_apply, (hP i).1]
      have ho := (hface (P.point i).1 (0, 0, 1 * P.speed i)).2 ⟨i, rfl, 1, one_pos, rfl⟩
      rw [one_mul] at ho
      by_cases hI : height y.1 ∈ Icc (0 : ℝ) 1
      · obtain ⟨r, -, hr⟩ := hA _ _ _ ho hI (hnear hI)
        obtain ⟨-, j, t, e⟩ := hcar _ (T.toTangleB.image_fst_orientedCarrier ▸
          mem_image_of_mem Prod.fst hr)
        exact ⟨j, t, hyb.trans e⟩
      · obtain ⟨htop, hbot⟩ := hfar hI
        obtain ⟨i', t₀, ht₀, hp, -⟩ := (T.toTangleB.mem_orientedCarrier_face_iff (by
          cases top <;> simp [z, hh])).1 ho
        set d := (deriv (T.arc i') t₀).2.2 with hd
        have hdd : deriv (T.arc i') t₀ = (0, 0, d) := by
          rcases ht₀ with rfl | rfl
          · exact Prod.ext (hv.deriv_ends i').1.1 (Prod.ext (hv.deriv_ends i').1.2 rfl)
          · exact Prod.ext (hv.deriv_ends i').2.1 (Prod.ext (hv.deriv_ends i').2.2 rfl)
        have hd0 : d ≠ 0 := fun h0 => T.arc_deriv_ne_zero i' t₀ (by
          rcases ht₀ with rfl | rfl <;> simp) (by rw [hdd, h0]; rfl)
        have hsign : (t₀ = 0 → (height y.1 - z) / d ≤ 0) ∧
            (t₀ = 1 → 0 < (height y.1 - z) / d) := by
          obtain ⟨d00, d01, d10, d11⟩ := hs.deriv_snd_snd i'
          have hpz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hp
          constructor <;> rintro rfl <;> cases top <;> simp [z] at htop hbot hpz ⊢
          · exact div_nonpos_of_nonpos_of_nonneg hbot.le (d00 hpz).le
          · exact div_nonpos_of_nonneg_of_nonpos (by linarith) (d01 (hpz.trans hh.symm)).le
          · exact div_pos_of_neg_of_neg hbot (d10 hpz)
          · exact div_pos (by linarith) (d11 (hpz.trans hh.symm))
        refine ⟨Fin.castAdd c i', t₀ + (height y.1 - z) / d, ?_⟩
        simp only [L, longCurve, Fin.append_left, hyb, longArc]
        rcases ht₀ with rfl | rfl
        · rw [zero_add, if_pos (hsign.1 rfl), hp, hdd]
          simp [div_mul_cancel₀ _ hd0]
        · have := hsign.2 rfl
          rw [if_neg (by linarith), if_neg (by linarith), hp, hdd]
          simp [div_mul_cancel₀ _ hd0]
    · obtain ⟨-, j, t, e⟩ := (hmem y.1 y.2).1 hyM
      obtain ⟨i', hi', ⟨r, hr, hu⟩, hfr⟩ := key y.1 j t hy e
      obtain rfl : i' = i := P.point_injective (by
        have := congrArg toBox (hi'.symm.trans hi)
        simp only [PointConfig.above, toBox.apply_symm_apply, Prod.mk.injEq] at this
        exact Prod.ext this.1 this.2.1)
      obtain ⟨e1, e2⟩ := hval j t y.1 y.2 e (hJ _ hy).1
      rw [show v y = _ from e1, show ν y = _ from e2, hu, normalize_vertical hr (hsp i'), hfr,
        (hP i').2]
      exact ⟨rfl, rfl⟩
  have hE : IsEnded M v ν P₀ P₁ :=
    ⟨hM, by simpa using along false P₀ h₀ s₀ F₀, by simpa using along true P₁ h₁ s₁ F₁⟩
  obtain ⟨f', hf'⟩ := hE.exists_isEndsClass h₀.straightening h₁.straightening
    (u := 0) (by simp)
  have hS : IsFramedCurve (slice M 0) 1 (fun x => v (x, 0)) fun x => ν (x, 0) := by
    refine ⟨hM.family.isTangentField_slice hM.tangent 0,
      hM.continuous.comp (continuous_id.prodMk continuous_const).continuousOn fun _ h => h,
      fun x hx _ => hM.normal _ hx, fun x hx hxh => ?_⟩
    have hcase : ∀ {k : ℕ} {P : PointConfig k} {J : Set ℝ}, P.IsLine → P.IsAlong J M v ν →
        height x ∈ J → ν (x, 0) = endVector ∧ height (v (x, 0)) ≠ 0 := by
      intro k P J hP hal hJ
      obtain ⟨i, hi⟩ := (hal.1 (x, 0) hJ).1 hx
      obtain ⟨e1, e2⟩ := hal.2 (x, 0) hx hJ i hi
      refine ⟨by rw [e2, (hP i).2]; rfl, ?_⟩
      rw [e1, map_smul, ← toBox_snd_snd, toBox.apply_symm_apply]
      simpa using P.speed_ne i
    rcases hxh with h | h
    · exact hcase h₀ hE.along₀ (by rw [h]; norm_num)
    · exact hcase h₁ hE.along₁ (by rw [h]; norm_num)
  obtain rfl : f' = f := (hf'.of_line h₀ h₁).unique hS ⟨a, c, T, hpres, hcl⟩
  exact ⟨M, v, ν, hst, hf'⟩

end HigherFusion.Ribbon

end
