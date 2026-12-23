/-
The plane without two points identified with the sphere without three centres.
-/
import Canon.Lemmas.CassonGordon.Gadget.End.Pants
import Canon.Lemmas.CassonGordon.Gadget.End.PantsSphere.Hexagon

/-!
# The pants and the sphere without three points

The map of the hexagons and the disc coordinates give an embedding of the closed upper half plane
in the upper hemisphere, carrying the real line to the equator; reflection extends it to the
plane.  The disc about infinity then has the coordinate `-4 / x`, and a half twist outside the
disc of radius `2` turns it into `4 / x`.

## Main results

* `CassonGordon.exists_isPantsSphere`.
-/

open Set Real Knot.PretzelCover
open scoped ComplexConjugate

noncomputable section

namespace CassonGordon.PantsSphere

variable (σ : ℝ)

/-- The points with coordinate `w` in the three discs of the plane, before the twist. -/
def discPoint : Fin 3 → ℂ → ℂ := ![fun w => w / 4, fun w => 1 + w / 4, fun w => -(4 / w)]

/-- The inverse of `discPoint`. -/
def discParam : Fin 3 → ℂ → ℂ := ![fun x => 4 * x, fun x => 4 * (x - 1), fun x => -(4 / x)]

/-- The discs of the plane. -/
def planeDisc : Fin 3 → Set ℂ :=
  ![{x | ‖x‖ ≤ 1 / 4}, {x | ‖x - 1‖ ≤ 1 / 4}, {x | 4 ≤ ‖x‖}]

open Classical in
/-- The embedding of the upper half plane. -/
def upperMap (x : ℂ) : ℂ × ℝ :=
  if h : ∃ i, x ∈ planeDisc i then disc σ h.choose (discParam h.choose x) else hexagonMap σ x

open Classical in
/-- Its extension by reflection. -/
def fullMap (x : ℂ) : ℂ × ℝ :=
  if 0 ≤ x.im then upperMap σ x else ((upperMap σ (conj x)).1, -(upperMap σ (conj x)).2)

/-- The share of the half twist at the distance `r`. -/
def twistRamp (r : ℝ) : ℝ := max 0 (min 1 ((r - 2) / 2))

/-- The half twist, forwards or backwards. -/
def halfTwist (ε : ℝ) (x : ℂ) : ℂ := x * Circle.exp (ε * π * twistRamp ‖x‖)

theorem planeDisc_disjoint {i j : Fin 3} {x : ℂ} (hi : x ∈ planeDisc i) (hj : x ∈ planeDisc j) :
    i = j := by
  have h1 := norm_sub_norm_le (1 : ℂ) x
  have h2 := norm_le_norm_add_norm_sub' x (1 : ℂ)
  rw [norm_one, norm_sub_rev] at h1
  rw [norm_one] at h2
  fin_cases i <;> fin_cases j <;> simp [planeDisc] at hi hj ⊢ <;> linarith

theorem upperMap_of_mem {i : Fin 3} {x : ℂ} (hx : x ∈ planeDisc i) :
    upperMap σ x = disc σ i (discParam i x) := by
  have h : ∃ i, x ∈ planeDisc i := ⟨i, hx⟩
  rw [upperMap, dif_pos h, planeDisc_disjoint h.choose_spec hx]

theorem discPoint_discParam (i : Fin 3) (x : ℂ) : discPoint i (discParam i x) = x := by
  fin_cases i <;> simp [discPoint, discParam]
  field_simp

theorem discParam_discPoint (i : Fin 3) (w : ℂ) : discParam i (discPoint i w) = w := by
  fin_cases i <;> simp [discPoint, discParam] <;> ring_nf
  simp

theorem discPoint_mem {i : Fin 3} {w : ℂ} (hw : ‖w‖ ≤ 1) (h : i = 2 → w ≠ 0) :
    discPoint i w ∈ planeDisc i := by
  fin_cases i <;> simp [discPoint, planeDisc]
  · linarith
  · linarith
  · rw [le_div_iff₀ (norm_pos_iff.2 (h rfl))]
    linarith

theorem norm_discParam_le {i : Fin 3} {x : ℂ} (hx : x ∈ planeDisc i) : ‖discParam i x‖ ≤ 1 := by
  fin_cases i <;> simp [discParam, planeDisc] at hx ⊢
  · linarith
  · linarith
  · rw [div_le_one (by linarith)]
    exact hx

theorem discParam_im_nonneg {i : Fin 3} {x : ℂ} (hx : 0 ≤ x.im) : 0 ≤ (discParam i x).im := by
  fin_cases i <;> simp [discParam, Complex.div_im]
  · exact hx
  · exact hx
  · have := Complex.normSq_nonneg x
    positivity

theorem discParam_im_eq_zero {i : Fin 3} {x : ℂ} (hx : x ∈ planeDisc i) :
    (discParam i x).im = 0 ↔ x.im = 0 := by
  fin_cases i <;> simp [discParam, planeDisc, Complex.div_im] at hx ⊢
  rintro rfl
  norm_num at hx

theorem discPoint_conj (i : Fin 3) (w : ℂ) : discPoint i (conj w) = conj (discPoint i w) := by
  fin_cases i <;> simp [discPoint, map_div₀, map_ofNat]

theorem discPoint_im_nonneg {i : Fin 3} {w : ℂ} (hw : 0 ≤ w.im) : 0 ≤ (discPoint i w).im := by
  fin_cases i <;> simp [discPoint, Complex.div_im]
  · linarith
  · linarith
  · have := Complex.normSq_nonneg w
    positivity

variable {σ}
variable (hσ : 0 < σ) (hσ1 : σ < 1)
include hσ hσ1

theorem upperMap_of_hexagon {x : ℂ} (hx : x ∈ hexagon) : upperMap σ x = hexagonMap σ x := by
  by_cases h : ∃ i, x ∈ planeDisc i
  · obtain ⟨i, hi⟩ := h
    obtain ⟨-, h1, h2, h3⟩ := id hx
    rw [upperMap_of_mem σ hi]
    fin_cases i <;> simp [planeDisc] at hi
    · exact (hexagonMap_of_norm_eq_quarter hσ hσ1 hx (by linarith)).symm
    · exact (hexagonMap_of_norm_sub_one hσ hσ1 hx (by linarith)).symm
    · exact (hexagonMap_of_norm_eq_four hσ hσ1 hx (le_antisymm h3 hi)).symm
  · rw [upperMap, dif_neg h]

theorem upper_cases {x : ℂ} (hx : 0 ≤ x.im) :
    (∃ i, x ∈ planeDisc i ∧ ‖discParam i x‖ < 1) ∨ x ∈ hexagon := by
  by_cases h : x ∈ hexagon
  · exact Or.inr h
  · simp only [hexagon, mem_ofPred_eq, not_and_or, not_le] at h
    rcases h with h | h | h | h
    · linarith
    · exact Or.inl ⟨0, by simpa [planeDisc] using h.le, by simp [discParam]; linarith⟩
    · exact Or.inl ⟨1, by simpa [planeDisc] using h.le, by simp [discParam]; linarith⟩
    · refine Or.inl ⟨2, by simpa [planeDisc] using h.le, ?_⟩
      simp [discParam]
      rw [div_lt_one (by linarith)]
      exact h

theorem continuousOn_upperMap : ContinuousOn (upperMap σ) {x | 0 ≤ x.im} := by
  let s : Fin 4 → Set ℂ := ![planeDisc 0, planeDisc 1, planeDisc 2, hexagon]
  have hsub : {x : ℂ | 0 ≤ x.im} ⊆ ⋃ k, s k := fun x hx => by
    rcases upper_cases hσ hσ1 hx with ⟨i, hi, -⟩ | h
    · fin_cases i
      exacts [mem_iUnion.2 ⟨0, hi⟩, mem_iUnion.2 ⟨1, hi⟩, mem_iUnion.2 ⟨2, hi⟩]
    · exact mem_iUnion.2 ⟨3, h⟩
  have hd : ∀ i, Continuous fun w : ℂ => disc σ i w := fun i => by
    unfold disc discLongitude
    fun_prop
  refine ContinuousOn.mono ((locallyFinite_of_finite s).continuousOn_iUnion ?_ ?_) hsub <;>
    intro k <;> fin_cases k
  · exact isClosed_le continuous_norm continuous_const
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_le continuous_const continuous_norm
  · show IsClosed hexagon
    rw [← hexagon_eq_image]
    exact (isCompact_square.image continuous_planePoint).isClosed
  · exact ((hd 0).comp (continuous_const_mul 4)).continuousOn.congr fun x hx => upperMap_of_mem σ hx
  · exact ((hd 1).comp (by fun_prop : Continuous fun x : ℂ => 4 * (x - 1))).continuousOn.congr
      fun x hx => upperMap_of_mem σ hx
  · refine ((hd 2).comp_continuousOn ?_).congr fun x hx => upperMap_of_mem σ hx
    refine (continuousOn_const.div continuousOn_id fun x hx => ?_).neg
    rintro (h : x = 0)
    simp [s, planeDisc, h] at hx
    norm_num at hx
  · exact (continuousOn_hexagonMap hσ hσ1).congr fun x hx => upperMap_of_hexagon hσ hσ1 hx

theorem upperMap_mem {x : ℂ} (hx : 0 ≤ x.im) :
    upperMap σ x ∈ sphereTwo ∧ 0 ≤ (upperMap σ x).2 ∧ discRadius σ 2 (upperMap σ x) ≠ 0 := by
  rcases upper_cases hσ hσ1 hx with ⟨i, hi, hlt⟩ | h
  · rw [upperMap_of_mem σ hi]
    refine ⟨disc_mem_sphereTwo hσ hσ1 i hlt.le, mul_nonneg hσ.le (discParam_im_nonneg hx), ?_⟩
    rcases eq_or_ne i 2 with rfl | hne
    · rw [discRadius_disc hσ hσ1 2 hlt.le]
      simp [discParam, planeDisc] at hi ⊢
      rintro rfl
      norm_num at hi
    · rw [discRadius_eq_one_of_lt hσ hσ1 hne (disc_mem_sphereTwo hσ hσ1 i hlt.le)
        (by rwa [discRadius_disc hσ hσ1 i hlt.le])]
      norm_num
  · have hm : upperMap σ x ∈ topHexagon σ := by
      rw [upperMap_of_hexagon hσ hσ1 h, ← hexagonMap_image hσ hσ1]
      exact mem_image_of_mem _ h
    exact ⟨hm.1, hm.2.1, (zero_lt_one.trans_le (hm.2.2 2)).ne'⟩

theorem upperMap_injOn : InjOn (upperMap σ) {x | 0 ≤ x.im} := by
  intro x hx y hy e
  have key : ∀ {z : ℂ}, z ∈ hexagon → ∀ i, 1 ≤ discRadius σ i (upperMap σ z) := fun {z} h => by
    rw [upperMap_of_hexagon hσ hσ1 h]
    exact ((hexagonMap_image hσ hσ1).subset (mem_image_of_mem _ h)).2.2
  have hr : ∀ {i : Fin 3} {z : ℂ}, z ∈ planeDisc i → ‖discParam i z‖ < 1 →
      discRadius σ i (upperMap σ z) < 1 := fun {i z} h h' => by
    rwa [upperMap_of_mem σ h, discRadius_disc hσ hσ1 i h'.le]
  rcases upper_cases hσ hσ1 hx with ⟨i, hi, hi'⟩ | h <;>
    rcases upper_cases hσ hσ1 hy with ⟨j, hj, hj'⟩ | h'
  · obtain rfl : i = j := by
      by_contra hne
      have := hr hj hj'
      rw [← e, discRadius_eq_one_of_lt hσ hσ1 hne (upperMap_mem hσ hσ1 hx).1 (hr hi hi')] at this
      linarith
    rw [upperMap_of_mem σ hi, upperMap_of_mem σ hj] at e
    rw [← discPoint_discParam i x, ← discPoint_discParam i y,
      disc_injective hσ hσ1 i hi'.le hj'.le e]
  · exact absurd (e ▸ hr hi hi') (not_lt.2 (key h' i))
  · exact absurd (e ▸ key h j) (not_le.2 (hr hj hj'))
  · rw [upperMap_of_hexagon hσ hσ1 h, upperMap_of_hexagon hσ hσ1 h'] at e
    exact hexagonMap_injOn hσ hσ1 h h' e

theorem upperMap_snd_eq_zero {x : ℂ} (hx : 0 ≤ x.im) : (upperMap σ x).2 = 0 ↔ x.im = 0 := by
  rcases upper_cases hσ hσ1 hx with ⟨i, hi, -⟩ | h
  · rw [upperMap_of_mem σ hi]
    exact (mul_eq_zero.trans (or_iff_right hσ.ne')).trans (discParam_im_eq_zero hi)
  · rw [upperMap_of_hexagon hσ hσ1 h]
    exact hexagonMap_snd_eq_zero_iff hσ hσ1 h

theorem exists_upperMap_eq {q : ℂ × ℝ} (hq : q ∈ sphereTwo) (h0 : 0 ≤ q.2)
    (h2 : discRadius σ 2 q ≠ 0) : ∃ x : ℂ, 0 ≤ x.im ∧ upperMap σ x = q := by
  by_cases h : ∀ i, 1 ≤ discRadius σ i q
  · obtain ⟨x, hx, rfl⟩ := (hexagonMap_image hσ hσ1).superset ⟨hq, h0, h⟩
    exact ⟨x, hx.1, upperMap_of_hexagon hσ hσ1 hx⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hn := norm_discCoord hσ hσ1 hq hi
    have hm : discPoint i (discCoord σ i q) ∈ planeDisc i :=
      discPoint_mem (hn.trans_le hi.le) (by rintro rfl h; exact h2 (by rw [← hn, h, norm_zero]))
    refine ⟨discPoint i (discCoord σ i q),
      discPoint_im_nonneg (show 0 ≤ (discCoord σ i q).im from div_nonneg h0 hσ.le), ?_⟩
    rw [upperMap_of_mem σ hm, discParam_discPoint, disc_discCoord hσ hq]

/-! ### The whole plane -/

theorem continuous_fullMap : Continuous (fullMap σ) := by
  have hc := continuousOn_upperMap hσ hσ1
  have hl : ContinuousOn (fun x : ℂ => ((upperMap σ (conj x)).1, -(upperMap σ (conj x)).2))
      {x | x.im ≤ 0} := by
    have h := hc.comp Complex.continuous_conj.continuousOn
      (fun x (hx : x.im ≤ 0) => show 0 ≤ (conj x).im by simpa using hx)
    exact (continuous_fst.comp_continuousOn h).prodMk (continuous_snd.comp_continuousOn h).neg
  unfold fullMap
  refine continuous_if_le continuous_const Complex.continuous_im hc hl fun x hx => ?_
  have h0 : x.im = 0 := hx.symm
  rw [Complex.conj_eq_iff_im.2 h0, (upperMap_snd_eq_zero hσ hσ1 h0.ge).2 h0, neg_zero]
  exact Prod.ext rfl ((upperMap_snd_eq_zero hσ hσ1 h0.ge).2 h0)

theorem fullMap_injective : Function.Injective (fullMap σ) := by
  have hc : ∀ {z : ℂ}, ¬ 0 ≤ z.im → 0 < (conj z).im := fun {z} hz => by simpa using hz
  have hne : ∀ {z : ℂ}, ¬ 0 ≤ z.im → 0 < (upperMap σ (conj z)).2 := fun {z} hz =>
    lt_of_le_of_ne (upperMap_mem hσ hσ1 (hc hz).le).2.1
      fun h => (hc hz).ne' ((upperMap_snd_eq_zero hσ hσ1 (hc hz).le).1 h.symm)
  intro x y e
  unfold fullMap at e
  split_ifs at e with hx hy hy
  · exact upperMap_injOn hσ hσ1 hx hy e
  · have := (upperMap_mem hσ hσ1 hx).2.1
    rw [e] at this
    linarith [hne hy]
  · have := (upperMap_mem hσ hσ1 hy).2.1
    rw [← e] at this
    linarith [hne hx]
  · refine (starRingEnd ℂ).injective (upperMap_injOn hσ hσ1 (hc hx).le (hc hy).le ?_)
    exact Prod.ext (Prod.ext_iff.1 e).1 (neg_injective (Prod.ext_iff.1 e).2)

theorem fullMap_range : range (fullMap σ) = {q | q ∈ sphereTwo ∧ discRadius σ 2 q ≠ 0} := by
  have hflip : ∀ {q : ℂ × ℝ}, q ∈ sphereTwo → (q.1, -q.2) ∈ sphereTwo := fun {q} h => by
    show ‖q.1‖ ^ 2 + (-q.2) ^ 2 = 1
    rw [neg_sq]
    exact h
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    unfold fullMap
    split_ifs with hx
    · exact ⟨(upperMap_mem hσ hσ1 hx).1, (upperMap_mem hσ hσ1 hx).2.2⟩
    · have h := upperMap_mem hσ hσ1 (x := conj x) (by simp; linarith [not_le.1 hx])
      exact ⟨hflip h.1, by rw [discRadius_conj]; exact h.2.2⟩
  · rintro ⟨hq, h2⟩
    rcases le_or_gt 0 q.2 with h0 | h0
    · obtain ⟨x, hx, rfl⟩ := exists_upperMap_eq hσ hσ1 hq h0 h2
      exact ⟨x, if_pos hx⟩
    · obtain ⟨x, hx, e⟩ := exists_upperMap_eq hσ hσ1 (hflip hq) (by simpa using h0.le)
        (by rwa [discRadius_conj])
      have hpos : 0 < x.im := by
        refine lt_of_le_of_ne hx fun h => ?_
        have := (upperMap_snd_eq_zero hσ hσ1 hx).2 h.symm
        rw [e] at this
        simp only [neg_eq_zero] at this
        linarith
      refine ⟨conj x, ?_⟩
      rw [fullMap, if_neg (by simpa using hpos), Complex.conj_conj, e, neg_neg]

omit hσ hσ1 in
theorem fullMap_discPoint {i : Fin 3} {w : ℂ} (hw : ‖w‖ ≤ 1) (h : i = 2 → w ≠ 0) :
    fullMap σ (discPoint i w) = disc σ i w := by
  unfold fullMap
  split_ifs
  · rw [upperMap_of_mem σ (discPoint_mem hw h), discParam_discPoint]
  · rw [← discPoint_conj, upperMap_of_mem σ (discPoint_mem (by simpa using hw)
      fun hi => by simpa using h hi), discParam_discPoint, disc_conj, neg_neg]

omit hσ hσ1

theorem norm_halfTwist (ε : ℝ) (x : ℂ) : ‖halfTwist ε x‖ = ‖x‖ := by
  rw [halfTwist, norm_mul, Circle.norm_coe, mul_one]

theorem halfTwist_halfTwist (ε : ℝ) (x : ℂ) : halfTwist (-ε) (halfTwist ε x) = x := by
  rw [halfTwist, norm_halfTwist, halfTwist, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add,
    show ε * π * twistRamp ‖x‖ + -ε * π * twistRamp ‖x‖ = 0 by ring, Circle.exp_zero,
    Circle.coe_one, mul_one]

theorem continuous_halfTwist (ε : ℝ) : Continuous (halfTwist ε) := by
  unfold halfTwist twistRamp
  fun_prop

theorem halfTwist_of_norm_le {ε : ℝ} {x : ℂ} (hx : ‖x‖ ≤ 2) : halfTwist ε x = x := by
  rw [halfTwist, twistRamp, max_eq_left ((min_le_right _ _).trans (by linarith))]
  simp

theorem halfTwist_of_four_le {x : ℂ} (hx : 4 ≤ ‖x‖) : halfTwist 1 x = -x := by
  rw [halfTwist, twistRamp, min_eq_left (by linarith), max_eq_right zero_le_one, one_mul, mul_one,
    Circle.coe_exp, Complex.exp_pi_mul_I, mul_neg_one]

end PantsSphere

open PantsSphere in
/-- **The pants are the sphere without the three centres**, exactly on the three discs. -/
theorem exists_isPantsSphere {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ k : ℂ → ℂ × ℝ, IsPantsSphere σ k := by
  have h0 : halfTwist 1 0 = 0 := halfTwist_of_norm_le (by simp)
  have h1 : halfTwist 1 1 = 1 := halfTwist_of_norm_le (by simp)
  have c0 : fullMap σ 0 = disc σ 0 0 := by
    simpa [discPoint] using fullMap_discPoint (i := 0) (w := 0) (by simp) (by simp)
  have c1 : fullMap σ 1 = disc σ 1 0 := by
    simpa [discPoint] using fullMap_discPoint (i := 1) (w := 0) (by simp) (by simp)
  have htinj : Function.Injective (halfTwist 1) :=
    Function.LeftInverse.injective (halfTwist_halfTwist 1)
  have hinj : Function.Injective fun x => fullMap σ (halfTwist 1 x) :=
    (fullMap_injective hσ hσ1).comp htinj
  refine ⟨fun x => fullMap σ (halfTwist 1 x), ⟨?_, hinj.injOn, ?_, ?_⟩⟩
  · exact ((continuous_fullMap hσ hσ1).comp (continuous_halfTwist 1)).continuousOn
  · ext q
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      have hm : fullMap σ (halfTwist 1 x) ∈ {q | q ∈ sphereTwo ∧ discRadius σ 2 q ≠ 0} :=
        fullMap_range hσ hσ1 ▸ mem_range_self _
      refine ⟨hm.1, fun j => ?_⟩
      fin_cases j
      · exact fun h => hx0 (hinj (((discRadius_eq_zero_iff hσ hσ1 0 hm.1).1 h).trans
          (show _ = fullMap σ (halfTwist 1 0) by rw [h0, c0])))
      · exact fun h => hx1 (hinj (((discRadius_eq_zero_iff hσ hσ1 1 hm.1).1 h).trans
          (show _ = fullMap σ (halfTwist 1 1) by rw [h1, c1])))
      · exact hm.2
    · rintro ⟨hq, hr⟩
      obtain ⟨y, rfl⟩ : q ∈ range (fullMap σ) := fullMap_range hσ hσ1 ▸ ⟨hq, hr 2⟩
      have ht : halfTwist 1 (halfTwist (-1) y) = y := by
        simpa using halfTwist_halfTwist (-1) y
      refine ⟨halfTwist (-1) y, ⟨fun h => hr 0 ?_, fun h => hr 1 ?_⟩,
        show fullMap σ (halfTwist 1 _) = _ by rw [ht]⟩
      · rw [h, h0] at ht
        rw [← ht, c0, discRadius_disc hσ hσ1 0 (by simp), norm_zero]
      · rw [h, h1] at ht
        rw [← ht, c1, discRadius_disc hσ hσ1 1 (by simp), norm_zero]
  · intro i w hw hle
    have hpos := norm_pos_iff.2 hw
    rw [← fullMap_discPoint hle fun _ => hw]
    congr 1
    fin_cases i
    · show halfTwist 1 (w / 4) = w / 4
      exact halfTwist_of_norm_le (by simp; linarith)
    · show halfTwist 1 (1 + w / 4) = 1 + w / 4
      refine halfTwist_of_norm_le ((norm_add_le _ _).trans ?_)
      simp
      linarith
    · show halfTwist 1 (w / 4)⁻¹ = -(4 / w)
      rw [inv_div, halfTwist_of_four_le]
      rw [norm_div, Complex.norm_ofNat, le_div_iff₀ hpos]
      linarith

end CassonGordon
