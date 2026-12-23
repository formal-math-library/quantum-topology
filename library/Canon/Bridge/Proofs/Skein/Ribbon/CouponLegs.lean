import Canon.Bridge.Proofs.Skein.Ribbon.SliceTarget
import Canon.Lemmas.RibbonDiagram.CouponDiagram

/-!
# Legs of a coupon in a slice

In the square of the middle part of a slice a coupon has legs below and above. A leg starts over
the place of its end in a row and runs to a port on the side of the coupon. The legs stay in order
for all increasing choices of places and ports, so with the ports spread evenly they are a middle
part that shows the coupon.

## Main definitions

* `RibbonSkein.OtherBridge.portPath`: the second coordinate of a leg in the middle square.
* `RibbonSkein.OtherBridge.legY`: that of the leg in the whole slice.
* `RibbonSkein.OtherBridge.middlePlaque`: the coupon in the whole slice.

## Main results

* `RibbonSkein.OtherBridge.isMiddle_legs`: legs to evenly spread ports are a middle part.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd SlicedTangle CouponLabel)
open Canon.Skein (IsElementary IsStrands flatCoupon coord)
open RibbonGraphB (outward)
open RibbonDiagramB (legStep)

universe u v

/-- The heights of the legs on one side of the coupon in the middle square. -/
def legTimes : Bool → Set ℝ
  | false => Icc 0 (1 / 3)
  | true => Icc (2 / 3) 1

/-- The heights of the legs on one side of the coupon in the whole slice. -/
def legInterval : Bool → Set ℝ
  | false => Icc 0 (7 / 12)
  | true => Icc (2 / 3) 1

/-- How far a leg has moved to its port. -/
def portStep (top : Bool) (t : ℝ) : ℝ := legStep top (3 * t - bif top then 2 else 0)

/-- The second coordinate of the leg from the place `y` to the port `u` of the square. -/
def portPath (top : Bool) (y u t : ℝ) : ℝ := y + portStep top t * (1 / 4 + u / 2 - y)

/-- The second coordinate of the leg in the slice, with the entry `j` of the nested row. -/
def legY (j : ℕ) (top : Bool) (y u : ℝ) : ℝ → ℝ :=
  wrapPath (rowPos j) (fun t => 1 / 2 + 1 / 4 * portPath top y u t) (rowPos j)

/-- The coupon in the whole slice. -/
def middlePlaque (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2 + 1 / 4 * (1 / 4 + q.1 / 2), 7 / 12 + q.2 / 12)

/-- The ports that divide a side into equal parts. -/
def evenPort (n : ℕ) (i : Fin n) : ℝ := ((i : ℕ) + 1 : ℝ) / (n + 1)

theorem strictMono_evenPort (n : ℕ) : StrictMono (evenPort n) := fun i j h => by
  have : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 h
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem evenPort_mem (n : ℕ) (i : Fin n) : evenPort n i ∈ Ioo (0 : ℝ) 1 := by
  have : ((i : ℕ) : ℝ) < n := Nat.cast_lt.2 i.2
  refine ⟨by unfold evenPort; positivity, (div_lt_one (by positivity)).2 ?_⟩
  linarith

/-- Places or ports on the two sides: increasing, inside the side. -/
def IsPorts {n : Bool → ℕ} (y : ∀ top, Fin (n top) → ℝ) : Prop :=
  ∀ top, StrictMono (y top) ∧ ∀ i, y top i ∈ Ioo (0 : ℝ) 1

theorem isPorts_evenPort (n : Bool → ℕ) : IsPorts fun top => evenPort (n top) :=
  fun _ => ⟨strictMono_evenPort _, evenPort_mem _⟩

theorem portStep_nonneg (top : Bool) (t : ℝ) : 0 ≤ portStep top t :=
  RibbonDiagramB.legStep_nonneg _ _

theorem portStep_le_one (top : Bool) (t : ℝ) : portStep top t ≤ 1 :=
  RibbonDiagramB.legStep_le_one _ _

theorem contDiff_portStep (top : Bool) : ContDiff ℝ ∞ (portStep top) :=
  (RibbonDiagramB.contDiff_legStep top).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem portStep_false {t : ℝ} :
    (t ≤ 1 / 9 → portStep false t = 0) ∧ (2 / 9 ≤ t → portStep false t = 1) :=
  ⟨fun h => RibbonDiagramB.legStep_of_free false (by simp; linarith),
    fun h => RibbonDiagramB.legStep_of_attached false (by simp; linarith)⟩

theorem portStep_true {t : ℝ} :
    (8 / 9 ≤ t → portStep true t = 0) ∧ (t ≤ 7 / 9 → portStep true t = 1) :=
  ⟨fun h => RibbonDiagramB.legStep_of_free true (by simp; linarith),
    fun h => RibbonDiagramB.legStep_of_attached true (by simp; linarith)⟩

/-- A leg has reached its port at the height of the coupon. -/
theorem portStep_port (top : Bool) :
    portStep top (1 / 3 + RibbonGraphB.level top / 3) = 1 := by
  cases top
  · exact portStep_false.2 (by norm_num [RibbonGraphB.level])
  · exact portStep_true.2 (by norm_num [RibbonGraphB.level])

theorem isFlatPath_portStep (top : Bool) : IsFlatPath (portStep top) where
  contDiff := contDiff_portStep top
  low t ht := by
    cases top
    · rw [portStep_false.1 (by linarith), portStep_false.1 (by norm_num)]
    · rw [portStep_true.2 (by linarith), portStep_true.2 (by norm_num)]
  high t ht := by
    cases top
    · rw [portStep_false.2 (by linarith), portStep_false.2 (by norm_num)]
    · rw [portStep_true.1 (by linarith), portStep_true.1 (by norm_num)]

theorem contDiff_portPath (top : Bool) (y u : ℝ) : ContDiff ℝ ∞ (portPath top y u) :=
  contDiff_const.add ((contDiff_portStep top).mul contDiff_const)

theorem isFlatPath_portPath (top : Bool) (y u : ℝ) : IsFlatPath (portPath top y u) where
  contDiff := contDiff_portPath top y u
  low t ht := by simp only [portPath, (isFlatPath_portStep top).low t ht]
  high t ht := by simp only [portPath, (isFlatPath_portStep top).high t ht]

/-- Legs keep the order of places and ports. -/
theorem portPath_lt (top : Bool) {y y' u u' : ℝ} (hy : y < y') (hu : u < u') (t : ℝ) :
    portPath top y u t < portPath top y' u' t := by
  have h0 := portStep_nonneg top t
  have h1 := portStep_le_one top t
  simp only [portPath]
  rcases h0.eq_or_lt with e | e
  · rw [← e]; linarith
  · nlinarith [mul_pos e (sub_pos.2 hu), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hy).le]

theorem portPath_mem (top : Bool) {y u : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (t : ℝ) : portPath top y u t ∈ Ioo (0 : ℝ) 1 := by
  have h0 := portStep_nonneg top t
  have h1 := portStep_le_one top t
  simp only [portPath]
  constructor <;> nlinarith [hy.1, hy.2, hu.1, hu.2,
    mul_le_mul_of_nonneg_left (show (1 : ℝ) / 4 + u / 2 - y ≤ 3 / 4 - y by linarith [hu.2]) h0,
    mul_le_mul_of_nonneg_left (show (1 : ℝ) / 4 - y ≤ 1 / 4 + u / 2 - y by linarith [hu.1]) h0]

/-- A leg follows linearly a change of its port. -/
theorem portPath_convex (top : Bool) (y u u' s t : ℝ) :
    portPath top y ((1 - s) * u + s * u') t =
      portPath top y u t + s * (portStep top t * ((u' - u) / 2)) := by
  simp only [portPath]
  ring

theorem isFlatPath_legMiddle (top : Bool) (y u : ℝ) :
    IsFlatPath fun t => 1 / 2 + 1 / 4 * portPath top y u t :=
  (isFlatPath_portPath top y u).comp_affine _ _

theorem contDiff_legY (j : ℕ) (top : Bool) (y u : ℝ) : ContDiff ℝ ∞ (legY j top y u) :=
  ((isFlatPath_legMiddle top y u).wrap _ _).contDiff

theorem legY_of_mem (j : ℕ) (top : Bool) (y u : ℝ) {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    legY j top y u t = 1 / 2 + 1 / 4 * portPath top y u (4 * t - 2) :=
  wrapPath_of_mem ht

theorem legY_lt {j j' : ℕ} (top : Bool) {y y' u u' : ℝ} (hj : j < j') (hy : y < y') (hu : u < u')
    (t : ℝ) : legY j top y u t < legY j' top y' u' t :=
  wrapPath_lt (isFlatPath_legMiddle ..) (isFlatPath_legMiddle ..) (rowPos_strictMono hj)
    (fun t _ => by linarith [portPath_lt top hy hu t]) (rowPos_strictMono hj) t

/-- Near the ports a leg is vertical. -/
theorem legY_of_port (j : ℕ) (top : Bool) (y u : ℝ) :
    legY j top y u (7 / 12 + RibbonGraphB.level top / 12) = 1 / 2 + 1 / 4 * (1 / 4 + u / 2) := by
  rw [legY_of_mem j top y u (by cases top <;> norm_num [RibbonGraphB.level]),
    show 4 * (7 / 12 + RibbonGraphB.level top / 12) - 2 = 1 / 3 + RibbonGraphB.level top / 3 by
        ring,
    portPath, portStep_port, one_mul, add_sub_cancel]

/-- Below the middle square a wrapped path does not see its last place. -/
theorem wrapPath_congr_low {P : ℝ → ℝ} (hP : IsFlatPath P) {c c' c'' t : ℝ} (ht : t ≤ 3 / 4) :
    wrapPath c P c' t = wrapPath c P c'' t := by
  rcases le_total t (1 / 2) with h | h
  · rw [wrapPath_of_le hP h, wrapPath_of_le hP h]
  · rw [wrapPath_of_mem ⟨h, ht⟩, wrapPath_of_mem ⟨h, ht⟩]

/-- Above the middle square a wrapped path does not see its first place. -/
theorem wrapPath_congr_high {P : ℝ → ℝ} (hP : IsFlatPath P) {c c' c'' t : ℝ} (ht : 1 / 2 ≤ t) :
    wrapPath c P c' t = wrapPath c'' P c' t := by
  rcases le_total t (3 / 4) with h | h
  · rw [wrapPath_of_mem ⟨ht, h⟩, wrapPath_of_mem ⟨ht, h⟩]
  · rw [wrapPath_of_ge hP h, wrapPath_of_ge hP h]

section Middle

variable {κ : Type u} {e : Bool → List (TangleEnd κ)}
  {y u : ∀ top, Fin (e top).length → ℝ}

/-- The legs in the whole slice, after `L` strands. -/
def legCurves (L : ℕ) (y u : ∀ top, Fin (e top).length → ℝ) (p : Σ top, Fin (e top).length) :
    ℝ → ℝ × ℝ × ℝ :=
  graphCurve (fun _ => 1 / 2) (legY (L + p.2) p.1 (y p.1 p.2) (u p.1 p.2))

variable (e) in
/-- Their directions. -/
def legSigns (p : Σ top, Fin (e top).length) : ℝ := outward ((e p.1).get p.2).2

variable (e) in
/-- Their colours. -/
def legColours (p : Σ top, Fin (e top).length) : κ := ((e p.1).get p.2).1

theorem legSigns_ne_zero (p : Σ top, Fin (e top).length) : legSigns e p ≠ 0 := by
  unfold legSigns
  cases ((e p.1).get p.2).2 <;> simp [outward]

theorem contDiff_legCurves (L : ℕ) (p : Σ top, Fin (e top).length) :
    ContDiff ℝ ∞ (legCurves L y u p) :=
  contDiff_graphCurve contDiff_const (contDiff_legY ..)

theorem deriv_legCurves (L : ℕ) (p : Σ top, Fin (e top).length) (t : ℝ) :
    (deriv (legCurves L y u p) t).2.2 = 1 := by
  rw [legCurves, (hasDerivAt_graphCurve (differentiableAt_const _)
    ((contDiff_legY _ _ _ _).differentiable (by simp) t)).deriv]

/-- Legs meet only themselves. -/
theorem legCurves_injective (hy : IsPorts y) (hu : IsPorts u) (L : ℕ)
    {p p' : Σ top, Fin (e top).length} {t t' : ℝ} (ht : t ∈ legInterval p.1)
    (ht' : t' ∈ legInterval p'.1) (h : legCurves L y u p t = legCurves L y u p' t') :
    p = p' ∧ t = t' := by
  obtain rfl : t = t' := congrArg (fun w => w.2.2) h
  obtain ⟨b, i⟩ := p
  obtain ⟨b', i'⟩ := p'
  obtain rfl : b = b' := by
    cases b <;> cases b'
    all_goals first
      | rfl
      | (simp only [legInterval, mem_Icc] at ht ht'; linarith [ht.1, ht.2, ht'.1, ht'.2])
  refine ⟨?_, rfl⟩
  have hY : legY (L + i) b (y b i) (u b i) t = legY (L + i') b (y b i') (u b i') t :=
    congrArg (fun w => w.2.1) h
  have key : ∀ {j j' : Fin (e b).length}, j < j' →
      legY (L + j) b (y b j) (u b j) t < legY (L + j') b (y b j') (u b j') t := fun h =>
    legY_lt b (by omega) ((hy b).1 h) ((hu b).1 h) t
  rcases lt_trichotomy i i' with h' | rfl | h'
  · exact absurd hY (key h').ne
  · rfl
  · exact absurd hY (key h').ne'

/-- Legs run between the walls of the slice. -/
theorem legCurves_between (hy : IsPorts y) (hu : IsPorts u) (L : ℕ)
    (p : Σ top, Fin (e top).length) {t : ℝ} (ht : t ∈ legInterval p.1) :
    (legCurves L y u p t).1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < (legCurves L y u p t).2.1 ∧
      wallLeft L (legCurves L y u p t).2.2 < (legCurves L y u p t).2.1 ∧
      (legCurves L y u p t).2.1 < wallRight (L + (e false).length) (L + (e true).length)
        (legCurves L y u p t).2.2 := by
  obtain ⟨b, i⟩ := p
  have hP := isFlatPath_legMiddle b (y b i) (u b i)
  have hm : ∀ t, portPath b (y b i) (u b i) t ∈ Ioo (0 : ℝ) 1 :=
    portPath_mem b ((hy b).2 i) ((hu b).2 i)
  have hleft : wallLeft L t < legY (L + i) b (y b i) (u b i) t :=
    wrapPath_lt (isFlatPath_const _) hP (wall_lt_rowPos (Nat.le_add_right L i)).1
      (fun t _ => by linarith [(hm t).1]) (wall_lt_rowPos (Nat.le_add_right L i)).1 t
  refine ⟨by norm_num [legCurves, graphCurve], ?_, hleft, ?_⟩
  · refine lt_of_eq_of_lt (wrapPath_const 0 t).symm (wrapPath_lt (isFlatPath_const _) hP
      (rowPos_mem _).1 (fun t _ => by linarith [(hm t).1]) (rowPos_mem _).1 t)
  have hright : ∀ n n', L + i < n → L + i < n' →
      legY (L + i) b (y b i) (u b i) t < wallRight n n' t := fun n n' hn hn' =>
    wrapPath_lt hP (isFlatPath_const _) (rowPos_lt_wallRight hn)
      (fun t _ => by linarith [(hm t).2]) (rowPos_lt_wallRight hn') t
  show legY (L + i) b (y b i) (u b i) t < wallRight _ _ t
  cases b
  · rw [wallRight, wrapPath_congr_low (isFlatPath_const _)
      (c'' := 1 - 4 / 5 * (1 / 2) ^ (L + (e false).length)) (by linarith [ht.2])]
    exact hright _ _ (by omega) (by omega)
  · rw [wallRight, wrapPath_congr_high (isFlatPath_const _)
      (c'' := 1 - 4 / 5 * (1 / 2) ^ (L + (e true).length)) (by linarith [ht.1])]
    exact hright _ _ (by omega) (by omega)

/-- Near their faces the legs are vertical at the places of the row. -/
theorem isRowBand_legs (L : ℕ) (top : Bool) :
    IsRowBand (legCurves L y u) (fun p => legInterval p.1) (legSigns e) (legColours e) L (e top)
      (if top then Icc (11 / 12) 1 else Icc 0 (1 / 12)) := by
  have key : ∀ (i : Fin (e top).length) (t : ℝ),
      t ∈ (if top then Icc (11 / 12) 1 else Icc 0 (1 / 12) : Set ℝ) →
      legY (L + i) top (y top i) (u top i) t = rowPos (L + i) := fun i t ht => by
    cases top
    · rw [if_neg (by simp)] at ht
      rw [legY, wrapPath_of_le (isFlatPath_legMiddle ..) (by linarith [ht.2]),
        slidePath_of_le (by linarith [ht.2])]
    · rw [if_pos rfl] at ht
      rw [legY, wrapPath_of_ge (isFlatPath_legMiddle ..) (by linarith [ht.1]),
        slidePath_of_ge (by linarith [ht.1])]
  have hsub : (if top then Icc (11 / 12) 1 else Icc 0 (1 / 12) : Set ℝ) ⊆ legInterval top := by
    cases top <;> simp only [legInterval, if_true, Bool.false_eq_true, if_false] <;>
      exact Icc_subset_Icc (by norm_num) (by norm_num)
  constructor
  · rintro ⟨b, i⟩ t ht hband
    obtain rfl : b = top := by
      cases b <;> cases top
      all_goals first
        | rfl
        | (simp only [legInterval, legCurves, graphCurve, mem_Icc, if_true, Bool.false_eq_true,
            if_false] at ht hband; linarith [ht.1, ht.2, hband.1, hband.2])
    refine ⟨i, (e b).get i, by rw [List.getElem?_eq_getElem i.2]; rfl, rfl, ?_, 1, ?_, ?_⟩
    · show (1 / 2, legY (L + i) b (y b i) (u b i) t, t) = _
      rw [key i t hband]
      rfl
    · refine deriv_graphCurve_of_eqOn (differentiable_const _)
        ((contDiff_legY ..).differentiable (by simp))
        (S := if b then Icc (11 / 12) 1 else Icc 0 (1 / 12)) (fun _ _ => rfl) (fun s hs => key i s
            hs)
        ?_ hband
      cases b <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
        exact (uniqueDiffOn_Icc (by norm_num)) t (by simpa [legCurves, graphCurve] using hband)
    · rw [one_mul]
      show 0 < outward ((e b).get i).2 * outward ((e b).get i).2
      cases ((e b).get i).2 <;> simp [outward]
  · intro j a hj t ht
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hj
    refine ⟨⟨top, j, hlt⟩, t, hsub ht, ?_⟩
    show (1 / 2, legY (L + j) top (y top ⟨j, hlt⟩) (u top ⟨j, hlt⟩) t, t) = _
    rw [key ⟨j, hlt⟩ t ht]

/-- The coupon lies in the middle square. -/
theorem middlePlaque_mem (q : Icc (0 : ℝ × ℝ) 1) :
    (middlePlaque q).2.1 ∈ Ioo (1 / 2 : ℝ) (3 / 4) ∧
      (middlePlaque q).2.2 ∈ Icc (7 / 12 : ℝ) (2 / 3) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [middlePlaque] <;> linarith

/-- The walls leave the middle square free. -/
theorem wall_middle {n m m' : ℕ} {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    wallLeft n t = 1 / 2 ∧ wallRight m m' t = 3 / 4 :=
  ⟨wrapPath_of_mem ht, wrapPath_of_mem ht⟩

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {a b : ℝ}

/-- The legs and the coupon show the elementary tangle of the coupon. -/
theorem isElementary_legs (hab : a < b) (hy : IsPorts y) (L : ℕ) (box : Coupon (e false) (e true)) :
    IsElementary (arcPicture
      (fun p => slabChart a b ∘ legCurves L y (fun top => evenPort (e top).length) p)
      (fun p => legInterval p.1) (legSigns e) (legColours e)
      {((fun q : Icc (0 : ℝ × ℝ) 1 => slabChart a b (middlePlaque q)),
        (⟨e false, e true, box⟩ : CouponLabel κ Coupon))})
      a b (.coupon box) := by
  have hba : 0 < b - a := sub_pos.2 hab
  set u : ∀ top, Fin (e top).length → ℝ := fun top => evenPort (e top).length
  set c : (Σ top, Fin (e top).length) → ℝ → ℝ × ℝ × ℝ := legCurves L y u
  have hc : ∀ p, ContDiff ℝ ∞ (c p) := fun p => contDiff_legCurves L p
  have harcs : IsArcFamily (fun p => slabChart a b ∘ c p) (fun p => legInterval p.1) (legSigns e) :=
    { contDiff := fun p => contDiff_slabChart.comp (hc p)
      interval := by
        rintro ⟨top, i⟩
        cases top
        exacts [⟨0, 7 / 12, by norm_num, rfl⟩, ⟨2 / 3, 1, by norm_num, rfl⟩]
      sign_ne_zero := legSigns_ne_zero
      regular := fun p t _ => Or.inr (by
        rw [deriv_slabChart_comp a b ((hc p).differentiable (by simp) t), slabLinear_apply]
        simp [c, deriv_legCurves, hba.ne'])
      injective := fun p p' t ht t' ht' h => legCurves_injective hy (isPorts_evenPort _) L ht ht'
        (slabChart_injective hab h) }
  have hflat : ∀ q : ℝ × ℝ, flatCoupon !₂[1 / 8, a + 7 / 12 * (b - a), 0] (1 / 4) ((b - a) / 12) q =
      slabChart a b (middlePlaque q) := fun q => by
    ext j
    fin_cases j <;> simp [flatCoupon, slabChart, middlePlaque] <;> ring
  set π : Fin ((e false).length + (e true).length) → Σ top, Fin (e top).length :=
    Fin.addCases (fun i => ⟨false, i⟩) fun j => ⟨true, j⟩
  set T := fun z : ℝ => (z - a) / (b - a) with hT
  have hTa : ∀ t, T (a + t * (b - a)) = t := fun t => by simp [hT, hba.ne']
  have hTz : ∀ z, a + T z * (b - a) = z := fun z => by simp [hT, div_mul_cancel₀ _ hba.ne']
  have hTI : ∀ {z r r' : ℝ}, z ∈ Icc (a + r * (b - a)) (a + r' * (b - a)) → T z ∈ Icc r r' :=
    fun {z r r'} hz => ⟨by rw [hT, le_div_iff₀ hba]; linarith [hz.1],
      by rw [hT, div_le_iff₀ hba]; linarith [hz.2]⟩
  have e1 : a + 7 / 12 * (b - a) + (b - a) / 12 = a + 2 / 3 * (b - a) := by ring
  refine ⟨!₂[1 / 8, a + 7 / 12 * (b - a), 0], 1 / 4, (b - a) / 12,
    fun n z => slabChart a b (c (π n) (T z)), by norm_num, by positivity, by simp; linarith,
    by simp; nlinarith, ?_, ?_, fun i => ?_, fun j => ?_, fun i i' hi z hz => ?_,
    fun j j' hj z hz => ?_⟩
  · simp only [hflat]
    rfl
  · refine ⟨fun n => ?_, fun n z _ => ?_, ?_, fun d hd => ⟨harcs.isFramedLeft hd, fun n z hz he =>
      ?_⟩⟩
    · exact ((contDiff_slabChart (a := a) (b := b)).continuous.comp ((hc _).continuous.comp
        ((continuous_id.sub continuous_const).div_const _))).continuousOn
    · show a + T z * (b - a) = z
      exact hTz z
    · rw [ribbonSet_arcPicture]
      refine Subset.antisymm (iUnion_subset ?_) (iUnion_subset fun n => ?_)
      · rintro ⟨top, i⟩ _ ⟨t, ht, rfl⟩
        cases top
        · refine mem_iUnion.2 ⟨Fin.castAdd _ i, a + t * (b - a), ?_, ?_⟩
          · simp only [Fin.append_left]
            constructor <;> simp <;> nlinarith [ht.1, ht.2]
          · simp [π, hTa]
        · refine mem_iUnion.2 ⟨Fin.natAdd _ i, a + t * (b - a), ?_, ?_⟩
          · simp only [Fin.append_right]
            refine ⟨?_, ?_⟩
            · simp; nlinarith [ht.1]
            · nlinarith [ht.2]
          · simp [π, hTa]
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) n
        · rintro _ ⟨z, hz, rfl⟩
          simp only [Fin.append_left] at hz
          refine mem_iUnion.2 ⟨⟨false, i⟩, T z, hTI (r := 0) (r' := 7 / 12) (by simpa using hz), ?_⟩
          simp [π]
        · rintro _ ⟨z, hz, rfl⟩
          simp only [Fin.append_right] at hz
          refine mem_iUnion.2 ⟨⟨true, j⟩, T z, hTI (r := 2 / 3) (r' := 1) ?_, ?_⟩
          · simp at hz
            constructor <;> linarith [hz.1, hz.2]
          · simp [π]
    · obtain ⟨p, t, ht, w, hw, rfl⟩ := hd
      have hmem : T z ∈ legInterval (π n).1 ∧ (Fin.append (e false).get (e true).get n) =
          (e (π n).1).get (π n).2 := by
        revert hz
        refine Fin.addCases (fun i => ?_) (fun j => ?_) n
        · intro hz
          simp only [Fin.append_left] at hz
          rw [show π (Fin.castAdd _ i) = ⟨false, i⟩ from Fin.addCases_left i, Fin.append_left]
          refine ⟨?_, rfl⟩
          exact hTI (r := 0) (r' := 7 / 12) (by simpa using Ioo_subset_Icc_self hz)
        · intro hz
          simp only [Fin.append_right] at hz
          rw [show π (Fin.natAdd _ j) = ⟨true, j⟩ from Fin.addCases_right j, Fin.append_right]
          refine ⟨?_, rfl⟩
          refine hTI (r := 2 / 3) (r' := 1) ?_
          simp at hz
          constructor <;> linarith [hz.1, hz.2]
      obtain ⟨rfl, -⟩ := harcs.injective p (π n) t ht _ hmem.1 he
      rw [hmem.2]
      refine ⟨rfl, ?_⟩
      have hv : coord 1 (leftPoint ((slabChart a b ∘ c (π n)) t)
          ((w * legSigns e (π n)) • deriv (slabChart a b ∘ c (π n)) t)
          (legColours e (π n))).direction = w * legSigns e (π n) * (b - a) := by
        show ((w * legSigns e (π n)) • deriv (slabChart a b ∘ c (π n)) t : (EuclideanSpace ℝ (Fin
            3))) 1 = _
        rw [deriv_slabChart_comp a b ((hc _).differentiable (by simp) t), slabLinear_apply]
        simp [c, deriv_legCurves]
      rw [hv, legSigns]
      cases ((e (π n).1).get (π n).2).2 <;> simp only [outward, cond_true, cond_false] <;>
        norm_num <;> nlinarith [mul_pos hw hba]
  · have : T (a + 7 / 12 * (b - a)) = 7 / 12 + RibbonGraphB.level false / 12 := by
      rw [hTa]; norm_num [RibbonGraphB.level]
    show slabChart a b (c (π (Fin.castAdd _ i)) (T ((!₂[1 / 8, a + 7 / 12 * (b - a), 0] :
        (EuclideanSpace ℝ (Fin 3))) 1))) = _
    simp only [π, Fin.addCases_left, hflat, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp only [c, legCurves, graphCurve, this, legY_of_port]
    norm_num [middlePlaque, CouponLabel.portPoint, RibbonGraphB.level, u, evenPort]
  · have : T (a + 7 / 12 * (b - a) + (b - a) / 12) = 7 / 12 + RibbonGraphB.level true / 12 := by
      rw [e1, hTa]; norm_num [RibbonGraphB.level]
    show slabChart a b (c (π (Fin.natAdd _ j))
      (T ((!₂[1 / 8, a + 7 / 12 * (b - a), 0] : (EuclideanSpace ℝ (Fin 3))) 1 + (b - a) / 12))) = _
    simp only [π, Fin.addCases_right, hflat, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    simp only [c, legCurves, graphCurve, this, legY_of_port]
    norm_num [middlePlaque, CouponLabel.portPoint, RibbonGraphB.level, u, evenPort]
  · have := legY_lt (j := L + i) (j' := L + i') false (Nat.add_lt_add_left hi L) ((hy false).1 hi)
      (strictMono_evenPort _ hi) (T z)
    simp [π, c, slabChart, legCurves, graphCurve, u]
    linarith
  · have := legY_lt (j := L + j) (j' := L + j') true (Nat.add_lt_add_left hj L) ((hy true).1 hj)
      (strictMono_evenPort _ hj) (T z)
    simp [π, c, slabChart, legCurves, graphCurve, u]
    linarith

/-- **Legs to ports at equal distances are a middle part.** -/
theorem isMiddle_legs (hab : a < b) (hy : IsPorts y) (l r : List (TangleEnd κ))
    (box : Coupon (e false) (e true)) :
    IsMiddle (⟨l, .coupon box, r⟩ : SlicedTangle.Slice κ Coupon) a b
      (legCurves l.length y fun top => evenPort (e top).length) (fun p => legInterval p.1)
      (legSigns e) (legColours e)
      {((fun q : Icc (0 : ℝ × ℝ) 1 => slabChart a b (middlePlaque q)),
        (⟨e false, e true, box⟩ : CouponLabel κ Coupon))} where
  contDiff p := contDiff_legCurves _ p
  interval := by
    rintro ⟨top, i⟩
    cases top
    exacts [⟨0, 7 / 12, by norm_num, rfl⟩, ⟨2 / 3, 1, by norm_num, rfl⟩]
  sign_ne_zero := legSigns_ne_zero
  regular p t _ := Or.inr (by simp [deriv_legCurves])
  injective _ _ _ ht _ ht' h := legCurves_injective hy (isPorts_evenPort _) _ ht ht' h
  height := by
    rintro ⟨top, i⟩ t ht
    cases top <;> simp only [legInterval, legCurves, graphCurve, mem_Icc] at ht ⊢ <;>
      constructor <;> linarith [ht.1, ht.2]
  between p t ht := legCurves_between hy (isPorts_evenPort _) _ p ht
  coupons := by
    rintro _ rfl q
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := middlePlaque_mem q
    obtain ⟨hl, hr⟩ := wall_middle (n := l.length) (m := l.length + (e false).length)
      (m' := l.length + (e true).length) (t := (middlePlaque q).2.2) ⟨by linarith, by linarith⟩
    refine ⟨middlePlaque q, rfl, by norm_num [middlePlaque], ⟨by linarith, by linarith⟩,
      by linarith, ?_, ?_⟩
    · rw [hl]; exact h1
    · show _ < wallRight (l.length + (e false).length) (l.length + (e true).length) _
      rw [hr]; exact h2
  elementary := isElementary_legs hab hy _ box
  bottom := isRowBand_legs (y := y) l.length false
  top := isRowBand_legs (y := y) l.length true
  face := by
    rintro ⟨top, i⟩
    cases top
    exacts [⟨0, left_mem_Icc.2 (by norm_num), Or.inl rfl⟩,
      ⟨1, right_mem_Icc.2 (by norm_num), Or.inr rfl⟩]

end Middle

end RibbonSkein.OtherBridge
