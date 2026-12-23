import Canon.Bridge.Proofs.Skein.Ribbon.RowBands
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureRows

/-!
# Targets for the slices of figures

Arcs of a middle part and the strands to the left and to the right of it, placed as in the figure
of a slice, show the slice with straight rows as soon as the middle part shows the elementary
tangle between two walls.

## Main definitions

* `RibbonSkein.OtherBridge.IsSliceTarget`: what is asked of arcs that a slice is moved to.
* `RibbonSkein.OtherBridge.IsMiddle`: what is asked of the middle part.
* `RibbonSkein.OtherBridge.sideCurve`: the strands beside it.

## Main results

* `RibbonSkein.OtherBridge.IsMiddle.isSliceTarget`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd SlicedTangle)
open Canon.Skein (RibbonPoint SpacePicture IsSlice IsElementary IsStraightRow IsVertical)
open RibbonGraphB (outward)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {ι : Type*} {a b : ℝ}

/-- Arcs and coupons to which a straight slice can be moved: they show the slice inside the slab,
with straight rows at the faces, and each arc reaches a face. -/
structure IsSliceTarget (γ : ι → ℝ → (EuclideanSpace ℝ (Fin 3))) (J : ι → Set ℝ) (σ : ι → ℝ)
    (k : ι → κ)
    (K : Set ((Icc (0 : ℝ × ℝ) 1 → (EuclideanSpace ℝ (Fin 3))) × Canon.CouponLabel κ Coupon))
    (x : SlicedTangle.Slice κ Coupon) (a b η : ℝ) : Prop where
  arcs : IsArcFamily γ J σ
  slice : IsSlice (arcPicture γ J σ k K) x a b
  inside : ∀ z ∈ (arcPicture γ J σ k K).points, |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Icc a b
  pos : 0 < η
  bottom : IsStraightRow (arcPicture γ J σ k K) x.src (fun j => nestPlace j) a (a + η)
  top : IsStraightRow (arcPicture γ J σ k K) x.tgt (fun j => nestPlace j) (b - η) b
  face : ∀ i, ∃ t ∈ J i, γ i t 1 = a ∨ γ i t 1 = b

/-- The second coordinate of a strand beside the elementary tangle. -/
def sideY (b k : ℝ) (o o' i : ℕ) : ℝ → ℝ :=
  wrapPath (rowPos (o + i)) (fun _ => b + k * rowPos i) (rowPos (o' + i))

/-- A strand beside the elementary tangle. -/
def sideCurve (b k : ℝ) (o o' i : ℕ) : ℝ → ℝ × ℝ × ℝ := graphCurve (fun _ => 1 / 2) (sideY b k o o'
    i)

/-- The wall to the left of the elementary tangle after `n` strands. -/
def wallLeft (n : ℕ) : ℝ → ℝ :=
  wrapPath (1 - 7 / 8 * (1 / 2) ^ n) (fun _ => 1 / 2) (1 - 7 / 8 * (1 / 2) ^ n)

/-- The wall to the right of the elementary tangle, after `n` ends at the bottom and `n'` at the
top. -/
def wallRight (n n' : ℕ) : ℝ → ℝ :=
  wrapPath (1 - 4 / 5 * (1 / 2) ^ n) (fun _ => 3 / 4) (1 - 4 / 5 * (1 / 2) ^ n')

theorem rowPos_lt_wall {i n : ℕ} (h : i < n) : rowPos i < 1 - 7 / 8 * (1 / 2) ^ n := by
  have h1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ (i + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have h2 : (0 : ℝ) < (1 / 2) ^ i := by positivity
  rw [pow_succ] at h1
  rw [rowPos_eq]
  linarith

theorem wall_lt_rowPos {i n : ℕ} (h : n ≤ i) :
    1 - 7 / 8 * (1 / 2) ^ n < rowPos i ∧ 1 - 4 / 5 * (1 / 2) ^ n < rowPos i := by
  have h1 : (1 / 2 : ℝ) ^ i ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have h2 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  rw [rowPos_eq]
  constructor <;> linarith

theorem wall_lt_wall {n m : ℕ} (h : n ≤ m) :
    1 - 7 / 8 * (1 / 2 : ℝ) ^ n < 1 - 4 / 5 * (1 / 2) ^ m := by
  have h1 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have h2 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  linarith

theorem rowPos_lt_wallRight {i n : ℕ} (h : i < n) : rowPos i < 1 - 4 / 5 * (1 / 2) ^ n := by
  have : (0 : ℝ) < (1 / 2) ^ n := by positivity
  linarith [rowPos_lt_wall h]

theorem wallLeft_lt_wallRight {n m m' : ℕ} (h : n ≤ m) (h' : n ≤ m') (t : ℝ) :
    wallLeft n t < wallRight m m' t :=
  wrapPath_lt (isFlatPath_const _) (isFlatPath_const _) (wall_lt_wall h) (fun _ _ => by norm_num)
    (wall_lt_wall h') t

theorem sideY_left_lt_wall {n i : ℕ} (h : i < n) (t : ℝ) :
    sideY 0 (1 / 2) 0 0 i t < wallLeft n t :=
  wrapPath_lt (isFlatPath_const _) (isFlatPath_const _) (by rw [zero_add]; exact rowPos_lt_wall h)
    (fun _ _ => by linarith [(rowPos_mem i).2]) (by rw [zero_add]; exact rowPos_lt_wall h) t

theorem wall_lt_sideY_right (n n' i : ℕ) (t : ℝ) :
    wallRight n n' t < sideY (3 / 4) (1 / 4) n n' i t :=
  wrapPath_lt (isFlatPath_const _) (isFlatPath_const _) (wall_lt_rowPos (Nat.le_add_right n i)).2
    (fun _ _ => by linarith [(rowPos_mem i).1]) (wall_lt_rowPos (Nat.le_add_right n' i)).2 t

theorem sideY_mem {b k : ℝ} (hb : 0 ≤ b) (hk : 0 < k) (hbk : b + k ≤ 1) (o o' i : ℕ) (t : ℝ) :
    sideY b k o o' i t ∈ Ioo (0 : ℝ) 1 := by
  have hm : ∀ j, rowPos j ∈ Ioo (0 : ℝ) 1 := rowPos_mem
  constructor
  · exact (wrapPath_const 0 t).symm.trans_lt (wrapPath_lt (isFlatPath_const _) (isFlatPath_const _)
      (hm _).1 (fun _ _ => by nlinarith [(hm i).1]) (hm _).1 t)
  · exact (wrapPath_lt (isFlatPath_const _) (isFlatPath_const _) (hm _).2
      (fun _ _ => by nlinarith [(hm i).2]) (hm _).2 t).trans_eq (wrapPath_const 1 t)

theorem sideY_strictMono {b k : ℝ} (hk : 0 < k) {o o' i j : ℕ} (h : i < j) (t : ℝ) :
    sideY b k o o' i t < sideY b k o o' j t :=
  wrapPath_lt (isFlatPath_const _) (isFlatPath_const _) (rowPos_strictMono (by omega))
    (fun _ _ => by nlinarith [rowPos_strictMono h]) (rowPos_strictMono (by omega)) t

theorem differentiable_sideY (b k : ℝ) (o o' i : ℕ) : Differentiable ℝ (sideY b k o o' i) :=
  ((isFlatPath_const _).wrap _ _).contDiff.differentiable (by simp)

theorem contDiff_sideCurve (b k : ℝ) (o o' i : ℕ) : ContDiff ℝ ∞ (sideCurve b k o o' i) :=
  contDiff_graphCurve contDiff_const ((isFlatPath_const _).wrap _ _).contDiff

/-- The velocity of a strand beside the elementary tangle rises with unit speed. -/
theorem deriv_sideCurve (b k : ℝ) (o o' i : ℕ) (t : ℝ) :
    (deriv (sideCurve b k o o' i) t).2.2 = 1 := by
  rw [sideCurve, (hasDerivAt_graphCurve (differentiableAt_const _)
    (differentiable_sideY b k o o' i t)).deriv]

/-- The strands beside the elementary tangle are vertical near the faces. -/
theorem isRowBand_side {s : List (TangleEnd κ)} (b k : ℝ) (o o' : ℕ) :
    IsRowBand (fun i : Fin s.length => sideCurve b k o o' i) (fun _ => Icc 0 1)
        (fun i => outward (s.get i).2) (fun i => (s.get i).1) o s (Icc 0 (1 / 12)) ∧
      IsRowBand (fun i : Fin s.length => sideCurve b k o o' i) (fun _ => Icc 0 1)
        (fun i => outward (s.get i).2) (fun i => (s.get i).1) o' s (Icc (11 / 12) 1) := by
  constructor
  · refine isRowBand_graphs (Equiv.refl _) (fun _ => rfl) (fun _ => differentiable_const _)
      (fun i => differentiable_sideY b k o o' i) (Icc_subset_Icc le_rfl (by norm_num))
      (uniqueDiffOn_Icc (by norm_num)) (fun _ _ _ => rfl) fun i t ht => ?_
    show wrapPath _ _ _ t = _
    rw [wrapPath_of_le (isFlatPath_const _) (by linarith [ht.2]),
      slidePath_of_le (by linarith [ht.2])]
    rfl
  · refine isRowBand_graphs (Equiv.refl _) (fun _ => rfl) (fun _ => differentiable_const _)
      (fun i => differentiable_sideY b k o o' i) (Icc_subset_Icc (by norm_num) le_rfl)
      (uniqueDiffOn_Icc (by norm_num)) (fun _ _ _ => rfl) fun i t ht => ?_
    show wrapPath _ _ _ t = _
    rw [wrapPath_of_ge (isFlatPath_const _) (by linarith [ht.1]),
      slidePath_of_ge (by linarith [ht.1])]
    rfl

/-- The middle part of a slice in the cube: arcs and coupons between the walls that show the
elementary tangle in the slab, with vertical ends at the places of the rows, each arc reaching a
face. -/
structure IsMiddle (x : SlicedTangle.Slice κ Coupon) (a b : ℝ) (c : ι → ℝ → ℝ × ℝ × ℝ)
    (J : ι → Set ℝ) (σ : ι → ℝ) (k : ι → κ)
    (K : Set ((Icc (0 : ℝ × ℝ) 1 → (EuclideanSpace ℝ (Fin 3))) × Canon.CouponLabel κ Coupon)) :
        Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (c i)
  interval : ∀ i, ∃ lo hi : ℝ, lo < hi ∧ J i = Icc lo hi
  sign_ne_zero : ∀ i, σ i ≠ 0
  regular : ∀ i, ∀ u ∈ J i, (deriv (c i) u).2.1 ≠ 0 ∨ (deriv (c i) u).2.2 ≠ 0
  injective : ∀ i j, ∀ s ∈ J i, ∀ t ∈ J j, c i s = c j t → i = j ∧ s = t
  height : ∀ i, ∀ u ∈ J i, (c i u).2.2 ∈ Icc (0 : ℝ) 1
  between : ∀ i, ∀ u ∈ J i, (c i u).1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < (c i u).2.1 ∧
    wallLeft x.left.length (c i u).2.2 < (c i u).2.1 ∧ (c i u).2.1 <
      wallRight (x.left.length + x.gen.src.length) (x.left.length + x.gen.tgt.length) (c i u).2.2
  coupons : ∀ e ∈ K, ∀ p, ∃ w : ℝ × ℝ × ℝ, e.1 p = slabChart a b w ∧ w.1 ∈ Ioo (0 : ℝ) 1 ∧
    w.2.2 ∈ Ioo (1 / 12 : ℝ) (11 / 12) ∧ 0 < w.2.1 ∧
      wallLeft x.left.length w.2.2 < w.2.1 ∧ w.2.1 <
        wallRight (x.left.length + x.gen.src.length) (x.left.length + x.gen.tgt.length) w.2.2
  elementary : IsElementary (arcPicture (fun i => slabChart a b ∘ c i) J σ k K) a b x.gen
  bottom : IsRowBand c J σ k x.left.length x.gen.src (Icc 0 (1 / 12))
  top : IsRowBand c J σ k x.left.length x.gen.tgt (Icc (11 / 12) 1)
  face : ∀ i, ∃ u ∈ J i, (c i u).2.2 = 0 ∨ (c i u).2.2 = 1

variable {c : ι → ℝ → ℝ × ℝ × ℝ} {J : ι → Set ℝ} {σ : ι → ℝ} {k : ι → κ}
  {K : Set ((Icc (0 : ℝ × ℝ) 1 → (EuclideanSpace ℝ (Fin 3))) × Canon.CouponLabel κ Coupon)}
  {x : SlicedTangle.Slice κ Coupon}

variable (x) in
/-- The curves of a slice with the middle part `c`. -/
def sliceCurves (c : ι → ℝ → ℝ × ℝ × ℝ) :
    (Fin x.left.length ⊕ ι) ⊕ Fin x.right.length → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (Sum.elim (fun i => sideCurve 0 (1 / 2) 0 0 i) c) fun i =>
    sideCurve (3 / 4) (1 / 4) (x.left.length + x.gen.src.length)
      (x.left.length + x.gen.tgt.length) i

variable (x) in
/-- Their parameters. -/
def sliceParams (J : ι → Set ℝ) : (Fin x.left.length ⊕ ι) ⊕ Fin x.right.length → Set ℝ :=
  Sum.elim (Sum.elim (fun _ => Icc 0 1) J) fun _ => Icc 0 1

variable (x) in
/-- Their signs. -/
def sliceSigns (σ : ι → ℝ) : (Fin x.left.length ⊕ ι) ⊕ Fin x.right.length → ℝ :=
  Sum.elim (Sum.elim (fun i => outward (x.left.get i).2) σ) fun i => outward (x.right.get i).2

variable (x) in
/-- Their colours. -/
def sliceColours (k : ι → κ) : (Fin x.left.length ⊕ ι) ⊕ Fin x.right.length → κ :=
  Sum.elim (Sum.elim (fun i => (x.left.get i).1) k) fun i => (x.right.get i).1

/-- A middle part and the strands beside it lie in the cube, in the open middle strip. -/
theorem IsMiddle.sliceCurves_mem (h : IsMiddle x a b c J σ k K)
    (i : (Fin x.left.length ⊕ ι) ⊕ Fin x.right.length) {u : ℝ} (hu : u ∈ sliceParams x J i) :
    (sliceCurves x c i u).1 ∈ Ioo (0 : ℝ) 1 ∧ (sliceCurves x c i u).2.1 ∈ Ioo (0 : ℝ) 1 ∧
      (sliceCurves x c i u).2.2 ∈ Icc (0 : ℝ) 1 := by
  have hs : ∀ {b k : ℝ} {o o' j : ℕ}, 0 ≤ b → 0 < k → b + k ≤ 1 → u ∈ Icc (0 : ℝ) 1 →
      (sideCurve b k o o' j u).1 ∈ Ioo (0 : ℝ) 1 ∧ (sideCurve b k o o' j u).2.1 ∈ Ioo (0 : ℝ) 1 ∧
        (sideCurve b k o o' j u).2.2 ∈ Icc (0 : ℝ) 1 :=
    fun hb hk hbk hu => ⟨by norm_num [sideCurve, graphCurve],
      sideY_mem hb hk hbk _ _ _ u, hu⟩
  rcases i with (i | i) | i
  · exact hs le_rfl (by norm_num) (by norm_num) hu
  · obtain ⟨h1, h2, -, h4⟩ := h.between i u hu
    refine ⟨h1, ⟨h2, h4.trans ?_⟩, h.height i u hu⟩
    exact (wrapPath_lt (isFlatPath_const _) (isFlatPath_const _) (by simp) (fun _ _ => by norm_num)
      (by simp) _).trans_eq (wrapPath_const 1 _)
  · exact hs (by norm_num) (by norm_num) (by norm_num) hu

/-- **Targets from middle parts.** -/
theorem IsMiddle.isSliceTarget (h : IsMiddle x a b c J σ k K) (hab : a < b) :
    IsSliceTarget (fun i => slabChart a b ∘ sliceCurves x c i) (sliceParams x J) (sliceSigns x σ)
      (sliceColours x k) K x a b ((b - a) / 12) := by
  have hba : 0 < b - a := sub_pos.2 hab
  set L := x.left.length
  set G := x.gen.src.length
  set G' := x.gen.tgt.length
  have hcd : ∀ i, ContDiff ℝ ∞ (sliceCurves x c i) := by
    rintro ((i | i) | i)
    exacts [contDiff_sideCurve .., h.contDiff i, contDiff_sideCurve ..]
  have hdiff : ∀ i, Differentiable ℝ (sliceCurves x c i) := fun i =>
    (hcd i).differentiable (by simp)
  have hlow : ∀ (i : Fin L) (t : ℝ), sideY 0 (1 / 2) 0 0 i t < wallLeft L t :=
    fun i t => sideY_left_lt_wall i.2 t
  have hhigh : ∀ (i : Fin x.right.length) (t : ℝ),
      wallRight (L + G) (L + G') t < sideY (3 / 4) (1 / 4) (L + G) (L + G') i t :=
    fun i t => wall_lt_sideY_right _ _ _ t
  have hpq : ∀ t, wallLeft L t < wallRight (L + G) (L + G') t :=
    wallLeft_lt_wallRight (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hsides : ∀ {b' k' : ℝ} {o o' n : ℕ}, 0 < k' → ∀ (i j : Fin n) (s t : ℝ),
      sideCurve b' k' o o' i s = sideCurve b' k' o o' j t → i = j ∧ s = t := by
    intro b' k' o o' n hk' i j s t e
    obtain rfl : s = t := congrArg (fun w => w.2.2) e
    have hy : sideY b' k' o o' i s = sideY b' k' o o' j s := congrArg (fun w => w.2.1) e
    refine ⟨?_, rfl⟩
    rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd hy (sideY_strictMono hk' hij s).ne
    · exact Fin.ext hij
    · exact absurd hy (sideY_strictMono hk' hij s).ne'
  have hinj : ∀ i j, ∀ s ∈ sliceParams x J i, ∀ t ∈ sliceParams x J j,
      sliceCurves x c i s = sliceCurves x c j t → i = j ∧ s = t := by
    intro i j s hs t ht e
    have eT := congrArg (fun w => w.2.2) e
    have eY := congrArg (fun w => w.2.1) e
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp only [sliceCurves, sliceParams, Sum.elim_inl, Sum.elim_inr] at e eT eY hs ht
    · obtain ⟨rfl, rfl⟩ := hsides (by norm_num) i j s t e
      exact ⟨rfl, rfl⟩
    · have h1 := hlow i (c j t).2.2
      have h2 := (h.between j t ht).2.2.1
      simp only [sideCurve, graphCurve] at eT eY
      rw [← eT] at h1 h2
      linarith
    · have h1 := hlow i t
      have h2 := hhigh j t
      simp only [sideCurve, graphCurve] at eT eY
      rw [eT] at eY
      linarith [hpq t]
    · have h1 := hlow j (c i s).2.2
      have h2 := (h.between i s hs).2.2.1
      simp only [sideCurve, graphCurve] at eT eY
      rw [eT] at h1 h2
      linarith
    · obtain ⟨rfl, rfl⟩ := h.injective i j s hs t ht e
      exact ⟨rfl, rfl⟩
    · have h1 := hhigh j (c i s).2.2
      have h2 := (h.between i s hs).2.2.2
      simp only [sideCurve, graphCurve] at eT eY
      rw [eT] at h1 h2
      linarith
    · have h1 := hhigh i s
      have h2 := hlow j s
      simp only [sideCurve, graphCurve] at eT eY
      rw [← eT] at eY
      linarith [hpq s]
    · have h1 := hhigh i (c j t).2.2
      have h2 := (h.between j t ht).2.2.2
      simp only [sideCurve, graphCurve] at eT eY
      rw [← eT] at h1 h2
      linarith
    · obtain ⟨rfl, rfl⟩ := hsides (by norm_num) i j s t e
      exact ⟨rfl, rfl⟩
  have harcs : IsArcFamily (fun i => slabChart a b ∘ sliceCurves x c i) (sliceParams x J)
      (sliceSigns x σ) := by
    refine ⟨fun i => contDiff_slabChart.comp (hcd i), ?_, ?_, fun i u hu => ?_,
      fun i j s hs t ht e => hinj i j s hs t ht (slabChart_injective hab e)⟩
    · rintro ((i | i) | i)
      exacts [⟨0, 1, zero_lt_one, rfl⟩, h.interval i, ⟨0, 1, zero_lt_one, rfl⟩]
    · rintro ((i | i) | i)
      · show outward (x.left.get i).2 ≠ 0
        cases (x.left.get i).2 <;> simp [outward]
      · exact h.sign_ne_zero i
      · show outward (x.right.get i).2 ≠ 0
        cases (x.right.get i).2 <;> simp [outward]
    · rw [deriv_slabChart_comp a b (hdiff i u), slabLinear_apply]
      rcases i with (i | i) | i
      · exact Or.inr (by simp [sliceCurves, deriv_sideCurve, hba.ne'])
      · refine (h.regular i u hu).imp (fun h0 => ?_) fun h0 => ?_ <;>
          simp [sliceCurves, h0, hba.ne']
      · exact Or.inr (by simp [sliceCurves, deriv_sideCurve, hba.ne'])
  set T := fun y : ℝ => (y - a) / (b - a) with hT
  have hTc : ∀ w : ℝ × ℝ × ℝ, T (slabChart a b w 1) = w.2.2 := fun w => by
    simp [T, slabChart, hba.ne']
  set P := fun y => 2 * wallLeft L (T y) - 1
  set Q := fun y => 2 * wallRight (L + G) (L + G') (T y) - 1
  have hY : ∀ w : ℝ × ℝ × ℝ, slabChart a b w 0 = 2 * w.2.1 - 1 := fun w => rfl
  have hI : ∀ i, ∀ u ∈ sliceParams x J i, slabChart a b (sliceCurves x c i u) 1 ∈ Icc a b :=
    fun i u hu => by
      obtain ⟨-, -, h0, h1⟩ := h.sliceCurves_mem i hu
      constructor <;> simp [slabChart] <;> nlinarith
  have hKw : ∀ e ∈ K, ∀ p, P (e.1 p 1) < e.1 p 0 ∧ e.1 p 0 < Q (e.1 p 1) := fun e he p => by
    obtain ⟨w, hw, -, -, -, h1, h2⟩ := h.coupons e he p
    simp only [P, Q, hw, hTc, hY]
    constructor <;> linarith
  have hside : ∀ i : Fin L, ∀ u, slabChart a b (sideCurve 0 (1 / 2) 0 0 i u) 0 <
      P (slabChart a b (sideCurve 0 (1 / 2) 0 0 i u) 1) := fun i u => by
    simp only [P, hTc, hY, sideCurve, graphCurve]
    linarith [hlow i u]
  have hside' : ∀ (i : Fin x.right.length) u,
      Q (slabChart a b (sideCurve (3 / 4) (1 / 4) (L + G) (L + G') i u) 1) <
        slabChart a b (sideCurve (3 / 4) (1 / 4) (L + G) (L + G') i u) 0 := fun i u => by
    simp only [Q, hTc, hY, sideCurve, graphCurve]
    linarith [hhigh i u]
  have hmid : ∀ i, ∀ u ∈ J i, P (slabChart a b (c i u) 1) < slabChart a b (c i u) 0 ∧
      slabChart a b (c i u) 0 < Q (slabChart a b (c i u) 1) := fun i u hu => by
    simp only [P, Q, hTc, hY]
    obtain ⟨-, -, h1, h2⟩ := h.between i u hu
    constructor <;> linarith
  have hPQ : ∀ y, P y < Q y := fun y => by simp only [P, Q]; linarith [hpq (T y)]
  set γ := fun i => slabChart a b ∘ sliceCurves x c i
  have hvert : ∀ (s : List (TangleEnd κ)) (b' k' : ℝ) (o o' : ℕ), 0 < k' →
      IsVertical (arcPicture (Coupon := Coupon)
        (fun i : Fin s.length => slabChart a b ∘ sideCurve b' k' o o' i) (fun _ => Icc 0 1)
        (fun i => outward (s.get i).2) (fun i => (s.get i).1) ∅) s a b := by
    intro s b' k' o o' hk'
    refine isVertical_graphs hab (fun _ => differentiable_const _)
      (fun i => differentiable_sideY b' k' o o' i)
      ⟨fun i => contDiff_slabChart.comp (contDiff_sideCurve b' k' o o' i),
        fun _ => ⟨0, 1, zero_lt_one, rfl⟩, fun i => ?_, fun i u _ => Or.inr ?_,
        fun i j s _ t _ e => hsides hk' i j s t (slabChart_injective hab e)⟩
      fun i j hij t _ => sideY_strictMono hk' hij t
    · cases (s.get i).2 <;> simp [outward]
    · show deriv (slabChart a b ∘ sideCurve b' k' o o' i) u 1 ≠ 0
      rw [deriv_slabChart_comp a b ((contDiff_sideCurve b' k' o o' i).differentiable (by simp) u),
        slabLinear_apply]
      simp [deriv_sideCurve, hba.ne']
  refine ⟨harcs, ⟨P, Q, ?_, ?_, fun y _ => hPQ y, ?_, ?_, ?_, ?_⟩, ?_, by linarith,
    ?_, ?_, ?_⟩
  · exact ((continuous_const.mul (((isFlatPath_const _).wrap _ _).contDiff.continuous.comp
      (by fun_prop))).sub continuous_const).continuousOn
  · exact ((continuous_const.mul (((isFlatPath_const _).wrap _ _).contDiff.continuous.comp
      (by fun_prop))).sub continuous_const).continuousOn
  · intro z hz _
    rcases hz with hz | hz
    · rw [ribbonSet_arcPicture] at hz
      obtain ⟨((i | i) | i), u, hu, rfl⟩ := mem_iUnion.1 hz
      exacts [⟨(hside i u).ne, ((hside i u).trans (hPQ _)).ne⟩,
        ⟨(hmid i u hu).1.ne', (hmid i u hu).2.ne⟩,
        ⟨((hPQ _).trans (hside' i u)).ne', (hside' i u).ne'⟩]
    · obtain ⟨e, he, p, rfl⟩ := mem_iUnion₂.1 hz
      exact ⟨(hKw e he p).1.ne', (hKw e he p).2.ne⟩
  · rw [restrict_arcPicture (fun i : Fin L => Sum.inl (Sum.inl i))
      ?_ ?_ (K' := ∅) ?_]
    · exact hvert x.left 0 (1 / 2) 0 0 (by norm_num)
    · exact fun i u hu => ⟨hI _ u hu, hside i u⟩
    · rintro ((i | i) | i) hi u hu ⟨-, hu'⟩
      exacts [hi ⟨i, rfl⟩, (hmid i u hu).1.not_gt hu', ((hPQ _).trans (hside' i u)).not_gt hu']
    · exact eq_empty_iff_forall_notMem.2 fun e ⟨he, p, hp⟩ => (hKw e he p).1.not_gt hp.2
  · rw [restrict_arcPicture (fun i : ι => Sum.inl (Sum.inr i))
      ?_ ?_ (K' := K) ?_]
    · exact h.elementary
    · exact fun i u hu => ⟨hI _ u hu, hmid i u hu⟩
    · rintro ((i | i) | i) hi u hu ⟨-, hl, hr⟩
      exacts [(hside i u).not_gt hl, hi ⟨i, rfl⟩, (hside' i u).not_gt hr]
    · refine Set.ext fun e => ⟨fun he => he.1, fun he => ⟨he, ⟨0, left_mem_Icc.2 zero_le_one⟩,
        ?_, hKw e he _⟩⟩
      obtain ⟨w, hw, -, ⟨h1, h2⟩, -⟩ := h.coupons e he ⟨0, left_mem_Icc.2 zero_le_one⟩
      rw [hw]
      constructor <;> simp [slabChart] <;> nlinarith
  · rw [restrict_arcPicture (fun i : Fin x.right.length => Sum.inr i)
      ?_ ?_ (K' := ∅) ?_]
    · exact hvert x.right (3 / 4) (1 / 4) (L + G) (L + G') (by norm_num)
    · exact fun i u hu => ⟨hI _ u hu, hside' i u⟩
    · rintro ((i | i) | i) hi u hu ⟨-, hu'⟩
      exacts [((hside i u).trans (hPQ _)).not_gt hu', (hmid i u hu).2.not_gt hu', hi ⟨i, rfl⟩]
    · exact eq_empty_iff_forall_notMem.2 fun e ⟨he, p, hp⟩ => (hKw e he p).2.not_gt hp.2
  · intro z hz
    obtain ⟨w, rfl, hX, hY', hZ⟩ : ∃ w, slabChart a b w = z ∧ w.1 ∈ Ioo (0 : ℝ) 1 ∧
        w.2.1 ∈ Ioo (0 : ℝ) 1 ∧ w.2.2 ∈ Icc (0 : ℝ) 1 := by
      rcases hz with hz | hz
      · rw [ribbonSet_arcPicture] at hz
        obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hz
        exact ⟨_, rfl, h.sliceCurves_mem i hu⟩
      · obtain ⟨e, he, p, rfl⟩ := mem_iUnion₂.1 hz
        obtain ⟨w, hw, h1, h2, h3, -, h5⟩ := h.coupons e he p
        refine ⟨w, hw.symm, h1, ⟨h3, h5.trans ?_⟩, by linarith [h2.1], by linarith [h2.2]⟩
        exact (wrapPath_lt (isFlatPath_const _) (isFlatPath_const _) (by simp)
          (fun _ _ => by norm_num) (by simp) _).trans_eq (wrapPath_const 1 _)
    simp only [abs_lt, slabChart, mem_Icc]
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> simp <;> nlinarith [hX.1, hX.2, hY'.1, hY'.2, hZ.1,
        hZ.2]
  · have hband : IsRowBand (sliceCurves x c) (sliceParams x J) (sliceSigns x σ)
        (sliceColours x k) 0 x.src (Icc 0 (1 / 12)) := by
      have hl := (isRowBand_side (s := x.left) 0 (1 / 2) 0 0).1
      have hm : IsRowBand c J σ k (0 + x.left.length) x.gen.src (Icc 0 (1 / 12)) := by
        rw [zero_add]; exact h.bottom
      have hr := (isRowBand_side (s := x.right) (3 / 4) (1 / 4) (L + G) (L + G')).1
      have := (hl.append hm).append (s' := x.right) (by
        rw [List.length_append, zero_add]; exact hr)
      rwa [List.append_assoc] at this
    have := hband.isStraightRow (K := K) hab hdiff harcs fun e he p hp => ?_
    · rwa [show a + 0 * (b - a) = a by ring, show a + 1 / 12 * (b - a) = a + (b - a) / 12 by ring]
        at this
    · obtain ⟨w, hw, -, hw2, -⟩ := h.coupons e he p
      rw [hw, slabChart_height] at hp
      nlinarith [hw2.1, hp.2]
  · have hband : IsRowBand (sliceCurves x c) (sliceParams x J) (sliceSigns x σ)
        (sliceColours x k) 0 x.tgt (Icc (11 / 12) 1) := by
      have hl := (isRowBand_side (s := x.left) 0 (1 / 2) 0 0).2
      have hm : IsRowBand c J σ k (0 + x.left.length) x.gen.tgt (Icc (11 / 12) 1) := by
        rw [zero_add]; exact h.top
      have hr := (isRowBand_side (s := x.right) (3 / 4) (1 / 4) (L + G) (L + G')).2
      have := (hl.append hm).append (s' := x.right) (by
        rw [List.length_append, zero_add]; exact hr)
      rwa [List.append_assoc] at this
    have := hband.isStraightRow (K := K) hab hdiff harcs fun e he p hp => ?_
    · rwa [show a + 11 / 12 * (b - a) = b - (b - a) / 12 by ring,
        show a + 1 * (b - a) = b by ring] at this
    · obtain ⟨w, hw, -, hw2, -⟩ := h.coupons e he p
      rw [hw, slabChart_height] at hp
      nlinarith [hw2.2, hp.1]
  · intro i
    rcases i with (i | i) | i
    · refine ⟨0, left_mem_Icc.2 zero_le_one, Or.inl ?_⟩
      show slabChart a b (sideCurve 0 (1 / 2) 0 0 i 0) 1 = a
      simp [sideCurve, graphCurve, slabChart]
    · obtain ⟨u, hu, h0⟩ := h.face i
      refine ⟨u, hu, h0.imp (fun e => ?_) fun e => ?_⟩
      · show slabChart a b (c i u) 1 = a
        rw [slabChart_height, e, zero_mul, add_zero]
      · show slabChart a b (c i u) 1 = b
        rw [slabChart_height, e, one_mul, add_sub_cancel]
    · refine ⟨0, left_mem_Icc.2 zero_le_one, Or.inl ?_⟩
      show slabChart a b (sideCurve (3 / 4) (1 / 4) (L + G) (L + G') i 0) 1 = a
      simp [sideCurve, graphCurve, slabChart]

end RibbonSkein.OtherBridge
