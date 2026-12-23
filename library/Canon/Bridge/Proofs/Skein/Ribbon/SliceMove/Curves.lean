import Canon.Bridge.Proofs.Skein.Ribbon.Arcs
import Canon.Bridge.Proofs.Skein.Ribbon.StraightWord

/-!
# The curves of a slice

A picture of a slice consists of curves over the heights: one for each strand on either side and
those of its elementary tangle between them, ordered from left to right. Two pictures of one slice
have their curves in the same order, so they agree where both consist of the same straight row, and
in a picture with arcs the curves are smooth graphs where they are not horizontal.

## Main definitions

* `RibbonSkein.OtherBridge.SliceIndex`: the strands of a slice.
* `RibbonSkein.OtherBridge.IsSliceCurves`: the curves of a picture of a slice.

## Main results

* `RibbonSkein.OtherBridge.exists_isSliceCurves`.
* `RibbonSkein.OtherBridge.IsSliceCurves.eq_of_straightRow`.
* `RibbonSkein.OtherBridge.IsSliceCurves.exists_graph`.
* `RibbonSkein.OtherBridge.IsSliceCurves.exists_band`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd SlicedTangle)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture columnBox IsFramedLeft coord IsStrands
  IsVertical IsSlice IsStraightRow)
open Canon.Skein.RibbonTangle (restrict_ribbonSet)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The strands of a slice: those on the left, `k` of its elementary tangle, those on the right. -/
abbrev SliceIndex (x : SlicedTangle.Slice κ Coupon) (k : ℕ) : Type :=
  Fin x.left.length ⊕ Fin k ⊕ Fin x.right.length

namespace SliceIndex

variable {x : SlicedTangle.Slice κ Coupon} {k : ℕ} {l r : ℕ}

/-- The first index is to the left of the second in every picture of the slice. -/
def Before : Fin l ⊕ Fin k ⊕ Fin r → Fin l ⊕ Fin k ⊕ Fin r → Prop
  | .inl i, .inl j => i < j
  | .inl _, .inr _ => True
  | .inr (.inl _), .inr (.inr _) => True
  | .inr (.inr i), .inr (.inr j) => i < j
  | _, _ => False

/-- Two strands are in a fixed order or are both of the elementary tangle. -/
theorem before_trichotomy {i j : Fin l ⊕ Fin k ⊕ Fin r} (h : i ≠ j) :
    Before i j ∨ Before j i ∨
      ∃ u v : Fin k, u ≠ v ∧ i = .inr (.inl u) ∧ j = .inr (.inl v) := by
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp_all [Before, lt_or_lt_iff_ne]

/-- The bound of a strand: `v` for those on the sides, `f` for those of the elementary tangle. -/
def bound (v : ℝ) (f : Fin k → ℝ) : Fin l ⊕ Fin k ⊕ Fin r → ℝ :=
  Sum.elim (fun _ => v) (Sum.elim f fun _ => v)

/-- The end of a strand. -/
def endAt (e : Fin k → TangleEnd κ) : SliceIndex x k → TangleEnd κ :=
  Sum.elim x.left.get (Sum.elim e x.right.get)

end SliceIndex

open SliceIndex

/-- Between the heights `a` and `b` the picture consists of curves over the heights, ordered from
left to right as the strands of the slice, the coupons between the two sides. -/
structure IsSliceCurves (P : SpacePicture κ Coupon) (x : SlicedTangle.Slice κ Coupon) (a b : ℝ)
    {k : ℕ} (lo hi : Fin k → ℝ) (e : Fin k → TangleEnd κ)
    (γ : SliceIndex x k → ℝ → (EuclideanSpace ℝ (Fin 3))) :
    Prop where
  continuousOn : ∀ i, ContinuousOn (γ i) (Icc (bound a lo i) (bound b hi i))
  height : ∀ i, ∀ y ∈ Icc (bound a lo i) (bound b hi i), γ i y 1 = y
  covered : P.ribbonSet = ⋃ i, γ i '' Icc (bound a lo i) (bound b hi i)
  framed_left : ∀ d ∈ P.ribbons, IsFramedLeft d
  ends : ∀ d ∈ P.ribbons, ∀ i, ∀ y ∈ Ioo (bound a lo i) (bound b hi i), d.framed.proj = γ i y →
    d.colour = (endAt e i).1 ∧
      bif (endAt e i).2 then 0 < coord 1 d.direction else coord 1 d.direction < 0
  ordered : ∀ i j, Before i j → ∀ y ∈ Icc (bound a lo i) (bound b hi i),
    y ∈ Icc (bound a lo j) (bound b hi j) → γ i y 0 < γ j y 0
  left_lt_coupon : ∀ c ∈ P.coupons, ∀ p i, (c.1 p 1) ∈ Icc a b ∧
    γ (.inl i) (c.1 p 1) 0 < c.1 p 0
  coupon_lt_right : ∀ c ∈ P.coupons, ∀ p i, (c.1 p 1) ∈ Icc a b ∧
    c.1 p 0 < γ (.inr (.inr i)) (c.1 p 1) 0

variable {P : SpacePicture κ Coupon} {x : SlicedTangle.Slice κ Coupon} {a b : ℝ} {k : ℕ}
  {lo hi : Fin k → ℝ} {e : Fin k → TangleEnd κ}
  {γ : SliceIndex x k → ℝ → (EuclideanSpace ℝ (Fin 3))}

/-- **The curves of a slice.** The curves of the three parts of a slice are curves of the slice,
and its coupons are those of the middle part. -/
theorem exists_isSliceCurves (h : IsSlice P x a b) (hin : ∀ z ∈ P.points, z 1 ∈ Icc a b)
    {k : ℕ} {e : Fin k → TangleEnd κ} {S : Set ((Icc (0 : ℝ × ℝ) 1 → (EuclideanSpace ℝ (Fin 3))) ×
      Canon.CouponLabel κ Coupon) → (Fin k → ℝ) → (Fin k → ℝ) →
          (Fin k → ℝ → (EuclideanSpace ℝ (Fin 3))) → Prop}
    (hmid : ∀ R : SpacePicture κ Coupon, Canon.Skein.IsElementary R a b x.gen →
      ∃ lo hi γ, IsStrands R e lo hi γ ∧ S R.coupons lo hi γ) :
    ∃ lo hi γ, S P.coupons lo hi (fun u => γ (.inr (.inl u))) ∧
      IsSliceCurves P x a b lo hi e γ := by
  obtain ⟨p, q, -, -, hpq, hwall, hl, hm, hr⟩ := h
  obtain ⟨hlc, γl, ⟨hlcont, hlh, hlset, hld⟩, hlord⟩ := hl
  obtain ⟨hrc, γr, ⟨hrcont, hrh, hrset, hrd⟩, hrord⟩ := hr
  obtain ⟨lo, hi, γm, ⟨hmcont, hmh, hmset, hmd⟩, hS⟩ := hmid _ hm
  set L : Set (EuclideanSpace ℝ (Fin 3)) := {z | z 1 ∈ Icc a b ∧ z 0 < p (z 1)}
  set N : Set (EuclideanSpace ℝ (Fin 3)) := {z | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)}
  set R : Set (EuclideanSpace ℝ (Fin 3)) := {z | z 1 ∈ Icc a b ∧ q (z 1) < z 0}
  have htri : ∀ z ∈ P.points, z ∈ L ∨ z ∈ N ∨ z ∈ R := fun z hz => by
    have hy := hin z hz
    obtain ⟨hp, hq⟩ := hwall z hz hy
    rcases hp.lt_or_gt with h | h
    · exact Or.inl ⟨hy, h⟩
    rcases hq.lt_or_gt with h' | h'
    · exact Or.inr (Or.inl ⟨hy, h, h'⟩)
    · exact Or.inr (Or.inr ⟨hy, h'⟩)
  have hpart : ∀ {U : Set (EuclideanSpace ℝ (Fin 3))} {n : ℕ} {l u : Fin n → ℝ}
      {δ : Fin n → ℝ → (EuclideanSpace ℝ (Fin 3))},
      (P.restrict U).ribbonSet = ⋃ i, δ i '' Icc (l i) (u i) →
      ∀ i, ∀ y ∈ Icc (l i) (u i), δ i y ∈ P.ribbonSet ∧ δ i y ∈ U := fun {U _ _ _ δ} hs i y hy => by
    have hm' : δ i y ∈ (P.restrict U).ribbonSet := hs ▸ mem_iUnion.2 ⟨i, y, hy, rfl⟩
    rwa [restrict_ribbonSet] at hm'
  have hcouponMid : ∀ c ∈ P.coupons, ∀ s, c.1 s ∈ N := fun c hc s => by
    have hs : c.1 s ∈ P.points := Or.inr (mem_iUnion₂.2 ⟨c, hc, s, rfl⟩)
    rcases htri _ hs with h | h | h
    · exact absurd (hlc ▸ ⟨hc, s, h⟩ : c ∈ (∅ : Set _)) (notMem_empty c)
    · exact h
    · exact absurd (hrc ▸ ⟨hc, s, h⟩ : c ∈ (∅ : Set _)) (notMem_empty c)
  have hmc : (P.restrict N).coupons = P.coupons := by
    ext c
    exact ⟨And.left, fun hc => ⟨hc, ⟨0, left_mem_Icc.2 zero_le_one⟩, hcouponMid c hc _⟩⟩
  rw [hmc] at hS
  refine ⟨lo, hi, Sum.elim γl (Sum.elim γm γr), hS, ⟨?_, ?_, ?_, fun d hd => ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (i | i | i)
    exacts [hlcont i, hmcont i, hrcont i]
  · rintro (i | i | i)
    exacts [hlh i, hmh i, hrh i]
  · refine Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases htri z (Or.inl hz) with h | h | h
      · have : z ∈ (P.restrict L).ribbonSet := by rw [restrict_ribbonSet]; exact ⟨hz, h⟩
        rw [hlset] at this
        obtain ⟨i, hi⟩ := mem_iUnion.1 this
        exact mem_iUnion.2 ⟨.inl i, hi⟩
      · have : z ∈ (P.restrict N).ribbonSet := by rw [restrict_ribbonSet]; exact ⟨hz, h⟩
        rw [hmset] at this
        obtain ⟨i, hi⟩ := mem_iUnion.1 this
        exact mem_iUnion.2 ⟨.inr (.inl i), hi⟩
      · have : z ∈ (P.restrict R).ribbonSet := by rw [restrict_ribbonSet]; exact ⟨hz, h⟩
        rw [hrset] at this
        obtain ⟨i, hi⟩ := mem_iUnion.1 this
        exact mem_iUnion.2 ⟨.inr (.inr i), hi⟩
    · obtain ⟨i | i | i, y, hy, rfl⟩ := mem_iUnion.1 hz
      exacts [(hpart hlset i y hy).1, (hpart hmset i y hy).1, (hpart hrset i y hy).1]
  · rcases htri _ (Or.inl (mem_image_of_mem _ hd)) with h | h | h
    exacts [(hld d ⟨hd, h⟩).1, (hmd d ⟨hd, h⟩).1, (hrd d ⟨hd, h⟩).1]
  · rintro d hd (i | i | i) y hy he
    exacts [(hld d ⟨hd, he ▸ (hpart hlset i y (Ioo_subset_Icc_self hy)).2⟩).2 i y hy he,
      (hmd d ⟨hd, he ▸ (hpart hmset i y (Ioo_subset_Icc_self hy)).2⟩).2 i y hy he,
      (hrd d ⟨hd, he ▸ (hpart hrset i y (Ioo_subset_Icc_self hy)).2⟩).2 i y hy he]
  · have side : ∀ {U : Set (EuclideanSpace ℝ (Fin 3))} {n : ℕ} {l u : Fin n → ℝ}
        {δ : Fin n → ℝ → (EuclideanSpace ℝ (Fin 3))},
        (P.restrict U).ribbonSet = ⋃ i, δ i '' Icc (l i) (u i) →
        (∀ i, ∀ y ∈ Icc (l i) (u i), δ i y 1 = y) →
        ∀ i, ∀ y ∈ Icc (l i) (u i), δ i y ∈ U ∧ δ i y 1 = y := fun hs hh i y hy =>
      ⟨(hpart hs i y hy).2, hh i y hy⟩
    rintro (i | i | i) (j | j | j) hB y hi' hj'
    all_goals first
      | exact hlord i j hB y hi'
      | exact hrord i j hB y hi'
      | exact hB.elim
      | skip
    · obtain ⟨⟨-, h1⟩, e1⟩ := side hlset hlh i y hi'
      obtain ⟨⟨-, h2, -⟩, e2⟩ := side hmset hmh j y hj'
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [e1] at h1
      rw [e2] at h2
      linarith
    · obtain ⟨⟨hy', h1⟩, e1⟩ := side hlset hlh i y hi'
      obtain ⟨⟨-, h2⟩, e2⟩ := side hrset hrh j y hj'
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [e1] at h1 hy'
      rw [e2] at h2
      linarith [hpq y hy']
    · obtain ⟨⟨-, -, h1⟩, e1⟩ := side hmset hmh i y hi'
      obtain ⟨⟨-, h2⟩, e2⟩ := side hrset hrh j y hj'
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [e1] at h1
      rw [e2] at h2
      linarith
  · intro c hc s i
    obtain ⟨hy, h1, -⟩ := hcouponMid c hc s
    obtain ⟨-, h2⟩ := (hpart hlset i _ hy).2
    rw [hlh i _ hy] at h2
    exact ⟨hy, h2.trans h1⟩
  · intro c hc s i
    obtain ⟨hy, -, h1⟩ := hcouponMid c hc s
    obtain ⟨-, h2⟩ := (hpart hrset i _ hy).2
    rw [hrh i _ hy] at h2
    exact ⟨hy, h1.trans h2⟩

/-- Two numberings of one finite set of numbers that order every pair alike are equal. -/
theorem eq_of_same_order {ι : Type*} [Finite ι] {f f' : ι → ℝ}
    (h : ∀ i j, i ≠ j → 0 < (f i - f j) * (f' i - f' j)) (hr : range f = range f') : f = f' := by
  let := Fintype.ofFinite ι
  classical
  have hmono : ∀ i j, f i < f j → f' i < f' j := fun i j hij => by
    have := h i j fun e => hij.ne (congrArg f e)
    nlinarith
  have hinj : Injective f := fun i j e => by_contra fun hne => by simpa [e] using h i j hne
  let : LinearOrder ι := LinearOrder.lift' f hinj
  have hf : StrictMono f := fun _ _ hij => hij
  have hf' : StrictMono f' := fun i j hij => hmono i j hij
  exact (hf.range_inj hf').1 hr

namespace IsSliceCurves

/-- Two pictures of one slice have strands that are in a fixed order apart in the same sense. -/
theorem apart {P' : SpacePicture κ Coupon} {lo' hi' : Fin k → ℝ}
    {γ' : SliceIndex x k → ℝ → (EuclideanSpace ℝ (Fin 3))} (h : IsSliceCurves P x a b lo hi e γ)
    (h' : IsSliceCurves P' x a b lo' hi' e γ') {i j : SliceIndex x k}
    (hB : Before i j ∨ Before j i) {y y' : ℝ} (hi₁ : y ∈ Icc (bound a lo i) (bound b hi i))
    (hj₁ : y ∈ Icc (bound a lo j) (bound b hi j))
    (hi₂ : y' ∈ Icc (bound a lo' i) (bound b hi' i))
    (hj₂ : y' ∈ Icc (bound a lo' j) (bound b hi' j)) :
    0 < (γ i y 0 - γ j y 0) * (γ' i y' 0 - γ' j y' 0) := by
  rcases hB with hB | hB
  · exact mul_pos_of_neg_of_neg (sub_neg.2 (h.ordered i j hB y hi₁ hj₁))
      (sub_neg.2 (h'.ordered i j hB y' hi₂ hj₂))
  · exact mul_pos (sub_pos.2 (h.ordered j i hB y hj₁ hi₁))
      (sub_pos.2 (h'.ordered j i hB y' hj₂ hi₂))

/-- **Two pictures of one slice agree in a straight row.** At a height of the same straight row,
where the same strands are present and ordered alike, the curves are equal. -/
theorem eq_of_straightRow {P' : SpacePicture κ Coupon} {lo' hi' : Fin k → ℝ}
    {γ' : SliceIndex x k → ℝ → (EuclideanSpace ℝ (Fin 3))} (h : IsSliceCurves P x a b lo hi e γ)
    (h' : IsSliceCurves P' x a b lo' hi' e γ') {s : List (TangleEnd κ)} {pl : Fin s.length → ℝ}
    {a' b' y : ℝ} (hy : y ∈ Icc a' b') (hrow : IsStraightRow P s pl a' b')
    (hrow' : IsStraightRow P' s pl a' b')
    (hbox : ∀ z ∈ P.ribbonSet ∪ P'.ribbonSet, z 1 = y → |z 0| ≤ 1 ∧ |z 2| ≤ 1)
    (hS : ∀ i : SliceIndex x k, y ∈ Icc (bound a lo i) (bound b hi i) ↔
        y ∈ Icc (bound a lo' i) (bound b hi' i))
    (hmid : ∀ u v : Fin k, u ≠ v → y ∈ Icc (lo u) (hi u) → y ∈ Icc (lo v) (hi v) →
      0 < (γ (.inr (.inl u)) y 0 - γ (.inr (.inl v)) y 0) *
        (γ' (.inr (.inl u)) y 0 - γ' (.inr (.inl v)) y 0))
    {i : SliceIndex x k} (hi₀ : y ∈ Icc (bound a lo i) (bound b hi i)) : γ i y = γ' i y := by
  set ι := {i : SliceIndex x k // y ∈ Icc (bound a lo i) (bound b hi i)}
  have key : ∀ (P : SpacePicture κ Coupon) (lo hi : Fin k → ℝ)
      (γ : SliceIndex x k → ℝ → (EuclideanSpace ℝ (Fin 3))),
      IsSliceCurves P x a b lo hi e γ → IsStraightRow P s pl a' b' →
      (∀ z ∈ P.ribbonSet, z 1 = y → |z 0| ≤ 1 ∧ |z 2| ≤ 1) →
      (∀ i, y ∈ Icc (bound a lo i) (bound b hi i) → ∃ j, γ i y = !₂[pl j, y, 0]) ∧
        ∀ j, ∃ i, y ∈ Icc (bound a lo i) (bound b hi i) ∧ γ i y = !₂[pl j, y, 0] := by
    intro P lo hi γ h hrow hbox
    constructor
    · intro i hi
      have hm : γ i y ∈ P.ribbonSet := h.covered ▸ mem_iUnion.2 ⟨i, y, hi, rfl⟩
      have he := h.height i y hi
      obtain ⟨j, hj⟩ := hrow.exists_place hm
        ⟨(hbox _ hm he).1, (hbox _ hm he).2, by rw [he]; exact hy⟩
      exact ⟨j, hj.trans (by rw [he])⟩
    · intro j
      have hm := hrow.covered j y hy
      rw [h.covered] at hm
      obtain ⟨i, y', hy', he⟩ := mem_iUnion.1 hm
      obtain rfl : y' = y := by
          simpa [h.height i y' hy'] using congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 1) he
      exact ⟨i, hy', he⟩
  obtain ⟨h1, h2⟩ := key P lo hi γ h hrow fun z hz => hbox z (Or.inl hz)
  obtain ⟨h1', h2'⟩ := key P' lo' hi' γ' h' hrow' fun z hz => hbox z (Or.inr hz)
  have hfeq : (fun i : ι => γ i.1 y 0) = fun i : ι => γ' i.1 y 0 := by
    refine eq_of_same_order ?_ (Set.ext fun t => ⟨?_, ?_⟩)
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      rcases before_trichotomy (fun e => hij (Subtype.ext e) : i ≠ j) with
        hB | hB | ⟨u, v, huv, rfl, rfl⟩
      exacts [h.apart h' (Or.inl hB) hi hj ((hS i).1 hi) ((hS j).1 hj),
        h.apart h' (Or.inr hB) hi hj ((hS i).1 hi) ((hS j).1 hj), hmid u v huv hi hj]
    · rintro ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨j, hj⟩ := h1 i hi
      obtain ⟨i', hi', hi'e⟩ := h2' j
      exact ⟨⟨i', (hS i').2 hi'⟩, by simp [hj, hi'e]⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨j, hj⟩ := h1' i ((hS i).1 hi)
      obtain ⟨i', hi', hi'e⟩ := h2 j
      exact ⟨⟨i', hi'⟩, by simp [hj, hi'e]⟩
  obtain ⟨j, hj⟩ := h1 i hi₀
  obtain ⟨j', hj'⟩ := h1' i ((hS i).1 hi₀)
  have : pl j = pl j' := by simpa [hj, hj'] using congrFun hfeq ⟨i, hi₀⟩
  rw [hj, hj', this]

/-- **The curves are smooth graphs.** In the part in the column of a picture with arcs, a curve is
a smooth graph along which the ribbons run where its ends are not horizontal. -/
theorem exists_graph {W : SpacePicture κ Coupon}
    (h : IsSliceCurves (W.restrict (columnBox a b)) x a b lo hi e γ) (hW : HasArcs W univ)
    (i : SliceIndex x k) {u v : ℝ} (huv : u < v) (hu : bound a lo i ≤ u) (hv : v ≤ bound b hi i)
    (hne : ∀ y ∈ Icc u v, y = bound a lo i ∨ y = bound b hi i →
      ∀ d ∈ W.ribbons, d.framed.proj = γ i y → coord 1 d.direction ≠ 0) :
    ∃ g : ℝ → (EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ g ∧ (∀ y, g y 1 = y) ∧
        EqOn g (γ i) (Icc u v) ∧
      ∀ d ∈ W.ribbons, ∀ y ∈ Icc u v, d.framed.proj = γ i y →
        ∃ r : ℝ, r ≠ 0 ∧ (d.direction.2 : (EuclideanSpace ℝ (Fin 3))) = r • deriv g y := by
  have hsub : Icc u v ⊆ Icc (bound a lo i) (bound b hi i) := Icc_subset_Icc hu hv
  have hmem : ∀ y ∈ Icc u v, γ i y ∈ W.ribbonSet ∧ γ i y ∈ columnBox a b := fun y hy => by
    have : γ i y ∈ (W.restrict (columnBox a b)).ribbonSet :=
      h.covered ▸ mem_iUnion.2 ⟨i, y, hsub hy, rfl⟩
    rwa [restrict_ribbonSet] at this
  refine hW.exists_graph huv ((h.continuousOn i).mono hsub)
    (fun y hy => ⟨(hmem y hy).1, mem_univ _⟩) (fun y hy => h.height i y (hsub hy))
    fun d hd y hy he => ?_
  rcases (hsub hy).1.eq_or_lt with e1 | h1
  · exact hne y hy (Or.inl e1.symm) d hd he
  rcases (hsub hy).2.eq_or_lt with e2 | h2
  · exact hne y hy (Or.inr e2) d hd he
  have hdir := (h.ends d ⟨hd, he ▸ (hmem y hy).2⟩ i y ⟨h1, h2⟩ he).2
  cases hb : (endAt e i).2 <;> simp only [hb, cond_true, cond_false] at hdir
  exacts [hdir.ne, hdir.ne']

/-- Strands in a fixed order are apart at any heights near one where both are present. -/
theorem exists_band (h : IsSliceCurves P x a b lo hi e γ) (m : ℝ) :
    ∃ δ > 0, ∀ i j, Before i j → m ∈ Icc (bound a lo i) (bound b hi i) →
      m ∈ Icc (bound a lo j) (bound b hi j) →
      ∀ y ∈ Icc (bound a lo i) (bound b hi i), ∀ y' ∈ Icc (bound a lo j) (bound b hi j),
        |y - m| ≤ δ → |y' - m| ≤ δ → γ i y 0 < γ j y' 0 := by
  have hc : ∀ i, m ∈ Icc (bound a lo i) (bound b hi i) → ∀ ε > 0, ∀ᶠ y in 𝓝 m,
      y ∈ Icc (bound a lo i) (bound b hi i) → |γ i y 0 - γ i m 0| < ε := fun i hm₀ ε hε => by
    refine eventually_nhdsWithin_iff.1 ?_
    have hcont : ContinuousWithinAt (fun y => γ i y 0) (Icc (bound a lo i) (bound b hi i)) m :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.comp_continuousWithinAt
        (h.continuousOn i m hm₀)
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.1 hcont ε hε)
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (m, m), ∀ i j, Before i j →
      m ∈ Icc (bound a lo i) (bound b hi i) → m ∈ Icc (bound a lo j) (bound b hi j) →
      p.1 ∈ Icc (bound a lo i) (bound b hi i) → p.2 ∈ Icc (bound a lo j) (bound b hi j) →
        γ i p.1 0 < γ j p.2 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hh : Before i j ∧ m ∈ Icc (bound a lo i) (bound b hi i) ∧
        m ∈ Icc (bound a lo j) (bound b hi j)
    · obtain ⟨hB, hi₁, hj₁⟩ := hh
      set ε := (γ j m 0 - γ i m 0) / 2
      have hεe : 2 * ε = γ j m 0 - γ i m 0 := by simp only [ε]; ring
      have hε : 0 < ε := by linarith [h.ordered i j hB m hi₁ hj₁]
      rw [nhds_prod_eq]
      filter_upwards [(hc i hi₁ ε hε).prod_inl _, (hc j hj₁ ε hε).prod_inr _] with p hp hq
      intro _ _ _ hp₁ hq₁
      linarith [(abs_lt.1 (hp hp₁)).2, (abs_lt.1 (hq hq₁)).1]
    · exact Eventually.of_forall fun p hB hi₁ hj₁ => absurd ⟨hB, hi₁, hj₁⟩ hh
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / 2, by linarith, fun i j hB hi₁ hj₁ y hy y' hy' hd hd' => ?_⟩
  refine @hball (y, y') ?_ i j hB hi₁ hj₁ hy hy'
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (by linarith) (by linarith)

end IsSliceCurves

end RibbonSkein.OtherBridge
