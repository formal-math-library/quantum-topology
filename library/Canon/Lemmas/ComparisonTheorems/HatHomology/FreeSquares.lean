/-
Signs of the empty rectangles that avoid one marked cell in every column of a toroidal grid.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.CyclicCocycle
import Canon.Lemmas.FloerApplications.Signs.Grid.TildeGauge
import Canon.Lemmas.Grid.Gauge

/-!
# Signs of the rectangles that avoid one cell of every column

Mark one cell `(i, m i)` in every column of the toroidal grid, and let a function `T` attach a unit
to every empty rectangle so that its products along the two decompositions of a domain without
marked cells agree.

From a state to its product with the transposition of two neighbouring columns there is exactly one
rectangle of width one without marked cells, in one of the two directions.  So `T` is a function on
the edges of the Cayley graph of the symmetric group for the cyclically adjacent transpositions.  Of
three rows between the three points on two neighbouring columns one has no marked cell, which gives
the hexagons.  Rectangles of greater width are cut off along their left sides, above or below.
Hence `T` is, on the rectangles without marked cells, a gauge times a function on the cells of the
last column.

## Main definitions

* `ComparisonTheorems.HatHomology.IsFreeFlat`: the products along the two decompositions of a domain
  without marked cells agree.

## Main results

* `ComparisonTheorems.HatHomology.IsFreeFlat.exists_gauge`: the gauge.
-/

namespace ComparisonTheorems.HatHomology

open Equiv Grid FarFloer.Signs

variable {n : ℕ}

/-- A function on empty rectangles has equal products along the two decompositions of every domain
that contains none of the cells `(i, m i)`. -/
def IsFreeFlat (m : Fin n → Fin n) (T : EmptyRectB n → ℤˣ) : Prop :=
  ∀ r₁ r₂ r₁' r₂' : EmptyRectB n,
    r₁.tgt = r₂.src → r₁'.tgt = r₂'.src → r₁.src = r₁'.src → r₂.tgt = r₂'.tgt →
    juxt r₁ r₂ = juxt r₁' r₂' → (∀ i, juxt r₁ r₂ (i, m i) = 0) → [r₁, r₂, r₁', r₂'].Nodup →
    T r₁ * T r₂ = T r₁' * T r₂'

/-- The rectangle that starts at `x` and has the columns `a` and `b` contains none of the cells
`(i, m i)`. -/
def FreeAt (m : Fin n → Fin n) (x : Perm (Fin n)) (a b : Fin n) : Prop :=
  ∀ i, InArc a b i → ¬ InArc (x a) (x b) (m i)

variable {m : Fin n → Fin n} {T : EmptyRectB n → ℤˣ}

/-- A rectangle without marked cells does not meet them. -/
theorem FreeAt.colChain_eq_zero {x : Perm (Fin n)} {a b : Fin n} (h : FreeAt m x a b) (i : Fin n) :
    colChain x a b i (m i) = 0 := by
  unfold colChain arcInd
  by_cases hi : InArc a b i
  · rw [if_neg (h i hi), mul_zero]
  · rw [if_neg hi, zero_mul]

/-- The products along two decompositions of a domain without marked cells, by columns. -/
theorem IsFreeFlat.raw_flip (hT : IsFreeFlat m T) {x : Perm (Fin n)}
    {a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : Fin n} (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (e1 : EmptyAt x a₁ b₁) (e2 : EmptyAt (x * swap a₁ b₁) a₂ b₂)
    (f1 : FreeAt m x a₁ b₁) (f2 : FreeAt m (x * swap a₁ b₁) a₂ b₂)
    (h : IsFlip x a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂') :
    raw T x a₁ b₁ * raw T (x * swap a₁ b₁) a₂ b₂ =
      raw T x a₁' b₁' * raw T (x * swap a₁' b₁') a₂' b₂' := by
  obtain ⟨h1', h2', e1', e2', hend, hchain, hne, -⟩ := h
  rw [raw_eq T h1 e1, raw_eq T h2 e2, raw_eq T h1' e1', raw_eq T h2' e2']
  refine hT _ _ _ _ rfl rfl rfl hend.symm ?_ (fun i => ?_) ?_
  · funext p
    rw [juxt_apply rfl, juxt_apply rfl]
    exact (hchain p.1 p.2).symm
  · rw [juxt_apply rfl]
    exact (congrArg₂ (· + ·) (f1.colChain_eq_zero i) (f2.colChain_eq_zero i)).trans (add_zero 0)
  · exact nodup_of_ne (EmptyRectB.ofCols_ne_of_src (ne_mul_swap x h1))
      (fun e => hne (congrArg EmptyRectB.tgt e).symm)
      (EmptyRectB.ofCols_ne_of_src (ne_mul_swap x h1'))
      (EmptyRectB.ofCols_ne_of_src (ne_mul_swap x h1).symm)
      (EmptyRectB.ofCols_ne_of_src hne.symm)
      (EmptyRectB.ofCols_ne_of_src (ne_mul_swap x h1'))

/-! ### Rectangles of width one -/

/-- The value of `T` on the rectangle of width one and without marked cells between a state and its
product with the transposition of the columns `i` and `i + 1`. -/
noncomputable def thinEdge (m : Fin n → Fin n) (T : EmptyRectB n → ℤˣ) (x : Perm (Fin n))
    (i : Fin n) : ℤˣ :=
  if InArc (x i) (x (finRotate n i)) (m i) then raw T (x * cycSwap i) i (finRotate n i)
  else raw T x i (finRotate n i)

/-- The value on a rectangle of width one without marked cells that starts at `x`. -/
theorem thinEdge_of_not {x : Perm (Fin n)} {i : Fin n}
    (h : ¬ InArc (x i) (x (finRotate n i)) (m i)) :
    thinEdge m T x i = raw T x i (finRotate n i) :=
  if_neg h

/-- The value on a rectangle of width one without marked cells that ends at `x`. -/
theorem thinEdge_of_inArc {x : Perm (Fin n)} {i : Fin n}
    (h : InArc (x i) (x (finRotate n i)) (m i)) :
    thinEdge m T x i = raw T (x * cycSwap i) i (finRotate n i) :=
  if_pos h

variable (hn : 2 ≤ n)

include hn in
/-- The two ends of a rectangle of width one see the same value. -/
theorem thinEdge_mul_cycSwap (x : Perm (Fin n)) (i : Fin n) :
    thinEdge m T (x * cycSwap i) i = thinEdge m T x i := by
  have hne : x i ≠ x (finRotate n i) := x.injective.ne (finRotate_ne_self hn).symm
  unfold thinEdge
  rw [mul_swap_apply_left, mul_swap_apply_right, mul_assoc, swap_mul_self, mul_one]
  by_cases h : InArc (x i) (x (finRotate n i)) (m i)
  · rw [if_neg (by rwa [inArc_compl hne, not_not]), if_pos h]
  · rw [if_pos (by rwa [inArc_compl hne]), if_neg h]

/-- The cyclic successor of the left side lies between the sides of a wider rectangle. -/
theorem inOpenArc_finRotate {a b : Fin n} (hab : a ≠ b) (hb : b ≠ finRotate n a) :
    InOpenArc a b (finRotate n a) := by
  by_contra h
  refine hb ((forall_not_inOpenArc_iff hab).1 fun i hi => ?_)
  have hv := coe_finRotate_eq a
  simp only [InOpenArc] at h hi
  split_ifs at hv <;> omega

include hn in
/-- A rectangle without marked cells is cut off along the column next to its left side, above it or
below it. -/
theorem IsFreeFlat.raw_eq_left (hT : IsFreeFlat m T) {x : Perm (Fin n)} {a b : Fin n} (hab : a ≠ b)
    (hb : b ≠ finRotate n a) (he : EmptyAt x a b) (hf : FreeAt m x a b) :
    raw T x a b = thinEdge m T x a * raw T (x * cycSwap a) (finRotate n a) b *
      thinEdge m T (x * swap a b) a := by
  set p := finRotate n a with hp
  have hpa : p ≠ a := finRotate_ne_self hn
  have hin : InOpenArc a b p := inOpenArc_finRotate hab hb
  have hxp : InOpenArc (x b) (x a) (x p) :=
    (inOpenArc_compl (x.injective.ne hab) (x.injective.ne hpa) (x.injective.ne hb.symm)).2
      (he _ hin)
  have hma : ¬ InArc (x a) (x b) (m a) := hf a (inArc_left hab)
  have hya : (x * swap a b) a = x b := mul_swap_apply_left x a b
  have hyp : (x * swap a b) p = x p := mul_swap_apply_of_ne x hpa hb.symm
  have hsplit := (inOpenArc_rotate.1 hxp).inArc_split (m a)
  by_cases h : InArc (x b) (x p) (m a)
  · -- the rectangle below
    set y := x * cycSwap a with hy
    have hyx : y * swap a p = x := by rw [hy, mul_assoc, swap_mul_self, mul_one]
    have hy1 : y a = x p := mul_swap_apply_left x a p
    have hy2 : y p = x a := mul_swap_apply_right x a p
    have hm : ¬ InArc (x p) (x a) (m a) := by
      rw [inArc_compl (x.injective.ne hpa.symm), not_not, hsplit]
      exact Or.inr h
    have key := hT.raw_flip hpa.symm hab (emptyAt_finRotate hn y a) (by rwa [hyx])
      (fun i hi => by
        rw [inArc_finRotate_iff hn] at hi
        rwa [hi, hy1, hy2]) (by rwa [hyx])
      (isFlip_left_left_of_not_inOpenArc hpa.symm hab.symm hb (emptyAt_finRotate hn y a)
        (by rwa [hyx]) hin.not_swap)
    have e : x * swap a b * cycSwap a = y * swap p b := by
      rw [hy, mul_assoc, mul_assoc, cycSwap, ← hp, swap_mul_swap_eq_mul_conj a b a p,
        swap_apply_left, swap_apply_of_ne_of_ne hab.symm hb]
    rw [hyx] at key
    rw [thinEdge_of_inArc (by rw [← hp, hsplit]; exact Or.inr h),
      thinEdge_of_inArc (by rw [← hp, hya, hyp]; exact h), e, mul_assoc, ← key, ← mul_assoc,
      Int.units_mul_self, one_mul]
  · -- the rectangle above
    have e2 : EmptyAt (x * swap a b) a p := emptyAt_finRotate hn _ a
    have key := hT.raw_flip hab hpa.symm he e2 hf (fun i hi => by
        rw [inArc_finRotate_iff hn] at hi
        rw [hi, hya, hyp]
        exact h) (isFlip_left_left_of_inOpenArc hab hpa hb.symm he e2 hin)
    rw [thinEdge_of_not (by rw [← hp, hsplit, not_or]; exact ⟨hma, h⟩),
      thinEdge_of_not (by rw [← hp, hya, hyp]; exact h), ← key, mul_assoc, Int.units_mul_self,
      mul_one]

include hn in
/-- A rectangle without marked cells is cut off along the column next to its right side, below it or
above it. -/
theorem IsFreeFlat.raw_eq_right (hT : IsFreeFlat m T) {x : Perm (Fin n)} {a q : Fin n}
    (haq : a ≠ q) (ha : a ≠ finRotate n q) (he : EmptyAt x a (finRotate n q))
    (hf : FreeAt m x a (finRotate n q)) :
    raw T x a (finRotate n q) = thinEdge m T x q * raw T (x * cycSwap q) a q *
      thinEdge m T (x * swap a (finRotate n q)) q := by
  set b := finRotate n q with hb
  have hbq : b ≠ q := finRotate_ne_self hn
  have hin : InOpenArc a b q := inOpenArc_rotate.1 (inOpenArc_finRotate haq.symm ha)
  have hxq : InOpenArc (x b) (x a) (x q) :=
    (inOpenArc_compl (x.injective.ne ha) (x.injective.ne haq.symm) (x.injective.ne hbq.symm)).2
      (he _ hin)
  have hmq : ¬ InArc (x a) (x b) (m q) :=
    hf q ((hin.inArc_split q).2 (Or.inr (inArc_left hbq.symm)))
  have hyq : (x * swap a b) q = x q := mul_swap_apply_of_ne x haq.symm hbq.symm
  have hyb : (x * swap a b) b = x a := mul_swap_apply_right x a b
  have hsplit := (inOpenArc_rotate.1 (inOpenArc_rotate.1 hxq)).inArc_split (m q)
  by_cases h : InArc (x q) (x a) (m q)
  · -- the rectangle above
    set y := x * cycSwap q with hy
    have hyx : y * swap q b = x := by rw [hy, mul_assoc, swap_mul_self, mul_one]
    have hy1 : y q = x b := mul_swap_apply_left x q b
    have hy2 : y b = x q := mul_swap_apply_right x q b
    have hm : ¬ InArc (x b) (x q) (m q) := by
      rw [inArc_compl (x.injective.ne hbq.symm), not_not, hsplit]
      exact Or.inl h
    have key := hT.raw_flip hbq.symm ha (emptyAt_finRotate hn y q) (by rwa [hyx])
      (fun i hi => by
        rw [inArc_finRotate_iff hn] at hi
        rwa [hi, hy1, hy2]) (by rwa [hyx])
      (isFlip_right_right_of_not_inOpenArc hbq.symm haq ha (emptyAt_finRotate hn y q)
        (by rwa [hyx]) (inOpenArc_rotate.1 hin).asymm)
    have e : x * swap a b * cycSwap q = y * swap a q := by
      rw [hy, mul_assoc, mul_assoc, cycSwap, ← hb, swap_mul_swap_eq_mul_conj a b q b,
        swap_apply_right, swap_apply_of_ne_of_ne haq ha]
    rw [hyx] at key
    rw [thinEdge_of_inArc (by rw [← hb, hsplit]; exact Or.inl h),
      thinEdge_of_inArc (by rw [← hb, hyq, hyb]; exact h), e, mul_assoc, ← key, ← mul_assoc,
      Int.units_mul_self, one_mul]
  · -- the rectangle below
    have e2 : EmptyAt (x * swap a b) q b := emptyAt_finRotate hn _ q
    have key := hT.raw_flip ha hbq.symm he e2 hf (fun i hi => by
        rw [inArc_finRotate_iff hn] at hi
        rw [hi, hyq, hyb]
        exact h) (isFlip_right_right_of_inOpenArc ha haq.symm hbq.symm he e2 hin)
    rw [thinEdge_of_not (by rw [← hb, hsplit, not_or]; exact ⟨h, hmq⟩),
      thinEdge_of_not (by rw [← hb, hyq, hyb]; exact h), ← key, mul_assoc, Int.units_mul_self,
      mul_one]

/-- Exchanging the sides of a square of units of `ℤ`. -/
theorem units_square {a b d e : ℤˣ} (h : a * d = b * e) : a * b = d * e := by
  revert a b d e; decide

/-- A product of three products of neighbours telescopes. -/
theorem units_telescope (a b c d : ℤˣ) : a * b * (b * c) * (d * c) = a * d := by
  revert a b c d; decide

include hn in
/-- The rectangles of width one on columns without a common side commute. -/
theorem IsFreeFlat.thinEdge_comm (hT : IsFreeFlat m T) (x : Perm (Fin n)) {i j : Fin n}
    (hij : i ≠ j) (hi : finRotate n i ≠ j) (hj : finRotate n j ≠ i) :
    thinEdge m T x i * thinEdge m T (x * cycSwap i) j =
      thinEdge m T x j * thinEdge m T (x * cycSwap j) i := by
  have hii : finRotate n i ≠ i := finRotate_ne_self hn
  have hjj : finRotate n j ≠ j := finRotate_ne_self hn
  have hr : finRotate n i ≠ finRotate n j := (finRotate n).injective.ne hij
  have hcomm : cycSwap i * cycSwap j = cycSwap j * cycSwap i := by
    refine (Perm.disjoint_swap_swap ?_).commute
    exact nodup_of_ne hii.symm hij hj.symm hi hr hjj.symm
  have hxi : ∀ x : Perm (Fin n), (x * cycSwap j) i = x i ∧
      (x * cycSwap j) (finRotate n i) = x (finRotate n i) := fun x =>
    ⟨mul_swap_apply_of_ne x hij hj.symm, mul_swap_apply_of_ne x hi hr⟩
  have hxj : ∀ x : Perm (Fin n), (x * cycSwap i) j = x j ∧
      (x * cycSwap i) (finRotate n j) = x (finRotate n j) := fun x =>
    ⟨mul_swap_apply_of_ne x hij.symm hi.symm, mul_swap_apply_of_ne x hj hr.symm⟩
  -- both rectangles start at `x`
  have key : ∀ x : Perm (Fin n), ¬ InArc (x i) (x (finRotate n i)) (m i) →
      ¬ InArc (x j) (x (finRotate n j)) (m j) →
      thinEdge m T x i * thinEdge m T (x * cycSwap i) j =
        thinEdge m T x j * thinEdge m T (x * cycSwap j) i := fun x h1 h2 => by
    have h3 : ¬ InArc ((x * cycSwap i) j) ((x * cycSwap i) (finRotate n j)) (m j) := by
      rwa [(hxj x).1, (hxj x).2]
    rw [thinEdge_of_not h1, thinEdge_of_not h2, thinEdge_of_not h3,
      thinEdge_of_not (by rwa [(hxi x).1, (hxi x).2])]
    refine hT.raw_flip hii.symm hjj.symm (emptyAt_finRotate hn x i) (emptyAt_finRotate hn _ j)
      (fun l hl => ?_) (fun l hl => ?_) (isFlip_disjoint hii.symm hjj.symm hij.symm hi.symm hj
        hr.symm (emptyAt_finRotate hn x i) (emptyAt_finRotate hn _ j))
    · rw [inArc_finRotate_iff hn] at hl
      rwa [hl]
    · rw [inArc_finRotate_iff hn] at hl
      rwa [hl]
  have key' : ∀ x : Perm (Fin n), ¬ InArc (x j) (x (finRotate n j)) (m j) →
      thinEdge m T x i * thinEdge m T (x * cycSwap i) j =
        thinEdge m T x j * thinEdge m T (x * cycSwap j) i := fun x h2 => by
    by_cases h1 : InArc (x i) (x (finRotate n i)) (m i)
    · have h := key (x * cycSwap i) (by
        rw [mul_swap_apply_left, mul_swap_apply_right, inArc_compl (x.injective.ne hii.symm),
          not_not]
        exact h1) (by rwa [(hxj x).1, (hxj x).2])
      rw [thinEdge_mul_cycSwap hn, mul_assoc x (cycSwap i) (cycSwap i), swap_mul_self, mul_one,
        mul_assoc x, hcomm, ← mul_assoc x, thinEdge_mul_cycSwap hn] at h
      exact units_square h
    · exact key x h1 h2
  by_cases h2 : InArc (x j) (x (finRotate n j)) (m j)
  · have h := key' (x * cycSwap j) (by
      rw [mul_swap_apply_left, mul_swap_apply_right, inArc_compl (x.injective.ne hjj.symm),
        not_not]
      exact h2)
    rw [thinEdge_mul_cycSwap hn, mul_assoc x (cycSwap j) (cycSwap j), swap_mul_self, mul_one,
      mul_assoc x, ← hcomm, ← mul_assoc x, thinEdge_mul_cycSwap hn] at h
    exact (units_square h.symm).symm
  · exact key' x h2

/-- Of the three arcs between three points of a circle one contains none of two given points. -/
theorem exists_arc_of_inOpenArc {p q r : Fin n} (h : InOpenArc p r q) (c c' : Fin n) :
    (¬ InArc p q c ∧ ¬ InArc p q c') ∨ (¬ InArc q r c ∧ ¬ InArc q r c') ∨
      (¬ InArc r p c ∧ ¬ InArc r p c') := by
  have h1 := h.inArc_split c
  have h2 := h.inArc_disjoint c
  have h3 := h.inArc_split c'
  have h4 := h.inArc_disjoint c'
  rw [inArc_compl h.ne, inArc_compl h.ne, h1, h3]
  tauto

include hn in
/-- The hexagon of three neighbouring columns closes at a state from which a rectangle of width two
without points and marked cells starts. -/
theorem IsFreeFlat.thinEdge_braid_of_not (hT : IsFreeFlat m T) (x : Perm (Fin n)) {i j k : Fin n}
    (hj : finRotate n i = j) (hk : finRotate n j = k) (hki : k ≠ i)
    (h1 : ¬ InOpenArc (x i) (x k) (x j)) (h2 : ¬ InArc (x i) (x k) (m i))
    (h3 : ¬ InArc (x i) (x k) (m j)) :
    thinEdge m T x i * thinEdge m T (x * cycSwap i) j * thinEdge m T (x * cycSwap i * cycSwap j) i =
      thinEdge m T x j * thinEdge m T (x * cycSwap j) i *
        thinEdge m T (x * cycSwap j * cycSwap i) j := by
  have hji : j ≠ i := hj ▸ finRotate_ne_self hn
  have hkj : k ≠ j := hk ▸ finRotate_ne_self hn
  have hin : InOpenArc i k j := hj ▸ inOpenArc_finRotate hki.symm (hj ▸ hkj)
  have hi : ∀ l, InArc i j l → l = i := fun l hl => (inArc_finRotate_iff hn).1 (hj ▸ hl)
  have hj' : ∀ l, InArc j k l → l = j := fun l hl => (inArc_finRotate_iff hn).1 (hk ▸ hl)
  have he : EmptyAt x i k := fun l hl => by
    have : l = j := by
      rcases (hin.split l).1 hl with h | h | h
      · exact absurd (hi l (by simp only [InOpenArc, InArc] at *; omega)) h.ne_left
      · exact h
      · exact absurd (hj' l (by simp only [InOpenArc, InArc] at *; omega)) h.ne_left
    rwa [this]
  have hf : FreeAt m x i k := fun l hl => by
    rcases (hin.inArc_split l).1 hl with h | h
    · rwa [hi l h]
    · rwa [hj' l h]
  have hs1 : x * cycSwap i * cycSwap j = x * swap i k * cycSwap i := by
    rw [cycSwap, cycSwap, hj, hk, mul_assoc, mul_assoc, swap_mul_swap_eq_conj_mul i j j k,
      swap_apply_right, swap_apply_of_ne_of_ne hki hkj]
  have hs2 : x * cycSwap j * cycSwap i = x * swap i k * cycSwap j := by
    rw [cycSwap, cycSwap, hj, hk, mul_assoc, mul_assoc, swap_mul_swap_eq_conj_mul j k i j,
      swap_apply_left, swap_apply_of_ne_of_ne hji.symm hki.symm]
  have hl := hT.raw_eq_left hn hki.symm (hj ▸ hkj) he hf
  have hr := hT.raw_eq_right hn (q := j) hji.symm (hk ▸ hki.symm) (hk.symm ▸ he) (hk.symm ▸ hf)
  rw [hj] at hl
  rw [hk] at hr
  have e1 : (x * cycSwap i) j = x i := by rw [cycSwap, hj, mul_swap_apply_right]
  have e2 : (x * cycSwap i) k = x k := by rw [cycSwap, hj, mul_swap_apply_of_ne x hki hkj]
  have e3 : (x * cycSwap j) i = x i := by
    rw [cycSwap, hk, mul_swap_apply_of_ne x hji.symm hki.symm]
  have e4 : (x * cycSwap j) j = x k := by rw [cycSwap, hk, mul_swap_apply_left]
  have t1 : raw T (x * cycSwap i) j k = thinEdge m T (x * cycSwap i) j := by
    rw [thinEdge_of_not, hk]
    rwa [hk, e1, e2]
  have t2 : raw T (x * cycSwap j) i j = thinEdge m T (x * cycSwap j) i := by
    rw [thinEdge_of_not, hj]
    rwa [hj, e3, e4]
  rw [hs1, hs2, thinEdge_mul_cycSwap hn, thinEdge_mul_cycSwap hn, ← t1, ← t2, ← hl, ← hr]

include hn in
/-- The rectangles of width one close up around the hexagon of three neighbouring columns. -/
theorem IsFreeFlat.thinEdge_braid (hT : IsFreeFlat m T) (x : Perm (Fin n)) {i j : Fin n}
    (hj : finRotate n i = j) (hji : finRotate n j ≠ i) :
    thinEdge m T x i * thinEdge m T (x * cycSwap i) j * thinEdge m T (x * cycSwap i * cycSwap j) i =
      thinEdge m T x j * thinEdge m T (x * cycSwap j) i *
        thinEdge m T (x * cycSwap j * cycSwap i) j := by
  obtain ⟨k, hk⟩ : ∃ k, finRotate n j = k := ⟨_, rfl⟩
  have hki : k ≠ i := hk ▸ hji
  have hne : j ≠ i := hj ▸ finRotate_ne_self hn
  have hkj : k ≠ j := hk ▸ finRotate_ne_self hn
  have hi : cycSwap i = swap i j := by rw [cycSwap, hj]
  have hj' : cycSwap j = swap j k := by rw [cycSwap, hk]
  have hs : ∀ (x : Perm (Fin n)) l, x * cycSwap l * cycSwap l = x := fun x l => by
    rw [mul_assoc, swap_mul_self, mul_one]
  have hb : ∀ x : Perm (Fin n), x * cycSwap i * cycSwap j * cycSwap i =
      x * cycSwap j * cycSwap i * cycSwap j := fun x => by
    rw [hi, hj', mul_assoc x, swap_mul_swap_eq_conj_mul i j j k, swap_apply_right,
      swap_apply_of_ne_of_ne hki hkj, mul_assoc x (swap j k), swap_mul_swap_eq_conj_mul j k i j,
      swap_apply_left, swap_apply_of_ne_of_ne hne.symm hki.symm, ← mul_assoc, ← mul_assoc,
      mul_assoc _ (swap i j), swap_mul_self, mul_assoc _ (swap j k), swap_mul_self]
  -- the relation at one of the six states gives it at the others
  have key₁ : ∀ x, thinEdge m T (x * cycSwap i) i * thinEdge m T (x * cycSwap i * cycSwap i) j *
        thinEdge m T (x * cycSwap i * cycSwap i * cycSwap j) i =
      thinEdge m T (x * cycSwap i) j * thinEdge m T (x * cycSwap i * cycSwap j) i *
        thinEdge m T (x * cycSwap i * cycSwap j * cycSwap i) j →
      thinEdge m T x i * thinEdge m T (x * cycSwap i) j *
          thinEdge m T (x * cycSwap i * cycSwap j) i =
        thinEdge m T x j * thinEdge m T (x * cycSwap j) i *
          thinEdge m T (x * cycSwap j * cycSwap i) j := fun x h => by
    rw [hs, hb, thinEdge_mul_cycSwap hn, thinEdge_mul_cycSwap hn] at h
    exact units_hexagon h
  have key₂ : ∀ x, thinEdge m T (x * cycSwap j) i * thinEdge m T (x * cycSwap j * cycSwap i) j *
        thinEdge m T (x * cycSwap j * cycSwap i * cycSwap j) i =
      thinEdge m T (x * cycSwap j) j * thinEdge m T (x * cycSwap j * cycSwap j) i *
        thinEdge m T (x * cycSwap j * cycSwap j * cycSwap i) j →
      thinEdge m T x i * thinEdge m T (x * cycSwap i) j *
          thinEdge m T (x * cycSwap i * cycSwap j) i =
        thinEdge m T x j * thinEdge m T (x * cycSwap j) i *
          thinEdge m T (x * cycSwap j * cycSwap i) j := fun x h => by
    rw [hs, ← hb, thinEdge_mul_cycSwap hn, thinEdge_mul_cycSwap hn] at h
    exact (units_hexagon h.symm).symm
  have vi : ∀ x : Perm (Fin n), (x * cycSwap i) i = x j ∧ (x * cycSwap i) j = x i ∧
      (x * cycSwap i) k = x k := fun x => by
    rw [hi]
    exact ⟨mul_swap_apply_left _ _ _, mul_swap_apply_right _ _ _, mul_swap_apply_of_ne _ hki hkj⟩
  have vj : ∀ x : Perm (Fin n), (x * cycSwap j) i = x i ∧ (x * cycSwap j) j = x k ∧
      (x * cycSwap j) k = x j := fun x => by
    rw [hj']
    exact ⟨mul_swap_apply_of_ne _ hne.symm hki.symm, mul_swap_apply_left _ _ _,
      mul_swap_apply_right _ _ _⟩
  rcases inOpenArc_total (x.injective.ne hki.symm) (x.injective.ne hne) (x.injective.ne hkj.symm)
    with h | h
  · rcases exists_arc_of_inOpenArc h (m i) (m j) with h' | h' | h'
    · refine key₂ x (hT.thinEdge_braid_of_not hn _ hj hk hki ?_ ?_ ?_)
      · rw [(vj x).1, (vj x).2.1, (vj x).2.2]
        exact h.not_swap
      · rw [(vj x).1, (vj x).2.2]
        exact h'.1
      · rw [(vj x).1, (vj x).2.2]
        exact h'.2
    · refine key₁ x (hT.thinEdge_braid_of_not hn _ hj hk hki ?_ ?_ ?_)
      · rw [(vi x).1, (vi x).2.1, (vi x).2.2]
        exact h.not_swap'
      · rw [(vi x).1, (vi x).2.2]
        exact h'.1
      · rw [(vi x).1, (vi x).2.2]
        exact h'.2
    · refine key₁ x (key₂ _ (key₁ _ (hT.thinEdge_braid_of_not hn _ hj hk hki ?_ ?_ ?_)))
      · rw [(vi _).1, (vi _).2.1, (vi _).2.2, (vj _).1, (vj _).2.1, (vj _).2.2, (vi x).1,
          (vi x).2.1, (vi x).2.2]
        exact h.asymm
      · rw [(vi _).1, (vi _).2.2, (vj _).2.1, (vj _).2.2, (vi x).2.1, (vi x).2.2]
        exact h'.1
      · rw [(vi _).1, (vi _).2.2, (vj _).2.1, (vj _).2.2, (vi x).2.1, (vi x).2.2]
        exact h'.2
  · rcases exists_arc_of_inOpenArc h (m i) (m j) with h' | h' | h'
    · refine key₂ x (key₁ _ (hT.thinEdge_braid_of_not hn _ hj hk hki ?_ ?_ ?_))
      · rw [(vi _).1, (vi _).2.1, (vi _).2.2, (vj x).1, (vj x).2.1, (vj x).2.2]
        exact h.not_swap
      · rw [(vi _).1, (vi _).2.2, (vj x).2.1, (vj x).2.2]
        exact h'.1
      · rw [(vi _).1, (vi _).2.2, (vj x).2.1, (vj x).2.2]
        exact h'.2
    · refine key₁ x (key₂ _ (hT.thinEdge_braid_of_not hn _ hj hk hki ?_ ?_ ?_))
      · rw [(vj _).1, (vj _).2.1, (vj _).2.2, (vi x).1, (vi x).2.1, (vi x).2.2]
        exact h.not_swap'
      · rw [(vj _).1, (vj _).2.2, (vi x).1, (vi x).2.1]
        exact h'.1
      · rw [(vj _).1, (vj _).2.2, (vi x).1, (vi x).2.1]
        exact h'.2
    · exact hT.thinEdge_braid_of_not hn x hj hk hki h.asymm h'.1 h'.2

/-! ### All rectangles without marked cells -/

include hn in
/-- If `T` is the coboundary of `f` on the rectangles of width one without marked cells, then on all
rectangles without marked cells. -/
theorem IsFreeFlat.raw_eq_of_thinEdge (hT : IsFreeFlat m T) {f : Perm (Fin n) → ℤˣ}
    (hf : ∀ x i, thinEdge m T x i = f x * f (x * cycSwap i)) :
    ∀ (d : ℕ) (x : Perm (Fin n)) (a b : Fin n), a ≠ b → arcLen a b = d + 1 → EmptyAt x a b →
      FreeAt m x a b → raw T x a b = f x * f (x * swap a b) := by
  intro d
  induction d with
  | zero =>
    intro x a b hab hd _ hF
    obtain rfl : b = finRotate n a := by
      refine (forall_not_inOpenArc_iff hab).1 fun i hi => ?_
      have := i.isLt
      simp only [InOpenArc, Fin.lt_def] at hi
      unfold arcLen at hd
      split_ifs at hd <;> omega
    rw [← hf, thinEdge_of_not (hF a (inArc_left hab))]
  | succ d ih =>
    intro x a b hab hd he hF
    have hb : b ≠ finRotate n a := by
      rintro rfl
      have hv := coe_finRotate_eq a
      unfold arcLen at hd
      split_ifs at hd hv <;> omega
    have hpa : finRotate n a ≠ a := finRotate_ne_self hn
    have hin := inOpenArc_finRotate hab hb
    have e1 : (x * cycSwap a) (finRotate n a) = x a := mul_swap_apply_right _ _ _
    have e2 : (x * cycSwap a) b = x b := mul_swap_apply_of_ne _ hab.symm hb
    have hperm : x * cycSwap a * swap (finRotate n a) b = x * swap a b * cycSwap a := by
      rw [mul_assoc, mul_assoc, swap_mul_swap_eq_conj_mul a _ _ b, swap_apply_right,
        swap_apply_of_ne_of_ne hab.symm hb]
    rw [hT.raw_eq_left hn hab hb he hF, hf, hf,
      ih (x * cycSwap a) (finRotate n a) b hb.symm ?_ ?_ ?_, hperm]
    · exact units_telescope _ _ _ _
    · have hv := coe_finRotate_eq a
      unfold arcLen at hd ⊢
      split_ifs at hd hv ⊢ <;> omega
    · intro i hi
      have hi' := hin.mono_right hi
      rw [e1, e2, mul_swap_apply_of_ne x hi'.ne_left hi.ne_left]
      exact he i hi'
    · intro i hi
      rw [e1, e2]
      exact hF i ((hin.inArc_split i).2 (Or.inr hi))

/-- The products of neighbours along an arc telescope. -/
theorem prod_zpow_arcInd (u : Fin n → ℤˣ) (p q : Fin n) :
    ∏ l, (u l * u (finRotate n l)) ^ arcInd p q l = u p * u q := by
  have h : ∀ l, u l ^ arcInd p q l * u l ^ arcInd p q ((finRotate n).symm l) =
      (if l = p then u l else 1) * if l = q then u l else 1 := fun l => by
    have e : u l ^ arcInd p q ((finRotate n).symm l) =
        u l ^ (-arcInd p q ((finRotate n).symm l)) := by
      rw [zpow_neg, Int.units_inv_eq_self]
    rw [e, ← zpow_add, ← sub_eq_add_neg, arcInd_sub_symm]
    split_ifs <;> simp
  have h' : ∏ l, u (finRotate n l) ^ arcInd p q l =
      ∏ l, u l ^ arcInd p q ((finRotate n).symm l) := by
    rw [← Equiv.prod_comp (finRotate n) fun l => u l ^ arcInd p q ((finRotate n).symm l)]
    simp only [Equiv.symm_apply_apply]
  simp only [mul_zpow, Finset.prod_mul_distrib]
  rw [h', ← Finset.prod_mul_distrib]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- The function on the cells that is the product of two neighbouring values of `u` in the last
column and `1` elsewhere. -/
def lastColumnSigns (u : Fin n → ℤˣ) : Fin n × Fin n → ℤˣ := fun p =>
  if (p.1 : ℕ) + 1 = n then u p.2 * u (finRotate n p.2) else 1

include hn in
/-- The value of the function on the last column on a rectangle of width one. -/
theorem chainValue_lastColumnSigns (u : Fin n → ℤˣ) (x : Perm (Fin n)) (i : Fin n) :
    chainValue (lastColumnSigns u) (fun p => colChain x i (finRotate n i) p.1 p.2) =
      if (i : ℕ) + 1 = n then u (x i) * u (x (finRotate n i)) else 1 := by
  rw [chainValue, Fintype.prod_prod_type, Finset.prod_eq_single i]
  · by_cases h : (i : ℕ) + 1 = n
    · rw [if_pos h, ← prod_zpow_arcInd]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [lastColumnSigns, if_pos h, colChain, arcInd, if_pos ((inArc_finRotate_iff hn).2 rfl),
        one_mul]
    · rw [if_neg h]
      exact Finset.prod_eq_one fun l _ => by rw [lastColumnSigns, if_neg h, one_zpow]
  · intro b _ hb
    refine Finset.prod_eq_one fun l _ => ?_
    rw [colChain, arcInd, if_neg (fun h => hb ((inArc_finRotate_iff hn).1 h)), zero_mul, zpow_zero]
  · simp

/-- **Signs away from one cell of every column.**  On the rectangles without marked cells a function
whose squares without marked cells close is a gauge times a function on the cells of the last
column. -/
theorem IsFreeFlat.exists_gauge (hT : IsFreeFlat m T) :
    ∃ (f : Perm (Fin n) → ℤˣ) (u : Fin n → ℤˣ), ∀ r : EmptyRectB n,
      (∀ i, r.rect.chain (i, m i) = 0) →
        T r = f r.src * f r.tgt * chainValue (lastColumnSigns u) r.rect.chain := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have := isEmpty_emptyRect_of_lt_two hn
    exact ⟨fun _ => 1, fun _ => 1, fun r => isEmptyElim r⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨f, u, h⟩ := exists_gauge_of_cyclic (thinEdge_mul_cycSwap (m := m) (T := T) hn)
    (fun x i j h1 h2 h3 => hT.thinEdge_comm hn x h1 h2 h3)
    (fun x i j h1 h2 => hT.thinEdge_braid hn x h1 h2)
  set χ := lastColumnSigns u
  let W : EmptyRectB (k + 2) → ℤˣ := fun r => T r * chainValue χ r.rect.chain
  have hW : IsFreeFlat m W := fun r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6 h7 => by
    have e : ∀ r r' : EmptyRectB (k + 2), W r * W r' = T r * T r' * chainValue χ (juxt r r') :=
      fun r r' => by rw [juxt, chainValue_add, mul_mul_mul_comm]
    rw [e, e, h5, hT r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6 h7]
  have hlast : ∀ i : Fin (k + 2), (i : ℕ) + 1 = k + 2 ↔ i = Fin.last (k + 1) := fun i => by
    rw [Fin.ext_iff, Fin.val_last]
    omega
  have hraw : ∀ x i, raw W x i (finRotate _ i) = raw T x i (finRotate _ i) *
      if i = Fin.last (k + 1) then u (x i) * u (x (finRotate _ i)) else 1 := fun x i => by
    have e := chainValue_lastColumnSigns hn u x i
    simp only [hlast] at e
    rw [raw_eq _ (finRotate_ne_self hn).symm (emptyAt_finRotate hn x i),
      raw_eq _ (finRotate_ne_self hn).symm (emptyAt_finRotate hn x i), ← e]
    exact congrArg (fun C => T _ * chainValue χ C) (funext fun p => RectB.chain_apply _ p)
  have hthin : ∀ x i, thinEdge m W x i = f x * f (x * cycSwap i) := fun x i => by
    have e := h x i
    by_cases hA : InArc (x i) (x (finRotate _ i)) (m i)
    · rw [thinEdge_of_inArc hA] at e ⊢
      rw [hraw, e, mul_swap_apply_left, mul_swap_apply_right, mul_comm (u (x (finRotate _ i))),
        mul_assoc, Int.units_mul_self, mul_one]
    · rw [thinEdge_of_not hA] at e ⊢
      rw [hraw, e, mul_assoc, Int.units_mul_self, mul_one]
  refine ⟨f, u, fun r hr => ?_⟩
  have hfree : FreeAt m r.src r.rect.left r.rect.right := fun i h1 h2 => by
    have := hr i
    rw [RectB.chain, r.bottom_eq, r.top_eq, if_pos ⟨h1, h2⟩] at this
    exact one_ne_zero this
  have hpos : 0 < arcLen r.rect.left r.rect.right := by
    have h1 := r.rect.left_ne_right
    have h2 := r.rect.left.isLt
    unfold arcLen
    split_ifs <;> omega
  have key := hW.raw_eq_of_thinEdge hn hthin (arcLen r.rect.left r.rect.right - 1) r.src
    r.rect.left r.rect.right r.rect.left_ne_right (by omega) r.emptyAt hfree
  rw [← apply_eq_raw, ← r.tgt_eq] at key
  rw [← key, mul_assoc, Int.units_mul_self, mul_one]

end ComparisonTheorems.HatHomology
