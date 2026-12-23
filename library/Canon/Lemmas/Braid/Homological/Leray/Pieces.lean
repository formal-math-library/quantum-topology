import Canon.Lemmas.Braid.Homological.Leray.Branches
import Canon.Lemmas.Braid.Homological.Leray.ConvexPiece
import Canon.Lemmas.Braid.Homological.Leray.Regions

/-!
# The pieces of the Lawrence–Krammer cover and their sheets

The plane without the real punctures `p j` is covered by the two half planes and by the vertical
strips; their intersections are the chambers.  A *kind* of region records whether a region is
cut out by a half plane, by a strip, or by both; for two kinds `κ`, `κ'` the *piece*
`Braid.Leray.piece p κ κ'` of the cover `Braid.Leray.OrdCover p` consists of the points whose
first point lies in a region of kind `κ` and whose second point lies in a region of kind `κ'`.
The function `Braid.Leray.label p κ κ'` names the sheet of a point of the piece: the two
regions, and the integers that compare the two logarithms of the point with the branches
`Braid.Leray.branch` and `Braid.Leray.sep`.

## Main results

* `Braid.Leray.continuousOn_label`: the name of the sheet is locally constant on the piece.
* `Braid.Leray.contractibleSpace_label_fibre`: every sheet with a valid name is contractible.
-/

namespace Braid

namespace Leray

open Complex Topology

/-- The kind of a region: whether it is cut out by a half plane (first entry) and whether it is
cut out by a vertical strip (second entry). -/
abbrev Kind : Type :=
  Bool × Bool

variable {n : ℕ} (p : Fin n → ℝ)

/-- The region of kind `κ` with the index `α`: the half plane `α.1` if the kind asks for a half
plane, intersected with the strip `α.2` if the kind asks for a strip. -/
def region (κ : Kind) (α : Chamber n) : Set ℂ :=
  {z | (κ.1 = true → z ∈ halfPlane α.1) ∧ (κ.2 = true → z ∈ strip p α.2)}

/-- The union of the regions of kind `κ`: off the real axis if the kind asks for a half plane,
off the vertical lines through the punctures if it asks for a strip. -/
def kindDom (κ : Kind) : Set ℂ :=
  {z | (κ.1 = true → z.im ≠ 0) ∧ (κ.2 = true → ∀ j, z.re ≠ p j)}

/-- The index of the region of kind `κ` that contains `z`; the entries that the kind does not
ask for are `true` and `0`. -/
noncomputable def regionIdx (κ : Kind) (z : ℂ) : Chamber n :=
  (if κ.1 = true then decide (0 < z.im) else true, if κ.2 = true then stripIdx p z else 0)

/-- An index of a region of kind `κ`: the entries that the kind does not ask for are `true` and
`0`. -/
def IsIdx (κ : Kind) (α : Chamber n) : Prop :=
  (κ.1 = false → α.1 = true) ∧ (κ.2 = false → α.2 = 0)

/-- Two regions meet: their half planes agree if both kinds ask for one, and so do their
strips. -/
def Meets (κ κ' : Kind) (α β : Chamber n) : Prop :=
  (κ.1 = true → κ'.1 = true → α.1 = β.1) ∧ (κ.2 = true → κ'.2 = true → α.2 = β.2)

/-- It is decidable whether two regions meet. -/
instance (κ κ' : Kind) (α β : Chamber n) : Decidable (Meets κ κ' α β) := by
  unfold Meets
  infer_instance

/-- Two regions lie in different strips. -/
def Horiz (κ κ' : Kind) (α β : Chamber n) : Prop :=
  κ.2 = true ∧ κ'.2 = true ∧ α.2 ≠ β.2

/-- It is decidable whether two regions lie in different strips. -/
instance (κ κ' : Kind) (α β : Chamber n) : Decidable (Horiz κ κ' α β) := by
  unfold Horiz
  infer_instance

/-- The branch of the logarithm of `∏ (z - p j)` on the regions of kind `κ`: the sum of the
principal logarithms if the kind asks for a half plane, the branch of the strips otherwise. -/
noncomputable def branch (κ : Kind) : ℂ → ℂ :=
  if κ.1 = true then logH p else logS p

/-- The branch of the logarithm of `x - y` for `x` and `y` in two regions that do not meet:
`logR` if the regions lie in different strips, `logV` otherwise. -/
noncomputable def sep (κ κ' : Kind) (α β : Chamber n) (q : ℂ × ℂ) : ℂ :=
  if Horiz κ κ' α β then logR q.1 q.2 else logV q.1 q.2

/-! ### Regions -/

/-- The two half planes are open. -/
theorem isOpen_halfPlane (ε : Bool) : IsOpen (halfPlane ε) := by
  cases ε
  · exact isOpen_lt continuous_im continuous_const
  · exact isOpen_lt continuous_const continuous_im

/-- The vertical strips are open. -/
theorem isOpen_strip (k : Fin (n + 1)) : IsOpen (strip p k) := by
  have h : strip p k = ⋂ j : Fin n,
      if (j : ℕ) < k then {z : ℂ | p j < z.re} else {z : ℂ | z.re < p j} := by
    ext z
    simp only [strip, Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall_congr' fun j => ?_
    by_cases hj : (j : ℕ) < k
    · simp [hj, not_le.2 hj]
    · simp [hj, not_lt.1 hj]
  rw [h]
  refine isOpen_iInter_of_finite fun j => ?_
  split_ifs
  · exact isOpen_lt continuous_const continuous_re
  · exact isOpen_lt continuous_re continuous_const

/-- Every region is open. -/
theorem isOpen_region (κ : Kind) (α : Chamber n) : IsOpen (region p κ α) := by
  have h : region p κ α = (if κ.1 = true then halfPlane α.1 else Set.univ) ∩
      (if κ.2 = true then strip p α.2 else Set.univ) := by
    ext z
    simp only [region, Set.mem_ofPred_eq, Set.mem_inter_iff]
    by_cases h1 : κ.1 = true <;> by_cases h2 : κ.2 = true <;> simp [h1, h2]
  rw [h]
  refine IsOpen.inter ?_ ?_
  · split_ifs
    · exact isOpen_halfPlane _
    · exact isOpen_univ
  · split_ifs
    · exact isOpen_strip p _
    · exact isOpen_univ

/-- Every region is convex. -/
theorem convex_region (κ : Kind) (α : Chamber n) : Convex ℝ (region p κ α) := by
  have h : region p κ α = (if κ.1 = true then halfPlane α.1 else Set.univ) ∩
      (if κ.2 = true then strip p α.2 else Set.univ) := by
    ext z
    simp only [region, Set.mem_ofPred_eq, Set.mem_inter_iff]
    by_cases h1 : κ.1 = true <;> by_cases h2 : κ.2 = true <;> simp [h1, h2]
  rw [h]
  refine Convex.inter ?_ ?_
  · split_ifs
    · exact convex_halfPlane _
    · exact convex_univ
  · split_ifs
    · exact convex_strip p _
    · exact convex_univ

/-- The index of the region of kind `κ` that contains a point is an index of a region of kind `κ`.
-/
theorem isIdx_regionIdx (κ : Kind) (z : ℂ) : IsIdx κ (regionIdx p κ z) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [regionIdx, h]
  · simp [regionIdx, h]

variable {p}

/-- A point off the real axis lies in the half plane `ε` exactly when `ε` is the truth value of the
positivity of its imaginary part. -/
theorem mem_halfPlane_iff {z : ℂ} (hz : z.im ≠ 0) {ε : Bool} :
    z ∈ halfPlane ε ↔ decide (0 < z.im) = ε := by
  cases ε
  · show z.im < 0 ↔ _
    simp only [decide_eq_false_iff_not, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h hz⟩
  · show 0 < z.im ↔ _
    simp

/-- A point of the union of the regions of kind `κ` lies in the region of its index. -/
theorem mem_region_regionIdx (hp : StrictMono p) {κ : Kind} {z : ℂ} (hz : z ∈ kindDom p κ) :
    z ∈ region p κ (regionIdx p κ z) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [mem_halfPlane_iff (hz.1 h)]
    simp [regionIdx, h]
  · rw [mem_strip_iff hp (hz.2 h)]
    simp [regionIdx, h]

/-- A point of the region with the index `α` has the index `α`. -/
theorem regionIdx_of_mem {κ : Kind} {α : Chamber n} (hα : IsIdx κ α) {z : ℂ}
    (hz : z ∈ region p κ α) : regionIdx p κ z = α := by
  refine Prod.ext ?_ ?_
  · by_cases h : κ.1 = true
    · have h1 := hz.1 h
      have h0 : z.im ≠ 0 := by
        intro h0
        cases hα1 : α.1
        · rw [hα1] at h1
          exact absurd (show z.im < 0 from h1) (by rw [h0]; exact lt_irrefl 0)
        · rw [hα1] at h1
          exact absurd (show 0 < z.im from h1) (by rw [h0]; exact lt_irrefl 0)
      simpa [regionIdx, h] using (mem_halfPlane_iff h0).1 h1
    · have h' : κ.1 = false := by simpa using h
      simp [regionIdx, h', hα.1 h']
  · by_cases h : κ.2 = true
    · simpa [regionIdx, h] using stripIdx_of_mem_strip (hz.2 h)
    · have h' : κ.2 = false := by simpa using h
      simp [regionIdx, h', hα.2 h']

/-- A point of a region of kind `κ` lies in the union of the regions of kind `κ`. -/
theorem mem_kindDom_of_mem_region {κ : Kind} {α : Chamber n} {z : ℂ} (hz : z ∈ region p κ α) :
    z ∈ kindDom p κ := by
  refine ⟨fun h h0 => ?_, fun h => re_ne_of_mem_strip (hz.2 h)⟩
  have h1 := hz.1 h
  cases hα1 : α.1
  · rw [hα1] at h1
    exact absurd (show z.im < 0 from h1) (by rw [h0]; exact lt_irrefl 0)
  · rw [hα1] at h1
    exact absurd (show 0 < z.im from h1) (by rw [h0]; exact lt_irrefl 0)

/-- A point of a region of a kind that asks for a half plane or for a strip is not a
puncture. -/
theorem ne_of_mem_kindDom {κ : Kind} (hκ : κ.1 = true ∨ κ.2 = true) {z : ℂ}
    (hz : z ∈ kindDom p κ) (j : Fin n) : z ≠ p j := by
  intro h
  rcases hκ with h1 | h2
  · exact hz.1 h1 (by rw [h, ofReal_im])
  · exact hz.2 h2 j (by rw [h, ofReal_re])

/-- Two regions that meet have a closed disc of the unit disc in common. -/
theorem exists_closedBall_subset_region (hp : StrictMono p) (hp1 : ∀ j, |p j| < 1)
    {κ κ' : Kind} {α β : Chamber n} (h : Meets κ κ' α β) : ∃ (m : ℂ) (r : ℝ), 0 < r ∧
      Metric.closedBall m r ⊆ region p κ α ∩ region p κ' β ∩ Metric.closedBall 0 1 := by
  obtain ⟨m, r, hr, hball⟩ := exists_closedBall_subset hp hp1
    (if κ.1 = true then α.1 else β.1) (if κ.2 = true then α.2 else β.2)
  refine ⟨m, r, hr, fun z hz => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hball hz
  refine ⟨⟨⟨fun hκ => ?_, fun hκ => ?_⟩, ⟨fun hκ' => ?_, fun hκ' => ?_⟩⟩, h3⟩
  · simpa [hκ] using h1
  · simpa [hκ] using h2
  · by_cases hκ : κ.1 = true
    · rw [← h.1 hκ hκ']
      simpa [hκ] using h1
    · simpa [hκ] using h1
  · by_cases hκ : κ.2 = true
    · rw [← h.2 hκ hκ']
      simpa [hκ] using h2
    · simpa [hκ] using h2

/-- The real parts of points of two different strips differ, in the order of the strips. -/
theorem re_lt_re_of_mem_strip {x y : ℂ} {k l : Fin (n + 1)} (hx : x ∈ strip p k)
    (hy : y ∈ strip p l) (hkl : k < l) : x.re < y.re := by
  have hk : (k : ℕ) < n := lt_of_lt_of_le hkl (Nat.lt_succ_iff.1 l.2)
  exact ((hx ⟨k, hk⟩).2 le_rfl).trans ((hy ⟨k, hk⟩).1 hkl)

/-- The difference of two points of different strips has a non-zero real part. -/
theorem re_sub_ne_zero_of_mem_strip {x y : ℂ} {k l : Fin (n + 1)} (hx : x ∈ strip p k)
    (hy : y ∈ strip p l) (hkl : k ≠ l) : (x - y).re ≠ 0 := by
  rw [sub_re]
  rcases lt_or_gt_of_ne hkl with h | h
  · exact (sub_neg.2 (re_lt_re_of_mem_strip hx hy h)).ne
  · exact (sub_pos.2 (re_lt_re_of_mem_strip hy hx h)).ne'

/-- The difference of two points of different half planes has a non-zero imaginary part. -/
theorem im_sub_ne_zero_of_mem_halfPlane {x y : ℂ} {ε ε' : Bool} (hx : x ∈ halfPlane ε)
    (hy : y ∈ halfPlane ε') (h : ε ≠ ε') : (x - y).im ≠ 0 := by
  rw [sub_im]
  cases ε <;> cases ε'
  · exact absurd rfl h
  · have h1 : x.im < 0 := hx
    have h2 : 0 < y.im := hy
    linarith
  · have h1 : 0 < x.im := hx
    have h2 : y.im < 0 := hy
    linarith
  · exact absurd rfl h

/-- Two regions that do not meet lie in different strips or in different half planes. -/
theorem horiz_or_of_not_meets {κ κ' : Kind} {α β : Chamber n} (h : ¬ Meets κ κ' α β) :
    Horiz κ κ' α β ∨ (¬ Horiz κ κ' α β ∧ κ.1 = true ∧ κ'.1 = true ∧ α.1 ≠ β.1) := by
  by_cases hH : Horiz κ κ' α β
  · exact Or.inl hH
  · refine Or.inr ⟨hH, ?_⟩
    by_contra hcon
    refine h ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · by_contra h3
      exact hcon ⟨h1, h2, h3⟩
    · by_contra h3
      exact hH ⟨h1, h2, h3⟩

/-- Points of two regions that do not meet are distinct. -/
theorem ne_of_not_meets {κ κ' : Kind} {α β : Chamber n} (h : ¬ Meets κ κ' α β) {x y : ℂ}
    (hx : x ∈ region p κ α) (hy : y ∈ region p κ' β) : x ≠ y := by
  intro hxy
  rcases horiz_or_of_not_meets h with hH | ⟨-, h1, h2, h3⟩
  · exact re_sub_ne_zero_of_mem_strip (hx.2 hH.1) (hy.2 hH.2.1) hH.2.2 (by rw [hxy, sub_self, zero_re])
  · exact im_sub_ne_zero_of_mem_halfPlane (hx.1 h1) (hy.1 h2) h3 (by rw [hxy, sub_self, zero_im])

/-! ### Branches -/

variable (p)

/-- At a point `z` that is not a puncture, the exponential of the branch of kind `κ` is the product
of the numbers `z - p j`. -/
theorem exp_branch (κ : Kind) {z : ℂ} (hz : ∀ j, z ≠ p j) :
    exp (branch p κ z) = ∏ j, (z - p j) := by
  unfold branch
  split_ifs
  · exact exp_logH p hz
  · exact exp_logS p hz

/-- For a kind that asks for a half plane or for a strip, the branch of the logarithm is continuous
on the union of the regions of that kind. -/
theorem continuousOn_branch {κ : Kind} (hκ : κ.1 = true ∨ κ.2 = true) :
    ContinuousOn (branch p κ) (kindDom p κ) := by
  unfold branch
  by_cases h : κ.1 = true
  · rw [if_pos h]
    exact (continuousOn_logH p).mono fun z hz => hz.1 h
  · rw [if_neg h]
    have h2 : κ.2 = true := hκ.resolve_left h
    exact (continuousOn_logS p).mono fun z hz => hz.2 h2

/-- For distinct points `x` and `y`, the exponential of `sep κ κ' α β (x, y)` is `x - y`. -/
theorem exp_sep (κ κ' : Kind) (α β : Chamber n) {x y : ℂ} (h : x ≠ y) :
    exp (sep κ κ' α β (x, y)) = x - y := by
  unfold sep
  split_ifs
  · exact exp_logR h
  · exact exp_logV h

/-- For two regions that do not meet, the branch `sep` of the logarithm of `x - y` is continuous on
the product of the two regions. -/
theorem continuousOn_sep {κ κ' : Kind} {α β : Chamber n} (h : ¬ Meets κ κ' α β) :
    ContinuousOn (sep κ κ' α β) (region p κ α ×ˢ region p κ' β) := by
  rcases horiz_or_of_not_meets h with hH | ⟨hH, h1, h2, h3⟩
  · have e : sep κ κ' α β = fun q : ℂ × ℂ => logR q.1 q.2 := by
      funext q
      exact if_pos hH
    rw [e]
    exact continuousOn_logR.mono fun q hq =>
      re_sub_ne_zero_of_mem_strip (hq.1.2 hH.1) (hq.2.2 hH.2.1) hH.2.2
  · have e : sep κ κ' α β = fun q : ℂ × ℂ => logV q.1 q.2 := by
      funext q
      exact if_neg hH
    rw [e]
    exact continuousOn_logV.mono fun q hq =>
      im_sub_ne_zero_of_mem_halfPlane (hq.1.1 h1) (hq.2.1 h2) h3

/-! ### Pieces and the names of their sheets -/

/-- The piece of the cover over the pairs of points `(x, y)` with `x` in a region of kind `κ`
and `y` in a region of kind `κ'`. -/
def piece (κ κ' : Kind) : Set (OrdCover p) :=
  {z | z.fst ∈ kindDom p κ ∧ z.snd ∈ kindDom p κ'}

/-- The name of the sheet of a point `(x, y, u, w)` of a piece: the indices of the regions of
`x` and `y`, the integer `a` with `u = branch x + branch y + 2 π i a`, and, if the two regions
do not meet, the integer `b` with `w = sep (x, y) + 2 π i b` (otherwise `0`). -/
noncomputable def label (κ κ' : Kind) (z : OrdCover p) : Sheet n :=
  (regionIdx p κ z.fst, regionIdx p κ' z.snd,
    turns (z.logProd - (branch p κ z.fst + branch p κ' z.snd)),
    if Meets κ κ' (regionIdx p κ z.fst) (regionIdx p κ' z.snd) then 0
    else turns (z.logDiff -
      sep κ κ' (regionIdx p κ z.fst) (regionIdx p κ' z.snd) (z.fst, z.snd)))

/-- The names of sheets that occur over the piece of kinds `κ`, `κ'`: two indices of regions of
these kinds, and a second integer that vanishes when the two regions meet. -/
def IsLabel (κ κ' : Kind) (j : Sheet n) : Prop :=
  IsIdx κ j.1 ∧ IsIdx κ' j.2.1 ∧ (Meets κ κ' j.1 j.2.1 → j.2.2.2 = 0)

/-- The name of the sheet of a point is one of the names that occur over the piece. -/
theorem isLabel_label (κ κ' : Kind) (z : OrdCover p) : IsLabel κ κ' (label p κ κ' z) :=
  ⟨isIdx_regionIdx p κ _, isIdx_regionIdx p κ' _, fun h => if_pos h⟩

/-- The union of the regions of a kind is open. -/
theorem isOpen_kindDom (κ : Kind) : IsOpen (kindDom p κ) := by
  have h : kindDom p κ = (if κ.1 = true then {z : ℂ | z.im ≠ 0} else Set.univ) ∩
      (if κ.2 = true then ⋂ j : Fin n, {z : ℂ | z.re ≠ p j} else Set.univ) := by
    ext z
    simp only [kindDom, Set.mem_ofPred_eq, Set.mem_inter_iff]
    by_cases h1 : κ.1 = true <;> by_cases h2 : κ.2 = true <;> simp [h1, h2]
  rw [h]
  refine IsOpen.inter ?_ ?_
  · split_ifs
    · exact isOpen_ne_fun continuous_im continuous_const
    · exact isOpen_univ
  · split_ifs
    · exact isOpen_iInter_of_finite fun j => isOpen_ne_fun continuous_re continuous_const
    · exact isOpen_univ

/-- The pieces of the cover are open. -/
theorem isOpen_piece (κ κ' : Kind) : IsOpen (piece p κ κ') :=
  ((isOpen_kindDom p κ).preimage OrdCover.continuous_fst).inter
    ((isOpen_kindDom p κ').preimage OrdCover.continuous_snd)

/-- The quotient of the exponential of the first logarithm of a point by the exponentials of
the branches is `1`. -/
theorem exp_logProd_sub_branch {κ κ' : Kind} (hκ : κ.1 = true ∨ κ.2 = true)
    (hκ' : κ'.1 = true ∨ κ'.2 = true) {z : OrdCover p} (hz : z ∈ piece p κ κ') :
    exp (z.logProd - (branch p κ z.fst + branch p κ' z.snd)) = 1 := by
  rw [exp_sub, exp_add, exp_branch p κ (ne_of_mem_kindDom hκ hz.1),
    exp_branch p κ' (ne_of_mem_kindDom hκ' hz.2), z.exp_logProd, Finset.prod_mul_distrib]
  refine div_self (mul_ne_zero ?_ ?_)
  · exact Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (ne_of_mem_kindDom hκ hz.1 j)
  · exact Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (ne_of_mem_kindDom hκ' hz.2 j)

/-- The name of the sheet is locally constant on a piece. -/
theorem continuousOn_label (hp : StrictMono p) {κ κ' : Kind} (hκ : κ.1 = true ∨ κ.2 = true)
    (hκ' : κ'.1 = true ∨ κ'.2 = true) : ContinuousOn (label p κ κ') (piece p κ κ') := by
  refine continuousOn_of_locally_continuousOn fun z₀ hz₀ => ?_
  set α := regionIdx p κ z₀.fst with hα
  set β := regionIdx p κ' z₀.snd with hβ
  set N : Set (OrdCover p) := {z | z.fst ∈ region p κ α ∧ z.snd ∈ region p κ' β} with hN
  have hNo : IsOpen N :=
    ((isOpen_region p κ α).preimage OrdCover.continuous_fst).inter
      ((isOpen_region p κ' β).preimage OrdCover.continuous_snd)
  refine ⟨N, hNo, ⟨mem_region_regionIdx hp hz₀.1, mem_region_regionIdx hp hz₀.2⟩, ?_⟩
  have hsub : piece p κ κ' ∩ N ⊆ piece p κ κ' := Set.inter_subset_left
  -- the third entry
  have h3 : ContinuousOn
      (fun z : OrdCover p => turns (z.logProd - (branch p κ z.fst + branch p κ' z.snd)))
      (piece p κ κ' ∩ N) := by
    refine continuousOn_turns ?_ fun z hz => exp_logProd_sub_branch p hκ hκ' hz.1
    refine OrdCover.continuous_logProd.continuousOn.sub (ContinuousOn.add ?_ ?_)
    · exact (continuousOn_branch p hκ).comp OrdCover.continuous_fst.continuousOn
        fun z hz => hz.1.1
    · exact (continuousOn_branch p hκ').comp OrdCover.continuous_snd.continuousOn
        fun z hz => hz.1.2
  -- the fourth entry
  have h4 : ContinuousOn (fun z : OrdCover p => if Meets κ κ' α β then (0 : ℤ)
      else turns (z.logDiff - sep κ κ' α β (z.fst, z.snd))) (piece p κ κ' ∩ N) := by
    by_cases hM : Meets κ κ' α β
    · simp only [if_pos hM]
      exact continuousOn_const
    · simp only [if_neg hM]
      refine continuousOn_turns ?_ fun z hz => ?_
      · refine OrdCover.continuous_logDiff.continuousOn.sub ?_
        exact (continuousOn_sep p hM).comp
          (OrdCover.continuous_fst.prodMk OrdCover.continuous_snd).continuousOn
          fun z hz => ⟨hz.2.1, hz.2.2⟩
      · rw [exp_sub, exp_sep κ κ' α β (ne_of_not_meets hM hz.2.1 hz.2.2), z.exp_logDiff]
        exact div_self (sub_ne_zero.2 (ne_of_not_meets hM hz.2.1 hz.2.2))
  have hcongr : ∀ z ∈ piece p κ κ' ∩ N, label p κ κ' z =
      (α, β, turns (z.logProd - (branch p κ z.fst + branch p κ' z.snd)),
        if Meets κ κ' α β then (0 : ℤ) else turns (z.logDiff - sep κ κ' α β (z.fst, z.snd))) := by
    intro z hz
    have e1 : regionIdx p κ z.fst = α := regionIdx_of_mem (isIdx_regionIdx p κ _) hz.2.1
    have e2 : regionIdx p κ' z.snd = β := regionIdx_of_mem (isIdx_regionIdx p κ' _) hz.2.2
    unfold label
    rw [e1, e2]
  exact (continuousOn_const.prodMk (continuousOn_const.prodMk (h3.prodMk h4))).congr hcongr

/-- **The sheets of a piece are contractible.** -/
theorem contractibleSpace_label_fibre (hp : StrictMono p) (hp1 : ∀ j, |p j| < 1) {κ κ' : Kind}
    (hκ : κ.1 = true ∨ κ.2 = true) (hκ' : κ'.1 = true ∨ κ'.2 = true) {j : Sheet n}
    (hj : IsLabel κ κ' j) :
    ContractibleSpace ↥{z : OrdCover p | z ∈ piece p κ κ' ∧ label p κ κ' z = j} := by
  obtain ⟨α, β, a, b⟩ := j
  obtain ⟨hα, hβ, hb⟩ := hj
  simp only at hα hβ hb
  set F : ℂ × ℂ → ℂ := fun q =>
    branch p κ q.1 + branch p κ' q.2 + (a : ℂ) * (2 * Real.pi * I) with hFdef
  have hF : ContinuousOn F (region p κ α ×ˢ region p κ' β) := by
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) continuousOn_const
    · exact (continuousOn_branch p hκ).comp continuous_fst.continuousOn
        fun q hq => mem_kindDom_of_mem_region hq.1
    · exact (continuousOn_branch p hκ').comp continuous_snd.continuousOn
        fun q hq => mem_kindDom_of_mem_region hq.2
  have hF' : ∀ x ∈ region p κ α, ∀ y ∈ region p κ' β,
      exp (F (x, y)) = ∏ j, ((x - p j) * (y - p j)) := by
    intro x hx y hy
    show exp (branch p κ x + branch p κ' y + (a : ℂ) * (2 * Real.pi * I)) = _
    rw [exp_add, exp_add, exp_int_mul_two_pi_mul_I, mul_one,
      exp_branch p κ (ne_of_mem_kindDom hκ (mem_kindDom_of_mem_region hx)),
      exp_branch p κ' (ne_of_mem_kindDom hκ' (mem_kindDom_of_mem_region hy)),
      Finset.prod_mul_distrib]
  -- the first three conditions
  have hfirst : ∀ z : OrdCover p, (z ∈ piece p κ κ' ∧ regionIdx p κ z.fst = α ∧
      regionIdx p κ' z.snd = β ∧
      turns (z.logProd - (branch p κ z.fst + branch p κ' z.snd)) = a) ↔
      (z.fst ∈ region p κ α ∧ z.snd ∈ region p κ' β ∧ z.logProd = F (z.fst, z.snd)) := by
    intro z
    constructor
    · rintro ⟨hz, h1, h2, h3⟩
      refine ⟨h1 ▸ mem_region_regionIdx hp hz.1, h2 ▸ mem_region_regionIdx hp hz.2, ?_⟩
      have h4 := eq_turns_mul (exp_logProd_sub_branch p hκ hκ' hz)
      rw [h3] at h4
      show z.logProd = branch p κ z.fst + branch p κ' z.snd + (a : ℂ) * (2 * Real.pi * I)
      linear_combination h4
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨mem_kindDom_of_mem_region h1, mem_kindDom_of_mem_region h2⟩,
        regionIdx_of_mem hα h1, regionIdx_of_mem hβ h2, ?_⟩
      have h4 : z.logProd - (branch p κ z.fst + branch p κ' z.snd) =
          (a : ℂ) * (2 * Real.pi * I) := by
        rw [h3]
        show branch p κ z.fst + branch p κ' z.snd + (a : ℂ) * (2 * Real.pi * I) -
          (branch p κ z.fst + branch p κ' z.snd) = _
        ring
      rw [h4, turns_int_mul]
  by_cases hM : Meets κ κ' α β
  · -- the two regions meet: the sheet is named by `a` alone
    have hset : {z : OrdCover p | z ∈ piece p κ κ' ∧ label p κ κ' z = (α, β, a, b)} =
        {z : OrdCover p | z.fst ∈ region p κ α ∧ z.snd ∈ region p κ' β ∧
          z.logProd = F (z.fst, z.snd)} := by
      ext z
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hfirst z]
      constructor
      · rintro ⟨hz, hl⟩
        have h1 := congrArg Prod.fst hl
        have h2 := congrArg (fun j : Sheet n => j.2.1) hl
        have h3 := congrArg (fun j : Sheet n => j.2.2.1) hl
        exact ⟨hz, h1, h2, h3⟩
      · rintro ⟨hz, h1, h2, h3⟩
        refine ⟨hz, ?_⟩
        unfold label
        rw [h1, h2, h3, if_pos hM, hb hM]
    rw [hset]
    obtain ⟨m, r, hr, hball⟩ := exists_closedBall_subset_region hp hp1 hM
    exact contractibleSpace_sheet_of_closedBall (convex_region p κ α) (convex_region p κ' β) hr
      hball hF hF'
  · -- the two regions do not meet: both logarithms have branches
    set Ω : ℂ × ℂ → ℂ := fun q => sep κ κ' α β q + (b : ℂ) * (2 * Real.pi * I) with hΩdef
    have hΩ : ContinuousOn Ω (region p κ α ×ˢ region p κ' β) :=
      (continuousOn_sep p hM).add continuousOn_const
    have hΩ' : ∀ x ∈ region p κ α, ∀ y ∈ region p κ' β, exp (Ω (x, y)) = x - y := by
      intro x hx y hy
      show exp (sep κ κ' α β (x, y) + (b : ℂ) * (2 * Real.pi * I)) = _
      rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_sep κ κ' α β (ne_of_not_meets hM hx hy)]
    have hset : {z : OrdCover p | z ∈ piece p κ κ' ∧ label p κ κ' z = (α, β, a, b)} =
        {z : OrdCover p | z.fst ∈ region p κ α ∧ z.snd ∈ region p κ' β ∧
          z.logProd = F (z.fst, z.snd) ∧ z.logDiff = Ω (z.fst, z.snd)} := by
      ext z
      have hiff : (z.fst ∈ region p κ α ∧ z.snd ∈ region p κ' β ∧
          z.logProd = F (z.fst, z.snd) ∧ z.logDiff = Ω (z.fst, z.snd)) ↔
          ((z.fst ∈ region p κ α ∧ z.snd ∈ region p κ' β ∧ z.logProd = F (z.fst, z.snd)) ∧
            z.logDiff = Ω (z.fst, z.snd)) := by tauto
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hiff, ← hfirst z]
      constructor
      · rintro ⟨hz, hl⟩
        have h1 : regionIdx p κ z.fst = α := congrArg Prod.fst hl
        have h2 : regionIdx p κ' z.snd = β := congrArg (fun j : Sheet n => j.2.1) hl
        have h3 := congrArg (fun j : Sheet n => j.2.2.1) hl
        have h4 := congrArg (fun j : Sheet n => j.2.2.2) hl
        refine ⟨⟨hz, h1, h2, h3⟩, ?_⟩
        have hx := h1 ▸ mem_region_regionIdx hp hz.1
        have hy := h2 ▸ mem_region_regionIdx hp hz.2
        have h5 : turns (z.logDiff - sep κ κ' α β (z.fst, z.snd)) = b := by
          have h4' : (if Meets κ κ' (regionIdx p κ z.fst) (regionIdx p κ' z.snd) then (0 : ℤ)
              else turns (z.logDiff - sep κ κ' (regionIdx p κ z.fst) (regionIdx p κ' z.snd)
                (z.fst, z.snd))) = b := h4
          rwa [h1, h2, if_neg hM] at h4'
        have h6 : exp (z.logDiff - sep κ κ' α β (z.fst, z.snd)) = 1 := by
          rw [exp_sub, exp_sep κ κ' α β (ne_of_not_meets hM hx hy), z.exp_logDiff]
          exact div_self (sub_ne_zero.2 (ne_of_not_meets hM hx hy))
        have h7 := eq_turns_mul h6
        rw [h5] at h7
        show z.logDiff = sep κ κ' α β (z.fst, z.snd) + (b : ℂ) * (2 * Real.pi * I)
        linear_combination h7
      · rintro ⟨⟨hz, h1, h2, h3⟩, h4⟩
        refine ⟨hz, ?_⟩
        have h5 : z.logDiff - sep κ κ' α β (z.fst, z.snd) = (b : ℂ) * (2 * Real.pi * I) := by
          rw [h4]
          show sep κ κ' α β (z.fst, z.snd) + (b : ℂ) * (2 * Real.pi * I) -
            sep κ κ' α β (z.fst, z.snd) = _
          ring
        unfold label
        rw [h1, h2, h3, if_neg hM, h5, turns_int_mul]
    rw [hset]
    obtain ⟨m, r, hr, hball⟩ := exists_closedBall_subset_region hp hp1
      (show Meets κ κ α α from ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    obtain ⟨m', r', hr', hball'⟩ := exists_closedBall_subset_region hp hp1
      (show Meets κ' κ' β β from ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    have hm := hball (Metric.mem_closedBall_self hr.le)
    have hm' := hball' (Metric.mem_closedBall_self hr'.le)
    exact contractibleSpace_sheet (convex_region p κ α) (convex_region p κ' β) hm.1.1 hm'.1.1
      (mem_closedBall_zero_iff.1 hm.2) (mem_closedBall_zero_iff.1 hm'.2) hF hΩ hF' hΩ'

end Leray

end Braid
