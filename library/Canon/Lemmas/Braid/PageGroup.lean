import Canon.Lemmas.Braid.Straighten
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Canon.Lemmas.Knot.BridgeArcsFree
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# The fundamental group of the page of a closed braid

The page of a closed braid on `n` strands is an open half-plane without `n` points
(`Braid.Straighten.page`).  It is path connected (`Braid.Straighten.isPathConnected_page`), and
its fundamental group is free on `n` generators, one for each removed point
(`Braid.Straighten.exists_page_cocycle`).  The isomorphism comes with a crossing function on
paths: cut the page along the vertical rays that go up from the removed points; a path that
avoids the rays has the value `1`, and a path that stays in the strip around the ray of the point
`k` has the value read off from the sides of the ray on which it starts and ends.  This computes
the class of every loop that is cut into such pieces.

The page is the union of the cut page (`Braid.Straighten.pageCut`), which is pushed down into a
half-plane and is therefore simply connected, and of the strips around the rays
(`Braid.Straighten.sheet`), which are convex, pairwise disjoint, and meet the cut page in their
two halves; so `FundamentalGroup.exists_mulEquiv_cocycle_of_sheets` applies.
-/

open Set MulOpposite

namespace Braid.Straighten

variable {n : ℕ}

/-- The cut page is open. -/
theorem isOpen_pageCut (n : ℕ) : IsOpen (pageCut n) := by
  have h : pageCut n = {p : ℂ | p.re < n} ∩
      ⋂ k : Fin n, {p : ℂ | p.re = k.val ∧ 0 ≤ p.im}ᶜ := by
    ext p
    simp [pageCut]
  rw [h]
  refine (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_iInter_of_finite fun k => ?_)
  exact ((isClosed_eq Complex.continuous_re continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_im)).isOpen_compl

/-- The base point lies in the cut page. -/
theorem base_mem_pageCut (n : ℕ) : base n ∈ pageCut n := by
  refine ⟨by simp [base], fun k h => ?_⟩
  have h2 : (0 : ℝ) ≤ -2 := h.2
  linarith

/-- A point of the cut page stays in the cut page when it is moved down. -/
theorem mem_pageCut_of_im_le {p q : ℂ} (hp : p ∈ pageCut n) (hre : q.re = p.re)
    (him : q.im ≤ p.im) : q ∈ pageCut n := by
  refine ⟨hre ▸ hp.1, fun k h => hp.2 k ⟨hre ▸ h.1, h.2.trans him⟩⟩

/-- A point of negative imaginary part and of real part less than `n` lies in the cut page. -/
theorem mem_pageCut_of_im_neg {q : ℂ} (hre : q.re < n) (him : q.im < 0) : q ∈ pageCut n :=
  ⟨hre, fun _ h => absurd h.2 (not_le.2 him)⟩

/-- The cut page is simply connected: it is pushed down onto a horizontal line below the removed
points, and this line is contracted to a point. -/
theorem isSimplyConnected_pageCut (n : ℕ) : IsSimplyConnected (pageCut n) := by
  obtain ⟨a₁, b₁, ha₁, hb₁, h₁⟩ :=
    ContinuousMap.exists_homotopic_of_forall_mem (S := pageCut n)
      (F := fun x : ℂ × ℝ =>
        ((x.1.re : ℝ) : ℂ) + (((1 - x.2) * x.1.im - x.2 : ℝ) : ℂ) * Complex.I)
      (by fun_prop)
      (fun p hp t ht => by
        by_cases h0 : 0 ≤ p.im
        · refine mem_pageCut_of_im_le hp (by simp) ?_
          have h1 : (1 - t) * p.im ≤ 1 * p.im :=
            mul_le_mul_of_nonneg_right (by linarith [ht.1]) h0
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
          linarith [ht.1]
        · refine mem_pageCut_of_im_neg (by simpa using hp.1) ?_
          have h1 : (1 - t) * p.im ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) (not_le.1 h0).le
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
          rcases ht.1.eq_or_lt with rfl | ht0
          · simpa using not_le.1 h0
          · linarith)
  obtain ⟨a₂, b₂, ha₂, hb₂, h₂⟩ :=
    ContinuousMap.exists_homotopic_of_forall_mem (S := pageCut n)
      (F := fun x : ℂ × ℝ =>
        (((1 - x.2) * x.1.re + x.2 * ((n : ℝ) - 1) : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I)
      (by fun_prop)
      (fun p hp t ht => by
        refine mem_pageCut_of_im_neg ?_ (by simp)
        have h1 : (1 - t) * p.re ≤ (1 - t) * n :=
          mul_le_mul_of_nonneg_left hp.1.le (by linarith [ht.2])
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
        rcases ht.1.eq_or_lt with rfl | ht0
        · simpa using hp.1
        · nlinarith)
  have hc : (((n : ℝ) - 1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I ∈ pageCut n :=
    mem_pageCut_of_im_neg (by simp) (by simp)
  have e₁ : a₁ = ContinuousMap.id _ := by
    ext x : 1
    refine Subtype.ext ?_
    rw [ha₁]
    simp
  have e₂ : b₁ = a₂ := by
    ext x : 1
    refine Subtype.ext ?_
    rw [hb₁, ha₂]
    simp
  have e₃ : b₂ = ContinuousMap.const _ ⟨_, hc⟩ := by
    ext x : 1
    refine Subtype.ext ?_
    rw [hb₂]
    simp
  rw [e₁, e₂] at h₁
  rw [e₃] at h₂
  exact IsSimplyConnected.of_id_homotopic_const (h₁.trans h₂)

/-- The strip around the ray of the point `k`, as an intersection of half-planes. -/
theorem sheet_eq (k : Fin n) :
    sheet n k = {p : ℂ | (k.val : ℝ) - 1 / 4 < p.re} ∩ {p : ℂ | p.re < (k.val : ℝ) + 1 / 4} ∩
      {p : ℂ | 0 < p.im} := by
  ext p
  simp only [sheet, mem_ofPred_eq, mem_inter_iff, abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, h3⟩

/-- The set of the points of real part greater than `r` is convex. -/
theorem convex_re_gt (r : ℝ) : Convex ℝ {p : ℂ | r < p.re} :=
  convex_halfSpace_gt Complex.reLm.isLinear r

/-- The set of the points of real part less than `r` is convex. -/
theorem convex_re_lt (r : ℝ) : Convex ℝ {p : ℂ | p.re < r} :=
  convex_halfSpace_lt Complex.reLm.isLinear r

/-- The strips around the rays are open. -/
theorem isOpen_sheet (k : Fin n) : IsOpen (sheet n k) := by
  rw [sheet_eq]
  exact ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    (isOpen_lt continuous_const Complex.continuous_im)

/-- The strips around the rays are convex. -/
theorem convex_sheet (k : Fin n) : Convex ℝ (sheet n k) := by
  rw [sheet_eq]
  exact ((convex_re_gt _).inter (convex_re_lt _)).inter
    (convex_halfSpace_gt Complex.imLm.isLinear 0)

/-- A point of the strip around the ray of the point `k`, at a given distance less than `1 / 4`
to the right of the ray. -/
theorem mem_sheet_of_abs_lt (k : Fin n) {d : ℝ} (hd : |d| < 1 / 4) :
    (((k.val : ℝ) + d : ℝ) : ℂ) + Complex.I ∈ sheet n k := by
  refine ⟨?_, by simp⟩
  simpa using hd

/-- The strips around the rays are simply connected. -/
theorem isSimplyConnected_sheet (k : Fin n) : IsSimplyConnected (sheet n k) := by
  have := (convex_sheet k).contractibleSpace
    ⟨_, mem_sheet_of_abs_lt k (d := 0) (by norm_num)⟩
  show SimplyConnectedSpace (sheet n k)
  infer_instance

/-- Two of the removed points whose strips share a point are equal. -/
theorem eq_of_mem_sheet {i j : Fin n} {p : ℂ} (hi : p ∈ sheet n i) (hj : p ∈ sheet n j) :
    i = j := by
  have h1 := abs_lt.1 hi.1
  have h2 := abs_lt.1 hj.1
  have h3 : |((i.val : ℤ) : ℝ) - ((j.val : ℤ) : ℝ)| < 1 := by
    rw [abs_lt]
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [← Int.cast_sub, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h3
  exact Fin.ext (by omega)

/-- The strips around different rays are disjoint. -/
theorem disjoint_sheet {i j : Fin n} (hij : i ≠ j) : Disjoint (sheet n i) (sheet n j) :=
  disjoint_left.2 fun _ hi hj => hij (eq_of_mem_sheet hi hj)

/-- The strips around the rays lie in the half-plane of the page. -/
theorem re_lt_of_mem_sheet {k : Fin n} {p : ℂ} (hp : p ∈ sheet n k) : p.re < n := by
  have h1 := abs_lt.1 hp.1
  have h2 : ((k.val : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  linarith [h1.2]

/-- The part of a strip in the cut page consists of its right half and its left half. -/
theorem sheet_inter_pageCut (k : Fin n) :
    sheet n k ∩ pageCut n =
      sheet n k ∩ {p : ℂ | (k.val : ℝ) < p.re} ∪ sheet n k ∩ {p : ℂ | p.re < (k.val : ℝ)} := by
  ext p
  constructor
  · rintro ⟨hp, hc⟩
    rcases lt_trichotomy p.re (k.val : ℝ) with h | h | h
    · exact Or.inr ⟨hp, h⟩
    · exact absurd ⟨h, hp.2.le⟩ (hc.2 k)
    · exact Or.inl ⟨hp, h⟩
  · have key : p ∈ sheet n k → p.re ≠ (k.val : ℝ) → p ∈ sheet n k ∩ pageCut n := by
      intro hp hne
      refine ⟨hp, re_lt_of_mem_sheet hp, fun j hj => ?_⟩
      have h1 := abs_lt.1 hp.1
      have hjk : j = k := by
        refine eq_of_mem_sheet (p := p) ⟨?_, hp.2⟩ hp
        rw [hj.1]
        simp
      exact hne (hjk ▸ hj.1)
    rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact key hp (ne_of_gt h)
    · exact key hp (ne_of_lt h)

/-- The right half of a strip is path connected. -/
theorem isPathConnected_sheet_right (k : Fin n) :
    IsPathConnected (sheet n k ∩ {p : ℂ | (k.val : ℝ) < p.re}) := by
  refine ((convex_sheet k).inter (convex_re_gt _)).isPathConnected
    ⟨_, mem_sheet_of_abs_lt k (d := 1 / 8) (by rw [abs_of_pos] <;> norm_num), ?_⟩
  show (k.val : ℝ) < ((((k.val : ℝ) + 1 / 8 : ℝ) : ℂ) + Complex.I).re
  simp

/-- The left half of a strip is path connected. -/
theorem isPathConnected_sheet_left (k : Fin n) :
    IsPathConnected (sheet n k ∩ {p : ℂ | p.re < (k.val : ℝ)}) := by
  refine ((convex_sheet k).inter (convex_re_lt _)).isPathConnected
    ⟨_, mem_sheet_of_abs_lt k (d := -(1 / 8)) (by rw [abs_neg, abs_of_pos] <;> norm_num), ?_⟩
  show ((((k.val : ℝ) + -(1 / 8) : ℝ) : ℂ) + Complex.I).re < (k.val : ℝ)
  simp

/-- The cut page and the strips around the rays cover exactly the page. -/
theorem pageCut_union_sheet (n : ℕ) : pageCut n ∪ ⋃ k, sheet n k = page n := by
  ext p
  constructor
  · rintro (h | h)
    · refine ⟨h.1, fun k hk => h.2 k ?_⟩
      rw [hk]
      simp
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      refine ⟨re_lt_of_mem_sheet hk, fun j hj => ?_⟩
      have h2 : (0 : ℝ) < p.im := hk.2
      rw [hj] at h2
      simp at h2
  · intro h
    by_cases hc : ∃ k : Fin n, p.re = k.val ∧ 0 ≤ p.im
    · obtain ⟨k, hk1, hk2⟩ := hc
      refine Or.inr (mem_iUnion.2 ⟨k, ?_, ?_⟩)
      · rw [hk1]
        simp
      · refine lt_of_le_of_ne hk2 fun h0 => h.2 k ?_
        exact Complex.ext hk1 (by simpa using h0.symm)
    · exact Or.inl ⟨h.1, fun k hk => hc ⟨k, hk⟩⟩

/-- **The page of a closed braid is path connected.** -/
theorem isPathConnected_page (n : ℕ) : IsPathConnected (page n) := by
  have hcut : IsPathConnected (pageCut n) := (isSimplyConnected_pageCut n).isPathConnected
  refine ⟨base n, base_mem_page n, fun p hp => ?_⟩
  rw [← pageCut_union_sheet n] at hp ⊢
  rcases hp with hp | hp
  · exact (hcut.joinedIn _ (base_mem_pageCut n) _ hp).mono subset_union_left
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    have hq := mem_sheet_of_abs_lt k (d := 1 / 8) (by rw [abs_of_pos] <;> norm_num)
    have hq' : (((k.val : ℝ) + 1 / 8 : ℝ) : ℂ) + Complex.I ∈ pageCut n := by
      have h : (((k.val : ℝ) + 1 / 8 : ℝ) : ℂ) + Complex.I ∈ sheet n k ∩ pageCut n := by
        rw [sheet_inter_pageCut]
        refine Or.inl ⟨hq, ?_⟩
        show (k.val : ℝ) < ((((k.val : ℝ) + 1 / 8 : ℝ) : ℂ) + Complex.I).re
        simp
      exact h.2
    exact ((hcut.joinedIn _ (base_mem_pageCut n) _ hq').mono subset_union_left).trans
      (((convex_sheet k).isPathConnected ⟨_, hq⟩).joinedIn _ hq _ hk |>.mono
        ((subset_iUnion (sheet n) k).trans subset_union_right))

/-- On the strip around the ray of the point `k`, the value of a point with respect to the left
halves of the strips is its value with respect to the ray. -/
theorem sideValue_eq_side {k : Fin n} {x : ℂ} (hx : x ∈ sheet n k) :
    FundamentalGroup.sideValue (fun i : Fin n => sheet n i ∩ {p : ℂ | p.re < (i.val : ℝ)}) x =
      side k x := by
  have hSp : ∀ (i j : Fin n) (y : ℂ), y ∈ sheet n i ∩ {p : ℂ | p.re < (i.val : ℝ)} →
      y ∈ sheet n j ∩ {p : ℂ | p.re < (j.val : ℝ)} → i = j :=
    fun i j y hi hj => eq_of_mem_sheet hi.1 hj.1
  by_cases h : x.re < (k.val : ℝ)
  · rw [FundamentalGroup.sideValue_of_mem
      (Sp := fun i : Fin n => sheet n i ∩ {p : ℂ | p.re < (i.val : ℝ)}) hSp (i := k) ⟨hx, h⟩,
      side, if_pos h]
  · rw [FundamentalGroup.sideValue_of_forall_notMem, side, if_neg h]
    rintro i ⟨hi, hi'⟩
    have hik : i = k := eq_of_mem_sheet hi hx
    exact h (hik ▸ hi')

/-- **The fundamental group of the page of a closed braid is free, with its crossing function.**
There are an isomorphism `ψ` from the fundamental group of the page to the free group on the
removed points and a function `Ψ` on the paths of the plane, with values in the opposite group,
such that on the paths inside the page `Ψ` is multiplicative and invariant under homotopy, `Ψ`
is `1` on the paths that avoid the rays going up from the removed points, `Ψ` is read off from
the sides of the end points on the paths inside the strip around one ray, and `Ψ` computes `ψ` on
loops. -/
theorem exists_page_cocycle (n : ℕ) :
    ∃ (ψ : FundamentalGroup ↥(page n) ⟨base n, base_mem_page n⟩ ≃* FreeGroup (Fin n))
      (Ψ : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ),
      (∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
        (∀ t, q t ∈ page n) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q) ∧
      (∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ page n) (hq : ∀ t, q t ∈ page n),
        (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → Ψ _ _ p = Ψ _ _ q) ∧
      (∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → Ψ _ _ p = 1) ∧
      (∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
        Ψ _ _ p = op (side k b * (side k a)⁻¹)) ∧
      ∀ (l : Path (base n) (base n)) (hl : ∀ t, l t ∈ page n),
        ψ (VanKampen.loopClass (base_mem_page n) l hl) = (Ψ _ _ l).unop := by
  have key : ∀ Y : Set ℂ, pageCut n ∪ ⋃ k, sheet n k = Y → ∀ hb : base n ∈ Y,
      ∃ (ψ : FundamentalGroup ↥Y ⟨base n, hb⟩ ≃* FreeGroup (Fin n))
        (Ψ : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ),
        (∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ Y) →
          (∀ t, q t ∈ Y) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q) ∧
        (∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ Y) (hq : ∀ t, q t ∈ Y),
          (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → Ψ _ _ p = Ψ _ _ q) ∧
        (∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → Ψ _ _ p = 1) ∧
        (∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
          Ψ _ _ p = op (side k b * (side k a)⁻¹)) ∧
        ∀ (l : Path (base n) (base n)) (hl : ∀ t, l t ∈ Y),
          ψ (VanKampen.loopClass hb l hl) = (Ψ _ _ l).unop := by
    rintro Y rfl hb
    obtain ⟨ψ, Ψ, h1, h2, h3, h4, h5⟩ := FundamentalGroup.exists_mulEquiv_cocycle_of_sheets
      (Y₀ := pageCut n) (O := sheet n)
      (Sm := fun i : Fin n => sheet n i ∩ {p : ℂ | (i.val : ℝ) < p.re})
      (Sp := fun i : Fin n => sheet n i ∩ {p : ℂ | p.re < (i.val : ℝ)})
      (isOpen_pageCut n) isOpen_sheet (isSimplyConnected_pageCut n) isSimplyConnected_sheet
      (fun i j hij => disjoint_sheet hij)
      (fun i => (isOpen_sheet i).inter (isOpen_lt continuous_const Complex.continuous_re))
      (fun i => (isOpen_sheet i).inter (isOpen_lt Complex.continuous_re continuous_const))
      sheet_inter_pageCut
      (fun i => disjoint_left.2 fun p h1 h2 =>
        lt_asymm (show (i.val : ℝ) < p.re from h1.2) h2.2)
      isPathConnected_sheet_right isPathConnected_sheet_left (base_mem_pageCut n)
    refine ⟨ψ, Ψ, h1, h2, h3, fun k a b p hp => ?_, h5⟩
    have ha : a ∈ sheet n k := by simpa using hp 0
    have hb' : b ∈ sheet n k := by simpa using hp 1
    rw [h4 k p hp, sideValue_eq_side ha, sideValue_eq_side hb']
  exact key _ (pageCut_union_sheet n) (base_mem_page n)

end Braid.Straighten
