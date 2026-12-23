/-
The loop around all slots of a closed braid, as the product of the loops around the slots.
-/
import Canon.Lemmas.FurtherTheory.SurgeryInvariant.SimplyConnected
import Canon.Lemmas.LinkHomotopy.Polygon

/-!
# The loop around all slots of a braid

In the picture plane of a braid the clockwise loop around all slots, seen from the viewer, is the
product of the loops around the slots from left to right.

## Main definitions and results

* `DefectTQFT.RowLoop.around`: the loop around all slots.
* `DefectTQFT.RowLoop.mk_eq_prod`: it is the product of the loops around the slots.
* `DefectTQFT.RowLoop.exists_path_around`: in a presentation by surgery on a labelled closed braid
  its class is the product of the degrees of the slots.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.RowLoop

section Plane

open scoped unitInterval

/-- The part of the picture plane of a braid on `n` strands left of the axis and off the slots. -/
def page (n : ℕ) : Set ℂ :=
  {z | z.re < n ∧ ∀ k : Fin n, z ≠ (k : ℕ)}

/-- The path from the viewer's point `-i` between the slots `j - 1` and `j` to the point `i`. -/
def climb (j : ℕ) : Path (-Complex.I) Complex.I :=
  (Path.segment (-Complex.I) (j - 1 / 2 - Complex.I)).trans
    ((Path.segment (j - 1 / 2 - Complex.I) (j - 1 / 2 + Complex.I)).trans
      (Path.segment (j - 1 / 2 + Complex.I) Complex.I))

/-- The clockwise loop from the viewer's point `-i` around the slots `0, …, n - 1`: the boundary of
the rectangle with the corners `-1/2 ± i` and `n - 1/2 ± i`. -/
def around (n : ℕ) : Path (-Complex.I) (-Complex.I) :=
  (climb 0).trans (climb n).symm

/-- The viewer's side of the picture plane. -/
def near (n : ℕ) : Set ℂ :=
  {z | z.re < n} ∩ {z | z.im < 0}

/-- The other side of the picture plane. -/
def far (n : ℕ) : Set ℂ :=
  {z | z.re < n} ∩ {z | 0 < z.im}

/-- The strip between the slots `j - 1` and `j`. -/
def gap (j : ℕ) : Set ℂ :=
  {z | (j : ℝ) - 1 < z.re} ∩ {z | z.re < j}

variable {n j : ℕ}

theorem convex_near : Convex ℝ (near n) :=
  (convex_halfSpace_re_lt _).inter (convex_halfSpace_im_lt _)

theorem convex_far : Convex ℝ (far n) :=
  (convex_halfSpace_re_lt _).inter (convex_halfSpace_im_gt _)

theorem convex_gap : Convex ℝ (gap j) :=
  (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)

theorem near_subset : near n ⊆ page n := by
  rintro z ⟨hz, hi⟩
  refine ⟨hz, ?_⟩
  rintro k rfl
  simp at hi

theorem far_subset : far n ⊆ page n := by
  rintro z ⟨hz, hi⟩
  refine ⟨hz, ?_⟩
  rintro k rfl
  simp at hi

theorem gap_subset (hj : j ≤ n) : gap j ⊆ page n := by
  rintro z ⟨hz, hz'⟩
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  refine ⟨lt_of_lt_of_le hz' hj', ?_⟩
  rintro k rfl
  simp only [mem_ofPred_eq, Complex.natCast_re] at hz hz'
  have h₁ : (k : ℕ) < j := by exact_mod_cast hz'
  have h₂ : (j : ℝ) < ((k : ℕ) + 1 : ℕ) := by push_cast; linarith
  have h₃ : j < (k : ℕ) + 1 := by exact_mod_cast h₂
  omega

theorem neg_I_mem (hn : 0 < n) : -Complex.I ∈ near n := by
  simp [near, hn]

theorem I_mem (hn : 0 < n) : Complex.I ∈ far n := by
  simp [far, hn]

theorem mem_near (hj : j ≤ n) : (j - 1 / 2 - Complex.I : ℂ) ∈ near n := by
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  simp [near]
  linarith

theorem mem_far (hj : j ≤ n) : (j - 1 / 2 + Complex.I : ℂ) ∈ far n := by
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  simp [far]
  linarith

theorem mem_gap (y : ℂ) (hy : y.re = 0) : (j - 1 / 2 + y : ℂ) ∈ gap j := by
  simp [gap, hy]
  norm_num

open Path Path.HomotopicIn

/-- A path that passes once from the viewer's side to the other side, between two slots, is the
standard one up to homotopy off the slots. -/
theorem homotopicIn_climb (hn : 0 < n) (hj : j ≤ n) {x y : ℂ} {p : Path (-Complex.I) x}
    {q : Path x y} {r : Path y Complex.I} (hp : ∀ t, p t ∈ near n) (hq : ∀ t, q t ∈ gap j)
    (hr : ∀ t, r t ∈ far n) : (p.trans (q.trans r)).HomotopicIn (page n) (climb j) := by
  have hx : x ∈ near n := by simpa using hp 1
  have hx' : x ∈ gap j := by simpa using hq 0
  have hy : y ∈ far n := by simpa using hr 0
  have hy' : y ∈ gap j := by simpa using hq 1
  have hl : (j - 1 / 2 - Complex.I : ℂ) ∈ near n := mem_near hj
  have hl' : (j - 1 / 2 - Complex.I : ℂ) ∈ gap j := by
    simpa [sub_eq_add_neg] using mem_gap (j := j) (-Complex.I) (by simp)
  have hu : (j - 1 / 2 + Complex.I : ℂ) ∈ far n := mem_far hj
  have hu' : (j - 1 / 2 + Complex.I : ℂ) ∈ gap j := mem_gap Complex.I (by simp)
  have s₁ := segment_mem_of_convex convex_near (neg_I_mem hn) hl
  have s₂ := segment_mem_of_convex convex_near hl hx
  have s₂' := segment_mem_of_convex convex_gap hl' hx'
  have s₃ := segment_mem_of_convex convex_far hy hu
  have s₃' := segment_mem_of_convex convex_gap hy' hu'
  have s₄ := segment_mem_of_convex convex_far hu (I_mem hn)
  have m₁ := fun t => near_subset (s₁ t)
  have m₂ := fun t => near_subset (s₂ t)
  have m₃ := fun t => far_subset (s₃ t)
  have m₄ := fun t => far_subset (s₄ t)
  have mq := fun t => gap_subset hj (hq t)
  have h₁ : p.HomotopicIn (page n) ((Path.segment _ (j - 1 / 2 - Complex.I)).trans
      (Path.segment _ x)) := of_convex convex_near near_subset hp (trans_mem s₁ s₂)
  have h₂ : r.HomotopicIn (page n) ((Path.segment y (j - 1 / 2 + Complex.I)).trans
      (Path.segment _ _)) := of_convex convex_far far_subset hr (trans_mem s₃ s₄)
  have h₃ : ((Path.segment (j - 1 / 2 - Complex.I) x).trans (q.trans
      (Path.segment y (j - 1 / 2 + Complex.I)))).HomotopicIn (page n) (Path.segment _ _) :=
    of_convex convex_gap (gap_subset hj) (trans_mem s₂' (trans_mem hq s₃'))
      (segment_mem_of_convex convex_gap hl' hu')
  refine (h₁.hcomp ((HomotopicIn.refl mq).hcomp h₂)).trans ?_
  refine (HomotopicIn.assoc m₁ m₂ (trans_mem mq (trans_mem m₃ m₄))).trans ?_
  refine (HomotopicIn.refl m₁).hcomp ?_
  refine ((HomotopicIn.refl m₂).hcomp (HomotopicIn.assoc mq m₃ m₄).symm).trans ?_
  exact (HomotopicIn.assoc m₂ (trans_mem mq m₃) m₄).symm.trans (h₃.hcomp (HomotopicIn.refl m₄))

/-- A loop that passes once to the other side between two slots and back between two others. -/
theorem homotopicIn_of_pieces (hn : 0 < n) {k : ℕ} (hj : j ≤ n) (hk : k ≤ n)
    (γ : Path (-Complex.I) (-Complex.I)) {t₁ t₂ t₃ t₄ : I} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃)
    (h₃₄ : t₃ ≤ t₄) (m₁ : ∀ t ≤ t₁, γ t ∈ near n) (m₂ : ∀ t ∈ Icc t₁ t₂, γ t ∈ gap j)
    (m₃ : ∀ t ∈ Icc t₂ t₃, γ t ∈ far n) (m₄ : ∀ t ∈ Icc t₃ t₄, γ t ∈ gap k)
    (m₅ : ∀ t ≥ t₄, γ t ∈ near n) :
    γ.HomotopicIn (page n) ((climb j).trans (climb k).symm) := by
  have hγ : ∀ t, γ t ∈ page n := fun t => by
    rcases le_total t t₁ with h | h
    · exact near_subset (m₁ t h)
    rcases le_total t t₂ with h' | h'
    · exact gap_subset hj (m₂ t ⟨h, h'⟩)
    rcases le_total t t₃ with h'' | h''
    · exact far_subset (m₃ t ⟨h', h''⟩)
    rcases le_total t t₄ with h''' | h'''
    · exact gap_subset hk (m₄ t ⟨h'', h'''⟩)
    · exact near_subset (m₅ t h''')
  have sub : ∀ {u v : I} {K : Set ℂ}, u ≤ v → (∀ t ∈ Icc u v, γ t ∈ K) →
      ∀ t, γ.subpath u v t ∈ K := fun {u v K} huv h t => by
    have := mem_range_self (f := γ.subpath u v) t
    rw [γ.range_subpath_of_le u v huv] at this
    obtain ⟨s, hs, hs'⟩ := this
    exact hs' ▸ h s hs
  have d : ∀ u v t, γ.subpath u v t ∈ page n := fun u v t => hγ _
  have key : ((γ.subpath 0 t₁).trans ((γ.subpath t₁ t₂).trans ((γ.subpath t₂ t₃).trans
      ((γ.subpath t₃ t₄).trans (γ.subpath t₄ 1))))).HomotopicIn (page n) (γ.subpath 0 1) :=
    ((HomotopicIn.refl (d _ _)).hcomp (((HomotopicIn.refl (d _ _)).hcomp
      (((HomotopicIn.refl (d _ _)).hcomp (subpath_trans hγ _ _ _)).trans
        (subpath_trans hγ _ _ _))).trans (subpath_trans hγ _ _ _))).trans (subpath_trans hγ _ _ _)
  have key' := (key.cast γ.source.symm γ.target.symm).symm
  rw [γ.subpath_zero_one] at key'
  let s₁ : Path (-Complex.I) (γ t₁) := (γ.subpath 0 t₁).cast γ.source.symm rfl
  let s₅ : Path (γ t₄) (-Complex.I) := (γ.subpath t₄ 1).cast rfl γ.target.symm
  have e₁ : ∀ t, s₁ t ∈ near n := sub t₁.2.1 fun t ht => m₁ t ht.2
  have e₂ := sub h₁₂ m₂
  have e₃ := sub h₂₃ m₃
  have e₄ := sub h₃₄ m₄
  have e₅ : ∀ t, s₅ t ∈ near n := sub t₄.2.2 fun t ht => m₅ t ht.1
  have f₂ := m₃ t₂ ⟨le_rfl, h₂₃⟩
  have f₃ := m₃ t₃ ⟨h₂₃, le_rfl⟩
  have i₂ := segment_mem_of_convex convex_far f₂ (I_mem hn)
  have i₃ := segment_mem_of_convex convex_far (I_mem hn) f₃
  have g₁ := fun t => near_subset (e₁ t)
  have g₂ := fun t => gap_subset hj (e₂ t)
  have g₄ := fun t => gap_subset hk (e₄ t)
  have g₅ := fun t => near_subset (e₅ t)
  have l₂ := fun t => far_subset (i₂ t)
  have l₃ := fun t => far_subset (i₃ t)
  have key₂ : γ.HomotopicIn (page n) (s₁.trans ((γ.subpath t₁ t₂).trans ((γ.subpath t₂ t₃).trans
      ((γ.subpath t₃ t₄).trans s₅)))) := key'
  refine key₂.trans (((HomotopicIn.refl g₁).hcomp ((HomotopicIn.refl g₂).hcomp
    ((of_convex convex_far far_subset e₃ (trans_mem i₂ i₃)).hcomp
      (HomotopicIn.refl (trans_mem g₄ g₅))))).trans ?_)
  have r₁ := homotopicIn_climb hn hj e₁ e₂ i₂
  have r₂ := (homotopicIn_climb hn hk (symm_mem e₅) (symm_mem e₄) (symm_mem i₃)).symm₂
  rw [Path.trans_symm, Path.trans_symm, Path.symm_symm, Path.symm_symm, Path.symm_symm] at r₂
  have r₃ := r₁.hcomp ((HomotopicIn.assoc l₃ g₄ g₅).symm.trans r₂)
  refine HomotopicIn.trans ?_ r₃
  refine ((HomotopicIn.refl g₁).hcomp (((HomotopicIn.refl g₂).hcomp
    (HomotopicIn.assoc l₂ l₃ (trans_mem g₄ g₅))).trans
      (HomotopicIn.assoc g₂ l₂ (trans_mem l₃ (trans_mem g₄ g₅))).symm)).trans ?_
  exact (HomotopicIn.assoc g₁ (trans_mem g₂ l₂) (trans_mem l₃ (trans_mem g₄ g₅))).symm

section Slot

variable (a : ℕ) {s : ℝ}

/-- The loop of a slot on its way to the circle. -/
theorem slotLoop_of_le (h : s ≤ 1 / 3) :
    slotLoop a s = ⟨3 * s * a, 3 * s * (3 / 4) - 1⟩ := by
  rw [slotLoop, if_pos h]
  apply Complex.ext <;> simp
  ring

/-- The loop of a slot on the circle. -/
theorem slotLoop_of_mem (h : s ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    slotLoop a s = ⟨a - 1 / 4 * Real.sin (2 * Real.pi * (3 * s - 1)),
      -(1 / 4 * Real.cos (2 * Real.pi * (3 * s - 1)))⟩ := by
  rcases h.1.eq_or_lt with rfl | h'
  · rw [slotLoop_of_le a le_rfl]
    norm_num
  · rw [slotLoop, if_neg h'.not_ge, if_pos h.2]
    generalize 2 * Real.pi * (3 * s - 1) = θ
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, sub_eq_add_neg]

/-- The loop of a slot on its way back. -/
theorem slotLoop_of_ge (h : 2 / 3 ≤ s) :
    slotLoop a s = ⟨3 * (1 - s) * a, 3 * (1 - s) * (3 / 4) - 1⟩ := by
  rcases h.eq_or_lt with rfl | h'
  · rw [slotLoop_of_mem a (by norm_num)]
    norm_num
  · rw [slotLoop, if_neg (by linarith), if_neg h'.not_ge]
    apply Complex.ext <;> simp
    ring

end Slot

/-- The loop around the slot `a` as a path. -/
def slotPath (a : ℕ) : Path (-Complex.I) (-Complex.I) where
  toFun s := slotLoop a s
  continuous_toFun :=
    (FurtherTheory.XBraidSurgery.continuous_slotLoop a).comp continuous_subtype_val
  source' := by simp [slotLoop]
  target' := by norm_num [slotLoop]

/-- The loop around the slot `a` passes to the other side on the left of the slot and back on its
right. -/
theorem slotPath_homotopicIn (a : Fin n) :
    (slotPath a).HomotopicIn (page n) ((climb a).trans (climb (a + 1)).symm) := by
  have ha : ((a : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast a.isLt
  have ha0 : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _
  have hπ := Real.pi_pos
  have hre : ∀ s : ℝ, (slotLoop a s).re < n := fun s =>
    (FurtherTheory.XBraidSurgery.slotLoop_mem a s).1
  refine homotopicIn_of_pieces a.pos a.isLt.le a.isLt (slotPath a)
    (t₁ := ⟨3 / 8, by norm_num⟩) (t₂ := ⟨11 / 24, by norm_num⟩) (t₃ := ⟨13 / 24, by norm_num⟩)
    (t₄ := ⟨5 / 8, by norm_num⟩) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t, ht₀, ht₁⟩ (ht : t ≤ 3 / 8)
    refine ⟨hre t, ?_⟩
    change (slotLoop a t).im < 0
    rcases le_total t (1 / 3) with h | h
    · rw [slotLoop_of_le _ h]
      simp only
      linarith
    · rw [slotLoop_of_mem _ ⟨h, by linarith⟩]
      have := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi * (3 * t - 1)) ⟨by nlinarith, by nlinarith⟩
      simp only
      linarith
  · rintro ⟨t, ht₀, ht₁⟩ ⟨h : 3 / 8 ≤ t, h' : t ≤ 11 / 24⟩
    change ((a : ℕ) : ℝ) - 1 < (slotLoop a t).re ∧ (slotLoop a t).re < ((a : ℕ) : ℝ)
    rw [slotLoop_of_mem _ ⟨by linarith, by linarith⟩]
    have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * (3 * t - 1)) (by nlinarith)
      (by nlinarith)
    have := Real.sin_le_one (2 * Real.pi * (3 * t - 1))
    constructor <;> simp only <;> linarith
  · rintro ⟨t, ht₀, ht₁⟩ ⟨h : 11 / 24 ≤ t, h' : t ≤ 13 / 24⟩
    refine ⟨hre t, ?_⟩
    change 0 < (slotLoop a t).im
    rw [slotLoop_of_mem _ ⟨by linarith, by linarith⟩]
    have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2 * Real.pi * (3 * t - 1)) (by nlinarith)
      (by nlinarith)
    simp only
    linarith
  · rintro ⟨t, ht₀, ht₁⟩ ⟨h : 13 / 24 ≤ t, h' : t ≤ 5 / 8⟩
    change (((a : ℕ) + 1 : ℕ) : ℝ) - 1 < (slotLoop a t).re ∧
      (slotLoop a t).re < (((a : ℕ) + 1 : ℕ) : ℝ)
    rw [slotLoop_of_mem _ ⟨by linarith, by linarith⟩]
    have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * (3 * t - 1) - Real.pi)
      (by nlinarith) (by nlinarith)
    rw [Real.sin_sub_pi] at this
    have := Real.neg_one_le_sin (2 * Real.pi * (3 * t - 1))
    constructor <;> simp only <;> push_cast <;> linarith
  · rintro ⟨t, ht₀, ht₁⟩ (ht : 5 / 8 ≤ t)
    refine ⟨hre t, ?_⟩
    change (slotLoop a t).im < 0
    rcases le_total (2 / 3) t with h | h
    · rw [slotLoop_of_ge _ h]
      simp only
      linarith
    · rw [slotLoop_of_mem _ ⟨by linarith, h⟩]
      have := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi * (3 * t - 1) - 2 * Real.pi)
        ⟨by nlinarith, by nlinarith⟩
      rw [Real.cos_sub_two_pi] at this
      simp only
      linarith

theorem climb_mem (hn : 0 < n) (hj : j ≤ n) (t : I) : climb j t ∈ page n := by
  have hl : (j - 1 / 2 - Complex.I : ℂ) ∈ gap j := by
    simpa [sub_eq_add_neg] using mem_gap (j := j) (-Complex.I) (by simp)
  exact (homotopicIn_climb hn hj
    (segment_mem_of_convex convex_near (neg_I_mem hn) (mem_near hj))
    (segment_mem_of_convex convex_gap hl (mem_gap Complex.I (by simp)))
    (segment_mem_of_convex convex_far (mem_far hj) (I_mem hn))).mem_right t

theorem around_mem (hn : 0 < n) : ∀ t, around n t ∈ page n :=
  trans_mem (climb_mem hn n.zero_le) (symm_mem (climb_mem hn le_rfl))

section Product

universe v'

variable {X : Type v'} [TopologicalSpace X]

/-- A product of loops that go forth along one path and back along the next one. -/
theorem prod_mk {x y : X} : ∀ {m : ℕ} (c : Fin (m + 1) → Path x y),
    (List.ofFn fun a : Fin m => FundamentalGroup.Concat.mk
      ((c a.castSucc).trans (c a.succ).symm)).prod =
        FundamentalGroup.Concat.mk ((c 0).trans (c (Fin.last m)).symm)
  | 0, c => by
    refine congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) ?_
    change Path.Homotopic.Quotient.mk (Path.refl x) = .mk ((c 0).trans (c 0).symm)
    simp [Path.Homotopic.Quotient.mk_trans]
  | m + 1, c => by
    rw [List.ofFn_succ, List.prod_cons]
    refine (congrArg (_ * ·) (prod_mk fun a => c a.succ)).trans ?_
    refine congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) ?_
    change Path.Homotopic.Quotient.mk (((c 0).trans (c 1).symm).trans
      ((c 1).trans (c (Fin.last (m + 1))).symm)) = _
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (.mk (c 1).symm), Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    rfl

variable {F : ℂ → X} {x : X}

/-- **The loop around all slots.**  In a space to which the picture plane off the slots is mapped,
the class of the loop around all slots is the product of the classes of the loops around the slots,
from left to right. -/
theorem mk_eq_prod (hF : ContinuousOn F (page n)) (hn : 0 < n) {p : Fin n → Path x x}
    (hp : ∀ a s, p a s = F (slotLoop a (s : ℝ))) {q : Path x x} (hq : ∀ s, q s = F (around n s)) :
    FundamentalGroup.Concat.mk q = (List.ofFn fun a => FundamentalGroup.Concat.mk (p a)).prod := by
  obtain rfl : F (-Complex.I) = x := by simpa using (hq 0).symm
  let f : C(page n, X) := ⟨fun z => F z, continuousOn_iff_continuous_domRestrict.1 hF⟩
  let c (j : Fin (n + 1)) : Path (F (-Complex.I)) (F Complex.I) :=
    ((climb j).subtypeMk (climb_mem hn (Nat.lt_succ_iff.1 j.2))).map f.continuous
  have hc : ∀ (j k : Fin (n + 1)) (s : I), ((c j).trans (c k).symm) s =
      F (((climb j).trans (climb k).symm) s) := by
    intro j k s
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  have h₁ : ∀ a, FundamentalGroup.Concat.mk (p a) = .mk ((c a.castSucc).trans (c a.succ).symm) := by
    intro a
    obtain ⟨h, h', H⟩ := slotPath_homotopicIn a
    refine congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) (Quotient.sound ?_)
    exact Path.Homotopic.of_forall_eq (fun s => hp a s) (fun s => hc _ _ s) (H.map f)
  simp only [h₁, prod_mk]
  exact congrArg _ (Path.ext (funext fun s => (hq s).trans (hc 0 (Fin.last n) s).symm))

end Product

end Plane

section Surgery

universe w' v'

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {o : Manifold.Orientation I M} {g : C(M, X)}

/-- **The degrees multiply from left to right.**  When a manifold with a map is presented by surgery
on a labelled closed braid, the class of the image of the loop around all slots is the product of
the degrees of the slots, from left to right. -/
theorem exists_path_around (hn : 0 < n) (h : IsXBraidSurgery φ w t d o g) :
    ∃ (m : ℕ) (f : Fin m → Fin n) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
      (T : Knot.Tube L.toSphere) (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (g' : C(M, X)),
      Braid.IsClosedBraidFrom w f L ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o σ ∧ g.Homotopic g' ∧
      (∀ a : Fin n, ∃ p : Path x x,
        (∀ s, p s = g' (σ (Knot.stereoInv
          (Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos n (slotLoop a (s : ℝ))) 0)))) ∧
        φ (FundamentalGroup.Concat.mk p) =
          strandDegree d (t a, ReshetikhinTuraev.Component.mk w a)) ∧
      ∃ p : Path x x,
        (∀ s, p s = g' (σ (Knot.stereoInv
          (Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos n (around n s)) 0)))) ∧
        φ (FundamentalGroup.Concat.mk p) = ((slotRow w t).map (strandDegree d)).prod := by
  obtain ⟨-, m, f, L, T, σ, hL, -, hσ, g', hg, hp⟩ := h
  refine ⟨m, f, L, T, σ, g', hL, hσ, hg, hp, ?_⟩
  choose p hp hφ using hp
  have hF : ContinuousOn (fun z => g' (σ (Knot.stereoInv
      (Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos n z) 0)))) (page n) := by
    refine g'.continuous.comp_continuousOn (hσ.continuousOn.comp (Continuous.continuousOn
      (Knot.continuous_stereoInv.comp ?_)) fun z hz =>
        FurtherTheory.XBraidSurgery.pagePoint_mem_complement hL hz.1 hz.2)
    unfold Braid.ClosedBraid.cyl Braid.ClosedBraid.pagePos
    fun_prop
  have hx : g' (σ (Knot.stereoInv (Braid.ClosedBraid.cyl
      (Braid.ClosedBraid.pagePos n (-Complex.I)) 0))) = x := by
    simpa [slotLoop] using (hp ⟨0, hn⟩ 0).symm
  let q : Path x x :=
    { toFun := fun s => g' (σ (Knot.stereoInv
        (Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos n (around n s)) 0)))
      continuous_toFun := hF.comp_continuous (around n).continuous (around_mem hn)
      source' := by simpa using hx
      target' := by simpa using hx }
  refine ⟨q, fun s => rfl, ?_⟩
  rw [mk_eq_prod hF hn hp (q := q) fun s => rfl, map_list_prod, List.map_ofFn, slotRow,
    List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext hφ)

end Surgery

end DefectTQFT.RowLoop

end
