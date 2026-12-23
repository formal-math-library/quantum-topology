/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Quotient
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Labels

/-!
# The two ends of a cut book

A path of the page between points of the boundary has one degree at all times in a cut book, as
the intervals over its ends are points.  The page at the start and the page at the end, read
through the monodromy, give two degrees of paths of the plane without the slots: pulled back along
the monodromy the second agrees with the first on legs and circles, and the two agree on what
stays out of the cut.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.pageFront`, `pageBack`: the two ends.
* `DefectTQFT.SurgeryHQFT.OpenBook.InBand`: cuts inside the band about some slots.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.deg_time_eq`: one degree at all times.
* `DefectTQFT.SurgeryHQFT.OpenBook.deg_leg_back`: the legs.
* `DefectTQFT.SurgeryHQFT.OpenBook.deg_back_eq_front`: the paths out of the cut.
-/

open Complex (I)
open Set Braid

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (R : Set (page n))

/-- **The page at the start of a cut book**, continued to the plane without the slots. -/
def pageFront : C(punctured n, CutBook w R) :=
  (cutQuot w R).comp ⟨fun p => (toPage n p, ⟨0, le_rfl, zero_le_one⟩), by fun_prop⟩

/-- The monodromy of the page as a homeomorphism. -/
def pageMonodromyHomeo : page n ≃ₜ page n :=
  (continuous_pageMonodromy w).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (pageMonodromy w) ⟨pageMonodromy_injective w,
      fun p => ⟨⟨turnInv w w.length p, by
        refine (monodromy_mem_page_iff (w := w)).1 ?_
        rw [monodromy, turn_turnInv]
        exact p.2⟩, Subtype.ext (turn_turnInv w _ _)⟩⟩)

theorem pageMonodromy_symm_apply (p : page n) :
    pageMonodromy w ((pageMonodromyHomeo w).symm p) = p :=
  (pageMonodromyHomeo w).apply_symm_apply p

/-- **The page at the end of a cut book, read through the monodromy.** -/
def pageBack : C(punctured n, CutBook w R) :=
  (cutQuot w R).comp
    ⟨fun p => ((pageMonodromyHomeo w).symm (toPage n p), ⟨1, zero_le_one, le_rfl⟩), by fun_prop⟩

variable {w R}

theorem pageFront_of_mem {p : punctured n} (hp : (p : ℂ) ∈ page n) :
    pageFront w R p = cutQuot w R (⟨p, hp⟩, ⟨0, le_rfl, zero_le_one⟩) :=
  congrArg (fun z => cutQuot w R (z, ⟨0, le_rfl, zero_le_one⟩))
    (Subtype.ext (toPage_of_mem hp) : toPage n p = ⟨p, hp⟩)

theorem pageBack_monodromyMap {p : punctured n} (hp : (p : ℂ) ∈ page n) :
    pageBack w R (monodromyMap w p) = cutQuot w R (⟨p, hp⟩, ⟨1, zero_le_one, le_rfl⟩) := by
  have e : toPage n (monodromyMap w p) = pageMonodromy w ⟨p, hp⟩ :=
    Subtype.ext (toPage_of_mem (monodromy_mem_page_iff.2 hp : (monodromyMap w p : ℂ) ∈ page n))
  refine congrArg (fun z => cutQuot w R (z, ⟨1, zero_le_one, le_rfl⟩)) ?_
  rw [e]
  exact (pageMonodromyHomeo w).symm_apply_apply _

/-- **Out of the cut the two ends are one.** -/
theorem pageBack_eq_pageFront {p : punctured n} (hp : (p : ℂ) ∈ page n)
    (hR : (⟨p, hp⟩ : page n) ∉ R) : pageBack w R p = pageFront w R p := by
  rw [pageFront_of_mem hp]
  refine (cutQuot_eq_iff w R).2 (.rel _ _ (Or.inl ⟨rfl, rfl, ?_, hR⟩))
  show pageMonodromy w ((pageMonodromyHomeo w).symm (toPage n p)) = _
  rw [pageMonodromy_symm_apply]
  exact Subtype.ext (toPage_of_mem hp)

/-- The interval over a point of the boundary is a point. -/
theorem cutQuot_collapse {p : page n} (hp : p ∉ innerPage n) (t t' : Icc (0 : ℝ) 1) :
    cutQuot w R (p, t) = cutQuot w R (p, t') :=
  (cutQuot_eq_iff w R).2 (.rel _ _ (Or.inr ⟨rfl, hp⟩))

variable {G : Type w'} [Group G] (ρ : PathDegree (CutBook w R) G)

/-- A rectangle over a path of the page between two times. -/
theorem deg_time_square (c : C(unitInterval, page n)) (τ τ' : C(unitInterval, Icc (0 : ℝ) 1))
    (h₀ : c 0 ∉ innerPage n) (h₁ : c 1 ∉ innerPage n) {a b a' b' : CutBook w R} (p : Path a b)
    (q : Path a' b') (hp : ∀ s, p s = cutQuot w R (c s, τ s))
    (hq : ∀ s, q s = cutQuot w R (c s, τ' s)) : ρ.deg p = ρ.deg q := by
  let K : C(unitInterval × unitInterval, CutBook w R) := (cutQuot w R).comp
    ⟨fun y => (c y.1, projIcc 0 1 zero_le_one ((1 - (y.2 : ℝ)) * τ y.1 + y.2 * τ' y.1)),
      by fun_prop⟩
  let left : Path (K (0, 0)) (K (0, 1)) := ⟨⟨fun u => K (0, u), by fun_prop⟩, rfl, rfl⟩
  let right : Path (K (1, 0)) (K (1, 1)) := ⟨⟨fun u => K (1, u), by fun_prop⟩, rfl, rfl⟩
  let bot : Path (K (0, 0)) (K (1, 0)) := ⟨⟨fun s => K (s, 0), by fun_prop⟩, rfl, rfl⟩
  let top : Path (K (0, 1)) (K (1, 1)) := ⟨⟨fun s => K (s, 1), by fun_prop⟩, rfl, rfl⟩
  have key := ρ.deg_square K bot right left top (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl
  rw [ρ.deg_eq_one_of_const left fun _ => cutQuot_collapse h₀ _ _,
    ρ.deg_eq_one_of_const right fun _ => cutQuot_collapse h₁ _ _, mul_one, one_mul] at key
  refine ((ρ.deg_eq_of_apply_eq p bot fun s => ?_).trans key).trans
    (ρ.deg_eq_of_apply_eq top q fun s => ?_)
  · refine (hp s).trans (congrArg (fun t => cutQuot w R (c s, t)) ?_)
    simp [projIcc_val]
  · refine Eq.trans (congrArg (fun t => cutQuot w R (c s, t)) ?_) (hq s).symm
    simp [projIcc_val]

/-- **A path of the page between points of the boundary has one degree at all times.** -/
theorem deg_time_eq {x y : punctured n} (γ : Path x y) (hγ : ∀ s, (γ s : ℂ) ∈ page n)
    (h₀ : (⟨x, by simpa using hγ 0⟩ : page n) ∉ innerPage n)
    (h₁ : (⟨y, by simpa using hγ 1⟩ : page n) ∉ innerPage n) (τ : C(unitInterval, Icc (0 : ℝ) 1))
    {a b : CutBook w R} (p : Path a b)
    (hp : ∀ s, p s = cutQuot w R (⟨γ s, hγ s⟩, τ s)) :
    ρ.deg p = (ρ.comap (pageFront w R)).deg γ := by
  rw [PathDegree.comap_deg]
  refine deg_time_square ρ ⟨fun s => ⟨γ s, hγ s⟩, by fun_prop⟩ τ
    (ContinuousMap.const _ ⟨0, le_rfl, zero_le_one⟩) ?_ ?_ p _ hp fun s => pageFront_of_mem (hγ s)
  · simpa using h₀
  · simpa using h₁

/-- A path of the page out of the cut has one degree at both ends. -/
theorem deg_back_eq_front {x y : punctured n} (γ : Path x y) (hγ : ∀ s, (γ s : ℂ) ∈ page n)
    (hR : ∀ s, (⟨γ s, hγ s⟩ : page n) ∉ R) :
    (ρ.comap (pageBack w R)).deg γ = (ρ.comap (pageFront w R)).deg γ := by
  simp only [PathDegree.comap_deg]
  exact ρ.deg_eq_of_apply_eq _ _ fun s => pageBack_eq_pageFront (hγ s) (hR s)

/-! ### Cuts in the band about some slots -/

variable (R) in
/-- The cut lies within `1 / 8` of the line of the slots and within `1 / 2` of one of the slots
`C`. -/
def InBand (C : Set (Fin n)) : Prop :=
  ∀ p ∈ R, |(p : ℂ).im| < 1 / 8 ∧ ∃ j ∈ C, |(p : ℂ).re - j.val| ≤ 1 / 2

variable {C : Set (Fin n)} (hR : InBand R C)

include hR in
theorem notMem_of_im_le {p : page n} (h : (p : ℂ).im ≤ -(1 / 8)) : p ∉ R := fun hp => by
  linarith [(abs_lt.1 (hR p hp).1).1]

include hR in
/-- The line over a slot without cut misses it. -/
theorem notMem_of_near_slot {k : Fin n} (hk : k ∉ C) {p : page n}
    (h : |(p : ℂ).re - k.val| ≤ 1 / 10) : p ∉ R := fun hp => by
  obtain ⟨j, hj, hj'⟩ := (hR p hp).2
  obtain ⟨a, b⟩ := abs_le.1 h
  obtain ⟨a', b'⟩ := abs_le.1 hj'
  rcases Nat.lt_or_gt_of_ne fun e : k.val = j.val => hk (Fin.ext e ▸ hj) with hlt | hlt
  · have : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
    linarith
  · have : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hlt
    linarith

include hR in
/-- The intervals over the base point have degree one. -/
theorem deg_back_column_base (k : Fin n) {a b : CutBook w R} (col : Path a b)
    (hcol : ∀ t, col t = cutQuot w R (⟨-I, neg_I_mem_page k⟩, t)) : ρ.deg col = 1 := by
  let K : C(unitInterval × unitInterval, CutBook w R) := (cutQuot w R).comp
    ⟨fun y => (⟨rim n y.1, rim_mem_page k y.1⟩, y.2), by fun_prop⟩
  let left : Path (K (0, 0)) (K (0, 1)) := ⟨⟨fun u => K (0, u), by fun_prop⟩, rfl, rfl⟩
  let right : Path (K (1, 0)) (K (1, 1)) := ⟨⟨fun u => K (1, u), by fun_prop⟩, rfl, rfl⟩
  let bot : Path (K (0, 0)) (K (1, 0)) := ⟨⟨fun s => K (s, 0), by fun_prop⟩, rfl, rfl⟩
  let top : Path (K (0, 1)) (K (1, 1)) := ⟨⟨fun s => K (s, 1), by fun_prop⟩, rfl, rfl⟩
  have key := ρ.deg_square K bot right left top (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl
  rw [ρ.deg_eq_one_of_const right fun _ => cutQuot_collapse (fun h => rimPt_notMem_pageInterior
      (n := n) (by simpa [innerPage] using h)) _ _, mul_one,
    show ρ.deg top = ρ.deg bot from ρ.deg_eq_of_apply_eq _ _ fun s => ?_, right_eq_mul] at key
  · refine (ρ.deg_eq_of_apply_eq col left fun t => (hcol t).trans ?_).trans key
    exact congrArg (fun z => cutQuot w R (z, t)) (Subtype.ext (by
      show -I = (rim n 0 : ℂ)
      rw [(rim n).source]
      rfl))
  · have hs : (⟨rim n s, rim_mem_page k s⟩ : page n) ∉ R :=
      notMem_of_im_le hR (by linarith [im_rim_le (n := n) s])
    refine (cutQuot_eq_iff w R).2 (.rel _ _ (Or.inl ⟨rfl, rfl, Subtype.ext ?_, hs⟩))
    show turn w w.length (rim n s : ℂ) = _
    exact turn_of_notMem_box w _ fun hb => by
      linarith [(abs_lt.1 hb.2.2).1, im_rim_le (n := n) s]

include hR in
/-- **Pulled back along the monodromy the legs keep their degrees.** -/
theorem deg_leg_back (k : Fin n) :
    ((ρ.comap (pageBack w R)).comap (monodromyMap w)).deg (leg k) =
      (ρ.comap (pageFront w R)).deg (leg k) := by
  simp only [PathDegree.comap_deg]
  let K : C(unitInterval × unitInterval, CutBook w R) :=
    (cutQuot w R).comp ⟨fun y => (⟨leg k y.1, leg_mem_page k y.1⟩, y.2), by fun_prop⟩
  let left : Path (K (0, 0)) (K (0, 1)) := ⟨⟨fun u => K (0, u), by fun_prop⟩, rfl, rfl⟩
  let right : Path (K (1, 0)) (K (1, 1)) := ⟨⟨fun u => K (1, u), by fun_prop⟩, rfl, rfl⟩
  let bot : Path (K (0, 0)) (K (1, 0)) := ⟨⟨fun s => K (s, 0), by fun_prop⟩, rfl, rfl⟩
  let top : Path (K (0, 1)) (K (1, 1)) := ⟨⟨fun s => K (s, 1), by fun_prop⟩, rfl, rfl⟩
  have key := ρ.deg_square K bot right left top (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl
  rw [deg_back_column_base ρ hR k left fun t =>
      congrArg (fun z => cutQuot w R (z, t)) (Subtype.ext (by
        show (leg k 0 : ℂ) = -I
        rw [(leg k).source]
        rfl)),
    ρ.deg_eq_one_of_const right fun _ => cutQuot_collapse (fun h =>
      slot_add_notMem_pageInterior k (o := (-1 / 20 : ℝ) * I)
        (by rw [norm_mul, Complex.norm_real, Complex.norm_I]; norm_num)
        (by
          change (leg k 1 : ℂ) ∈ pageInterior n at h
          rwa [(leg k).target] at h)) _ _, mul_one, one_mul] at key
  refine ((ρ.deg_eq_of_apply_eq _ top fun s => ?_).trans key.symm).trans
    (ρ.deg_eq_of_apply_eq bot _ fun s => ?_)
  · exact pageBack_monodromyMap (leg_mem_page k s)
  · exact (pageFront_of_mem (leg_mem_page k s)).symm

/-- Pulled back along the monodromy the halves of circles keep their degrees. -/
theorem deg_arc_back (k : Fin n) :
    ((ρ.comap (pageBack w R)).comap (monodromyMap w)).deg (arcLeft k) =
        (ρ.comap (pageFront w R)).deg (arcLeft k) ∧
      ((ρ.comap (pageBack w R)).comap (monodromyMap w)).deg (arcRight k) =
        (ρ.comap (pageFront w R)).deg (arcRight k) := by
  have hmem : ∀ t : ℝ, (k.val : ℂ) + arcOffset t ∈ page n := fun t =>
    slot_add_mem_page k (norm_arcOffset t).ge (by rw [norm_arcOffset]; norm_num)
  simp only [PathDegree.comap_deg]
  constructor <;>
    exact ρ.deg_eq_of_apply_eq _ _ fun s => (pageBack_monodromyMap (hmem _)).trans
      ((cutQuot_collapse (slot_add_notMem_pageInterior k (norm_arcOffset _)) _ _).trans
        (pageFront_of_mem (hmem _)).symm)

include hR in
/-- **A leg to a slot without cut has one degree at both ends.** -/
theorem deg_leg_back_of_notMem {k : Fin n} (hk : k ∉ C) :
    (ρ.comap (pageBack w R)).deg (leg k) = (ρ.comap (pageFront w R)).deg (leg k) := by
  have hk₀ : (0 : ℝ) ≤ k.val := k.val.cast_nonneg
  have hk₁ : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  let c : punctured n := overSlot k (-1) (by norm_num)
  let u : Path (basePt n) c := straightBelow _ _ (by simp [basePt]) (by simp [c, overSlot])
  let v : Path c (overSlot k (-1 / 20) (by norm_num)) :=
    straightBelow _ _ (by simp [c, overSlot]) (by simp [overSlot]; norm_num)
  have hu : ∀ s, (u s : ℂ).im = -1 ∧ (u s : ℂ).re = (s : ℝ) * k.val := fun s => by
    have e : (u s : ℂ) = (1 - (s : ℝ) : ℂ) * -I + (s : ℂ) * (k.val + ((-1 : ℝ) : ℂ) * I) := rfl
    refine ⟨?_, ?_⟩
    · rw [e]; simp; ring
    · rw [e]; simp
  have hv : ∀ s, (v s : ℂ).re = k.val ∧ (v s : ℂ).im ≤ -(1 / 20) ∧ -1 ≤ (v s : ℂ).im := fun s => by
    obtain ⟨h₀, h₁⟩ := s.2
    have e : (v s : ℂ) = (1 - (s : ℝ) : ℂ) * (k.val + ((-1 : ℝ) : ℂ) * I) +
        (s : ℂ) * (k.val + ((-1 / 20 : ℝ) : ℂ) * I) := rfl
    refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> simp <;> nlinarith
  have hup : ∀ s, (u s : ℂ) ∈ page n := fun s =>
    mem_page_of_below (by rw [(hu s).2]; nlinarith [s.2.1, s.2.2])
      (by rw [(hu s).2]; nlinarith [s.2.1]) (hu s).1.ge (by rw [(hu s).1]; norm_num)
  have hvp : ∀ s, (v s : ℂ) ∈ page n := fun s =>
    mem_page_of_below (by rw [(hv s).1]; linarith) (by rw [(hv s).1]; linarith) (hv s).2.2
      (by linarith [(hv s).2.1])
  have split : ∀ η : PathDegree (punctured n) G, η.deg (leg k) = η.deg u * η.deg v := fun η => by
    rw [← η.deg_trans]
    refine η.deg_eq_of_starConvex (s := {z | z.im < 0})
      ((convex_halfSpace_im_lt 0).starConvex (x := -I) (by simp))
      (fun z hz => mem_punctured_of_im_ne (ne_of_lt hz)) _ _ rfl rfl (fun s => ?_) fun s => ?_
    · exact straight_mem_of_im_neg (by simp [basePt]) (by simp [overSlot]; norm_num) s
    · rw [Path.trans_apply]
      split_ifs
      · show (u _ : ℂ).im < 0
        rw [(hu _).1]
        norm_num
      · exact lt_of_le_of_lt (hv _).2.1 (by norm_num)
  rw [split, split, deg_back_eq_front ρ u hup (fun s => notMem_of_im_le hR (by
      show (u s : ℂ).im ≤ _
      rw [(hu s).1]
      norm_num)),
    deg_back_eq_front ρ v hvp fun s => notMem_of_near_slot hR hk (by
      show |(v s : ℂ).re - k.val| ≤ _
      rw [(hv s).1, sub_self, abs_zero]
      norm_num)]

end DefectTQFT.SurgeryHQFT.OpenBook

end
