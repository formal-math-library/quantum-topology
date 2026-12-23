/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.CutPoint

/-!
# The cut book placed outside the boxes and tubes

Given the drawn book straightened at the link as a quotient of a space, the book cut along the
open rectangles of the coupons goes injectively to that space, and covers exactly what is outside
the interior of the boxes and square tubes.

## Main definitions

* `FieldTheoryResults.CutExterior.Layout.pushedPoint`: the opened and pushed point over a point of the page.
* `FieldTheoryResults.CutExterior.Layout.cutPlace`: the map of the cut book.

## Main results

* `FieldTheoryResults.CutExterior.Layout.cutPlace_injective`, `range_cutPlace`: it is a bijection onto the
  outside of the boxes and tubes.
-/

open Set Complex Topology Filter
open DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

namespace FieldTheoryResults.CutExterior.Layout

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : Layout w)

/-! ### Boxes and tubes -/

/-- The boxes and tubes recur in time. -/
theorem fullSet_add_int {x : ℂ × ℝ} (h : x ∈ L.fullSet) (j : ℤ) :
    ((x.1, x.2 + j) : ℂ × ℝ) ∈ L.fullSet := by
  rcases h with ⟨c, hc, ht⟩ | ⟨k, hk, ho⟩
  · obtain ⟨i, hi⟩ := timeDist_le_iff.1 ht
    exact Or.inl ⟨c, hc, timeDist_le_iff.2 ⟨i + j, by push_cast; rwa [add_sub_add_right_eq_sub]⟩⟩
  · refine Or.inr ⟨(Braid.strandPerm w ^ (-j)) k, (L.zpow_mem_arcSlots_iff _ _).2 hk, ?_⟩
    rw [strandAt_add_int, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]
    exact ho

/-- **Boxes and tubes keep away from the link and lie in the strip that the stretch fixes.** -/
theorem fullSet_facts {x : ℂ × ℝ} (h : x ∈ L.fullSet) :
    (∀ k ∉ L.arcSlots, 1 / 10 ≤ ‖x.1 - strandAt w k x.2‖) ∧
      x.1.re ≤ n - 1 / 2 ∧ -1 ≤ x.1.re ∧ |x.1.im| ≤ 1 := by
  rcases h with ⟨c, hc, ht⟩ | ⟨l, hl, ho⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := L.mem_rect.1 hc
    have hn : (L.first c : ℝ) + L.size c ≤ n := by exact_mod_cast L.first_add_le c
    have h₀ : (0 : ℝ) ≤ L.first c := Nat.cast_nonneg _
    refine ⟨fun k hk => ?_, by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
    rw [strandAt_of_timeDist_le w k (ht.trans (by norm_num))]
    set m := (Braid.strandPerm w ^ round x.2) k
    have hm : m ∉ L.arcSlots := fun h => hk ((L.zpow_mem_arcSlots_iff _ _).1 h)
    have hcases : m.val + 1 ≤ L.first c ∨ L.first c + L.size c ≤ m.val := by
      by_contra hne
      exact hm (L.mem_arcSlots_of_coupon (c := c) (by omega) (by omega))
    have hr := Complex.abs_re_le_norm (x.1 - (m.val : ℂ))
    simp only [sub_re, natCast_re] at hr
    rcases hcases with e | e
    · have : (m.val : ℝ) + 1 ≤ L.first c := by exact_mod_cast e
      linarith [le_abs_self (x.1.re - m.val)]
    · have : (L.first c : ℝ) + L.size c ≤ m.val := by exact_mod_cast e
      linarith [neg_le_abs (x.1.re - m.val)]
  · obtain ⟨h₁, h₂⟩ := mem_square_iff.1 ho
    have hn : ‖x.1 - strandAt w l x.2‖ ≤ 1 / 4 := by
      linarith [Complex.norm_le_abs_re_add_abs_im (x.1 - strandAt w l x.2)]
    refine ⟨fun k hk => ?_, ?_⟩
    · have := one_le_norm_strandAt_sub w (fun e : l = k => hk (e ▸ hl)) x.2
      have := norm_sub_le_norm_sub_add_norm_sub (strandAt w l x.2) x.1 (strandAt w k x.2)
      rw [norm_sub_rev (strandAt w l x.2) x.1] at this
      linarith
    obtain ⟨a₁, a₂⟩ := strandAt_re_mem w l x.2
    have a₃ := abs_le.1 (abs_im_strandAt_le w l x.2)
    obtain ⟨b₁, b₂⟩ := abs_le.1 h₁
    obtain ⟨b₃, b₄⟩ := abs_le.1 h₂
    simp only [sub_re, sub_im] at b₁ b₂ b₃ b₄
    exact ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The boxes and tubes lie inside the disc of the page. -/
theorem fullSet_norm_lt {x : ℂ × ℝ} (h : x ∈ L.fullSet) : ‖x.1 + 9‖ < n + 9 :=
  have h' := (L.fullSet_facts h).2
  norm_add_nine_lt_of_safe h'.1 h'.2.1 h'.2.2

/-- Boxes and tubes lie in the drawn book off the link. -/
theorem fullSet_subset_linkPage : L.fullSet ⊆ L.linkPage := fun _ h =>
  ⟨(L.fullSet_norm_lt h).le, fun k hk => le_trans (by norm_num) ((L.fullSet_facts h).1 k hk)⟩

/-! ### The map -/

/-- The opened and pushed point of the drawn book over a point of the page at a time. -/
def pushedPoint : C(page n × Icc (0 : ℝ) 1, L.linkPage) :=
  ⟨fun x => ⟨L.pushMove (L.opened (turnedPoint w x)),
      L.pushMove_mem_linkPage_iff.2 (L.opened_mem_linkPage (turnedPoint_mem x))⟩,
    (L.pushMove.continuous.comp
      (L.continuousOn_opened.comp_continuous (continuous_turnedPoint w)
        turnedPoint_mem)).subtype_mk _⟩

/-- The pushed point is the push of the opened turned point. -/
theorem coe_pushedPoint (x : page n × Icc (0 : ℝ) 1) :
    (L.pushedPoint x : ℂ × ℝ) = L.pushMove (L.opened (turnedPoint w x)) :=
  rfl

variable {M : Type*} [TopologicalSpace M] (Ω : C(L.linkPage, M))

/-- **The cut book placed in a straightened book.** -/
def cutPlace (hΩ : ∀ a b : L.linkPage, Ω a = Ω b ↔ L.LinkRel a b) :
    C(CutBook w L.rects, M) :=
  ⟨Quotient.lift (fun x => Ω (L.pushedPoint x)) fun a b h => by
      induction h with
      | rel a b h => exact (hΩ _ _).2 (L.linkRel_pushMove_iff.2 (L.linkRel_opened_of_glueOff h))
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih',
    (Ω.continuous.comp L.pushedPoint.continuous).quotient_lift _⟩

variable {hΩ : ∀ a b : L.linkPage, Ω a = Ω b ↔ L.LinkRel a b}

/-- The placed class of a point is the place of its pushed point. -/
theorem cutPlace_cutQuot (x : page n × Icc (0 : ℝ) 1) :
    L.cutPlace Ω hΩ (cutQuot w L.rects x) = Ω (L.pushedPoint x) :=
  rfl

/-- **The cut book is placed injectively.** -/
theorem cutPlace_injective : Function.Injective (L.cutPlace Ω hΩ) := by
  intro p q e
  obtain ⟨x, rfl⟩ := cutQuot_surjective w L.rects p
  obtain ⟨y, rfl⟩ := cutQuot_surjective w L.rects q
  rw [cutPlace_cutQuot, cutPlace_cutQuot, hΩ] at e
  exact (cutQuot_eq_iff w L.rects).2 (L.eqvGen_of_linkRel_opened (L.linkRel_pushMove_iff.1 e))

/-- A point inside the cut book is placed outside the boxes and tubes. -/
theorem cutPlace_notMem_of_inside (x : page n × Icc (0 : ℝ) 1)
    (ht : (x.2 : ℝ) ∈ Ioo (0 : ℝ) 1) (hp : ∀ k : Fin n, 1 / 20 < ‖(x.1 : ℂ) - k.val‖) :
    L.cutPlace Ω hΩ (cutQuot w L.rects x) ∉ Ω '' (Subtype.val ⁻¹' L.fullSet) := by
  rintro ⟨⟨c, hcL⟩, hc : c ∈ L.fullSet, e⟩
  have hnot : L.opened (turnedPoint w x) ∉ L.thinSet := by
    refine L.opened_notMem_thinSet (turnedPoint_mem x) ht fun k _ => ?_
    by_contra hle
    have e' := eq_slot_add_of_near (x := x) (k := k) ((not_lt.1 hle).trans (by norm_num))
    have := hp k
    rw [e', add_sub_cancel_left] at this
    exact hle this
  rw [cutPlace_cutQuot, hΩ, coe_pushedPoint] at e
  rcases e with ⟨e₁, ⟨j, hj⟩ | hout⟩ | ⟨k, k', hk, -, hn, -⟩
  · have hfull := L.fullSet_add_int hc j
    rw [show ((c.1, c.2 + j) : ℂ × ℝ) = L.pushMove (L.opened (turnedPoint w x)) from
      Prod.ext e₁ hj.symm, ← L.pushMove_image] at hfull
    obtain ⟨z, hz, ez⟩ := hfull
    exact hnot (L.pushMove.injective ez ▸ hz)
  · exact (L.fullSet_norm_lt hc).ne hout
  · have := (L.fullSet_facts hc).1 k hk
    rw [hn] at this
    norm_num at this

/-- Every point of the cut book is a limit of points inside. -/
theorem mem_closure_inside (x : page n × Icc (0 : ℝ) 1) : x ∈ closure
    {y : page n × Icc (0 : ℝ) 1 | (y.2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      ∀ k : Fin n, 1 / 20 < ‖(y.1 : ℂ) - k.val‖} := by
  obtain ⟨p, t⟩ := x
  obtain ⟨P, hP, hP₀, hP₁⟩ : ∃ P : Icc (0 : ℝ) 1 → page n, Continuous P ∧
      (∀ s : Icc (0 : ℝ) 1, (s : ℝ) = 0 → P s = p) ∧
      ∀ s : Icc (0 : ℝ) 1, 0 < (s : ℝ) → ∀ k : Fin n, 1 / 20 < ‖(P s : ℂ) - k.val‖ := by
    by_cases hk : ∃ k : Fin n, ‖(p : ℂ) - k.val‖ = 1 / 20
    · obtain ⟨k, hk⟩ := hk
      have hno : ∀ s : Icc (0 : ℝ) 1,
          ‖((1 + (s : ℝ) : ℝ) : ℂ) * ((p : ℂ) - k.val)‖ = (1 + (s : ℝ)) / 20 := fun s => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [s.2.1]), hk]
        ring
      refine ⟨fun s => ⟨k.val + ((1 + (s : ℝ) : ℝ) : ℂ) * ((p : ℂ) - k.val),
        slot_add_mem_page k (by rw [hno]; linarith [s.2.1]) (by rw [hno]; linarith [s.2.2])⟩,
        by fun_prop, fun s hs => Subtype.ext (by simp [hs]), fun s hs j => ?_⟩
      rcases eq_or_ne j k with rfl | hj
      · rw [add_sub_cancel_left, hno]
        linarith
      · have := norm_sub_slot_ge (p := (k.val : ℂ) + ((1 + (s : ℝ) : ℝ) : ℂ) * ((p : ℂ) - k.val))
          (k := k.val) (δ := 1 / 2) (by rw [add_sub_cancel_left, hno]; linarith [s.2.2])
          (j := j.val) fun h => hj (Fin.ext h)
        linarith
    · push Not at hk
      exact ⟨fun _ => p, continuous_const, fun _ _ => rfl,
        fun _ _ k => (p.2.2 k).lt_of_ne' (hk k)⟩
  let s : ℝ → Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
  let G : ℝ → page n × Icc (0 : ℝ) 1 := fun u => (P (s u),
    ⟨(t : ℝ) + (s u : ℝ) * (1 / 2 - t), by
      constructor <;> nlinarith [(s u).2.1, (s u).2.2, t.2.1, t.2.2]⟩)
  have hG : Continuous G := by fun_prop
  have h₀ : G 0 = (p, t) := by
    have hs : (s 0 : ℝ) = 0 := by simp [s]
    exact Prod.ext (hP₀ _ hs) (Subtype.ext (by simp [G, hs]))
  refine mem_closure_of_tendsto (f := G) (b := 𝓝[>] (0 : ℝ))
    (h₀ ▸ (hG.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
  have hs : (s u : ℝ) = u := by simp [s, Set.projIcc_of_mem _ (Ioo_subset_Icc_self hu)]
  refine ⟨?_, hP₁ _ (by rw [hs]; exact hu.1)⟩
  simp only [G, hs, mem_Ioo]
  constructor <;> nlinarith [hu.1, hu.2, t.2.1, t.2.2]

/-- **The cut book covers the outside of the boxes and tubes.** -/
theorem range_cutPlace [T2Space M] (hsurj : Function.Surjective Ω) :
    range (L.cutPlace Ω hΩ) = (interior (Ω '' (Subtype.val ⁻¹' L.fullSet)))ᶜ := by
  rw [← closure_compl]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := cutQuot_surjective w L.rects q
    exact map_mem_closure (f := fun y => L.cutPlace Ω hΩ (cutQuot w L.rects y))
      (by fun_prop) (mem_closure_inside x) fun y hy => L.cutPlace_notMem_of_inside Ω y hy.1 hy.2
  · refine closure_minimal (fun q hq => ?_) (isCompact_range (L.cutPlace Ω hΩ).continuous).isClosed
    obtain ⟨a, rfl⟩ := hsurj q
    set a' := L.pushMove.symm a
    have e : L.pushMove a' = a := L.pushMove.apply_symm_apply _
    have ha : a' ∈ L.linkPage := L.pushMove_mem_linkPage_iff.1 (e ▸ a.2)
    have ha' : a' ∉ L.thinSet := fun h => hq ⟨a, by
      show (a : ℂ × ℝ) ∈ L.fullSet
      rw [← L.pushMove_image, ← e]
      exact mem_image_of_mem _ h, rfl⟩
    obtain ⟨y, hy, h₁, hj⟩ := L.exists_samePoint_opened ha ha'
    obtain ⟨x, rfl⟩ := exists_turnedPoint_eq hy
    refine ⟨cutQuot w L.rects x, ?_⟩
    rw [cutPlace_cutQuot, hΩ, coe_pushedPoint, ← e, L.linkRel_pushMove_iff]
    exact Or.inl ⟨h₁, Or.inl hj⟩

end FieldTheoryResults.CutExterior.Layout

end
