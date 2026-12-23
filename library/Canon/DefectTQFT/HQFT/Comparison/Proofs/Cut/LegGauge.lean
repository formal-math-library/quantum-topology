/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PageDegrees
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BindingClasses
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Gauge
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossInverse

/-!
# The labels of the slots in a cut book

The holes of a cut book are the chains of slots that the monodromy runs through outside the cut.
When the meridians at the start are those of a row and this row is the word applied to a second
one that agrees with it out of the cut, a gauge at the holes gives the legs at the start the first
row and those at the end, read through the monodromy, the second.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.HolesInCut`: the holes of the cut slots lie in the cut.
* `DefectTQFT.SurgeryHQFT.OpenBook.IsChainMap`: functions on the slots that follow the chains.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.eq_of_cutQuot_slot_eq`: the classes of the points at the holes.
* `DefectTQFT.SurgeryHQFT.OpenBook.exists_legGauge`: the gauge.
-/

open Complex (I)
open Set Braid

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {R : Set (page n)} {C : Set (Fin n)}

variable (R C) in
/-- The holes of the slots `C` lie in the cut. -/
def HolesInCut : Prop :=
  ∀ j ∈ C, ∀ p : page n, ‖(p : ℂ) - j.val‖ = 1 / 20 → p ∈ R

variable (w C) in
/-- A function of the slots that is constant along the steps of the strands out of `C`. -/
def IsChainMap {α : Type*} (F : Fin n → α) : Prop :=
  ∀ k, strandPerm w k ∉ C → F (strandPerm w k) = F k

/-- The monodromy at a hole. -/
theorem coe_pageMonodromy_slot {p : page n} {k : Fin n} {o : ℂ} (hp : (p : ℂ) = k.val + o)
    (ho : ‖o‖ ≤ 1 / 10) : (pageMonodromy w p : ℂ) = (strandPerm w k).val + o := by
  show turn w w.length (p : ℂ) = _
  rw [hp, turn_length_near w k ho]

/-- The runs from a hole keep what follows the chains. -/
theorem eq_of_reach_slot (hC : HolesInCut R C) {α : Type*} {F : Fin n → α} (hF : IsChainMap w C F)
    {p q : page n} {a b : Fin n} {o o' : ℂ} (ho : ‖o‖ = 1 / 20) (ho' : ‖o'‖ = 1 / 20)
    (hp : (p : ℂ) = a.val + o) (hq : (q : ℂ) = b.val + o') (h : Reach w R p q) :
    F a = F b ∧ o = o' := by
  obtain ⟨j, rfl, hj⟩ := h
  have key : ∀ i ≤ j, ∃ c, (((pageMonodromy w)^[i] p : page n) : ℂ) = c.val + o ∧ F c = F a := by
    intro i hi
    induction i with
    | zero => exact ⟨a, hp, rfl⟩
    | succ i ih =>
      obtain ⟨c, hc, hFc⟩ := ih (by omega)
      have e : (((pageMonodromy w)^[i + 1] p : page n) : ℂ) = (strandPerm w c).val + o := by
        rw [Function.iterate_succ_apply']
        exact coe_pageMonodromy_slot hc (by rw [ho]; norm_num)
      refine ⟨_, e, (hF c fun hmem => hj i (by omega) (hC _ hmem _ ?_)).trans hFc⟩
      rw [e, add_sub_cancel_left, ho]
  obtain ⟨c, hc, hFc⟩ := key j le_rfl
  obtain ⟨rfl, e⟩ := slot_add_inj ho ho' (hc.symm.trans hq)
  exact ⟨hFc.symm, e⟩

/-- **Points at holes that are one in the cut book** lie on one chain, at one place. -/
theorem eq_of_cutQuot_slot_eq (hC : HolesInCut R C) {α : Type*} {F : Fin n → α}
    (hF : IsChainMap w C F) {p q : page n} {a b : Fin n} {o o' : ℂ} (ho : ‖o‖ = 1 / 20)
    (ho' : ‖o'‖ = 1 / 20) (hp : (p : ℂ) = a.val + o) (hq : (q : ℂ) = b.val + o')
    {t t' : Icc (0 : ℝ) 1} (h : cutQuot w R (p, t) = cutQuot w R (q, t')) :
    F a = F b ∧ o = o' := by
  have hin : ∀ {x : page n} {c : Fin n} {v : ℂ}, ‖v‖ = 1 / 20 → (x : ℂ) = c.val + v →
      x ∉ innerPage n := fun {x c v} hv hx hmem => slot_add_notMem_pageInterior c hv (hx ▸ hmem)
  have one : ∀ {x y : page n} {c c' : Fin n} {v v' : ℂ}, ‖v‖ = 1 / 20 → ‖v'‖ = 1 / 20 →
      (x : ℂ) = c.val + v → (y : ℂ) = c'.val + v' → pageMonodromy w x = y → y ∉ R →
      F c = F c' ∧ v = v' := fun {x y c c' v v'} hv hv' hx hy e hR =>
    eq_of_reach_slot hC hF hv hv' hx hy ⟨1, e, fun i hi => by
      obtain rfl : i = 0 := by omega
      rwa [zero_add, Function.iterate_one, e]⟩
  rcases (eqvGen_glueOff_iff w R).1 ((cutQuot_eq_iff w R).1 h) with e | ⟨-, -, e, hR⟩ |
    ⟨-, -, e, hR⟩ | ⟨-, -, r | r⟩
  · obtain ⟨rfl, e⟩ := slot_add_inj ho ho' (hp.symm.trans
      ((congrArg (fun z : page n × Icc (0 : ℝ) 1 => (z.1 : ℂ)) e).trans hq))
    exact ⟨rfl, e⟩
  · exact one ho ho' hp hq e hR
  · exact (one ho' ho hq hp e hR).imp Eq.symm Eq.symm
  · exact eq_of_reach_slot hC hF ho ho' hp hq r
  · exact (eq_of_reach_slot hC hF ho' ho hq hp r).imp Eq.symm Eq.symm

variable {G : Type w'} [Group G]

/-- The row of a word determines the row at its bottom. -/
theorem wordRow_injective {ι : Type} (d : ι → G) : ∀ w : List (Fin (n - 1) × Bool),
    Function.Injective (wordRow d w)
  | [] => fun _ _ h => h
  | a :: w => fun r r' h => wordRow_injective d w (by
      have := congrArg (crossRow d a.1.val (!a.2)) h
      simpa only [wordRow, BookPage.crossRow_crossRow_not] using this)

variable (ρ : PathDegree (CutBook w R) G)

/-- The circle of a hole at the end is that of the slot before it at the start. -/
theorem circle_back (k : Fin n) :
    (ρ.comap (pageBack w R)).deg (arcLeft (strandPerm w k)) *
        (ρ.comap (pageBack w R)).deg (arcRight (strandPerm w k)) =
      (ρ.comap (pageFront w R)).deg (arcLeft k) * (ρ.comap (pageFront w R)).deg (arcRight k) := by
  rw [← deg_arcLeft_comap, ← deg_arcRight_comap, (deg_arc_back ρ k).1, (deg_arc_back ρ k).2]

/-- The base point is inside the page. -/
theorem neg_I_mem_innerPage (k : Fin n) : (⟨-I, neg_I_mem_page k⟩ : page n) ∈ innerPage n := by
  refine ⟨?_, fun j => lt_of_lt_of_le (by simp; norm_num) (Complex.abs_im_le_norm _)⟩
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos k
  exact norm_add_nine_lt_of_safe (by simp; linarith) (by simp) (by simp)

/-- **A gauge gives the legs the two rows**, one on the rim and inside the page. -/
theorem exists_legGauge (hR : InBand R C) (hC : HolesInCut R C) {T B D : Fin n → G}
    (hmer : ∀ a, (ρ.comap (pageFront w R)).deg (slotPath a (1 / 4) (by norm_num) le_rfl) =
      T a * D a * (T a)⁻¹)
    (hrow : wordRow (fun j => D ((strandPerm w).symm j)) w (List.ofFn fun j => (B j, j)) =
      List.ofFn fun k => (T k, strandPerm w k))
    (hpass : ∀ j ∉ C, B j = T j) :
    ∃ l : CutBook w R → G,
      (∀ k, ((ρ.gauge l).comap (pageFront w R)).deg (leg k) = T k) ∧
      (∀ k, ((ρ.gauge l).comap (pageBack w R)).deg (leg k) = B k) ∧
      (∀ k, ((ρ.gauge l).comap (pageFront w R)).deg (arcLeft k) *
        ((ρ.gauge l).comap (pageFront w R)).deg (arcRight k) = D k) ∧
      l (pageFront w R (basePt n)) = 1 ∧
      ∀ v : punctured n, (v : ℂ) ∈ page n → ‖(v : ℂ) + 9‖ = n + 9 →
        l (pageFront w R v) = 1 := by
  classical
  set η := ρ.comap (pageFront w R)
  set η' := ρ.comap (pageBack w R)
  set σ := strandPerm w
  let z : Fin n → G := fun a => (η.deg (leg a))⁻¹ * T a
  have hz : ∀ a, z a * D a * (z a)⁻¹ = η.deg (arcLeft a) * η.deg (arcRight a) := fun a => by
    calc z a * D a * (z a)⁻¹ = (η.deg (leg a))⁻¹ * (T a * D a * (T a)⁻¹) * η.deg (leg a) := by
          simp only [z]; group
      _ = _ := by rw [← hmer, deg_slotPath]; group
  -- the row at the end
  have hback : ∀ j, η'.deg (leg j) * z (σ.symm j) = B j := by
    have h₁ := wordRow_legRow η' (fun j => η'.deg (arcLeft j) * η'.deg (arcRight j)) id w
      fun _ => rfl
    have h₂ := wordRow_map (fun j => D (σ.symm j))
      (fun j => η'.deg (arcLeft j) * η'.deg (arcRight j)) (fun j => z (σ.symm j)) id (fun c => by
        show _ * D (σ.symm c) * _ = _
        rw [hz]
        conv_rhs => rw [← σ.apply_symm_apply c]
        exact (circle_back ρ _).symm) w (legRow η' id)
    rw [h₁, legRow, legRow, List.map_ofFn, List.map_ofFn] at h₂
    have h₃ : List.ofFn (fun j => (η'.deg (leg j) * z (σ.symm j), j)) =
        List.ofFn fun j => (B j, j) := by
      refine wordRow_injective _ w (Eq.trans ?_ hrow.symm)
      refine h₂.trans (congrArg List.ofFn (funext fun k => Prod.ext ?_ rfl))
      show (η'.comap (monodromyMap w)).deg (leg k) * z (σ.symm (σ k)) = T k
      rw [σ.symm_apply_apply, deg_leg_back ρ hR k]
      exact mul_inv_cancel_left _ _
    exact fun j => congrArg Prod.fst (congrFun (List.ofFn_injective h₃) j)
  have hchain : IsChainMap w C z := fun k hk => by
    have e := hback (σ k)
    rw [σ.symm_apply_apply, hpass _ hk, deg_leg_back_of_notMem ρ hR hk] at e
    show (η.deg (leg (σ k)))⁻¹ * T (σ k) = z k
    rw [← e]
    exact inv_mul_cancel_left _ _
  let hole : Fin n → CutBook w R := fun a =>
    cutQuot w R (Presentation.holePoint a, ⟨0, le_rfl, zero_le_one⟩)
  have hnorm : ‖((-1 / 20 : ℝ) : ℂ) * I‖ = 1 / 20 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I]; norm_num
  let l : CutBook w R → G := Function.extend hole z 1
  have hl : ∀ a, l (hole a) = z a := fun a =>
    Function.FactorsThrough.extend_apply (fun a b e =>
      (eq_of_cutQuot_slot_eq hC hchain hnorm hnorm (p := Presentation.holePoint a)
        (q := Presentation.holePoint b) rfl rfl e).1) 1 a
  have hoff : ∀ (v : punctured n) (hv : (v : ℂ) ∈ page n),
      (‖(v : ℂ) + 9‖ = n + 9 ∨ (⟨v, hv⟩ : page n) ∈ innerPage n) →
      l (pageFront w R v) = 1 := fun v hv hcase => by
    refine Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => ?_
    rw [pageFront_of_mem hv] at ha
    have hne : (Presentation.holePoint a : page n) ≠ ⟨v, hv⟩ := fun e => by
      rcases hcase with h | h
      · exact norm_slot_add_ne a hnorm (by
          have e' : (a.val : ℂ) + ((-1 / 20 : ℝ) : ℂ) * I = (v : ℂ) := congrArg Subtype.val e
          rw [e']
          exact h)
      · exact Presentation.holePoint_notMem a (e ▸ h)
    rcases (eqvGen_glueOff_iff w R).1 ((cutQuot_eq_iff w R).1 ha) with
      e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, hout, r⟩
    · exact hne (Prod.mk.inj e).1
    · exact absurd e zero_ne_one
    · exact absurd e zero_ne_one
    rcases hcase with h | h
    · rcases r with ⟨i, e, -⟩ | ⟨i, e, -⟩
      · exact hne ((pageMonodromy_injective w).iterate i
          (e.trans (Function.iterate_fixed (pageMonodromy_rim w h) i).symm))
      · exact hne (e.symm.trans (Function.iterate_fixed (pageMonodromy_rim w h) i))
    · exact hout h
  have hbase : ∀ (k : Fin n), l (pageFront w R (basePt n)) = 1 := fun k =>
    hoff _ (neg_I_mem_page k) (Or.inr (neg_I_mem_innerPage k))
  have hfront : ∀ a, l (pageFront w R (overSlot a (-1 / 20) (by norm_num))) = z a := fun a => by
    rw [pageFront_of_mem (p := overSlot a (-1 / 20) (by norm_num)) (Presentation.holePoint a).2]
    exact hl a
  refine ⟨l, fun k => ?_, fun k => ?_, fun k => ?_, ?_, fun v hv h => hoff v hv (Or.inl h)⟩
  · rw [PathDegree.comap_deg, PathDegree.gauge_deg, hbase k, hfront, inv_one, one_mul]
    exact mul_inv_cancel_left (η.deg (leg k)) (T k)
  · have hb : pageBack w R (basePt n) = pageFront w R (basePt n) :=
      pageBack_eq_pageFront (p := basePt n) (neg_I_mem_page k)
        (notMem_of_im_le hR (by simp [basePt]; norm_num))
    have he : pageBack w R (overSlot k (-1 / 20) (by norm_num)) =
        hole (σ.symm k) := by
      have e : overSlot k (-1 / 20) (by norm_num) =
          monodromyMap w (overSlot (σ.symm k) (-1 / 20) (by norm_num)) := Subtype.ext (by
        rw [monodromyMap_near w (σ.symm k) (coe_overSlot _ _ _) (by rw [hnorm]; norm_num),
          σ.apply_symm_apply, coe_overSlot])
      rw [e, pageBack_monodromyMap (Presentation.holePoint _).2]
      exact cutQuot_collapse (Presentation.holePoint_notMem _) _ _
    rw [PathDegree.comap_deg, PathDegree.gauge_deg, (congrArg l hb).trans (hbase k),
      (congrArg l he).trans (hl _), inv_one, one_mul]
    exact hback k
  · simp only [PathDegree.comap_deg, PathDegree.gauge_deg, hfront]
    have := hz k
    simp only [η, PathDegree.comap_deg] at this
    rw [show D k = (z k)⁻¹ * (z k * D k * (z k)⁻¹) * z k by group, this]
    group
  · rcases Nat.eq_zero_or_pos n with h | h
    · exact Function.extend_apply' _ _ _ fun ⟨a, _⟩ => (Fin.pos a).ne' h
    · exact hbase ⟨0, h⟩

end DefectTQFT.SurgeryHQFT.OpenBook

end
