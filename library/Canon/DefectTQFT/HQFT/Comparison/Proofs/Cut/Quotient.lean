/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BindingClasses
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.BookMap
import Canon.Lemmas.Topology.CompactQuotient

/-!
# The open book with the gluing left out on a part of the page

The page times the interval glued by the monodromy outside a set `R` of the page, with the
intervals of the boundary collapsed.  Inside, a class has two points at most; on the boundary it is
a run of the monodromy that does not enter `R`.  For an open `R` the quotient is compact and
Hausdorff; for the empty set it is the open book.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.GlueOff`: the gluing outside a set.
* `DefectTQFT.SurgeryHQFT.OpenBook.Reach`: the runs of the monodromy that avoid the set.
* `DefectTQFT.SurgeryHQFT.OpenBook.CutBook`, `cutQuot`: the quotient and its map.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.eqvGen_glueOff_iff`: the classes.
* `DefectTQFT.SurgeryHQFT.OpenBook.t2Space_cutBook`: the quotient is Hausdorff.
* `DefectTQFT.SurgeryHQFT.OpenBook.eqvGen_glueOff_empty`: without a cut it is the open book.
-/

open Set Function Topology Braid

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (R : Set (page n))

/-- The gluing of the open book outside `R`: a point at the time `1` is its image under the
monodromy at the time `0` unless this lies in `R`, and the interval over a point of the boundary is
one point. -/
def GlueOff (x y : page n × Icc (0 : ℝ) 1) : Prop :=
  ((x.2 : ℝ) = 1 ∧ (y.2 : ℝ) = 0 ∧ pageMonodromy w x.1 = y.1 ∧ y.1 ∉ R) ∨
    (x.1 = y.1 ∧ x.1 ∉ innerPage n)

/-- The monodromy runs from `p` to `q` outside `R`. -/
def Reach (p q : page n) : Prop :=
  ∃ j : ℕ, (pageMonodromy w)^[j] p = q ∧ ∀ i < j, (pageMonodromy w)^[i + 1] p ∉ R

/-- The monodromy of the page is continuous. -/
theorem continuous_pageMonodromy : Continuous (pageMonodromy w) :=
  ((continuous_turn w).comp
    (continuous_subtype_val.prodMk (continuous_const (y := (w.length : ℝ))))).subtype_mk _

/-- The runs keep the boundary. -/
theorem iterate_notMem_innerPage {p : page n} (hp : p ∉ innerPage n) :
    ∀ j, (pageMonodromy w)^[j] p ∉ innerPage n
  | 0 => hp
  | j + 1 => by
    rw [iterate_succ_apply']
    exact fun h => iterate_notMem_innerPage hp j ((monodromy_mem_pageInterior_iff w).1 h)

variable {w R}

/-- A run goes on by a run. -/
theorem Reach.trans {p q r : page n} (h : Reach w R p q) (h' : Reach w R q r) :
    Reach w R p r := by
  obtain ⟨j, rfl, hj⟩ := h
  obtain ⟨l, rfl, hl⟩ := h'
  refine ⟨l + j, iterate_add_apply _ l j p, fun i hi => ?_⟩
  rcases lt_or_ge i j with hij | hij
  · exact hj i hij
  · have := hl (i - j) (by omega)
    rwa [← iterate_add_apply, show i - j + 1 + j = i + 1 by omega] at this

/-- Two runs from one point are comparable. -/
theorem Reach.total_left {p q r : page n} (h : Reach w R p q) (h' : Reach w R p r) :
    Reach w R q r ∨ Reach w R r q := by
  obtain ⟨j, rfl, hj⟩ := h
  obtain ⟨l, rfl, hl⟩ := h'
  rcases le_total j l with hjl | hjl
  · refine Or.inl ⟨l - j, by rw [← iterate_add_apply, Nat.sub_add_cancel hjl], fun i hi => ?_⟩
    rw [← iterate_add_apply, show i + 1 + j = i + j + 1 by omega]
    exact hl _ (by omega)
  · refine Or.inr ⟨j - l, by rw [← iterate_add_apply, Nat.sub_add_cancel hjl], fun i hi => ?_⟩
    rw [← iterate_add_apply, show i + 1 + l = i + l + 1 by omega]
    exact hj _ (by omega)

/-- Two runs to one point are comparable. -/
theorem Reach.total_right {p q r : page n} (h : Reach w R p r) (h' : Reach w R q r) :
    Reach w R p q ∨ Reach w R q p := by
  obtain ⟨j, rfl, hj⟩ := h
  obtain ⟨l, e, hl⟩ := h'
  rcases le_total j l with hjl | hjl
  · refine Or.inr ⟨l - j, (pageMonodromy_injective w).iterate j ?_, fun i hi => hl i (by omega)⟩
    rw [← iterate_add_apply, Nat.add_sub_cancel' hjl, e]
  · refine Or.inl ⟨j - l, (pageMonodromy_injective w).iterate l ?_, fun i hi => hj i (by omega)⟩
    rw [← iterate_add_apply, Nat.add_sub_cancel' hjl, e]

variable (w R)

/-- One step of the gluing of the ends. -/
private def Step (x y : page n × Icc (0 : ℝ) 1) : Prop :=
  (x.2 : ℝ) = 1 ∧ (y.2 : ℝ) = 0 ∧ pageMonodromy w x.1 = y.1 ∧ y.1 ∉ R

/-- **The classes of the gluing outside `R`**: points, pairs glued at the ends, and on the boundary
the runs outside `R`. -/
theorem eqvGen_glueOff_iff {x y : page n × Icc (0 : ℝ) 1} :
    Relation.EqvGen (GlueOff w R) x y ↔
      x = y ∨
      ((x.2 : ℝ) = 1 ∧ (y.2 : ℝ) = 0 ∧ pageMonodromy w x.1 = y.1 ∧ y.1 ∉ R) ∨
      ((y.2 : ℝ) = 1 ∧ (x.2 : ℝ) = 0 ∧ pageMonodromy w y.1 = x.1 ∧ x.1 ∉ R) ∨
      (x.1 ∉ innerPage n ∧ y.1 ∉ innerPage n ∧ (Reach w R x.1 y.1 ∨ Reach w R y.1 x.1)) := by
  have one : ∀ {a b : page n × Icc (0 : ℝ) 1}, Step w R a b →
      (a.1 ∈ innerPage n ↔ b.1 ∈ innerPage n) ∧ Reach w R a.1 b.1 := fun {a b} h =>
    ⟨h.2.2.1 ▸ (monodromy_mem_pageInterior_iff w).symm,
      1, h.2.2.1, fun i hi => by
        obtain rfl : i = 0 := by omega
        rw [zero_add, iterate_one, h.2.2.1]
        exact h.2.2.2⟩
  -- on the boundary the runs alone count
  have bound : ∀ {a b : page n × Icc (0 : ℝ) 1},
      (a = b ∨ Step w R a b ∨ Step w R b a ∨
        (a.1 ∉ innerPage n ∧ b.1 ∉ innerPage n ∧ (Reach w R a.1 b.1 ∨ Reach w R b.1 a.1))) →
      (a.1 ∈ innerPage n ↔ b.1 ∈ innerPage n) ∧ (Reach w R a.1 b.1 ∨ Reach w R b.1 a.1) := by
    rintro a b (rfl | h | h | ⟨ha, hb, h⟩)
    · exact ⟨Iff.rfl, Or.inl ⟨0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩
    · exact ⟨(one h).1, Or.inl (one h).2⟩
    · exact ⟨(one h).1.symm, Or.inr (one h).2⟩
    · exact ⟨iff_of_false ha hb, h⟩
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with h | ⟨h, h'⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr ⟨h', h ▸ h', Or.inl
          ⟨0, h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩))
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | h | h | ⟨ha, hb, h⟩
      exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inl h),
        Or.inr (Or.inr (Or.inr ⟨hb, ha, h.symm⟩))]
    | trans a b c _ _ ih ih' =>
      obtain ⟨hab, r₁⟩ := bound ih
      obtain ⟨hbc, r₂⟩ := bound ih'
      by_cases ha : a.1 ∈ innerPage n
      · have hb := hab.1 ha
        rcases ih with rfl | h | h | h
        · exact ih'
        · rcases ih' with rfl | h' | h' | h'
          · exact Or.inr (Or.inl h)
          · exact absurd (h.2.1.symm.trans h'.1) zero_ne_one
          · exact Or.inl (Prod.ext (pageMonodromy_injective w (h.2.2.1.trans h'.2.2.1.symm))
              (Subtype.ext (h.1.trans h'.1.symm)))
          · exact absurd hb h'.1
        · rcases ih' with rfl | h' | h' | h'
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl (Prod.ext (h.2.2.1.symm.trans h'.2.2.1)
              (Subtype.ext (h.2.1.trans h'.2.1.symm)))
          · exact absurd (h'.2.1.symm.trans h.1) zero_ne_one
          · exact absurd hb h'.1
        · exact absurd ha h.1
      · refine Or.inr (Or.inr (Or.inr ⟨ha, fun hc => ha (hab.2 (hbc.2 hc)), ?_⟩))
        rcases r₁ with r₁ | r₁ <;> rcases r₂ with r₂ | r₂
        · exact Or.inl (r₁.trans r₂)
        · exact r₁.total_right r₂
        · exact r₁.total_left r₂
        · exact Or.inr (r₂.trans r₁)
  · have run : ∀ (j : ℕ) (p : page n) (s t : Icc (0 : ℝ) 1), p ∉ innerPage n →
        (∀ i < j, (pageMonodromy w)^[i + 1] p ∉ R) →
        Relation.EqvGen (GlueOff w R) (p, s) ((pageMonodromy w)^[j] p, t) := by
      intro j
      induction j with
      | zero => exact fun p s t hp _ => .rel _ _ (Or.inr ⟨rfl, hp⟩)
      | succ j ih =>
        intro p s t hp hR
        have hq := iterate_notMem_innerPage w hp j
        refine (ih p s 1 hp fun i hi => hR i (by omega)).trans _ _ _ ?_
        refine .trans _ ((pageMonodromy w)^[j + 1] p, (0 : Icc (0 : ℝ) 1)) _
          (.rel _ _ (Or.inl ⟨rfl, rfl, (iterate_succ_apply' _ _ _).symm, hR j (by omega)⟩))
          (.rel _ _ (Or.inr ⟨rfl, iterate_notMem_innerPage w hp (j + 1)⟩))
    rintro (rfl | h | h | ⟨ha, hb, ⟨j, e, h⟩ | ⟨j, e, h⟩⟩)
    · exact .refl _
    · exact .rel _ _ (Or.inl h)
    · exact .symm _ _ (.rel _ _ (Or.inl h))
    · have := run j x.1 x.2 y.2 ha h
      rwa [e] at this
    · have := run j y.1 y.2 x.2 hb h
      rw [e] at this
      exact .symm _ _ this

/-- The monodromy has finite order on the boundary. -/
theorem iterate_orderOf_of_notMem {p : page n} (hp : p ∉ innerPage n) :
    (pageMonodromy w)^[orderOf (strandPerm w)] p = p := by
  by_cases hk : ∃ k : Fin n, ‖(p : ℂ) - k.val‖ ≤ 1 / 20
  · obtain ⟨k, hk⟩ := hk
    have key : ∀ j, (((pageMonodromy w)^[j] p : page n) : ℂ) =
        ((strandPerm w ^ j) k).val + ((p : ℂ) - k.val) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply]
        show monodromy w _ = _
        rw [ih, monodromy, turn_length_near w _ (hk.trans (by norm_num))]
    refine Subtype.ext ?_
    rw [key, pow_orderOf_eq_one, Equiv.Perm.one_apply, add_sub_cancel]
  · push Not at hk
    have hfix : pageMonodromy w p = p := Subtype.ext (turn_of_notMem_box w _ fun h =>
      hp ⟨norm_add_nine_lt_of_safe h.2.1.le h.1.le h.2.2.le, hk⟩)
    exact iterate_fixed hfix _

/-- A run on the boundary is shorter than the order of the permutation. -/
theorem reach_iff {p q : page n} (hp : p ∉ innerPage n) :
    Reach w R p q ↔ ∃ j ∈ Finset.range (orderOf (strandPerm w)),
      (pageMonodromy w)^[j] p = q ∧ ∀ i < j, (pageMonodromy w)^[i + 1] p ∉ R := by
  constructor
  · rintro ⟨j, e, h⟩
    set N := orderOf (strandPerm w)
    have hN : 0 < N := orderOf_pos _
    refine ⟨j % N, Finset.mem_range.2 (Nat.mod_lt _ hN), ?_, fun i hi => h i (hi.trans_le ?_)⟩
    · rw [← e]
      conv_rhs => rw [← Nat.mod_add_div j N, iterate_add_apply, iterate_mul,
        iterate_fixed (iterate_orderOf_of_notMem w hp)]
    · exact Nat.mod_le _ _
  · rintro ⟨j, -, h⟩
    exact ⟨j, h⟩

variable {R}

/-- **The classes of the gluing outside an open set are a closed relation.** -/
theorem isClosed_eqvGen_glueOff (hR : IsOpen R) :
    IsClosed {z : (page n × Icc (0 : ℝ) 1) × (page n × Icc (0 : ℝ) 1) |
      Relation.EqvGen (GlueOff w R) z.1 z.2} := by
  have hμ := continuous_pageMonodromy w
  have hin : IsClosed {p : page n | p ∉ innerPage n} :=
    ((isOpen_pageInterior n).preimage continuous_subtype_val).isClosed_compl
  let E : Set ((page n × Icc (0 : ℝ) 1) × (page n × Icc (0 : ℝ) 1)) :=
    {z | (z.1.2 : ℝ) = 1 ∧ (z.2.2 : ℝ) = 0 ∧ pageMonodromy w z.1.1 = z.2.1 ∧ z.2.1 ∉ R}
  let F : Set (page n × page n) :=
    ⋃ j ∈ (Finset.range (orderOf (strandPerm w)) : Set ℕ),
      {p | p.1 ∉ innerPage n ∧ p.2 ∉ innerPage n ∧ (pageMonodromy w)^[j] p.1 = p.2 ∧
        ∀ i < j, (pageMonodromy w)^[i + 1] p.1 ∉ R}
  have hE : IsClosed E :=
    (isClosed_eq (by fun_prop) continuous_const).inter ((isClosed_eq (by fun_prop)
      continuous_const).inter ((isClosed_eq (hμ.comp (by fun_prop)) (by fun_prop)).inter
        (hR.isClosed_compl.preimage (by fun_prop))))
  have hF : IsClosed F := by
    refine (Finset.finite_toSet _).isClosed_biUnion fun j _ => ?_
    refine (hin.preimage continuous_fst).inter ((hin.preimage continuous_snd).inter
      ((isClosed_eq ((hμ.iterate j).comp continuous_fst) continuous_snd).inter ?_))
    have e : {p : page n × page n | ∀ i < j, (pageMonodromy w)^[i + 1] p.1 ∉ R} =
        ⋂ i ∈ Iio j, {p : page n × page n | (pageMonodromy w)^[i + 1] p.1 ∉ R} := by
      ext p
      simp
    show IsClosed {p : page n × page n | ∀ i < j, (pageMonodromy w)^[i + 1] p.1 ∉ R}
    rw [e]
    exact isClosed_biInter fun i _ =>
      hR.isClosed_compl.preimage ((hμ.iterate (i + 1)).comp continuous_fst)
  have key : {z : (page n × Icc (0 : ℝ) 1) × (page n × Icc (0 : ℝ) 1) |
      Relation.EqvGen (GlueOff w R) z.1 z.2} =
      diagonal _ ∪ (E ∪ (Prod.swap ⁻¹' E ∪
        (fun z : (page n × Icc (0 : ℝ) 1) × (page n × Icc (0 : ℝ) 1) => (z.1.1, z.2.1)) ⁻¹'
          (F ∪ Prod.swap ⁻¹' F))) := by
    ext ⟨a, b⟩
    simp only [mem_ofPred_eq, eqvGen_glueOff_iff, mem_union, mem_diagonal_iff, mem_preimage,
      Prod.swap_prod_mk, E, F, mem_iUnion, Finset.mem_coe, exists_prop]
    refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_))
    constructor
    · rintro ⟨ha, hb, h | h⟩
      · obtain ⟨j, hj, h⟩ := (reach_iff w R ha).1 h
        exact Or.inl ⟨j, hj, ha, hb, h⟩
      · obtain ⟨j, hj, h⟩ := (reach_iff w R hb).1 h
        exact Or.inr ⟨j, hj, hb, ha, h⟩
    · rintro (⟨j, -, ha, hb, h⟩ | ⟨j, -, hb, ha, h⟩)
      · exact ⟨ha, hb, Or.inl ⟨j, h⟩⟩
      · exact ⟨ha, hb, Or.inr ⟨j, h⟩⟩
  rw [key]
  exact isClosed_diagonal.union (hE.union ((hE.preimage continuous_swap).union
    ((hF.union (hF.preimage continuous_swap)).preimage (by fun_prop))))

variable (R)

/-- The page times the interval glued outside `R`. -/
abbrev CutBook : Type :=
  Quotient (Relation.EqvGen.setoid (GlueOff w R))

/-- The map of the page times the interval onto the book glued outside `R`. -/
def cutQuot : C(page n × Icc (0 : ℝ) 1, CutBook w R) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- The fibres of the quotient map. -/
theorem cutQuot_eq_iff {x y : page n × Icc (0 : ℝ) 1} :
    cutQuot w R x = cutQuot w R y ↔ Relation.EqvGen (GlueOff w R) x y :=
  Quotient.eq''

/-- The quotient map is onto. -/
theorem cutQuot_surjective : Surjective (cutQuot w R) :=
  Quotient.mk_surjective

variable {R}

/-- **The book glued outside an open set is Hausdorff.** -/
theorem t2Space_cutBook (hR : IsOpen R) : T2Space (CutBook w R) :=
  (isQuotientMap_quotient_mk' (s := Relation.EqvGen.setoid (GlueOff w R))).t2Space_of_isClosed_ker
    (by
      convert isClosed_eqvGen_glueOff w hR using 1
      ext z
      exact Quotient.eq'')

/-- A book with more left out has finer classes. -/
theorem eqvGen_glueOff_mono {R' : Set (page n)} (h : R' ⊆ R) {x y : page n × Icc (0 : ℝ) 1}
    (e : Relation.EqvGen (GlueOff w R) x y) : Relation.EqvGen (GlueOff w R') x y :=
  Relation.EqvGen.mono (r := GlueOff w R) (p := GlueOff w R')
    (fun _ _ e => e.imp_left fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, fun hm => h₄ (h hm)⟩) _ _ e

/-- **Without a cut it is the open book.** -/
theorem eqvGen_glueOff_empty {x y : page n × Icc (0 : ℝ) 1} :
    Relation.EqvGen (GlueOff w ∅) x y ↔ Relation.EqvGen (Glue w) x y := by
  have e : GlueOff w ∅ = Glue w := funext fun a => funext fun b => propext <| by
    simp only [GlueOff, Glue, innerPage, mem_empty_iff_false, not_false_eq_true, and_true,
      Subtype.ext_iff]
    exact or_congr (and_congr Iff.rfl (and_congr Iff.rfl eq_comm)) Iff.rfl
  rw [e]

end DefectTQFT.SurgeryHQFT.OpenBook

end
