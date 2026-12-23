/-
Lemmas only: two disjoint closed sets of generators of odd size give two classes of the
associated graded complex.
-/
import Canon.Lemmas.FloerAnalysis.Grid.LevelShift

/-!
# Two classes at one level

In a filtered complex over the field with two elements let `A` be a set of generators of level `a`
that the differential joins to no other generator of that level.  Its span, with the part of the
differential inside it, is a complex, which has homology when the size of `A` is odd.  So if the
homology of the piece of level `a` has at most one class that is not zero, no two disjoint sets of
this kind have odd size.

## Main results

* `FloerAnalysis.Grid.exists_cycle_of_odd_card`
* `FloerAnalysis.Grid.not_disjoint_of_odd_card`
-/

open GridConcordance Module

namespace FloerAnalysis.Grid

variable (C : GridConcordance.FilteredComplex)

/-- A coefficient of the differential is a sum over the generators. -/
theorem exists_single_apply_ne_zero {v : C.Generator →₀ ZMod 2} {y : C.Generator}
    (h : C.d v y ≠ 0) : ∃ x, v x ≠ 0 ∧ C.d (Finsupp.single x 1) y ≠ 0 := by
  by_contra hc
  push Not at hc
  refine h ?_
  have hv : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | v x ≠ 0} :=
    fun x hx => Finsupp.mem_support_iff.1 hx
  rw [Finsupp.supported_eq_span_single] at hv
  have hle : Submodule.span (ZMod 2) ((fun x => Finsupp.single x (1 : ZMod 2)) '' {x | v x ≠ 0}) ≤
      LinearMap.ker ((Finsupp.lapply y).comp C.d) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hc x hx
  exact hle hv

/-- The differential of the part of degree `e` is the part of degree `e - 1` of the
differential. -/
theorem d_filter_maslov (v : C.Generator →₀ ZMod 2) (e : ℤ) :
    C.d (v.filter fun x => C.maslov x = e) = (C.d v).filter fun y => C.maslov y = e - 1 := by
  induction v using Finsupp.induction_linear with
  | zero => rw [Finsupp.filter_zero, map_zero, Finsupp.filter_zero]
  | add v w hv hw => rw [Finsupp.filter_add, map_add, map_add, hv, hw, Finsupp.filter_add]
  | single x c =>
    have hx : ∀ y, C.d (Finsupp.single x c) y ≠ 0 → C.maslov y = C.maslov x - 1 := fun y hy => by
      obtain ⟨x', hx', hd⟩ := exists_single_apply_ne_zero C hy
      obtain rfl : x' = x := by
        by_contra hne
        exact hx' (Finsupp.single_eq_of_ne hne)
      exact C.maslov_of_mem_support x' y (Finsupp.mem_support_iff.2 hd)
    by_cases he : C.maslov x = e
    · rw [Finsupp.filter_single_of_pos (p := fun x => C.maslov x = e) he]
      refine ((Finsupp.filter_eq_self_iff _ _).2 fun y hy => ?_).symm
      rw [hx y hy, he]
    · rw [Finsupp.filter_single_of_neg (p := fun x => C.maslov x = e) he, map_zero]
      refine ((Finsupp.filter_eq_zero_iff _ _).2 fun y hy => ?_).symm
      by_contra hne
      exact he (by linarith [hx y hne])

/-- **A closed set of odd size carries a class**: a cycle on it that differs on it from every
boundary. -/
theorem exists_cycle_of_odd_card {a : ℤ} (A : Finset C.Generator) (hA : ∀ x ∈ A, C.level x = a)
    (hout : ∀ x ∈ A, ∀ y, C.d (Finsupp.single x 1) y ≠ 0 → C.level y = a → y ∈ A)
    (hin : ∀ y ∈ A, ∀ x, C.d (Finsupp.single x 1) y ≠ 0 → C.level x = a → x ∈ A)
    (hoddA : Odd A.card) :
    ∃ (e : ℤ) (v : C.Generator →₀ ZMod 2), v ∈ gradedPieceCycles C.grading C.filtration C.d e a ∧
      (∀ x, v x ≠ 0 → x ∈ A) ∧
      ∀ b ∈ gradedPieceBoundaries C.grading C.filtration C.d e a, ∃ x ∈ A, b x ≠ v x := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype C.Generator := Fintype.ofFinite _
  set W : Submodule (ZMod 2) (C.Generator →₀ ZMod 2) :=
    Finsupp.supported (ZMod 2) (ZMod 2) (A : Set C.Generator)
  let P : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] W :=
    Finsupp.restrictDom (ZMod 2) (ZMod 2) (A : Set C.Generator)
  have hP : ∀ (v : C.Generator →₀ ZMod 2) (x), (P v : C.Generator →₀ ZMod 2) x =
      if x ∈ A then v x else 0 := fun v x => by
    simp only [P]
    rfl
  -- off `A` the differential of the set drops the level
  have hdrop : ∀ v ∈ W, ∀ y, y ∉ A → C.d v y ≠ 0 → C.level y ≤ a - 1 := fun v hv y hy hne => by
    obtain ⟨x, hx, hd⟩ := exists_single_apply_ne_zero C hne
    have hxA : x ∈ A := hv (Finsupp.mem_support_iff.2 hx)
    have h1 := C.level_le_of_mem_support x y (Finsupp.mem_support_iff.2 hd)
    have h2 : C.level y ≠ a := fun h => hy (hout x hxA y hd h)
    rw [hA x hxA] at h1
    omega
  -- on `A` only the part on `A` of a chain of level at most `a` counts
  have hraise : ∀ u ∈ C.filtration a, P (C.d u) = P (C.d (P u : C.Generator →₀ ZMod 2)) := by
    intro u hu
    rw [← sub_eq_zero, ← P.map_sub, ← C.d.map_sub]
    refine Subtype.ext (Finsupp.ext fun y => ?_)
    rw [hP]
    split_ifs with hy
    · by_contra hne
      obtain ⟨x, hx, hd⟩ := exists_single_apply_ne_zero C hne
      rw [Finsupp.sub_apply, hP] at hx
      split_ifs at hx with hxA
      · exact hx (sub_self _)
      · refine hxA (hin y hy x hd ?_)
        rw [sub_zero] at hx
        have h1 : C.level x ≤ a := hu (Finsupp.mem_support_iff.2 hx)
        have h2 := C.level_le_of_mem_support x y (Finsupp.mem_support_iff.2 hd)
        rw [hA y hy] at h2
        omega
    · rfl
  have hlow : ∀ w ∈ C.filtration (a - 1), P w = 0 := fun w hw => by
    refine Subtype.ext (Finsupp.ext fun y => ?_)
    rw [hP]
    split_ifs with hy
    · by_contra hne
      have h1 : C.level y ≤ a - 1 := hw (Finsupp.mem_support_iff.2 hne)
      rw [hA y hy] at h1
      omega
    · rfl
  have hWF : W ≤ C.filtration a := Finsupp.supported_mono fun x hx => (hA x hx).le
  let f : W →ₗ[ZMod 2] W := P ∘ₗ C.d ∘ₗ W.subtype
  -- a chain of `A` differs from its image on `A` by lower levels
  have hsplit : ∀ v ∈ W, C.d v - (P (C.d v) : C.Generator →₀ ZMod 2) ∈ C.filtration (a - 1) :=
    fun v hv y hy => by
      have hy := Finsupp.mem_support_iff.1 hy
      rw [Finsupp.sub_apply, hP] at hy
      split_ifs at hy with hyA
      · exact absurd (sub_self _) hy
      · exact hdrop v hv y hyA (by rwa [sub_zero] at hy)
  have hsq : ∀ v, f (f v) = 0 := fun v => by
    show P (C.d (P (C.d (v : C.Generator →₀ ZMod 2)) : C.Generator →₀ ZMod 2)) = 0
    have hF : C.d (v : C.Generator →₀ ZMod 2) ∈ C.filtration a := by
      refine fun y hy => ?_
      obtain ⟨x, hx, hd⟩ := exists_single_apply_ne_zero C (Finsupp.mem_support_iff.1 hy)
      have h1 : C.level x ≤ a := hWF v.2 (Finsupp.mem_support_iff.2 hx)
      exact (C.level_le_of_mem_support x y (Finsupp.mem_support_iff.2 hd)).trans h1
    rw [← hraise _ hF, show C.d (C.d (v : C.Generator →₀ ZMod 2)) = 0 from
      LinearMap.congr_fun C.d_comp_d _, map_zero]
  have hrange : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨v, rfl⟩
    exact hsq v
  have hne : ¬ LinearMap.ker f ≤ LinearMap.range f := fun hle => by
    have h := f.finrank_range_add_finrank_ker
    rw [← le_antisymm hrange hle,
      (Finsupp.supportedEquivFinsupp (A : Set C.Generator)).finrank_eq,
      finrank_finsupp_self] at h
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at h
    obtain ⟨k, hk⟩ := hoddA
    omega
  -- a part of one degree that is a cycle of the set and no boundary
  obtain ⟨v, hv, hvr⟩ := SetLike.not_le_iff_exists.1 hne
  have hpart : ∀ e : ℤ, (v : C.Generator →₀ ZMod 2).filter (fun x => C.maslov x = e) ∈ W :=
    fun e x hx => v.2 (Finset.filter_subset _ _ (by rwa [← Finsupp.support_filter]))
  obtain ⟨e, he⟩ : ∃ e, (⟨_, hpart e⟩ : W) ∉ LinearMap.range f := by
    by_contra hall
    push Not at hall
    refine hvr ?_
    have hsum : v = ∑ e ∈ Finset.univ.image C.maslov, (⟨_, hpart e⟩ : W) := by
      refine Subtype.ext (Finsupp.ext fun x => ?_)
      simp only [AddSubmonoidClass.coe_finsetSum, Finsupp.finsetSum_apply, Finsupp.filter_apply,
        Finset.sum_ite_eq, Finset.mem_image, Finset.mem_univ, true_and, exists_apply_eq_apply,
        if_true]
    rw [hsum]
    exact Submodule.sum_mem _ fun e _ => hall e
  set ve : C.Generator →₀ ZMod 2 := (v : C.Generator →₀ ZMod 2).filter fun x => C.maslov x = e
  have hveG : ve ∈ C.grading e := fun x hx => by
    have h : ve x ≠ 0 := Finsupp.mem_support_iff.1 hx
    simp only [ve, Finsupp.filter_apply] at h
    by_contra hne
    exact h (if_neg hne)
  have hvec : ve ∈ gradedPieceCycles C.grading C.filtration C.d e a := by
    rw [mem_gradedPieceCycles]
    refine ⟨⟨hveG, hWF (hpart e)⟩, ?_⟩
    have hdv : C.d (v : C.Generator →₀ ZMod 2) ∈ C.filtration (a - 1) := by
      have h := hsplit _ v.2
      rwa [show P (C.d (v : C.Generator →₀ ZMod 2)) = 0 from hv, Submodule.coe_zero, sub_zero] at h
    rw [d_filter_maslov]
    exact fun y hy => hdv (Finset.filter_subset _ _ (by rwa [← Finsupp.support_filter]))
  refine ⟨e, ve, hvec, fun x hx => hpart e (Finsupp.mem_support_iff.2 hx), fun b hb => ?_⟩
  by_contra hc
  push Not at hc
  refine he ?_
  obtain ⟨_, ⟨u, ⟨-, hu⟩, rfl⟩, w, ⟨-, hw⟩, rfl⟩ := Submodule.mem_sup.1 hb
  refine ⟨P u, ?_⟩
  rw [show (⟨ve, hpart e⟩ : W) = P (C.d u + w) from Subtype.ext (Finsupp.ext fun x => by
    rw [hP]
    split_ifs with hx
    · exact (hc x hx).symm
    · by_contra h
      exact hx (hpart e (Finsupp.mem_support_iff.2 h))), map_add, hlow w hw, add_zero]
  exact (hraise u hu).symm

/-- **Two disjoint closed sets are not both odd** when the piece of their level has at most one
class that is not zero. -/
theorem not_disjoint_of_odd_card {a : ℤ} (A B : Finset C.Generator)
    (hA : ∀ x ∈ A, C.level x = a) (hB : ∀ x ∈ B, C.level x = a)
    (hAout : ∀ x ∈ A, ∀ y, C.d (Finsupp.single x 1) y ≠ 0 → C.level y = a → y ∈ A)
    (hAin : ∀ y ∈ A, ∀ x, C.d (Finsupp.single x 1) y ≠ 0 → C.level x = a → x ∈ A)
    (hBout : ∀ x ∈ B, ∀ y, C.d (Finsupp.single x 1) y ≠ 0 → C.level y = a → y ∈ B)
    (hBin : ∀ y ∈ B, ∀ x, C.d (Finsupp.single x 1) y ≠ 0 → C.level x = a → x ∈ B)
    (hAodd : Odd A.card) (hBodd : Odd B.card)
    (hone : ∀ e e', Nontrivial (GradedPieceHomology C.grading C.filtration C.d e a) →
      Nontrivial (GradedPieceHomology C.grading C.filtration C.d e' a) → e = e')
    (huniq : ∀ e (u v : GradedPieceHomology C.grading C.filtration C.d e a),
      u ≠ 0 → v ≠ 0 → u = v) :
    ¬ Disjoint A B := by
  intro hd
  obtain ⟨e, v, hv, hvA, hvb⟩ := exists_cycle_of_odd_card C A hA hAout hAin hAodd
  obtain ⟨e', v', hv', hvB, hvb'⟩ := exists_cycle_of_odd_card C B hB hBout hBin hBodd
  have hu : (Submodule.Quotient.mk ⟨v, hv⟩ :
      GradedPieceHomology C.grading C.filtration C.d e a) ≠ 0 := fun h => by
    have h' := (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨x, -, hx⟩ := hvb v h'
    exact hx rfl
  have hu' : (Submodule.Quotient.mk ⟨v', hv'⟩ :
      GradedPieceHomology C.grading C.filtration C.d e' a) ≠ 0 := fun h => by
    have h' := (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨x, -, hx⟩ := hvb' v' h'
    exact hx rfl
  obtain rfl := hone e e' (nontrivial_of_ne _ 0 hu) (nontrivial_of_ne _ 0 hu')
  have h := (Submodule.Quotient.eq _).1 (huniq e _ _ hu hu')
  obtain ⟨x, hxA, hx⟩ := hvb (v - v') h
  have h0 : v' x = 0 := by
    by_contra h'
    exact Finset.disjoint_left.1 hd hxA (hvB x h')
  exact hx (by rw [Finsupp.sub_apply, h0, sub_zero])

end FloerAnalysis.Grid
