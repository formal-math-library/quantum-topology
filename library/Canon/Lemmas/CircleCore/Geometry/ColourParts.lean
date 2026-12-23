/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Colours

/-!
# Parts of a sheet over a surface in several colours

Between some of the lines of a sheet there are only some of the colours. So the part of the sheet
between these lines is a sheet over the surfaces of these colours, some of which may be counted as
one colour.

## Main results

* `AdditionalLemmas.CircleCore.Colouring.isPart`
-/

open CategoryTheory HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set Simplicial
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a a' b m m' : ℕ} {Z Z' : Stack b}

namespace Colouring

variable (Y : Colouring Z m) (Y' : Colouring Z' m')

/-- The surfaces of `Y'` are unions of those of `Y`: the colour `β` is counted as `γ β`, or left out
for `γ β = 0`. -/
structure IsFold (γ : Fin m → Fin (m' + 1)) : Prop where
  c_eq : Z'.c = Z.c
  part : ∀ j, Y'.part j = ⋃ β, ⋃ (_ : γ β = j.succ), Y.part β
  graph : ∀ j q, ∀ t ∈ Ioo (Z.c 0) (Z.c (Fin.last b) + 1),
    ((Y'.stack j).M q = t ↔ ∃ β, γ β = j.succ ∧ (Y.stack β).M q = t)

variable {Y Y'} {γ : Fin m → Fin (m' + 1)} (h : Y.IsFold Y' γ)

theorem part_eq {β β' : Fin m} {q : ℝ × ℝ} (hq : q ∈ Y.part β) (hq' : q ∈ Y.part β') : β = β' := by
  by_contra hβ
  exact disjoint_left.1 (Y.disjoint hβ) hq hq'

include h

theorem IsFold.iUnion_subset : ⋃ j, Y'.part j ⊆ ⋃ β, Y.part β := by
  refine Set.iUnion_subset fun j => ?_
  rw [h.part]
  exact Set.iUnion₂_subset fun β _ => subset_iUnion _ _

/-- Where some of the colours are counted together the surfaces agree. -/
theorem IsFold.agree :
    Agree (⋃ j, Y'.part j) Z'.M (Z'.c 0) (Z'.c (Fin.last b) + 1) Z.M := by
  have hmem {q : ℝ × ℝ} (hq : q ∈ ⋃ j, Y'.part j) : ∃ j β, q ∈ Y'.part j ∧ γ β = j.succ ∧
      q ∈ Y.part β := by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    obtain ⟨β, hβ, hj'⟩ := mem_iUnion₂.1 (h.part j ▸ hj)
    exact ⟨j, β, hj, hβ, hj'⟩
  refine agree_of_graph (isCompact_iUnion Y'.isCompact) Z'.contDiff Z.contDiff Z'.c_lt
    (fun q _ hq => Y'.isInside_iUnion q hq) (fun q hq hqM => ?_)
    (fun q => Z'.exists_fderiv_ne_zero) (fun q hq => Z.exists_fderiv_ne_zero (h.c_eq ▸ hq))
    fun q hq t ht => ?_
  · obtain ⟨j, β, -, hβ, hq'⟩ := hmem hq
    refine interior_mono (?_ : Y.part β ⊆ _) (Y.isInside β q (le_of_not_gt fun hlt => ?_))
    · exact subset_iUnion_of_subset j (h.part j ▸ subset_iUnion₂_of_subset β hβ subset_rfl)
    · rw [h.c_eq] at hqM
      rw [Y.c_eq] at hlt
      exact ((Y.agree β).gt q hq' hlt).not_ge hqM
  · obtain ⟨j, β, hj, hβ, hq'⟩ := hmem hq
    have ht' : t ∈ Icc (Z.c 0) (Z.c (Fin.last b) + 1) := h.c_eq ▸ Ioo_subset_Icc_self ht
    refine ((Y'.agree j).eq_iff hj (Ioo_subset_Icc_self ht)).trans
      (((h.graph j q t (h.c_eq ▸ ht)).trans ⟨?_, fun e => ⟨β, hβ, e⟩⟩).trans
        ((Y.agree β).eq_iff hq' ht').symm)
    rintro ⟨β', -, e⟩
    obtain rfl := part_eq hq' ((Y.eq_iff ht').1 e).1
    exact e

/-- **Parts of a sheet over a surface in several colours.** -/
theorem IsFold.isPart {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {s' : Fin m' → (⦋a'⦌ ⟶ ⦋1⦌)} (α : ⦋a'⦌ ⟶ ⦋a⦌)
    (hs : ∀ β j, γ β = j.succ → s' j = α ≫ s β)
    (h₀ : ∀ β, γ β = 0 → (α ≫ s β).toOrderHom 0 = 1 ∨ (α ≫ s β).toOrderHom (Fin.last _) = 0)
    (P : Y.Ground := Y.wholePlate) (P' : Y'.Ground := Y'.wholePlate)
    (hP : (P' : Set (ℝ × ℝ)) ⊆ P := by exact subset_rfl) :
    Z.IsPart (Y.site s P) (columnMap α (b + 1)) id Z' (Y'.site s' P') where
  castSucc _ := rfl
  last := rfl
  c_eq := congrFun h.c_eq
  agree := h.agree.subset inter_subset_right
  isInside := by
    rw [show (Y.site s P).pit ∩ (Y'.site s' P').pit = ⋃ j, Y'.part j from
      inter_eq_right.2 h.iUnion_subset]
    exact Y'.isInside_iUnion
  isClosed := by
    have e : (⋃ β, Y.part β) \ ⋃ j, Y'.part j = ⋃ β, ⋃ (_ : γ β = 0), Y.part β := by
      ext q
      simp only [mem_sdiff, mem_iUnion, h.part, exists_prop, not_exists, not_and]
      constructor
      · rintro ⟨⟨β, hβ⟩, hq⟩
        refine ⟨β, ?_, hβ⟩
        by_contra h'
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 h'
        exact hq j β hj.symm hβ
      · rintro ⟨β, hβ, hq⟩
        refine ⟨⟨β, hq⟩, fun j β' hβ' hq' => ?_⟩
        obtain rfl := part_eq hq hq'
        exact Fin.succ_ne_zero j (hβ'.symm.trans hβ)
    exact e ▸ isClosed_iUnion_of_finite fun β => isClosed_iUnion_of_finite fun _ =>
      (Y.isCompact β).isClosed
  le := le_rfl
  ground := hP
  left i q hq := by
    obtain ⟨j, hj, hq⟩ := mem_iUnion₂.1 hq
    obtain ⟨β, hβ, hq⟩ := mem_iUnion₂.1 (h.part j ▸ hq)
    change (s' j).toOrderHom i = _ at hj
    rw [hs β j hβ] at hj
    exact mem_iUnion₂.2 ⟨β, hj, hq⟩
  right i q hq := by
    obtain ⟨j, hj, hq⟩ := mem_iUnion₂.1 hq
    obtain ⟨β, hβ, hq⟩ := mem_iUnion₂.1 (h.part j ▸ hq)
    change (s' j).toOrderHom i = _ at hj
    rw [hs β j hβ] at hj
    exact mem_iUnion₂.2 ⟨β, hj, hq⟩
  left_or_right q hq hq' := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
    have h' : γ β = 0 := by
      by_contra h'
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 h'
      exact hq' (mem_iUnion.2 ⟨j, h.part j ▸ mem_iUnion₂.2 ⟨β, hj.symm, hβ⟩⟩)
    exact (h₀ β h').imp (fun e => mem_iUnion₂.2 ⟨β, e, hβ⟩) fun e => mem_iUnion₂.2 ⟨β, e, hβ⟩

end Colouring

end AdditionalLemmas.CircleCore

end
