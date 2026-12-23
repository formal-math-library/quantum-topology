/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.QuadraticWord.KleinBottle
import Canon.Lemmas.CharacterVariety.QuadraticWord.Odd

/-!
# Quadratic words on fewer than four generators

A quadratic system on fewer than four generators either has an odd number of generators, or it is
empty, a single commutator, or a product of two squares.  The groups of the last three are the
trivial group, the group `ℤ²` of the torus and the group of the Klein bottle.  In every case the
skein algebra over `ℂ` of the group is reduced.

## Main results

* `CharacterVariety.isReduced_groupSkeinAlgebra_quadraticWord_comm`: the group of the torus.
* `CharacterVariety.isReduced_groupSkeinAlgebra_quadraticWord_of_card_lt_four`: the skein algebra
  over `ℂ` of the group of a quadratic system on fewer than four generators is reduced.
-/

namespace CharacterVariety

open Surface (surfaceRelator)

variable {α : Type*}

/-- The skein algebra over `ℂ` of a trivial group is reduced. -/
theorem GroupSkeinAlgebra.isReduced_of_subsingleton (Γ : Type*) [Group Γ] [Subsingleton Γ] :
    IsReduced (GroupSkeinAlgebra ℂ Γ) :=
  GroupSkeinAlgebra.isReduced_of_retract (1 : Γ →* PresentedGroup {surfaceRelator 0})
    (1 : PresentedGroup {surfaceRelator 0} →* Γ) (fun _ => Subsingleton.elim _ _)
    (isReduced_groupSkeinAlgebra_surfaceRelator 0)

/-- The skein algebra over `ℂ` of the group `⟨a, b | a b a⁻¹ b⁻¹⟩` of the torus is reduced. -/
theorem isReduced_groupSkeinAlgebra_quadraticWord_comm {a b : α} (hab : a ≠ b)
    (hα : ∀ x : α, x = a ∨ x = b) :
    IsReduced (GroupSkeinAlgebra ℂ
      (PresentedGroup {quadraticWord [QuadraticFactor.comm a b]})) := by
  classical
  have hrel : surfaceRelator 1 = FreeGroup.of (Sum.inl 0) * FreeGroup.of (Sum.inr 0) *
      (FreeGroup.of (Sum.inl 0))⁻¹ * (FreeGroup.of (Sum.inr 0))⁻¹ := by
    rw [Surface.surfaceRelator_succ, List.ofFn_zero, List.prod_nil, mul_one]
  have hi : ∀ r ∈ ({quadraticWord [QuadraticFactor.comm a b]} : Set (FreeGroup α)),
      FreeGroup.lift (fun x => if x = a then
        (PresentedGroup.of (Sum.inl 0) : PresentedGroup {surfaceRelator 1})
        else PresentedGroup.of (Sum.inr 0)) r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    have h := (congrArg (PresentedGroup.mk {surfaceRelator 1}) hrel).symm.trans
      (PresentedGroup.one_of_mem (Set.mem_singleton _))
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h
    simp only [quadraticWord, QuadraticFactor.word, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, map_mul, map_inv, FreeGroup.lift_apply_of, if_true, if_neg hab.symm]
    exact h
  have hr : ∀ r ∈ ({surfaceRelator 1} : Set (FreeGroup (Fin 1 ⊕ Fin 1))),
      FreeGroup.lift (Sum.elim
        (fun _ => (PresentedGroup.of a :
          PresentedGroup {quadraticWord [QuadraticFactor.comm a b]}))
        (fun _ => PresentedGroup.of b)) r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    have hw : quadraticWord [QuadraticFactor.comm a b] =
        FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹ := by
      simp [quadraticWord, QuadraticFactor.word]
    have h := (congrArg (PresentedGroup.mk {quadraticWord [QuadraticFactor.comm a b]})
      hw).symm.trans (PresentedGroup.one_of_mem (Set.mem_singleton _))
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h
    rw [hrel]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
    exact h
  refine GroupSkeinAlgebra.isReduced_of_retract (PresentedGroup.toGroup hi)
    (PresentedGroup.toGroup hr) ?_ (isReduced_groupSkeinAlgebra_surfaceRelator 1)
  have hid : (PresentedGroup.toGroup hr).comp (PresentedGroup.toGroup hi) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro x
    rcases hα x with rfl | rfl
    · simp
    · simp [hab.symm]
  exact fun x => DFunLike.congr_fun hid x

variable [Fintype α] [DecidableEq α]

/-- The skein algebra over `ℂ` of the group of a quadratic system on fewer than four generators
is reduced: the system has an odd number of generators, or its group is trivial, the group of the
torus, or the group of the Klein bottle. -/
theorem isReduced_groupSkeinAlgebra_quadraticWord_of_card_lt_four (fs : List (QuadraticFactor α))
    (hfs : IsQuadraticSystem fs) (h4 : Fintype.card α < 4) :
    IsReduced (GroupSkeinAlgebra ℂ (PresentedGroup {quadraticWord fs})) := by
  rcases Nat.even_or_odd (Fintype.card α) with heven | hodd
  swap
  · exact isReduced_groupSkeinAlgebra_quadraticWord_of_odd fs hfs hodd
  have hlen := hfs.length_flatMap_support
  have hpos : ∀ f : QuadraticFactor α, 1 ≤ f.support.length := by
    rintro (_ | _) <;> simp [QuadraticFactor.support]
  rw [Nat.even_iff] at heven
  rcases fs with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, fs⟩⟩⟩
  · -- no factor: the group is trivial
    have hα : IsEmpty α := ⟨fun a => by simpa using hfs.2 a⟩
    have : Subsingleton (PresentedGroup {quadraticWord ([] : List (QuadraticFactor α))}) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ x
      obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective _ y
      rw [Subsingleton.elim x y]
    exact GroupSkeinAlgebra.isReduced_of_subsingleton _
  · cases f₁ with
    | comm a b =>
      have hab : a ≠ b := by simpa [QuadraticFactor.support] using hfs.1
      exact isReduced_groupSkeinAlgebra_quadraticWord_comm hab fun x => by
        simpa [QuadraticFactor.support] using hfs.2 x
    | sq c =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, QuadraticFactor.support,
        List.length_cons, List.length_nil] at hlen
      omega
  · cases f₁ with
    | comm a b =>
      have h₁ : (QuadraticFactor.comm a b).support.length = 2 := rfl
      have h₂ := hpos f₂
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at hlen
      omega
    | sq c₁ =>
      cases f₂ with
      | comm a b =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, QuadraticFactor.support,
          List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      | sq c₂ =>
        have hc : c₁ ≠ c₂ := by simpa [QuadraticFactor.support] using hfs.1
        exact GroupSkeinAlgebra.isReduced_sq_mul_sq hc fun x => by
          simpa [QuadraticFactor.support] using hfs.2 x
  · have h₁ := hpos f₁
    have h₂ := hpos f₂
    have h₃ := hpos f₃
    simp only [List.flatMap_cons, List.length_append] at hlen
    omega

end CharacterVariety
