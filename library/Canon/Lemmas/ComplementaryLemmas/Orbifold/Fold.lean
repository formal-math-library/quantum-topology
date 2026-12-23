/-
The quotient of a compact space by an involution.
-/
import Canon.Lemmas.ComplementaryLemmas.Orbifold.FreeChart
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The quotient of a compact space by an involution

A continuous map of a compact space onto a Hausdorff space whose fibres are the orbits of an
involution presents the second space as a quotient by a group of order two, in one chart.

## Main definitions and results

* `ComplementaryLemmas.foldChart`.
* `ComplementaryLemmas.card_isotropy_foldChart`: the isotropy groups have order two at the fixed points,
  and are trivial elsewhere.
* `ComplementaryLemmas.nonempty_mulEquiv_of_card`.
-/

open Set Topology TopologicalSpace ComplementaryLemmas.FreeChart

universe u v

noncomputable section

namespace ComplementaryLemmas

variable {M : Type u} {T : Type v} [TopologicalSpace M] [TopologicalSpace T]

/-- The whole space as an open subset. -/
def topHomeo : (⊤ : Opens M) ≃ₜ M where
  toFun := Subtype.val
  invFun x := ⟨x, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- The involution of the open subset. -/
def flip (σ : M ≃ₜ M) : (⊤ : Opens M) ≃ₜ (⊤ : Opens M) := topHomeo.trans (σ.trans topHomeo.symm)

/-- The group of order two. -/
def flipGroup (σ : M ≃ₜ M) (hσ : ∀ x, σ (σ x) = x) :
    Subgroup ((⊤ : Opens M) ≃ₜ (⊤ : Opens M)) where
  carrier := {1, flip σ}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : flip σ * flip σ = 1 := Homeomorph.ext fun x => Subtype.ext (hσ x)
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [h]
  inv_mem' := by
    have h : flip σ * flip σ = 1 := Homeomorph.ext fun x => Subtype.ext (hσ x)
    rintro a (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_right h]

variable [CompactSpace M] [T2Space T]

/-- **The quotient by an involution**, in one chart. -/
def foldChart (σ : M ≃ₜ M) (hσ : ∀ x, σ (σ x) = x) (hfix : interior {x | σ x = x} = ∅) (p : M → T)
    (hp : Continuous p) (hsurj : Function.Surjective p) (h : ∀ x y, p x = p y ↔ x = y ∨ σ x = y) :
    OrbifoldChart (continuousGroupoid M) T where
  source := ⊤
  group := flipGroup σ hσ
  finite_group := ((finite_singleton (flip σ)).insert 1).to_subtype
  group_mem g _ := exists_eq_of_isOpenEmbedding
    ((⊤ : Opens M).isOpen.isOpenEmbedding_subtypeVal.comp g.isOpenEmbedding)
  interior_fixedPoints := by
    rintro g (rfl | rfl) hne
    · exact absurd rfl hne
    · refine eq_empty_of_forall_notMem fun x hx => ?_
      have h1 : topHomeo '' interior {x | flip σ x = x} ⊆ interior {x | σ x = x} := by
        refine interior_maximal ?_ (topHomeo.isOpenMap _ isOpen_interior)
        rintro _ ⟨y, hy, rfl⟩
        have hy' : y ∈ {x | flip σ x = x} := interior_subset hy
        exact congrArg Subtype.val hy'
      have h2 := h1 ⟨x, hx, rfl⟩
      rw [hfix] at h2
      exact h2
  proj := p ∘ topHomeo
  continuous_proj := hp.comp topHomeo.continuous
  isOpenMap_proj := by
    refine IsOpenMap.comp (fun V hV => ?_) topHomeo.isOpenMap
    rw [← (hp.isClosedMap.isQuotientMap hp hsurj).isOpen_preimage]
    have h1 : p ⁻¹' (p '' V) = V ∪ σ ⁻¹' V := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        rcases (h x y).1 hyx.symm with rfl | rfl
        · exact Or.inl hy
        · exact Or.inr hy
      · rintro (hx | hx)
        · exact ⟨x, hx, rfl⟩
        · exact ⟨_, hx, ((h x _).2 (Or.inr rfl)).symm⟩
    rw [h1]
    exact hV.union (hV.preimage σ.continuous)
  proj_eq_proj_iff x y := by
    refine (h _ _).trans ⟨?_, ?_⟩
    · rintro (h | h)
      · exact ⟨1, Or.inl rfl, Subtype.ext h⟩
      · exact ⟨flip σ, Or.inr rfl, Subtype.ext h⟩
    · rintro ⟨g, (rfl | rfl), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- The isotropy groups of a quotient by an involution have order two at the fixed points, and are
trivial elsewhere. -/
theorem card_isotropy_foldChart (σ : M ≃ₜ M) (hσ : ∀ x, σ (σ x) = x)
    (hfix : interior {x | σ x = x} = ∅) (p : M → T) (hp : Continuous p)
    (hsurj : Function.Surjective p) (h : ∀ x y, p x = p y ↔ x = y ∨ σ x = y)
    (y : (⊤ : Opens M)) [Decidable (σ y = y)] :
    Nat.card ((foldChart σ hσ hfix p hp hsurj h).isotropy y) = if σ y = y then 2 else 1 := by
  split_ifs with hy
  · have hne : (1 : (⊤ : Opens M) ≃ₜ (⊤ : Opens M)) ≠ flip σ := fun h1 => by
      have h2 : {x | σ x = x} = univ := eq_univ_of_forall fun x =>
        (congrArg Subtype.val (DFunLike.congr_fun h1 (⟨x, trivial⟩ : (⊤ : Opens M)))).symm
      rw [h2, interior_univ] at hfix
      exact notMem_empty y.1 (hfix ▸ mem_univ y.1)
    have h1 : (foldChart σ hσ hfix p hp hsurj h).isotropy y = flipGroup σ hσ := by
      refine le_antisymm (fun g hg => hg.1) fun g hg => ⟨hg, ?_⟩
      rcases hg with rfl | rfl
      · rfl
      · exact Subtype.ext hy
    rw [h1]
    exact (Nat.card_coe_set_eq ({1, flip σ} : Set ((⊤ : Opens M) ≃ₜ (⊤ : Opens M)))).trans
      (ncard_pair hne)
  · have h1 : (foldChart σ hσ hfix p hp hsurj h).isotropy y = ⊥ := by
      refine eq_bot_iff.2 fun g hg => ?_
      rcases hg.1 with h2 | h2
      · exact h2
      · exact absurd (congrArg Subtype.val ((congrArg (fun k => k y) h2).symm.trans hg.2)) hy
    rw [h1, Subgroup.card_bot]

/-- Groups with at most two elements are isomorphic if they have the same order. -/
theorem nonempty_mulEquiv_of_card {G H : Type*} [Group G] [Group H] (h : Nat.card G = Nat.card H)
    (hG : Nat.card G = 1 ∨ Nat.card G = 2) : Nonempty (G ≃* H) := by
  rcases hG with hG | hG
  · have := (Nat.card_eq_one_iff_unique.1 hG).1
    have := (Nat.card_eq_one_iff_unique.1 (h ▸ hG)).1
    exact ⟨mulEquivOfCyclicCardEq h⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨mulEquivOfPrimeCardEq hG (h ▸ hG)⟩

end ComplementaryLemmas
