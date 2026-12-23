/-
Exchanges of finite complexes that leave the faces in a given set of vertices alone.
-/
import Canon.Lemmas.SimplicialComplex.Pachner.Chains

/-!
# Exchanges relative to a set of vertices

A finite complex is the set of its faces with the empty one, as in `Pachner.IsFiniteComplex`. For
a finite set `P` of vertices, thought of as the vertices of a boundary, `DefectTQFT.RelChain P`
joins complexes by exchanges along sets that are not contained in `P` and by renamings of the
vertices that fix `P`. Such chains leave the faces contained in `P` alone
(`DefectTQFT.RelChain.mem_iff_of_subset`).

* `DefectTQFT.RelChain.symm`: chains can be reversed.
* `DefectTQFT.RelChain.rename`: chains can be transported by renamings.
* `DefectTQFT.exists_perm_eqOn`: injective renamings of finite complexes extend to
  permutations.
-/

open Finset Pachner

namespace DefectTQFT

variable {V : Type*} [DecidableEq V]

/-- One exchange along sets that are not contained in `P`, or a renaming that fixes `P`. -/
def RelStep (P : Finset V) (K L : Set (Finset V)) : Prop :=
  IsFiniteComplex K ∧
    ((∃ A Q, IsExchange K A Q ∧ ¬A ⊆ P ∧ ¬Q ⊆ P ∧ L = exchange K A Q) ∨
      ∃ π : Equiv.Perm V, (∀ x ∈ P, π x = x) ∧ L = rename π K)

/-- A chain of exchanges and renamings that leave the faces in `P` alone. -/
def RelChain (P : Finset V) (K L : Set (Finset V)) : Prop :=
  Relation.ReflTransGen (RelStep P) K L

variable {P : Finset V} {K L M : Set (Finset V)}

/-- A step ends in a finite complex. -/
theorem RelStep.isFiniteComplex (h : RelStep P K L) : IsFiniteComplex L := by
  obtain ⟨hK, ⟨A, Q, hAQ, -, -, rfl⟩ | ⟨π, -, rfl⟩⟩ := h
  · exact hK.exchange hAQ.nonempty_left Q
  · exact hK.rename π

/-- A step can be reversed. -/
theorem RelStep.symm (h : RelStep P K L) : RelStep P L K := by
  refine ⟨h.isFiniteComplex, ?_⟩
  obtain ⟨hK, ⟨A, Q, hAQ, hA, hQ, rfl⟩ | ⟨π, hπ, rfl⟩⟩ := h
  · exact Or.inl ⟨Q, A, hAQ.symm hK, hQ, hA, (hAQ.exchange_exchange hK).symm⟩
  · refine Or.inr ⟨π.symm, fun x hx => (Equiv.symm_apply_eq π).2 (hπ x hx).symm, ?_⟩
    rw [rename_rename, Equiv.symm_comp_self, rename_id]

/-- Chains can be reversed. -/
theorem RelChain.symm (h : RelChain P K L) : RelChain P L K :=
  have : Std.Symm (RelStep (V := V) P) := ⟨fun _ _ h => h.symm⟩
  Std.Symm.symm (r := Relation.ReflTransGen (RelStep P)) _ _ h

/-- Chains compose. -/
theorem RelChain.trans (h : RelChain P K L) (h' : RelChain P L M) : RelChain P K M :=
  Relation.ReflTransGen.trans h h'

/-- The trivial chain. -/
theorem RelChain.refl (P : Finset V) (K : Set (Finset V)) : RelChain P K K :=
  Relation.ReflTransGen.refl

/-- An exchange is a chain. -/
theorem RelChain.of_exchange {A Q : Finset V} (hK : IsFiniteComplex K) (h : IsExchange K A Q)
    (hA : ¬A ⊆ P) (hQ : ¬Q ⊆ P) : RelChain P K (exchange K A Q) :=
  .single ⟨hK, Or.inl ⟨A, Q, h, hA, hQ, rfl⟩⟩

/-- A renaming that fixes `P` is a chain. -/
theorem RelChain.of_rename (hK : IsFiniteComplex K) {π : Equiv.Perm V} (hπ : ∀ x ∈ P, π x = x) :
    RelChain P K (Pachner.rename π K) :=
  .single ⟨hK, Or.inr ⟨π, hπ, rfl⟩⟩

/-- Chains from a finite complex end in one. -/
theorem RelChain.isFiniteComplex (h : RelChain P K L) (hK : IsFiniteComplex K) :
    IsFiniteComplex L := by
  induction h with
  | refl => exact hK
  | tail _ h _ => exact h.isFiniteComplex

/-- A step leaves the faces in `P` alone. -/
theorem RelStep.mem_iff_of_subset (h : RelStep P K L) {t : Finset V} (ht : t ⊆ P) :
    t ∈ L ↔ t ∈ K := by
  obtain ⟨hK, ⟨A, Q, hAQ, hA, hQ, rfl⟩ | ⟨π, hπ, rfl⟩⟩ := h
  · rw [mem_exchange]
    refine ⟨fun hm => hm.2.elim id fun hm => ?_, fun hm => ⟨fun hs => hA (hs.trans ht), Or.inl hm⟩⟩
    exact hK.mem_of_subset (hAQ.union_mem' (fun hs => hQ (hs.trans ht)) hm) subset_union_right
  · have e : t.image π = t := by
      conv_rhs => rw [← image_id (s := t)]
      exact image_congr fun x hx => hπ x (ht hx)
    conv_lhs => rw [← e, Pachner.rename, (image_injective π.injective).mem_set_image]

/-- A chain leaves the faces in `P` alone. -/
theorem RelChain.mem_iff_of_subset (h : RelChain P K L) {t : Finset V} (ht : t ⊆ P) :
    t ∈ L ↔ t ∈ K := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [h.mem_iff_of_subset ht, ih]

/-- A step can be transported by a renaming. -/
theorem RelStep.rename (h : RelStep P K L) (π : Equiv.Perm V) :
    RelStep (P.image π) (Pachner.rename π K) (Pachner.rename π L) := by
  refine ⟨h.1.rename π, ?_⟩
  obtain ⟨-, ⟨A, Q, hAQ, hA, hQ, rfl⟩ | ⟨τ, hτ, rfl⟩⟩ := h
  · have hU : ∀ t ∈ K, (t : Set V) ⊆ Set.univ := fun _ _ => Set.subset_univ _
    exact Or.inl ⟨A.image π, Q.image π,
      hAQ.rename π.injective.injOn hU (Set.subset_univ _),
      fun hs => hA ((image_subset_image_iff π.injective).1 hs),
      fun hs => hQ ((image_subset_image_iff π.injective).1 hs),
      rename_exchange π.injective.injOn hU (Set.subset_univ _) (Set.subset_univ _)⟩
  · refine Or.inr ⟨π.symm.trans (τ.trans π), fun y hy => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      simp [hτ x hx]
    · simp only [rename_rename]
      congr 1
      ext x
      simp

/-- Chains can be transported by renamings. -/
theorem RelChain.rename (h : RelChain P K L) (π : Equiv.Perm V) :
    RelChain (P.image π) (Pachner.rename π K) (Pachner.rename π L) := by
  induction h with
  | refl => exact RelChain.refl _ _
  | tail _ h ih => exact ih.tail (h.rename π)

/-- A map that is one-to-one on a finite set extends to a permutation. -/
theorem exists_perm_eqOn {S : Finset V} {f : V → V} (hf : Set.InjOn f S) :
    ∃ π : Equiv.Perm V, ∀ x ∈ S, π x = f x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl V, by simp⟩
  | insert x S hx ih =>
    rw [coe_insert, Set.injOn_insert (mem_coe.not.2 hx)] at hf
    obtain ⟨π, hπ⟩ := ih hf.1
    refine ⟨π.trans (Equiv.swap (π x) (f x)), fun y hy => ?_⟩
    rw [Equiv.trans_apply]
    obtain rfl | hy := mem_insert.1 hy
    · exact Equiv.swap_apply_left _ _
    · rw [hπ y hy, Equiv.swap_apply_of_ne_of_ne]
      · intro e
        rw [← hπ y hy] at e
        exact hx (π.injective e ▸ hy)
      · exact fun e => hf.2 ⟨y, hy, e⟩

end DefectTQFT
