/-
The roots of a Cartan datum are those of the connected components of its Dynkin diagram.
-/
import Canon.Lemmas.RootSystem.Components
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.QuantumGroup.Component

/-!
# The roots of the connected components of a Dynkin diagram

Every connected component `c` of the Dynkin diagram of a Cartan datum has a datum of its own, with
the block `(a i j)` of the Cartan matrix for `i`, `j` in `c`.  It is indecomposable, and the root
system of the whole datum is the disjoint union of the root systems of the components.

## Main results

* `Checks.DynkinComponents.isIndecomposable_block`: the block of a component is indecomposable.
* `Checks.DynkinComponents.roots_eq_iUnion`, `positiveRoots_eq_iUnion`: the roots and the positive
  roots of the datum are those of the components.
* `Checks.DynkinComponents.existsUnique_component`: a root belongs to one component only.
-/

open Function QuantumGroup

namespace Checks.DynkinComponents

variable {I : Type*} (C : CartanDatum I)

/-- The Cartan datum of a connected component. -/
abbrev block (c : C.Component) : CartanDatum {i // C.component i = c} :=
  C.comap Subtype.val Subtype.val_injective

/-- An element of the root lattice of a component, as a combination of all the simple roots. -/
noncomputable abbrev embed {C : CartanDatum I} {c : C.Component}
    (β : {i // C.component i = c} → ℤ) : I → ℤ :=
  extend Subtype.val β 0

variable {C} {c : C.Component}

/-- The coefficients at the simple roots of the component are unchanged. -/
theorem embed_apply (β : {i // C.component i = c} → ℤ) (i : {i // C.component i = c}) :
    embed β i = β i :=
  Subtype.val_injective.extend_apply _ _ _

/-- The coefficients at the simple roots of the other components are zero. -/
theorem embed_apply_of_ne (β : {i // C.component i = c} → ℤ) {i : I} (hi : C.component i ≠ c) :
    embed β i = 0 :=
  extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ j.2)

/-- The Cartan matrix of a Cartan datum vanishes in symmetric places. -/
theorem cartan_ne_zero_comm {i j : I} (h : C.cartan i j ≠ 0) : C.cartan j i ≠ 0 := fun h0 => by
  have h1 := C.symm i j
  rw [h0, mul_zero, mul_eq_zero] at h1
  exact h1.elim (by exact_mod_cast (C.d_pos i).ne') h

variable [∀ c : C.Component, Fintype {i // C.component i = c}]

/-- The block of the Cartan matrix that belongs to a connected component is indecomposable. -/
theorem isIndecomposable_block (c : C.Component) : (block C c).IsIndecomposable := by
  obtain ⟨i, hi⟩ := C.component_surjective c
  refine ⟨⟨i, hi⟩, fun S ⟨s, hs⟩ hclosed => Finset.eq_univ_of_forall fun t => ?_⟩
  have key (i j : I) (hij : C.cartan i j ≠ 0) (h : ∃ h, (⟨i, h⟩ : {i // C.component i = c}) ∈ S) :
      ∃ h, (⟨j, h⟩ : {i // C.component i = c}) ∈ S :=
    ⟨(CartanDatum.component_eq_of_cartan_ne_zero hij).symm.trans h.1,
      by_contra fun hj => hij (hclosed _ h.2 _ hj)⟩
  have h : (∃ h, (⟨s.1, h⟩ : {i // C.component i = c}) ∈ S) =
      ∃ h, (⟨t.1, h⟩ : {i // C.component i = c}) ∈ S :=
    congrArg (Quot.lift (fun i => ∃ h, (⟨i, h⟩ : {i // C.component i = c}) ∈ S) fun i j hij =>
      propext ⟨key i j hij, key j i (cartan_ne_zero_comm hij)⟩) (s.2.trans t.2.symm)
  exact (h.mp ⟨s.2, hs⟩).2

variable [Fintype I]

/-- The weight of an element of the root lattice of a component is its weight for the block. -/
theorem toWeight_embed (β : {i // C.component i = c} → ℤ) :
    C.toWeight (embed β) = embed ((block C c).toWeight β) := by
  funext i
  rw [CartanDatum.toWeight_apply, ← Fintype.sum_of_injective Subtype.val Subtype.val_injective
    (fun j => β j * C.cartan i j) _ (fun j hj => ?_) fun j => by rw [embed_apply]]
  · by_cases hi : C.component i = c
    · rw [embed_apply _ ⟨i, hi⟩, CartanDatum.toWeight_apply]
      rfl
    · rw [embed_apply_of_ne _ hi]
      exact Finset.sum_eq_zero fun j _ => by
        rw [CartanDatum.cartan_eq_zero_of_component_ne fun h => hi (h.trans j.2), mul_zero]
  · rw [embed_apply_of_ne _ fun h => hj ⟨⟨j, h⟩, rfl⟩, zero_mul]

/-- **The root system is the union of those of the connected components.** -/
theorem roots_eq_iUnion : C.roots = ⋃ c, embed '' (block C c).roots := by
  classical
  have hsingle (c : C.Component) (i : {i // C.component i = c}) :
      embed (Pi.single i 1) = Pi.single (i : I) 1 := funext fun j => by
    by_cases hj : C.component j = c
    · rw [embed_apply _ ⟨j, hj⟩]
      simp [Pi.single_apply, Subtype.ext_iff]
    · rw [embed_apply_of_ne _ hj, Pi.single_eq_of_ne]
      exact fun h => hj (h ▸ i.2)
  have hrefl (c : C.Component) (i : {i // C.component i = c}) (β : {i // C.component i = c} → ℤ) :
      C.rootReflection i (embed β) = embed ((block C c).rootReflection i β) := funext fun j => by
    rw [CartanDatum.rootReflection, CartanDatum.rootReflection, toWeight_embed, embed_apply,
      ← hsingle]
    by_cases hj : C.component j = c
    · simp [embed_apply _ ⟨j, hj⟩]
    · simp [embed_apply_of_ne _ hj]
  refine Set.Subset.antisymm (C.roots_subset_of_stable (fun i => ?_) fun i x hx => ?_) ?_
  · exact Set.mem_iUnion.2 ⟨C.component i, _, (block C _).single_mem_roots ⟨i, rfl⟩, hsingle _ _⟩
  · obtain ⟨c, β, hβ, rfl⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨c, ?_⟩
    by_cases hi : C.component i = c
    · exact ⟨_, (block C c).rootReflection_mem_roots ⟨i, hi⟩ hβ, (hrefl c ⟨i, hi⟩ β).symm⟩
    · refine ⟨β, hβ, ?_⟩
      rw [CartanDatum.rootReflection, toWeight_embed, embed_apply_of_ne _ hi, zero_smul, sub_zero]
  · simp only [Set.iUnion_subset_iff, Set.image_subset_iff]
    intro c β hβ
    exact (block C c).roots_induction (P := fun β => embed β ∈ C.roots)
      (fun i => by rw [hsingle]; exact C.single_mem_roots _)
      (fun i β _ h => by rw [← hrefl]; exact C.rootReflection_mem_roots _ h) hβ

/-- The positive roots are those of the connected components. -/
theorem positiveRoots_eq_iUnion : C.positiveRoots = ⋃ c, embed '' (block C c).positiveRoots := by
  have h (c : C.Component) (β : {i // C.component i = c} → ℤ) : 0 ≤ embed β ↔ 0 ≤ β := by
    refine ⟨fun h i => (h i).trans_eq (embed_apply β i), fun h i => ?_⟩
    by_cases hi : C.component i = c
    · exact (h ⟨i, hi⟩).trans_eq (embed_apply β ⟨i, hi⟩).symm
    · exact (embed_apply_of_ne β hi).ge
  ext β
  simp only [CartanDatum.positiveRoots, roots_eq_iUnion, Set.mem_iUnion, Set.mem_image,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨c, γ, hγ, rfl⟩, h0⟩
    exact ⟨c, γ, ⟨hγ, (h c γ).1 h0⟩, rfl⟩
  · rintro ⟨c, γ, ⟨hγ, h0⟩, rfl⟩
    exact ⟨⟨c, γ, hγ, rfl⟩, (h c γ).2 h0⟩

/-- The simple roots that occur in a root lie in exactly one connected component. -/
theorem existsUnique_component {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃! c : C.Component, ∀ i, β i ≠ 0 → C.component i = c := by
  have h0 := C.ne_zero_of_mem_roots hβ
  rw [roots_eq_iUnion] at hβ
  obtain ⟨c, γ, -, rfl⟩ := Set.mem_iUnion.1 hβ
  have h (i : I) (hi : embed γ i ≠ 0) : C.component i = c :=
    by_contra fun hc => hi (embed_apply_of_ne γ hc)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  exact ⟨c, h, fun c' h' => (h' i hi).symm.trans (h i hi)⟩

end Checks.DynkinComponents
