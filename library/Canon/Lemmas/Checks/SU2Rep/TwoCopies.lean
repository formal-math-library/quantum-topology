/-
The irreducible classes of the product of a group with an infinite cyclic group.
-/
import Canon.Lemmas.SU2Rep.CircleVolume

/-!
# Two copies of the irreducible locus

An irreducible representation in `SU(2)` of the product of a group `Γ` with an infinite cyclic group
sends the central generator to `1` or to `-1` and is irreducible on `Γ`.  So the irreducible locus
of the product is the disjoint union of two copies of that of `Γ`, one for each sign.  For a surface
`Σ` this is the case of the product of `Σ` with a circle.

* `Checks.SU2Rep.exists_centralLift_eq`: an irreducible class of the product is a central lift.
* `Checks.SU2Rep.exists_homeomorph_irreducibleLocus_prod`: the two copies.
-/

open Matrix Set Topology
open SU2Rep SU2Rep.RepSpace

namespace Checks.SU2Rep

variable {Γ : Type*} [Group Γ]

/-- An irreducible class of the product of `Γ` with an infinite cyclic group is a central lift of an
irreducible class of `Γ`. -/
theorem exists_centralLift_eq {y : RepSpace (Γ × Multiplicative ℤ)}
    (hy : y ∈ irreducibleLocus (Γ × Multiplicative ℤ)) :
    ∃ x ∈ irreducibleLocus Γ, ∃ ε : ℤˣ, centralLift ε x = y := by
  obtain ⟨σ, rfl, hσ⟩ := hy
  have h := isIrreducible_comp_inl σ hσ
  obtain ⟨ρ₁, ρ₂, h₁, h₂, h₃, h₄, hu⟩ := exists_extensions_prod_int _
    ((forall_invariant_iff_exists_not_commute _).1 h)
  refine ⟨_, ⟨_, rfl, h⟩, ?_⟩
  rcases hu σ rfl with hσ₁ | hσ₂
  · exact ⟨1, by rw [centralLift_mk,
      ← eq_centralExtension 1 rfl (by rw [hσ₁, h₃, centralSign_one])]⟩
  · exact ⟨-1, by rw [centralLift_mk, ← eq_centralExtension (-1) rfl
      (Subtype.ext (by rw [hσ₂, h₄, coe_centralSign]; simp))]⟩

attribute [local instance] homTopology

/-- **The irreducible locus of the product of a group with an infinite cyclic group is two copies of
that of the group.** -/
theorem exists_homeomorph_irreducibleLocus_prod :
    ∃ e : irreducibleLocus Γ × ℤˣ ≃ₜ irreducibleLocus (Γ × Multiplicative ℤ),
      ∀ x ε, (e (x, ε) : RepSpace (Γ × Multiplicative ℤ)) = centralLift ε (x : RepSpace Γ) := by
  let f : RepSpace Γ × ℤˣ → RepSpace (Γ × Multiplicative ℤ) := fun x => centralLift x.2 x.1
  have : CompactSpace (RepSpace Γ) := compactSpace_quotient isInducing_homTopology (conjSetoid Γ)
  have : T2Space (RepSpace (Γ × Multiplicative ℤ)) := t2Space_repSpace
  have hf : IsClosedEmbedding f := by
    refine (continuous_prod_of_discrete_right.2 continuous_centralLift).isClosedEmbedding ?_
    rintro ⟨x, ε⟩ ⟨x', ε'⟩ h
    have hε : ε = ε' := by
      have h₁ := (trace_generator_centralLift ε x).symm.trans
        ((congrArg _ h).trans (trace_generator_centralLift ε' x'))
      exact Units.ext (by exact_mod_cast mul_left_cancel₀ two_ne_zero h₁)
    subst hε
    exact Prod.ext (centralLift_injective ε h) rfl
  let g : irreducibleLocus Γ × ℤˣ → irreducibleLocus (Γ × Multiplicative ℤ) := fun x =>
    ⟨f (x.1, x.2), (centralLift_mem_irreducibleLocus_iff x.2 (x.1 : RepSpace Γ)).2 x.1.2⟩
  have h : IsEmbedding (Subtype.val ∘ g) :=
    hf.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)
  have hg : IsEmbedding g :=
    IsEmbedding.of_comp (h.continuous.subtype_mk _) continuous_subtype_val h
  refine ⟨hg.toHomeomorphOfSurjective fun y => ?_, fun _ _ => rfl⟩
  obtain ⟨x, hx, ε, h⟩ := exists_centralLift_eq y.2
  exact ⟨(⟨x, hx⟩, ε), Subtype.ext h⟩

end Checks.SU2Rep
