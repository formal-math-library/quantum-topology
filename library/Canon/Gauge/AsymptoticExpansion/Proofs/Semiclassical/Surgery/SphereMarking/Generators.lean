/-
Changes of standard generators which keep each of the two families up to conjugation.
-/
import Canon.Other.Proofs.Lemmas.CharacterVariety.GoldmanForm
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.Reflection

/-!
# Exchanging and conjugating standard generators

Standard generators stay standard when the members of each pair are exchanged and the pairs are
taken in the reverse order, which sends the relator to its inverse, and when all of them are
conjugated by one element.

## Main results

* `ConjectureProofs.Semiclassical.isStandardSurfaceGenerators_exchange`,
  `ConjectureProofs.Semiclassical.isStandardSurfaceGenerators_conjugate`.
-/

noncomputable section

open scoped commutatorElement

namespace ConjectureProofs.Semiclassical

open Canon Canon.CharacterVariety

variable {g : ℕ} {π : Type*} [Group π] {a b : Fin g → π}

/-- An involution of the free group sending the relator to its inverse carries standard generators
to standard generators. -/
theorem isStandardSurfaceGenerators_of_involutive (h : IsStandardSurfaceGenerators a b)
    {e : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2)} (he : Function.Involutive e)
    (hW : e (SurfaceWord.orientableWord g) = (SurfaceWord.orientableWord g)⁻¹) {a' b' : Fin g → π}
    (hab : (FreeGroup.lift fun p : Fin g × Fin 2 => ![a' p.1, b' p.1] p.2) =
      (FreeGroup.lift fun p : Fin g × Fin 2 => ![a p.1, b p.1] p.2).comp e) :
    IsStandardSurfaceGenerators a' b' := by
  refine ⟨?_, ?_⟩
  · rw [hab, MonoidHom.coe_comp]
    exact h.surjective.comp he.surjective
  · set C := Subgroup.normalClosure {SurfaceWord.orientableWord g}
    have hC : C.map e ≤ C := by
      rw [Subgroup.map_normalClosure _ _ he.surjective, Set.image_singleton, hW]
      exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2
        (inv_mem (Subgroup.subset_normalClosure (Set.mem_singleton _))))
    rw [hab]
    ext w
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, h.ker_eq]
    exact ⟨fun hw => he w ▸ hC (Subgroup.mem_map_of_mem _ hw),
      fun hw => hC (Subgroup.mem_map_of_mem _ hw)⟩

/-- A product of inverses in the reverse order is the inverse of the product. -/
theorem prod_ofFn_rev_inv {G : Type*} [Group G] {n : ℕ} (f : Fin n → G) :
    (List.ofFn fun k => (f k.rev)⁻¹).prod = (List.ofFn f).prod⁻¹ := by
  simpa using prod_ofFn_conj_inv 1 f

/-- Standard generators with the members of each pair exchanged, in the reverse order. -/
theorem isStandardSurfaceGenerators_exchange (h : IsStandardSurfaceGenerators a b) :
    IsStandardSurfaceGenerators (fun i => b i.rev) fun i => a i.rev := by
  refine isStandardSurfaceGenerators_of_involutive h
    (e := FreeGroup.map fun p => (p.1.rev, p.2.rev))
    (fun w => ?_) ?_ ?_
  · rw [FreeGroup.map.comp]
    simp [Function.comp_def]
  · simp only [SurfaceWord.orientableWord, map_list_prod, List.map_ofFn, Function.comp_def,
      map_commutatorElement, FreeGroup.map.of]
    rw [← prod_ofFn_rev_inv]
    simp [commutatorElement_inv]
  · refine FreeGroup.ext_hom _ _ fun p => ?_
    obtain ⟨i, j⟩ := p
    fin_cases j <;> simp

/-- Standard generators conjugated by one element. -/
theorem isStandardSurfaceGenerators_conjugate (h : IsStandardSurfaceGenerators a b) (c : π) :
    IsStandardSurfaceGenerators (fun i => c * a i * c⁻¹) fun i => c * b i * c⁻¹ :=
  h.map (f := (MulAut.conj c).toMonoidHom) (MulAut.conj c).bijective

end ConjectureProofs.Semiclassical

end
