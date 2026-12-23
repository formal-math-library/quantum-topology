/-
The commutator words and standard generators of the two parts of the library.
-/
import Canon.Casson.Heegaard
import Canon.Other.Proofs.CharacterVariety.GoldmanForm
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard

/-!
# Indices and words of standard generators

A family of `2 g` elements in consecutive pairs is the same as a family indexed by
`Fin g × Fin 2`; the product of the commutators of the pairs and the condition to be standard
generators correspond.

## Main definitions

* `Bridge.pairIdx`: the index of the pair and the place in it.
* `Bridge.pairBasis`: a free basis indexed in consecutive pairs.
* `Bridge.pairEquiv`: such a basis, as an isomorphism with the free group on pairs.

## Main results

* `Bridge.commutatorWord_comp_pairIdx`
* `Bridge.isStandardGenerators_iff_other`
-/

noncomputable section

open Casson.IsCassonOrientation (commutatorWord evenTerms oddTerms)
open scoped commutatorElement

namespace Bridge

variable {g : ℕ} {G H : Type*} [Group G] [Group H]

/-- The number of the pair and the place in it. -/
def pairIdx (g : ℕ) : Fin (2 * g) ≃ Fin g × Fin 2 :=
  (finCongr (mul_comm 2 g)).trans finProdFinEquiv.symm

/-- The first member of the `i`th pair. -/
theorem pairIdx_even (i : Fin g) : pairIdx g ⟨2 * i, by omega⟩ = (i, 0) := by
  refine (Equiv.eq_symm_apply _).1 (Fin.ext ?_)
  simp [pairIdx]

/-- The second member of the `i`th pair. -/
theorem pairIdx_odd (i : Fin g) : pairIdx g ⟨2 * i + 1, by omega⟩ = (i, 1) := by
  refine (Equiv.eq_symm_apply _).1 (Fin.ext ?_)
  simp [pairIdx]; omega

/-- The product of the commutators commutes with homomorphisms. -/
theorem map_commutatorWord (f : G →* H) (c : Fin (2 * g) → G) :
    f (commutatorWord c) = commutatorWord (f ∘ c) := by
  simp [commutatorWord, map_list_prod, List.map_ofFn, Function.comp_def]

/-- The product of the commutators of a family indexed in pairs. -/
theorem commutatorWord_comp_pairIdx (v : Fin g × Fin 2 → G) :
    commutatorWord (v ∘ pairIdx g) =
      FreeGroup.lift v (Canon.SurfaceWord.orientableWord g) := by
  simp [commutatorWord, Canon.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn,
    Function.comp_def, pairIdx_even, pairIdx_odd, commutatorElement_def]

/-- An isomorphism of the free group on pairs with a group, as a basis in consecutive pairs. -/
def pairBasis (θ : FreeGroup (Fin g × Fin 2) ≃* G) : FreeGroupBasis (Fin (2 * g)) G :=
  ((FreeGroupBasis.ofFreeGroup (Fin g × Fin 2)).map θ).reindex (pairIdx g).symm

/-- The values of the basis in consecutive pairs. -/
theorem pairBasis_apply (θ : FreeGroup (Fin g × Fin 2) ≃* G) (s : Fin (2 * g)) :
    pairBasis θ s = θ (FreeGroup.of (pairIdx g s)) := by
  simp [pairBasis]

/-- The product of the commutators of the basis in consecutive pairs. -/
theorem commutatorWord_pairBasis (θ : FreeGroup (Fin g × Fin 2) ≃* G) :
    commutatorWord (pairBasis θ) = θ (Canon.SurfaceWord.orientableWord g) := by
  rw [show (pairBasis θ : Fin (2 * g) → G) = (fun j => θ (FreeGroup.of j)) ∘ pairIdx g from
    funext (pairBasis_apply θ), commutatorWord_comp_pairIdx]
  exact DFunLike.congr_fun
    (FreeGroup.ext_hom (FreeGroup.lift fun j => θ (FreeGroup.of j)) θ.toMonoidHom fun j => by simp)
    _

/-- A basis in consecutive pairs, as an isomorphism of the free group on pairs with the group. -/
def pairEquiv (c : FreeGroupBasis (Fin (2 * g)) G) : FreeGroup (Fin g × Fin 2) ≃* G :=
  (c.reindex (pairIdx g)).repr.symm

/-- The values of the isomorphism on the generators. -/
theorem pairEquiv_of (c : FreeGroupBasis (Fin (2 * g)) G) (j : Fin g × Fin 2) :
    pairEquiv c (FreeGroup.of j) = c ((pairIdx g).symm j) := by
  have h : (pairEquiv c).symm (c ((pairIdx g).symm j)) = FreeGroup.of j := by
    rw [pairEquiv, MulEquiv.symm_symm, ← FreeGroupBasis.reindex_apply]
    exact FreeGroupBasis.repr_apply_coe _ j
  rw [← h, MulEquiv.apply_symm_apply]

/-- The product of the commutators of a basis is the image of the word of the surface. -/
theorem pairEquiv_orientableWord (c : FreeGroupBasis (Fin (2 * g)) G) :
    pairEquiv c (Canon.SurfaceWord.orientableWord g) = commutatorWord c := by
  have h : (c : Fin (2 * g) → G) = (fun j => c ((pairIdx g).symm j)) ∘ pairIdx g :=
    funext fun s => by simp
  rw [h, commutatorWord_comp_pairIdx]
  exact (DFunLike.congr_fun
    (FreeGroup.ext_hom (FreeGroup.lift fun j => c ((pairIdx g).symm j)) (pairEquiv c).toMonoidHom
      fun j => by simp [pairEquiv_of]) _).symm

/-- The two notions of standard generators agree. -/
theorem isStandardGenerators_iff_other {a b : Fin g → G} :
    SU2Rep.IsStandardGenerators a b ↔
      Canon.CharacterVariety.IsStandardSurfaceGenerators a b := by
  let e : Fin g ⊕ Fin g ≃ Fin g × Fin 2 :=
    { toFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
      invFun := fun p => if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
      left_inv := by rintro (i | i) <;> simp
      right_inv := fun ⟨i, k⟩ => by fin_cases k <;> simp }
  let E := FreeGroup.freeGroupCongr e
  have hlift : FreeGroup.lift (Sum.elim a b) =
      (FreeGroup.lift fun p : Fin g × Fin 2 => ![a p.1, b p.1] p.2).comp E.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun j => by rcases j with i | i <;> simp [E, e]
  have hword : E (SU2Rep.commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
      (fun j => FreeGroup.of (Sum.inr j)) g) = Canon.SurfaceWord.orientableWord g := by
    rw [SU2Rep.commutatorProd, List.take_of_length_le (by simp)]
    simp [Canon.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn, Function.comp_def,
      commutatorElement_def, E, e]
  set N := Subgroup.normalClosure {Canon.SurfaceWord.orientableWord g}
  have hker : Subgroup.normalClosure
      {SU2Rep.commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
        (fun j => FreeGroup.of (Sum.inr j)) g} = N.comap E.toMonoidHom := by
    refine Subgroup.map_injective (f := E.toMonoidHom) E.injective ?_
    refine Eq.trans ?_
      (Subgroup.map_comap_eq_self_of_surjective (f := E.toMonoidHom) E.surjective N).symm
    refine (Subgroup.map_normalClosure _ E.toMonoidHom E.surjective).trans ?_
    rw [Set.image_singleton]
    exact congrArg (fun w => Subgroup.normalClosure {w}) hword
  rw [SU2Rep.IsStandardGenerators, hlift, hker, MonoidHom.coe_comp, ← MonoidHom.comap_ker]
  refine ⟨fun ⟨hs, hk⟩ => ⟨hs.of_comp, Subgroup.comap_injective E.surjective hk⟩,
    fun ⟨hs, hk⟩ => ⟨hs.comp E.surjective, by rw [hk]⟩⟩

end Bridge
