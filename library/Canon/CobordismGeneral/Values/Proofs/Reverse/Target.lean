import Canon.CobordismGeneral.Values.Proofs.Reverse.Index
import Canon.CobordismGeneral.Values.Proofs.Reverse.Space

/-!
# Targets with one direction read backwards

Reading one direction backwards changes neither the levels nor the structure maps of `Γ`, and the
slices in that direction are read backwards.  So symmetric monoidal complete `n`-fold Segal
spaces are kept.

## Main definitions and results

* `CobordismGeneral.Values.revTarget i`: the direction `i` read backwards.
* `CobordismGeneral.Values.isCompleteNFoldSegal_revDirections`
* `CobordismGeneral.Values.isSymmetricMonoidalComplete_revTarget`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismGeneral.Values

/-- Functors from `Γ` to `n`-uple simplicial spaces with the direction `i` read backwards. -/
abbrev revTarget {n : ℕ} (i : Fin n) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{u} n) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :=
  (Functor.whiskeringRight SegalGamma _ _).obj
    ((Functor.whiskeringLeft _ _ SSet.{u}).obj (revDirections i).op)

variable {n : ℕ} (i : Fin n)

/-- One entry of a reversed multisimplex. -/
theorem revDirections_comp_eval (l : Fin n) :
    revDirections i ⋙ Pi.eval (fun _ : Fin n ↦ SimplexCategory) l =
      Pi.eval (fun _ : Fin n ↦ SimplexCategory) l ⋙
        if l = i then SimplexCategory.rev else 𝟭 _ := by
  by_cases h : l = i
  · subst h
    rw [if_pos rfl]
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq (revMap_self l f)
  · rw [if_neg h]
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq (revMap_of_ne i f h)

/-- A constant family read backwards is constant. -/
theorem const_comp_rev {D : Type*} [Category D] (a : SimplexCategory) :
    (Functor.const D).obj a ⋙ SimplexCategory.rev = (Functor.const D).obj a :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
    heq_of_eq (SimplexCategory.rev.map_id a)

/-- The slice in the reversed direction is read backwards. -/
theorem sliceFunctor_comp_revDirections (k : Fin n → SimplexCategory) :
    sliceFunctor i k ⋙ revDirections i = SimplexCategory.rev ⋙ sliceFunctor i k := by
  refine Functor.pi_ext _ _ fun l ↦ ?_
  rw [Functor.assoc, revDirections_comp_eval, ← Functor.assoc, Functor.assoc SimplexCategory.rev,
    sliceFunctor, Functor.pi'_eval]
  split_ifs
  · rfl
  · rfl

/-- The slices in the other directions are unchanged. -/
theorem sliceFunctor_comp_revDirections_of_ne {j : Fin n} (h : j ≠ i)
    (k : Fin n → SimplexCategory) :
    sliceFunctor j k ⋙ revDirections i = sliceFunctor j k := by
  refine Functor.pi_ext _ _ fun l ↦ ?_
  rw [Functor.assoc, revDirections_comp_eval, ← Functor.assoc, sliceFunctor, Functor.pi'_eval]
  split_ifs with hj hi hi
  · exact (h (hj.symm.trans hi)).elim
  · rfl
  · exact const_comp_rev _
  · rfl

/-- Reversing a direction commutes with freezing. -/
theorem freezeFunctor_comp_revDirections (j : Fin n) (k : Fin n → SimplexCategory) :
    freezeFunctor j k ⋙ revDirections i = revDirections i ⋙ freezeFunctor j k := by
  refine Functor.pi_ext _ _ fun l ↦ ?_
  rw [Functor.assoc, revDirections_comp_eval, ← Functor.assoc, Functor.assoc (revDirections i),
    freezeFunctor, Functor.pi'_eval]
  by_cases h₁ : l < j
  · rw [if_pos h₁]
    split_ifs
    · exact const_comp_rev _
    · rfl
  · rw [if_neg h₁]
    by_cases h₂ : l = j
    · rw [if_pos h₂]
      split_ifs
      · exact const_comp_rev _
      · rfl
    · rw [if_neg h₂, revDirections_comp_eval]

/-- The maps to the zero index are unchanged. -/
theorem revDirections_map_toZero (k : Fin n → SimplexCategory) :
    (revDirections i).map (toZero k) = toZero k :=
  funext fun _ ↦ SimplexCategory.isTerminalZero.hom_ext _ _

variable {X : NUpleSimplicialSpace.{u} n}

/-- The slice in the reversed direction. -/
theorem slice_revDirections (k : Fin n → SimplexCategory) :
    NUpleSimplicialSpace.slice ((revDirections i).op ⋙ X) i k =
      revSpace.obj (X.slice i k) :=
  congrArg (fun F : SimplexCategory ⥤ (Fin n → SimplexCategory) ↦ F.op ⋙ X)
    (sliceFunctor_comp_revDirections i k)

/-- The slices in the other directions. -/
theorem slice_revDirections_of_ne {j : Fin n} (h : j ≠ i) (k : Fin n → SimplexCategory) :
    NUpleSimplicialSpace.slice ((revDirections i).op ⋙ X) j k = X.slice j k :=
  congrArg (fun F : SimplexCategory ⥤ (Fin n → SimplexCategory) ↦ F.op ⋙ X)
    (sliceFunctor_comp_revDirections_of_ne i h k)

/-- Reversing a direction keeps the Segal conditions. -/
theorem isNUpleSegal_revDirections (h : IsNUpleSegal X) :
    IsNUpleSegal ((revDirections i).op ⋙ X) := fun j k ↦ by
  rcases eq_or_ne j i with rfl | hj
  · exact slice_revDirections (X := X) j k ▸ isSegalSpace_revSpace (h j k)
  · exact slice_revDirections_of_ne (X := X) i hj k ▸ h j k

/-- Reversing a direction keeps completeness and globularity. -/
theorem isCompleteNFoldSegal_revDirections (h : IsCompleteNFoldSegal X) :
    IsCompleteNFoldSegal ((revDirections i).op ⋙ X) := by
  obtain ⟨⟨hS, hC⟩, hK, hSat⟩ := h
  refine ⟨⟨isNUpleSegal_revDirections i hS, fun j k k' ↦ ?_⟩, fun k ↦ hK k, fun j k ↦ ?_⟩
  · change IsWeakEquivalence
      (X.map ((freezeFunctor j k ⋙ revDirections i).map (toZero k')).op)
    rw [show (freezeFunctor j k ⋙ revDirections i).map (toZero k') =
        (freezeFunctor j k).map (toZero k') from
      (eq_of_heq ((Functor.hcongr_hom (freezeFunctor_comp_revDirections i j k) (toZero k')).trans
        (heq_of_eq (congrArg (freezeFunctor j k).map (revDirections_map_toZero i k')))))]
    exact hC j k k'
  · rcases eq_or_ne j i with rfl | hj
    · exact slice_revDirections (X := X) j (zeroAfter j k) ▸
        isCompleteSegalSpace_revSpace (hSat j k)
    · exact slice_revDirections_of_ne (X := X) i hj (zeroAfter j k) ▸ hSat j k

/-- **Reversing a direction keeps symmetric monoidal complete `n`-fold Segal spaces.** -/
theorem isSymmetricMonoidalComplete_revTarget {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidalComplete ((revTarget i).obj C) :=
  have h := fun m : SegalGamma ↦ isCompleteNFoldSegal_revDirections i (hC.2 m)
  ⟨⟨fun m ↦ (h m).1, fun m k ↦ hC.1.2 m k⟩, h⟩

end CobordismGeneral.Values
