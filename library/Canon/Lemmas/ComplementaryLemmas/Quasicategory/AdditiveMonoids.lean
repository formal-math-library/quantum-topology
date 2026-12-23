import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.SegalPowers
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Commutative monoid objects of an additive category

In an additive category the multiplication of every commutative monoid object is the addition of
morphisms. So all commutative monoid objects of its nerve are commutative groups.

## Main results

* `ComplementaryLemmas.NerveMonoids.map_fold_two`: the multiplication is the addition.
* `ComplementaryLemmas.NerveMonoids.isSegalCommGroup_of_preadditive`: commutative monoids are groups.
-/

universe u v

open CategoryTheory SSet Limits

noncomputable section

namespace ComplementaryLemmas.NerveMonoids

variable {C : Type u} [Category.{v} C] [Preadditive C] {F : FinBasedSet.Skel ⥤ C}
  (hF : ∀ n : ℕ, Nonempty (IsLimit (Fan.mk (F.obj (show FinBasedSet.Skel from n)) fun i : Fin n =>
    F.map (FinBasedSet.rho n i))))

include hF in
/-- The value at a map that forgets all points is zero. -/
theorem map_basedMap_none (m n : ℕ) :
    F.map (basedMap fun _ : Fin m => (none : Option (Fin n))) = 0 := by
  have h : F.map (basedMap fun _ : Fin m => (none : Option (Fin 0))) = 0 :=
    hom_ext_rho hF fun i => i.elim0
  rw [← zero_comp (f := F.map (basedMap (Fin.elim0 : Fin 0 → Option (Fin n)))), ← h, ← F.map_comp,
    basedMap_comp]
  rfl

include hF in
/-- **In an additive category the multiplication of a commutative monoid object is the
addition.** -/
theorem map_fold_two : F.map (FinBasedSet.fold 2) =
    F.map (FinBasedSet.rho 2 0) + F.map (FinBasedSet.rho 2 1) := by
  let s (k : Fin 2) := F.map (basedMap fun _ : Fin 1 => some k)
  have hs (k : Fin 2) (g : Fin 2 → Option (Fin 1)) :
      s k ≫ F.map (basedMap g) = F.map (basedMap fun _ => g k) := by
    rw [← F.map_comp, basedMap_comp]
    rfl
  have h1 : F.map (basedMap fun _ : Fin 1 => some (0 : Fin 1)) = 𝟙 _ := by
    rw [← F.map_id, ← basedMap_some]
    exact congrArg (fun g => F.map (basedMap g))
      (funext fun i => congrArg some (Subsingleton.elim _ _))
  have h2 (k l : Fin 2) : s k ≫ F.map (FinBasedSet.rho 2 l) = if k = l then 𝟙 _ else 0 := by
    refine (hs k fun j => if j = l then some 0 else none).trans ?_
    split_ifs
    · exact h1
    · exact map_basedMap_none hF 1 1
  have h3 : 𝟙 (F.obj (show FinBasedSet.Skel from (2 : ℕ))) =
      F.map (FinBasedSet.rho 2 0) ≫ s 0 + F.map (FinBasedSet.rho 2 1) ≫ s 1 := by
    refine hom_ext_rho hF fun i => ?_
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.id_comp, h2, h2]
    fin_cases i <;> simp
  have h4 (k : Fin 2) : s k ≫ F.map (FinBasedSet.fold 2) = 𝟙 _ := (hs k fun _ => some 0).trans h1
  rw [← Category.id_comp (F.map (FinBasedSet.fold 2)), h3, Preadditive.add_comp, Category.assoc,
    Category.assoc, h4, h4, Category.comp_id, Category.comp_id]

include hF in
/-- In an additive category a pair of points of a commutative monoid object is given by its first
member and its sum. -/
theorem nonempty_isLimit_fold_two : Nonempty (IsLimit
    (BinaryFan.mk (F.map (FinBasedSet.rho 2 0)) (F.map (FinBasedSet.fold 2)))) := by
  refine ⟨BinaryFan.IsLimit.mk _ (fun f g => tuple hF ![f, g - f])
    (fun f g => tuple_map_rho hF _ 0) (fun f g => ?_) fun f g m h0 h1 => hom_ext_rho hF fun i => ?_⟩
  · refine (congrArg (_ ≫ ·) (map_fold_two hF)).trans ((Preadditive.comp_add _ _ _ _ _ _).trans ?_)
    refine (congrArg₂ (· + ·) (tuple_map_rho hF _ 0) (tuple_map_rho hF _ 1)).trans ?_
    exact add_sub_cancel _ _
  · rw [tuple_map_rho]
    have h2 : m ≫ F.map (FinBasedSet.rho 2 0) + m ≫ F.map (FinBasedSet.rho 2 1) = g :=
      (Preadditive.comp_add _ _ _ _ _ _).symm.trans
        ((congrArg (m ≫ ·) (map_fold_two hF)).symm.trans h1)
    fin_cases i
    · exact h0
    · exact eq_sub_of_add_eq' ((congrArg (· + m ≫ F.map (FinBasedSet.rho 2 1)) h0).symm.trans h2)

/-- **In an additive category every commutative monoid object is a commutative group.** -/
theorem isSegalCommGroup_of_preadditive {M : nerve (AsSmall.{max u v} FinBasedSet.Skel) ⟶ nerve C}
    (hM : IsSegalCommMonoid M) : IsSegalCommGroup M :=
  ⟨hM, (nonempty_isLimit_fold_two fun n => ((isSegalCommMonoid_iff M).1 hM n).map
    (isLimitMapConeFanMkEquiv (functorOf M) _ _)).map fun l =>
      isLimitOfReflects (ofNerve C) ((isLimitMapConeBinaryFanEquiv (ofNerve C) _ _).symm l)⟩

end ComplementaryLemmas.NerveMonoids
