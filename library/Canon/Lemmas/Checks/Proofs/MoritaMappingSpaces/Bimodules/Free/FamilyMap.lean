import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.ShapeFamilies

/-!
# Single families

A family on a simplicial set `S` over the interval, at one object of `Δᵐ`, is a map on `S`.

## Main definitions and results

* `Checks.MoritaMapping.familyMap`: the map of a family
* `Checks.MoritaMapping.exists_familyMap`: maps that are families
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C S T : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}
  {π : S ⟶ interval.{u}} {M : Set (S _⦋1⦌)}

/-- The map of a family. -/
def familyMap (l : (shapeFamilies p A B π M : SSet.{u}) _⦋0⦌) : S ⟶ C :=
  lift (𝟙 S) (SSet.const l) ≫ shapeMap (𝟙 _)

theorem familyMap_app (g : T ⟶ (shapeFamilies p A B π M : SSet.{u})) (t : T _⦋0⦌) :
    familyMap (g.app _ t) = lift (𝟙 S) (SSet.const t) ≫ shapeMap g := by
  conv_rhs => rw [← Category.comp_id g, shapeMap_precomp]
  rw [familyMap, lift_whiskerLeft_assoc, SSet.const_comp]

theorem familyMap_comp (l : (shapeFamilies p A B π M : SSet.{u}) _⦋0⦌) :
    familyMap l ≫ p = lift π (SSet.const ((shapeFamilies.proj p A B π M).app _ l)) ≫
      intervalBase.{u} m := by
  rw [familyMap, Category.assoc, shapeMap_comp, Category.id_comp, ← Category.assoc, lift_map,
    Category.id_comp, SSet.const_comp]

theorem endPart_familyMap (l : (shapeFamilies p A B π M : SSet.{u}) _⦋0⦌) (v : Fin 2) :
    (endPart π v).ι ≫ familyMap l =
      lift (endPart.base π v) (SSet.const ((shapeFamilies.proj p A B π M).app _ l)) ≫
        inv (NDelta.split.{u} m) ≫ ![A, B] v := by
  have h : (endPart π v).ι ≫ lift (𝟙 S) (SSet.const l) =
      lift (𝟙 _) (SSet.const l) ≫ (endPart π v).ι ▷ _ := rfl
  rw [familyMap, ← Category.assoc, h, Category.assoc, endPart_shapeMap, Category.id_comp,
    ← Category.assoc, lift_map, Category.id_comp, SSet.const_comp]

theorem isCoCartesianEdge_familyMap (l : (shapeFamilies p A B π M : SSet.{u}) _⦋0⦌) {e : S _⦋1⦌}
    (he : e ∈ M) : IsCoCartesianEdge p ((familyMap l).app _ e) := by
  refine (congrArg (fun t => IsCoCartesianEdge p ((shapeMap (𝟙 _)).app _ (e, t))) ?_).mpr
    (isCoCartesianEdge_shapeMap (𝟙 (shapeFamilies p A B π M : SSet.{u})) he l)
  exact InfinityCat.const_app_one l e

theorem familyMap_ext {l l' : (shapeFamilies p A B π M : SSet.{u}) _⦋0⦌}
    (h : familyMap l = familyMap l')
    (h' : (shapeFamilies.proj p A B π M).app _ l = (shapeFamilies.proj p A B π M).app _ l') :
    l = l' := by
  have key (x : (shapeFamilies p A B π M : SSet.{u}) _⦋0⦌) :
      shapeMap (SSet.const (X := Δ[0]) x) = fst _ _ ≫ familyMap x := by
    rw [familyMap, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const,
      ← Category.comp_id (SSet.const x), shapeMap_precomp]
    rfl
  rw [← SSet.yonedaEquiv_const l, ← SSet.yonedaEquiv_const l']
  refine congrArg SSet.yonedaEquiv (hom_shapeFamilies_ext ?_ ?_)
  · rw [key, key, h]
  · rw [SSet.const_comp, SSet.const_comp, h']

/-- **Maps that are families.** -/
theorem exists_familyMap (F : S ⟶ C) (J : (NDelta.{u} m) _⦋0⦌)
    (h : F ≫ p = lift π (SSet.const J) ≫ intervalBase.{u} m)
    (hv : ∀ v : Fin 2, (endPart π v).ι ≫ F =
      lift (endPart.base π v) (SSet.const J) ≫ inv (NDelta.split.{u} m) ≫ ![A, B] v)
    (he : ∀ e ∈ M, IsCoCartesianEdge p (F.app _ e)) :
    ∃ l : (shapeFamilies p A B π M : SSet.{u}) _⦋0⦌,
      familyMap l = F ∧ (shapeFamilies.proj p A B π M).app _ l = J := by
  obtain ⟨g, hg, hgJ⟩ := exists_shapeMap (A := A) (B := B) (π := π) (M := M) (T := Δ[0])
    (fst _ _ ≫ F) (SSet.const J)
    (by
      rw [Category.assoc, h]
      rfl)
    (fun v => by
      rw [whiskerRight_fst_assoc, hv]
      rfl)
    fun e hi _ => he e hi
  refine ⟨SSet.yonedaEquiv g, ?_, ?_⟩
  · refine (familyMap_app g _).trans ?_
    rw [hg, lift_fst_assoc, Category.id_comp]
  · rw [← SSet.yonedaEquiv_comp, hgJ, SSet.yonedaEquiv_const]

end Checks.MoritaMapping

end
