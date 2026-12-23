import Canon.CobordismProgram.Powers.Proofs.GlobularCore
import Canon.CobordismProgram.Powers.Proofs.HomSpacesExp
import Canon.HigherCat.UnderlyingEm
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.Directions
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.MappingSpaces
import Canon.TangleGeneral.Free.Proofs.Completion.Inner
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Maps out of products with walking cells in the last directions

Restriction of maps of multi-simplicial spaces along the collapse of a walking cell in the last
directions is a weak equivalence when the first of these directions of the exponential has only
invertible edges.

## Main definitions and results

* `FurtherTheorems.TangleHypothesis.tailAdjunction`
* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_precomp_tail_iff`
* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_precomp_tailCell`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace FurtherTheorems.TangleHypothesis

open Canon CobordismProgram.Powers
open Canon.MultiSimplicialSpace
open HigherCat (tailIndex zeroIndex)

variable {m k : ℕ}

/-- A map from the last entries of a multi-index, extended by the maps to zero. -/
def extendZeros {l : MultiSimplex (m + k)} {κ : MultiSimplex k} (g : (tailIndex m k).obj l ⟶ κ) :
    l ⟶ (MultiSimplex.innerIncl (zeroIndex m)).obj κ := fun j =>
  Fin.addCases (motive := fun j => l j ⟶ (MultiSimplex.innerIncl (zeroIndex m)).obj κ j)
    (fun i => SimplexCategory.const _ ⦋0⦌ 0 ≫
      eqToHom (innerIncl_obj_castAdd (zeroIndex m) κ i).symm)
    (fun i => g i ≫ eqToHom (innerIncl_obj_natAdd (zeroIndex m) κ i).symm) j

/-- The last entries of the extension. -/
theorem extendZeros_natAdd {l : MultiSimplex (m + k)} {κ : MultiSimplex k}
    (g : (tailIndex m k).obj l ⟶ κ) (i : Fin k) : extendZeros g (Fin.natAdd m i) =
      g i ≫ eqToHom (innerIncl_obj_natAdd (zeroIndex m) κ i).symm :=
  Fin.addCases_right i

/-- A map to a multi-index which begins with zeros is determined by its last entries. -/
theorem hom_innerIncl_ext {l : MultiSimplex (m + k)} {κ : MultiSimplex k}
    {f g : l ⟶ (MultiSimplex.innerIncl (zeroIndex m)).obj κ}
    (h : ∀ i, f (Fin.natAdd m i) = g (Fin.natAdd m i)) : f = g := funext fun j => by
  induction j using Fin.addCases with
  | left i =>
    have : ∀ {x : SimplexCategory}, x = ⦋0⦌ → ∀ f g : l (Fin.castAdd k i) ⟶ x, f = g := by
      rintro _ rfl f g
      exact Subsingleton.elim f g
    exact this (innerIncl_obj_castAdd _ _ _) _ _
  | right i => exact h i

/-- Going to an equal object and back changes no map. -/
theorem comp_eqToHom_comp_eqToHom {a b c d : SimplexCategory} (f : a ⟶ b) (p : b = c) (g : b ⟶ d) :
    (f ≫ eqToHom p) ≫ eqToHom p.symm ≫ g = f ≫ g := by
  subst p
  simp

variable (m k) in
/-- Forgetting the first entries of a multi-index is left adjoint to putting zeros there. -/
def tailAdjunction :
    tailIndex m k ⊣
      (MultiSimplex.innerIncl (zeroIndex m) : MultiSimplex k ⥤ MultiSimplex (m + k)) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun l κ =>
        { toFun := extendZeros
          invFun := fun h i => h (Fin.natAdd m i) ≫
            eqToHom (innerIncl_obj_natAdd (zeroIndex m) κ i)
          left_inv := fun g => funext fun i => by
            change extendZeros g (Fin.natAdd m i) ≫ _ = _
            rw [extendZeros_natAdd]
            have := comp_eqToHom_comp_eqToHom (g i)
              (innerIncl_obj_natAdd (zeroIndex m) κ i).symm (𝟙 _)
            rwa [Category.comp_id, Category.comp_id] at this
          right_inv := fun h => hom_innerIncl_ext fun i => by
            rw [extendZeros_natAdd]
            have := comp_eqToHom_comp_eqToHom (h (Fin.natAdd m i))
              (innerIncl_obj_natAdd (zeroIndex m) κ i) (𝟙 _)
            rwa [Category.comp_id, Category.comp_id] at this }
      homEquiv_naturality_left_symm := fun f g => funext fun i =>
        Category.assoc (f (Fin.natAdd m i)) (g (Fin.natAdd m i)) (eqToHom _)
      homEquiv_naturality_right := fun f g => hom_innerIncl_ext fun i => by
        change extendZeros (f ≫ g) (Fin.natAdd m i) = extendZeros f (Fin.natAdd m i) ≫ _
        rw [extendZeros_natAdd, extendZeros_natAdd, innerIncl_map_natAdd]
        exact (Category.assoc (f i) (g i) _).trans (comp_eqToHom_comp_eqToHom (f i) _ _).symm }

/-- The identification of mapping spaces by the right adjoint of a restriction is natural in the
source. -/
theorem precomp_adjointIso {I J : Type} [SmallCategory I] [SmallCategory J] {F : I ⥤ J}
    {G : (I ⥤ SSet.{0}) ⥤ (J ⥤ SSet.{0})}
    (adj : (Functor.whiskeringLeft I J SSet.{0}).obj F ⊣ G) {W W' : J ⥤ SSet.{0}} (α : W ⟶ W')
    (A : I ⥤ SSet.{0}) :
    mapSpace.precomp α (G.obj A) ≫ (mapSpace.adjointIso adj W A).hom =
      (mapSpace.adjointIso adj W' A).hom ≫ mapSpace.precomp (Functor.whiskerLeft F α) A :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun φ =>
    adj.homEquiv_naturality_left_symm _ φ

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- Maps into an injectively fibrant diagram do not distinguish equivalent factors of products. -/
theorem isWeakEquivalence_precomp_whiskerLeft_iff {J : Type} [SmallCategory J]
    {X X' W W' Z : J ⥤ SSet.{0}} {t : X ⟶ X'} (ht : IsLevelwiseWeakEquivalence t)
    (hZ : IsInjectivelyFibrant Z) (c : W ⟶ W') :
    IsWeakEquivalence (mapSpace.precomp (X ◁ c) Z) ↔
      IsWeakEquivalence (mapSpace.precomp (X' ◁ c) Z) := by
  have h : ∀ W, IsWeakEquivalence (mapSpace.precomp (t ▷ W) Z) := fun W => by
    have e : t ▷ W = (β_ X W).hom ≫ W ◁ t ≫ (β_ X' W).inv := by simp
    rw [e, precomp_comp, precomp_comp]
    have h := (isWeakEquivalence_precomp_diagramExp_iff t W Z).1
      (isWeakEquivalence_precomp_of_levelwise ht (isInjectivelyFibrant_diagramExp W hZ))
    exact canon_isWeakEquivalence_comp (canon_isWeakEquivalence_comp
      (isWeakEquivalence_precomp_hom (β_ X' W).symm Z) h) (isWeakEquivalence_precomp_hom (β_ X W) Z)
  rw [← canon_isWeakEquivalence_comp_iff_left (h W),
    ← canon_isWeakEquivalence_comp_iff_right (h W'), ← precomp_comp, ← precomp_comp,
    whisker_exchange]

/-- Restriction along the product with a map in the last directions is restriction along that map
into the part of the exponential whose first indices vanish. -/
theorem isWeakEquivalence_precomp_tail_iff {X Z : MultiSimplicialSpace.{0} (m + k)}
    {W W' : MultiSimplicialSpace.{0} k} (c : W ⟶ W') :
    IsWeakEquivalence (mapSpace.precomp (X ◁ Functor.whiskerLeft (tailIndex m k).op c) Z) ↔
      IsWeakEquivalence (mapSpace.precomp c (innerPart (diagramExp X Z) (zeroIndex m))) := by
  let adj := (tailAdjunction m k).op.whiskerLeft SSet.{0}
  have hi : ∀ W, IsWeakEquivalence (mapSpace.adjointIso adj W (diagramExp X Z)).hom :=
    fun _ => canon_isWeakEquivalence_of_isIso _
  rw [← isWeakEquivalence_precomp_diagramExp_iff,
    ← canon_isWeakEquivalence_comp_iff_right (hi W'), ← precomp_adjointIso adj c (diagramExp X Z)]
  exact canon_isWeakEquivalence_comp_iff_left (hi W)

/-- The part of an exponential whose first indices vanish is injectively fibrant. -/
theorem isInjectivelyFibrant_innerPart {Y : MultiSimplicialSpace.{0} (m + k)}
    (hY : IsInjectivelyFibrant Y) : IsInjectivelyFibrant (innerPart Y (zeroIndex m)) :=
  isInjectivelyFibrant_of_adjunction ((tailAdjunction m k).op.whiskerLeft SSet.{0}) hY

/-- **Maps out of products with walking cells in the last directions.**  Restriction along the
collapse of the cell is a weak equivalence when the last directions of the exponential are complete
and the edges in the first of them, at the indices which vanish before it, are invertible. -/
theorem isWeakEquivalence_precomp_tailCell {N : ℕ} {X Z : MultiSimplicialSpace.{0} (m + (N + 1))}
    (hZ : IsInjectivelyFibrant Z)
    (hC : ∀ i k, (MultiSimplicialSpace.direction (diagramExp X Z)
      (Fin.natAdd m i) k).IsCompleteSegalSpace)
    (h : ∀ k : MultiSimplex (m + (N + 1)), (∀ j < Fin.natAdd m 0, k j = ⦋0⦌) →
      ∀ f, (MultiSimplicialSpace.direction (diagramExp X Z) (Fin.natAdd m 0) k).IsInvertibleEdge f)
    (κ : MultiSimplex (N + 1)) :
    IsWeakEquivalence (mapSpace.precomp (X ◁ Functor.whiskerLeft (tailIndex m (N + 1)).op
      ((HigherCat.NUpleSimplicialSpace.cell.{0} (N + 1)).map (HigherCat.toZero κ))) Z) := by
  refine (isWeakEquivalence_precomp_tail_iff _).2 ?_
  refine isWeakEquivalence_precomp_cellShape_of_isInvertibleEdge (fun i k => ?_)
    (isInjectivelyFibrant_innerPart (isInjectivelyFibrant_diagramExp X hZ)) (fun k f => ?_) κ
  · rw [innerPart_direction]
    exact hC i _
  · have : ∀ f, ((innerPart (diagramExp X Z) (zeroIndex m)).direction 0 k).IsInvertibleEdge f := by
      rw [innerPart_direction]
      exact h _ fun j hj => by
        induction j using Fin.addCases with
        | left j => exact innerIncl_obj_castAdd _ _ _
        | right j => exact absurd hj (by simp [Fin.lt_def])
    exact this _

end FurtherTheorems.TangleHypothesis
