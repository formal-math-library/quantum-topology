import Canon.Bridge.Proofs.IntegralTransform.Surface.TupleFold
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleMapFunctor
import Canon.Lemmas.IntegralTransform.Surface.IteratedFibreProduct

/-!
# Base change over one target entry for perfect stacks

Let `F` compute sheaves.  A square of families of perfect stacks over one target that is an
iterated fibre product keeps universal arrows: it changes the base along one entry at a time,
where base change and the projection formula hold (Ben-Zvi, Francis and Nadler, Proposition 3.10).
The same holds, with the right adjoints and the projection formula, for the tuples in a category
of perfect stacks.

## Main results

* `DerivedGeometry.Prestack.TupleComparison.keepsHomUniversal_of_isIteratedFibreProduct`
* `DerivedGeometry.Prestack.TupleComparison.isEntrywise_mapFunctor`, with
  `entryHasRightAdjoint_mapFunctor`, `keepsFoldLeft_mapFunctor`, `keepsFoldRight_mapFunctor` and
  `keepsHomUniversal_mapFunctor`: tuples in a category of perfect stacks.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat Limits
open InfinityCat.PointedTuple InfinityCat.SymmetricMonoidalInfinityCategory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The stacks of a tuple and its target are perfect and the square is an iterated fibre product,
so it is an iterated base change for a functor that computes sheaves. -/
theorem TupleComparison.isIteratedBaseChange {F : PointedTuple (Prestack k) ⥤ SSet.{u + 1}}
    (T : TupleComparison F) {n : ℕ} : ∀ {A A' : Fin n → Prestack k} (b : ∀ i, A' i ⟶ A i)
      {W W' : Prestack k} (q : W' ⟶ W) (f : ∀ i, W ⟶ A i) (f' : ∀ i, W' ⟶ A' i),
      (∀ i, IsPerfectQC (A i)) → (∀ i, IsPerfectQC (A' i)) → IsPerfectQC W → IsPerfectQC W' →
        IsIteratedFibreProduct b q f f' → IsIteratedBaseChange F b q f f' := by
  have := animatedAlgebras.quasicategory k
  have := (isCoCartesianFamily_simplicialModuleFamilyProj k).1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  induction n with
  | zero => exact fun b W W' q f f' _ _ _ _ h => .nil b q f f' (T.isEquivalence_entryMap q h)
  | succ n ih =>
    intro A A' b W W' q f f' hA hA' hW hW' h
    obtain ⟨hw, hrest⟩ := h
    have hW₁ := isPerfectQC_fibreProduct hW (hA 0) (hA' 0) (f 0) (b 0)
    exact .cons b q f f' (fibreProduct.fst (f 0) (b 0)) (fibreProduct.lift q (f' 0) hw)
      (fibreProduct.toPathReplacement (f 0) (b 0)) (pathReplacement.proj (b 0))
      (pathReplacement.incl (b 0)) (fibreProduct.lift_fst q (f' 0) hw)
      (pathReplacement.incl_proj (b 0)) (fibreProduct.toPathReplacement_proj (f 0) (b 0))
      (fibreProduct.lift_comp_toPathReplacement q (f' 0) hw)
      (T.isEquivalence_entryMap _ (isEquivalence_underlyingMap_qcPullback _
        fun x => pathReplacement.isWeakEquivalence_fibre_incl (b 0) x))
      (T.keepsHomUniversal_fibreProduct (b 0) (f 0) (hA 0) (hA' 0) hW)
      (T.keepsFoldLeft _ hW₁ hW) (T.keepsFoldRight _ hW' hW₁)
      (ih _ _ _ _ (fun i => hA i.succ) (fun i => hA' i.succ) hW₁ hW' hrest)

namespace TupleComparison

variable {F : PointedTuple (Prestack k) ⥤ SSet.{u + 1}} (T : TupleComparison F)

include T

/-- **An iterated fibre product of perfect stacks keeps universal arrows.** -/
theorem keepsHomUniversal_of_isIteratedFibreProduct {n : ℕ} {A A' : Fin n → Prestack k}
    {b : ∀ i, A' i ⟶ A i} {W W' : Prestack k} {q : W' ⟶ W} {f : ∀ i, W ⟶ A i}
    {f' : ∀ i, W' ⟶ A' i} (hA : ∀ i, IsPerfectQC (A i)) (hA' : ∀ i, IsPerfectQC (A' i))
    (hW : IsPerfectQC W) (hW' : IsPerfectQC W') (hw : ∀ i, f' i ≫ b i = q ≫ f i)
    (h : IsIteratedFibreProduct b q f f') :
    KeepsHomUniversal (F.map (entries b)) (entryMap F q) (F.map (collapse f))
      (F.map (collapse f')) :=
  (T.isIteratedBaseChange b q f f' hA hA' hW hW' h).keepsHomUniversal T.isEntrywise hw
    fun i => T.entryHasRightAdjoint (b i) (hA' i) (hA i)

variable {C : Type (u + 2)} [Category.{u + 1} C] (U : C ⥤ Prestack k)

/-- A functor that computes sheaves is entrywise on tuples in a category of stacks. -/
theorem isEntrywise_mapFunctor : IsEntrywise (mapFunctor U ⋙ F) := by
  refine ⟨fun X => T.quasicategory _, fun X => ?_⟩
  have h := T.components ((mapFunctor U).obj X)
  refine (congrArg InfinityCat.IsEquivalence ?_).mpr h
  refine congrArg Pi.lift (funext fun i => ?_)
  exact congrArg F.map (mapFunctor_map_inert U X i)

variable (hU : ∀ Y, IsPerfectQC (U.obj Y))

include hU

/-- Between perfect stacks the maps of one entry have right adjoints. -/
theorem entryHasRightAdjoint_mapFunctor {A' A : C} (g : A' ⟶ A) :
    (T.isEntrywise_mapFunctor U).EntryHasRightAdjoint g :=
  T.entryHasRightAdjoint (U.map g) (hU A') (hU A)

/-- The projection formula in the first factor, for tuples of perfect stacks. -/
theorem keepsFoldLeft_mapFunctor {W' W : C} (q : W' ⟶ W) :
    KeepsFoldLeft (mapFunctor U ⋙ F) q := by
  have h := T.keepsHomUniversal_entries_fold (U.map q) (hU W') (hU W)
    (P := fun i => U.obj (![W', W] i))
    (fun i => U.map (pairFamily (P := ![W', W]) (Q := fun _ => W) q (𝟙 W) i))
    (fun i => U.map (pairFamily (P := fun _ => W') (Q := ![W', W]) (𝟙 W') q i))
    (fun i => (U.map_comp _ _).symm.trans (congrArg U.map
      (Fin.forall_fin_two (p := fun i => pairFamily (P := fun _ => W') (Q := ![W', W]) (𝟙 W') q i ≫
        pairFamily (P := ![W', W]) (Q := fun _ => W) q (𝟙 W) i = q).2
          ⟨Category.id_comp q, Category.comp_id q⟩ i)))
    (i₀ := 0) (i₁ := 1) (by decide)
    (by
      change KeepsHomUniversal (entryMap F (U.map q)) _ _ (entryMap F (U.map (𝟙 W')))
      rw [U.map_id]
      exact keepsHomUniversal_entryMap_id (U.map q))
    (by
      have := T.quasicategory
      change InfinityCat.IsEquivalence (entryMap F (U.map (𝟙 W)))
      exact isEquivalence_of_isIso _)
  rw [KeepsFoldLeft, Functor.comp_map, Functor.comp_map, Functor.comp_map,
    mapFunctor_map_entries, mapFunctor_map_collapse, mapFunctor_map_collapse]
  simp only [U.map_id] at h ⊢
  exact h

/-- The projection formula in the second factor, for tuples of perfect stacks. -/
theorem keepsFoldRight_mapFunctor {W' W : C} (q : W' ⟶ W) :
    KeepsFoldRight (mapFunctor U ⋙ F) q := by
  have h := T.keepsHomUniversal_entries_fold (U.map q) (hU W') (hU W)
    (P := fun i => U.obj (![W, W'] i))
    (fun i => U.map (pairFamily (P := ![W, W']) (Q := fun _ => W) (𝟙 W) q i))
    (fun i => U.map (pairFamily (P := fun _ => W') (Q := ![W, W']) q (𝟙 W') i))
    (fun i => (U.map_comp _ _).symm.trans (congrArg U.map
      (Fin.forall_fin_two (p := fun i => pairFamily (P := fun _ => W') (Q := ![W, W']) q (𝟙 W') i ≫
        pairFamily (P := ![W, W']) (Q := fun _ => W) (𝟙 W) q i = q).2
          ⟨Category.comp_id q, Category.id_comp q⟩ i)))
    (i₀ := 1) (i₁ := 0) (by decide)
    (by
      change KeepsHomUniversal (entryMap F (U.map q)) _ _ (entryMap F (U.map (𝟙 W')))
      rw [U.map_id]
      exact keepsHomUniversal_entryMap_id (U.map q))
    (by
      have := T.quasicategory
      change InfinityCat.IsEquivalence (entryMap F (U.map (𝟙 W)))
      exact isEquivalence_of_isIso _)
  rw [KeepsFoldRight, Functor.comp_map, Functor.comp_map, Functor.comp_map,
    mapFunctor_map_entries, mapFunctor_map_collapse, mapFunctor_map_collapse]
  simp only [U.map_id] at h ⊢
  exact h

/-- **An iterated fibre product in a category of perfect stacks keeps universal arrows.** -/
theorem keepsHomUniversal_mapFunctor {n : ℕ} {A A' : Fin n → C} {b : ∀ i, A' i ⟶ A i} {W W' : C}
    {q : W' ⟶ W} {f : ∀ i, W ⟶ A i} {f' : ∀ i, W' ⟶ A' i} (hw : ∀ i, f' i ≫ b i = q ≫ f i)
    (h : IsIteratedFibreProduct (fun i => U.map (b i)) (U.map q) (fun i => U.map (f i))
      fun i => U.map (f' i)) :
    KeepsHomUniversal ((mapFunctor U ⋙ F).map (entries b)) (entryMap (mapFunctor U ⋙ F) q)
      ((mapFunctor U ⋙ F).map (collapse f)) ((mapFunctor U ⋙ F).map (collapse f')) := by
  have h' := T.keepsHomUniversal_of_isIteratedFibreProduct (fun i => hU (A i))
    (fun i => hU (A' i)) (hU W) (hU W')
    (fun i => (U.map_comp _ _).symm.trans ((congrArg U.map (hw i)).trans (U.map_comp _ _))) h
  rw [Functor.comp_map, Functor.comp_map, Functor.comp_map, mapFunctor_map_entries]
  exact h'

end TupleComparison

end DerivedGeometry.Prestack
