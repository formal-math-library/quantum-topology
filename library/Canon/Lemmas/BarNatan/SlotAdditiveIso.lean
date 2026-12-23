/-
Isomorphic functors that are additive in each slot.
-/
import Canon.Lemmas.BarNatan.MultiLift
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Isomorphic functors that are additive in each slot

Two functors on a product of categories of formal combinations, both additive in each slot, are
isomorphic as soon as they are so on the morphisms from which the combinations are formed.

## Main results

* `RefinedNotions.isSlotAdditive_comp`, `RefinedNotions.isSlotAdditive_pi_comp`: composites with additive
  functors.
* `RefinedNotions.exists_iso_of_isSlotAdditive`: the criterion.
-/

open CategoryTheory BarNatan

namespace RefinedNotions

universe v v' w w' u u' t t'

variable {ι : Type} [DecidableEq ι]

section Comp

variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  {D : ι → Type t} [∀ i, Category.{w} (D i)] [∀ i, Preadditive (D i)]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C']
  {D' : Type t'} [Category.{w'} D'] [Preadditive D']

/-- Additivity in each slot is kept if an additive functor is applied afterwards. -/
theorem isSlotAdditive_comp {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F) (G : C' ⥤ D')
    [G.Additive] : IsSlotAdditive (F ⋙ G) := fun X Y f i g h =>
  (congrArg G.map (hF X Y f i g h)).trans G.map_add

/-- Additivity in each slot is kept if additive functors are applied before. -/
theorem isSlotAdditive_pi_comp {H : (∀ i, D i) ⥤ C'} (hH : IsSlotAdditive H) (K : ∀ i, C i ⥤ D i)
    [∀ i, (K i).Additive] : IsSlotAdditive (Functor.pi K ⋙ H) := by
  intro X Y f i g h
  let f' : ∀ j, (K j).obj (X j) ⟶ (K j).obj (Y j) := fun j => (K j).map (f j)
  have key : ∀ x : X i ⟶ Y i, (Functor.pi K ⋙ H).map (Function.update f i x : X ⟶ Y) =
      H.map (X := fun j => (K j).obj (X j)) (Y := fun j => (K j).obj (Y j))
        (Function.update f' i ((K i).map x)) := fun x =>
    congrArg H.map (funext fun j => Function.apply_update (fun j (m : X j ⟶ Y j) => (K j).map m) f i
      x j)
  rw [key, key, key, (K i).map_add]
  exact hH _ _ f' i _ _

end Comp

variable [Fintype ι] {C : ι → Type u} [∀ i, Category.{v} (C i)] {E : Type u'} [Category.{v'} E]
  [Preadditive E] (r : ∀ i, HomRel (Free ℤ (C i))) [∀ i, Preadditive (Quotient (r i))]
  [∀ i, (Quotient.functor (r i)).Additive]

/-- **Functors that are additive in each slot** are isomorphic if they are so on the morphisms from
which the formal combinations are formed. -/
theorem exists_iso_of_isSlotAdditive {F H : (∀ i, Quotient (r i)) ⥤ E} (hF : IsSlotAdditive F)
    (hH : IsSlotAdditive H)
    (a : ∀ X : ∀ i, C i,
      F.obj (fun i => (Quotient.functor (r i)).obj ((Free.embedding ℤ (C i)).obj (X i))) ≅
        H.obj fun i => (Quotient.functor (r i)).obj ((Free.embedding ℤ (C i)).obj (X i)))
    (ha : ∀ {X Y : ∀ i, C i} (c : ∀ i, X i ⟶ Y i),
      F.map (X := fun i => (Quotient.functor (r i)).obj ((Free.embedding ℤ (C i)).obj (X i)))
        (Y := fun i => (Quotient.functor (r i)).obj ((Free.embedding ℤ (C i)).obj (Y i)))
        (fun i => (Quotient.functor (r i)).map ((Free.embedding ℤ (C i)).map (c i))) ≫ (a Y).hom =
      (a X).hom ≫
        H.map (X := fun i => (Quotient.functor (r i)).obj ((Free.embedding ℤ (C i)).obj (X i)))
          (Y := fun i => (Quotient.functor (r i)).obj ((Free.embedding ℤ (C i)).obj (Y i)))
          fun i => (Quotient.functor (r i)).map ((Free.embedding ℤ (C i)).map (c i))) :
    ∃ α : F ≅ H, ∀ X, α.app X = a fun i => (X i).as := by
  refine ⟨NatIso.ofComponents (fun X => a fun i => (X i).as) fun {X Y} f => ?_, fun _ => rfl⟩
  let q := fun i => ((Quotient.functor (r i)).mapAddHom (X := (Free.embedding ℤ (C i)).obj (X i).as)
    (Y := (Free.embedding ℤ (C i)).obj (Y i).as)).toIntLinearMap
  have h : ((Preadditive.rightComp _ (a fun i => (Y i).as).hom).toIntLinearMap).compMultilinearMap
        ((hF.multilinear _ _).compLinearMap q) =
      ((Preadditive.leftComp _ (a fun i => (X i).as).hom).toIntLinearMap).compMultilinearMap
        ((hH.multilinear _ _).compLinearMap q) :=
    multilinearMap_ext_embedding fun c => ha c
  have hf : f = fun i => (Quotient.functor (r i)).map
      ((Quotient.functor (r i)).preimage (X := (X i).as) (Y := (Y i).as) (f i)) :=
    funext fun i => ((Quotient.functor (r i)).map_preimage (f i)).symm
  rw [hf]
  exact congrArg (fun m => m fun i =>
    (Quotient.functor (r i)).preimage (X := (X i).as) (Y := (Y i).as) (f i)) h

end RefinedNotions
