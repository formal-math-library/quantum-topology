import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedNerveSegal

/-!
# The category inside the homotopy category of its ordered nerve

Forgetting the 2-morphisms of the nerve of a category with ordered hom-sets leaves the
classification diagram of its chains of length zero, so its homotopy category is the category.

## Main definitions and results

* `CobordismProgram.HalfDualizableTarget.orderedHoFunctor C`: the functor, full, faithful and
  bijective on objects.
* `CobordismProgram.HalfDualizableTarget.orderedHoFunctor_comp_map`: it commutes with the
  monotone functors.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismProgram.HalfDualizableTarget

/-- A morphism as a chain of length zero. -/
def singleChain (C : OrderedCat) : C ⥤ ChainCat C ⦋0⦌ where
  obj X := ⟨X⟩
  map f := OrderHom.const _ f

instance (C : OrderedCat) : (singleChain C).Faithful :=
  ⟨fun h => congrArg (fun g => entries g 0) h⟩

instance (C : OrderedCat) : (singleChain C).Full :=
  ⟨fun g => ⟨entries g 0, ChainCat.hom_ext fun t => congrArg (entries g)
    (Subsingleton.elim (α := Fin 1) 0 t)⟩⟩

/-- **The functor to the homotopy category of the ordered nerve**: an object goes to its point,
a morphism to the class of the edge of its chain of length zero. -/
noncomputable def orderedHoFunctor (C : OrderedCat) :
    C ⥤ hoCat ((truncation 1 1).obj (orderedNerve.obj C)) :=
  singleChain C ⋙ classHoFunctor (ChainCat C ⦋0⦌)

instance (C : OrderedCat) : (orderedHoFunctor C).Full :=
  inferInstanceAs (singleChain C ⋙ classHoFunctor (ChainCat C ⦋0⦌)).Full

instance (C : OrderedCat) : (orderedHoFunctor C).Faithful :=
  inferInstanceAs (singleChain C ⋙ classHoFunctor (ChainCat C ⦋0⦌)).Faithful

/-- The functor is bijective on objects. -/
theorem orderedHoFunctor_obj_bijective (C : OrderedCat) :
    Function.Bijective (orderedHoFunctor C).obj :=
  (classHoFunctor_obj_bijective (ChainCat C ⦋0⦌)).comp
    (f := fun X : C => (⟨X⟩ : ChainCat C ⦋0⦌)) ⟨fun _ _ h => congrArg ChainCat.obj h,
      fun X => ⟨X.obj, rfl⟩⟩

/-- **The functors commute with the maps of monotone functors.** -/
theorem orderedHoFunctor_comp_map {C D : OrderedCat} (F : C ⟶ D) :
    orderedHoFunctor C ⋙ hoCat.map ((truncation 1 1).map (orderedNerve.map F)) =
      F.functor ⋙ orderedHoFunctor D :=
  (Functor.assoc _ _ _).trans ((congrArg (singleChain C ⋙ ·)
    (classHoFunctor_comp_map (ChainCat.map F ⦋0⦌))).trans
      ((Functor.assoc _ _ _).symm.trans ((congrArg (· ⋙ classHoFunctor (ChainCat D ⦋0⦌))
        (show singleChain C ⋙ ChainCat.map F ⦋0⦌ = F.functor ⋙ singleChain D from rfl)).trans
          (Functor.assoc _ _ _))))

end CobordismProgram.HalfDualizableTarget
