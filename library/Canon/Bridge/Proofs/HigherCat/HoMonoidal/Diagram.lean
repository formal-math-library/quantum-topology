import Canon.HigherCat.HoInvertible.Witnesses.EdgeClass
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Canon.Lemmas.HigherCat.LoopingPi
import Canon.HigherCat.HoMonoidal
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Other.Proofs.Category.GammaCategory

/-!
# The diagram of homotopy categories of a symmetric monoidal Segal space

The functor `fromCanonGamma` is inverse to `toCanonGamma`, and along it the homotopy categories of
the values of a symmetric monoidal Segal space form a diagram of categories over Segal's category
whose Segal functors are equivalences.

## Main definitions and results

* `HigherCat.Bridge.fromCanonGamma`, `HigherCat.Bridge.fromCanonGamma_map_toCanonGamma`
* `HigherCat.Bridge.hoGammaCategory hA`: the diagram of homotopy categories.
* `HigherCat.Bridge.pr_toCanonGamma`: its functors are those induced by the morphisms of `Γ`.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- The functor to Segal's category of pointed sets: a map defined away from the base point is
extended by the base point. -/
def fromCanonGamma : Canon.SegalGamma ⥤ SegalGamma where
  obj m := m.card
  map {m k} f := SegalGamma.ofFun fun i => (finSuccEquiv _).symm (f.toFun i)
  map_id m := SegalGamma.hom_ext (Fin.cases rfl fun i => finSuccEquiv_symm_some i)
  map_comp {m k l} f g := SegalGamma.hom_ext <| Fin.cases rfl fun i => by
    change (finSuccEquiv _).symm ((f.toFun i).bind g.toFun) =
      (Fin.cases 0 (fun j => (finSuccEquiv _).symm (g.toFun j))
        ((finSuccEquiv _).symm (f.toFun i)) : Fin (l.card + 1))
    cases f.toFun i with
    | none => rw [finSuccEquiv_symm_none]; exact finSuccEquiv_symm_none
    | some j => rw [finSuccEquiv_symm_some]; rfl

/-- The functor back undoes the one to the other form on morphisms. -/
theorem fromCanonGamma_map_toCanonGamma {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) :
    fromCanonGamma.map (toCanonGamma.map f) = f :=
  SegalGamma.hom_ext <| Fin.cases f.hom.map_point.symm fun _ => Equiv.symm_apply_apply _ _

/-- The two functors between the forms of Segal's category are inverse on morphisms. -/
theorem toCanonGamma_map_fromCanonGamma {m k : Canon.SegalGamma} (f : m ⟶ k) :
    toCanonGamma.map (fromCanonGamma.map f) = f :=
  Canon.SegalGamma.hom_ext fun i => Equiv.apply_symm_apply (finSuccEquiv k.card) (f.toFun i)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}

/-- The diagram of homotopy categories of a symmetric monoidal Segal space. -/
noncomputable def hoGammaCategory (hA : IsSymmetricMonoidal A) : Canon.GammaCategory where
  diagram :=
    { obj := fun m => Cat.of (hoCat (A.obj (fromCanonGamma.obj m)))
      map := fun f => (hoCat.map (A.map (fromCanonGamma.map f))).toCatHom
      map_id := fun m => by
        rw [fromCanonGamma.map_id, A.map_id, hoCat.map_id]
        rfl
      map_comp := fun f g => by
        rw [fromCanonGamma.map_comp, A.map_comp, hoCat.map_comp]
        rfl }
  segal m := by
    have e : ∀ β : Fin m, fromCanonGamma.map (Canon.SegalGamma.proj m β) =
        SegalGamma.segalMorphism m β := fun β => by
      rw [← toCanonGamma_map_segalMorphism]
      exact fromCanonGamma_map_toCanonGamma _
    change (Functor.pi' fun β => hoCat.map (A.map (fromCanonGamma.map _))).IsEquivalence
    simp only [e]
    exact hA.isEquivalence_hoSegalFunctor m

/-- The functors of the diagram are those induced by the morphisms of `Γ`. -/
theorem pr_toCanonGamma (hA : IsSymmetricMonoidal A) {m : ℕ}
    (f : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    (hoGammaCategory hA).pr (toCanonGamma.map f) = hoCat.map (A.map f) :=
  congrArg (fun g => hoCat.map (A.map g)) (fromCanonGamma_map_toCanonGamma f)

end HigherCat.Bridge
