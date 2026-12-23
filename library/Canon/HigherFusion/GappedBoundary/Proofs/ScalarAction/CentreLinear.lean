/-
The functor from loops to the centre of endomorphisms carries products with scalars to multiples.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ActionMultiples
import Canon.TensorCat.DrinfeldCenter

/-!
# Linearity of the functor to the centre

The loops at the target of an arrow act on its endomorphisms, so they map to the centre of these.
If the endomorphisms are read linearly, so is this functor.

* `HigherFusion.isLinearFor_centre`: the statement.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  {u x : (C.obj (1 : ℕ)).Obj}
  {f : (NUpleSimplicialSpace.homSpace (n := 0 + 1 + 1) (C.obj (1 : ℕ)) u x).Obj}
  {Φ : Type*} [Category Φ] [MonoidalCategory Φ] [Preadditive Φ] [Linear ℂ Φ]
  [MonoidalPreadditive Φ] [MonoidalLinear ℂ Φ]
  (E : EndComparisons (NUpleSimplicialSpace.homSpace (n := 0 + 1 + 1) (C.obj (1 : ℕ)) u x) f Φ)
  {B : Type*} [Category B] [MonoidalCategory B] [BraidedCategory B]
  (LC : GridComparisons (n := 0) (C.obj (1 : ℕ)) x B) (h : (ArrowOver (n := 0 + 1) u x).Obj)
  (hh : objMap (arrowOverFst (n := 0 + 1) u x) h = f)
  (S : ℂ → ∀ {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}, (a ⟶ a) → Prop)


include hC in
/-- **The functor to the centre is linear.** Let `N` be a monoidal functor through which
composition with the loops is read, associative as an action. If the comparison of the
endomorphisms of `f` turns the products with endomorphisms of the unit of class `S z` into
`z`-multiples, so does the functor from the loops to the centre of these endomorphisms that `N`
gives. -/
theorem isLinearFor_centre (N : Φ × B ⥤ Φ) [N.Monoidal]
    (α : (sourceReading E LC h hh).realize ⋙ N ≅ (compositeReading E h hh).realize)
    (T : ActionAssociator N)
    (hE : ∀ {z : ℂ} {a} {φ : a ⟶ a}, S z φ →
      ∀ {g g' : hoCat (((C.obj (1 : ℕ)).homSpace u x).homSpace f f)} {η θ : g ⟶ g'},
        IsUnitMultiple φ η θ → E.realize.map θ = z • E.realize.map η) :
    IsLinearFor (fun z {_ _} η θ => IsMultipleBy (S z) η θ) (LC.realize ⋙ T.centre) := by
  intro z p q η θ hm
  obtain ⟨a, φ, hφ, H⟩ := hm
  refine TensorCat.DrinfeldCenter.hom_ext ?_
  exact map_eq_smul_of_isUnitMultiple hC E LC h hh N α (hE hφ) H (𝟙 (𝟙_ Φ))

end HigherFusion

end
