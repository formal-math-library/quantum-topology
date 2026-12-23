import Canon.Bridge.Proofs.HigherCat.Morita.UpleSpaces
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Composite
import Canon.Bridge.Proofs.InfinityCat.Powers.Fibrations
import Canon.Bridge.Proofs.InfinityCat.Powers.Restrictions

/-!
# Composite algebras in the power at the corolla

The power at the corolla has a trivial fibration over the base onto the infinity-category it
comes from, so its uple space of composite algebras is linked to that of that infinity-category.

## Main results

* `HigherCat.Bridge.eqvGen_levelwiseLink_slicePower_corolla`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace HigherCat.Bridge

variable {n : ℕ} {C C' : SSet.{u}} {p : C ⟶ NDelta.{u} n} {q : C' ⟶ NDelta.{u} n}

/-- A trivial fibration over the base links the uple spaces of composite algebras. -/
theorem eqvGen_levelwiseLink_of_rlp [SSet.InnerFibration p] [SSet.InnerFibration q]
    {e : C' ⟶ C} (he : e ≫ p = q) (te : (MorphismProperty.monomorphisms SSet.{u}).rlp e)
    (h : PredStable q (DeltaAlg.IsComposite q)) {Y₀ : NUpleSimplicialSpace.{u} (n + 1)}
    (hY₀ : IsAlgUple p Y₀) : Relation.EqvGen LevelwiseLink (predUple h) Y₀ := by
  have hc : ∀ I (M : NDelta.over.{u} I ⟶ C'), M ≫ q = NDelta.overProj.{u} I →
      (DeltaAlg.IsComposite q I M ↔ DeltaAlg.IsComposite p I (M ≫ e)) := fun I M _ => by
    subst he
    exact DeltaAlg.isComposite_comp_iff_of_rlp te p I M
  have hp := predStable_of_rlp te he h hc
  obtain ⟨i⟩ := nonempty_iso_predUple hp hY₀
  exact .trans _ (predUple hp) _ (.rel _ _ (levelwiseLink_predUple_of_rlp te he h hp hc))
    (.rel _ _ (levelwiseLink_of_iso (kanComplex_predUple_obj hp) i.symm))

/-- The composite algebras of the power at the corolla are linked to those of the restriction to
the first tensor products. -/
theorem eqvGen_levelwiseLink_slicePower_corolla [SSet.InnerFibration p] {m : ℕ} {T : SSet.{u}}
    {p' : T ⟶ NDelta.{u} (n + m)} (hp' : IsCoCartesianFibration p')
    (hres : IsDeltaRestriction (Fin.castAddEmb m) p' p)
    (h : PredStable (slicePower.proj n p' fun _ : Fin m => ⦋1⦌)
      (DeltaAlg.IsComposite (slicePower.proj n p' fun _ : Fin m => ⦋1⦌)))
    {Y₀ : NUpleSimplicialSpace.{u} (n + 1)} (hY₀ : IsAlgUple p Y₀) :
    Relation.EqvGen LevelwiseLink (predUple h) Y₀ := by
  obtain ⟨e, he, te⟩ := exists_trivialFibration_slicePower_corolla p' hp' hres
  have : SSet.InnerFibration (slicePower.proj n p' fun _ : Fin m => ⦋1⦌) :=
    (isCoCartesianFibration_slicePower_proj hp' _).1
  exact eqvGen_levelwiseLink_of_rlp he te h hY₀

end HigherCat.Bridge
