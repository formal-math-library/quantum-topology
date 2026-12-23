/- The functors of the inert edges of an operad -/
import Canon.Lemmas.ComplementaryLemmas.TensorFunctor.FibreProduct
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# The functors of the inert edges of an operad

Let `p : C ⟶ O` be an `O`-monoidal ∞-category.  The functors that belong to inert edges of `O` over
the projections of `{*, 1, …, n}` to its points are jointly an equivalence, whatever set of `n`
elements numbers these points.

## Main results

* `ComplementaryLemmas.TensorFunctor.isEquivalence_pi_lift_of_inert`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComplementaryLemmas.TensorFunctor

variable {C O : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}} {p : C ⟶ O}

/-- **The functors of inert edges over the projections to the points of `{*, 1, …, n}` are jointly
an equivalence.** -/
theorem isEquivalence_pi_lift_of_inert (h : IsOMonoidal pO p) {n : ℕ} {ι : Type} (σ : ι ≃ Fin n)
    {x : O _⦋0⦌} {X : ι → O _⦋0⦌} (hx : pO.app _ x = finStarVertex n) (e : ∀ i, Edge x (X i))
    (he : ∀ i, IsInertOver pO (e i).edge ∧
      pO.app _ (e i).edge = finStarEdge (FinPointed.proj n (σ i)))
    {F : ∀ i, (fibre p x : SSet.{u}) ⟶ fibre p (X i)}
    (hF : ∀ i, IsAssociatedFunctor p (e i) (F i)) : InfinityCat.IsEquivalence (Pi.lift F) := by
  obtain ⟨G, hG, hE⟩ := exists_isEquivalence_pi_lift (X := fun j => X (σ.symm j))
    (ρ := fun j => (e (σ.symm j)).edge) h hx fun j => ⟨(he _).1, (e _).src_eq, (e _).tgt_eq, by
      rw [(he _).2, Equiv.apply_symm_apply]⟩
  have hE' := hE.of_areNaturallyEquivalent (AreNaturallyEquivalent.pi_lift fun j =>
    (hG j).areNaturallyEquivalent (isCoCartesianFibration h) rfl (hF (σ.symm j)))
  let r := Pi.reindex σ.symm fun i => (fibre p (X i) : SSet.{u})
  have hr : (Pi.lift fun j => F (σ.symm j)) ≫ r.hom = Pi.lift F := Pi.hom_ext _ _ fun i => by
    obtain ⟨j, rfl⟩ := σ.symm.surjective i
    rw [Category.assoc, Pi.reindex_hom_π, Pi.lift_π]
    exact Pi.lift_π _ _
  have : Quasicategory (∏ᶜ (fun i => (fibre p (X i) : SSet.{u})) ∘ σ.symm : SSet.{u}) := hE'.2.1
  exact hr ▸ hE'.comp (isEquivalence_of_isIso r.hom)

end ComplementaryLemmas.TensorFunctor
