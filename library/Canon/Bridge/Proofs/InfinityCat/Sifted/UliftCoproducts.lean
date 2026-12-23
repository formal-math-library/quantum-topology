import Canon.Bridge.Proofs.InfinityCat.Sifted.ProductPresheaf
import Canon.InfinityCat.FiniteCoproducts
import Canon.Lemmas.InfinityCat.DiscreteCoproductCriterion
import Canon.Lemmas.InfinityCat.Transport.UliftCocone

/-!
# Finite coproducts in a larger universe

A finite discrete simplicial set of a larger universe is the lift of one of the smaller, so the
lift of a quasicategory has finite coproducts if it does, and the lift of a map that preserves
them preserves them.

See more: Lurie, *Higher topos theory*, §1.2.15.

## Main results

* `InfinityCat.HasFiniteCoproducts.ulift`, `InfinityCat.PreservesFiniteCoproducts.ulift`
-/

universe v u

open CategoryTheory Simplicial Opposite SSet
open InfinityCat.DiscreteDiagram (sset)

noncomputable section

namespace InfinityCat

/-- The lift of the discrete simplicial set on a finite ordinal is that of the larger universe. -/
def uliftSsetFinIso (n : ℕ) :
    sset (ULift.{max u v} (Fin n)) ≅ uliftFunctor.{v}.obj (sset (ULift.{u} (Fin n))) :=
  NatIso.ofComponents (F := sset (ULift.{max u v} (Fin n)))
    (fun _ => Equiv.toIso (show ULift.{max u v} (Fin n) ≃ ULift.{v} (ULift.{u} (Fin n)) from
      Equiv.ulift.trans (Equiv.ulift.trans Equiv.ulift).symm))
    (fun _ => rfl)

/-- A finite discrete simplicial set of a larger universe is the lift of one of the smaller. -/
theorem exists_iso_ulift_finite_discrete (A : SSet.{max u v}) [A.Finite] [A.HasDimensionLT 1] :
    ∃ K : SSet.{u}, ∃ (_ : K.Finite) (_ : K.HasDimensionLT 1),
      Nonempty (uliftFunctor.{v}.obj K ≅ A) := by
  obtain ⟨n, ⟨e⟩⟩ := DiscreteDiagram.exists_iso_sset_fin A
  obtain ⟨h, h'⟩ := finite_sset (ULift.{u} (Fin n))
  exact ⟨sset (ULift.{u} (Fin n)), h, h', ⟨(uliftSsetFinIso.{v, u} n).symm ≪≫ e⟩⟩

variable {X Y : SSet.{u}} [Quasicategory X]


/-- The lift of a quasicategory with finite coproducts has them. -/
theorem HasFiniteCoproducts.ulift (hX : HasFiniteCoproducts X) :
    HasFiniteCoproducts (uliftFunctor.{v}.obj X) := fun A _ _ p' => by
  obtain ⟨K, _, _, ⟨e⟩⟩ := exists_iso_ulift_finite_discrete.{v, u} A
  obtain ⟨p, hp⟩ := Ulift.fullyFaithful.{v}.map_surjective (e.hom ≫ p')
  obtain ⟨c, hc⟩ := hX K p
  obtain ⟨c', hc', hx⟩ := exists_cocone_ulift e c hp.symm
  exact ⟨c', (isColimitCocone_sset_ulift_iff hc' hx).2 hc⟩

/-- The lift of a map that preserves finite coproducts preserves them. -/
theorem PreservesFiniteCoproducts.ulift [Quasicategory Y] {F : X ⟶ Y}
    (hF : PreservesFiniteCoproducts F) :
    PreservesFiniteCoproducts (uliftFunctor.{v}.map F) := fun A _ _ p' c' hc' => by
  obtain ⟨K, _, _, ⟨e⟩⟩ := exists_iso_ulift_finite_discrete.{v, u} A
  obtain ⟨p, hp⟩ := Ulift.fullyFaithful.{v}.map_surjective (e.hom ≫ p')
  obtain ⟨c, hc, hx⟩ := exists_cocone_of_ulift e hp.symm c'
  exact (mapsToColimit_ulift_iff hc hx F).2
    (hF K p c ((isColimitCocone_sset_ulift_iff hc hx).1 hc'))

end InfinityCat

end
