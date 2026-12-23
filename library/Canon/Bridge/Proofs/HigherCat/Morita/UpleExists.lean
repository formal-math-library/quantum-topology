import Canon.Bridge.Proofs.HigherCat.Morita.UpleSegal
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Composite

/-!
# Uple Segal spaces of composite algebras from a rectification

The composite algebras of the relative nerve of an `E_n`-monoidal quasicategory are the
composite sections, so for an infinity-category with compatible tensor products joined to it by
trivial fibrations over the base, good relative tensor products in one direction make the spaces
of composite algebras uple Segal spaces.

## Main results

* `HigherCat.Bridge.exists_isAlgUple_isNUpleSegal_of_rectification`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open Canon (MultiSimplex relativeNerve)

namespace HigherCat.Bridge

variable {n : ℕ} {C E : SSet.{u}} {p : C ⟶ NDelta.{u} n} [IsDeltaMonoidal n p]
  (D : Canon.EnMonoidalQuasicategory.{u} n) {φ : E ⟶ C} {ψ : E ⟶ relativeNerve D.diagram}

/-- For a rectification in which goodness in a direction is the existence of bar colimits there,
and bar colimits in one direction give them in all, good relative tensor products in one
direction give the uple Segal spaces of composite algebras and goodness in every direction. -/
theorem exists_isAlgUple_isNUpleSegal_of_rectification (hn : 1 ≤ n)
    (hbase : φ ≫ p = ψ ≫ diagramBase D.diagram)
    (tφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    (tψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ)
    (hdir : ∀ i j : Fin n,
      Canon.HasBarColimits ((MultiSimplex.lineThrough i).op ⋙ D.diagram) →
        Canon.HasBarColimits ((MultiSimplex.lineThrough j).op ⋙ D.diagram))
    (hgood : ∀ (j : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase D.diagram) j r →
        (HasGoodRelativeTensorProducts r ↔
          Canon.HasBarColimits ((MultiSimplex.lineThrough j).op ⋙ D.diagram)))
    (k : Fin n) {W : SSet.{u}} (r : W ⟶ NDelta.{u} 1) (hr : IsUnderlyingMonoidal p k r)
    (hg : HasGoodRelativeTensorProducts r) :
    (∀ Y : NUpleSimplicialSpace.{u} (n + 1), IsAlgUple p Y → IsNUpleSegal Y) ∧
    (∀ (j : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p j r → HasGoodRelativeTensorProducts r) ∧
    ∃ Y₀ : NUpleSimplicialSpace.{u} (n + 1), IsAlgUple p Y₀ ∧
      (∀ K, SSet.KanComplex (Y₀.obj K)) ∧ Relation.EqvGen LevelwiseLink Y₀ D.moritaUple := by
  have : SSet.InnerFibration p :=
    (IsDeltaMonoidal.isCoCartesianFibration (n := n) (p := p)).1
  have hq : IsDeltaMonoidal n (φ ≫ p) :=
    (isDeltaMonoidal_comp_iff_of_rlp tφ p).2 inferInstance
  rw [hbase] at hq
  have := (isDeltaMonoidal_comp_iff_of_rlp tψ (diagramBase D.diagram)).1 hq
  have := D.isQuasicategory
  exact exists_isAlgUple_isNUpleSegal D hn hbase tφ tψ hdir hgood
    (fun I s => ⟨fun h => ⟨h.2.1, (DeltaAlg.isComposite_sectionAlg_iff s h.2.1).1 h⟩,
      fun h => (DeltaAlg.isComposite_sectionAlg_iff s h.1).2 h.2⟩) k r hr hg

end HigherCat.Bridge
