import Canon.Bridge.Proofs.HigherCat.Morita.Reindexing
import Canon.Bridge.Proofs.HigherCat.Morita.UpleExists
import Canon.Bridge.Proofs.InfinityCat.Directions.Invariance
import Canon.Bridge.Proofs.InfinityCat.Rectification.Diagram

/-!
# The uple spaces of composite algebras of a straightened fibration

The span of trivial fibrations from an infinity-category with compatible tensor products to the
relative nerve of its straightening gives, with good relative tensor products in one direction,
goodness in every direction and uple Segal spaces of composite algebras.

## Main results

* `HigherCat.Bridge.exists_isAlgUple_isNUpleSegal_of_straighten_span`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open Canon (MultiSimplex relativeNerve)

namespace HigherCat.Bridge

variable {n : ℕ} {C E : SSet.{u}} {p : C ⟶ NDelta.{u} n} {φ : E ⟶ C}
  {ψ : E ⟶ relativeNerve (Rectification.straighten (I := (DeltaN.{u} n)ᵒᵖ) p)}

/-- A span of trivial fibrations to the relative nerve of the straightening, with goodness in a
direction being the existence of bar colimits there, gives from goodness in one direction the
uple Segal spaces of composite algebras. -/
theorem exists_isAlgUple_isNUpleSegal_of_straighten_span (hp : IsDeltaMonoidal n p) (hn : 1 ≤ n)
    (hbase : φ ≫ p = ψ ≫ Rectification.relativeNerveBase _)
    (tφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    (tψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ)
    (hgood : ∀ (j : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase (Rectification.enMonoidal hp).diagram) j r →
        (HasGoodRelativeTensorProducts r ↔ Canon.HasBarColimits
          ((MultiSimplex.lineThrough j).op ⋙ (Rectification.enMonoidal hp).diagram)))
    (k : Fin n) {W : SSet.{u}} (r : W ⟶ NDelta.{u} 1) (hr : IsUnderlyingMonoidal p k r)
    (hg : HasGoodRelativeTensorProducts r) :
    (∀ Y : NUpleSimplicialSpace.{u} (n + 1), IsAlgUple p Y → IsNUpleSegal Y) ∧
    (∀ (j : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p j r → HasGoodRelativeTensorProducts r) ∧
    ∃ Y₀ : NUpleSimplicialSpace.{u} (n + 1), IsAlgUple p Y₀ ∧
      (∀ K, SSet.KanComplex (Y₀.obj K)) ∧
      Relation.EqvGen LevelwiseLink Y₀ (Rectification.enMonoidal hp).moritaUple :=
  have := hp
  exists_isAlgUple_isNUpleSegal_of_rectification (φ := φ) (ψ := ψ ≫ (reindexIso _).inv)
    (Rectification.enMonoidal hp) hn
    (hbase.trans (comp_reindexIso_inv_diagramBase _ ψ).symm) tφ
    (rlp_comp_reindexIso_inv _ tψ)
    (fun i j => ((Rectification.enMonoidal hp).hasBarColimits_lineThrough_iff i j).1)
    hgood k r hr hg

end HigherCat.Bridge
