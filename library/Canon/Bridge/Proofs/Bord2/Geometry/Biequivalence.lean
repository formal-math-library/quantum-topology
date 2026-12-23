/-
The Moore model is biequivalent to the bicategory of collared oriented bordisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedFull
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedPoints
import Canon.Bridge.Proofs.Bord2.Geometry.Functor
import Canon.Bridge.Proofs.Bord2.Geometry.Reflect
import Canon.Lemmas.Bordism.Oriented.Companions
import Canon.Other.Proofs.Category.Biequivalence

/-!
# The comparison with collared bordisms is a biequivalence

Every closed oriented 0-manifold is diffeomorphic to signed points of `ℓ²`, every collared bordism
between signed points is isomorphic to a slab, and the classes of bordisms between slabs correspond
bijectively to the 2-cells of the Moore model.

## Main results

* `Bridge.Bord2.bijective_orientedSquareClass`: the correspondence of 2-cells.
* `Bridge.Bord2.isBiequivalence_orientedSlabFunctor`.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory

noncomputable section

namespace Bridge.Bord2

open Canon BordismB Oriented Oriented.CobBicat

variable {X Y : BordismPoints ℤˣ}

/-- The 2-cells correspond to the classes of oriented bordisms between slabs. -/
theorem bijective_orientedSquareClass (M N : MooreBordism X Y) :
    Function.Bijective (orientedSquareClass (M := M) (N := N)) :=
  ⟨orientedSquareClass_injective, orientedSquareClass_surjective M N⟩

/-- Diffeomorphic oriented manifolds are equivalent objects of the bordism bicategory. -/
theorem areEquivalentObjects_of_tight {m : ℕ} {a b : CobBicat m} (φ : Tight a b) :
    AreEquivalentObjects a b :=
  ⟨(companions m).companion φ, (companions m).companion φ.symm,
    ⟨(companions m).unitIso a ≪≫ eqToIso (congrArg (companions m).companion
        (show (companions m).refl a = (companions m).trans φ φ.symm from
          ClosedOrientedManifold.OrientedDiffeo.ext fun x => (φ.symm_apply_apply x).symm)) ≪≫
      ((companions m).compIso φ φ.symm).symm⟩,
    ⟨(companions m).compIso φ.symm φ ≪≫ eqToIso (congrArg (companions m).companion
        (show (companions m).trans φ.symm φ = (companions m).refl b from
          ClosedOrientedManifold.OrientedDiffeo.ext fun x => φ.apply_symm_apply x)) ≪≫
      ((companions m).unitIso b).symm⟩⟩

/-- The comparison is an equivalence on each category of 1-morphisms. -/
theorem isEquivalence_mapFunctor_orientedSlabFunctor (X Y : BordismPoints ℤˣ) :
    (orientedSlabFunctor.mapFunctor X Y).IsEquivalence where
  faithful := ⟨fun h => orientedSquareClass_injective h⟩
  full := ⟨fun c => orientedSquareClass_surjective _ _ c⟩
  essSurj := ⟨fun W => by
    obtain ⟨M, ⟨ψ⟩⟩ := nonempty_collarDiffeo_orientedSlab W
    exact ⟨M, ⟨CobBicat.mapCyl ψ.symm⟩⟩⟩

/-- The comparison of the Moore model with collared oriented bordisms is a biequivalence. -/
theorem isBiequivalence_orientedSlabFunctor : IsBiequivalence orientedSlabFunctor where
  essSurj M := by
    obtain ⟨P, e, he⟩ := exists_points M.as
    exact ⟨P, areEquivalentObjects_of_tight ⟨e.symm, he.diffeomorph_symm⟩⟩
  isEquivalence_mapFunctor := isEquivalence_mapFunctor_orientedSlabFunctor

end Bridge.Bord2
