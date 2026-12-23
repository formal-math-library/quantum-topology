/-
The Moore model without signs is biequivalent to the bicategory of collared unoriented bordisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedUnoriented
import Canon.Bridge.Proofs.Bord2.Geometry.Reflect
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedFunctor
import Canon.Lemmas.Bordism.Unoriented.Companions
import Canon.Other.Proofs.Category.Biequivalence

/-!
# The unoriented comparison is a biequivalence

For one sign every closed 0-manifold is diffeomorphic to a set of points of `ℓ²`, every collared
bordism between such sets is isomorphic to a slab, and the classes of bordisms between slabs
correspond bijectively to the 2-cells of the Moore model.

## Main results

* `Bridge.Bord2.areEquivalentObjects_of_diffeomorph`: diffeomorphic manifolds are equivalent.
* `Bridge.Bord2.isBiequivalence_unorientedSlabFunctor`.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory

noncomputable section

namespace Bridge.Bord2

open Canon Unoriented Unoriented.CobBicat

/-- Diffeomorphic manifolds are equivalent objects of the unoriented bordism bicategory. -/
theorem areEquivalentObjects_of_diffeomorph {m : ℕ} {a b : CobBicat m} (φ : Tight a b) :
    AreEquivalentObjects a b :=
  ⟨(companions m).companion φ, (companions m).companion φ.symm,
    ⟨(companions m).unitIso a ≪≫ eqToIso (congrArg (companions m).companion
        (show (companions m).refl a = (companions m).trans φ φ.symm from
          Diffeomorph.ext fun x => (φ.symm_apply_apply x).symm)) ≪≫
      ((companions m).compIso φ φ.symm).symm⟩,
    ⟨(companions m).compIso φ.symm φ ≪≫ eqToIso (congrArg (companions m).companion
        (show (companions m).trans φ.symm φ = (companions m).refl b from
          Diffeomorph.ext fun x => φ.apply_symm_apply x)) ≪≫
      ((companions m).unitIso b).symm⟩⟩

variable {ε : Type} [InvolutiveNeg ε] [Unique ε]

/-- The unoriented comparison is an equivalence on each category of 1-morphisms. -/
theorem isEquivalence_mapFunctor_unorientedSlabFunctor (X Y : BordismPoints ε) :
    ((unorientedSlabFunctor (ε := ε)).mapFunctor X Y).IsEquivalence where
  faithful := ⟨fun h => squareClass_injective h⟩
  full := ⟨fun c => squareClass_surjective _ _ c⟩
  essSurj := ⟨fun W => by
    obtain ⟨Mo, ⟨ψ⟩⟩ := nonempty_collarDiffeo_slab W
    exact ⟨Mo, ⟨⟨Unoriented.BordismB.TwoBordism.Class.ofDiffeo ψ.symm,
      Unoriented.BordismB.TwoBordism.Class.ofDiffeo ψ.symm.symm,
      Unoriented.BordismB.TwoBordism.Class.vcomp_ofDiffeo_symm _,
      Unoriented.BordismB.TwoBordism.Class.vcomp_ofDiffeo_symm' _⟩⟩⟩⟩

/-- For one sign the comparison of the Moore model with collared unoriented bordisms is a
biequivalence. -/
theorem isBiequivalence_unorientedSlabFunctor :
    IsBiequivalence (unorientedSlabFunctor (ε := ε)) where
  essSurj M := by
    obtain ⟨P, ⟨e⟩⟩ := exists_points_of_unique ε M
    exact ⟨P, areEquivalentObjects_of_diffeomorph (a := (pointManifold P : CobBicat 0)) e.symm⟩
  isEquivalence_mapFunctor := isEquivalence_mapFunctor_unorientedSlabFunctor

end Bridge.Bord2
