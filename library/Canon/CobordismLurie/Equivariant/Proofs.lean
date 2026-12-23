import Canon.CobordismLurie.Equivariant.Statements
import Canon.CobordismLurie.Equivariant.Proofs.Invariance
import Canon.Lemmas.CobordismLurie.Equivariant.Kan

/-!
# Equivariant maps out of free simplicial sets are homotopy invariant: proof

The equivariant maps are the sections of a Kan fibration over the orbits of the source, so they
form a Kan complex. Invariance in the target is the fibrewise trivial-fibration argument over
those orbits. The projection `EG × P → P` has an equivariant homotopy inverse, so the equivariant
maps are the homotopy fixed points of the mapping space, and invariance in the source follows
from invariance in the target.

## Main results

* `CobordismLurie.equivariantHom_homotopy_invariant_proved`: the result.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial HigherCat

namespace CobordismLurie

/-- **Equivariant maps out of free simplicial sets are homotopy invariant.**

Route: Kan-ness from `CobordismLow.fibration_orbitFst`, equivariant maps being the lifts over
orbits (`CobordismLow.isIso_orbitLift`); invariance in the target is
`CobordismLow.isWeakEquivalence_equivariantPostcomp`; the projection from the product with the
universal space has an equivariant homotopy inverse
(`Equivariant.isWeakEquivalence_precomp_snd_universalSpace`), which gives the map to homotopy
fixed points through the exponential law; invariance in the source is deduced from invariance in
the target by `HigherCat.IsWeakEquivalence.pre_app` and naturality of that map. The page cites no
result; it takes the choice of model as harmless. -/
theorem equivariantHom_homotopy_invariant_proved (G P Y : SSet.{u}) [GrpObj G] [ModObj G P]
    [ModObj G Y] [SSet.KanComplex Y] (hP : IsLevelwiseFree G P) :
    SSet.KanComplex (equivariantHom G P Y).toSSet ∧
      (∀ (Y' : SSet.{u}) [ModObj G Y'] [SSet.KanComplex Y'] (f : Y ⟶ Y') [IsModHom G f],
        IsWeakEquivalence f →
          IsWeakEquivalence (equivariantPostcompose (G := G) P f)) ∧
      (∀ (P' : SSet.{u}) [ModObj G P'], IsLevelwiseFree G P' →
        ∀ (v : P' ⟶ P) [IsModHom G v], IsWeakEquivalence v →
          IsWeakEquivalence (equivariantPrecompose (G := G) v Y)) ∧
      IsWeakEquivalence (toHomotopyFixedPointsMappingSpace G P Y) :=
  ⟨Equivariant.kanComplex_equivariantHom hP,
    fun _ _ _ f _ hf => CobordismLow.isWeakEquivalence_equivariantPostcomp hP f hf,
    fun _ _ hP' v _ hv => Equivariant.isWeakEquivalence_precompose_of_free hP hP' v hv,
    Equivariant.isWeakEquivalence_toHomotopyFixedPointsMappingSpace hP⟩

end CobordismLurie
