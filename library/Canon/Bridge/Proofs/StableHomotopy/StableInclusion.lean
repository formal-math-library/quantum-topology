/-
The leg of the stable span into the stable equivariant Madsen–Tillmann spectrum.
-/
import Canon.Bridge.Proofs.StableHomotopy.JoinColimit
import Canon.Bridge.Proofs.StableHomotopy.StageSquares
import Canon.Lemmas.StableHomotopy.StabilisationColimit
import Canon.Lemmas.StableHomotopy.StageEmbeddings

/-!
# The leg of the stable span into `MTH^β` in the tower over the joins

In the tower over the joins of the groups themselves the leg of the stable span is on each stage
the map of the splitting. The spaces of this tower are T1 and its maps closed embeddings.

## Main statement

* `SymmetryType.Stabilization.ReflectionLift.colimitIncl_incl_joinColimitIso_inv`
-/

noncomputable section

open CategoryTheory Matrix StiefelThom Topology

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The action on the join of the group itself with signs is continuous. -/
theorem continuous_smul_joinWithSigns (k : ℕ) :
    Continuous fun p : T.extendedGroup k ×
      ReflectionJoin (sign (T.extendedRep k)) (MonoidHom.id (T.extendedGroup k)) => p.1 • p.2 := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_fst.smul (continuous_fst.comp continuous_snd)
  · exact ((continuous_fst.comp (T.continuous_extendedHom k)).comp continuous_fst).mul
      (continuous_snd.comp continuous_snd)

/-- The spaces of the tower over the joins of the groups themselves are T1. -/
theorem t1Space_joinSuspension_space (k q : ℕ) :
    T1Space ((GSpectrum.madsenTillmannSuspension (T.extendedRep k)).space q) := by
  have : T2Space (MilnorJoin.Point (T.extendedGroup k)) := MilnorJoin.t2Space_point
  have : T2Space (ReflectionJoin (sign (T.extendedRep k)) (MonoidHom.id (T.extendedGroup k))) :=
    inferInstanceAs (T2Space (MilnorJoin.Point (T.extendedGroup k) × ℤˣ))
  exact Space.t1Space (continuous_snd.comp (T.continuous_extendedHom k))
    (T.continuous_smul_joinWithSigns k)

/-- The maps of the tower over the joins of the groups themselves are closed embeddings. -/
theorem isClosedEmbedding_joinStabilization_app (k q : ℕ) :
    IsClosedEmbedding (SequentialSpectrum.Hom.app (T.joinStabilization k).hom q) := by
  have hι : IsClosedEmbedding (MilnorJoin.mapFun (T.extendedEmbedding k).toMonoidHom) :=
    MilnorJoin.isClosedEmbedding_mapFun
      ((T.continuous_extendedIncl k).isClosedEmbedding (T.extendedIncl_injective k))
  have hf : IsClosedEmbedding (ReflectionJoin.map (sign (T.extendedRep k))
      (MonoidHom.id (T.extendedGroup k)) (sign (T.extendedRep (k + 1)))
      (MonoidHom.id (T.extendedGroup (k + 1))) (T.extendedEmbedding k).toMonoidHom) :=
    hι.prodMap IsClosedEmbedding.id
  exact Space.isClosedEmbedding_stab (ρ := rotation (T.extendedRep k))
    (ρ' := rotation (T.extendedRep (k + 1))) (φ := T.extendedIncl k) (fun _ => rfl)
    (ReflectionJoin.map_smul (φ₁ := MonoidHom.id (T.extendedGroup k))
      (φ₂ := MonoidHom.id (T.extendedGroup (k + 1)))
      (ι' := (T.extendedEmbedding k).toMonoidHom) (fun _ => rfl) (fun _ => rfl)) hf
    (continuous_snd.comp (T.continuous_extendedHom (k + 1)))
    (T.continuous_smul_joinWithSigns (k + 1))
    (Space.stab_injective_of_apply_zero (fun _ => rfl) _ hf.injective fun γ' h =>
      MonoidHom.mem_range.1 (T.mem_range_extendedIncl k γ' h))

namespace ReflectionLift

variable {T} (L : T.ReflectionLift)

/-- The leg of the stable span, read in the tower over the joins, is on each stage the map of the
splitting. -/
theorem colimitIncl_incl_joinColimitIso_inv (k : ℕ) :
    GSpectrum.colimitIncl (fun l => (L.span l).boundary) (fun l => (L.spanMap l).boundary) k ≫
        (L.stableSpan.incl ≫ T.joinColimitIso.inv) =
      L.splitToJoin k ≫
        GSpectrum.colimitIncl (fun l => GSpectrum.madsenTillmannSuspension (T.extendedRep l))
          T.joinStabilization k := by
  show (L.splitToBulk k ≫ T.toEquivariantMadsenTillmann k) ≫ T.joinColimitIso.inv = _
  rw [Category.assoc, T.toEquivariantMadsenTillmann_joinColimitIso_inv, ← Category.assoc,
    ← L.splitToJoin_comp_universalBundleComparison, Category.assoc (L.splitToJoin k),
    T.universalBundleComparison_comp_joinLift, Category.assoc, GSpectrum.colimitIncl_comp]

end ReflectionLift

end SymmetryType.Stabilization

end
