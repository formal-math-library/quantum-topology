/-
The comparisons of the stages commute with the maps between the stages.
-/
import Canon.Bridge.Proofs.StableHomotopy.JoinColimit
import Canon.Bridge.Proofs.StableHomotopy.StageModels
import Canon.Bridge.Proofs.StableHomotopy.ThomModelNatural
import Canon.Other.Proofs.StableHomotopy.SymmetrySpan

/-!
# The squares of the stages

The strict comparisons of the four families of Thom spectra of a stabilization with those of its
stable symmetry type commute with the stabilization maps, with the maps from `H_{n+k-1}` to
`H_{n+k+3}`, with the splitting, and with the two signs.

## Main definitions

* `SymmetryType.Stabilization.lowerToStage T k`: the map `Σ^{n+k-1} MTH_{n+k-1} → Σ^{n+k+3}
  MTH_{n+k+3}` that underlies `lowerToStable`.
* `SymmetryType.Stabilization.ReflectionLift.splitToJoin L k`: the map of the splitting to the
  spectrum over the join of `Ĥ_{n+k}`.

## Main statements

* `suspensionMap_stableModelComparison`, `lowerToStage_stableModelComparison`,
  `splitMap_boundaryComparison`,
  `joinStabilization_bulkComparison`, `splitToJoin_bulkComparison`: the squares commute.
* `classFun_bulkComparison_act`, `classFun_boundaryComparison_act`: a sign goes to the translation
  by its lift.
-/

noncomputable section

open CategoryTheory Matrix StiefelThom
open SequentialSpectrum (ofOther)
open Canon.StableHomotopy (ThomDatum UniversalSpace StableSymmetryType)
open Canon.StableHomotopy.StableSymmetryType (stageCoords auxiliary)

namespace SymmetryType.Stabilization

theorem stageCoordinate_succ {n j c : ℕ} (hc : c < n + 3 + j) :
    stageCoordinate n (j + 1) c = stageCoordinate n j c + 1 := by
  unfold stageCoordinate; split_ifs <;> omega

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

theorem mem_stageCoords_lt {n j c : ℕ} (hc : c ∈ stageCoords n j) : c < n + 3 + j := by
  simp only [stageCoords, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hc
  omega

/-- The comparisons commute with `Σ^{n+j+3} MTH_{n+j+3} → Σ^{n+j+4} MTH_{n+j+4}`. -/
theorem suspensionMap_stableModelComparison (j : ℕ) :
    T.suspensionMap (j + 3) ≫ (T.stableModelComparison (j + 1)).spectrumMap =
      (T.stableModelComparison j).spectrumMap ≫
        ofOther.map (T.toStableSymmetryType.bordismMap
          (Finset.range_mono (by omega : m + 1 + 3 + j ≤ m + 1 + 3 + (j + 1)))) :=
  SequentialSpectrum.hom_ext fun _ x =>
    Comparison.classFun_stab (F := T.toStableSymmetryType.plainMap _) (φ := T.incl (j + 3))
      (fun γ p => MilnorJoin.mapFun_smul _ γ p)
      (fun p => Comparison.universalHomeomorph_mapFun (T.stableGroupEquiv j)
        (T.stableGroupEquiv (j + 1)) (T.incl (j + 3)) _ (T.stableGroupEquiv_incl j) p)
      (fun _ => (map_one _).symm) (fun γ => congrArg Subtype.val (T.ρ_incl (j + 3) γ))
      (fun i => Fin.ext (stageCoordinate_succ (Finset.mem_range.1 i.2))) 0 x

/-- The map `Σ^{n+k-1} MTH_{n+k-1} → Σ^{n+k+3} MTH_{n+k+3}`: four coordinate vectors are
appended to the frames. -/
def lowerToStage (k : ℕ) : T.lowerSpectrum k ⟶ T.madsenTillmannSuspension (k + 3) :=
  spectrumExtend (ρ := (T.lowerRep k).toMonoidHom) (ρ' := T.ρ (k + 3)) true
    (by omega : m + k ≤ m + 1 + (k + 3)) (φ := T.lowerToGroup k) (T.ρ_lowerToGroup k)
    (f := MilnorJoin.mapFun (T.lowerToGroup k)) (fun γ p => MilnorJoin.mapFun_smul _ γ p)
    (MilnorJoin.continuous_mapFun (T.continuous_lowerToGroup k))

theorem lowerToStage_stabilization (k : ℕ) :
    T.lowerToStage k ≫ T.stabilization (k + 3) = T.lowerToStable k :=
  rfl

/-- The comparisons commute with `H_{n+k-1} → H_{n+k+3}`. -/
theorem lowerToStage_stableModelComparison (k : ℕ) :
    T.lowerToStage k ≫ (T.stableModelComparison k).spectrumMap =
      (T.positiveComparison k).spectrumMap ≫
        ofOther.map (T.toStableSymmetryType.bordismMap (erase_stageCoords_subset_range k)) :=
  SequentialSpectrum.hom_ext fun _ x =>
    Comparison.classFun_extend (F := T.toStableSymmetryType.plainMap _) (φ := T.lowerToGroup k)
      (h := by omega) (fun γ p => MilnorJoin.mapFun_smul _ γ p)
      (fun p => Comparison.universalHomeomorph_mapFun (T.lowerGroupEquiv k)
        (T.stableGroupEquiv k) (T.lowerToGroup k) _ (T.stableGroupEquiv_lowerToGroup k) p)
      (fun _ => (map_one _).symm) (T.ρ_lowerToGroup k) (fun _ => Fin.ext rfl) 0 x

namespace ReflectionLift

variable {T} (L : T.ReflectionLift)

/-- The lifts of a sign at two stages agree. -/
theorem extendedMap_signHom_toSplitting (k : ℕ) (s : ℤˣ) :
    T.toStableSymmetryType.extendedMap (m + 1)
        (StableSymmetryType.stageCoords_mono (m + 1) (Nat.le_succ k))
        (L.toSplitting.signHom (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k) s) =
      L.toSplitting.signHom
        (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) (k + 1)) s := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [map_one, map_one, map_one]
  · rw [StableSymmetryType.Splitting.signHom_neg_one, StableSymmetryType.Splitting.signHom_neg_one,
      StableSymmetryType.extendedMap_comp]

/-- The comparisons commute with the stabilization of the spectra over the joins. -/
theorem joinStabilization_bulkComparison (k : ℕ) :
    (T.joinStabilization k).hom ≫ (L.bulkComparison (k + 1)).spectrumMap =
      (L.bulkComparison k).spectrumMap ≫
        ofOther.map (T.toStableSymmetryType.extendedDatumMap (m + 1)
          (StableSymmetryType.disjoint_stageCoords (m + 1) k)
          (StableSymmetryType.disjoint_stageCoords (m + 1) (k + 1))
          (StableSymmetryType.stageCoords_mono (m + 1) (Nat.le_succ k))).spectrumMap :=
  SequentialSpectrum.hom_ext fun _ x =>
    Comparison.classFun_stab (F := T.toStableSymmetryType.extendedDatumMap _ _ _ _)
      (φ := T.extendedIncl k)
      (f := ReflectionJoin.map (sign (T.extendedRep k)) (MonoidHom.id (T.extendedGroup k))
        (sign (T.extendedRep (k + 1))) (MonoidHom.id (T.extendedGroup (k + 1)))
        (T.extendedEmbedding k).toMonoidHom)
      (ReflectionJoin.map_smul (fun _ => rfl) fun _ => rfl)
      (fun p => Comparison.universalHomeomorph_mapFun (T.extendedGroupEquiv k)
        (T.extendedGroupEquiv (k + 1)) (T.extendedEmbedding k).toMonoidHom _
        (T.extendedStageEquiv_extendedIncl k) p.1)
      (fun p => (L.extendedMap_signHom_toSplitting k p.2).symm) (fun _ => rfl)
      (fun i => Fin.ext (stageCoordinate_succ (mem_stageCoords_lt i.2))) 0 x

/-- The comparisons commute with the stabilization of the spectra of the splittings. -/
theorem splitMap_boundaryComparison (k : ℕ) :
    (L.splitMap k).hom ≫ (L.boundaryComparison (k + 1)).spectrumMap =
      (L.boundaryComparison k).spectrumMap ≫
        ofOther.map (L.toSplitting.boundaryDatumMap
          (StableSymmetryType.disjoint_stageCoords (m + 1) k)
          (StableSymmetryType.disjoint_stageCoords (m + 1) (k + 1))
          (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k)
          (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) (k + 1))
          (StableSymmetryType.stageCoords_mono (m + 1) (Nat.le_succ k))).spectrumMap :=
  SequentialSpectrum.hom_ext fun _ x =>
    Comparison.classFun_stab (F := L.toSplitting.boundaryDatumMap _ _ _ _ _)
      (φ := (T.splitIncl k).toMonoidHom)
      (f := ReflectionJoin.map (sign (L.splittingRep k)) (MonoidHom.id (T.lowerGroup k × ℤˣ))
        (sign (L.splittingRep (k + 1))) (MonoidHom.id (T.lowerGroup (k + 1) × ℤˣ))
        (T.splitIncl k).toMonoidHom)
      (ReflectionJoin.map_smul (fun _ => rfl) (L.sign_splittingRep_splitIncl k))
      (fun p => Comparison.universalHomeomorph_mapFun (T.splitGroupEquiv k)
        (T.splitGroupEquiv (k + 1)) (T.splitIncl k).toMonoidHom _
        (T.splitGroupEquiv_splitIncl k) p.1)
      (fun _ => Prod.ext (map_one (T.toStableSymmetryType.pullbackMap
        (Finset.erase_subset_erase (m + 1 - 1)
          (StableSymmetryType.stageCoords_mono (m + 1) (Nat.le_succ k))))).symm rfl)
      (L.rotation_splittingRep_splitIncl k)
      (fun i => Fin.ext (stageCoordinate_succ (mem_stageCoords_lt i.2))) 0 x

/-- The map of the splitting to the equivariant spectrum over the join of `Ĥ_{n+k}`. -/
def splitToJoin (k : ℕ) :
    L.splitSpectrum k ⟶ GSpectrum.madsenTillmannSuspension (T.extendedRep k) where
  hom := spectrumMap (ρ := rotation (L.splittingRep k)) (ρ' := rotation (T.extendedRep k))
    (φ := (L.splitting k).toMonoidHom) (fun _ => rfl)
    (f := ReflectionJoin.map (sign (L.splittingRep k)) (ContinuousMonoidHom.id _).toMonoidHom
      (sign (T.extendedRep k)) (MonoidHom.id (T.extendedGroup k)) (L.splitting k).toMonoidHom)
    (ReflectionJoin.map_smul (fun _ => rfl) fun _ => rfl)
    (ReflectionJoin.continuous_map (L.splitting k).continuous_toFun) true
  hom_act q g x := by
    induction x using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl

/-- Followed by the comparison of universal bundles it is the map of the splitting. -/
theorem splitToJoin_comp_universalBundleComparison (k : ℕ) :
    L.splitToJoin k ≫ T.universalBundleComparison k = L.splitToBulk k := by
  refine GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q x => ?_)
  induction x using Quotient.inductionOn with
  | _ a => rcases a with x | u <;> rfl

/-- The comparisons commute with the splitting. -/
theorem splitToJoin_bulkComparison (k : ℕ) :
    (L.splitToJoin k).hom ≫ (L.bulkComparison k).spectrumMap =
      (L.boundaryComparison k).spectrumMap ≫
        ofOther.map (L.toSplitting.bulkDatumMap
          (StableSymmetryType.disjoint_stageCoords (m + 1) k)
          (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k)).spectrumMap :=
  SequentialSpectrum.hom_ext fun _ x =>
    Comparison.classFun_map (F := L.toSplitting.bulkDatumMap _ _)
      (φ := (L.splitting k).toMonoidHom)
      (f := ReflectionJoin.map (sign (L.splittingRep k)) (MonoidHom.id (T.lowerGroup k × ℤˣ))
        (sign (T.extendedRep k)) (MonoidHom.id (T.extendedGroup k)) (L.splitting k).toMonoidHom)
      (ReflectionJoin.map_smul (fun _ => rfl) fun _ => rfl)
      (fun p => Comparison.universalHomeomorph_mapFun (T.splitGroupEquiv k)
        (T.extendedGroupEquiv k) (L.splitting k).toMonoidHom _
        (L.extendedGroupEquiv_splitting k) p.1)
      (fun p => by
        show L.toSplitting.signHom _ p.2 =
          T.toStableSymmetryType.toExtended _ _ _ (T.toStableSymmetryType.pullbackMap _ 1) *
            L.toSplitting.signHom _ p.2
        rw [map_one, map_one, one_mul]) (fun _ => rfl) (fun _ => rfl) 0 x

/-- A sign of the extended spectrum goes to the translation by its lift. -/
theorem classFun_bulkComparison_act (k q : ℕ) (τ : unitInterval) (g : ℤˣ)
    (x : (GSpectrum.madsenTillmannSuspension (T.extendedRep k)).space q) :
    (L.bulkComparison k).classFun τ
        ((GSpectrum.madsenTillmannSuspension (T.extendedRep k)).act q g x) =
      (T.toStableSymmetryType.extendedDatum (stageCoords (m + 1) k) (m + 1)
          (StableSymmetryType.disjoint_stageCoords (m + 1) k)).smulClass
        (L.toSplitting.signHom (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k) g)
        ((L.bulkComparison k).classFun τ x) :=
  (L.bulkComparison k).classFun_translate
    (g := ReflectionJoin.translate (sign (T.extendedRep k)) (MonoidHom.id (T.extendedGroup k)) g)
    (fun γ p => ReflectionJoin.translate_smul _ _ g γ p)
    (L.toSplitting.signHom (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k) g)
    (fun _ => rfl)
    (fun p => map_mul (L.toSplitting.signHom _) g p.2) τ x

/-- A sign of the spectrum of the splitting goes to the translation by itself. -/
theorem classFun_boundaryComparison_act (k q : ℕ) (τ : unitInterval) (g : ℤˣ)
    (x : (L.splitSpectrum k).space q) :
    (L.boundaryComparison k).classFun τ ((L.splitSpectrum k).act q g x) =
      (L.toSplitting.boundaryDatum (StableSymmetryType.disjoint_stageCoords (m + 1) k)
          (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k)).smulClass
        (1, g) ((L.boundaryComparison k).classFun τ x) :=
  (L.boundaryComparison k).classFun_translate
    (g := ReflectionJoin.translate (sign (L.splittingRep k))
      (MonoidHom.id (T.lowerGroup k × ℤˣ)) g)
    (fun γ p => ReflectionJoin.translate_smul _ _ g γ p) (1, g) (fun _ => rfl)
    (fun _ => Prod.ext (one_mul _).symm rfl) τ x

end ReflectionLift

end SymmetryType.Stabilization

end
