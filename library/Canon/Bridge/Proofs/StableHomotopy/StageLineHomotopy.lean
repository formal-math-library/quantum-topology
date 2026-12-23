import Canon.Bridge.Proofs.StableHomotopy.StageBorelMaps
import Canon.Bridge.Proofs.StableHomotopy.ThomLineNatural
import Canon.Lemmas.StableHomotopy.PathSpectrum
import Canon.Lemmas.StableHomotopy.Roofs
import Canon.Lemmas.StableHomotopy.SignLoopFunctor

/-!
# The homotopies in the squares of the stages

At every stage the leg to `Ω^σ` of the spaces one level up, followed by the comparison of the
smaller model, is homotopic to the comparison of the boundary followed by the contraction of the
other part of the library, by a homotopy that is equivariant and natural in the stage.

## Main definition

* `SymmetryType.Stabilization.ReflectionLift.lineHomotopy L k`: the homotopy, an equivariant map
  into `Ω^σ` of the spectrum of paths.

## Main statements

* `lineHomotopy_pathEval_zero`, `lineHomotopy_pathEval_one`: its ends.
* `splitMap_lineHomotopy`: it is natural in the stage.
-/

noncomputable section

open CategoryTheory Matrix StiefelThom
open scoped unitInterval
open SequentialSpectrum (ofOther shiftOneMap pathMap)
open Canon.StableHomotopy (StableSymmetryType gammaTwistFunctor)
open Canon.StableHomotopy.StableSymmetryType (stageCoords)

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The positive spectrum of a stage, one level up. -/
abbrev stagePositive (k : ℕ) : SequentialSpectrum.{0} :=
  (ofOther.obj (T.toStableSymmetryType.bordismSpectrum ((stageCoords (m + 1) k).erase m))).shiftOne

namespace ReflectionLift

variable {T} (L : T.ReflectionLift)

/-- The map of classifying spaces under the line of a stage. -/
abbrev stageLineMap (k : ℕ) :
    C(ReflectionJoin (sign (L.splittingRep k)) (MonoidHom.id (T.lowerGroup k × ℤˣ)),
      MilnorJoin (T.lowerGroup k)) :=
  ⟨fun p => MilnorJoin.mapFun (MonoidHom.fst (T.lowerGroup k) ℤˣ) p.1,
    (MilnorJoin.continuous_mapFun continuous_fst).comp continuous_fst⟩

/-- The coordinate of the line of a stage. -/
theorem stageIndex_special (k : ℕ) :
    (L.boundaryComparison k).e (L.toSplitting.contraction
      (StableSymmetryType.disjoint_stageCoords (m + 1) k)
      (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k)).special =
      ⟨m + k, by omega⟩ :=
  Fin.ext (show stageCoordinate (m + 1) k m = m + k by unfold stageCoordinate; split_ifs <;> omega)

/-- The homotopy of a stage on a level. -/
def lineValue (k q : ℕ) (p : (L.splitSpectrum k).space q × (I × I)) :
    (T.stagePositive k).space q :=
  (L.boundaryComparison k).lineClass (T.positiveComparison k)
    (L.toSplitting.contraction (StableSymmetryType.disjoint_stageCoords (m + 1) k)
      (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k))
    (by omega : m + 1 + k = m + k + 1) (L.isSplitBlock_splittingRep k) (L.stageLineMap k)
    (fun γ p => MilnorJoin.mapFun_smul _ γ p.1) (fun _ _ => rfl) (fun _ => rfl)
    (L.stageIndex_special k) (fun _ => rfl) (p.1, (unitInterval.symm p.2.1, p.2.2))

theorem continuous_lineValue (k q : ℕ) : Continuous (L.lineValue k q) :=
  (Comparison.continuous_lineClass (L.boundaryComparison k) _ _ _ _ _ _ _ _ _ _).comp
    (continuous_fst.prodMk ((unitInterval.continuous_symm.comp
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))

theorem lineValue_eq_base (k q : ℕ) (z : (L.splitSpectrum k).space q) (r t : I)
    (h : z = (L.splitSpectrum k).base q ∨ t = 0 ∨ t = 1) :
    L.lineValue k q (z, (r, t)) = (T.stagePositive k).base q :=
  Comparison.lineClass_eq_base (L.boundaryComparison k) _ _ _ _ _ _ _ _ _ _ z _ t h

/-- The homotopy of a stage as a map of spectra. -/
def lineHom (k : ℕ) :
    (L.splitSpectrum k).toSequentialSpectrum ⟶ (T.stagePositive k).pathSpectrum.loop where
  app q :=
    ⟨fun z =>
      ({ toFun := fun t => ⟨fun r => L.lineValue k q (z, (r, t)),
            (L.continuous_lineValue k q).comp
              (continuous_const.prodMk (continuous_id.prodMk continuous_const))⟩
         continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _
            ((L.continuous_lineValue k q).comp
              (continuous_const.prodMk (continuous_snd.prodMk continuous_fst)))
         source' := ContinuousMap.ext fun r => L.lineValue_eq_base k q z r 0 (Or.inr (Or.inl rfl))
         target' := ContinuousMap.ext fun r =>
            L.lineValue_eq_base k q z r 1 (Or.inr (Or.inr rfl)) } :
        Path ((T.stagePositive k).pathSpectrum.base q) ((T.stagePositive k).pathSpectrum.base q)),
      Path.continuous_uncurry_iff.1 (ContinuousMap.continuous_of_continuous_uncurry _
        ((L.continuous_lineValue k q).comp
          ((continuous_fst.comp continuous_fst).prodMk
            (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))))⟩
  app_base q := Path.ext (funext fun t => ContinuousMap.ext fun r =>
    L.lineValue_eq_base k q _ r t (Or.inl rfl))
  app_structMap q u z := Path.ext (funext fun t => ContinuousMap.ext fun r => by
    show L.lineValue k (q + 1) ((L.splitSpectrum k).structMap q (u, z), (r, t)) =
      (T.stagePositive k).structMap q (u, L.lineValue k q (z, (r, t)))
    exact Comparison.lineClass_structFun (L.boundaryComparison k) (T.positiveComparison k)
      (L.toSplitting.contraction (StableSymmetryType.disjoint_stageCoords (m + 1) k)
        (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k))
      (by omega : m + 1 + k = m + k + 1) (L.isSplitBlock_splittingRep k) (L.stageLineMap k)
      (fun γ p => MilnorJoin.mapFun_smul _ γ p.1) (fun _ _ => rfl) (fun _ => rfl)
      (L.stageIndex_special k) (fun _ => rfl) (unitInterval.symm r) u t z)

/-- A sign reverses the time. -/
theorem lineValue_act (k q : ℕ) (g : ℤˣ) (z : (L.splitSpectrum k).space q) (r t : I) :
    L.lineValue k q ((L.splitSpectrum k).act q g z, (r, t)) =
      L.lineValue k q (z, (r, GSpectrum.signReflection g t)) := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [(L.splitSpectrum k).act_one, map_one]
    rfl
  · exact Comparison.lineClass_map (L.boundaryComparison k) (T.positiveComparison k) _ _ _ _ _ _
      _ _ _ (fun γ p => ReflectionJoin.translate_smul _ _ (-1) γ p) (fun _ => rfl)
      (fun p => neg_one_mul p.2) (unitInterval.symm r) t z

/-- The homotopy in the square of a stage. -/
def lineHomotopy (k : ℕ) :
    L.splitSpectrum k ⟶ GSpectrum.signLoopFunctor.obj (T.stagePositive k).pathSpectrum :=
  GSpectrum.Hom.mk (X := L.splitSpectrum k)
    (Y := GSpectrum.signLoopFunctor.obj (T.stagePositive k).pathSpectrum) (L.lineHom k)
    fun q g z => Path.ext (funext fun t => ContinuousMap.ext fun r => by
      refine Eq.trans ?_ ((L.lineValue_act k q g z r t).trans ?_)
      · rfl
      · rfl)

/-- At the start it is the leg followed by the comparison of the smaller model. -/
theorem lineHomotopy_pathEval_zero (k : ℕ) :
    L.lineHomotopy k ≫ GSpectrum.signLoopFunctor.map ((T.stagePositive k).pathEval 0) =
      (L.span k).proj ≫
        GSpectrum.signLoopFunctor.map (shiftOneMap (T.positiveComparison k).spectrumMap) := by
  refine GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q z => Path.ext (funext fun t => ?_))
  show L.lineValue k q (z, (0, t)) = _
  rw [lineValue, unitInterval.symm_zero]
  exact Comparison.lineClass_one (L.boundaryComparison k) (T.positiveComparison k) _ _ _ _ _ _
    _ _ _ z t

/-- At the end it is the comparison of the boundary followed by the contraction. -/
theorem lineHomotopy_pathEval_one (k : ℕ) :
    L.lineHomotopy k ≫ GSpectrum.signLoopFunctor.map ((T.stagePositive k).pathEval 1) =
      L.boundaryMap k ≫ GSpectrum.ofTwoBorel.map (L.toSplitting.toPositive
          (StableSymmetryType.disjoint_stageCoords (m + 1) k)
          (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k)) ≫
        (PositivitySpan.twistIso _).hom := by
  refine GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q z => Path.ext (funext fun t => ?_))
  show L.lineValue k q (z, (1, t)) = _
  rw [lineValue, unitInterval.symm_one]
  exact Comparison.lineClass_zero (L.boundaryComparison k) (T.positiveComparison k) _ _ _ _ _ _
    _ _ (fun p => Comparison.universalHomeomorph_mapFun (T.splitGroupEquiv k)
      (T.lowerGroupEquiv k) (MonoidHom.fst (T.lowerGroup k) ℤˣ) _ (fun _ => rfl) p.1)
    _ (fun p => L.toSplitting.scales _ _ (1, p.2)) (fun _ => rfl) z t

/-- The homotopies are natural in the stage. -/
theorem splitMap_lineHomotopy (k : ℕ) :
    L.splitMap k ≫ L.lineHomotopy (k + 1) =
      L.lineHomotopy k ≫ GSpectrum.signLoopFunctor.map (pathMap (shiftOneMap (ofOther.map
        (T.toStableSymmetryType.bordismMap (Finset.erase_subset_erase m
          (StableSymmetryType.stageCoords_mono (m + 1) (Nat.le_succ k))))))) := by
  refine GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q z =>
    Path.ext (funext fun t => ContinuousMap.ext fun r => ?_))
  exact Comparison.lineClass_stab (L.boundaryComparison k) (T.positiveComparison k)
    (L.toSplitting.contraction (StableSymmetryType.disjoint_stageCoords (m + 1) k)
      (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k))
    (by omega : m + 1 + k = m + k + 1) (L.isSplitBlock_splittingRep k) (L.stageLineMap k)
    (fun γ p => MilnorJoin.mapFun_smul _ γ p.1) (fun _ _ => rfl) (fun _ => rfl)
    (L.stageIndex_special k) (fun _ => rfl)
    (L.boundaryComparison (k + 1)) (T.positiveComparison (k + 1))
    (L.toSplitting.contraction (StableSymmetryType.disjoint_stageCoords (m + 1) (k + 1))
      (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) (k + 1)))
    (by omega : m + 1 + k + 1 = m + k + 1 + 1) (L.isSplitBlock_splittingRep (k + 1))
    (L.stageLineMap (k + 1))
    (fun γ p => MilnorJoin.mapFun_smul _ γ p.1) (fun _ _ => rfl) (fun _ => rfl)
    (L.stageIndex_special (k + 1)) (fun _ => rfl)
    (F := L.toSplitting.boundaryDatumMap _ _ _ _
      (StableSymmetryType.stageCoords_mono (m + 1) (Nat.le_succ k)))
    (G := T.toStableSymmetryType.plainMap (Finset.erase_subset_erase m
      (StableSymmetryType.stageCoords_mono (m + 1) (Nat.le_succ k))))
    (g := ReflectionJoin.map (sign (L.splittingRep k)) (MonoidHom.id (T.lowerGroup k × ℤˣ))
        (sign (L.splittingRep (k + 1))) (MonoidHom.id (T.lowerGroup (k + 1) × ℤˣ))
        (T.splitIncl k).toMonoidHom)
    (g' := MilnorJoin.mapFun (T.lowerIncl k).toMonoidHom)
    (fun i => Fin.ext (stageCoordinate_succ (mem_stageCoords_lt i.2)))
    (fun i => Fin.ext (stageCoordinate_succ (mem_stageCoords_lt (Finset.mem_of_mem_erase i.2))))
    rfl (fun _ => rfl)
    (fun p => (MilnorJoin.mapFun_comp (MonoidHom.fst (T.lowerGroup (k + 1)) ℤˣ)
        (T.splitIncl k).toMonoidHom p.1).symm.trans
      (MilnorJoin.mapFun_comp (T.lowerIncl k).toMonoidHom
        (MonoidHom.fst (T.lowerGroup k) ℤˣ) p.1))
    (fun _ => rfl)
    (fun p => Comparison.universalHomeomorph_mapFun (T.lowerGroupEquiv k)
      (T.lowerGroupEquiv (k + 1)) (T.lowerIncl k).toMonoidHom _
      (T.lowerGroupEquiv_lowerIncl k) p)
    (L.rotation_splittingRep_splitIncl k)
    (ReflectionJoin.map_smul (fun _ => rfl) (L.sign_splittingRep_splitIncl k))
    (unitInterval.symm r) t z

end SymmetryType.Stabilization.ReflectionLift

end
