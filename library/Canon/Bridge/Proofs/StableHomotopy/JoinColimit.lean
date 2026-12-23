import Canon.Lemmas.StableHomotopy.EquivariantColimit
import Canon.Lemmas.StableHomotopy.TowerComparison

/-!
# The tower over the joins of the groups themselves

The spectrum `Σᵐ MTH_m^β` of a stabilization is formed with the universal bundle of `Ĥ_{m+1}`.
Formed with the universal bundle of `Ĥ_m` it gives a second tower, and the two towers interleave,
so that their colimits are isomorphic.

## Main definitions

* `GSpectrum.colimitInterleaveIso`: interleaved sequences have isomorphic colimits.
* `SymmetryType.Stabilization.joinStabilization`: the maps of the second tower.
* `SymmetryType.Stabilization.joinColimitIso`: its colimit is `MTH^β`.
-/

noncomputable section

universe u

open CategoryTheory Matrix StiefelThom

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  {F F' : ℕ → GSpectrum.{u} G} (f : ∀ m, F m ⟶ F (m + 1)) (f' : ∀ m, F' m ⟶ F' (m + 1))

variable (j : ∀ m, F' m ⟶ F m) (u : ∀ m, F m ⟶ F' (m + 1)) (hju : ∀ m, j m ≫ u m = f' m)
  (huj : ∀ m, u m ≫ j (m + 1) = f m)

omit [LocallyCompactSpace G] in
include hju huj in
/-- Maps between two sequences that interleave commute with the maps of the sequences. -/
theorem comp_comm_of_interleave (m : ℕ) : f' m ≫ j (m + 1) = j m ≫ f m := by
  rw [← hju, Category.assoc, huj]

/-- Two sequences that interleave, by `j m : F' m ⟶ F m` and `u m : F m ⟶ F' (m + 1)`, have
isomorphic colimits. -/
def colimitInterleaveIso : colimit F' f' ≅ colimit F f where
  hom := colimitDesc F' f' (fun m => j m ≫ colimitIncl F f m) fun m => by
    rw [← Category.assoc, comp_comm_of_interleave f f' j u hju huj, Category.assoc,
      colimitIncl_comp]
  inv := colimitDesc F f (fun m => u m ≫ colimitIncl F' f' (m + 1)) fun m => by
    rw [← huj m, Category.assoc, ← Category.assoc (j _), hju, colimitIncl_comp]
  hom_inv_id := colimit_hom_ext F' f' fun m => by
    rw [← Category.assoc, colimitIncl_desc, Category.assoc, colimitIncl_desc, ← Category.assoc,
      hju, colimitIncl_comp, Category.comp_id]
  inv_hom_id := colimit_hom_ext F f fun m => by
    rw [← Category.assoc, colimitIncl_desc, Category.assoc, colimitIncl_desc, ← Category.assoc,
      huj, colimitIncl_comp, Category.comp_id]

end GSpectrum

namespace SymmetryType.Stabilization

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- The stabilisation map between the equivariant Thom spectra of `ρ̂_m` and `ρ̂_{m+1}`, each
formed with the universal bundle of its own group, for `m = n + k`. -/
def joinStabilization (k : ℕ) :
    GSpectrum.madsenTillmannSuspension (T.extendedRep k) ⟶
      GSpectrum.madsenTillmannSuspension (T.extendedRep (k + 1)) :=
  GSpectrum.madsenTillmannSuspensionIn.stabilization
    (φ₁ := ContinuousMonoidHom.id (T.extendedGroup k))
    (φ₂ := ContinuousMonoidHom.id (T.extendedGroup (k + 1))) (T.extendedIncl k)
    (T.extendedEmbedding k) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

variable [NeZero n]

/-- The stabilisation map from `Σᵐ MTH_m^β` to the spectrum of the next stage that is formed with
the universal bundle of `Ĥ_{m+1}`, the same bundle. -/
def joinLift (k : ℕ) :
    T.equivariantMadsenTillmannSuspension k ⟶
      GSpectrum.madsenTillmannSuspension (T.extendedRep (k + 1)) :=
  GSpectrum.madsenTillmannSuspensionIn.stabilization
    (φ₁ := T.extendedEmbedding k)
    (φ₂ := ContinuousMonoidHom.id (T.extendedGroup (k + 1))) (T.extendedIncl k)
    (ContinuousMonoidHom.id (T.extendedGroup (k + 1))) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The maps to `Σᵐ MTH_m^β` from the spectra over the joins of the groups themselves, followed
by the lifts, are the stabilisation maps of the second tower. -/
theorem universalBundleComparison_comp_joinLift (k : ℕ) :
    T.universalBundleComparison k ≫ T.joinLift k = T.joinStabilization k := by
  refine GSpectrum.hom_ext (SequentialSpectrum.Hom.ext ?_)
  funext q
  refine ContinuousMap.ext fun x => ?_
  induction x using Quotient.inductionOn with
  | _ a => rcases a with x | u <;> rfl

/-- The lifts, followed by the maps to `Σᵐ⁺¹ MTH_{m+1}^β`, are its stabilisation maps. -/
theorem joinLift_comp_universalBundleComparison (k : ℕ) :
    T.joinLift k ≫ T.universalBundleComparison (k + 1) = T.equivariantSuspensionMap k := by
  refine GSpectrum.hom_ext (SequentialSpectrum.Hom.ext ?_)
  funext q
  refine ContinuousMap.ext fun x => ?_
  induction x using Quotient.inductionOn with
  | _ a => rcases a with x | u <;> rfl

/-- The colimit of the tower over the joins of the groups themselves is `MTH^β`. -/
def joinColimitIso :
    GSpectrum.colimit (fun k => GSpectrum.madsenTillmannSuspension (T.extendedRep k))
        T.joinStabilization ≅ T.equivariantMadsenTillmann :=
  GSpectrum.colimitInterleaveIso T.equivariantSuspensionMap T.joinStabilization
    T.universalBundleComparison T.joinLift T.universalBundleComparison_comp_joinLift
    T.joinLift_comp_universalBundleComparison

/-- On the `k`-th stage the isomorphism is the map to `Σᵐ MTH_m^β` followed by the map to
`MTH^β`. -/
theorem colimitIncl_joinColimitIso_hom (k : ℕ) :
    GSpectrum.colimitIncl (fun k => GSpectrum.madsenTillmannSuspension (T.extendedRep k))
        T.joinStabilization k ≫ T.joinColimitIso.hom =
      T.universalBundleComparison k ≫ T.toEquivariantMadsenTillmann k :=
  rfl

/-- On the `k`-th stage the inverse isomorphism is the lift followed by the map into the colimit
of the second tower. -/
theorem toEquivariantMadsenTillmann_joinColimitIso_inv (k : ℕ) :
    T.toEquivariantMadsenTillmann k ≫ T.joinColimitIso.inv =
      T.joinLift k ≫ GSpectrum.colimitIncl
        (fun k => GSpectrum.madsenTillmannSuspension (T.extendedRep k)) T.joinStabilization
          (k + 1) :=
  rfl

end SymmetryType.Stabilization
