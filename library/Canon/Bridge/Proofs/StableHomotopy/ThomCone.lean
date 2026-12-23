import Canon.Bridge.Proofs.StableHomotopy.AndersonDual
import Canon.Lemmas.StableHomotopy.QuotientCone
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreCofibre

/-!
# The fibre of enlarging the group and the loops of the trivial Thom spectrum

The map of Thom spectra of complement bundles that enlarges the group from the stabiliser `Γ` of a
vector to `Γ'` has the Thom spectrum of the trivial bundle as its cone. So its homotopy fibre is
weakly equivalent to the loops of that spectrum: a point with a path in the target goes to the
reversed path followed by the line of the cone.

## Main definitions

* `StiefelThom.quotientMap`: the map that enlarges the group.
* `StiefelThom.fiberConeLoop`: the comparison map to the loops.

## Main statements

* `StiefelThom.weakEquivalences_fiberConeLoop`: it is a weak equivalence.
-/

open Matrix CategoryTheory
open scoped unitInterval

noncomputable section

namespace StiefelThom

open SequentialSpectrum (toOther ofOther)
open Canon.StableHomotopy.Spectrum (cofibre coneMap coneTarget cofibreLift cofibre_induction
  fibreToCofibreLoop fibreToCofibreLoop_mem loopMap)

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n : ℕ} {P P' : Type}
  {ι : Γ →* Γ'} {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ}
  {ρ₁ : Γ →* orthogonalGroup (Fin (n + 1)) ℝ}
  [MulAction Γ P] [MulAction Γ' P'] [TopologicalSpace P] [TopologicalSpace P']
  (H : IsSphereQuotient ι ρ ρ') (hρ : ∀ γ, ρ₁ γ = ρ' (ι γ)) {f : P ≃ₜ P'}
  (hf : ∀ γ p, f (γ • p) = ι γ • f p)

/-- The map of the Thom spectra of complement bundles that enlarges the group. -/
abbrev quotientMap : spectrum ρ₁ P true (n + 1) ⟶ spectrum ρ' P' true (n + 1) :=
  spectrumMap (φ := ι) (fun γ => (hρ γ).symm) hf f.continuous true

/-- The map from the cone of the enlarging map to the Thom spectrum of the trivial bundle. -/
def coneToThom :
    cofibre (toOther.map (quotientMap hρ hf)) ⟶ toOther.obj (spectrum ρ' P' false (n + 1)) where
  app _ := (cofibreLift (coneVec H hρ hf) complementIncl
    (coneVec_zero H hρ hf) (fun z => coneVec_end H hρ hf 1 z (Or.inl rfl))
    fun s => coneVec_end H hρ hf s _ (Or.inr rfl))
  map_base _ := rfl
  comm _ t c := by
    induction c using cofibre_induction with
    | cone s x => exact coneVec_raise H hρ hf s t x
    | target y => exact complementIncl_raise t y

variable [TopologicalSpace Γ'] [CompactSpace Γ'] [ContinuousSMul Γ' P']
  (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))

include hρ' in
/-- The cone of the enlarging map is the Thom spectrum of the trivial bundle. -/
theorem isIso_coneToThom : IsIso (coneToThom H hρ hf) := by
  let g : cofibre (toOther.map (quotientMap hρ hf)) ⟶ _ := coneToThom H hρ hf
  have hlift := fun q => exists_coneLift (q := q) H hρ hf hρ'
    (coneMap (toOther.map (quotientMap hρ hf)) q) (coneTarget (toOther.map (quotientMap hρ hf)) q)
    (Canon.StableHomotopy.Spectrum.coneMap_zero (toOther.map (quotientMap hρ hf)))
    (Canon.StableHomotopy.Spectrum.coneMap_one (toOther.map (quotientMap hρ hf)))
    (Canon.StableHomotopy.Spectrum.coneMap_base (toOther.map (quotientMap hρ hf)))
  choose k hkc hkt using hlift
  have hk : ∀ q, k q (Space.base ρ') =
      coneTarget (toOther.map (quotientMap hρ hf)) q (Space.base ρ') :=
    fun q => hkt q (Space.base ρ')
  refine ⟨⟨{ app := fun q => k q, map_base := hk, comm := fun q t z => ?_ }, ?_, ?_⟩⟩
  · refine congrFun (coneLift_unique H hρ hf
      (k := fun z => k (q + 1) (Space.structFun ρ' (t, z)))
      (k' := fun z => Canon.StableHomotopy.Spectrum.cofibreStructure
        (toOther.map (quotientMap hρ hf)) q (t, k q z)) ?_ fun s w => ?_) z
    · exact (hk (q + 1)).trans (congrArg (fun c => Canon.StableHomotopy.Spectrum.cofibreStructure
        (toOther.map (quotientMap hρ hf)) q (t, c)) (hk q)).symm
    · rw [← coneVec_raise, hkc, hkc]
      rfl
  · refine Canon.StableHomotopy.Spectrum.Hom.ext (funext fun q => ?_)
    ext c
    induction c using cofibre_induction with
    | cone s x => exact hkc q s x
    | target y => exact hkt q y
  · refine Canon.StableHomotopy.Spectrum.Hom.ext (funext fun q => ?_)
    ext z
    refine congrFun (coneLift_unique H hρ hf (k := fun z => (coneToThom H hρ hf).app q (k q z))
      (k' := id) ?_ fun s w => ?_) z
    · exact congrArg ((coneToThom H hρ hf).app q) (hk q)
    · exact congrArg ((coneToThom H hρ hf).app q) (hkc q s w)

/-- The comparison map from the homotopy fibre of the enlarging map to the loops of the Thom
spectrum of the trivial bundle. -/
def fiberConeLoop :
    SequentialSpectrum.fiber (quotientMap hρ hf) ⟶ (spectrum ρ' P' false (n + 1)).loop :=
  ofOther.map ((SequentialSpectrum.fiberToOtherIso (quotientMap hρ hf)).hom ≫
    fibreToCofibreLoop _ ≫ loopMap (coneToThom H hρ hf))

include hρ' in
/-- The comparison map is a weak equivalence. -/
theorem weakEquivalences_fiberConeLoop :
    SequentialSpectrum.weakEquivalences (fiberConeLoop H hρ hf) := by
  have := isIso_coneToThom H hρ hf hρ'
  have hiso : ∀ {A B : Canon.StableHomotopy.Spectrum} (φ : A ⟶ B) [IsIso φ],
      Canon.StableHomotopy.stableEquivalences φ := fun φ _ =>
    (SequentialSpectrum.stableEquivalences_toOther_iff (ofOther.map φ)).2
      (SequentialSpectrum.weakEquivalences_of_isIso _)
  exact (SequentialSpectrum.stableEquivalences_toOther_iff _).1 (MorphismProperty.comp_mem _ _ _
    (hiso _) (MorphismProperty.comp_mem _ _ _ (fibreToCofibreLoop_mem _)
      (Canon.StableHomotopy.Spectrum.loopMap_mem (hiso _))))

omit [TopologicalSpace Γ'] [CompactSpace Γ'] [ContinuousSMul Γ' P'] in
/-- The comparison map on the first half of the time: the reversed path in the target. -/
theorem fiberConeLoop_apply_left (q : ℕ)
    (p : (SequentialSpectrum.fiber (quotientMap hρ hf)).space q) (u v : I)
    (hu : (u : ℝ) ≤ 1 / 2) (hv : (v : ℝ) = 1 - 2 * u) :
    (SequentialSpectrum.Hom.app (fiberConeLoop H hρ hf) q p :
        Path ((spectrum ρ' P' false (n + 1)).base q) ((spectrum ρ' P' false (n + 1)).base q)) u =
      complementIncl (p.1.2 v) := by
  refine (congrArg ((coneToThom H hρ hf).app q)
    (Canon.StableHomotopy.Spectrum.fibreCofibreLoop_apply _ _ u)).trans ?_
  rw [if_pos hu]
  refine congrArg (fun w => complementIncl (p.1.2 w)) (Subtype.ext ?_)
  change ((σ (Canon.StableHomotopy.SquareSweep.clamp (2 * (u : ℝ) - 1 / 2)) : I) : ℝ) = v
  rw [unitInterval.coe_symm_eq, Canon.StableHomotopy.SquareSweep.coe_clamp, hv]
  rw [sub_add_cancel, min_eq_right (by linarith), max_eq_right (by linarith [u.2.1])]

omit [TopologicalSpace Γ'] [CompactSpace Γ'] [ContinuousSMul Γ' P'] in
/-- The comparison map on the second half of the time: the line of the cone. -/
theorem fiberConeLoop_apply_right (q : ℕ)
    (p : (SequentialSpectrum.fiber (quotientMap hρ hf)).space q) (u v : I)
    (hu : 1 / 2 < (u : ℝ)) (hv : (v : ℝ) = 2 * u - 1) :
    (SequentialSpectrum.Hom.app (fiberConeLoop H hρ hf) q p :
        Path ((spectrum ρ' P' false (n + 1)).base q) ((spectrum ρ' P' false (n + 1)).base q)) u =
      coneVec H hρ hf (v, p.1.1) := by
  refine (congrArg ((coneToThom H hρ hf).app q)
    (Canon.StableHomotopy.Spectrum.fibreCofibreLoop_apply _ _ u)).trans ?_
  rw [if_neg (not_le.2 hu)]
  refine congrArg (fun w => coneVec H hρ hf (w, p.1.1)) (Subtype.ext ?_)
  rw [Canon.StableHomotopy.SquareSweep.coe_clamp, hv,
    show 2 * (u : ℝ) - 3 / 2 + 1 / 2 = 2 * u - 1 by ring, min_eq_right (by linarith [u.2.2]),
    max_eq_right (by linarith)]

end StiefelThom
