import Canon.Lemmas.DerivedGeometry.DGModule.ShiftResolution
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulDualExact

/-!
# The Koszul dual of a shifted graded module

Raising the degrees of a graded module by `a` raises those of its Koszul dual by `a`, so the shift
by `a` of a semifree resolution of the Koszul dual is one of the Koszul dual of the shifted module.

## Main definitions and results

* `DerivedGeometry.SupportConditions.PolyGrading.shift`;
* `DerivedGeometry.SupportConditions.PolyGrading.exists_quasiIso_koszulDual_shift`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.SupportConditions.PolyGrading

variable {C : Type u} [CommRing C] {n : ℕ} {N : Type u} [AddCommGroup N] [Module C N]
  [Module (MvPolynomial (Fin n) C) N]

/-- The grading with every degree raised by `a`. -/
noncomputable def shift (G : PolyGrading C n N) (a : ℤ) : PolyGrading C n N where
  piece m := G.piece (m - a)
  isInternal := by
    classical
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (G.isInternal.submodule_iSupIndep.comp sub_left_injective) ?_
    exact ((Equiv.subRight a).iSup_comp (g := G.piece)).trans G.isInternal.submodule_iSup_eq_top
  X_smul_mem i {m v} hv := by
    have h := G.X_smul_mem i hv
    rwa [sub_right_comm] at h

variable {k : Type u} [CommRing k] [Algebra k C] [IsScalarTower C (MvPolynomial (Fin n) C) N]
  (G : PolyGrading C n N) {R : DGAlgCat.{u} k} (ρ : R ⟶ (exteriorDG k C (Fin n → C)).obj)

/-- The shift of a resolution of the Koszul dual resolves the Koszul dual of the shift. -/
theorem exists_quasiIso_koszulDual_shift (a : ℤ) {L : SemifreeModule R}
    {q : L.toDGModule ⟶ (G.koszulDual k).restrictScalars ρ}
    (hq : DGModule.quasiIsomorphisms R q) :
    ∃ q' : (L.shift a).toDGModule ⟶ ((G.shift a).koszulDual k).restrictScalars ρ,
      DGModule.quasiIsomorphisms R q' := by
  refine DGModule.exists_quasiIso_shift
    (M := (G.koszulDual k).restrictScalars ρ) (M' := ((G.shift a).koszulDual k).restrictScalars ρ)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun m x => ?_) (fun _ => rfl) hq
  refine forall_congr' fun s => ?_
  show _ ∈ G.piece _ ↔ _
  rw [show m + a + (s.card : ℤ) - a = m + s.card by ring]
  rfl

end DerivedGeometry.SupportConditions.PolyGrading
