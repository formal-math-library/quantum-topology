/-
Tests for the sign of a configuration as an orientation transport.
-/
import Canon.Lemmas.FurtherNotions.OrientationTransport.MonopoleSign
import Canon.Lemmas.FurtherNotions.OrientationTransport.Properties
import Canon.FurtherNotions.Agreement.MonopoleSign
import Canon.SeibergWitten.Linearization.Sanity

/-!
# Tests for the sign of a configuration

On every closed three-manifold with a frame, and for every smooth field without zeros, a
configuration has exactly one sign: that which `SeibergWitten.monopoleSign` defines by the spectral
flow.  A reducible configuration has the sign one.  So has the constant configuration with the spinor
one on the flat three-torus, whose path has the spectral flow `-4`; a configuration on the half-turn
manifold, whose path has the spectral flow `-1`, has the sign `-1`.
-/

namespace FurtherNotions.MonopoleSignSanity

open Set MeasureTheory Module Quaternion Manifold SeibergWitten
open scoped Manifold ContDiff

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- The sign is that which the spectral flow gives. -/
theorem isMonopoleSign_iff_eq_monopoleSign (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) (ε : ℤ) : IsMonopoleSign he u c ε ↔ ε = monopoleSign he u c :=
  isMonopoleSign_iff hE he hu c

/-- A reducible configuration has the sign one. -/
theorem isMonopoleSign_iff_of_reducible (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) (hc : ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0) (ε : ℤ) :
    IsMonopoleSign he u c ε ↔ ε = 1 := by
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he
  have h : segmentOperator hE he hu c = fun _ => segmentOperator hE he hu c 0 :=
    funext (segmentOperator_eq_of_reducible hE he hu hc)
  rw [isMonopoleSign_iff hE he hu c, ← isOrientationTransport_segmentOperator_iff hE he hu c, h]
  exact OrientationTransport.isOrientationTransport_const_iff zero_le_one
    (compactResolvent_linearizationL hE he hu _).isSelfAdjointFredholm

end Closed

/-- So has the trivial configuration on the flat three-torus. -/
theorem isMonopoleSign_torusConstJet_zero_iff (ε : ℤ) :
    IsMonopoleSign (FlatTorus.isLocalFrameOn_torusFrame (d := 3)) (FlatTorus.torusFrame 2)
      (FlatTorus.torusConstJet (0 : ℍ[ℝ] × (Fin 3 → ℝ))) ε ↔ ε = 1 := by
  refine isMonopoleSign_iff_of_reducible (by simp) _ ⟨FlatTorus.contMDiff_torusFrame 2,
    FlatTorus.torusFrame_ne_zero 2⟩ _ ?_ ε
  filter_upwards [FlatTorus.torusConstJet_ae (d := 3) (0 : ℍ[ℝ] × (Fin 3 → ℝ))] with x hx
  rw [hx]
  rfl

/-- The constant configuration with the spinor one on the flat three-torus has the sign one. -/
theorem isMonopoleSign_torusConstJet_iff (ε : ℤ) :
    IsMonopoleSign (FlatTorus.isLocalFrameOn_torusFrame (d := 3)) (FlatTorus.torusFrame 2)
      (FlatTorus.torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) ε ↔ ε = 1 := by
  rw [isMonopoleSign_iff (by simp) _ ⟨FlatTorus.contMDiff_torusFrame 2,
    FlatTorus.torusFrame_ne_zero 2⟩, monopoleSign_torusConstJet_one]

/-- A configuration on the half-turn manifold has the sign minus one. -/
theorem isMonopoleSign_halfTurnConstJet_iff (ε : ℤ) :
    IsMonopoleSign HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 1)
      (HalfTurn.halfTurnConstJet (((1 / 4 : ℝ) • 1, ![0, 8, 0]) : ℍ[ℝ] × (Fin 3 → ℝ))) ε ↔
        ε = -1 := by
  have hu (x : HalfTurn) : HalfTurn.frame 1 x ≠ 0 := fun h => by
    have h1 := HalfTurn.isLocalFrameOn_frame.coeff_self (mem_univ x) 1 1
    rw [h, map_zero, if_pos rfl] at h1
    exact zero_ne_one h1
  rw [isMonopoleSign_iff (by simp) _
    ⟨contMDiff_totalSpace_of_isLocalFrameOn HalfTurn.isLocalFrameOn_frame 1, hu⟩,
    monopoleSign_halfTurnConstJet]

end FurtherNotions.MonopoleSignSanity
