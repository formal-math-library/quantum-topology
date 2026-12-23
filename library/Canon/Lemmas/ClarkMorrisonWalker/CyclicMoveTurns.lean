/-
The turns of the cyclic closed third move.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveJoins
import Canon.Lemmas.ClarkMorrisonWalker.TableTurn

/-!
# The turns of the cyclic closed third move

Each turn of a product at an interval that occurs in the cyclic move is a unit times the identity,
`ω` or `ω⁻¹` by the polarity of the interval.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The crossing with the given number. -/
abbrev crossingNo₀ (i : Fin 3) : frame₀.toCode.1.Crossing := i.cast (by decide +kernel)

/-- The crossing with the given number on the second side. -/
abbrev crossingNo₁ (i : Fin 3) : frame₁.toCode.1.Crossing := i.cast (by decide +kernel)

/-- A morphism that a unit scales to `y` is the inverse unit times `y`. -/
theorem eq_smul_of_smul_eq {A B : DisCob R ω} {u : Rˣ} {x y : A ⟶ B} (h : (u : R) • x = y) :
    x = ((u⁻¹ : Rˣ) : R) • y := by
  rw [← h, smul_smul, Units.inv_mul, one_smul]

/-- The turn `turn1` is `ω` times the identity. -/
theorem turn1_eq :
    (DisCob.ofSurface turn1 : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
      (ω : R) • 𝟙 (DisCob.of (S₀ low₀)) := by
  unfold turn1
  have h := TableTurn.smul_ofSurface_eq_id (R := R) (ω := ω) loops₀
    (⟨crossingNo₀ 1, by decide +kernel⟩, true) (by decide +kernel)
    isSeamPairing_turn1 (by decide +kernel) (fun u => ([0, 1, 5, 6, 10, 11] : List
        (Fin 12)).contains (dartNo u))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) offTurn1 fun _ _ => rfl
  exact eq_smul_of_smul_eq h

/-- The turn `turn2` is `ω` times the identity. -/
theorem turn2_eq :
    (DisCob.ofSurface turn2 : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
      (ω : R) • 𝟙 (DisCob.of (S₀ high₀)) := by
  unfold turn2
  have h := TableTurn.smul_ofSurface_eq_id (R := R) (ω := ω) loops₀
    (⟨crossingNo₀ 0, by decide +kernel⟩, true) (by decide +kernel)
    isSeamPairing_turn2 (by decide +kernel) (fun u => ([0, 1, 5, 6, 10, 11] : List
        (Fin 12)).contains (dartNo u))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) offTurn2 fun _ _ => rfl
  exact eq_smul_of_smul_eq h

/-- The turn `turn3` is `ω` times the identity. -/
theorem turn3_eq :
    (DisCob.ofSurface turn3 : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
      (ω : R) • 𝟙 (DisCob.of (S₀ iso₀)) := by
  unfold turn3
  have h := TableTurn.smul_ofSurface_eq_id (R := R) (ω := ω) loops₀
    (⟨crossingNo₀ 1, by decide +kernel⟩, true) (by decide +kernel)
    isSeamPairing_turn3 (by decide +kernel) (fun u => ([0, 1, 6, 10] : List (Fin 12)).contains
        (dartNo u))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) offTurn3 fun _ _ => rfl
  exact eq_smul_of_smul_eq h

/-- The turn `turn4` is `ω⁻¹` times the identity. -/
theorem turn4_eq :
    (DisCob.ofSurface turn4 : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
      ((ω⁻¹ : Rˣ) : R) • 𝟙 (DisCob.of (S₁ isoV₁)) := by
  unfold turn4
  have h := TableTurn.smul_ofSurface_eq_id (R := R) (ω := ω) loops₁
    (⟨crossingNo₁ 0, by decide +kernel⟩, false) (by decide +kernel)
    isSeamPairing_turn4 (by decide +kernel) (fun u => ([2, 4] : List (Fin 12)).contains (dartNo u))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) offTurn4 fun _ _ => rfl
  exact eq_smul_of_smul_eq h

/-- The turn `turn5` is `ω` times the identity. -/
theorem turn5_eq :
    (DisCob.ofSurface turn5 : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
      (ω : R) • 𝟙 (DisCob.of (S₀ isoV₀)) := by
  unfold turn5
  have h := TableTurn.smul_ofSurface_eq_id (R := R) (ω := ω) loops₀
    (⟨crossingNo₀ 1, by decide +kernel⟩, true) (by decide +kernel)
    isSeamPairing_turn5 (by decide +kernel) (fun u => ([0, 6] : List (Fin 12)).contains (dartNo u))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) offTurn5 fun _ _ => rfl
  exact eq_smul_of_smul_eq h

/-- The turn `turn6` is `ω⁻¹` times the identity. -/
theorem turn6_eq :
    (DisCob.ofSurface turn6 : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
      ((ω⁻¹ : Rˣ) : R) • 𝟙 (DisCob.of (S₁ isoT₁)) := by
  unfold turn6
  have h := TableTurn.smul_ofSurface_eq_id (R := R) (ω := ω) loops₁
    (⟨crossingNo₁ 0, by decide +kernel⟩, false) (by decide +kernel)
    isSeamPairing_turn6 (by decide +kernel) (fun u => ([2, 4, 7, 9] : List (Fin 12)).contains
        (dartNo u))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) offTurn6 fun _ _ => rfl
  exact eq_smul_of_smul_eq h

/-- The turn `turn7` is `ω` times the identity. -/
theorem turn7_eq :
    (DisCob.ofSurface turn7 : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
      (ω : R) • 𝟙 (DisCob.of (S₀ straight₀)) := by
  unfold turn7
  have h := TableTurn.smul_ofSurface_eq_id (R := R) (ω := ω) loops₀
    (⟨crossingNo₀ 1, by decide +kernel⟩, true) (by decide +kernel)
    isSeamPairing_turn7 (by decide +kernel) (fun u => ([0, 6] : List (Fin 12)).contains (dartNo u))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) offTurn7 fun _ _ => rfl
  exact eq_smul_of_smul_eq h

/-- The turn `turn8` is `ω⁻¹` times the identity. -/
theorem turn8_eq :
    (DisCob.ofSurface turn8 : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
      ((ω⁻¹ : Rˣ) : R) • 𝟙 (DisCob.of (S₁ isoV₁)) := by
  unfold turn8
  have h := TableTurn.smul_ofSurface_eq_id (R := R) (ω := ω) loops₁
    (⟨crossingNo₁ 2, by decide +kernel⟩, false) (by decide +kernel)
    isSeamPairing_turn8 (by decide +kernel) (fun u => ([3, 8] : List (Fin 12)).contains (dartNo u))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) offTurn8 fun _ _ => rfl
  exact eq_smul_of_smul_eq h

end ClarkMorrisonWalker.CyclicClosure

end
