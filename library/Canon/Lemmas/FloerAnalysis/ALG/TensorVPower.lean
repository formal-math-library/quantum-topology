/-
Powers of `V` add under tensor products, compatibly with equivalences and shifts.
-/
import Canon.Lemmas.GridConcordance.Algebra.ShiftCongr
import Canon.Lemmas.GridConcordance.Algebra.TensorEquivalence

/-!
# Adding pairs of basepoints one at a time

Tensoring with the `j`-th and then with the `k`-th power of `V` is tensoring with the
`(j + k)`-th, and commutes with shifts.  So a step that adds one pair of basepoints can be
repeated.

## Main results

* `FloerAnalysis.tensor_wPower_add`, `FloerAnalysis.tensor_wPower_zero`: powers add.
* `FloerAnalysis.equivalent_shift_tensor_wPower_add`: one step of the induction on basepoints.
-/

open GridConcordance GridConcordance.FilteredComplex

namespace FloerAnalysis

/-- The lower generators of a product are those of its two parts. -/
theorem lowCount_append {j k : ℕ} (b : Fin j → Bool) (c : Fin k → Bool) :
    (lowCount (Fin.append b c) : ℤ) = lowCount b + lowCount c := by
  simp only [lowCount, Finset.natCast_card_filter]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The powers of `V` add under tensor products. -/
theorem tensor_wPower_add (C : FilteredComplex) (j k : ℕ) :
    ((C.tensor (wPower j)).tensor (wPower k)).Equivalent (C.tensor (wPower (j + k))) := by
  classical
  refine equivalent_of_entries (C := (C.tensor (wPower j)).tensor (wPower k))
    (C' := C.tensor (wPower (j + k)))
    ((Equiv.prodAssoc C.Generator (Fin j → Bool) (Fin k → Bool)).trans
      (Equiv.prodCongr (Equiv.refl C.Generator) (Fin.appendEquiv j k))) ?_ ?_ ?_
  · rintro ⟨⟨x, (b : Fin j → Bool)⟩, (c : Fin k → Bool)⟩
    change C.maslov x + -(lowCount (Fin.append b c) : ℤ) =
      C.maslov x + -(lowCount b : ℤ) + -(lowCount c : ℤ)
    rw [lowCount_append]
    ring
  · rintro ⟨⟨x, (b : Fin j → Bool)⟩, (c : Fin k → Bool)⟩
    change C.level x + -(lowCount (Fin.append b c) : ℤ) =
      C.level x + -(lowCount b : ℤ) + -(lowCount c : ℤ)
    rw [lowCount_append]
    ring
  · rintro ⟨⟨x, (b : Fin j → Bool)⟩, (c : Fin k → Bool)⟩
      ⟨⟨y, (b' : Fin j → Bool)⟩, (c' : Fin k → Bool)⟩
    refine (tensor_wPower_entry C (j + k) (x, Fin.append b c) (y, Fin.append b' c')).trans ?_
    refine Eq.trans ?_ (tensor_wPower_entry (C.tensor (wPower j)) k ((x, b), c) ((y, b'), c')).symm
    refine Eq.trans ?_ (if_congr Iff.rfl (tensor_wPower_entry C j (x, b) (y, b')).symm rfl)
    have h : Fin.append b c = Fin.append b' c' ↔ c = c' ∧ b = b' := by
      refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
      have h' := (Fin.appendEquiv (α := Bool) j k).injective (a₁ := (b, c)) (a₂ := (b', c')) h
      exact ⟨congrArg Prod.snd h', congrArg Prod.fst h'⟩
    rw [if_congr h rfl rfl]
    by_cases hc : c = c' <;> by_cases hb : b = b' <;> simp [hc, hb]

/-- The empty power of `V` is the unit. -/
theorem tensor_wPower_zero (C : FilteredComplex) : (C.tensor (wPower 0)).Equivalent C := by
  classical
  refine equivalent_of_entries (C := C.tensor (wPower 0)) (C' := C)
    (Equiv.prodUnique C.Generator (Fin 0 → Bool)) ?_ ?_ ?_
  · rintro ⟨x, (b : Fin 0 → Bool)⟩
    change C.maslov x = C.maslov x + -(lowCount b : ℤ)
    simp [lowCount]
  · rintro ⟨x, (b : Fin 0 → Bool)⟩
    change C.level x = C.level x + -(lowCount b : ℤ)
    simp [lowCount]
  · rintro ⟨x, (b : Fin 0 → Bool)⟩ ⟨y, (c : Fin 0 → Bool)⟩
    refine Eq.trans ?_ (tensor_wPower_entry C 0 (x, b) (y, c)).symm
    rw [if_pos (Subsingleton.elim b c)]
    rfl

/-- Tensoring with a power of `V` keeps equivalence. -/
theorem equivalent_tensor_wPower {C C' : FilteredComplex} (h : C.Equivalent C') (k : ℕ) :
    (C.tensor (wPower k)).Equivalent (C'.tensor (wPower k)) := by
  have e := filteredHomotopyEquivalent_tensor_complex h (Equivalent.refl (wPower k))
  rw [tensorBoundary_eq_tensorD] at e
  exact e

/-- **One step of the induction on basepoints**: if `D` is a shift of `C ⊗ V^{⊗ j}`, then
`D ⊗ V^{⊗ k}` is that shift of `C ⊗ V^{⊗ (j + k)}`. -/
theorem equivalent_shift_tensor_wPower_add {C D : FilteredComplex} {j : ℕ} {s t : ℤ}
    (h : D.Equivalent (shiftComplex (C.tensor (wPower j)) s t)) (k : ℕ) :
    (D.tensor (wPower k)).Equivalent (shiftComplex (C.tensor (wPower (j + k))) s t) := by
  refine (equivalent_tensor_wPower h k).trans ?_
  refine Equivalent.trans ?_ (equivalent_shiftComplex (tensor_wPower_add C j k) s t)
  refine equivalent_of_entries
    (C := (shiftComplex (C.tensor (wPower j)) s t).tensor (wPower k))
    (C' := shiftComplex ((C.tensor (wPower j)).tensor (wPower k)) s t)
    (Equiv.refl ((C.Generator × (Fin j → Bool)) × (Fin k → Bool))) ?_ ?_ fun _ _ => rfl
  · rintro ⟨⟨x, (b : Fin j → Bool)⟩, (c : Fin k → Bool)⟩
    change C.maslov x + -(lowCount b : ℤ) + -(lowCount c : ℤ) + s =
      C.maslov x + -(lowCount b : ℤ) + s + -(lowCount c : ℤ)
    ring
  · rintro ⟨⟨x, (b : Fin j → Bool)⟩, (c : Fin k → Bool)⟩
    change C.level x + -(lowCount b : ℤ) + -(lowCount c : ℤ) + t =
      C.level x + -(lowCount b : ℤ) + t + -(lowCount c : ℤ)
    ring

end FloerAnalysis
