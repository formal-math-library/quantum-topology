/-
The Heegaard splitting along the Clifford torus exists.
-/
import Canon.Export.TQFT.CliffordSplitting
import Canon.Lemmas.WRT.CliffordVectors

/-!
# The splitting along the Clifford torus exists

## Main results

* `Export.CliffordTorus.exists_isCliffordSplitting`: there is a splitting along the Clifford torus,
  with the first solid torus and the collar of that torus.
-/

open WRT

namespace Export.CliffordTorus

/-- There is a splitting along the Clifford torus, with the first solid torus and the collar of that
torus. -/
theorem exists_isCliffordSplitting : ∃ s : HeegaardSplitting Surface.torusOrientation 1,
    IsCliffordSplitting s ∧ s.lower = Clifford.lower ∧ s.bicollar = Clifford.bicollar := by
  obtain ⟨s, hl, -, hb⟩ := Clifford.exists_heegaardSplitting
  refine ⟨s, ⟨fun x => by rw [hl]; rfl, fun u w t => ?_⟩, hl, hb⟩
  rw [hb]
  ext i
  fin_cases i <;> simp [Clifford.bicollar, Complex.spherePair, Clifford.weight]

end Export.CliffordTorus
