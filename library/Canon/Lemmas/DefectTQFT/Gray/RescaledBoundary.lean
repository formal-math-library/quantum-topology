/-
Places of the outgoing end of a ball on the boundary of a box.
-/
import Canon.DefectTQFT.Gray.Presentation

/-!
# The boundary of a box as a rescaled sphere

A sphere attached as the boundary of a box after a rescaling covers this boundary, with faces on the
corresponding faces, and where the rescaling keeps the lines across the surfaces these lines sit on
lines across the surfaces.

## Main results

* `DefectTQFT.StratifiedComplex.PictureIso.IsRescaledBoundary.exists_sitsAt`,
  `DefectTQFT.StratifiedComplex.PictureIso.IsRescaledBoundary.exists_point`,
  `DefectTQFT.StratifiedComplex.PictureIso.IsRescaledBoundary.lines`.
-/

namespace DefectTQFT.StratifiedComplex.PictureIso

universe u

variable {D : DefectData.{u} 3} {N : DefectObj D} {W : StratifiedComplex D.Label 0}
  {X : Set (Fin 3 → ℝ)} {μ ν : (Fin 3 → ℝ) → Mark D.Label}
  {n n' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} {φ : W.PictureIso X μ n}
  {ψ : N.complex.PictureIso cubeBoundary ν n'} {m : ℕ → ℕ} {size : Fin 3 → ℝ}
  {K : (Fin 3 → ℝ) → Prop}

/-- A point of an attached object sits at one place only. -/
theorem SitsAt.unique {x : N.complex.Space} {r r' : Fin 3 → ℝ} (h : φ.SitsAt m x r)
    (h' : φ.SitsAt m x r') : r = r' := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨y', hy', rfl⟩ := h'
  rw [Subtype.ext (hy.trans hy'.symm)]

namespace IsRescaledBoundary

/-- Every point sits on the faces that correspond to its own. -/
theorem exists_sitsAt (h : φ.IsRescaledBoundary ψ m size K) (x : N.complex.Space) :
    ∃ r, φ.SitsAt m x r ∧ ∀ i, ((ψ.toHomeomorph x).1 i = 0 → r i = 0) ∧
      ((ψ.toHomeomorph x).1 i = 1 → r i = size i) := by
  obtain ⟨ρ, hf, -, hs⟩ := h
  exact ⟨_, hs x, hf _⟩

/-- The boundary of the box is covered. -/
theorem exists_point (h : φ.IsRescaledBoundary ψ m size K) {r : Fin 3 → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc 0 (size i)) (hb : ∃ i, r i = 0 ∨ r i = size i) :
    ∃ x : N.complex.Space, φ.SitsAt m x r := by
  obtain ⟨ρ, -, -, hs⟩ := h
  refine ⟨ψ.toHomeomorph.symm (ρ.symm ⟨r, hr, hb⟩), ?_⟩
  simpa using hs (ψ.toHomeomorph.symm (ρ.symm ⟨r, hr, hb⟩))

/-- Where the rescaling keeps the lines along the first axis, they sit on such lines. -/
theorem lines (h : φ.IsRescaledBoundary ψ m size K) {x x' : N.complex.Space} {r r' : Fin 3 → ℝ}
    (hr : φ.SitsAt m x r) (hr' : φ.SitsAt m x' r') (hx : K (ψ.toHomeomorph x).1)
    (hl : ∀ j, j ≠ 0 → (ψ.toHomeomorph x').1 j = (ψ.toHomeomorph x).1 j) :
    ∀ j, j ≠ 0 → r' j = r j := by
  obtain ⟨ρ, -, hk, hs⟩ := h
  rw [hr.unique (hs x), hr'.unique (hs x')]
  exact hk _ _ hx hl

end IsRescaledBoundary

end DefectTQFT.StratifiedComplex.PictureIso
