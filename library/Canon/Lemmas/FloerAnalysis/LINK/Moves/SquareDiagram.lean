/-
The grid diagram of pairs of points at the centres of squares.
-/
import Canon.Grid.Diagram
import Canon.Lemmas.Grid.Diagram

/-!
# The grid of pairs in grid position

Pairs `i` of points lie at the centres of squares with second coordinate `ρ i`, and the first
point of the pair `i` shares the first coordinate `χ i` with the second point of its successor
`π i`.  When no pair is its own successor this is a grid diagram with an `O` at the first points
and an `X` at the second ones, in which the cycles of `π` are the components.

## Main definitions

* `FloerAnalysis.Link.squareDiagram`: the grid diagram.

## Main results

* `FloerAnalysis.Link.squareDiagram_next`: the successor of a column.
* `FloerAnalysis.Link.exists_squareComponentEquiv`: the numbering of the components.
-/

open _root_.Grid (Diagram)

noncomputable section

namespace FloerAnalysis.Link

variable {k r : ℕ} (χ ρ π : Equiv.Perm (Fin k)) (hπ : ∀ i, π i ≠ i)

/-- The grid diagram with the `O` of the column `ρ i` in the row `χ i` and the `X` in the row
`χ (π⁻¹ i)`. -/
def squareDiagram : Diagram k where
  O := ρ.symm.trans χ
  X := ρ.symm.trans (π.symm.trans χ)
  O_ne_X j h := hπ (ρ.symm j) (π.symm.injective (by
    rw [Equiv.symm_apply_apply]
    exact χ.injective h))

/-- The row of the `O` of a column. -/
@[simp]
theorem squareDiagram_O (i : Fin k) : (squareDiagram χ ρ π hπ).O (ρ i) = χ i := by
  simp [squareDiagram]

/-- The row of the `X` of a column. -/
@[simp]
theorem squareDiagram_X (i : Fin k) :
    (squareDiagram χ ρ π hπ).X (ρ i) = χ (π.symm i) := by
  simp [squareDiagram]

/-- The next column along the link is that of the successor. -/
theorem squareDiagram_next (i : Fin k) : (squareDiagram χ ρ π hπ).next (ρ i) = ρ (π i) := by
  rw [Diagram.next, Equiv.Perm.mul_apply, squareDiagram_O]
  exact (Equiv.symm_apply_eq _).2 (by simp)

/-- The powers of the successor. -/
theorem squareDiagram_next_zpow (q : ℤ) (i : Fin k) :
    ((squareDiagram χ ρ π hπ).next ^ q) (ρ i) = ρ ((π ^ q) i) := by
  have h : (squareDiagram χ ρ π hπ).next = ρ * π * ρ⁻¹ := Equiv.ext fun j => by
    obtain ⟨i, rfl⟩ := ρ.surjective j
    simp [squareDiagram_next]
  rw [h, conj_zpow]
  simp

/-- **The components are numbered** by a distribution of the pairs whose classes are the cycles of
the successor. -/
theorem exists_squareComponentEquiv {comp : Fin k → Fin r} (hcomp : ∀ i, comp (π i) = comp i)
    (hcycle : ∀ i j, comp j = comp i → π.SameCycle i j) (hsurj : Function.Surjective comp) :
    ∃ e : (squareDiagram χ ρ π hπ).Component ≃ Fin r,
      ∀ i, e ((squareDiagram χ ρ π hπ).comp (ρ i)) = comp i := by
  set G := squareDiagram χ ρ π hπ
  have hnext : ∀ j, comp (ρ.symm (G.next j)) = comp (ρ.symm j) := fun j => by
    obtain ⟨i, rfl⟩ := ρ.surjective j
    simp [G, squareDiagram_next, hcomp]
  have hinv : ∀ (q : ℤ) j, comp (ρ.symm ((G.next ^ q) j)) = comp (ρ.symm j) := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih => intro j; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hnext]
    | pred q ih =>
      intro j
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← hnext (G.next⁻¹ j)]
      simp
  let f : G.Component → Fin r := Quotient.lift (fun j => comp (ρ.symm j)) fun a b ⟨q, hq⟩ => by
    rw [← hq, hinv]
  have hf : ∀ i, f (G.comp (ρ i)) = comp i := fun i =>
    (show f (G.comp (ρ i)) = comp (ρ.symm (ρ i)) from rfl).trans (by rw [Equiv.symm_apply_apply])
  refine ⟨Equiv.ofBijective f ⟨?_, fun c => ?_⟩, hf⟩
  · intro a b hab
    obtain ⟨a, rfl⟩ := G.comp_surjective a
    obtain ⟨b, rfl⟩ := G.comp_surjective b
    obtain ⟨q, hq⟩ := hcycle (ρ.symm a) (ρ.symm b) hab.symm
    refine G.comp_eq_comp_iff.2 ⟨q, ?_⟩
    conv_lhs => rw [← ρ.apply_symm_apply a, squareDiagram_next_zpow, hq]
    rw [Equiv.apply_symm_apply]
  · obtain ⟨i, rfl⟩ := hsurj c
    exact ⟨G.comp (ρ i), hf i⟩

end FloerAnalysis.Link

end
