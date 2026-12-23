import Canon.AlgebraicTopology.EquivariantCohomology.Borel
import Mathlib.Analysis.Complex.Circle

universe u

open CategoryTheory Limits MonoidalCategory TopCat

namespace BorelCellWidening

open Action

/-- For a closed subgroup `H` of any topological group `G`, the orbit cell `G/H × D⁰` is a finite
`G`-CW complex with one cell, attached along `∂D⁰ = ∅`.

See more: Lurie, A survey of elliptic cohomology, p. 24, prose (§3.4), pdf p. 24.
Catalogue: ht-def-finite-g-cw-complex. -/
theorem exists_finiteCellComplex_orbitCell {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ C : FiniteCellComplex (orbit G H ⊗ trivial G (disk.{u} 0)), C.cells = 1 := by
  have hB : IsEmpty (diskBoundary.{u} 0) := ⟨by
    rintro ⟨⟨p, hp⟩⟩
    simp [EuclideanSpace.norm_eq] at hp⟩
  exact ⟨{
    cells := 1
    skeleton := Fin.cons (orbit G H ⊗ trivial G (diskBoundary.{u} 0))
      fun _ => orbit G H ⊗ trivial G (disk.{u} 0)
    isEmpty_skeleton_zero :=
      ⟨fun x => hB.false (x : (orbit G H ⊗ trivial G (diskBoundary.{u} 0)).V).2⟩
    isotropy := fun _ => H
    isClosed_isotropy := fun _ => hH
    dim := fun _ => 0
    attach := fun i => match i with
      | ⟨0, _⟩ => 𝟙 _
      | ⟨_ + 1, h⟩ => absurd h (by omega)
    incl := fun i => match i with
      | ⟨0, _⟩ => orbitCellInclusion H 0
      | ⟨_ + 1, h⟩ => absurd h (by omega)
    characteristic := fun _ => 𝟙 _
    isPushout := fun i => match i with
      | ⟨0, _⟩ => IsPushout.of_id_fst
      | ⟨_ + 1, h⟩ => absurd h (by omega)
    iso := Iso.refl _
    continuous_action := by
      change Continuous fun p : G × ((G ⧸ H) × (disk.{u} 0 : Type u)) => (p.1 • p.2.1, p.2.2)
      exact (continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd) }, rfl⟩

/-- The widening: the real line written multiplicatively (`Multiplicative ℝ`), a topological group
that is not compact (so not
the compact abelian Lie group `T` of the print), carries a finite `G`-CW complex with one cell,
the orbit `G/{1}` times `D⁰`; its space is not empty.
See more: Lurie, A survey of elliptic cohomology, p. 24, prose (§3.4), pdf p. 24.
Catalogue: ht-def-finite-g-cw-complex. -/
theorem exists_finiteCellComplex_not_compactSpace :
    (∃ C : FiniteCellComplex
        (orbit (Multiplicative ℝ) ⊥ ⊗ trivial (Multiplicative ℝ) (disk.{0} 0)), C.cells = 1) ∧
      Nonempty (orbit (Multiplicative ℝ) ⊥ ⊗ trivial (Multiplicative ℝ) (disk.{0} 0)).V ∧
      ¬ CompactSpace (Multiplicative ℝ) := by
  refine ⟨exists_finiteCellComplex_orbitCell ⊥ ?_, ⟨(QuotientGroup.mk 1, ⟨0, by simp⟩)⟩, ?_⟩
  · simp
  · exact not_compactSpace_iff.2 (inferInstanceAs (NoncompactSpace ℝ))

/-- The printed case back: over the circle, compact and commutative (both in the statement; a Lie
structure is not stated), the
orbit `T/{1}` times `D⁰` is a finite `T`-space with one cell.
See more: Lurie, A survey of elliptic cohomology, p. 24, prose (§3.4), pdf p. 24.
Catalogue: ht-def-finite-g-cw-complex. -/
theorem exists_finiteCellComplex_circle :
    (∃ C : FiniteCellComplex (orbit Circle ⊥ ⊗ trivial Circle (disk.{0} 0)), C.cells = 1) ∧
      CompactSpace Circle ∧ ∀ a b : Circle, a * b = b * a :=
  ⟨exists_finiteCellComplex_orbitCell ⊥ (by simp),
    inferInstance, mul_comm⟩

end BorelCellWidening
