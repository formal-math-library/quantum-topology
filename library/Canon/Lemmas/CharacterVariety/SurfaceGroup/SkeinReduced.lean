/-
The skein algebra of a closed orientable surface group is reduced.
-/
import Canon.Lemmas.CharacterVariety.SkeinCharRingInjective
import Canon.Lemmas.CharacterVariety.SurfaceGroup.LowGenus
import Canon.Lemmas.CharacterVariety.SurfaceGroup.PresentedRepRing
import Canon.Lemmas.CharacterVariety.SurfaceGroup.Reduced

/-!
# The skein algebra of a surface group is reduced

Let `Γ_g` be the group with generators `a₁, b₁, …, a_g, b_g` and the one relator
`[a₁, b₁] ⋯ [a_g, b_g]`, the fundamental group of the closed orientable surface of genus `g`.
For `g ≤ 1` the group is abelian and its skein algebra over `ℂ` is reduced.  For `g ≥ 2` the
skein algebra is the universal character ring (Przytycki–Sikora), a subalgebra of the universal
representation ring, which is the quotient of the polynomial ring on the entries of the
generators by the equations of the relator; that quotient is reduced, so the skein algebra is.

* `CharacterVariety.isReduced_groupSkeinAlgebra_of_isReduced_quotient`: the skein algebra over
  a field of characteristic zero of a presented group is reduced if the quotient of the
  polynomial ring by the equations of the presentation is.
* `CharacterVariety.isReduced_groupSkeinAlgebra_surfaceRelator`: the skein algebra over `ℂ` of
  `Γ_g` is reduced, for every `g`.
-/

namespace CharacterVariety

open Surface (surfaceRelator)

/-- The skein algebra over a field of characteristic zero of a presented group is reduced if the
quotient of the polynomial ring on the entries of the generators by the equations of the
presentation is reduced: the skein algebra is the universal character ring, which lies in the
universal representation ring, and the latter is that quotient. -/
theorem isReduced_groupSkeinAlgebra_of_isReduced_quotient (k : Type*) [Field k] [CharZero k]
    {α : Type*} [DecidableEq α] (rels : Set (FreeGroup α))
    (h : IsReduced (MvPolynomial (α × Fin 2 × Fin 2) k ⧸
      Ideal.span (presentedRelations k rels))) :
    IsReduced (GroupSkeinAlgebra k (PresentedGroup rels)) := by
  obtain ⟨e⟩ := RepRing.nonempty_algEquiv_quotient_presentedRelations k rels
  have hR : IsReduced (RepRing k (PresentedGroup rels)) := isReduced_of_injective e e.injective
  have hC : IsReduced (CharRing k (PresentedGroup rels)) :=
    isReduced_of_injective (CharRing k (PresentedGroup rels)).val Subtype.val_injective
  exact isReduced_of_injective (GroupSkeinAlgebra.equivCharRing k (PresentedGroup rels))
    (GroupSkeinAlgebra.equivCharRing k (PresentedGroup rels)).injective

/-- **The skein algebra over `ℂ` of the fundamental group of a closed orientable surface is
reduced.**  For genus at most `1` the group is abelian; for genus at least `2` the quotient of
the polynomial ring on the entries of the generators by the equations of the relator is
reduced. -/
theorem isReduced_groupSkeinAlgebra_surfaceRelator (g : ℕ) :
    IsReduced (GroupSkeinAlgebra ℂ (PresentedGroup {surfaceRelator g})) := by
  rcases le_or_gt g 1 with hg | hg
  · exact isReduced_groupSkeinAlgebra_surfaceRelator_of_le_one g hg
  · exact isReduced_groupSkeinAlgebra_of_isReduced_quotient ℂ {surfaceRelator g}
      (isReduced_quotient_presentedRelations_surfaceRelator g hg)

end CharacterVariety
