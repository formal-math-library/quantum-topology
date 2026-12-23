import Canon.AlgebraicTopology.TQFT.ModularFunctor.SliceValue

open ExtendedSurface ModularFunctor.LabelSet TensorProduct
open scoped DirectSum

noncomputable section

namespace ModularFunctor

/-- `A^n = A ⊔ ⋯ ⊔ A`: an extended surface with a homeomorphism to one copy of the standard
annulus `A` for each `i : ι`, each copy entering orientation-preservingly, circle `j` of copy `i`
numbered `(i, j)` with the parametrisation of circle `j` of `A`, and zero intersection form (so the
lagrangian is `H₁ = ⊕ᵢ H₁(A)`). `A^n` is the case `ι = Fin n`; `A⁰` is empty.
See more: Walker, On Witten's 3-manifold invariants (1991), §7, p. 60, unnumbered (preliminary
definition).
Catalogue: qt-con-the-n-fold-disjoint-union-a-n-of-the-standard-extended-annul. -/
structure AnnulusStack (A : StandardSurface 2) (ι : Type) where
  /-- The extended surface `A^n`. -/
  surface : ExtendedSurface
  /-- The identification `A^n ≅ A ⊔ ⋯ ⊔ A`, one copy for each `i : ι`. -/
  split : surface.carrier ≃ₜ Σ _ : ι, A.carrier
  /-- The numbering `(i, j) ↦` circle `j` of copy `i`. -/
  numbering : ι × Fin 2 ≃ surface.boundaryIndex
  split_param : ∀ i j t,
    split (surface.param (numbering (i, j)) t) = ⟨i, A.param (A.numbering j) t⟩
  isOrientationPreserving_copy : ∀ i, IsOrientationPreserving A.toExtendedSurface surface
    ⟨fun y => split.symm ⟨i, y⟩, split.symm.continuous.comp continuous_sigmaMk⟩
  form_eq_zero : surface.form = 0

variable {L : Type} [ModularFunctor.LabelSet L]

/-- `A^n_l = (A, (a₁, â₁)) ⊔ ⋯ ⊔ (A, (aₙ, âₙ))`: circle `1` of copy `i` labeled `aᵢ = l i`,
circle `2` labeled `âᵢ`.
See more: Walker, On Witten's 3-manifold invariants (1991), §7, p. 60, unnumbered (preliminary
definition).
Catalogue: qt-con-the-labeled-annulus-stack-a-n-l-for-a-sequence-of-labels-l. -/
def AnnulusStack.labeled {A : StandardSurface 2} {ι : Type} (S : AnnulusStack A ι) (l : ι → L) :
    LabeledExtendedSurface L :=
  ⟨S.surface, fun k =>
    ![l (S.numbering.symm k).1, dual (l (S.numbering.symm k).1)] (S.numbering.symm k).2⟩

end ModularFunctor
