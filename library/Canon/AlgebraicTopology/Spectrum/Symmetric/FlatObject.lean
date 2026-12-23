import Canon.AlgebraicTopology.Spectrum.Symmetric.SmashProduct
import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.SymmetricSpectrum

/-- The bimorphism `b ∘ (A ∧ f) : (A, X) → Z` of a bimorphism `b : (A, Y) → Z` and a map
`f : X → Y`, levelwise `b_{p,q} ∘ (Aₚ ∧ f_q)`.
See more: Schwede, Symmetric spectra, Definition 5.41 (continued), p. 98.
Catalogue: ht-def-flat-symmetric-spectrum. -/
def Bimorphism.precompRight {A X Y Z : SymmetricSpectrum.{u}} (b : Bimorphism A Y Z)
    (f : X ⟶ Y) : Bimorphism A X Z where
  b p q k h := (A.X p ◁ Hom.app f q) ≫ b.b p q k h
  base_left p q k h := by
    rw [← whisker_exchange_assoc, b.base_left, comp_toUnit_assoc]
  base_right p q k h := by
    rw [← whiskerLeft_comp_assoc, Hom.base f q, b.base_right]
  equivariant p q k h γ τ := by
    rw [tensorHom_comp_whiskerLeft_assoc, Hom.act f q τ, ← whiskerLeft_comp_tensorHom_assoc,
      b.equivariant, Category.assoc]
  σ_right p q := by
    rw [← whiskerLeft_comp_assoc, Hom.σ f q, whiskerLeft_comp_assoc, b.σ_right,
      associator_inv_naturality_middle_assoc, comp_whiskerRight, Category.assoc]
  σ_left p q := by
    have hτ : (Hom.app f q ▷ Δ[1]) ≫ lift (snd _ _) (fst _ _) =
        lift (snd _ _) (fst _ _) ≫ (Δ[1] ◁ Hom.app f q) := by
      ext
      · simp only [Monoidal.tensorObj_obj, comp_lift, whiskerRight_snd, whiskerRight_fst,
          lift_fst, Functor.Monoidal.snd_app, lift_whiskerLeft]
      · simp only [Monoidal.tensorObj_obj, comp_lift, whiskerRight_snd, whiskerRight_fst,
          lift_snd, NatTrans.comp_app, Functor.Monoidal.fst_app, lift_whiskerLeft]
    simp only [comp_whiskerRight, Category.assoc]
    rw [b.σ_left, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, ← hτ, whiskerLeft_comp_assoc,
      associator_naturality_middle_assoc]

/-- The map `A ∧ f : A ∧ X → A ∧ Y` of `f : X → Y`: the unique map whose composite with the
universal bimorphism `i : (A, X) → A ∧ X` is `i_{A,Y} ∘ (A ∧ f)`, levelwise
`(A ∧ f) ∘ i_{p,q} = i_{p,q} ∘ (Aₚ ∧ f_q)`.
See more: Schwede, Symmetric spectra, Definition 5.41 (continued), p. 98.
Catalogue: ht-def-flat-symmetric-spectrum. -/
noncomputable def smashWhiskerLeft (A : SymmetricSpectrum.{u}) {X Y : SymmetricSpectrum.{u}}
    (f : X ⟶ Y) [(bimorphisms A X).IsCorepresentable] [(bimorphisms A Y).IsCorepresentable] :
    smash A X ⟶ smash A Y :=
  (bimorphisms A X).corepresentableBy.homEquiv.symm
    ((smashBimorphism A Y).precompRight f)

/-- A flat symmetric spectrum: `A` such that `A ∧ −` preserves level cofibrations, i.e. for every
`f : X → Y` with each `fₙ` a monomorphism of simplicial sets, each `(A ∧ f)ₙ` is a monomorphism.
(The analogy: a module is flat if tensoring with it preserves monomorphisms; for symmetric spectra
of simplicial sets the level cofibrations are exactly the monomorphisms.)
The smash products are the chosen corepresenting objects `coreprX`; any other choice differs by
an isomorphism under `A ∧ X` and `A ∧ Y` compatible with the universal bimorphisms, and levelwise
monomorphisms are invariant under such isomorphisms, so the condition does not depend on this
choice. Degenerate cases: `A = ∗` is flat (`∗ ∧ −` is constant at the initial spectrum), and for
`f = 𝟙` the condition holds for every `A`.
Simplicial context only: the source's definition is also printed for symmetric spectra of spaces,
where a level cofibration has every `fₙ` a cofibration of pointed spaces (a retract of a pointed
cell complex); that notion is not rendered, and `Mono` would not be the right condition there.
Conditional on the smash products: `X`, `Y` range over the spectra with
`(bimorphisms A X).IsCorepresentable` and `(bimorphisms A Y).IsCorepresentable`. Every pair has a
smash product (Schwede, Construction 5.6), but that is not proved here; so `IsFlat A`
says that `A ∧ −` preserves level cofibrations only between spectra whose smash with `A` exists.
Not claimed: that `IsFlat A` is the source's condition for an `A` whose smash products are not all
known to exist.
See more: Schwede, Symmetric spectra, Definition 5.41 (continued), p. 98.
Catalogue: ht-def-flat-symmetric-spectrum. -/
def IsFlat : ObjectProperty SymmetricSpectrum.{u} := fun A =>
  ∀ ⦃X Y : SymmetricSpectrum.{u}⦄ (f : X ⟶ Y) [(bimorphisms A X).IsCorepresentable]
    [(bimorphisms A Y).IsCorepresentable], (∀ n, Mono (Hom.app f n)) →
      ∀ n, Mono (Hom.app (smashWhiskerLeft A f) n)

end SSet.SymmetricSpectrum
