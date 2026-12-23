import Canon.AlgebraicGeometry.IndScheme.Basic
import Canon.AlgebraicGeometry.IndScheme.Formal
import Canon.AlgebraicGeometry.Prestack.FormalCompletion
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Adjoin.Basic

universe u

open CategoryTheory Limits Opposite LaurentPolynomial

namespace AlgebraicGeometry

namespace AffineScheme

/-- The completion of a prestack `Z` (an ind-scheme) along `y : Y → Z` (a closed subscheme): the
direct limit, i.e. union in `Z`, of the closed subschemes `Y' ⊂ Z` with `Y'_red = Y_red`, where
`Y'_red = Y_red` means that `Y'` and `Y` have the same points over every reduced affine scheme.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.11.1, unnumbered.
Catalogue: rt-def-formal-completion-along-subscheme. -/
def completionAlong {Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} {Y : Scheme.{u}}
    (y : Scheme.affinePoints.obj Y ⟶ Z) : Subfunctor Z where
  obj S := {z | ∃ (Y' : Scheme.{u}) (y' : Scheme.affinePoints.obj Y' ⟶ Z), IsClosedEmbedding y' ∧
    (∀ T : AffineScheme.{u}, IsReduced T.obj →
      Set.range (y'.app (op T)) = Set.range (y.app (op T))) ∧ z ∈ Set.range (y'.app S)}
  map {S S'} g z := by
    rintro ⟨Y', y', hy', hred, w, rfl⟩
    exact ⟨Y', y', hy', hred, _, NatTrans.naturality_apply y' g w⟩

/-- The reduced part `X_red` of a prestack `X` (for `X = lim Xα` an ind-scheme, `lim (Xα)_red`):
the sub-prestack of the points of `X` that factor through a closed embedding `W → X` from a
reduced scheme `W`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.11.1, unnumbered.
Catalogue: rt-def-reduced-ind-scheme. -/
def reducedPart (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Subfunctor X where
  obj S := {x | ∃ (W : Scheme.{u}) (_ : IsReduced W) (w : Scheme.affinePoints.obj W ⟶ X),
    IsClosedEmbedding w ∧ x ∈ Set.range (w.app S)}
  map {S S'} g x := by
    rintro ⟨W, hW, w, hw, v, rfl⟩
    exact ⟨W, hW, w, hw, _, NatTrans.naturality_apply w g v⟩

end AffineScheme

/-- An ind-scheme `X` is reduced if `X_red = X`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.11.1, unnumbered.
Catalogue: rt-def-reduced-ind-scheme. -/
def IsReducedIndScheme (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  IsIndScheme X ∧ AffineScheme.reducedPart X = ⊤

namespace Scheme.IdealSheafData

variable {S : Scheme.{u}} (I : S.IdealSheafData)

/-- The thickenings of the closed subscheme `D` of `S` cut out by `I`: the closed subschemes
`D' ⊂ S` (ideal sheaves `J`) with `D'_red = D_red`, i.e. with the same support as `I`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.12.2. -/
abbrev Thickening : Type u := {J : S.IdealSheafData // J.support = I.support}

/-- The diagram of thickenings `D' ⊂ S` of `D`, with their closed immersions into `S`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.12.2. -/
noncomputable def thickeningDiagram : (Thickening I)ᵒᵖ ⥤ Over S :=
  (show Monotone (Subtype.val : Thickening I → S.IdealSheafData) from fun _ _ h => h).functor.op ⋙
    subschemeFunctor S

/-- The formal completion `Ŝ` of `S` along `D`: the colimit of the thickenings `D' ⊂ S` of `D` in
prestacks.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.12.2. -/
noncomputable def formalCompletion : AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  colimit ((thickeningDiagram I ⋙ Over.forget S) ⋙ Scheme.affinePoints)

/-- The natural morphism `π : Ŝ → S`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.12.2. -/
noncomputable def formalCompletionι : formalCompletion I ⟶ Scheme.affinePoints.obj S :=
  colimit.desc _ (Scheme.affinePoints.mapCocone ((Over.forgetCocone S).whisker _))

/-- The ring `Γ(Ŝ, O) = lim Γ(D', O)` of regular functions on `Ŝ`, over the thickenings `D'`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.12.2. -/
noncomputable abbrev regularFunctions : CommRingCat.{u} :=
  limit ((thickeningDiagram I ⋙ Over.forget S).op ⋙ Scheme.Γ)

/-- The projection `Γ(Ŝ, O) → Γ(D', O)` to the ring of a thickening `D'`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.12.2. -/
noncomputable def regularFunctionsπ (J : (Thickening I)ᵒᵖ) :
    regularFunctions I ⟶ Γ((thickeningDiagram I ⋙ Over.forget S).obj J, ⊤) :=
  limit.π _ (op J)

/-- The scheme `Ŝ0 = Spec Γ(Ŝ, O)` of the formal completion `Ŝ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.12.2. -/
noncomputable abbrev formalCompletionHull : Scheme.{u} := Spec (regularFunctions I)

/-- The natural morphism `i : Ŝ → Ŝ0`, on each thickening `D' → Spec Γ(D') → Spec Γ(Ŝ)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.12.2. -/
noncomputable def toFormalCompletionHull :
    formalCompletion I ⟶ Scheme.affinePoints.obj (formalCompletionHull I) :=
  colimit.desc _ (Scheme.affinePoints.mapCocone
    { pt := formalCompletionHull I
      ι :=
        { app J := Scheme.toSpecΓ _ ≫ Spec.map (regularFunctionsπ I J)
          naturality J J' f := by
            have h : regularFunctionsπ I J' ≫ ((thickeningDiagram I ⋙ Over.forget S).map f).appTop =
                regularFunctionsπ I J := limit.w _ f.op
            dsimp only [Functor.const_obj_map]
            rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp, h]
            exact (Category.comp_id _).symm } })

end Scheme.IdealSheafData

variable {A : Type u} [CommRing A]

/-- The formal completion `X̂_Z := Spec Â_I` of `X = Spec A` along `Z = Spec (A ⧸ I)`: the
spectrum of the `I`-adic completion of `A`.
See more: Heinloth, Uniformization of G-bundles, §2, unnumbered, p. 5.
Catalogue: rt-not-formal-completion-scheme-along-closed-subscheme. -/
noncomputable abbrev adicCompletionSpec (I : Ideal A) : Scheme.{u} :=
  Spec (CommRingCat.of (AdicCompletion I A))

/-- The natural morphism `X̂_Z → X`, induced by `A → Â_I`.
See more: Heinloth, Uniformization of G-bundles, §2, unnumbered, p. 5.
Catalogue: rt-not-formal-completion-scheme-along-closed-subscheme. -/
noncomputable def adicCompletionSpecι (I : Ideal A) :
    adicCompletionSpec I ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (AdicCompletion I A)))

/-- The coordinate ring `A[ℏ, Iℏ⁻¹]` of the deformation to the normal cone of `Z = V(I)` in
`X = Spec A`: the subalgebra of `A[ℏ^{±1}]` generated by `ℏ` and the `fℏ⁻¹` with `f ∈ I`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 4, prose.
Catalogue: rt-def-deformation-normal-cone. -/
noncomputable def _root_.Ideal.deformationToNormalConeAlgebra (I : Ideal A) :
    Subalgebra A A[T;T⁻¹] :=
  Algebra.adjoin A (insert (T 1) ((fun f => C f * T (-1)) '' (I : Set A)))

/-- The deformation to the normal cone `N_X Z = Spec A[ℏ, Iℏ⁻¹]` of `Z = V(I)` in `X = Spec A`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 4, prose.
Catalogue: rt-def-deformation-normal-cone. -/
noncomputable def deformationToNormalCone (I : Ideal A) : Scheme.{u} :=
  Spec (CommRingCat.of (Ideal.deformationToNormalConeAlgebra I))

/-- The morphism `N_X Z → X × 𝔸¹ = Spec A[ℏ]`, induced by `A[ℏ] → A[ℏ, Iℏ⁻¹]`, `ℏ ↦ ℏ`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 4, prose.
Catalogue: rt-def-deformation-normal-cone. -/
noncomputable def deformationToNormalConeι (I : Ideal A) :
    deformationToNormalCone I ⟶ Spec (CommRingCat.of (Polynomial A)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := A)
    (⟨T 1, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ :
      Ideal.deformationToNormalConeAlgebra I)).toRingHom)

end AlgebraicGeometry
