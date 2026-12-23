import Canon.AlgebraicGeometry.IndCoh.FormalCompletionRan

universe v u

open CategoryTheory Limits Opposite MonoidalCategory Simplicial

noncomputable section

namespace AlgebraicGeometry

/-- `IndCoh*(Y)` for an ind-scheme `Y` with a finite cover by ind-affine Zariski-open `U_i ⊆ Y`
(meeting every field-valued point), glued by Zariski descent: a limit of the `IndCoh*(U_σ)`,
`U_σ = ⋂_{i∈σ} U_i`, along the restrictions for `σ ⊆ τ`. `F` is the assignment `U ↦ IndCoh*(U)`
with its restrictions (the source's, on ind-affine ind-schemes; only its values at the `U_σ`
enter). The limit is taken strictly in `SSet` (no isofibrations of quasicategories in the
imports).
The source uses an instance of this construction in §A.3.3.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §A.2.5, unnumbered.
Catalogue: rt-con-extension-y-indcoh-ind-schemes-finite-ind-affine-open-cover. -/
structure IndCohStarGluing (F : (AffineScheme.{u}ᵒᵖ ⥤ Type u)ᵒᵖ ⥤ SSet.{u}) (n : ℕ) where
  /-- The ind-scheme `Y`. -/
  Y : AffineScheme.{u}ᵒᵖ ⥤ Type u
  /-- `Y` is an ind-scheme. -/
  isIndScheme : IsIndScheme Y
  /-- The pieces `U_i ⊆ Y`, as sub-prestacks (so `U_i → Y` is a monomorphism). -/
  U : Fin n → Subfunctor Y
  /-- Each `U_i ⊆ Y` is Zariski-open: over every `s : T → Y`, `T` affine, it is an open
  `W ⊆ T` (a `g : T' → T` factors through `U_i` exactly when it lands in `W`). -/
  isOpen (i : Fin n) {T : AffineScheme.{u}} (s : Y.obj (op T)) :
    ∃ W : (AffineScheme.forgetToScheme.obj T).Opens, ∀ {T' : AffineScheme.{u}} (g : T' ⟶ T),
      Y.map g.op s ∈ (U i).obj (op T') ↔ Set.range (AffineScheme.forgetToScheme.map g).base ⊆ W
  /-- Each `U_i` is an ind-affine ind-scheme. -/
  isIndAffine (i : Fin n) : IsIndAffine (U i).toFunctor
  /-- The `U_i` cover `Y`: every field-valued point of `Y` lies in some `U_i`. -/
  covers (K : Type u) [Field K] (y : Y.obj (op (AffineScheme.Spec.obj (op (.of K))))) :
    ∃ i, y ∈ (U i).obj _
  /-- Each `IndCoh*(U_σ) = F(U_σ)` is a stable quasicategory. -/
  isStable (σ : {σ : Finset (Fin n) // σ.Nonempty}) : ((indCohStarCechDiagram F U).obj σ).IsStable
  /-- `IndCoh*(Y)` with its restrictions to the `IndCoh*(U_σ)`. -/
  glued : Cone (indCohStarCechDiagram F U)
  /-- `IndCoh*(Y)` is the (strict) limit of the `IndCoh*(U_σ)`. -/
  isLimit : IsLimit glued

end AlgebraicGeometry
