import Canon.AlgebraicTopology.ModelCategory.Transferred
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

open CategoryTheory Limits MonoidalCategory

namespace LiftingComparisonWidening

open MonoidalClosed in
/-- The declaration evaluated at this instance: `A(i*, p*)` in abelian groups enriched over
themselves, at `i` multiplication by `2` on `ℤ` and `p = 𝟙 ℤ`, is an isomorphism of abelian
groups (since `p` is an identity, for any `i` the pair `(i, p)` has the lifting property; the
`2` plays no part).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, (5.11).
Catalogue: ht-not-the-lifting-property-comparison-map-a-i-p. -/
theorem isIso_liftingComparison_two :
    IsIso (liftingComparison (ModuleCat.{0} ℤ)
      (ModuleCat.ofHom (2 • LinearMap.id) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)
      (𝟙 (ModuleCat.of ℤ ℤ))) := by
  let V := ModuleCat.{0} ℤ
  let i : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom (2 • LinearMap.id)
  let E := ModuleCat.of ℤ ℤ
  let s := Functor.PullbackObjObj.ofHasPullback (eHomFunctor V V) i (𝟙 E)
  have e : ((eHomFunctor V V).obj (Opposite.op (ModuleCat.of ℤ ℤ))).map (𝟙 E) = 𝟙 _ := by
    simp; rfl
  have : IsIso (((eHomFunctor V V).obj (Opposite.op (ModuleCat.of ℤ ℤ))).map (𝟙 E)) := by
    rw [e]; infer_instance
  have : IsIso s.snd := inferInstanceAs (IsIso (pullback.snd _ _))
  have : IsIso (s.π ≫ s.snd) := by rw [s.π_snd, e]; infer_instance
  exact IsIso.of_isIso_comp_right s.π s.snd

/-- The source's standing assumption fails at this instance: the enriching category is not
spaces. Its tensor unit `ℤ` is not a terminal object (the identity and the zero map `ℤ ⟶ ℤ`
differ), whereas the tensor unit of spaces, the point, is terminal.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, (5.11).
Catalogue: ht-not-the-lifting-property-comparison-map-a-i-p. -/
theorem isEmpty_isTerminal_tensorUnit : IsEmpty (IsTerminal (𝟙_ (ModuleCat.{0} ℤ))) := by
  refine ⟨fun h => ?_⟩
  have e := congrArg (fun g : 𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ (ModuleCat.{0} ℤ) => g.hom (1 : ℤ))
    (h.hom_ext (𝟙 _) 0)
  change (1 : ℤ) = 0 at e
  exact one_ne_zero e

/-- The contrast, a field restated (`CartesianMonoidalCategory.isTerminalTensorUnit`, true of every
cartesian monoidal category): the tensor unit of Delta-generated spaces, the
monoidal structure of spaces that the module declares, is terminal.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, (5.11).
Catalogue: ht-not-the-lifting-property-comparison-map-a-i-p. -/
theorem nonempty_isTerminal_tensorUnit_deltaGenerated :
    Nonempty (IsTerminal (𝟙_ DeltaGenerated.{0})) :=
  ⟨CartesianMonoidalCategory.isTerminalTensorUnit⟩

end LiftingComparisonWidening
