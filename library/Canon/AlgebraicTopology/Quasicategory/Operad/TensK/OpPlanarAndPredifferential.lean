import Canon.AlgebraicTopology.Quasicategory.Operad.TensK

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite TensorProduct

namespace SSet

variable {C C' K O O' : SSet.{u}}

/-- `Op^pl_∞`: a quasi-category with a localization of the nerve of planar ∞-operads at the
equivalences.
See more: Lurie, Higher Algebra, Definition 4.1.3.12.
Catalogue: qt-def-category-of-planar-operads. -/
structure PlanarInfinityOperad.InfinityCategory where
  /-- The ∞-category `Op^pl_∞`. -/
  carrier : SSet.{u + 1}
  quasicategory : carrier.Quasicategory
  /-- The localization map. -/
  loc : nerve PlanarInfinityOperad.{u} ⟶ carrier
  isLocalization : IsLocalizationAt IsPlanarOperadEquivalence loc

/-- A predifferential `α : F → Ω^∞_D ∘ d(F)`: a cocone under `F` with apex `Ω^∞ ∘ d(F)` which is a
differentiation, with `d(F)` in `Exc_*(∏ C_s, Sp(D))` (reduced and excisive in each variable), where
the trivial Kan fibration `Exc_*(∏ C_s, Sp(D)) → Exc_*(∏ C_s, D)` induced by `Ω^∞_D` lifts it.
The defining passage is HA Notation 6.3.5.7, read with ⸤differential of F⸥ for the printed
⸤differential of f⸥, and ⸤determined by F⸥ for the printed ⸤determined by f⸥.
The printed defining sentence puts no condition on `f`; the clause `deriv_mem_exc` is read from
the trivial-Kan-fibration sentence and Example 6.3.5.8. The sibling `SSet.IsPredifferential` does
not carry it. Without `deriv_mem_exc`, `d(F)` is not determined by `F` (not proved here).
`d(F)` is `P.deriv` for any `P : Predifferential C F`; `Sp(D)` and `Ω^∞_D` are modelled by
`spectrumObjects D` and
`omegaInfty D`. The source's regime (`S` nonempty finite, each `C_s` pointed with finite colimits,
`D` differentiable) is dropped here; it belongs to the existence and uniqueness statements.
Not claimed: in that regime a predifferential of every `F` exists and `d(F)` is unique up to
equivalence (HA 6.2.3.13 with 1.4.2.22); nor that `spectrumObjects D` with `omegaInfty D` is
equivalent to `Sp(D) = Exc_*(S^fin_*, D)` with `Ω^∞_D` when `D` has finite limits.
See more: Lurie, Higher Algebra, p. 1179, prose (following Notation 6.3.5.7).
Catalogue: qt-con-the-predifferential-d-f-of-a-functor-f. -/
structure Predifferential {ι : Type u} (C : ι → SSet.{u}) {D : SSet.{u}}
    (F : ((ihom (∏ᶜ C)).obj D) _⦋0⦌) where
  /-- `d(F) : ∏ C_s → Sp(D)`. -/
  deriv : ∏ᶜ C ⟶ (spectrumObjects D : SSet.{u})
  /-- `α : F → Ω^∞_D ∘ d(F)`. -/
  unit : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌
  apex_eq : coconeApex unit = diagramVertex (deriv ≫ omegaInfty D)
  isDifferentiation : IsDifferentiation C unit
  /-- `d(F)` lies in `Exc_*(∏ C_s, Sp(D))`: it is reduced and excisive in each variable. -/
  deriv_mem_exc : IsReducedInEachVariable C deriv ∧ IsExcisiveInEachVariable C (fun _ ↦ 1) deriv

end SSet
