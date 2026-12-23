import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Mathlib.CategoryTheory.Localization.Predicate
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableHomotopyCategory

open CategoryTheory

universe w v v' u u'

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)

variable {D : Type u'} [Category.{v'} D] (L : C ⥤ D) [L.IsLocalization S.stableEquivalence]

/-- Older formulation of the comparison morphism `βₙ : S^{1+n} → S¹ ∧ Sⁿ` in `SHC`: assuming
that evaluation at `ι_{1+n}` is bijective (so `S^{1+n}` represents `π_{1+n}`), `βₙ` is the
unique morphism evaluating to `S¹ ∧ ιₙ`. -/
noncomputable def comparisonMorphismOld (n : ℤ)
    (h : Function.Bijective
      (S.evalFundamentalClass L (1 + n) (X := S.susp.obj (S.gradedSphere n)))) :
    L.obj (S.gradedSphere (1 + n)) ⟶ L.obj (S.susp.obj (S.gradedSphere n)) :=
  (Equiv.ofBijective _ h).symm ((S.trueSusp n).app _ (S.gradedFundamentalClass n))

/-- As it stood:
`βₙ` evaluates at `ι_{1+n}` to `S¹ ∧ ιₙ`. -/
theorem evalFundamentalClass_comparisonMorphism_old (n : ℤ)
    (h : Function.Bijective
      (S.evalFundamentalClass L (1 + n) (X := S.susp.obj (S.gradedSphere n)))) :
    S.evalFundamentalClass L (1 + n) (S.comparisonMorphismOld L n h) =
      (S.trueSusp n).app _ (S.gradedFundamentalClass n) :=
  Equiv.ofBijective_apply_symm_apply _ h _

/-- As it stood:
`βₙ` is the only morphism `S^{1+n} → S¹ ∧ Sⁿ` evaluating to `S¹ ∧ ιₙ`. -/
theorem comparisonMorphism_unique_old (n : ℤ)
    (h : Function.Bijective (S.evalFundamentalClass L (1 + n) (X := S.susp.obj (S.gradedSphere n))))
    (α : L.obj (S.gradedSphere (1 + n)) ⟶ L.obj (S.susp.obj (S.gradedSphere n)))
    (hα : S.evalFundamentalClass L (1 + n) α = (S.trueSusp n).app _ (S.gradedFundamentalClass n)) :
    α = S.comparisonMorphismOld L n h :=
  h.1 (hα.trans (S.evalFundamentalClass_comparisonMorphism_old L n h).symm)

end SymmetricSpectrum.HomotopySetting
