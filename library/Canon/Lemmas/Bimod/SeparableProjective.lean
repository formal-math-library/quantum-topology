/-
An algebra of a semisimple category is separable if and only if it is a projective bimodule.
-/
import Canon.Lemmas.Bimod.Regular
import Canon.Lemmas.Bimod.SeparableOfFusion

/-!
# Separable algebras are the projective bimodules over themselves

Douglas, Schommer-Pries and Snyder, *Dualizable tensor categories*, Definition 2.5.1, call an
algebra `A` of a semisimple tensor category separable if its multiplication splits as a map of
`A`-`A`-bimodules, or equivalently if `A` is projective as an `A`-`A`-bimodule.

## Main results

* `TensorCat.isSeparableAlgebra_iff_projective_regular`: the two conditions are equivalent.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : Mon C)

/-- The multiplication, from the free bimodule on the unit object to `A`, is an epimorphism of
bimodules. -/
instance Bimod.epi_freeMul : Epi (Bimod.freeMul A) where
  left_cancellation f g h := by
    have : IsSplitEpi (Bimod.freeMul A).hom := .mk' ⟨_, (congrArg _ (Bimod.freeMul_hom A)).trans
      (section_comp_whiskerLeft_leftUnitor_mul A.X)⟩
    exact _root_.Bimod.hom_ext f g
      ((cancel_epi (Bimod.freeMul A).hom).1 (congrArg _root_.Bimod.Hom.hom h))

/-- **An algebra is separable if and only if it is a projective bimodule over itself**, in a
semisimple tensor category. -/
theorem isSeparableAlgebra_iff_projective_regular (k : Type w) [Field k] [Preadditive C]
    [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] :
    IsSeparableAlgebra A.X ↔ Projective (_root_.Bimod.regular A) := by
  refine ⟨fun hA => ⟨fun {E X} f e _ => ?_⟩, fun _ => ?_⟩
  · obtain ⟨g, hg⟩ := Bimod.exists_comp_comp_eq hA hA
      (fun x => SemisimpleAbelian.exists_regular_of_isSemisimple k x) e
    refine ⟨f ≫ g, ?_⟩
    rw [Category.assoc, (cancel_epi e).1 (hg.trans (Category.comp_id e).symm), Category.comp_id]
  · refine isSeparableAlgebra_of_comp_comp_eq A
      (Projective.factorThru (𝟙 (_root_.Bimod.regular A)) (Bimod.freeMul A)) ?_
    rw [Projective.factorThru_comp, Category.comp_id]

end TensorCat
