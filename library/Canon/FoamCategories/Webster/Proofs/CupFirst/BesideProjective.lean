import Canon.FoamCategories.Webster.Proofs.CupFirst.Beside
import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxProjective

/-!
# The strands beside the box of a cup at the first place

The strands beside the box in front are projective over the algebra of the box, and every element
above is the value of coloured strands.

## Main statements

* `FloerLinks.Webster.CupFirst.projective_besideStrip_boxBelow`: the strands beside are
  projective.
* `FloerLinks.Webster.CupFirst.topValue_surjective`: values give every element above.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open Canon.Stendhal (RedAlgebra)
open FloerLinks.Webster.RedKLR
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {l : ℕ} {ls : Fin (l + 2) → I → ℕ} {ν : Multiset I}

variable (C Q w ls ν) in
/-- The diagrams that begin with the box, as the strands beside it. -/
def besideStripEquiv : BesideStrip (boxBelow C Q w ls ν) ≃ₗ[
    Block C Q w (ls (0 : Fin (l + 1)).castSucc) (ls (0 : Fin (l + 1)).succ)]
      BoxRestriction C Q w ls ν where
  toFun y := ⟨y.val, y.one_mul_val⟩
  invFun y := BesideStrip.mk y.1 y.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable (C Q w ls ν) in
omit [Fintype I] in
/-- The strands beside the box are projective over its algebra. -/
theorem projective_besideStrip_boxBelow :
    Module.Projective (Block C Q w (ls (0 : Fin (l + 1)).castSucc) (ls (0 : Fin (l + 1)).succ))
      (BesideStrip (boxBelow C Q w ls ν)) :=
  have := projective_boxBelow C Q w ls ν
  Module.Projective.of_equiv (besideStripEquiv C Q w ls ν).symm

variable {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν) (hQ : IsParameterPolynomials C Q)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Every element above is the value of coloured strands. -/
theorem topValue_surjective : Function.Surjective (topValue Q ls hν hQ (μ := μ)) :=
  ((TensorProductAlgebra.otherEquiv hQ _ hν).symm.surjective.comp
    (Canon.TensorProductAlgebra.ofStendhal_surjective _ _)).comp cornerValue_surjective

end FloerLinks.Webster.CupFirst

end
