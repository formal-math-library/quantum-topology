/-
Sectors of constant defects.
-/
import Canon.ConformalNet.Sector
import Canon.Lemmas.ConformalNet.Dual.Boundary

/-!
# Sectors of constant defects

When all values of a defect between trivial nets are one algebra, a representation of the algebra
is a sector from the defect to the identity defect: the intervals around the upper defect point act
by the representation and everything else by scalars.

## Main definitions

* `ConformalNet.BicolouredNet.constantSector`: the sector.
-/

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace BicolouredNet

variable {G : BicolouredNet Net.trivial Net.trivial} {M : VonNeumannAlgCat.{0}}
  (θ' : ∀ I, (G.alg I).Elements →ₗ[ℂ] M.Elements)
  (hθ' : ∀ I : BiInterval, IsOrientedHom (I.positive = true) (θ' I))
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : M.Elements →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- A scalar of the trivial net acts as itself. -/
theorem constantSector_scalar {p q : Prop} {N : VonNeumannAlgCat.{0}}
    {φ : scalarAlgebra.Elements →ₗ[ℂ] N.Elements} (hφ : IsOrientedHom p φ)
    {ψ : N.Elements →ₗ[ℂ] M.Elements} (hψ : IsOrientedHom q ψ) (x : scalarAlgebra.Elements) :
    π (ψ (φ x)) = Exchange.value x • (1 : H →L[ℂ] H) := by
  rw [Net.map_scalar hφ x]
  show π (ψ (Exchange.value x • 1)) = _
  rw [map_smul, hψ.map_one, map_smul, map_one]

/-- A representation of the algebra of a constant defect as a sector to the identity defect. -/
def constantSector (hnat : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x,
    θ' J (G.map f x) = θ' I x) (hπ : IsNormalMap fun m => π m) :
    Sector G (BicolouredNet.identity Net.trivial) where
  space := H
  white _ _ := act H
  black _ _ := act H
  upper I hI := compHom π (θ' I) (hθ' I) hI.1
  lower _ _ := act H
  white_normal _ _ := isNormalMap_act H
  black_normal _ _ := isNormalMap_act H
  upper_normal I hI := isNormalMap_comp (φ := fun x => θ' I x) (π := fun m => π m)
    (hθ' I).normal hπ
  lower_normal _ _ := isNormalMap_act H
  white_incl _ _ _ _ _ := rfl
  black_incl _ _ _ _ _ := rfl
  upper_incl {_ K} _ _ _ _ x := congrArg π (hnat _ x)
  lower_incl _ _ _ _ _ := rfl
  upper_white {_ I} _ _ _ x := constantSector_scalar π (G.white_oriented _) (hθ' I) x
  upper_black {_ I} _ _ _ x := constantSector_scalar π (G.black_oriented _) (hθ' I) x
  lower_white _ _ _ _ := rfl
  lower_black _ _ _ _ := rfl
  white_white_comm _ _ _ x y := (ofSpace H).left_right_comm x y
  black_black_comm _ _ _ x y := (ofSpace H).left_right_comm x y
  white_black_comm _ _ x y := (ofSpace H).left_right_comm x y
  white_upper_comm _ _ _ _ _ := (smul_one_mul _ _).trans (mul_smul_one _ _).symm
  black_upper_comm _ _ _ _ _ := (smul_one_mul _ _).trans (mul_smul_one _ _).symm
  white_lower_comm _ _ _ x y := (ofSpace H).left_right_comm x y
  black_lower_comm _ _ _ x y := (ofSpace H).left_right_comm x y
  upper_lower_comm _ _ _ _ _ _ := (mul_smul_one _ _).trans (smul_one_mul _ _).symm

end BicolouredNet

end ConformalNet
