import Canon.RingTheory.FormalGroup.OneDimensional
import Canon.RingTheory.FormalGroup.OneDimensional.Sanity
import Mathlib.NumberTheory.Padics.PadicIntegers

noncomputable section

namespace HT.Witnesses.RingTheory.FormalGroup.OneDimensional

open _root_.FormalGroup

/-- The element `2` of the maximal ideal `𝔪 = 2ℤ₂` of the complete local ring `ℤ₂`, as a point of
the multiplicative formal group law `G_m(X, Y) = X + Y + XY` over `ℤ`. Rezk, Notes on the
Hopkins–Miller theorem, Example 3.4, uses the formal group law `F` to give the maximal ideal of a
complete local ring the structure of a group; see also Hazewinkel §1.3. -/
def multiplicativeTwoAdicPoint :
    (𝔾ₘ : _root_.FormalGroup ℤ).IdealPoint (IsLocalRing.maximalIdeal ℤ_[2]) where
  val := ((2 : ℕ) : ℤ_[2])
  mem := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff, PadicInt.norm_p]
    norm_num

/-- The point is not the neutral element `0`. -/
theorem multiplicativeTwoAdicPoint_ne_zero : multiplicativeTwoAdicPoint.val ≠ 0 := by
  change ((2 : ℕ) : ℤ_[2]) ≠ 0
  intro h
  have := congrArg norm h
  rw [PadicInt.norm_p, norm_zero] at this
  norm_num at this

/-- The automorphism `α(X) = -X` of the additive law `G_a` over `ℤ` (Hazewinkel §1.4: `uX` with
`u` a unit is an isomorphism `G_a → G_a`). -/
def additiveNegHom : (𝔾ₐ : _root_.FormalGroup ℤ).Hom 𝔾ₐ :=
  _root_.FormalGroup.Sanity.additiveSmul (-1)

/-- `α(X) = -X` is an isomorphism (Jacobian `-1`, a unit) that is not the identity. -/
theorem additiveNegHom_isIsomorphism :
    additiveNegHom.IsIsomorphism ∧ ¬ additiveNegHom.IsStrictIso :=
  _root_.FormalGroup.Sanity.neg_isIsomorphism_not_isStrictIso

/-- The additive law `G_a(X, Y) = X + Y` over `ℤ` as an object of `FG_ℤ` (one-dimensional). -/
def additiveObj : _root_.FormalGroup.FGCat ℤ := _root_.FormalGroup.Sanity.gaObj

/-- The projection `α(X₁, X₂) = X₁ : G_a² → G_a` over `ℤ` (Hazewinkel §18.1: a homomorphism
between laws of different dimensions), with Jacobian matrix `(1 0)`. -/
def additiveProjHom :
    MvFormalGroup.Hom (MvFormalGroup.additive ℤ 2) (MvFormalGroup.additive ℤ 1) :=
  _root_.FormalGroup.Sanity.linearHom !![1, 0]

theorem additiveProjHom_jacobian : additiveProjHom.jacobian = !![1, 0] :=
  _root_.FormalGroup.Sanity.jacobian_linearHom _

/-- The two-dimensional additive law `G_a²` over `ℤ` as an object of `FG_ℤ`. -/
def additiveSqObj : MvFormalGroup.FGCat ℤ := _root_.FormalGroup.Sanity.mvGaObj 2

end HT.Witnesses.RingTheory.FormalGroup.OneDimensional

