import Canon.CategoryTheory.Bicategory.Monoidal.DualityBracket
import Canon.Lemmas.Bicategory.ShearPlaneDualPair
import Canon.Lemmas.Bicategory.SignLineDual
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Tests for the bracket of a duality pairing

* In any symmetric monoidal bicategory the cusp isomorphisms of a dual pair are the zigzag
  identities written with the bracket, interchanging the arguments twice gives the bracket
  back up to an invertible 2-cell, and the interchanged bracket formed with the inverse of the
  symmetry is canonically isomorphic to the one formed with the symmetry.
* In the locally discrete bicategory of a symmetric monoidal category the bracket of a duality is
  its evaluation, the interchanged bracket is the symmetry followed by the evaluation, and this is
  the bracket of the same duality with the two objects in interchanged roles.
* For the plane `ℚ²` and its dual, `⟨ξ|y⟩ = ξ(y) = ⟨y|ξ⟩`: the values on the dual bases, the
  dimension `2` obtained by closing the interchanged bracket with the coevaluation, the
  non-degeneracy in both arguments, and the fact that the zero pairing is not a bracket.
* For the plane paired with itself by the form `B(x, y) = x₀ y₀ + x₀ y₁ + x₁ y₁`, which is not
  symmetric, `Φ∨` and `Φ` are the same object and the order of the arguments shows:
  `⟨ξ|y⟩ = B(ξ, y)`, and on `e₀ ⊗ e₁` the bracket is `1` while the interchanged bracket is `0`.
* For sign lines with the Koszul symmetry, interchanging the arguments of the bracket of an odd
  line changes its sign, and that of an even line does not; for the symmetry without signs no
  sign appears.
* In the chaotic bicategory of a monoid, where the symmetry is a chosen element `b`, the bracket
  of the pair with evaluation `e` is `(e, b * e)`.
-/

namespace CategoryTheory.Bicategory.MonoidalBicategory.DualPair.BracketSanity

open CategoryTheory Bicategory MonoidalCategory TensorProduct

universe v u w₁ v₁ u₁

section General

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {M : MonoidalBicategory B}
  (Sm : SymmetricMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
    M.tensorUnit M.twoUnitors) (P : M.DualPair)

/-- The zigzag identities of a dual pair, written with the bracket and read as canonical
isomorphisms: the composite of the coevaluation and of `⟨ξ|y⟩` along `Φ∨` is isomorphic to the
identity of `Φ∨`, and their composite along `Φ` is isomorphic to the identity of `Φ`. -/
theorem bracket_cusp :
    Nonempty (M.leftCuspPath (P.bracket Sm).1 P.coev ≅ 𝟙 P.left) ∧
      Nonempty (M.rightCuspPath (P.bracket Sm).1 P.coev ≅ 𝟙 P.right) :=
  ⟨⟨P.cuspLeft⟩, ⟨P.cuspRight⟩⟩

/-- Interchanging the arguments twice gives the bracket back: the symmetry `Φ∨ ⊠ Φ ⟶ Φ ⊠ Φ∨`
followed by the interchanged bracket `⟨y|ξ⟩` is canonically isomorphic to `⟨ξ|y⟩`. -/
theorem bracket_swap_swap :
    Nonempty (Sm.braiding.bApp P.left P.right ≫ (P.bracket Sm).2 ≅ (P.bracket Sm).1) :=
  ⟨(Bicategory.associator _ _ _).symm ≪≫
    whiskerRightIso (Sm.syllepsis.fullTwistIso P.left P.right) P.ev ≪≫ Bicategory.leftUnitor P.ev⟩

/-- The interchanged bracket may equally be formed with the inverse of the symmetry
`Φ∨ ⊠ Φ ⟶ Φ ⊠ Φ∨` in place of the symmetry `Φ ⊠ Φ∨ ⟶ Φ∨ ⊠ Φ`: the two 1-cells are canonically
isomorphic, through the syllepsis. -/
theorem bracket_snd_iso_braidingInv :
    Nonempty ((P.bracket Sm).2 ≅ Sm.braiding.bInvApp P.left P.right ≫ P.ev) :=
  ⟨whiskerRightIso (Sm.syllepsis.app P.right P.left) P.ev⟩

end General

section LocallyDiscrete

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In the locally discrete bicategory of a symmetric monoidal category, the bracket of a duality
(an exact pairing of `X` with `Y`) is its evaluation `Y ⊗ X ⟶ 𝟙`, and the interchanged bracket is
the symmetry `X ⊗ Y ⟶ Y ⊗ X` followed by the evaluation. -/
theorem bracket_dualPairOfExactPairing (X Y : C) [ExactPairing X Y] :
    ((LocallyDiscrete.dualPairOfExactPairing C X Y).bracket
        (LocallyDiscrete.symmetricMonoidalBicategory C)).1.as = ε_ X Y ∧
      ((LocallyDiscrete.dualPairOfExactPairing C X Y).bracket
        (LocallyDiscrete.symmetricMonoidalBicategory C)).2.as = (β_ X Y).hom ≫ ε_ X Y :=
  ⟨rfl, rfl⟩

/-- The convention is symmetric. A duality of `X` with `Y` is also a duality of `Y` with `X`
through the symmetry (Mathlib's `BraidedCategory.exactPairing_swap`); the bracket of this
duality, in which the two objects have interchanged roles, is the interchanged bracket of the
first one. -/
theorem bracket_exactPairing_swap (X Y : C) [ExactPairing X Y] :
    ((@LocallyDiscrete.dualPairOfExactPairing C _ _ Y X
        (BraidedCategory.exactPairing_swap X Y)).bracket
        (LocallyDiscrete.symmetricMonoidalBicategory C)).1 =
      ((LocallyDiscrete.dualPairOfExactPairing C X Y).bracket
        (LocallyDiscrete.symmetricMonoidalBicategory C)).2 :=
  rfl

/-- The bracket of a dual pair of the locally discrete bicategory of an additive symmetric
monoidal category is not the zero pairing, unless `Φ∨` is a zero object. -/
theorem bracket_ne_zero [Preadditive C] [MonoidalPreadditive C]
    (P : (LocallyDiscrete.monoidalBicategory C).DualPair) (h : 𝟙 P.left.as ≠ 0) :
    (P.bracket (LocallyDiscrete.symmetricMonoidalBicategory C)).1.as ≠ 0 := by
  intro h0
  apply h
  let e : P.left.as ⊗ P.right.as ⟶ 𝟙_ C := P.ev.as
  let c : 𝟙_ C ⟶ P.right.as ⊗ P.left.as := P.coev.as
  have h1 : (ρ_ P.left.as).inv ≫ (𝟙 P.left.as ⊗ₘ c) ≫ (α_ P.left.as P.right.as P.left.as).inv ≫
      (e ⊗ₘ 𝟙 P.left.as) ≫ (λ_ P.left.as).hom = 𝟙 P.left.as := by
    have h2 := Discrete.eq_of_hom P.cuspLeft.hom
    exact h2
  have h3 : e = 0 := h0
  rw [← h1, h3, MonoidalPreadditive.zero_tensor]
  simp

end LocallyDiscrete

section Plane

/-- The bracket of the plane `ℚ²` and its dual, the dual pair `Φ∨ = (ℚ²)*`, `Φ = ℚ²` of rational
vector spaces with the contraction as pairing, for the symmetry of vector spaces. -/
noncomputable abbrev planeBracket :=
  DualPair.bracket (LocallyDiscrete.symmetricMonoidalBicategory (FGModuleCat ℚ))
    LocallyDiscrete.planeDualPair

/-- For the plane and its dual the bracket is the pairing of a linear form with a vector:
`⟨ξ|y⟩ = ξ(y)`, and the interchanged bracket has the same value, `⟨y|ξ⟩ = ξ(y)`. -/
theorem bracket_plane_apply (ξ : Module.Dual ℚ (Fin 2 → ℚ)) (y : Fin 2 → ℚ) :
    planeBracket.1.as.hom.hom (ξ ⊗ₜ[ℚ] y) = ξ y ∧ planeBracket.2.as.hom.hom (y ⊗ₜ[ℚ] ξ) = ξ y :=
  ⟨contractLeft_apply ξ y, contractLeft_apply ξ y⟩

/-- Closing the interchanged bracket with the coevaluation gives the dimension of `Φ`: for the
plane, the coevaluation followed by `⟨y|ξ⟩` is multiplication by `2`. -/
theorem bracket_plane_dimension :
    (show ℚ from (LocallyDiscrete.planeDualPair.coev ≫ planeBracket.2).as.hom.hom (1 : ℚ)) = 2 :=
  LocallyDiscrete.planeDualPair_dimension

/-- The values of the bracket on the dual bases: `⟨eᵢ*|eⱼ⟩` is `1` for `i = j` and `0`
otherwise. -/
theorem bracket_plane_proj_single (i j : Fin 2) :
    planeBracket.1.as.hom.hom
        ((LinearMap.proj i : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) ⊗ₜ[ℚ] (Pi.single j 1 : Fin 2 → ℚ)) =
      if i = j then (1 : ℚ) else 0 := by
  rw [(bracket_plane_apply _ _).1]
  simp only [LinearMap.proj_apply, Pi.single_apply]
  rfl

/-- The bracket of the plane is non-degenerate in the first argument: a linear form `ξ` with
`⟨ξ|y⟩ = 0` for every vector `y` is zero. -/
theorem bracket_plane_eq_zero_left (ξ : Module.Dual ℚ (Fin 2 → ℚ))
    (h : ∀ y : Fin 2 → ℚ, planeBracket.1.as.hom.hom (ξ ⊗ₜ[ℚ] y) = 0) : ξ = 0 :=
  LinearMap.ext fun y => ((bracket_plane_apply ξ y).1.symm.trans (h y))

/-- The bracket of the plane is non-degenerate in the second argument: a vector `y` with
`⟨ξ|y⟩ = 0` for every linear form `ξ` is zero. -/
theorem bracket_plane_eq_zero_right (y : Fin 2 → ℚ)
    (h : ∀ ξ : Module.Dual ℚ (Fin 2 → ℚ), planeBracket.1.as.hom.hom (ξ ⊗ₜ[ℚ] y) = 0) : y = 0 :=
  funext fun i => ((bracket_plane_apply (LinearMap.proj i) y).1.symm.trans (h _))

/-- The zero pairing `(ℚ²)* ⊗ ℚ² ⟶ ℚ` is not a bracket: no dual pair of rational vector spaces
whose `Φ∨` is the dual of the plane has the zero pairing as its bracket. -/
theorem bracket_plane_ne_zero (P : (LocallyDiscrete.monoidalBicategory (FGModuleCat ℚ)).DualPair)
    (hP : P.left.as = FGModuleCat.FGModuleCatDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ))) :
    (P.bracket (LocallyDiscrete.symmetricMonoidalBicategory (FGModuleCat ℚ))).1.as ≠ 0 := by
  refine bracket_ne_zero (FGModuleCat ℚ) P ?_
  rw [hP]
  intro h
  have h1 := congrArg (fun f : FGModuleCat.FGModuleCatDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)) ⟶
      FGModuleCat.FGModuleCatDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)) =>
    (show Module.Dual ℚ (Fin 2 → ℚ) from f.hom.hom (LinearMap.proj 0 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ))
      (fun _ => (1 : ℚ))) h
  exact one_ne_zero h1

end Plane

section ShearPlane

/-- The bracket of the plane `ℚ²` paired with itself by the form
`B(x, y) = x₀ y₀ + x₀ y₁ + x₁ y₁`, which is not symmetric: here `Φ∨` and `Φ` are the same object,
and the two arguments are told apart by their order only. -/
noncomputable abbrev shearBracket :=
  DualPair.bracket (LocallyDiscrete.symmetricMonoidalBicategory (FGModuleCat ℚ))
    LocallyDiscrete.shearPlaneDualPair

/-- In the bracket the first argument is the one taken in `Φ∨`: for the plane paired with itself
by the form `B`, `⟨ξ|y⟩ = B(ξ, y)`, and the interchanged bracket takes the same two arguments in
the other order, `⟨y|ξ⟩ = B(ξ, y)`. -/
theorem bracket_shearPlane_apply (ξ y : Fin 2 → ℚ) :
    shearBracket.1.as.hom.hom (ξ ⊗ₜ[ℚ] y) = ξ 0 * y 0 + ξ 0 * y 1 + ξ 1 * y 1 ∧
      shearBracket.2.as.hom.hom (y ⊗ₜ[ℚ] ξ) = ξ 0 * y 0 + ξ 0 * y 1 + ξ 1 * y 1 :=
  ⟨LocallyDiscrete.shearPlaneDualPair_ev_apply ξ y,
    LocallyDiscrete.shearPlaneDualPair_ev_apply ξ y⟩

/-- The bracket and the interchanged bracket of the self-paired plane are different pairings
`ℚ² ⊗ ℚ² ⟶ ℚ`: on `e₀ ⊗ e₁` the bracket is `B(e₀, e₁) = 1` and the interchanged bracket is
`B(e₁, e₀) = 0`. -/
theorem bracket_shearPlane_single :
    shearBracket.1.as.hom.hom
        ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) = (1 : ℚ) ∧
      shearBracket.2.as.hom.hom
        ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) = (0 : ℚ) := by
  refine ⟨(bracket_shearPlane_apply _ _).1.trans ?_, (bracket_shearPlane_apply _ _).2.trans ?_⟩ <;>
    simp <;> rfl

end ShearPlane

section SignLines

open SignLine

/-- The sign rule. In the bicategory of sign lines with the Koszul symmetry, take the dual pair
`Φ∨ = a`, `Φ = -a` whose pairing has the sign `s`. The bracket `⟨ξ|y⟩` has the sign `s`, and the
interchanged bracket `⟨y|ξ⟩` has the sign `s + ā`, where `ā` is the parity of `a`: for an odd
line, interchanging the two arguments changes the sign of the bracket, and for an even line it
does not. -/
theorem bracket_signLine_koszul (a : SignLine) (s : ZMod 2) :
    sgn ((SignLine.dualPair a s).bracket koszulSym).1 = s ∧
      sgn ((SignLine.dualPair a s).bracket koszulSym).2 = s + bar a := by
  refine ⟨rfl, ?_⟩
  show bar (-a) * bar a + s = s + bar a
  revert a s
  decide

/-- For the symmetry of sign lines without signs, interchanging the two arguments never changes
the sign of the bracket. -/
theorem bracket_signLine_plain (a : SignLine) (s : ZMod 2) :
    sgn ((SignLine.dualPair a s).bracket plainSym).1 = s ∧
      sgn ((SignLine.dualPair a s).bracket plainSym).2 = s :=
  ⟨rfl, zero_add s⟩

end SignLines

section Chaotic

open ChaoticSymmetric

/-- In the chaotic bicategory of a monoid `M`, with tensor `t`, associator component `a` and the
element `b` as symmetry, the bracket of the dual pair with evaluation `e` is `e` and the
interchanged bracket is `b * e`: the symmetry is applied once, before the pairing. -/
theorem bracket_dualPairOfElements {M : Type} [Monoid M] (t : M → M → M) (a b e c : M) :
    elt ((dualPairOfElements t a e c).bracket (sm t a b)).1 = e ∧
      elt ((dualPairOfElements t a e c).bracket (sm t a b)).2 = b * e :=
  ⟨rfl, rfl⟩

end Chaotic

end CategoryTheory.Bicategory.MonoidalBicategory.DualPair.BracketSanity
