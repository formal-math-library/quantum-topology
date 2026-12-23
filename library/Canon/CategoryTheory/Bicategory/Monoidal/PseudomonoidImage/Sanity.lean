/-
Tests for the image of a pseudomonoid under a monoidal homomorphism: its triangle equation in
every monoidal bicategory, and its values in the
double deloopings of `ℤ/2` and of `ℤ/4` and for monoidal categories in the bicategory of
categories, under the identity and under the square `C ↦ C × C`.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid.Sanity
import Canon.Lemmas.Bicategory.CatPseudomonoidImage
import Canon.Lemmas.Bicategory.CatSquareAxioms
import Canon.Lemmas.Bicategory.CatSquareImage
import Canon.Lemmas.Bicategory.DeloopFourPseudomonoid
import Canon.Lemmas.Bicategory.DeloopFourTwisted
import Canon.Lemmas.Bicategory.PseudomonoidImageTriangle
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.LinearCombination

namespace CategoryTheory.Bicategory.PseudomonoidImageSanity

/-! ### The triangle equation of every image -/

section General

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {C : MonoidalBicategory B} {C' : MonoidalBicategory B'}

/-- The image of every pseudomonoid under every monoidal homomorphism satisfies the triangle
equation: the associator and the two unitors of the image fit together by the axiom (HTA2) of the
homomorphism, the naturality of `ω` and the triangle equation of the pseudomonoid. -/
theorem triangleLaw_image (H : MonoidalHomomorphism C C') (P : Pseudomonoid C) :
    Pseudomonoid.TriangleLaw C'.twoUnitors (H.mapMul P) (H.mapOne P) (H.mapAssoc P)
      (H.mapLeftUnit P) (H.mapRightUnit P) :=
  H.triangleLaw_image P

end General

end CategoryTheory.Bicategory.PseudomonoidImageSanity

namespace CategoryTheory.Bicategory.PseudomonoidImageSanity

open CategoryTheory Bicategory BraidedHomomorphismAxiomsSanity SymmetricHomomorphismSanity
  PseudomonoidSanity

/-- The associator of the image of `balancedSwap` under `symHomSwap` is the identity cell: the
image `swap` of the associator is multiplied by the constraint cell `ω = swap`. -/
theorem mapAssoc_balancedSwap :
    (show Equiv.Perm Bool from (symHomSwap.mapAssoc balancedSwap.toPseudomonoid).hom) = 1 := by
  decide +kernel

/-- The left unitor of the image is `swap`: the identity cell `λ` times `γ = swap`. -/
theorem mapLeftUnit_balancedSwap :
    (show Equiv.Perm Bool from (symHomSwap.mapLeftUnit balancedSwap.toPseudomonoid).hom) = sw := by
  decide +kernel

/-- The right unitor of the image is `swap`: the cell `ρ = swap` times `δ = 1`. -/
theorem mapRightUnit_balancedSwap :
    (show Equiv.Perm Bool from (symHomSwap.mapRightUnit balancedSwap.toPseudomonoid).hom) = sw := by
  decide +kernel

/-- The braiding of the image is the identity cell: the cell `β = swap` times `u = swap`. -/
theorem mapBraid_balancedSwap :
    (show Equiv.Perm Bool from (symHomSwap.mapBraid balancedSwap.braid).hom) = 1 := by
  decide +kernel

/-- The twist of the image is the identity cell. -/
theorem mapTwist_balancedSwap :
    (show Equiv.Perm Bool from (symHomSwap.mapTwist balancedSwap.twist).hom) = 1 := by
  decide +kernel

/-- The image of the balanced pseudomonoid `balancedSwap` of `Deloop` with `π = swap` under
`symHomSwap` is a balanced pseudomonoid of `Deloop` with `π = 1`: the image cells satisfy the
pentagon, triangle, hexagon and balance equations of the target. -/
def balancedImage : BalancedPseudomonoid deloopOne where
  carrier := symHomSwap.obj balancedSwap.carrier
  mul := symHomSwap.mapMul balancedSwap.toPseudomonoid
  one := symHomSwap.mapOne balancedSwap.toPseudomonoid
  assoc := symHomSwap.mapAssoc balancedSwap.toPseudomonoid
  leftUnit := symHomSwap.mapLeftUnit balancedSwap.toPseudomonoid
  rightUnit := symHomSwap.mapRightUnit balancedSwap.toPseudomonoid
  pentagon := by
    refine Equiv.ext fun b => ?_
    revert b
    decide +kernel
  triangle := by
    refine Equiv.ext fun b => ?_
    revert b
    decide +kernel
  braid := symHomSwap.mapBraid balancedSwap.braid
  twist := symHomSwap.mapTwist balancedSwap.twist
  hexagon := by
    refine Equiv.ext fun b => ?_
    revert b
    decide +kernel
  hexagon' := by
    refine Equiv.ext fun b => ?_
    revert b
    decide +kernel
  balance := by
    refine Equiv.ext fun b => ?_
    revert b
    decide +kernel
  twist_one := by
    refine Equiv.ext fun b => ?_
    revert b
    decide +kernel

/-- The image of the associator alone is not an associator for the image multiplication: the
cell `H α = swap` violates the pentagon equation of the target, whose pentagonator is the
identity. The constraint cell `ω` of the homomorphism is needed. -/
theorem not_pentagonLaw_image_without_omega :
    ¬ Pseudomonoid.PentagonLaw pentagonatorOne (symHomSwap.mapMul balancedSwap.toPseudomonoid)
      (isoOf (show Equiv.Perm Bool from symHomSwap.map₂ balancedSwap.assoc.hom)) := by
  intro h
  have h' := congrArg (fun x => (show Equiv.Perm Bool from x) false) h
  revert h'
  decide +kernel

end CategoryTheory.Bicategory.PseudomonoidImageSanity

namespace CategoryTheory.Bicategory.PseudomonoidImageSanity

open CategoryTheory Bicategory DeloopFour
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-! ### The double delooping of `ℤ/4`

In `DeloopFour.Deloop` every 2-cell is an element of `ℤ/4`, and `1 ≠ -1` there, so the direction
of each cell is visible.  The pseudomonoid `pseudomonoid p m l` has the cells `α = -p`, `λ = l`,
`ρ = -p + l + m`, and `balanced p m y l` has the braiding `β = p + y`.  The homomorphism data
`homData k w g d` multiply 2-cells by `k` and have the constraint cells `ω = w`, `γ = g`,
`δ = d`; `braidedData … v` has moreover `u = v`. -/

/-- The associator of the image of `pseudomonoid p m l` under `homData k w g d`, an associator
for the only 1-cell of `Deloop`. -/
abbrev imageAssoc (p m l p' m' k w g d : ZMod 4) :
    tensorAssociator.tensorHom mulCell (𝟙 pt) ≫ mulCell ≅
      tensorAssociator.assocApp pt pt pt ≫ tensorAssociator.tensorHom (𝟙 pt) mulCell ≫ mulCell :=
  TensorComparison.mapAssoc (C' := monoidal p' m') (homData k w g d).χ.hom (pseudomonoid p m l)
    (homData k w g d).ω

/-- The left unitor of the image of `pseudomonoid p m l` under `homData k w g d`. -/
abbrev imageLeftUnit (p m l p' m' k w g d : ZMod 4) :
    tensorAssociator.tensorHom unitCell (𝟙 pt) ≫ mulCell ≅ tensorUnit.lApp pt :=
  TensorComparison.mapLeftUnit (C' := monoidal p' m') (homData k w g d).χ.hom
    (pseudomonoid p m l) (homData k w g d).γ

/-- The right unitor of the image of `pseudomonoid p m l` under `homData k w g d`. -/
abbrev imageRightUnit (p m l p' m' k w g d : ZMod 4) :
    tensorAssociator.tensorHom (𝟙 pt) unitCell ≫ mulCell ≅ tensorUnit.rApp pt :=
  TensorComparison.mapRightUnit (C' := monoidal p' m') (homData k w g d).χ.hom
    (pseudomonoid p m l) (homData k w g d).δ

/-- The braiding of the image of `balanced p m y l` under `braidedData p m y p' m' y' k w g d v`. -/
abbrev imageBraid (p m y l p' m' y' k w g d v : ZMod 4) : mulCell ≅ braiding.bApp pt pt ≫ mulCell :=
  TensorComparison.mapBraid (C := monoidal p m) (C' := monoidal p' m')
    (braidedData p m y p' m' y' k w g d v).χ.hom (braidedData p m y p' m' y' k w g d v).u
    (balanced p m y l).braid

/-- The image under `homData k w g d` of the 2-cell `t` on the identity of the object. -/
abbrev imageTwist (k w g d t : ZMod 4) : 𝟙 pt ≅ 𝟙 pt :=
  (homData k w g d).toPseudofunctor.mapTwist (A := pt) (isoOf t)

/-- The associator of the image has value `kα + ω`: the image of the associator `α = -p` of the
pseudomonoid, and the constraint cell `ω` of the homomorphism, in this direction. -/
theorem mapAssoc_deloopFour (p m l p' m' k w g d : ZMod 4) :
    val (imageAssoc p m l p' m' k w g d).hom = k * (-p) + w :=
  have core : ∀ p k w : ZMod 4, val (imageAssoc p 0 0 0 0 k w 0 0).hom = k * (-p) + w := by
    decide +kernel
  core p k w

/-- The left unitor of the image has value `kλ - γ`. -/
theorem mapLeftUnit_deloopFour (p m l p' m' k w g d : ZMod 4) :
    val (imageLeftUnit p m l p' m' k w g d).hom = k * l - g :=
  have core : ∀ l k g : ZMod 4, val (imageLeftUnit 0 0 l 0 0 k 0 g 0).hom = k * l - g := by
    decide +kernel
  core l k g

/-- The right unitor of the image has value `kρ + δ`, with `ρ = -p + l + m` the right unitor
of the pseudomonoid. -/
theorem mapRightUnit_deloopFour (p m l p' m' k w g d : ZMod 4) :
    val (imageRightUnit p m l p' m' k w g d).hom = k * (-p + l + m) + d :=
  have core : ∀ p m l k d : ZMod 4,
      val (imageRightUnit p m l 0 0 k 0 0 d).hom = k * (-p + l + m) + d := by
    decide +kernel
  core p m l k d

/-- The braiding of the image has value `kβ - u`, with `β = p + y` the braiding of the balanced
pseudomonoid. -/
theorem mapBraid_deloopFour (p m y l p' m' y' k w g d v : ZMod 4) :
    val (imageBraid p m y l p' m' y' k w g d v).hom = k * (p + y) - v :=
  have core : ∀ p y k v : ZMod 4,
      val (imageBraid p 0 y 0 0 0 0 k 0 0 0 v).hom = k * (p + y) - v := by
    decide +kernel
  core p y k v

/-- The image of a 2-cell `t` on the identity has value `kt`. -/
theorem mapTwist_deloopFour (k w g d t : ZMod 4) : val (imageTwist k w g d t).hom = k * t :=
  have core : ∀ k t : ZMod 4, val (imageTwist k 0 0 0 t).hom = k * t := by
    decide +kernel
  core k t

/-- The identity homomorphism, `homData 1 0 0 0`, gives the cells of the pseudomonoid back. -/
theorem image_id_deloopFour (p m l : ZMod 4) :
    val (imageAssoc p m l p m 1 0 0 0).hom = val (pseudomonoid p m l).assoc.hom ∧
      val (imageLeftUnit p m l p m 1 0 0 0).hom = val (pseudomonoid p m l).leftUnit.hom ∧
      val (imageRightUnit p m l p m 1 0 0 0).hom = val (pseudomonoid p m l).rightUnit.hom := by
  rw [mapAssoc_deloopFour, mapLeftUnit_deloopFour, mapRightUnit_deloopFour]
  refine ⟨?_, ?_, ?_⟩
  · exact (add_zero _).trans (one_mul _)
  · exact (sub_zero _).trans (one_mul _)
  · exact (add_zero _).trans (one_mul _)

/-- The associator of the image satisfies the pentagon equation of the target exactly when the
homomorphism data satisfy the axiom (HTA1): the constraint cell `ω` is what turns the image of
the pentagonator of the source into the pentagonator of the target. -/
theorem pentagonLaw_image_iff_hta1 (p m l p' m' k w g d : ZMod 4) :
    Pseudomonoid.PentagonLaw (pentagonator p') mulCell (imageAssoc p m l p' m' k w g d) ↔
      (homData k w g d).HTA1 (monoidal p m) (monoidal p' m') := by
  have key : ∀ p p' k w : ZMod 4, k * -p + w = -p' ↔ w = k * p - p' := by decide
  have e : imageAssoc p m l p' m' k w g d = isoOf (k * (-p) + w) :=
    Iso.ext (mapAssoc_deloopFour p m l p' m' k w g d)
  rw [e, hta1_iff]
  exact (pentagonLaw_iff p' _).trans (key p p' k w)

/-- The image `H α` of the associator alone, without the constraint cell `ω`, is an associator
for the image only when `ω = 0`, for homomorphism data that satisfy (HTA1). -/
theorem pentagonLaw_map₂_assoc_iff (p m l p' m' k w g d : ZMod 4)
    (h : (homData k w g d).HTA1 (monoidal p m) (monoidal p' m')) :
    Pseudomonoid.PentagonLaw (pentagonator p') mulCell
        (isoOf (val ((homData k w g d).map₂ (pseudomonoid p m l).assoc.hom))) ↔ w = 0 := by
  have key : ∀ p p' k w : ZMod 4, w = k * p - p' → (k * -p = -p' ↔ w = 0) := by decide
  exact (pentagonLaw_iff p' _).trans (key p p' k w ((hta1_iff p m p' m' k w g d).1 h))

/-- The cells of the image satisfy the triangle equation of the target exactly when the
homomorphism data satisfy the axiom (HTA2). -/
theorem triangleLaw_image_iff_hta2 (p m l p' m' k w g d : ZMod 4) :
    Pseudomonoid.TriangleLaw (twoUnitors p' m' p') mulCell unitCell
        (imageAssoc p m l p' m' k w g d) (imageLeftUnit p m l p' m' k w g d)
        (imageRightUnit p m l p' m' k w g d) ↔
      (homData k w g d).HTA2 (monoidal p m) (monoidal p' m') := by
  have key : ∀ p m l m' k w g d : ZMod 4,
      k * -p + w + (k * l - g) + m' = k * (-p + l + m) + d ↔ g + d = w - k * m + m' := by
    intro p m l m' k w g d
    constructor <;> intro h <;> linear_combination -h
  have e : imageAssoc p m l p' m' k w g d = isoOf (k * (-p) + w) :=
    Iso.ext (mapAssoc_deloopFour p m l p' m' k w g d)
  have el : imageLeftUnit p m l p' m' k w g d = isoOf (k * l - g) :=
    Iso.ext (mapLeftUnit_deloopFour p m l p' m' k w g d)
  have er : imageRightUnit p m l p' m' k w g d = isoOf (k * (-p + l + m) + d) :=
    Iso.ext (mapRightUnit_deloopFour p m l p' m' k w g d)
  rw [e, el, er, hta2_iff]
  exact (triangleLaw_iff p' m' p' _ _ _).trans (key p m l m' k w g d)

/-- The image of `pseudomonoid p m l` under homomorphism data that satisfy (HTA1) and (HTA2) is
a pseudomonoid of the target. -/
def imageFour (p m l p' m' k w g d : ZMod 4)
    (h₁ : (homData k w g d).HTA1 (monoidal p m) (monoidal p' m'))
    (h₂ : (homData k w g d).HTA2 (monoidal p m) (monoidal p' m')) :
    Pseudomonoid (monoidal p' m') where
  carrier := pt
  mul := mulCell
  one := unitCell
  assoc := imageAssoc p m l p' m' k w g d
  leftUnit := imageLeftUnit p m l p' m' k w g d
  rightUnit := imageRightUnit p m l p' m' k w g d
  pentagon := (pentagonLaw_image_iff_hta1 p m l p' m' k w g d).2 h₁
  triangle := (triangleLaw_image_iff_hta2 p m l p' m' k w g d).2 h₂

/-- The cells of the image satisfy the first hexagon equation of the target exactly when the
braided homomorphism data satisfy the axiom (BHA1). -/
theorem hexagonLaw_image_iff_bha1 (p m y l p' m' y' k w g d v : ZMod 4) :
    BalancedPseudomonoid.HexagonLaw (hexagonators (2 * p' + y') y') mulCell
        (imageAssoc p m l p' m' k w g d) (imageBraid p m y l p' m' y' k w g d v) ↔
      (braidedData p m y p' m' y' k w g d v).BHA1 := by
  have key : ∀ p y p' y' k w v : ZMod 4,
      k * -p + w = k * (p + y) - v - (2 * p' + y') ↔
        v = k * (2 * p + y) - (2 * p' + y') - w := by
    intro p y p' y' k w v
    constructor <;> intro h <;> linear_combination h
  have e : imageAssoc p m l p' m' k w g d = isoOf (k * (-p) + w) :=
    Iso.ext (mapAssoc_deloopFour p m l p' m' k w g d)
  have eb : imageBraid p m y l p' m' y' k w g d v = isoOf (k * (p + y) - v) :=
    Iso.ext (mapBraid_deloopFour p m y l p' m' y' k w g d v)
  rw [e, eb, bha1_iff]
  exact (hexagonLaw_iff _ _ _ _).trans (key p y p' y' k w v)

/-- The cells of the image satisfy the second hexagon equation of the target exactly when the
braided homomorphism data satisfy the axiom (BHA2). -/
theorem hexagonLaw'_image_iff_bha2 (p m y l p' m' y' k w g d v : ZMod 4) :
    BalancedPseudomonoid.HexagonLaw' (hexagonators (2 * p' + y') y') mulCell
        (imageAssoc p m l p' m' k w g d) (imageBraid p m y l p' m' y' k w g d v) ↔
      (braidedData p m y p' m' y' k w g d v).BHA2 := by
  have key : ∀ p y y' k w v : ZMod 4,
      k * -p + w = y' - (k * (p + y) - v) ↔ v = k * y - y' + w := by
    intro p y y' k w v
    constructor <;> intro h <;> linear_combination -h
  have e : imageAssoc p m l p' m' k w g d = isoOf (k * (-p) + w) :=
    Iso.ext (mapAssoc_deloopFour p m l p' m' k w g d)
  have eb : imageBraid p m y l p' m' y' k w g d v = isoOf (k * (p + y) - v) :=
    Iso.ext (mapBraid_deloopFour p m y l p' m' y' k w g d v)
  rw [e, eb, bha2_iff]
  exact (hexagonLaw'_iff _ _ _ _).trans (key p y y' k w v)

/-- The braiding and the twist of the image satisfy the balance equation of the target exactly
when `2u = 2(k(π + S) + π′ + S′)`, the equation that the axiom (SHA1) is in `Deloop`
(`DeloopFour.syllepticData`). -/
theorem balanceLaw_image_iff (p m y l p' m' y' k w g d v : ZMod 4) :
    BalancedPseudomonoid.BalanceLaw (syllepsis (-(2 * p' + y' + y'))) mulCell
        (imageBraid p m y l p' m' y' k w g d v) (imageTwist k w g d 0) ↔
      2 * v = 2 * (k * (p + y) + p' + y') := by
  have key : ∀ p y p' y' k v : ZMod 4,
      k * 0 + 2 * (k * (p + y) - v) + -(2 * p' + y' + y') = 0 ↔
        2 * v = 2 * (k * (p + y) + p' + y') := by
    decide
  have eb : imageBraid p m y l p' m' y' k w g d v = isoOf (k * (p + y) - v) :=
    Iso.ext (mapBraid_deloopFour p m y l p' m' y' k w g d v)
  have et : imageTwist k w g d 0 = isoOf (k * 0) :=
    Iso.ext (mapTwist_deloopFour k w g d 0)
  rw [eb, et]
  exact (balanceLaw_iff _ _ _).trans (key p y p' y' k v)

/-- The image of `balanced p m y l` under braided homomorphism data that satisfy (HTA1), (HTA2),
(BHA1), (BHA2) and the equation of (SHA1) is a balanced pseudomonoid of the target. -/
def balancedImageFour (p m y l p' m' y' k w g d v : ZMod 4)
    (h₁ : (homData k w g d).HTA1 (monoidal p m) (monoidal p' m'))
    (h₂ : (homData k w g d).HTA2 (monoidal p m) (monoidal p' m'))
    (h₃ : (braidedData p m y p' m' y' k w g d v).BHA1)
    (h₄ : (braidedData p m y p' m' y' k w g d v).BHA2)
    (h₅ : 2 * v = 2 * (k * (p + y) + p' + y')) :
    BalancedPseudomonoid (symMonBicat p' m' y') where
  toPseudomonoid := imageFour p m l p' m' k w g d h₁ h₂
  braid := imageBraid p m y l p' m' y' k w g d v
  twist := imageTwist k w g d 0
  hexagon := (hexagonLaw_image_iff_bha1 p m y l p' m' y' k w g d v).2 h₃
  hexagon' := (hexagonLaw'_image_iff_bha2 p m y l p' m' y' k w g d v).2 h₄
  balance := (balanceLaw_image_iff p m y l p' m' y' k w g d v).2 h₅
  twist_one := by
    have et : imageTwist k w g d 0 = isoOf (k * 0) := Iso.ext (mapTwist_deloopFour k w g d 0)
    rw [et]
    exact (twistUnitLaw_iff _).2 (mul_zero k)

/-- Multiplication by `-1` with the constraint cells `ω = 2p`, `γ = 2p - 2m - d`, `δ = d`,
`u = 2p + 2y` satisfies all the axioms of a symmetric monoidal homomorphism from
`symMonBicat p m y` to itself: a homomorphism which is not the identity and whose constraint
cells are not zero, to which `balancedImageFour` applies. -/
theorem axioms_neg (p m y d : ZMod 4) :
    (homData 3 (2 * p) (2 * p - 2 * m - d) d).HTA1 (monoidal p m) (monoidal p m) ∧
      (homData 3 (2 * p) (2 * p - 2 * m - d) d).HTA2 (monoidal p m) (monoidal p m) ∧
      (braidedData p m y p m y 3 (2 * p) (2 * p - 2 * m - d) d (2 * p + 2 * y)).BHA1 ∧
      (braidedData p m y p m y 3 (2 * p) (2 * p - 2 * m - d) d (2 * p + 2 * y)).BHA2 ∧
      2 * (2 * p + 2 * y) = 2 * (3 * (p + y) + p + y) := by
  rw [hta1_iff, hta2_iff, bha1_iff, bha2_iff]
  revert p m y d
  decide

/-- The homomorphism data `homData 1 0 3 1`, with the cells `γ = -1` and `δ = 1`, satisfy (HTA1)
and (HTA2) from `monoidal 0 0` to itself, and both unitors of the image of `pseudomonoid 0 0 0`
are `1`, although those of the pseudomonoid are `0`. -/
theorem image_delta_one :
    (homData 1 0 3 1).HTA1 (monoidal 0 0) (monoidal 0 0) ∧
      (homData 1 0 3 1).HTA2 (monoidal 0 0) (monoidal 0 0) ∧
      val (pseudomonoid 0 0 0).leftUnit.hom = 0 ∧ val (pseudomonoid 0 0 0).rightUnit.hom = 0 ∧
      val (imageLeftUnit 0 0 0 0 0 1 0 3 1).hom = 1 ∧
      val (imageRightUnit 0 0 0 0 0 1 0 3 1).hom = 1 := by
  rw [hta1_iff, hta2_iff, mapLeftUnit_deloopFour, mapRightUnit_deloopFour]
  decide +kernel

/-! ### Homomorphisms with non-zero naturality cells of `χ`

The homomorphism data `homDataTw k i w g d` on the double delooping of `ℤ/4` have the unit
constraint `H 1 ≅ 1` of value `i`, the composition constraint of value `-i`, and the naturality
cells of `χ` of value `i`.  The cells of the image pass through all of these. -/

/-- The associator of the image of `pseudomonoid p m l` under `homDataTw k i w g d`. -/
abbrev imageAssocTw (p m l p' m' k i w g d : ZMod 4) :
    tensorAssociator.tensorHom mulCell (𝟙 pt) ≫ mulCell ≅
      tensorAssociator.assocApp pt pt pt ≫ tensorAssociator.tensorHom (𝟙 pt) mulCell ≫ mulCell :=
  TensorComparison.mapAssoc (C' := monoidal p' m') (homDataTw k i w g d).χ.hom
    (pseudomonoid p m l) (homDataTw k i w g d).ω

/-- The left unitor of the image of `pseudomonoid p m l` under `homDataTw k i w g d`. -/
abbrev imageLeftUnitTw (p m l p' m' k i w g d : ZMod 4) :
    tensorAssociator.tensorHom unitCell (𝟙 pt) ≫ mulCell ≅ tensorUnit.lApp pt :=
  TensorComparison.mapLeftUnit (C' := monoidal p' m') (homDataTw k i w g d).χ.hom
    (pseudomonoid p m l) (homDataTw k i w g d).γ

/-- The right unitor of the image of `pseudomonoid p m l` under `homDataTw k i w g d`. -/
abbrev imageRightUnitTw (p m l p' m' k i w g d : ZMod 4) :
    tensorAssociator.tensorHom (𝟙 pt) unitCell ≫ mulCell ≅ tensorUnit.rApp pt :=
  TensorComparison.mapRightUnit (C' := monoidal p' m') (homDataTw k i w g d).χ.hom
    (pseudomonoid p m l) (homDataTw k i w g d).δ

/-- The cells that move `H f` past `χ`, for `f` tensored with an identity on either side, are
zero although the naturality cell of `χ` is `i`: the unit constraint `1 ≅ H 1`, of value `-i`,
is pasted to it. -/
theorem χNatRight_twisted (p m p' m' k i w g d : ZMod 4) :
    val (TensorComparison.χNatRight (C := monoidal p m) (C' := monoidal p' m')
      (homDataTw k i w g d).χ.hom (𝟙 pt) pt).hom = 0 ∧
    val (TensorComparison.χNatLeft (C := monoidal p m) (C' := monoidal p' m')
      (homDataTw k i w g d).χ.hom pt (𝟙 pt)).hom = 0 :=
  have core : ∀ i : ZMod 4,
      val (TensorComparison.χNatRight (C := monoidal 0 0) (C' := monoidal 0 0)
      (homDataTw 0 i 0 0 0).χ.hom (𝟙 pt) pt).hom = 0 ∧
      val (TensorComparison.χNatLeft (C := monoidal 0 0) (C' := monoidal 0 0)
      (homDataTw 0 i 0 0 0).χ.hom pt (𝟙 pt)).hom = 0 := by
    decide +kernel
  core i

/-- The associator of the image has value `kα + ω - i`: the composition constraint of the
homomorphism, of value `-i`, enters the side with three 1-cells once more than the side with
two. -/
theorem mapAssoc_twisted (p m l p' m' k i w g d : ZMod 4) :
    val (imageAssocTw p m l p' m' k i w g d).hom = k * (-p) + w - i :=
  have core : ∀ p k i w : ZMod 4,
      val (imageAssocTw p 0 0 0 0 k i w 0 0).hom = k * (-p) + w - i := by
    decide +kernel
  core p k i w

/-- The left unitor of the image has value `kλ - γ + i`. -/
theorem mapLeftUnit_twisted (p m l p' m' k i w g d : ZMod 4) :
    val (imageLeftUnitTw p m l p' m' k i w g d).hom = k * l - g + i :=
  have core : ∀ l k i g : ZMod 4,
      val (imageLeftUnitTw 0 0 l 0 0 k i 0 g 0).hom = k * l - g + i := by
    decide +kernel
  core l k i g

/-- The right unitor of the image has value `kρ + δ + i`, with `ρ = -p + l + m`. -/
theorem mapRightUnit_twisted (p m l p' m' k i w g d : ZMod 4) :
    val (imageRightUnitTw p m l p' m' k i w g d).hom = k * (-p + l + m) + d + i :=
  have core : ∀ p m l k i d : ZMod 4,
      val (imageRightUnitTw p m l 0 0 k i 0 0 d).hom = k * (-p + l + m) + d + i := by
    decide +kernel
  core p m l k i d

/-- The image of a 2-cell `t` on the identity under `homDataTw k i w g d` has value `kt`: the
unit constraint and its inverse cancel. -/
theorem mapTwist_twisted (k i w g d t : ZMod 4) :
    val ((homDataTw k i w g d).toPseudofunctor.mapTwist (A := pt)
      (isoOf t)).hom = k * t :=
  have core : ∀ k i t : ZMod 4,
      val ((homDataTw k i 0 0 0).toPseudofunctor.mapTwist (A := pt)
        (isoOf t)).hom = k * t := by
    decide +kernel
  core k i t

/-- For the data `homDataTw k i w g d` too, the associator of the image satisfies the pentagon
equation of the target exactly when the data satisfy the axiom (HTA1): the constraints of the
homomorphism and the naturality cells of `χ` enter the associator of the image and the two
sides of the axiom in the same way. -/
theorem pentagonLaw_image_iff_hta1_twisted (p m l p' m' k i w g d : ZMod 4) :
    Pseudomonoid.PentagonLaw (pentagonator p') mulCell (imageAssocTw p m l p' m' k i w g d) ↔
      (homDataTw k i w g d).HTA1 (monoidal p m) (monoidal p' m') := by
  have key : ∀ p p' k i w : ZMod 4, k * -p + w - i = -p' ↔ w = k * p - p' + i := by decide
  have e : imageAssocTw p m l p' m' k i w g d = isoOf (k * (-p) + w - i) :=
    Iso.ext (mapAssoc_twisted p m l p' m' k i w g d)
  rw [e, hta1_tw_iff]
  exact (pentagonLaw_iff p' _).trans (key p p' k i w)

/-- For the data `homDataTw k i w g d` too, the cells of the image satisfy the triangle
equation of the target exactly when the data satisfy the axiom (HTA2). -/
theorem triangleLaw_image_iff_hta2_twisted (p m l p' m' k i w g d : ZMod 4) :
    Pseudomonoid.TriangleLaw (twoUnitors p' m' p') mulCell unitCell
        (imageAssocTw p m l p' m' k i w g d) (imageLeftUnitTw p m l p' m' k i w g d)
        (imageRightUnitTw p m l p' m' k i w g d) ↔
      (homDataTw k i w g d).HTA2 (monoidal p m) (monoidal p' m') := by
  have key : ∀ p m l m' k i w g d : ZMod 4,
      k * -p + w - i + (k * l - g + i) + m' = k * (-p + l + m) + d + i ↔
        g + d = w - k * m + m' - i := by
    intro p m l m' k i w g d
    constructor <;> intro h <;> linear_combination -h
  have e : imageAssocTw p m l p' m' k i w g d = isoOf (k * (-p) + w - i) :=
    Iso.ext (mapAssoc_twisted p m l p' m' k i w g d)
  have el : imageLeftUnitTw p m l p' m' k i w g d = isoOf (k * l - g + i) :=
    Iso.ext (mapLeftUnit_twisted p m l p' m' k i w g d)
  have er : imageRightUnitTw p m l p' m' k i w g d = isoOf (k * (-p + l + m) + d + i) :=
    Iso.ext (mapRightUnit_twisted p m l p' m' k i w g d)
  rw [e, el, er, hta2_tw_iff]
  exact (triangleLaw_iff p' m' p' _ _ _).trans (key p m l m' k i w g d)

/-- The image of `pseudomonoid p m l` under data `homDataTw k i w g d` that satisfy (HTA1) and
(HTA2) is a pseudomonoid of the target. -/
def imageFourTw (p m l p' m' k i w g d : ZMod 4)
    (h₁ : (homDataTw k i w g d).HTA1 (monoidal p m) (monoidal p' m'))
    (h₂ : (homDataTw k i w g d).HTA2 (monoidal p m) (monoidal p' m')) :
    Pseudomonoid (monoidal p' m') where
  carrier := pt
  mul := mulCell
  one := unitCell
  assoc := imageAssocTw p m l p' m' k i w g d
  leftUnit := imageLeftUnitTw p m l p' m' k i w g d
  rightUnit := imageRightUnitTw p m l p' m' k i w g d
  pentagon := (pentagonLaw_image_iff_hta1_twisted p m l p' m' k i w g d).2 h₁
  triangle := (triangleLaw_image_iff_hta2_twisted p m l p' m' k i w g d).2 h₂

/-- The identity on 2-cells with the constraints `i`, `ω = i`, `γ = -d`, `δ = d` satisfies
(HTA1) and (HTA2) from `monoidal p m` to itself, and the image of `pseudomonoid p m l` under it
has the associator of `pseudomonoid p m l` and the unitors of `pseudomonoid p m (l + d + i)`:
the constraints of the homomorphism cancel in the associator and move the unitors. -/
theorem image_id_twisted (p m l i d : ZMod 4) :
    (homDataTw 1 i i (-d) d).HTA1 (monoidal p m) (monoidal p m) ∧
      (homDataTw 1 i i (-d) d).HTA2 (monoidal p m) (monoidal p m) ∧
      val (imageAssocTw p m l p m 1 i i (-d) d).hom = val (pseudomonoid p m l).assoc.hom ∧
      val (imageLeftUnitTw p m l p m 1 i i (-d) d).hom =
        val (pseudomonoid p m (l + d + i)).leftUnit.hom ∧
      val (imageRightUnitTw p m l p m 1 i i (-d) d).hom =
        val (pseudomonoid p m (l + d + i)).rightUnit.hom := by
  rw [hta1_tw_iff, hta2_tw_iff, mapAssoc_twisted, mapLeftUnit_twisted, mapRightUnit_twisted]
  change _ ∧ _ ∧ _ = -p ∧ _ = l + d + i ∧ _ = -p + (l + d + i) + m
  revert p m l i d
  decide

end CategoryTheory.Bicategory.PseudomonoidImageSanity

namespace CategoryTheory.Bicategory.PseudomonoidImageSanity

/-! ### Monoidal categories under the identity homomorphism of the bicategory of categories

A monoidal category `V` is a pseudomonoid `ofMonoidalCategory V` in the cartesian monoidal
bicategory of categories, and the identity of this bicategory is a monoidal homomorphism
`idHom`, with constraint cells pasted from unitors.  The image cells are pastings of more than
ten 2-cells each; they give the associator and the unitors of `V` back, in their direction. -/

section Cat

universe v u

open CategoryTheory Bicategory CatCartesian MonoidalCategory
open scoped CategoryTheory.Prod

variable (P : Pseudomonoid monoidalBicategory.{v, u})

/-- The multiplication of the image of a pseudomonoid of categories under the identity
homomorphism is its multiplication. -/
theorem mapMul_idHom : idHom.mapMul P = P.mul :=
  rfl

/-- The unit of the image of a pseudomonoid of categories under the identity homomorphism is
its unit. -/
theorem mapOne_idHom : idHom.mapOne P = P.one :=
  rfl

/-- The associator of the image of a pseudomonoid of categories under the identity homomorphism
is its associator: the cells `χ` and `ω` of the identity pasted around it cancel. -/
theorem mapAssoc_idHom : idHom.mapAssoc P = P.assoc :=
  CatCartesian.mapAssoc_idHom P

/-- The left unitor of the image of a pseudomonoid of categories under the identity
homomorphism is its left unitor. -/
theorem mapLeftUnit_idHom : idHom.mapLeftUnit P = P.leftUnit :=
  CatCartesian.mapLeftUnit_idHom P

/-- The right unitor of the image of a pseudomonoid of categories under the identity
homomorphism is its right unitor. -/
theorem mapRightUnit_idHom : idHom.mapRightUnit P = P.rightUnit :=
  CatCartesian.mapRightUnit_idHom P

/-- The image of a pseudomonoid of categories under the identity homomorphism satisfies the
pentagon equation. -/
theorem pentagonLaw_image_idHom :
    Pseudomonoid.PentagonLaw monoidalBicategory.pentagonator (idHom.mapMul P)
      (idHom.mapAssoc P) := by
  rw [mapAssoc_idHom]
  exact P.pentagon

/-- The image of a pseudomonoid of categories under the identity homomorphism satisfies the
triangle equation. -/
theorem triangleLaw_image_idHom :
    Pseudomonoid.TriangleLaw monoidalBicategory.twoUnitors (idHom.mapMul P) (idHom.mapOne P)
      (idHom.mapAssoc P) (idHom.mapLeftUnit P) (idHom.mapRightUnit P) := by
  rw [mapAssoc_idHom, mapLeftUnit_idHom, mapRightUnit_idHom]
  exact P.triangle

section Monoidal

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]

/-- The associator of the image of a monoidal category under the identity homomorphism has the
associators of the category as components. -/
theorem mapAssoc_ofMonoidalCategory_app (x y z : V) :
    (idHom.mapAssoc (ofMonoidalCategory V)).hom.toNatTrans.app ((x, y), z) = (α_ x y z).hom :=
  mapAssoc_idHom_app (ofMonoidalCategory V) ((x, y), z)

/-- The left unitor of the image of a monoidal category under the identity homomorphism has the
left unitors of the category as components. -/
theorem mapLeftUnit_ofMonoidalCategory_app (x : V) :
    (idHom.mapLeftUnit (ofMonoidalCategory V)).hom.toNatTrans.app (unitPoint, x) = (λ_ x).hom :=
  mapLeftUnit_idHom_app (ofMonoidalCategory V) (unitPoint, x)

/-- The right unitor of the image of a monoidal category under the identity homomorphism has
the right unitors of the category as components. -/
theorem mapRightUnit_ofMonoidalCategory_app (x : V) :
    (idHom.mapRightUnit (ofMonoidalCategory V)).hom.toNatTrans.app (x, unitPoint) = (ρ_ x).hom :=
  mapRightUnit_idHom_app (ofMonoidalCategory V) (x, unitPoint)

end Monoidal

/-- For the category of types with the product, the associator of the image moves the
brackets of a triple to the right. -/
theorem mapAssoc_types_apply (X Y Z : Type u) (a : X) (b : Y) (c : Z) :
    (show (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z) from
      (idHom.mapAssoc (ofMonoidalCategory (Type u))).hom.toNatTrans.app ((X, Y), Z))
        ((a, b), c) = (a, (b, c)) := by
  rw [mapAssoc_ofMonoidalCategory_app]
  rfl

/-- For the category of types with the product, the left unitor of the image is the second
projection. -/
theorem mapLeftUnit_types_apply (X : Type u) (a : X) :
    (show 𝟙_ (Type u) ⊗ X ⟶ X from
      (idHom.mapLeftUnit (ofMonoidalCategory (Type u))).hom.toNatTrans.app (unitPoint, X))
        (PUnit.unit, a) = a := by
  rw [mapLeftUnit_ofMonoidalCategory_app]
  rfl

/-- For the category of types with the product, the right unitor of the image is the first
projection. -/
theorem mapRightUnit_types_apply (X : Type u) (a : X) :
    (show X ⊗ 𝟙_ (Type u) ⟶ X from
      (idHom.mapRightUnit (ofMonoidalCategory (Type u))).hom.toNatTrans.app (X, unitPoint))
        (a, PUnit.unit) = a := by
  rw [mapRightUnit_ofMonoidalCategory_app]
  rfl

end Cat

end CategoryTheory.Bicategory.PseudomonoidImageSanity

namespace CategoryTheory.Bicategory.PseudomonoidImageSanity

/-! ### Monoidal categories under the square homomorphism

The square `C ↦ C × C` is a monoidal homomorphism `squareHom` of the cartesian monoidal
bicategory of categories which is not the identity: its tensor comparison `χ` is the exchange
of the middle factors of a fourfold product.  The image of every pseudomonoid of categories
under it is a pseudomonoid, and the image of a monoidal category `V` is the product monoidal
category `V × V`. -/

section Square

universe v u

open CategoryTheory Bicategory CatCartesian MonoidalCategory
open scoped CategoryTheory.Prod

variable (P : Pseudomonoid monoidalBicategory.{v, u})

/-- The tensor comparison `χ` of the square exchanges the middle factors, the multiplication of
the image of a pseudomonoid of categories multiplies the first entries and the second entries
of two pairs, and the associator of the image has the pairs of components of the associator as
components: the exchanges `χ` and the cell `ω` pasted around the image of the associator sort
the six entries. -/
theorem mapAssoc_squareHom_app (x x' y y' z z' : P.carrier) :
    (squareMonoidalHom.χApp P.carrier P.carrier).toFunctor.obj ((x, x'), (y, y')) = ((x, y), (x', y')) ∧
      (squareMonoidalHom.mapMul P).toFunctor.obj ((x, x'), (y, y')) =
        (P.mul.toFunctor.obj (x, y), P.mul.toFunctor.obj (x', y')) ∧
      (squareMonoidalHom.mapAssoc P).hom.toNatTrans.app (((x, x'), (y, y')), (z, z')) =
        ((P.assoc.hom.toNatTrans.app ((x, y), z), P.assoc.hom.toNatTrans.app ((x', y'), z')) :
          (_, _) ⟶ (_, _)) :=
  ⟨rfl, rfl, CatCartesian.mapAssoc_squareHom_app P (((x, x'), (y, y')), (z, z'))⟩

/-- The unit of the image of a pseudomonoid of categories under the square is the pair of its
unit with itself, and the left unitor of the image has the pairs of components of its left
unitor as components. -/
theorem mapLeftUnit_squareHom_app (x x' : P.carrier) :
    (squareMonoidalHom.mapOne P).toFunctor.obj unitPoint =
        (P.one.toFunctor.obj unitPoint, P.one.toFunctor.obj unitPoint) ∧
      (squareMonoidalHom.mapLeftUnit P).hom.toNatTrans.app (unitPoint, (x, x')) =
        ((P.leftUnit.hom.toNatTrans.app (unitPoint, x),
          P.leftUnit.hom.toNatTrans.app (unitPoint, x')) : (_, _) ⟶ (_, _)) :=
  ⟨rfl, CatCartesian.mapLeftUnit_squareHom_app P (unitPoint, (x, x'))⟩

/-- The right unitor of the image of a pseudomonoid of categories under the square has the
pairs of components of its right unitor as components. -/
theorem mapRightUnit_squareHom_app (x x' : P.carrier) :
    (squareMonoidalHom.mapRightUnit P).hom.toNatTrans.app ((x, x'), unitPoint) =
      ((P.rightUnit.hom.toNatTrans.app (x, unitPoint),
        P.rightUnit.hom.toNatTrans.app (x', unitPoint)) : (_, _) ⟶ (_, _)) :=
  CatCartesian.mapRightUnit_squareHom_app P ((x, x'), unitPoint)

/-- The square satisfies the axiom (HTA1) for the cartesian monoidal bicategory of categories,
and the image of every pseudomonoid of categories under it satisfies the pentagon equation of
the target: in components it is the pentagon equation of the pseudomonoid in each of the two
entries. -/
theorem pentagonLaw_image_squareHom :
    squareHom.{v, u}.HTA1 monoidalBicategory monoidalBicategory ∧
      Pseudomonoid.PentagonLaw monoidalBicategory.pentagonator (squareMonoidalHom.mapMul P)
        (squareMonoidalHom.mapAssoc P) :=
  ⟨squareHom_hta1, CatCartesian.pentagonLaw_image_squareHom P⟩

/-- The square satisfies the axiom (HTA2), and the image of every pseudomonoid of categories
under it satisfies the triangle equation of the target. -/
theorem triangleLaw_image_squareHom :
    squareHom.{v, u}.HTA2 monoidalBicategory monoidalBicategory ∧
      Pseudomonoid.TriangleLaw monoidalBicategory.twoUnitors (squareMonoidalHom.mapMul P)
        (squareMonoidalHom.mapOne P) (squareMonoidalHom.mapAssoc P) (squareMonoidalHom.mapLeftUnit P)
        (squareMonoidalHom.mapRightUnit P) :=
  ⟨squareHom_hta2, CatCartesian.triangleLaw_image_squareHom P⟩

section Monoidal

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]

/-- The multiplication of the image of a monoidal category `V` under the square is the tensor
product of the product monoidal category `V × V`. -/
theorem mapMul_square_obj (x y : V × V) :
    (squareMonoidalHom.mapMul (ofMonoidalCategory V)).toFunctor.obj (x, y) = x ⊗ y :=
  rfl

/-- The unit of the image of a monoidal category `V` under the square is the unit object of
`V × V`. -/
theorem mapOne_square_obj :
    (squareMonoidalHom.mapOne (ofMonoidalCategory V)).toFunctor.obj unitPoint = 𝟙_ (V × V) :=
  rfl

/-- The associator of the image of a monoidal category `V` under the square has the associators
of the product monoidal category `V × V` as components. -/
theorem mapAssoc_square_app (x y z : V × V) :
    (squareMonoidalHom.mapAssoc (ofMonoidalCategory V)).hom.toNatTrans.app ((x, y), z) =
      (α_ x y z).hom :=
  CatCartesian.mapAssoc_squareHom_app (ofMonoidalCategory V) ((x, y), z)

/-- The left unitor of the image of a monoidal category `V` under the square has the left
unitors of `V × V` as components. -/
theorem mapLeftUnit_square_app (x : V × V) :
    (squareMonoidalHom.mapLeftUnit (ofMonoidalCategory V)).hom.toNatTrans.app (unitPoint, x) =
      (λ_ x).hom :=
  CatCartesian.mapLeftUnit_squareHom_app (ofMonoidalCategory V) (unitPoint, x)

/-- The right unitor of the image of a monoidal category `V` under the square has the right
unitors of `V × V` as components. -/
theorem mapRightUnit_square_app (x : V × V) :
    (squareMonoidalHom.mapRightUnit (ofMonoidalCategory V)).hom.toNatTrans.app (x, unitPoint) =
      (ρ_ x).hom :=
  CatCartesian.mapRightUnit_squareHom_app (ofMonoidalCategory V) (x, unitPoint)

/-- The multiplication of the image of a monoidal category `V` under the square is the
multiplication of the pseudomonoid of the product monoidal category `V × V`. -/
theorem mapMul_square :
    squareMonoidalHom.mapMul (ofMonoidalCategory V) = (ofMonoidalCategory (V × V)).mul :=
  rfl

/-- The unit of the image of a monoidal category `V` under the square is the unit of the
pseudomonoid of the product monoidal category `V × V`. -/
theorem mapOne_square :
    squareMonoidalHom.mapOne (ofMonoidalCategory V) = (ofMonoidalCategory (V × V)).one :=
  rfl

/-- The associator of the image of a monoidal category `V` under the square is the associator
of the pseudomonoid of the product monoidal category `V × V`. -/
theorem mapAssoc_square :
    squareMonoidalHom.mapAssoc (ofMonoidalCategory V) = (ofMonoidalCategory (V × V)).assoc :=
  Iso.ext (Cat.Hom₂.ext (NatTrans.ext (funext fun p =>
    CatCartesian.mapAssoc_squareHom_app (ofMonoidalCategory V) p)))

/-- The left unitor of the image of a monoidal category `V` under the square is the left unitor
of the pseudomonoid of the product monoidal category `V × V`. -/
theorem mapLeftUnit_square :
    squareMonoidalHom.mapLeftUnit (ofMonoidalCategory V) = (ofMonoidalCategory (V × V)).leftUnit :=
  Iso.ext (Cat.Hom₂.ext (NatTrans.ext (funext fun p =>
    CatCartesian.mapLeftUnit_squareHom_app (ofMonoidalCategory V) p)))

/-- The right unitor of the image of a monoidal category `V` under the square is the right
unitor of the pseudomonoid of the product monoidal category `V × V`. -/
theorem mapRightUnit_square :
    squareMonoidalHom.mapRightUnit (ofMonoidalCategory V) = (ofMonoidalCategory (V × V)).rightUnit :=
  Iso.ext (Cat.Hom₂.ext (NatTrans.ext (funext fun p =>
    CatCartesian.mapRightUnit_squareHom_app (ofMonoidalCategory V) p)))

end Monoidal

end Square

end CategoryTheory.Bicategory.PseudomonoidImageSanity
