/-
Homomorphism and transformation data on the double delooping of `ℤ/4`, with the values of the
braided and the transformation axioms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.Lemmas.Bicategory.DeloopFourBase

/-!
# The double delooping of `ℤ/4`: homomorphism and transformation data

Over the structures of `Canon.Lemmas.Bicategory.DeloopFourBase`:

* homomorphism data `(k; ω, γ, δ, u) = (k; w, g, d, v)` on `scale k`, multiplication by `k`,
  from `symmetricOver p m y` to `symmetricOver p' m' y'` (`homData`, `braidedData`,
  `syllepticData`): (BHA1) is `v = k(2p + y) - (2p' + y') - w` (`bha1_iff`), (BHA2) is
  `v = ky - y' + w` (`bha2_iff`), and (SHA1) is `2v = 2(k(p + y) + p' + y')` (`sha1Left_val`,
  `sha1Right_val`). The two sides of each axiom are evaluated separately (`bha1a_val`, …).
* transformation data `(Π, M) = (q, e)` on the identity transformation of `scale k`
  (`transData`, `braidedTransData`): (MBTA1) is `w = w'`, (MBTA2) is `e - q = g' - g`, (MBTA3)
  is `e - q = d - d'` (`mbta1_iff`, `mbta2_iff`, `mbta3_iff`).

Signs are visible, since `1 ≠ -1` in `ℤ/4`. The values of (HTA1) and (HTA2) are in
`Canon.Lemmas.Bicategory.DeloopFour`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

/-- Monoidal homomorphism data on `scale k`, with zero `χ` and `ι` and with the cells `ω = w`,
`γ = g`, `δ = d`. -/
def homData (k w g d : ZMod 4) : MonoidalHomomorphismData tensorUnit tensorUnit where
  toPseudofunctor := scale k
  χ := scaleComparison k
  ι := Bicategory.Equivalence.id pt
  ω _ _ _ := isoOf w
  ω_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'; cases f; cases g; cases h
    revert k w
    decide +kernel
  γ _ := isoOf g
  γ_naturality {A A'} f := by
    cases A; cases A'; cases f
    revert k g
    decide +kernel
  δ _ := isoOf d
  δ_naturality {A A'} f := by
    cases A; cases A'; cases f
    revert k d
    decide +kernel

/-- The symmetric structure over `monoidal p m` with `S = y`: the structure
`symmetric p p m p y`. -/
abbrev symmetricOver (p m y : ZMod 4) :
    SymmetricMonoidalBicategory (monoidal p m).toTensorAssociator (monoidal p m).pentagonator
      (monoidal p m).associahedron (monoidal p m).tensorUnit (monoidal p m).twoUnitors :=
  symmetric p p m p y

/-- Braided monoidal homomorphism data on `homData k 0 0 0` between the structures with zero
cells, with `u = v`: the case from which `braidedData` takes its modification law. -/
def braidedDataZero (k v : ZMod 4) :
    BraidedMonoidalHomomorphismData (symmetricOver 0 0 0).toBraidedMonoidalBicategory
      (symmetricOver 0 0 0).toBraidedMonoidalBicategory where
  toMonoidalHomomorphismData := homData k 0 0 0
  u _ _ := isoOf v
  u_naturality {A B A' B'} f g' := by
    cases A; cases B; cases A'; cases B'; cases f; cases g'
    revert k v
    decide +kernel

/-- Braided monoidal homomorphism data on `homData k w g d`, from the structure
`symmetricOver p m y` to `symmetricOver p' m' y'`, with `u = v`. -/
def braidedData (p m y p' m' y' k w g d v : ZMod 4) :
    BraidedMonoidalHomomorphismData (symmetricOver p m y).toBraidedMonoidalBicategory
      (symmetricOver p' m' y').toBraidedMonoidalBicategory where
  toMonoidalHomomorphismData := homData k w g d
  u _ _ := isoOf v
  u_naturality f g' := (braidedDataZero k v).u_naturality f g'

/-- The first side of (BHA1) has value `2ω - u - kR`, with `R = 2π + S` the first hexagonator
of the source. -/
theorem bha1a_val (p m y p' m' y' k w g d v : ZMod 4) :
    val ((braidedData p m y p' m' y' k w g d v).bha1a pt pt pt).hom =
      2 * w - v - k * (2 * p + y) :=
  have core : ∀ p y k w v : ZMod 4, val ((braidedData p 0 y 0 0 0 k w 0 0 v).bha1a pt pt pt).hom =
      2 * w - v - k * (2 * p + y) := by
    decide +kernel
  core p y k w v

/-- The second side of (BHA1) has value `ω + 2u - R′`, with `R′ = 2π′ + S′` the first
hexagonator of the target. -/
theorem bha1b_val (p m y p' m' y' k w g d v : ZMod 4) :
    val ((braidedData p m y p' m' y' k w g d v).bha1b pt pt pt).hom =
      w + 2 * v - (2 * p' + y') :=
  have core : ∀ p' y' w v : ZMod 4,
      val ((braidedData 0 0 0 p' 0 y' 0 w 0 0 v).bha1b pt pt pt).hom =
        w + 2 * v - (2 * p' + y') := by
    decide +kernel
  core p' y' w v

/-- (BHA1) holds exactly when `u = kR - R′ - ω`,
with `R = 2π + S` and `R′ = 2π′ + S′`. -/
theorem bha1_iff (p m y p' m' y' k w g d v : ZMod 4) :
    (braidedData p m y p' m' y' k w g d v).BHA1 ↔
      v = k * (2 * p + y) - (2 * p' + y') - w := by
  have key : (2 * w - v - k * (2 * p + y) = w + 2 * v - (2 * p' + y')) ↔
      v = k * (2 * p + y) - (2 * p' + y') - w := by
    revert p y p' y' k w v
    decide
  refine ⟨fun h => key.1 ?_, fun h A B C => ?_⟩
  · rw [← bha1a_val p m y p' m' y' k w g d v, ← bha1b_val p m y p' m' y' k w g d v]
    exact congrArg val (h pt pt pt)
  · cases A; cases B; cases C
    exact (bha1a_val p m y p' m' y' k w g d v).trans
      ((key.2 h).trans (bha1b_val p m y p' m' y' k w g d v).symm)

/-- The first side of (BHA2) has value `2ω - u - kS`. -/
theorem bha2a_val (p m y p' m' y' k w g d v : ZMod 4) :
    val ((braidedData p m y p' m' y' k w g d v).bha2a pt pt pt).hom = 2 * w - v - k * y :=
  have core : ∀ y k w v : ZMod 4, val ((braidedData 0 0 y 0 0 0 k w 0 0 v).bha2a pt pt pt).hom =
      2 * w - v - k * y := by
    decide +kernel
  core y k w v

/-- The second side of (BHA2) has value `2u - ω - S′`. -/
theorem bha2b_val (p m y p' m' y' k w g d v : ZMod 4) :
    val ((braidedData p m y p' m' y' k w g d v).bha2b pt pt pt).hom = 2 * v - w - y' :=
  have core : ∀ y' w v : ZMod 4, val ((braidedData 0 0 0 0 0 y' 0 w 0 0 v).bha2b pt pt pt).hom =
      2 * v - w - y' := by
    decide +kernel
  core y' w v

/-- (BHA2) holds exactly when `u = kS - S′ + ω`. -/
theorem bha2_iff (p m y p' m' y' k w g d v : ZMod 4) :
    (braidedData p m y p' m' y' k w g d v).BHA2 ↔ v = k * y - y' + w := by
  have key : (2 * w - v - k * y = 2 * v - w - y') ↔ v = k * y - y' + w := by
    revert y y' k w v
    decide
  refine ⟨fun h => key.1 ?_, fun h A B C => ?_⟩
  · rw [← bha2a_val p m y p' m' y' k w g d v, ← bha2b_val p m y p' m' y' k w g d v]
    exact congrArg val (h pt pt pt)
  · cases A; cases B; cases C
    exact (bha2a_val p m y p' m' y' k w g d v).trans
      ((key.2 h).trans (bha2b_val p m y p' m' y' k w g d v).symm)

/-- The left side of (SHA1), the full twist of the target whiskered by `χ`, has value
`2(π′ + S′)`. -/
theorem sha1Left_val (p m y p' m' y' k w g d v : ZMod 4) :
    val (((symmetricOver p' m' y').syllepsis.fullTwistIso
          ((braidedData p m y p' m' y' k w g d v).obj pt)
          ((braidedData p m y p' m' y' k w g d v).obj pt)).hom ▷
        (braidedData p m y p' m' y' k w g d v).χ.hom.app (pt, pt) ≫ (λ_ _).hom) =
      2 * (p' + y') :=
  have core : ∀ p' y' : ZMod 4,
      val (((symmetricOver p' 0 y').syllepsis.fullTwistIso
            ((braidedData 0 0 0 p' 0 y' 0 0 0 0 0).obj pt)
            ((braidedData 0 0 0 p' 0 y' 0 0 0 0 0).obj pt)).hom ▷
          (braidedData 0 0 0 p' 0 y' 0 0 0 0 0).χ.hom.app (pt, pt) ≫ (λ_ _).hom) =
        2 * (p' + y') := by
    decide +kernel
  core p' y'

/-- The right side of (SHA1), the pasting of two `u`'s and the image of the full twist of the
source, has value `2u + 2k(π + S)`. -/
theorem sha1Right_val (p m y p' m' y' k w g d v : ZMod 4) :
    val ((α_ _ _ _).hom ≫ _ ◁ ((braidedData p m y p' m' y' k w g d v).u pt pt).hom ≫
        (α_ _ _ _).inv ≫ ((braidedData p m y p' m' y' k w g d v).u pt pt).hom ▷ _ ≫
        (α_ _ _ _).hom ≫ (braidedData p m y p' m' y' k w g d v).χ.hom.app (pt, pt) ◁
          (((braidedData p m y p' m' y' k w g d v).mapComp _ _).inv ≫
            (braidedData p m y p' m' y' k w g d v).map₂
              ((symmetricOver p m y).syllepsis.fullTwistIso pt pt).hom ≫
            ((braidedData p m y p' m' y' k w g d v).mapId _).hom) ≫ (ρ_ _).hom) =
      2 * v + 2 * (k * (p + y)) :=
  have core : ∀ p y k v : ZMod 4,
      val ((α_ _ _ _).hom ≫ _ ◁ ((braidedData p 0 y 0 0 0 k 0 0 0 v).u pt pt).hom ≫
          (α_ _ _ _).inv ≫ ((braidedData p 0 y 0 0 0 k 0 0 0 v).u pt pt).hom ▷ _ ≫
          (α_ _ _ _).hom ≫ (braidedData p 0 y 0 0 0 k 0 0 0 v).χ.hom.app (pt, pt) ◁
            (((braidedData p 0 y 0 0 0 k 0 0 0 v).mapComp _ _).inv ≫
              (braidedData p 0 y 0 0 0 k 0 0 0 v).map₂
                ((symmetricOver p 0 y).syllepsis.fullTwistIso pt pt).hom ≫
              ((braidedData p 0 y 0 0 0 k 0 0 0 v).mapId _).hom) ≫ (ρ_ _).hom) =
        2 * v + 2 * (k * (p + y)) := by
    decide +kernel
  core p y k v

/-- Sylleptic monoidal homomorphism data on `braidedData`: (SHA1) holds exactly when
`2u = 2(k(π + S) + π′ + S′)`, and this is assumed. -/
def syllepticData (p m y p' m' y' k w g d v : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) :
    SyllepticMonoidalHomomorphismData (symmetricOver p m y).toSyllepticMonoidalBicategory
      (symmetricOver p' m' y').toSyllepticMonoidalBicategory where
  toBraidedMonoidalHomomorphismData := braidedData p m y p' m' y' k w g d v
  sha1 A B := by
    cases A; cases B
    refine (sha1Left_val p m y p' m' y' k w g d v).trans
      (Eq.trans ?_ (sha1Right_val p m y p' m' y' k w g d v).symm)
    revert h
    revert p y p' y' k v
    decide

/-- Monoidal transformation data on the identity transformation of `scale k`, between the zero
data, with `Π = q` and `M = e`: the case from which `transData` takes its modification law. -/
def transDataZero (k q e : ZMod 4) :
    MonoidalTransformationData (homData k 0 0 0) (homData k 0 0 0) where
  toStrongTrans := Pseudofunctor.StrongTrans.id _
  tensorMod _ _ := isoOf q
  tensorMod_naturality {A B A' B'} f g := by
    cases A; cases B; cases A'; cases B'; cases f; cases g
    revert k q
    decide +kernel
  unitMod := isoOf e

/-- Monoidal transformation data on the identity transformation of `scale k`, from
`homData k w g d` to `homData k w' g' d'`, with `Π = q` and `M = e`. -/
def transData (k w g d w' g' d' q e : ZMod 4) :
    MonoidalTransformationData (homData k w g d) (homData k w' g' d') where
  toStrongTrans := Pseudofunctor.StrongTrans.id _
  tensorMod _ _ := isoOf q
  tensorMod_naturality f g := (transDataZero k q e).tensorMod_naturality f g
  unitMod := isoOf e

/-- The first side of (MBTA1) has value `ω + 2Π`, with `ω` the cell of the source. -/
theorem mbta1a_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).mbta1a pt pt pt).hom = w + 2 * q :=
  have core : ∀ w q : ZMod 4, val ((transData 0 w 0 0 0 0 0 q 0).mbta1a pt pt pt).hom =
      w + 2 * q := by
    decide +kernel
  core w q

/-- The second side of (MBTA1) has value `ω′ + 2Π`, with `ω′` the cell of the target. -/
theorem mbta1b_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).mbta1b pt pt pt).hom = w' + 2 * q :=
  have core : ∀ w' q : ZMod 4, val ((transData 0 0 0 0 w' 0 0 q 0).mbta1b pt pt pt).hom =
      w' + 2 * q := by
    decide +kernel
  core w' q

/-- (MBTA1) holds exactly when the two homomorphisms have the same `ω`. -/
theorem mbta1_iff (k w g d w' g' d' q e : ZMod 4) :
    (transData k w g d w' g' d' q e).MBTA1 ↔ w = w' := by
  have key : (w + 2 * q = w' + 2 * q) ↔ w = w' := add_left_inj _
  refine ⟨fun h => key.1 ?_, fun h A B C => ?_⟩
  · rw [← mbta1a_val k w g d w' g' d' q e, ← mbta1b_val k w g d w' g' d' q e]
    exact congrArg val (h pt pt pt)
  · cases A; cases B; cases C
    exact (mbta1a_val k w g d w' g' d' q e).trans
      ((key.2 h).trans (mbta1b_val k w g d w' g' d' q e).symm)

/-- The first side of (MBTA2) has value `Π - γ`, with `γ` the cell of the source. -/
theorem mbta2a_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).mbta2a pt).hom = q - g :=
  have core : ∀ g q : ZMod 4, val ((transData 0 0 g 0 0 0 0 q 0).mbta2a pt).hom = q - g := by
    decide +kernel
  core g q

/-- The second side of (MBTA2) has value `M - γ′`, with `γ′` the cell of the target. -/
theorem mbta2b_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).mbta2b pt).hom = e - g' :=
  have core : ∀ g' e : ZMod 4, val ((transData 0 0 0 0 0 g' 0 0 e).mbta2b pt).hom = e - g' := by
    decide +kernel
  core g' e

/-- (MBTA2) holds exactly when `M - Π = γ′ - γ`. -/
theorem mbta2_iff (k w g d w' g' d' q e : ZMod 4) :
    (transData k w g d w' g' d' q e).MBTA2 ↔ e - q = g' - g := by
  have key : (q - g = e - g') ↔ e - q = g' - g := by
    revert g g' q e
    decide
  refine ⟨fun h => key.1 ?_, fun h A => ?_⟩
  · rw [← mbta2a_val k w g d w' g' d' q e, ← mbta2b_val k w g d w' g' d' q e]
    exact congrArg val (h pt)
  · cases A
    exact (mbta2a_val k w g d w' g' d' q e).trans
      ((key.2 h).trans (mbta2b_val k w g d w' g' d' q e).symm)

/-- The first side of (MBTA3) has value `δ + Π`, with `δ` the cell of the source. -/
theorem mbta3a_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).mbta3a pt).hom = d + q :=
  have core : ∀ d q : ZMod 4, val ((transData 0 0 0 d 0 0 0 q 0).mbta3a pt).hom = d + q := by
    decide +kernel
  core d q

/-- The second side of (MBTA3) has value `δ′ + M`, with `δ′` the cell of the target. -/
theorem mbta3b_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).mbta3b pt).hom = d' + e :=
  have core : ∀ d' e : ZMod 4, val ((transData 0 0 0 0 0 0 d' 0 e).mbta3b pt).hom = d' + e := by
    decide +kernel
  core d' e

/-- (MBTA3) holds exactly when `M - Π = δ - δ′`. -/
theorem mbta3_iff (k w g d w' g' d' q e : ZMod 4) :
    (transData k w g d w' g' d' q e).MBTA3 ↔ e - q = d - d' := by
  have key : (d + q = d' + e) ↔ e - q = d - d' := by
    revert d d' q e
    decide
  refine ⟨fun h => key.1 ?_, fun h A => ?_⟩
  · rw [← mbta3a_val k w g d w' g' d' q e, ← mbta3b_val k w g d w' g' d' q e]
    exact congrArg val (h pt)
  · cases A
    exact (mbta3a_val k w g d w' g' d' q e).trans
      ((key.2 h).trans (mbta3b_val k w g d w' g' d' q e).symm)

/-- Braided monoidal transformation data on `transDataZero k q e`, between two copies of
`braidedDataZero k v`: the case from which `braidedTransData` takes its axiom (BTA1). -/
def braidedTransDataZero (k v q e : ZMod 4) :
    BraidedMonoidalTransformationData (braidedDataZero k v) (braidedDataZero k v) where
  toMonoidalTransformationData := transDataZero k q e
  bta1 A B := by
    cases A; cases B
    revert k v q e
    decide +kernel

/-- Braided monoidal transformation data on `transData`, between braided data with the same
`u = v`: the two sides of (BTA1) have values `u₂ + Π` and `u₁ + Π`. -/
def braidedTransData (p m y p' m' y' k w g d w' g' d' v q e : ZMod 4) :
    BraidedMonoidalTransformationData (braidedData p m y p' m' y' k w g d v)
      (braidedData p m y p' m' y' k w' g' d' v) where
  toMonoidalTransformationData := transData k w g d w' g' d' q e
  bta1 A B := (braidedTransDataZero k v q e).bta1 A B

end CategoryTheory.Bicategory.DeloopFour
