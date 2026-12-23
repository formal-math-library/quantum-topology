/-
The double delooping of `ℤ/4` as bundled symmetric monoidal bicategories, with symmetric
monoidal homomorphisms, transformations and modifications between them.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.Lemmas.Bicategory.DeloopFourModification

/-!
# Symmetric monoidal cells in the double delooping of `ℤ/4`

The family `DeloopFour.symmetricOver p m y` bundled as symmetric monoidal bicategories
`sym p m y`, the symmetric monoidal homomorphisms `symHom` on multiplication by `k`, the
symmetric monoidal transformations `symTrans` between two of them with tensor cell `Π = q`,
and the monoidal modification `symMod` between two of those, whose value is forced to be the
difference of the tensor cells (`symMod_val`, `monoidalModification_symTrans_val`).
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

/-- The double delooping of `ℤ/4` as a symmetric monoidal bicategory, with pentagonator
`π = p`, 2-unitors `λ⁻¹ = ρ⁻¹ = p` and `μ⁻¹ = m`, zero braiding cells, hexagonators `R = 2p + y` and
`S = y`, and syllepsis `-(R + S)`. -/
def sym (p m y : ZMod 4) : SymMonBicat.{0, 0, 0} where
  carrier := Deloop
  monoidal := monoidal p m
  sylleptic := (symmetricOver p m y).toSyllepticMonoidalBicategory
  isSymmetric := (symmetricOver p m y).symmetric

/-- The symmetric monoidal homomorphism `sym p m y → sym p' m' y'` that multiplies 2-cells by
`k`, with zero `χ` and `ι` and with the cells `ω = kp - p'`, `γ = g`, `δ = ω - km + m' - g`
and `u = ky - y' + ω`. -/
def symHom (p m y p' m' y' k g : ZMod 4) :
    SymmetricMonoidalHomomorphism (sym p m y) (sym p' m' y') where
  __ :=
    syllepticData p m y p' m' y' k (k * p - p') g (k * p - p' - k * m + m' - g)
      (k * y - y' + (k * p - p')) (by revert p y p' y' k; decide)
  hta1 := (hta1_iff p m p' m' k _ g _).2 rfl
  hta2 := (hta2_iff p m p' m' k _ g _).2 (by ring)
  bha1 := (bha1_iff p m y p' m' y' k _ g _ _).2 (by ring)
  bha2 := (bha2_iff p m y p' m' y' k _ g _ _).2 rfl

/-- The symmetric monoidal transformation from `symHom p m y p' m' y' k g` to
`symHom p m y p' m' y' k g'` on the identity transformation, with `Π = q` and
`M = q + g' - g`. -/
def symTrans (p m y p' m' y' k g g' q : ZMod 4) :
    SymmetricMonoidalTransformation (symHom p m y p' m' y' k g) (symHom p m y p' m' y' k g') where
  __ :=
    braidedTransData p m y p' m' y' k (k * p - p') g (k * p - p' - k * m + m' - g) (k * p - p')
      g' (k * p - p' - k * m + m' - g') (k * y - y' + (k * p - p')) q (q + g' - g)
  mbta1 := (mbta1_iff k _ g _ _ g' _ q _).2 rfl
  mbta2 := (mbta2_iff k _ g _ _ g' _ q _).2 (by ring)
  mbta3 := (mbta3_iff k _ g _ _ g' _ q _).2 (by ring)

/-- The cells of `symTrans p m y p' m' y' k g g' q`. -/
theorem symTrans_cells (p m y p' m' y' k g g' q : ZMod 4) :
    val ((symTrans p m y p' m' y' k g g' q).tensorMod pt pt).hom = q ∧
      val (symTrans p m y p' m' y' k g g' q).unitMod.hom = q + g' - g :=
  ⟨rfl, rfl⟩

/-- The monoidal modification from `symTrans … q` to `symTrans … q'`, of value `q - q'`. -/
def symMod (p m y p' m' y' k g g' q q' : ZMod 4) :
    MonoidalModification (symTrans p m y p' m' y' k g g' q).toMonoidalTransformationData
      (symTrans p m y p' m' y' k g g' q').toMonoidalTransformationData :=
  transMod k _ g _ _ g' _ q _ q' _ (q - q') rfl (by ring)

/-- The value of `symMod`. -/
theorem symMod_val (p m y p' m' y' k g g' q q' : ZMod 4) :
    val ((symMod p m y p' m' y' k g g' q q').app pt) = q - q' :=
  rfl

/-- Every monoidal modification from `symTrans … q` to `symTrans … q'` has the value
`q - q'`. -/
theorem monoidalModification_symTrans_val (p m y p' m' y' k g g' q q' : ZMod 4)
    (μ : MonoidalModification (symTrans p m y p' m' y' k g g' q).toMonoidalTransformationData
      (symTrans p m y p' m' y' k g g' q').toMonoidalTransformationData) :
    val (μ.app pt) = q - q' :=
  monoidalModification_val_tensor k _ g _ _ g' _ q _ q' _ μ

end CategoryTheory.Bicategory.DeloopFour
