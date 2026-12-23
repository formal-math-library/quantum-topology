import Canon.LanglandsStatement.StackLine.Operations
import Canon.LanglandsStatement.StackLine.Tensor.Sanity
import Canon.Lemmas.LanglandsStatement.StackLine.GerbeMaps
import Canon.Lemmas.LanglandsStatement.StackLine.GerbeSigns
import Mathlib.Tactic.NormNum

/-!
# Tests of maps and products of gerbes of square roots

Maps of gerbes compose, and the squaring of units takes the automorphism `t` of the root of weight
one to that over `t ^ 2`.  The product of roots multiplies their pairings and their signs.
-/

noncomputable section

namespace LanglandsStatement.StackLineOperationsSanity

universe u

open CategoryTheory TensorProduct DerivedGeometry StackLineTensorSanity SatakeTheory

variable {k : Type u} [CommRing k] {X Y Z : ClassicalPrestack k}

variable {L : StackLine X} {L' : StackLine Y} (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (e : StackLine.Iso L' (L.pullback F))

/-- The map of gerbes lies over the morphism. -/
theorem squareRootGerbeMap_proj :
    (squareRootGerbeMap F e).toFunctor ⋙ (squareRootGerbeProj L).toFunctor =
      (squareRootGerbeProj L').toFunctor ⋙ F.toFunctor :=
  rfl

/-- The map of gerbes commutes with `-1`. -/
theorem squareRootGerbeMap_neg (P : (squareRootGerbe L').obj) (x : P.root) :
    ((squareRootGerbeMap F e).map ((gerbeNeg L').hom.app P)).root x =
      ((gerbeNeg L).hom.app ((squareRootGerbeMap F e).obj P)).root x :=
  rfl

/-- The map of gerbes given by the identity is the identity, by the identity of the roots. -/
theorem squareRootGerbeMap_id (L : StackLine X) :
    ∃ i : (squareRootGerbeMap (BasedFunctor.id X.toBasedCategory) (.ofId L)).toFunctor ≅
        𝟭 (squareRootGerbe L).obj,
      ∀ (P : (squareRootGerbe L).obj) (x : P.root), (i.hom.app P).root x = x :=
  exists_squareRootGerbeMap_id_iso L

/-- The map of gerbes given by a composite is the composite, by the identity of the roots. -/
theorem squareRootGerbeMap_comp (G : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory) {L'' : StackLine Z}
    (e' : StackLine.Iso L'' (L'.pullback G)) :
    ∃ i : (squareRootGerbeMap G e').toFunctor ⋙ (squareRootGerbeMap F e).toFunctor ≅
        (squareRootGerbeMap (G.comp F) (e.comp F G e')).toFunctor,
      ∀ (P : (squareRootGerbe L'').obj) (x : P.root), (i.hom.app P).root x = x :=
  exists_squareRootGerbeMap_comp_iso F G e e'

section Powers

/-- The square of the line of weight one is its inverse image along the squaring of units. -/
def weightSquare : ((weightLine k 1).tensor (weightLine k 1)).Iso
    ((weightLine k 1).pullback (powerMap 2)) where
  app a := (TensorProduct.lid ((unitPrestack k).p.obj a) ((unitPrestack k).p.obj a)).trans
    (transportSelf ((weightLine k 1).module a)).symm
  naturality {a b} φ z := by
    let A := (unitPrestack k).p.obj a
    let B := (unitPrestack k).p.obj b
    let f : A ⊗[A] A →+ B := (TensorProduct.lid B B).toLinearMap.toAddMonoidHom.comp
      (((weightLine k 1).tensor (weightLine k 1)).map φ)
    let g : A ⊗[A] A →+ B := (((weightLine k 1).pullback (powerMap 2)).map φ).comp
      (TensorProduct.lid A A).toLinearMap.toAddMonoidHom
    change f z = g z
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero f).trans (map_zero g).symm
    | tmul x y =>
      let x' : A := x
      let y' : A := y
      change (((unitOf φ ^ (1 : ℤ) : Bˣ) : B) * ((unitPrestack k).p.map φ).hom x') *
          (((unitOf φ ^ (1 : ℤ) : Bˣ) : B) * ((unitPrestack k).p.map φ).hom y') =
        (((unitOf φ ^ (2 : ℤ)) ^ (1 : ℤ) : Bˣ) : B) * ((unitPrestack k).p.map φ).hom (x' * y')
      rw [zpow_one, zpow_one, zpow_two, Units.val_mul, map_mul]
      ring
    | add u v hu hv =>
      exact (map_add f u v).trans ((congrArg₂ (· + ·) hu hv).trans (map_add g u v).symm)

/-- Along the squaring of units the automorphism `t` of the root of weight one goes to one over
`t ^ 2`, which still acts on the root by `t`. -/
theorem squareRootGerbeMap_powerMap {a : (unitPrestack k).obj}
    (t : ((unitPrestack k).p.obj a)ˣ) (x : (unitPrestack k).p.obj a) :
    ((squareRootGerbeMap (powerMap 2) weightSquare).map
        ((squareRootSection (weightLine k 1)).map (scaling t))).point = scaling (t ^ 2) ∧
      ((squareRootGerbeMap (powerMap 2) weightSquare).map
        ((squareRootSection (weightLine k 1)).map (scaling t))).root x = t.val * x :=
  ⟨ActedFunctor.QuotientPoint.Hom.ext rfl (zpow_ofNat t 2), by
    change ((t ^ (1 : ℤ) : ((unitPrestack k).p.obj a)ˣ) : (unitPrestack k).p.obj a) *
      (𝟙 ((unitPrestack k).p.obj a) : _ ⟶ _).hom x = t.val * x
    rw [zpow_one]
    rfl⟩

end Powers

variable (M : StackLine X)

/-- A product of roots squares to the product of the squares. -/
theorem squareRootGerbeTensor_square (P : (rootPairs L M).obj)
    (a a' : (rootPairs.fstRoot P).root) (c c' : (rootPairs.sndRoot P).root) :
    ((squareRootGerbeTensor L M).obj P).square
        (a ⊗ₜ (show transportModule (rootPairs.base_eq P) (rootPairs.sndRoot P).root from c))
        (a' ⊗ₜ (show transportModule (rootPairs.base_eq P) (rootPairs.sndRoot P).root from c')) =
      (rootPairs.fstRoot P).square a a' ⊗ₜ[X.p.obj (rootPairs.fstRoot P).point]
        M.map (rootPairs.pointIso P).inv ((rootPairs.sndRoot P).square c c') :=
  rfl

/-- A negation of one factor negates the product, one of both factors fixes it. -/
theorem squareRootGerbeTensor_neg {P : (rootPairs L M).obj} (m : P ⟶ P)
    (h₁ : ∀ a, (rootPairs.homFst m).root a = -a) (h₂ : ∀ c, (rootPairs.homSnd m).root c = c)
    (z : (rootPairs.fstRoot P).root ⊗[X.p.obj (rootPairs.fstRoot P).point]
      transportModule (rootPairs.base_eq P) (rootPairs.sndRoot P).root) :
    rootPairs.productRoot m z = -z :=
  DFunLike.congr_fun (rootPairs.productRoot_eq_neg m fun a c => by
    change (rootPairs.homFst m).root a ⊗ₜ[X.p.obj (rootPairs.fstRoot P).point]
        (show transportModule (rootPairs.base_eq P) (rootPairs.sndRoot P).root from
          (rootPairs.homSnd m).root c) = _
    rw [h₁]
    exact (congrArg (fun t : transportModule (rootPairs.base_eq P) (rootPairs.sndRoot P).root =>
      (-a) ⊗ₜ[X.p.obj (rootPairs.fstRoot P).point] t) (h₂ c)).trans (TensorProduct.neg_tmul _ _)) z

/-- Negating the first root negates the product. -/
theorem squareRootGerbeTensor_negFst (P : (rootPairs L M).obj) :
    (squareRootGerbeTensor L M).map (rootPairs.negFst P) =
      (gerbeNeg (L.tensor M)).hom.app ((squareRootGerbeTensor L M).obj P) :=
  LanglandsStatement.squareRootGerbeTensor_negFst P

/-- Negating the second root negates the product. -/
theorem squareRootGerbeTensor_negSnd (P : (rootPairs L M).obj) :
    (squareRootGerbeTensor L M).map (rootPairs.negSnd P) =
      (gerbeNeg (L.tensor M)).hom.app ((squareRootGerbeTensor L M).obj P) :=
  LanglandsStatement.squareRootGerbeTensor_negSnd P

/-- Negating both roots fixes the product. -/
theorem squareRootGerbeTensor_negFst_negSnd (P : (rootPairs L M).obj) :
    (squareRootGerbeTensor L M).map (rootPairs.negFst P ≫ rootPairs.negSnd P) =
      𝟙 ((squareRootGerbeTensor L M).obj P) :=
  LanglandsStatement.squareRootGerbeTensor_negFst_negSnd P

section Values

/-- The root of the trivial line over the rationals with pairing `3 * x * y`. -/
def tripleRoot : SquareRootPoint pointLine where
  point := ratPoint
  root := ModuleCat.of ratAlg ratAlg
  invertible := inferInstanceAs (Module.Invertible ratAlg ratAlg)
  square := (3 : ratAlg) • LinearMap.mul ratAlg ratAlg
  square_surjective y := ⟨((3 : ℚ)⁻¹ : ℚ) ⊗ₜ y, by
    change (3 : ℚ) * ((3 : ℚ)⁻¹ * (show ℚ from y)) = (show ℚ from y)
    exact mul_inv_cancel_left₀ (by norm_num) _⟩

/-- The negation of the trivial line, to its inverse image along the identity. -/
def negIso : pointLine.Iso
    (pointLine.pullback (BasedFunctor.id (ClassicalPrestack.base ℚ).toBasedCategory)) where
  app a :=
    let A := (ClassicalPrestack.base ℚ).p.obj a
    { toFun := fun x => (-(show A from x) :)
      invFun := fun x => (-(show A from x) :)
      map_add' := fun x y => neg_add (show A from x) (show A from y)
      map_smul' := fun r x => (mul_neg (show A from r) (show A from x)).symm
      left_inv := fun x => neg_neg (show A from x)
      right_inv := fun x => neg_neg (show A from x) }
  naturality {a _} φ x := (map_neg ((ClassicalPrestack.base ℚ).p.map φ).hom
    (show (ClassicalPrestack.base ℚ).p.obj a from x)).symm

/-- A map of gerbes composes the pairing with the isomorphism: negation sends `1 * 1` to `-1`. -/
theorem squareRootGerbeMap_negIso :
    (show ℚ from
      ((squareRootGerbeMap (BasedFunctor.id (ClassicalPrestack.base ℚ).toBasedCategory)
      negIso).obj unitRoot).square (show ℚ from 1) (show ℚ from 1)) = -1 := by
  change -((1 : ℚ) * 1) = -1
  norm_num

/-- The pair of the roots with pairings `x * y` and `3 * x * y`. -/
def unitTriple : (rootPairs pointLine pointLine).obj where
  fst := unitRoot
  snd := tripleRoot
  iso := Iso.refl ratPoint
  isHomLift := IsHomLift.map (𝟭 (CommAlgCat.{0} ℚ)) (𝟙 ratPoint)

/-- The product of roots multiplies the pairings: the value at `1 ⊗ 1` is `3`. -/
theorem squareRootGerbeTensor_unitTriple :
    TensorProduct.lid ratAlg ratAlg
      (((squareRootGerbeTensor pointLine pointLine).obj unitTriple).square
        ((1 : ℚ) ⊗ₜ (1 : ℚ)) ((1 : ℚ) ⊗ₜ (1 : ℚ))) = (3 : ℚ) := by
  change ((1 : ℚ) * 1) * ((3 : ℚ) * (1 * 1)) = 3
  norm_num

/-- A map of gerbes over the identity of the rational point follows each pairing by the
isomorphism. -/
theorem squareRootGerbeMap_pairing :
    ∀ (L L' : StackLine (ClassicalPrestack.base ℚ))
      (e : L'.Iso (L.pullback (BasedFunctor.id (ClassicalPrestack.base ℚ).toBasedCategory)))
      (P : SquareRootPoint L') (x y : P.root),
      ((squareRootGerbeMap (BasedFunctor.id (ClassicalPrestack.base ℚ).toBasedCategory) e).obj
        P).square x y = e.app P.point (P.square x y) :=
  fun _ _ _ _ _ _ => rfl

/-- Over the rationals the product of roots of trivial lines multiplies the pairings. -/
theorem squareRootGerbeTensor_mul :
    ∀ (P : (rootPairs (StackLine.trivial (ClassicalPrestack.base ℚ))
        (StackLine.trivial (ClassicalPrestack.base ℚ))).obj)
      (a a' : (rootPairs.fstRoot P).root) (c c' : (rootPairs.sndRoot P).root),
      let A := (ClassicalPrestack.base ℚ).p.obj (rootPairs.fstRoot P).point
      TensorProduct.lid A A (show A ⊗[A] A from
        ((squareRootGerbeTensor _ _).obj P).square
          (a ⊗ₜ (show transportModule (rootPairs.base_eq P) (rootPairs.sndRoot P).root from c))
          (a' ⊗ₜ (show transportModule (rootPairs.base_eq P) (rootPairs.sndRoot P).root from c'))) =
        (show A from (rootPairs.fstRoot P).square a a') *
          (show A from (StackLine.trivial (ClassicalPrestack.base ℚ)).map
            (rootPairs.pointIso P).inv ((rootPairs.sndRoot P).square c c')) :=
  fun _ _ _ _ _ => TensorProduct.lid_tmul _ _

end Values

end LanglandsStatement.StackLineOperationsSanity

end
