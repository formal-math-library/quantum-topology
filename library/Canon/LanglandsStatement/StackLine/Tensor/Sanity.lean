import Canon.LanglandsStatement.RootSection
import Canon.LanglandsStatement.StackLine.Tensor
import Canon.Lemmas.LanglandsStatement.StackLine.Affine
import Canon.Lemmas.SatakeTheory.WeightLines
import Mathlib.Tactic.Linarith

/-!
# Tests of inverse image and tensor product of lines

Inverse images are compatible with composition, trivial lines and tensor products; between affine
schemes the inverse image is the base change of the module. On the classifying prestack of units the
`m`-th power map takes the line of weight `n` to that of weight `m * n`, and weights add under
tensor products. On the gerbe of square roots of a line `L` the roots form a tautological line: its
square is the inverse image of `L`, and along the lift given by a square root `M` it becomes `M`.
-/

noncomputable section

namespace LanglandsStatement.StackLineTensorSanity

universe u

open CategoryTheory TensorProduct DerivedGeometry SatakeTheory
open StackLine (affine affineMap affineLine nonempty_pullback_affineLine_iso)

variable {k : Type u} [CommRing k] {X Y Z : ClassicalPrestack k}

/-- The inverse image has, along a morphism of points, the map of the line along its image. -/
theorem pullback_map (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (L : StackLine X) {a b : Y.obj}
    (φ : a ⟶ b) (x : L.module (F.obj a)) :
    (L.pullback F).map φ x = L.map (F.map φ) x :=
  rfl

/-- The module over the same algebra is the module. -/
def transportSelf {R : CommAlgCat.{u} k} (M : ModuleCat.{u} R) :
    transportModule (rfl : R = R) M ≃ₗ[R] M where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by
    change (eqToHom (rfl : R = R)).hom r • (show M from x) = r • (show M from x)
    simp

/-- The inverse image along the identity is the line. -/
theorem pullback_id (L : StackLine X) :
    Nonempty ((L.pullback (BasedFunctor.id X.toBasedCategory)).Iso L) :=
  ⟨{ app := fun a => transportSelf (L.module a)
     naturality := fun _ _ => rfl }⟩

/-- The inverse image along a composite is the inverse image of the inverse image. -/
theorem pullback_comp (G : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (L : StackLine X) :
    Nonempty ((L.pullback (G.comp F)).Iso ((L.pullback F).pullback G)) :=
  ⟨{ app := fun a =>
      { toFun := fun x => x
        invFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => by
          change (eqToHom ((G.comp F).w_obj a).symm).hom r • (show L.module _ from x) =
            (eqToHom (F.w_obj (G.obj a)).symm).hom ((eqToHom (G.w_obj a).symm).hom r) •
              (show L.module (F.obj (G.obj a)) from x)
          rw [← AlgHom.comp_apply, ← CommAlgCat.hom_comp, eqToHom_trans]
          rfl }
     naturality := fun _ _ => rfl }⟩

section Affine

variable {A B : CommAlgCat.{u} k}

/-- A line on the affine scheme of an algebra is that of its module of sections. -/
theorem exists_affineLine_iso (L : StackLine (affine A)) :
    ∃ (M : ModuleCat.{u} A) (_ : Module.Invertible A M), Nonempty ((affineLine M).Iso L) :=
  ⟨L.value (𝟙 A), inferInstance, L.nonempty_affineLine_iso⟩

/-- Along a morphism of affine schemes the inverse image of the line of a module is the line of its
base change. -/
theorem pullback_affineLine (f : A ⟶ B) (M : ModuleCat.{u} A) [Module.Invertible A M] :
    Nonempty (((affineLine M).pullback (affineMap f)).Iso
      (affineLine ((ModuleCat.extendScalars f.hom.toRingHom).obj M))) :=
  nonempty_pullback_affineLine_iso f M

end Affine

/-- The inverse image of the trivial line is trivial. -/
theorem pullback_trivial (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) :
    Nonempty (((StackLine.trivial X).pullback F).Iso (StackLine.trivial Y)) :=
  ⟨{ app := fun a =>
      { toFun := fun x => (eqToHom (F.w_obj a)).hom (show X.p.obj (F.obj a) from x)
        invFun := fun y => (eqToHom (F.w_obj a).symm).hom (show Y.p.obj a from y)
        map_add' := fun x y => map_add (eqToHom (F.w_obj a)).hom
          (show X.p.obj (F.obj a) from x) (show X.p.obj (F.obj a) from y)
        map_smul' := fun r x => by
          let x' : X.p.obj (F.obj a) := x
          change (eqToHom (F.w_obj a)).hom ((eqToHom (F.w_obj a).symm).hom r * x') =
            r * (eqToHom (F.w_obj a)).hom x'
          rw [map_mul, ← AlgHom.comp_apply, ← CommAlgCat.hom_comp, eqToHom_trans]
          rfl
        left_inv := fun x => by
          let x' : X.p.obj (F.obj a) := x
          change (eqToHom (F.w_obj a).symm).hom ((eqToHom (F.w_obj a)).hom x') = x'
          rw [← AlgHom.comp_apply, ← CommAlgCat.hom_comp, eqToHom_trans]
          rfl
        right_inv := fun y => by
          let y' : Y.p.obj a := y
          change (eqToHom (F.w_obj a)).hom ((eqToHom (F.w_obj a).symm).hom y') = y'
          rw [← AlgHom.comp_apply, ← CommAlgCat.hom_comp, eqToHom_trans]
          rfl }
     naturality := fun {a b} φ x => by
      let x' : X.p.obj (F.obj a) := x
      change (eqToHom (F.w_obj b)).hom ((X.p.map (F.map φ)).hom x') =
        (Y.p.map φ).hom ((eqToHom (F.w_obj a)).hom x')
      rw [map_eq_conj F φ]
      simp only [← AlgHom.comp_apply, ← CommAlgCat.hom_comp]
      simp }⟩

/-- Over an equal algebra the tensor product is the tensor product of the modules. -/
def transportTensor {R S : CommAlgCat.{u} k} (h : R = S) (M N : ModuleCat.{u} S) :
    transportModule h (ModuleCat.of S (M ⊗[S] N)) ≃ₗ[R]
      transportModule h M ⊗[R] transportModule h N := by
  subst h
  exact (transportSelf (ModuleCat.of R (M ⊗[R] N))).trans
    (TensorProduct.congr (transportSelf M).symm (transportSelf N).symm)

theorem transportTensor_tmul {R S : CommAlgCat.{u} k} (h : R = S) (M N : ModuleCat.{u} S)
    (x : M) (y : N) :
    transportTensor h M N (x ⊗ₜ[S] y) =
      (show transportModule h M from x) ⊗ₜ[R] (show transportModule h N from y) := by
  subst h
  rfl

/-- The inverse image of a tensor product is the tensor product of the inverse images. -/
theorem pullback_tensor (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (L M : StackLine X) :
    Nonempty (((L.tensor M).pullback F).Iso ((L.pullback F).tensor (M.pullback F))) :=
  ⟨{ app := fun a => transportTensor (F.w_obj a).symm (L.module (F.obj a)) (M.module (F.obj a))
     naturality := fun {a b} φ z => by
      let f : L.module (F.obj a) ⊗[X.p.obj (F.obj a)] M.module (F.obj a) →+
          ((L.pullback F).tensor (M.pullback F)).module b :=
        (transportTensor (F.w_obj b).symm (L.module (F.obj b))
          (M.module (F.obj b))).toLinearMap.toAddMonoidHom.comp ((L.tensor M).map (F.map φ))
      let g : L.module (F.obj a) ⊗[X.p.obj (F.obj a)] M.module (F.obj a) →+
          ((L.pullback F).tensor (M.pullback F)).module b :=
        (((L.pullback F).tensor (M.pullback F)).map φ).comp
          (transportTensor (F.w_obj a).symm (L.module (F.obj a))
            (M.module (F.obj a))).toLinearMap.toAddMonoidHom
      change f z = g z
      induction z using TensorProduct.induction_on with
      | zero => exact (map_zero f).trans (map_zero g).symm
      | tmul x y =>
        refine (transportTensor_tmul (F.w_obj b).symm _ _ (L.map (F.map φ) x)
          (M.map (F.map φ) y)).trans ?_
        exact (congrArg (((L.pullback F).tensor (M.pullback F)).map φ)
          (transportTensor_tmul (F.w_obj a).symm _ _ x y)).symm
      | add u v hu hv =>
        exact (map_add f u v).trans ((congrArg₂ (· + ·) hu hv).trans (map_add g u v).symm) }⟩

/-- A tensor product of lines maps a product of sections to the product of the images. -/
theorem tensor_map (L M : StackLine X) {a b : X.obj} (φ : a ⟶ b) (x : L.module a)
    (y : M.module a) : (L.tensor M).map φ (x ⊗ₜ y) = L.map φ x ⊗ₜ M.map φ y :=
  rfl

/-- The trivial line is a unit for the tensor product. -/
theorem tensor_trivial (L : StackLine X) :
    Nonempty (((StackLine.trivial X).tensor L).Iso L) :=
  ⟨{ app := fun a => TensorProduct.lid (X.p.obj a) (L.module a)
     naturality := fun {a b} φ z => by
      let T : X.p.obj a ⊗[X.p.obj a] L.module a := z
      change TensorProduct.lid (X.p.obj b) (L.module b)
          (semilinearTensor (σ := (X.p.map φ).hom.toRingHom)
            (X.p.map φ).hom.toRingHom.toAddMonoidHom (fun r x => map_mul (X.p.map φ).hom r x)
            (L.map φ) (L.map_smul φ) T) =
        L.map φ (TensorProduct.lid (X.p.obj a) (L.module a) T)
      induction T using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul r x =>
        simp only [semilinearTensor_tmul, TensorProduct.lid_tmul]
        exact (L.map_smul φ r x).symm
      | add u v hu hv => simp only [map_add, hu, hv] }⟩

section Weights

/-- The `m`-th power of units takes the line of weight `n` to the line of weight `m * n`. -/
theorem pullback_weightLine (m n : ℤ) :
    Nonempty (((weightLine k n).pullback (powerMap m)).Iso (weightLine k (m * n))) :=
  ⟨{ app := fun a => transportSelf ((weightLine k n).module a)
     naturality := fun {a b} φ x => by
      let x' : (unitPrestack k).p.obj a := x
      change (((unitOf φ ^ m) ^ n : ((unitPrestack k).p.obj b)ˣ) : (unitPrestack k).p.obj b) *
          ((unitPrestack k).p.map φ).hom x' =
        ((unitOf φ ^ (m * n) : ((unitPrestack k).p.obj b)ˣ) : (unitPrestack k).p.obj b) *
          ((unitPrestack k).p.map φ).hom x'
      rw [zpow_mul] }⟩

/-- Weights add under tensor products. -/
theorem tensor_weightLine (m n : ℤ) :
    Nonempty (((weightLine k m).tensor (weightLine k n)).Iso (weightLine k (m + n))) :=
  ⟨{ app := fun a => TensorProduct.lid ((unitPrestack k).p.obj a) ((unitPrestack k).p.obj a)
     naturality := fun {a b} φ z => by
      let A := (unitPrestack k).p.obj a
      let B := (unitPrestack k).p.obj b
      let f : A ⊗[A] A →+ B := (TensorProduct.lid B B).toLinearMap.toAddMonoidHom.comp
        (((weightLine k m).tensor (weightLine k n)).map φ)
      let g : A ⊗[A] A →+ B := ((weightLine k (m + n)).map φ).comp
        (TensorProduct.lid A A).toLinearMap.toAddMonoidHom
      change f z = g z
      induction z using TensorProduct.induction_on with
      | zero => exact (map_zero f).trans (map_zero g).symm
      | tmul x y =>
        let x' : A := x
        let y' : A := y
        change (((unitOf φ ^ m : Bˣ) : B) * ((unitPrestack k).p.map φ).hom x') *
            (((unitOf φ ^ n : Bˣ) : B) * ((unitPrestack k).p.map φ).hom y') =
          ((unitOf φ ^ (m + n) : Bˣ) : B) * ((unitPrestack k).p.map φ).hom (x' * y')
        rw [zpow_add, Units.val_mul, map_mul]
        ring
      | add u v hu hv =>
        exact (map_add f u v).trans ((congrArg₂ (· + ·) hu hv).trans (map_add g u v).symm) }⟩

end Weights

/-- The tautological line on the gerbe of square roots of a line: the root at each point. -/
def rootLine (L : StackLine X) : StackLine (squareRootGerbe L) where
  module P := SquareRootPoint.root P
  invertible P := SquareRootPoint.invertible P
  map m := SquareRootPoint.Hom.root m
  map_smul m := SquareRootPoint.Hom.root_smul m
  span_range_map m := SquareRootPoint.Hom.span_range_root m
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The square of the tautological line is the inverse image of the line, by the pairing of each
root. -/
theorem rootLine_tensor_self (L : StackLine X) :
    Nonempty (((rootLine L).tensor (rootLine L)).Iso (L.pullback (squareRootGerbeProj L))) :=
  ⟨{ app := fun P =>
      haveI : Module.Invertible _ (SquareRootPoint.root P) := SquareRootPoint.invertible P
      let A := X.p.obj (SquareRootPoint.point P)
      let e : SquareRootPoint.root P ⊗[A] SquareRootPoint.root P ≃ₗ[A]
          L.module (SquareRootPoint.point P) :=
        .ofBijective (TensorProduct.lift (SquareRootPoint.square P))
          (Module.Invertible.bijective_of_surjective (SquareRootPoint.square_surjective P))
      (show SquareRootPoint.root P ⊗[A] SquareRootPoint.root P ≃ₗ[A]
        transportModule (rfl : A = A) (L.module (SquareRootPoint.point P)) from
          e.trans (transportSelf _).symm)
     naturality := fun {P Q} m z => by
      let M := SquareRootPoint.root P ⊗[X.p.obj (SquareRootPoint.point P)] SquareRootPoint.root P
      let f : M →+ L.module (SquareRootPoint.point Q) :=
        (TensorProduct.lift (SquareRootPoint.square Q)).toAddMonoidHom.comp
          (((rootLine L).tensor (rootLine L)).map m)
      let g : M →+ L.module (SquareRootPoint.point Q) :=
        (L.map (SquareRootPoint.Hom.point m)).comp
          (TensorProduct.lift (SquareRootPoint.square P)).toAddMonoidHom
      change f z = g z
      induction z using TensorProduct.induction_on with
      | zero => exact (map_zero f).trans (map_zero g).symm
      | tmul x y => exact (SquareRootPoint.Hom.map_square m x y).symm
      | add u v hu hv =>
        exact (map_add f u v).trans ((congrArg₂ (· + ·) hu hv).trans (map_add g u v).symm) }⟩

/-- Along the lift to the gerbe given by a square root of `F^* L` the tautological line becomes that
root. -/
theorem pullback_rootLine {L : StackLine X} {M : StackLine Y}
    (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (e : StackLine.Iso (M.tensor M) (L.pullback F)) :
    Nonempty (((rootLine L).pullback (rootSection F e)).Iso M) :=
  ⟨{ app := fun a =>
      { toFun := fun x => x
        invFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => by
          change (eqToHom (F.w_obj a)).hom ((eqToHom (F.w_obj a).symm).hom r) •
            (show M.module a from x) = r • (show M.module a from x)
          rw [← AlgHom.comp_apply, ← CommAlgCat.hom_comp, eqToHom_trans]
          rfl }
     naturality := fun _ _ => rfl }⟩

section Values

/-- The point of the base over the rational numbers. -/
abbrev ratPoint : (ClassicalPrestack.base ℚ).obj := CommAlgCat.of ℚ ℚ

/-- The algebra of rational numbers, as the algebra of that point. -/
abbrev ratAlg : CommAlgCat.{0} ℚ := (ClassicalPrestack.base ℚ).p.obj ratPoint

/-- The trivial line on the point. -/
abbrev pointLine : StackLine (ClassicalPrestack.base ℚ) :=
  StackLine.trivial (ClassicalPrestack.base ℚ)

/-- The root of the trivial line over the rationals with pairing `x * y`. -/
def unitRoot : SquareRootPoint pointLine where
  point := ratPoint
  root := ModuleCat.of ratAlg ratAlg
  invertible := inferInstanceAs (Module.Invertible ratAlg ratAlg)
  square := LinearMap.mul ratAlg ratAlg
  square_surjective y := ⟨(1 : ratAlg) ⊗ₜ y, one_mul (M := ratAlg) y⟩

/-- The tautological line is not trivial, though its square is: `-1` negates it. -/
theorem rootLine_ne_trivial :
    IsEmpty ((rootLine pointLine).Iso (StackLine.trivial (squareRootGerbe pointLine))) := by
  refine ⟨fun e => ?_⟩
  let P : (squareRootGerbe pointLine).obj := unitRoot
  let x : (rootLine pointLine).module P := (1 : ℚ)
  have h := e.naturality ((gerbeNeg pointLine).hom.app P) x
  change e.app P (-x) = (𝟙 ratAlg : ratAlg ⟶ ratAlg).hom (e.app P x) at h
  rw [map_neg] at h
  have key : ∀ q : ℚ, -q = q → q = 0 := fun q hq => by linarith
  have h0 : e.app P x = 0 := key _ h
  have hx : x = 0 := (e.app P).map_eq_zero_iff.1 h0
  exact one_ne_zero (show (1 : ℚ) = 0 from hx)

end Values

end LanglandsStatement.StackLineTensorSanity

end
