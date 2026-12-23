import Canon.AlgebraicTopology.TQFT.FiniteGauge.SecondLoopBraided
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Data.ZMod.Basic

noncomputable section

open CategoryTheory MonoidalCategory DayFunctor
open scoped ExternalProduct

namespace GroupoidRing.SecondLoopBraided.Sanity

/-- The sign `±1` of an element of `ℤ/2`, written multiplicatively. -/
def sign (g : Multiplicative (ZMod 2)) : ℤ := if g = 1 then 1 else -1

/-- The sign is multiplicative. -/
theorem sign_mul (g h : Multiplicative (ZMod 2)) : sign (g * h) = sign g * sign h := by
  revert g h; decide

/-- The sign of the unit is `1`. -/
theorem sign_one : sign 1 = 1 := if_pos rfl

variable {B : Type} [CommGroup B] (d : BraidedPostnikovData B (Multiplicative (ZMod 2)))

/-- The trivial representation of `π₃` in every degree. -/
def trivRep : d.Obj ⥤ ModuleCat.{0} ℚ where
  obj _ := ModuleCat.of ℚ ℚ
  map _ := 𝟙 _

/-- The sign representation of `π₃ = ℤ/2` in every degree. -/
def signRep : d.Obj ⥤ ModuleCat.{0} ℚ where
  obj _ := ModuleCat.of ℚ ℚ
  map f := ModuleCat.ofHom (sign f.val • LinearMap.id (R := ℚ) (M := ℚ))
  map_id _ := by
    ext
    change sign (1 : Multiplicative (ZMod 2)) • (1 : ℚ) = 1
    rw [sign_one, one_smul]
  map_comp f g := by
    ext
    change sign (f.val * g.val) • (1 : ℚ) = sign g.val • sign f.val • (1 : ℚ)
    rw [sign_mul, smul_smul, mul_comm]

/-- The generator of `π₃ = ℤ/2` as an automorphism of an object of `d.Obj`. -/
def gen (a : d.Obj) : a ⟶ a := ⟨rfl, Multiplicative.ofAdd 1⟩

/-- The Day convolution unit of the trivial and the sign representations vanishes: the
generator of `π₃` acts on `x ⊠ y` by `1` through `x` and by `-1` through `y`, and the two actions
agree on `x ⊗ y`, so the tensor product over `ℚ[π₃]` of the two fibres is zero. -/
theorem eta_eq_zero (a b : d.Obj) :
    (η (DayFunctor.mk (trivRep d)) (DayFunctor.mk (signRep d))).app (a, b) = 0 := by
  have n1 := (η (DayFunctor.mk (trivRep d)) (DayFunctor.mk (signRep d))).naturality
    ((𝟙 a, gen d b) : (a, b) ⟶ (a, b))
  have n2 := (η (DayFunctor.mk (trivRep d)) (DayFunctor.mk (signRep d))).naturality
    ((gen d a, 𝟙 b) : (a, b) ⟶ (a, b))
  have e : (tensor d.Obj).map ((𝟙 a, gen d b) : (a, b) ⟶ (a, b)) =
      (tensor d.Obj).map ((gen d a, 𝟙 b) : (a, b) ⟶ (a, b)) :=
    BraidedPostnikovData.Hom.ext (mul_comm _ _)
  rw [Functor.comp_map, e, ← Functor.comp_map, ← n2] at n1
  have h : ∀ (m : (trivRep d).obj a) (n : (signRep d).obj b),
      ((η (DayFunctor.mk (trivRep d)) (DayFunctor.mk (signRep d))).app (a, b)).hom
        (m ⊗ₜ n) = 0 := by
    intro m n
    have := congrArg (fun f => f.hom (m ⊗ₜ n)) n1
    dsimp only at this
    change ((η (DayFunctor.mk (trivRep d)) (DayFunctor.mk (signRep d))).app (a, b)).hom
        (m ⊗ₜ (sign (Multiplicative.ofAdd 1) • n)) =
      ((η (DayFunctor.mk (trivRep d)) (DayFunctor.mk (signRep d))).app (a, b)).hom
        (m ⊗ₜ (sign 1 • n)) at this
    rw [sign_one, one_smul, show sign (Multiplicative.ofAdd (1 : ZMod 2)) = -1 from rfl,
      neg_one_smul, TensorProduct.tmul_neg, map_neg] at this
    generalize ((η (DayFunctor.mk (trivRep d)) (DayFunctor.mk (signRep d))).app (a, b)).hom
      (m ⊗ₜ n) = v at this ⊢
    have hv : (2 : ℚ) • v = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← this]
      exact neg_add_cancel v
    calc v = ((2 : ℚ)⁻¹ * 2) • v := by rw [inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = 0 := by rw [mul_smul, hv, smul_zero]
  exact ModuleCat.hom_ext (TensorProduct.ext' h)

/-- The tensor product of `vectBraidedTensorCat` is the fibrewise tensor product over `K[π₃]`
(the point-wise tensor structure of `Vect(π₃^)`), not over `K`: for `π₂ = 1`, `π₃ = ℤ/2` and
`K = ℚ`, there are objects `x` (the trivial representation) and `y` (the sign representation),
each with at least two endomorphisms, whose tensor product `x ⊗ y` has exactly one endomorphism
(it is zero: `ℚ₊ ⊗_{ℚ[ℤ/2]} ℚ₋ = 0`). In the braided categorical group `d.Obj` every object has
`|π₃| = 2` endomorphisms. -/
theorem vectBraidedTensorCat_tensor_kills :
    ∀ d : BraidedPostnikovData Unit (Multiplicative (ZMod 2)),
      ∃ x y : (BraidedPostnikovData.vectBraidedTensorCat ℚ d).carrier,
      ¬ Subsingleton (x ⟶ x) ∧ ¬ Subsingleton (y ⟶ y) ∧ Subsingleton (x ⊗ y ⟶ x ⊗ y) := by
  intro d
  refine ⟨DayFunctor.mk (trivRep d), DayFunctor.mk (signRep d), fun hs => ?_, fun hs => ?_,
    ⟨fun f g => DayFunctor.tensor_hom_ext fun a b => ?_⟩⟩
  · have := congrArg (fun f : DayFunctor.mk (trivRep d) ⟶ DayFunctor.mk (trivRep d) =>
      (f.natTrans.app ⟨()⟩).hom (1 : ℚ)) (hs.elim (𝟙 _) ⟨0⟩)
    change (1 : ℚ) = 0 at this
    exact one_ne_zero this
  · have := congrArg (fun f : DayFunctor.mk (signRep d) ⟶ DayFunctor.mk (signRep d) =>
      (f.natTrans.app ⟨()⟩).hom (1 : ℚ)) (hs.elim (𝟙 _) ⟨0⟩)
    change (1 : ℚ) = 0 at this
    exact one_ne_zero this
  · rw [eta_eq_zero, Limits.zero_comp, Limits.zero_comp]

/-- The carrier of `vectBraidedTensorCat` is Mathlib's category of Day functors from `d.Obj` to
`K`-modules. -/
theorem vectBraidedTensorCat_carrier_eq {B C : Type} [CommGroup B] [CommGroup C]
    (d : BraidedPostnikovData B C) :
    (BraidedPostnikovData.vectBraidedTensorCat ℚ d).carrier = (d.Obj ⊛⥤ ModuleCat.{0} ℚ) :=
  rfl

end GroupoidRing.SecondLoopBraided.Sanity
