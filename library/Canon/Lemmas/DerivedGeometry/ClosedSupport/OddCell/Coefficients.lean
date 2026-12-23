import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Split
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Coefficients of combinations over an odd cell

Over `A = R[e]` a combination `x` of generators with coefficients in `A` is a pair of combinations
with coefficients in `R`; multiplication and differentials of semifree modules in these pairs.

* `DerivedGeometry.twistMap`: the twist on combinations.
* `DerivedGeometry.IsOddCell.fstMap`, `DerivedGeometry.IsOddCell.sndMap`: the two parts.
* `DerivedGeometry.IsOddCell.fstMap_extendD`, `DerivedGeometry.IsOddCell.sndMap_extendD`: the
  differential of a base change in the two parts.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry

open Twist SemifreeModule

variable {k : Type v} [CommRing k] {R A : DGAlgCat.{u} k}

theorem twist_involutive (a : R.carrier) : twist R (twist R a) = a := by
  induction a using DirectSum.Decomposition.inductionOn R.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous m x =>
    rw [twist_apply x.2, map_zsmul, twist_apply x.2, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]

variable (R) in
/-- The twist on every coefficient. -/
noncomputable def twistMap (ι : Type u) : (ι →₀ R.carrier) →+ (ι →₀ R.carrier) :=
  Finsupp.mapRange.addMonoidHom (twist R)

theorem twistMap_apply {ι : Type u} (x : ι →₀ R.carrier) (i : ι) :
    twistMap R ι x i = twist R (x i) := rfl

theorem twistMap_single {ι : Type u} (i : ι) (a : R.carrier) :
    twistMap R ι (Finsupp.single i a) = Finsupp.single i (twist R a) :=
  Finsupp.mapRange_single (hf := map_zero (twist R))

theorem twistMap_smul {ι : Type u} (a : R.carrier) (x : ι →₀ R.carrier) :
    twistMap R ι (a • x) = twist R a • twistMap R ι x :=
  Finsupp.ext fun i => twist_mul a (x i)

/-- A cycle of degree zero commutes with the differential of a semifree module. -/
theorem extendD_zero_smul {ι : Type u} (δ : ι → ι →₀ R.carrier) {a : R.carrier}
    (ha : a ∈ R.deg 0) (hda : R.d a = 0) (x : ι →₀ R.carrier) :
    extendD R δ (a • x) = a • extendD R δ x := by
  rw [extendD_smul, hda, zero_smul, zero_add, twist_apply ha, Int.negOnePow_zero, Units.val_one,
    one_smul]

namespace IsOddCell

variable {φ : R ⟶ A} {f : R.carrier} {e : A.carrier} (h : IsOddCell φ f e) {ι : Type u}

/-- The parts without `e`. -/
noncomputable def fstMap : (ι →₀ A.carrier) →+ (ι →₀ R.carrier) :=
  Finsupp.mapRange.addMonoidHom h.fst

/-- The parts at `e`. -/
noncomputable def sndMap : (ι →₀ A.carrier) →+ (ι →₀ R.carrier) :=
  Finsupp.mapRange.addMonoidHom h.snd

theorem fstMap_apply (x : ι →₀ A.carrier) (i : ι) : h.fstMap x i = h.fst (x i) := rfl

theorem sndMap_apply (x : ι →₀ A.carrier) (i : ι) : h.sndMap x i = h.snd (x i) := rfl

theorem fstMap_single (i : ι) (c : A.carrier) :
    h.fstMap (Finsupp.single i c) = Finsupp.single i (h.fst c) :=
  Finsupp.mapRange_single (hf := map_zero h.fst)

theorem sndMap_single (i : ι) (c : A.carrier) :
    h.sndMap (Finsupp.single i c) = Finsupp.single i (h.snd c) :=
  Finsupp.mapRange_single (hf := map_zero h.snd)

/-- A combination is determined by its two parts. -/
theorem finsupp_ext {x y : ι →₀ A.carrier} (h₁ : h.fstMap x = h.fstMap y)
    (h₂ : h.sndMap x = h.sndMap y) : x = y :=
  Finsupp.ext fun i => h.ext (DFunLike.congr_fun h₁ i) (DFunLike.congr_fun h₂ i)

theorem fstMap_smul (c : A.carrier) (x : ι →₀ A.carrier) :
    h.fstMap (c • x) = h.fst c • h.fstMap x :=
  Finsupp.ext fun i => h.fst_mul c (x i)

theorem sndMap_smul (c : A.carrier) (x : ι →₀ A.carrier) :
    h.sndMap (c • x) = h.snd c • h.fstMap x + twist R (h.fst c) • h.sndMap x :=
  Finsupp.ext fun i => h.snd_mul c (x i)

variable (δ : ι → ι →₀ R.carrier)

theorem fstMap_mapRange (x : ι →₀ R.carrier) :
    h.fstMap (x.mapRange φ.toAlgHom (map_zero _)) = x :=
  Finsupp.ext fun i => h.fst_map (x i)

theorem sndMap_mapRange (x : ι →₀ R.carrier) :
    h.sndMap (x.mapRange φ.toAlgHom (map_zero _)) = 0 :=
  Finsupp.ext fun i => h.snd_map (x i)

/-- The differential of a base change, in the part without `e`. -/
theorem fstMap_extendD (x : ι →₀ A.carrier) :
    h.fstMap (extendD A (fun i => (δ i).mapRange φ.toAlgHom (map_zero _)) x) =
      extendD R δ (h.fstMap x) + f • h.sndMap x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]; abel
  | single i c =>
    rw [extendD_single, map_add, h.fstMap_single, h.fstMap_smul, h.fstMap_mapRange, h.fst_d,
      h.fst_twist, h.fstMap_single, h.sndMap_single, extendD_single, Finsupp.smul_single,
      smul_eq_mul, Finsupp.single_add]
    abel

/-- The differential of a base change, in the part at `e`. -/
theorem sndMap_extendD (x : ι →₀ A.carrier) :
    h.sndMap (extendD A (fun i => (δ i).mapRange φ.toAlgHom (map_zero _)) x) =
      -extendD R δ (h.sndMap x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | single i c =>
    rw [extendD_single, map_add, h.sndMap_single, h.sndMap_smul, h.fstMap_mapRange,
      h.sndMap_mapRange, smul_zero, add_zero, h.snd_d, h.snd_twist, h.sndMap_single,
      extendD_single, neg_smul, Finsupp.single_neg, neg_add]

end IsOddCell

end DerivedGeometry
