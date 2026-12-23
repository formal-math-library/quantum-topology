/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DerivedGeometry.DG.HomBaseChange

/-!
# Maps of the second factor of a tensor product

A map `f : F → G` of degree `n` between semifree modules over a commutative dg algebra induces the
map `x ⊗ y ↦ (-1)^(n |x|) x ⊗ f y` from `N ⊗ F` to `N ⊗ G`, which commutes with the maps of the
first factor up to the Koszul sign.

## Main definitions

* `DerivedGeometry.DGModule.tensorSecond N n f`: the map `1 ⊗ f`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} (N : DGModule R.obj)
  {N' : DGModule R.obj} {F G : SemifreeModule R.obj}

open Twist

/-- The map `1 ⊗ f` for a map `f` of degree `n`, `x ⊗ y ↦ (-1)^(n |x|) x ⊗ f y`. -/
noncomputable def tensorSecond (n : ℤ)
    (f : (F.basis →₀ R.obj.carrier) →+ (G.basis →₀ R.obj.carrier)) :
    (F.basis →₀ N.carrier) →+ (G.basis →₀ N.carrier) :=
  N.tensorLift F fun i m => AddMonoidHom.mk'
    (fun c => ((n * m).negOnePow : ℤ) • N.rightMulVec m c.1 (f (Finsupp.single i 1)))
    fun a b => by rw [AddSubgroup.coe_add, rightMulVec_add, smul_add]

variable {N} {n : ℤ} {f : (F.basis →₀ R.obj.carrier) →+ (G.basis →₀ R.obj.carrier)}

/-- The map `1 ⊗ f` on the products `x ⊗ y`. -/
theorem tensorSecond_rightMulVec (hf : f ∈ gradedHom F.toDGModule G.toDGModule n) {m : ℤ}
    {c : N.carrier} (hc : c ∈ N.deg m) (y : F.basis →₀ R.obj.carrier) :
    N.tensorSecond n f (N.rightMulVec m c y) =
      ((n * m).negOnePow : ℤ) • N.rightMulVec m c (f y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz, smul_add]
  | single i r =>
    induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add r s hr hs => simp only [Finsupp.single_add, map_add, hr, hs, smul_add]
    | @homogeneous e r =>
      have hr : f (Finsupp.single i (r : R.obj.carrier)) =
          twistPow R.obj n (r : R.obj.carrier) • f (Finsupp.single i 1) :=
        (congrArg f (show Finsupp.single i (r : R.obj.carrier) =
          (r : R.obj.carrier) • Finsupp.single i 1 by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one])).trans
          (map_smul_twist (M := F.toDGModule) (N := G.toDGModule) hf _ _)
      rw [rightMulVec_single, hr]
      refine (tensorLift_single _ i (N.smul_mem (twistPow_mem m r.2) hc)).trans ?_
      ext j
      change ((n * (e + m)).negOnePow : ℤ) • (twistPow R.obj (e + m) (f (Finsupp.single i 1) j) •
          twistPow R.obj m (r : R.obj.carrier) • c) = ((n * m).negOnePow : ℤ) •
          (twistPow R.obj m (twistPow R.obj n (r : R.obj.carrier) * f (Finsupp.single i 1) j) • c)
      rw [smul_smul, ← twistPow_twistPow, ← mul_eq_twistPow_mul (twistPow_mem m r.2),
        twistPow_apply n r.2, twistPow_mul, map_zsmul, smul_mul_assoc, smul_assoc, smul_smul,
        ← Units.val_mul, ← Int.negOnePow_add, show n * m + n * e = n * (e + m) by ring]

theorem tensorSecond_single (i : F.basis) {m : ℤ} {c : N.carrier} (hc : c ∈ N.deg m) :
    N.tensorSecond n f (Finsupp.single i c) =
      ((n * m).negOnePow : ℤ) • N.rightMulVec m c (f (Finsupp.single i 1)) :=
  tensorLift_single _ i hc

theorem tensorSecond_zero : N.tensorSecond (F := F) (G := G) n 0 = 0 := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using tensor_induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single i m c hc => rw [tensorSecond_single i hc]; simp

theorem smul_rightMulVec {e : ℤ} {a : R.obj.carrier} (ha : a ∈ R.obj.deg e) (m : ℤ)
    (c : N.carrier) {ι : Type u} (y : ι →₀ R.obj.carrier) :
    N.rightMulVec (e + m) (a • c) y = a • N.rightMulVec m c y :=
  Finsupp.ext fun j => by
    rw [Finsupp.smul_apply, rightMulVec_apply, rightMulVec_apply, smul_smul, smul_smul,
      mul_eq_twistPow_mul ha, twistPow_twistPow]

theorem tensorSecond_mem (hf : f ∈ gradedHom F.toDGModule G.toDGModule n) :
    N.tensorSecond n f ∈ gradedHom (N.tensorSemifree F) (N.tensorSemifree G) n := by
  refine ⟨fun {p} (x : F.basis →₀ N.carrier) hx => ?_,
    fun {e a} ha (x : F.basis →₀ N.carrier) => ?_⟩
  · change N.tensorSecond n f x ∈ N.tensorDegree G (p + n)
    rw [← x.sum_single, Finsupp.sum, map_sum]
    refine sum_mem fun i _ => ?_
    rw [tensorSecond_single i (hx i)]
    refine zsmul_mem (show N.rightMulVec _ _ _ ∈ N.tensorDegree G (p + n) from fun j => ?_) _
    have h : f (Finsupp.single i 1) j ∈ R.obj.deg (F.degree i + n - G.degree j) :=
      hf.1 (F.gen i).mem j
    rw [rightMulVec_apply, show p + n - G.degree j =
      F.degree i + n - G.degree j + (p - F.degree i) by ring]
    exact N.smul_mem (twistPow_mem _ h) (hx i)
  · change N.tensorSecond n f (a • x) = ((n * e).negOnePow : ℤ) • (a • N.tensorSecond n f x)
    induction x using tensor_induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | single i m c hc =>
      rw [Finsupp.smul_single, tensorSecond_single i (N.smul_mem ha hc), tensorSecond_single i hc,
        smul_rightMulVec ha, smul_comm a, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        mul_add]

/-- The differential of the map `1 ⊗ f`. -/
theorem homD_tensorSecond (hf : f ∈ gradedHom F.toDGModule G.toDGModule n) :
    homD (N.tensorSemifree F) (N.tensorSemifree G) n (N.tensorSecond n f) =
      N.tensorSecond (n - 1) (homD F.toDGModule G.toDGModule n f) := by
  let D : (F.basis →₀ R.obj.carrier) →+ (F.basis →₀ R.obj.carrier) :=
    SemifreeModule.extendD R.obj F.differential
  let D' : (G.basis →₀ R.obj.carrier) →+ (G.basis →₀ R.obj.carrier) :=
    SemifreeModule.extendD R.obj G.differential
  let L : (F.basis →₀ N.carrier) →+ (G.basis →₀ N.carrier) :=
    homD (N.tensorSemifree F) (N.tensorSemifree G) n (N.tensorSecond n f)
  suffices H : ∀ x, L x = N.tensorSecond (n - 1) (homD F.toDGModule G.toDGModule n f) x from
    AddMonoidHom.ext H
  intro x
  induction x using tensor_induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single i m c hc =>
    let y : F.basis →₀ R.obj.carrier := Finsupp.single i 1
    have hi : (Finsupp.single i c : F.basis →₀ N.carrier) = N.rightMulVec m c y := by
      rw [rightMulVec_single, twistPow_apply m (SetLike.one_mem_graded R.obj.deg), mul_zero,
        Int.negOnePow_zero, Units.val_one, one_smul, one_smul]
    have h1 : L (Finsupp.single i c) = ((n * m).negOnePow : ℤ) • (N.rightMulVec (m - 1) (N.d c)
          (f y) + (m.negOnePow : ℤ) • N.rightMulVec m c (D' (f y))) - (n.negOnePow : ℤ) •
        (((n * (m - 1)).negOnePow : ℤ) • N.rightMulVec (m - 1) (N.d c) (f y) +
          (m.negOnePow : ℤ) • ((n * m).negOnePow : ℤ) • N.rightMulVec m c (f (D y))) := by
      change N.tensorDiff G (N.tensorSecond n f (Finsupp.single i c)) -
        (n.negOnePow : ℤ) • N.tensorSecond n f (N.tensorDiff F (Finsupp.single i c)) = _
      rw [hi, tensorSecond_rightMulVec hf hc, map_zsmul, tensorDiff_rightMulVec _ _ hc,
        tensorDiff_rightMulVec _ _ hc, map_add, map_zsmul, tensorSecond_rightMulVec hf hc,
        tensorSecond_rightMulVec hf (N.d_mem hc)]
    have h2 : N.tensorSecond (n - 1) (homD F.toDGModule G.toDGModule n f) (Finsupp.single i c) =
        (((n - 1) * m).negOnePow : ℤ) • (N.rightMulVec m c (D' (f y)) -
          (n.negOnePow : ℤ) • N.rightMulVec m c (f (D y))) := by
      rw [← map_zsmul, ← map_sub]
      exact tensorSecond_single i hc
    have hn : (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [h1, h2, mul_sub, sub_mul, mul_one, one_mul, Int.negOnePow_sub, Int.negOnePow_sub,
      Units.val_mul, Units.val_mul]
    match_scalars
    · linear_combination (-((n * m).negOnePow : ℤ)) * hn
    · ring
    · ring

theorem tensorSecond_mem_homCycles (hf : f ∈ homCycles F.toDGModule G.toDGModule n) :
    N.tensorSecond n f ∈ homCycles (N.tensorSemifree F) (N.tensorSemifree G) n :=
  ⟨tensorSecond_mem hf.1, (homD_tensorSecond hf.1).trans
    ((congrArg (N.tensorSecond (n - 1))
      (show homD F.toDGModule G.toDGModule n f = 0 from hf.2)).trans tensorSecond_zero)⟩

/-- A map of the first factor on the products `x ⊗ y`. -/
theorem mapRange_rightMulVec {l : ℤ} {g : N.carrier →+ N'.carrier} (hg : g ∈ gradedHom N N' l)
    (m : ℤ) (c : N.carrier) {ι : Type u} (y : ι →₀ R.obj.carrier) :
    Finsupp.mapRange.addMonoidHom g (N.rightMulVec m c y) = N'.rightMulVec (m + l) (g c) y :=
  Finsupp.ext fun j => by
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, rightMulVec_apply,
      rightMulVec_apply, map_smul_twist hg, twistPow_twistPow, add_comm]

/-- The maps of the two factors commute up to the Koszul sign. -/
theorem tensorMap_comp_tensorSecond {l : ℤ} {g : N.carrier →+ N'.carrier}
    (hg : g ∈ gradedHom N N' l) :
    (tensorMap G g).comp (N.tensorSecond n f) =
      ((n * l).negOnePow : ℤ) • (N'.tensorSecond n f).comp (tensorMap F g) := by
  let T : (F.basis →₀ N.carrier) →+ (G.basis →₀ N'.carrier) :=
    (Finsupp.mapRange.addMonoidHom g).comp (N.tensorSecond n f)
  let T' : (F.basis →₀ N.carrier) →+ (G.basis →₀ N'.carrier) :=
    ((n * l).negOnePow : ℤ) • (N'.tensorSecond n f).comp (Finsupp.mapRange.addMonoidHom g)
  suffices H : ∀ x, T x = T' x from AddMonoidHom.ext H
  intro x
  induction x using tensor_induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single i m c hc =>
    change Finsupp.mapRange.addMonoidHom g (N.tensorSecond n f (Finsupp.single i c)) =
      ((n * l).negOnePow : ℤ) •
        N'.tensorSecond n f (Finsupp.mapRange.addMonoidHom g (Finsupp.single i c))
    rw [tensorSecond_single i hc, map_zsmul, mapRange_rightMulVec hg,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, tensorSecond_single i (hg.1 hc),
      smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
      show (n * l + n * (m + l)).negOnePow = (n * m).negOnePow by
        rw [Int.negOnePow_eq_iff]; exact ⟨n * l, by ring⟩]

end DerivedGeometry.DGModule
