/-
Opposite root subgroups generate their coroot as in `SL₂`.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootReflection
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Decomposition
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.RootCurve

/-!
# The relation between opposite root subgroups

For a root decomposition the curves `s ↦ exp (s e_α)` are root homomorphisms, the point
`w = exp e_α · exp (-e_{-α}) · exp e_α` induces the reflection of `α` on the torus, and
`w(z) · w(1)⁻¹` is the value of the coroot at `z`.

## Main results

* `HopfAlgebra.RootDecomposition.isRootHom_rootCurve`: the root homomorphisms.
* `HopfAlgebra.RootDecomposition.reflection_torusPoint`: the action of `w` on the torus.
* `HopfAlgebra.RootDecomposition.rootCurve_relation`: the relation.
-/

noncomputable section

open Coalgebra WithConv RootPairing
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra

/-- The value of a cocharacter point. -/
theorem cocharacterPoint_apply {X : Type*} [AddCommGroup X] (c : X →ₗ[ℤ] ℤ) {R : Type*}
    [CommRing R] (x : Rˣ) (y : X) : cocharacterPoint c x (ofAdd y) = ((x ^ c y : Rˣ) : R) :=
  rfl

/-- The image of a cocharacter point. -/
theorem comp_cocharacterPoint {k : Type*} [CommRing k] {X : Type*} [AddCommGroup X]
    (c : X →ₗ[ℤ] ℤ) {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (x : Rˣ) :
    (φ : R →* S).comp (cocharacterPoint c x) = cocharacterPoint c (Units.map (φ : R →* S) x) := by
  ext y
  simp [cocharacterPoint, ← map_zpow]

namespace RootDecomposition

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*}
  [AddCommGroup Y] {R : RootDatum ι X Y} (F : RootDecomposition φ R)

/-- The curve `s ↦ exp (s e_α)` of a root. -/
def rootCurve (i : ι) : H →ₐ[k] Polynomial k :=
  expCurve (F.rootVec i) fun f ↦
    exists_iterate_invariantDerivation_eq_zero two_ne_zero (F.lie_corootMap_self i) f

variable [IsAlgClosed k] [Algebra.FiniteType k H] [Module.Free ℤ X]

/-- The curves of the roots are root homomorphisms. -/
theorem isRootHom_rootCurve [Module.Finite ℤ X] (i : ι) :
    IsRootHom (φ : H →ₐ[k] AddMonoidAlgebra k X) (R.root i) (F.rootCurve i) :=
  isRootHom_expCurve _ _ (F.rootVec_ne_zero i) fun l ↦ F.lie_torus l i

/-- The product `exp e_α · exp (-e_{-α}) · exp e_α` moves the torus by the reflection of `α`. -/
theorem reflection_torusPoint (i : ι) (t : Multiplicative X →* k) :
    torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t *
        (rootPoint (F.rootCurve i) (1 : k) *
          rootPoint (F.rootCurve (R.reflectionPerm i i)) (-1 : k) *
          rootPoint (F.rootCurve i) (1 : k)) =
      (rootPoint (F.rootCurve i) (1 : k) *
          rootPoint (F.rootCurve (R.reflectionPerm i i)) (-1 : k) *
          rootPoint (F.rootCurve i) (1 : k)) *
        torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X)
          (t.comp (AddMonoidHom.toMultiplicative (R.reflection i).toAddMonoidHom)) := by
  obtain ⟨n, -, V, -⟩ := exists_weightRep φ
  set j := R.reflectionPerm i i
  set w := rootPoint (F.rootCurve i) (1 : k) * rootPoint (F.rootCurve j) (-1 : k) *
    rootPoint (F.rootCurve i) (1 : k)
  set W := V.mat w
  have hw : ∀ l : X →+ k, PointDerivation.adjoint w.toAlgHom (torusLie φ l) =
      torusLie φ (l.comp (R.reflection i).toAddMonoidHom) := fun l ↦ by
    have e : w.toAlgHom = reflectionPoint (F.rootVec i) (F.rootVec j)
        (fun f ↦ exists_iterate_invariantDerivation_eq_zero two_ne_zero (F.lie_corootMap_self i) f)
        (fun f ↦ exists_iterate_invariantDerivation_eq_zero two_ne_zero
          (F.lie_corootMap_self j) f) := by
      simp only [w, mul_assoc]
      rfl
    have hl : l.comp (R.reflection i).toAddMonoidHom = l - l (R.root i) • corootMap k R i := by
      ext x
      simp [reflection_apply, corootMap_apply, map_zsmul, mul_comm]
    rw [e, adjoint_reflectionPoint _ _ (F.lie_neg i) (F.lie_corootMap_self i)
        (by rw [F.lie_corootMap_neg, neg_smul]) (F.lie_torus l i)
        (by rw [F.lie_torus, root_reflectionPerm, reflection_apply_self, map_neg, neg_smul]), hl,
      ← torusLieHom_apply, ← torusLieHom_apply, ← torusLieHom_apply, map_sub, map_smul]
  have hW : ∀ p q, W p q = 0 ∨ V.χ q = R.reflection i (V.χ p) := by
    intro p q
    by_contra! h
    obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) h.2
    have e := congrArg V.formMat (congrArg (· * w.toConvForm)
      (PointDerivation.toConv_toForm_adjoint w.toAlgHom (torusLie φ l)))
    simp only [hw, mul_assoc] at e
    rw [show toConv (pointInv w.toAlgHom).toLinearMap * w.toConvForm = 1 from
      toConv_pointInv_mul_toLinearMap w.toAlgHom, mul_one,
      V.formMat_mul, V.formMat_mul, V.formMat_torusLie, V.formMat_torusLie] at e
    have e' := congrFun (congrFun e p) q
    rw [← V.mat_eq_formMat, ← Points.toConvForm, ← V.mat_eq_formMat, Matrix.diagonal_mul,
      Matrix.mul_diagonal] at e'
    have h0 : (l (V.χ q) - l (R.reflection i (V.χ p))) * W p q = 0 := by
      simp only [W, AddMonoidHom.comp_apply] at e' ⊢
      change l (R.reflection i (V.χ p)) * _ = _ at e'
      linear_combination -e'
    exact h.1 ((mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hl))
  refine V.ext_mat ?_
  rw [V.mat_mul _ w, V.mat_mul w, V.mat_torusPoint, V.mat_torusPoint]
  ext p q
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rcases hW p q with h | h
  · simp [W] at h; simp [h]
  · rw [MonoidHom.comp_apply, mul_comm]
    congr 2
    change ofAdd (V.χ p) = ofAdd (R.reflection i (V.χ q))
    rw [h, reflection_same]

/-- **The relation between opposite root subgroups**, at a point. -/
theorem rootCurve_relation_apply (i : ι) (z : kˣ) :
    (rootPoint (F.rootCurve i) (z : k) *
        rootPoint (F.rootCurve (R.reflectionPerm i i)) (-(↑z⁻¹ : k)) *
        rootPoint (F.rootCurve i) (z : k)) *
      (rootPoint (F.rootCurve i) (1 : k) *
        rootPoint (F.rootCurve (R.reflectionPerm i i)) (-1 : k) *
        rootPoint (F.rootCurve i) (1 : k))⁻¹ =
      torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (cocharacterPoint (R.coroot' i) z) := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z : k) (n := 2) two_pos
  have hy0 : y ≠ 0 := fun h ↦ z.ne_zero (by rw [← hy, h]; simp)
  set u : kˣ := Units.mk0 y hy0
  have hu : u ^ (2 : ℤ) = z := Units.ext (by simpa [u] using hy)
  set t := cocharacterPoint (R.coroot' i) u
  have hi : t (ofAdd (R.root i)) = z := by
    rw [cocharacterPoint_apply, root_coroot'_eq_pairing, pairing_same, hu]
  have hj : t (ofAdd (R.root (R.reflectionPerm i i))) = ((z⁻¹ : kˣ) : k) := by
    rw [cocharacterPoint_apply, root_reflectionPerm, reflection_apply_self, map_neg,
      root_coroot'_eq_pairing, pairing_same, zpow_neg, hu]
  set g := torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t
  have hconj : ∀ (a : ι) (s : k), g * rootPoint (F.rootCurve a) s * g⁻¹ =
      rootPoint (F.rootCurve a) (t (ofAdd (R.root a)) * s) :=
    fun a s ↦ conj_rootPoint_expCurve _ _ (fun l ↦ F.lie_torus l a) t s
  have hz : ∀ a b c : Points k H k, g * (a * b * c) * g⁻¹ =
      (g * a * g⁻¹) * (g * b * g⁻¹) * (g * c * g⁻¹) := fun a b c ↦ by group
  have hrefl := F.reflection_torusPoint i
    (t.comp (AddMonoidHom.toMultiplicative (R.reflection i).toAddMonoidHom))
  set w := rootPoint (F.rootCurve i) (1 : k) *
    rootPoint (F.rootCurve (R.reflectionPerm i i)) (-1 : k) * rootPoint (F.rootCurve i) (1 : k)
  have hwz : rootPoint (F.rootCurve i) (z : k) *
      rootPoint (F.rootCurve (R.reflectionPerm i i)) (-(↑z⁻¹ : k)) *
        rootPoint (F.rootCurve i) (z : k) = g * w * g⁻¹ := by
    rw [hz, hconj, hconj, hi, hj, mul_one, mul_neg_one]
  have hsq : (t.comp (AddMonoidHom.toMultiplicative (R.reflection i).toAddMonoidHom)).comp
      (AddMonoidHom.toMultiplicative (R.reflection i).toAddMonoidHom) = t := by
    ext x
    exact congrArg t (congrArg ofAdd (reflection_same _ i (Multiplicative.toAdd x)))
  rw [hsq] at hrefl
  have ht : cocharacterPoint (R.coroot' i) z *
      t.comp (AddMonoidHom.toMultiplicative (R.reflection i).toAddMonoidHom) = t := by
    ext x
    change ((z ^ R.coroot' i (Multiplicative.toAdd x) : kˣ) : k) *
      ((u ^ R.coroot' i (R.reflection i (Multiplicative.toAdd x)) : kˣ) : k) = ((u ^ R.coroot' i (Multiplicative.toAdd x) : kˣ) : k)
    rw [← Units.val_mul, ← hu, ← zpow_mul, ← zpow_add, reflection_apply, map_sub, map_smul,
      root_coroot'_eq_pairing, pairing_same, smul_eq_mul]
    congr 2
    ring
  rw [hwz, show g * w * g⁻¹ * w⁻¹ = g * (w * g * w⁻¹)⁻¹ by group, ← hrefl, mul_inv_cancel_right,
    mul_inv_eq_iff_eq_mul, ← torusPoint_mul, ht]

/-- **The relation between opposite root subgroups.** -/
theorem rootCurve_relation (i : ι) :
    (rootPoint (F.rootCurve i) (universalUnit k : LaurentPolynomial k) *
        rootPoint (F.rootCurve (R.reflectionPerm i i))
          (-(↑(universalUnit k)⁻¹ : LaurentPolynomial k)) *
        rootPoint (F.rootCurve i) (universalUnit k : LaurentPolynomial k)) *
      (rootPoint (F.rootCurve i) (1 : LaurentPolynomial k) *
        rootPoint (F.rootCurve (R.reflectionPerm i i)) (-1 : LaurentPolynomial k) *
        rootPoint (F.rootCurve i) (1 : LaurentPolynomial k))⁻¹ =
      torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X)
        (cocharacterPoint (R.coroot' i) (universalUnit k)) := by
  have : IsDomain (LaurentPolynomial k) := NoZeroDivisors.to_isDomain _
  have : Algebra.FiniteType k (LaurentPolynomial k) :=
    AddMonoidAlgebra.finiteType_iff_fg.2 (AddGroup.fg_iff_addMonoid_fg.1
      (Module.Finite.iff_addGroup_fg.1 inferInstance))
  refine Points.ext_of_forall_point fun χ ↦ ?_
  rw [map_mul, map_inv, map_mul, map_mul, map_mul, map_mul, pointsMap_rootPoint,
    pointsMap_rootPoint, pointsMap_rootPoint, pointsMap_rootPoint, pointsMap_torusPoint,
    comp_cocharacterPoint, map_one, map_neg, map_neg, map_one]
  have h := F.rootCurve_relation_apply i (Units.map (χ : LaurentPolynomial k →* k) (universalUnit k))
  simp only [Units.coe_map, Units.coe_map_inv, MonoidHom.coe_coe] at h
  exact h

end RootDecomposition

end HopfAlgebra
