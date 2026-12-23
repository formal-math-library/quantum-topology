import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld
import Canon.Lemmas.AffineGrassmannian.MultiplicativeGroup

/-!
# Loops of the multiplicative group

The order and the leading coefficient of a loop of `𝔾_m`, and the degree of a point of its affine
Grassmannian: `Gr(k) = ℤ`.
-/

universe u

noncomputable section

open HopfAlgebra AlgebraicGeometry
open scoped LaurentPolynomial AlgebraicGeometry.BeilinsonDrinfeld

namespace ComplementaryLemmas.Metaplectic

variable {k : Type u} [Field k]

/-- The order of a loop of `𝔾_m`, a Laurent series that is not zero. -/
def order : LoopGroup k k[T;T⁻¹] k →* Multiplicative ℤ where
  toFun g := .ofAdd (gmPointValue k _ g : LaurentSeries k).order
  map_one' := by rw [map_one, Units.val_one, HahnSeries.order_one]; rfl
  map_mul' a b := by rw [map_mul, LaurentSeries.order_units_mul]; rfl

/-- The leading coefficient of a loop of `𝔾_m`. -/
def lead : LoopGroup k k[T;T⁻¹] k →* kˣ where
  toFun g := Units.mk0 (gmPointValue k _ g : LaurentSeries k).leadingCoeff
    (HahnSeries.leadingCoeff_ne_zero.2 (Units.ne_zero _))
  map_one' := Units.ext (by
    rw [Units.val_mk0, map_one, Units.val_one, HahnSeries.leadingCoeff_one, Units.val_one])
  map_mul' a b := Units.ext (by
    rw [Units.val_mk0, map_mul, Units.val_mul, HahnSeries.leadingCoeff_mul, Units.val_mul,
      Units.val_mk0, Units.val_mk0])

/-- Arcs have order `0`. -/
lemma order_toLoopGroup (a : ArcGroup k k[T;T⁻¹] k) :
    order (ArcGroup.toLoopGroup k k[T;T⁻¹] k a) = 1 :=
  congrArg Multiplicative.ofAdd ((mem_range_pointsMap_iff_order_eq_zero k
    (LaurentSeries.ofPowerSeriesAlgHom k k) (fun _ => rfl) _).1 ⟨a, rfl⟩)

/-- The degree of a point of the affine Grassmannian of `𝔾_m`: the order of a loop in the coset. -/
def degree : AffineGrassmannian k k[T;T⁻¹] k → ℤ :=
  Quotient.lift (fun g => (order g).toAdd) fun a b h => by
    obtain ⟨c, hc⟩ := QuotientGroup.leftRel_apply.1 h
    have h := congrArg order hc
    rw [order_toLoopGroup, map_mul, map_inv, eq_comm, inv_mul_eq_one] at h
    exact congrArg Multiplicative.toAdd h

/-- The degree of the base point is `0`. -/
@[simp]
lemma degree_one : degree (QuotientGroup.mk 1 : AffineGrassmannian k k[T;T⁻¹] k) = 0 :=
  congrArg Multiplicative.toAdd (map_one order)

/-- A loop of order `n` shifts the degree by `n`. -/
lemma degree_smul (g : LoopGroup k k[T;T⁻¹] k) (y : AffineGrassmannian k k[T;T⁻¹] k) :
    degree (g • y) = (order g).toAdd + degree y :=
  QuotientGroup.induction_on y fun a => congrArg Multiplicative.toAdd (map_mul order g a)

/-- The points of the affine Grassmannian of `𝔾_m` are the integers. -/
lemma degree_bijective : Function.Bijective (degree (k := k)) := by
  have h := bijective_mk_gmPointOfUnit_singleUnit k (LaurentSeries.ofPowerSeriesAlgHom k k)
    fun _ => rfl
  refine ((Function.Bijective.of_comp_iff _ h).1 ?_)
  convert Function.bijective_id using 1
  funext n
  exact (congrArg (fun u : (LaurentSeries k)ˣ => (u : LaurentSeries k).order)
    (gmPointValue_gmPointOfUnit k _ (LaurentSeries.singleUnit k n))).trans
      (LaurentSeries.order_singleUnit k n)

end ComplementaryLemmas.Metaplectic
