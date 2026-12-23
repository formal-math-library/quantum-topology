import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Canon.DerivedGeometry.DG.SemifreeModule

/-!
# The quotient of a dg algebra by a dg ideal

A two-sided ideal of a dg algebra that is homogeneous and closed under the differential gives a
quotient dg algebra, graded by the images of the pieces.

## Main definitions

* `DerivedGeometry.DGQuotient.IsDGIdeal A I`: `I` is homogeneous and closed under the differential;
* `DerivedGeometry.DGQuotient.quotient`: the quotient dg algebra, and the map to it.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry.DGQuotient

variable {k : Type v} [CommRing k] (A : DGAlgCat.{u} k) (I : TwoSidedIdeal A.carrier)

/-- A two-sided ideal of a dg algebra is a *dg ideal* if it contains the homogeneous components
and the differentials of its elements.

See more: standard textbooks -/
structure IsDGIdeal : Prop where
  /-- The homogeneous components of a member are members. -/
  component_mem : ∀ {x : A.carrier}, x ∈ I → ∀ n, (decompose A.deg x n : A.carrier) ∈ I
  /-- The differential of a member is a member. -/
  d_mem : ∀ {x : A.carrier}, x ∈ I → A.d x ∈ I

/-- The class map. -/
abbrev mk : A.carrier →ₐ[k] I.ringCon.Quotient :=
  RingCon.mkₐ k I.ringCon

variable {A I}

lemma mk_surjective : Function.Surjective (mk A I) :=
  fun q => Quotient.inductionOn' q fun x => ⟨x, rfl⟩

lemma mk_eq_zero {x : A.carrier} : mk A I x = 0 ↔ x ∈ I := by
  rw [← map_zero (mk A I)]
  exact (RingCon.eq _).trans ((TwoSidedIdeal.rel_iff _ _ _).trans (by rw [sub_zero]))

variable (A I) in
/-- The pieces of the quotient. -/
def deg (n : ℤ) : Submodule k I.ringCon.Quotient :=
  (A.deg n).map (mk A I).toLinearMap

lemma mk_mem_deg {n : ℤ} {x : A.carrier} (hx : x ∈ A.deg n) : mk A I x ∈ deg A I n :=
  Submodule.mem_map_of_mem hx

/-- The sum of the classes of the components, as a map out of the algebra. -/
noncomputable def splitMap : A.carrier →+ ⨁ n, deg A I n :=
  (DirectSum.map fun n => AddMonoidHom.mk'
    (fun x : A.deg n => (⟨mk A I x, mk_mem_deg x.2⟩ : deg A I n))
    fun _ _ => Subtype.ext (map_add _ _ _)).comp (decomposeAddEquiv A.deg).toAddMonoidHom

lemma splitMap_apply_coe (x : A.carrier) (n : ℤ) :
    ((splitMap (I := I) x) n : I.ringCon.Quotient) = mk A I (decompose A.deg x n) :=
  rfl

lemma splitMap_homogeneous {n : ℤ} {x : A.carrier} (hx : x ∈ A.deg n) :
    splitMap (I := I) x = DirectSum.of (fun n => deg A I n) n ⟨mk A I x, mk_mem_deg hx⟩ := by
  simp [splitMap, decompose_of_mem A.deg hx]

lemma splitMap_eq_zero (h : IsDGIdeal A I) {x : A.carrier} (hx : x ∈ I) :
    splitMap (I := I) x = 0 :=
  DFinsupp.ext fun n => Subtype.ext ((splitMap_apply_coe x n).trans
    (mk_eq_zero.2 (h.component_mem hx n)))

lemma splitMap_congr (h : IsDGIdeal A I) {x y : A.carrier} (hxy : I.ringCon x y) :
    splitMap (I := I) x = splitMap y := by
  have e : x = x - y + y := (sub_add_cancel x y).symm
  rw [e, map_add, splitMap_eq_zero h ((TwoSidedIdeal.rel_iff _ _ _).1 hxy), zero_add]

variable (h : IsDGIdeal A I)

/-- The decomposition of the quotient. -/
noncomputable def split : I.ringCon.Quotient → ⨁ n, deg A I n :=
  fun q => Quotient.liftOn' q (splitMap (I := I)) fun _ _ hxy => splitMap_congr h hxy

lemma split_mk (x : A.carrier) : split h (mk A I x) = splitMap x :=
  rfl

/-- The grading of the quotient. -/
@[reducible] noncomputable def gradedAlgebra : GradedAlgebra (deg A I) where
  one_mem := by
    simpa using mk_mem_deg (I := I) (SetLike.one_mem_graded A.deg)
  mul_mem := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact (map_mul (mk A I) x y) ▸ mk_mem_deg (SetLike.mul_mem_graded hx hy)
  decompose' := split h
  left_inv q := by
    obtain ⟨x, rfl⟩ := mk_surjective q
    rw [split_mk]
    induction x using DirectSum.Decomposition.inductionOn A.deg with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | @homogeneous n x => rw [splitMap_homogeneous x.2, DirectSum.coeAddMonoidHom_of]
  right_inv z := by
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero, ← map_zero (mk A I), split_mk, map_zero]
    | add z w hz hw =>
      obtain ⟨x, hx⟩ := mk_surjective (DirectSum.coeAddMonoidHom (deg A I) z)
      obtain ⟨y, hy⟩ := mk_surjective (DirectSum.coeAddMonoidHom (deg A I) w)
      rw [map_add, ← hx, ← hy, ← map_add, split_mk, map_add, ← split_mk h, ← split_mk h, hx, hy,
        hz, hw]
    | of n q =>
      obtain ⟨_, x, hx, rfl⟩ := q
      rw [DirectSum.coeAddMonoidHom_of]
      exact (split_mk h x).trans (splitMap_homogeneous hx)

/-- The differential of the quotient. -/
noncomputable def diff : I.ringCon.Quotient →ₗ[k] I.ringCon.Quotient where
  toFun q := Quotient.liftOn' q (fun x => mk A I (A.d x)) fun x y hxy => by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact mk_eq_zero.2 (h.d_mem ((TwoSidedIdeal.rel_iff _ _ _).1 hxy))
  map_add' p q := by
    obtain ⟨x, rfl⟩ := mk_surjective p
    obtain ⟨y, rfl⟩ := mk_surjective q
    change mk A I (A.d (x + y)) = mk A I (A.d x) + mk A I (A.d y)
    rw [map_add, map_add]
  map_smul' c q := by
    obtain ⟨x, rfl⟩ := mk_surjective q
    change mk A I (A.d (c • x)) = c • mk A I (A.d x)
    rw [map_smul, map_smul]

lemma diff_mk (x : A.carrier) : diff h (mk A I x) = mk A I (A.d x) :=
  rfl

/-- The quotient of a dg algebra by a dg ideal. -/
noncomputable def quotient : DGAlgCat.{u} k where
  carrier := I.ringCon.Quotient
  deg := deg A I
  gradedAlgebra := gradedAlgebra h
  d := diff h
  d_mem := by
    rintro n _ ⟨x, hx, rfl⟩
    exact mk_mem_deg (A.d_mem hx)
  d_d q := by
    obtain ⟨x, rfl⟩ := mk_surjective q
    rw [diff_mk, diff_mk, A.d_d, map_zero]
  d_mul := by
    rintro m _ q ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := mk_surjective q
    change diff h (mk A I x * mk A I y) =
      diff h (mk A I x) * mk A I y + (m.negOnePow : ℤ) • (mk A I x * diff h (mk A I y))
    rw [← map_mul, diff_mk, diff_mk, diff_mk, A.d_mul y hx, map_add, map_zsmul, map_mul, map_mul]

/-- The map to the quotient. -/
noncomputable def quotientMap : A ⟶ quotient h where
  toAlgHom := mk A I
  map_mem hx := mk_mem_deg hx
  map_d _ := rfl

/-- The quotient of a commutative dg algebra is commutative. -/
lemma isGradedCommutative_quotient (hA : A.IsGradedCommutative) :
    (quotient h).IsGradedCommutative := by
  rintro m n _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  change mk A I x * mk A I y = _ • (mk A I y * mk A I x)
  rw [← map_mul, ← map_mul, hA hx hy, map_zsmul]
  rfl

end DerivedGeometry.DGQuotient
