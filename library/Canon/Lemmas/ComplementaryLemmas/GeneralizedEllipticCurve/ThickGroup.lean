import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.ThickAction

/-!
# The multiplicative group in the thick line

The multiplicative group is the part of the projective line with two thickened points where the
coordinate is invertible, and the action on the thick line extends its group law.

## Main definitions

* `ComplementaryLemmas.ThickLine.point`: the points of the first chart, by their coordinate.
* `ComplementaryLemmas.ThickLine.group`: the inclusion of the multiplicative group.

## Main results

* `ComplementaryLemmas.ThickLine.lift_point_smul`: the action on points.
* `ComplementaryLemmas.ThickLine.group_smul`: the action extends the multiplication.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open LaurentPolynomial (T)
open WebsterWilliamson
open scoped LaurentPolynomial MonObj TensorProduct

noncomputable section

namespace ComplementaryLemmas.ThickLine

variable {K : Type u} [CommRing K] {R S U : Type u} [CommRing R] [Algebra K R] [CommRing S]
  [Algebra K S] [CommRing U] [Algebra K U]

/-- The evaluation of functions at the point with coordinate `a` of the reduced line. -/
def evalAt (φ : S →ₐ[K] R) (a : R) : ThickOrigin S →ₐ[K] R :=
  ThickOrigin.lift φ a 0 (mul_zero _) (zero_pow two_ne_zero)

/-- The value of the coordinate. -/
theorem evalAt_coord (φ : S →ₐ[K] R) (a : R) : evalAt φ a (ThickOrigin.coord S) = a :=
  ThickOrigin.lift_coord _ _ _ _ _

/-- The value of the nilpotent function. -/
theorem evalAt_eps (φ : S →ₐ[K] R) (a : R) : evalAt φ a (ThickOrigin.eps S) = 0 :=
  ThickOrigin.lift_eps _ _ _ _ _

/-- Evaluation after scaling. -/
theorem evalAt_comp_chartScale (φ : U →ₐ[K] S) (w : Sˣ) (ψ : S →ₐ[K] R) (a : R) :
    (evalAt ψ a).comp (chartScale φ w) = evalAt (ψ.comp φ) (ψ w * a) :=
  ThickOrigin.algHom_ext (AlgHom.ext fun r => by simp [evalAt, chartScale])
    (by simp [evalAt, chartScale]) (by simp [evalAt, chartScale])

/-- Evaluation and change of scalars. -/
theorem comp_evalAt (φ : U →ₐ[K] S) (a : S) (ψ : S →ₐ[K] R) :
    ψ.comp (evalAt φ a) = evalAt (ψ.comp φ) (ψ a) :=
  ThickOrigin.algHom_ext (AlgHom.ext fun r => by simp [evalAt]) (by simp [evalAt])
    (by simp [evalAt])

/-- The point of the chart `i` with coordinate `a`. -/
def pointMap (i : Fin 2) (φ : S →ₐ[K] R) (a : R) : Spec (.of R) ⟶ scheme K S :=
  Spec.map (CommRingCat.ofHom (evalAt φ a).toRingHom) ≫ incl K S i

/-- The point lies over the map of scalars. -/
theorem pointMap_toBase (i : Fin 2) (φ : S →ₐ[K] R) (a : R) :
    pointMap i φ a ≫ toBase K S = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  rw [pointMap, Category.assoc, incl_toBase, specMap_comp]
  refine congrArg (fun f : S →ₐ[K] R => Spec.map (CommRingCat.ofHom f.toRingHom))
    (AlgHom.ext fun r => ?_)
  simp [evalAt]

/-- The image of a point under scaling. -/
theorem pointMap_scale (i : Fin 2) (φ : U →ₐ[K] S) (w : Sˣ) (ψ : S →ₐ[K] R) (a : R) :
    pointMap i ψ a ≫ scale φ w =
      pointMap i (ψ.comp φ) (ψ (w ^ (![1, -1] i : ℤ) : Sˣ) * a) := by
  rw [pointMap, Category.assoc, incl_scale, specMap_comp_assoc, evalAt_comp_chartScale, pointMap]

/-- The restriction of a point along a change of scalars. -/
theorem specMap_pointMap (i : Fin 2) (φ : U →ₐ[K] S) (a : S) (ψ : S →ₐ[K] R) :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ pointMap i φ a = pointMap i (ψ.comp φ) (ψ a) := by
  rw [pointMap, specMap_comp_assoc, comp_evalAt, pointMap]

variable (K) in
/-- The point of the chart `i` with coordinate `a`. -/
def point (i : Fin 2) (a : R) : (Spec (.of R)).asOver (Spec (.of K)) ⟶ curve K :=
  Over.homMk (pointMap i (Algebra.ofId K R) a) (pointMap_toBase _ _ _)

variable (K) in
/-- The same point, as a section of the thick line over `R`. -/
def pointSection (i : Fin 2) (a : R) : (Spec (.of R)).asOver (Spec (.of K)) ⟶ family K R :=
  Over.homMk (pointMap i (AlgHom.id K R) a) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((pointMap_toBase _ _ _).trans (Spec.map_id _))).trans
      (Category.id_comp _)))

/-- It is a section. -/
theorem pointSection_familyBase (i : Fin 2) (a : R) : pointSection K i a ≫ familyBase K R = 𝟙 _ :=
  Over.OverMorphism.ext ((pointMap_toBase _ _ _).trans (Spec.map_id _))

/-- The image of the section under scaling. -/
theorem pointSection_act (i : Fin 2) (a : R) (w : Rˣ) :
    pointSection K i a ≫ act w = point K i ((w ^ (![1, -1] i : ℤ) : Rˣ) * a) :=
  Over.OverMorphism.ext ((pointMap_scale _ _ _ _ _).trans (by
    rw [Subsingleton.elim ((AlgHom.id K R).comp _) (Algebra.ofId K R)]
    rfl))

/-- The action on the points of a chart. -/
theorem lift_point_smul
    (g : (Spec (.of R)).asOver (Spec (.of K)) ⟶ torus K) (i : Fin 2)
    (a : R) : lift g (point K i a) ≫ smul K =
      point K i ((unitAt g ^ (![1, -1] i : ℤ) : Rˣ) * a) := by
  have h := congrArg (pointSection K i a ≫ ·) (lift_smul g 1)
  rw [mul_one] at h
  refine Eq.trans ?_ (h.trans (pointSection_act i a _))
  rw [comp_lift_assoc, pointSection_act, ← Category.assoc, pointSection_familyBase,
    Category.id_comp, one_zpow, Units.val_one, one_mul]

variable (K) in
/-- The inclusion of the multiplicative group. -/
def group : torus K ⟶ curve K := point K 0 (T 1)

variable (K) in
/-- The inclusion of the multiplicative group in both charts. -/
theorem group_eq (i : Fin 2) : group K = point K i (T (![1, -1] i) : K[T;T⁻¹]) := by
  have h (i : Fin 2) : (point K i (T (![1, -1] i) : K[T;T⁻¹])).left =
      (thickLine K K).incl i ≫ (thickLine K K).chart i := rfl
  exact Over.OverMorphism.ext ((h 0).trans (((thickLine K K).incl_chart 0 i).trans (h i).symm))

/-- The value of a point of the group at a power of the coordinate. -/
theorem homAt_T
    (g : (Spec (.of R)).asOver (Spec (.of K)) ⟶ torus K) (n : ℤ) :
    homAt g (T n) = (unitAt g ^ n : Rˣ) := by
  rw [unitAt, ← map_zpow, Units.coe_map, val_laurentUnit_zpow]
  rfl

/-- A point of the group, as a point of a chart. -/
theorem comp_group
    (g : (Spec (.of R)).asOver (Spec (.of K)) ⟶ torus K) (i : Fin 2) :
    g ≫ group K = point K i ((unitAt g ^ (![1, -1] i : ℤ) : Rˣ) : R) := by
  rw [group_eq K i, ← homAt_T]
  refine Over.OverMorphism.ext ((congrArg (· ≫ pointMap i (Algebra.ofId K K[T;T⁻¹]) _)
    (specMap_homAt g).symm).trans ((specMap_pointMap _ _ _ _).trans ?_))
  rw [Subsingleton.elim ((homAt g).comp _) (Algebra.ofId K R)]
  rfl

/-- The action on the points of the group. -/
theorem lift_comp_group_smul
    (g h : (Spec (.of R)).asOver (Spec (.of K)) ⟶ torus K) :
    lift g (h ≫ group K) ≫ smul K = (g * h) ≫ group K := by
  rw [comp_group h 0, lift_point_smul, comp_group _ 0, unitAt_mul, mul_zpow, Units.val_mul]

variable (K) in
/-- The action extends the multiplication of the group. -/
theorem group_smul : torus K ◁ group K ≫
    ModObj.smul (M := torus K) (X := curve K) = μ ≫ group K := by
  have h : pairs K = lift (pairs K ≫ fst _ _) (pairs K ≫ snd _ _) := (lift_comp_fst_snd _).symm
  change _ ≫ smul K = _
  refine (cancel_epi (pairs K)).1 ?_
  rw [h, lift_whiskerLeft_assoc, lift_comp_group_smul, Hom.mul_def, Category.assoc]

end ComplementaryLemmas.ThickLine
