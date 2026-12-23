/-
Tests for the points of an affine group scheme: diagonalisable groups, the multiplicative group,
the trivial group, constant groups, and the group object of Mathlib.
-/
import Canon.CharacterStack.Points
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Algebra.MonoidAlgebra.Basic
import Canon.Lemmas.Hopf.FunctionGroup
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Tests for the points of an affine group scheme

* for the group algebra `k[M]` of a commutative group `M`, the Hopf algebra of the
  diagonalisable group with character group `M`, the points with values in `R` are the
  characters `M →* R`, multiplied pointwise (`Points.charEquiv`, `mul_hom_single`,
  `inv_hom_single`); for `M = ℤ` this is the multiplicative group, whose points are the units
  of `R` (`Points.unitsEquiv`), and a point need not be trivial (`exists_ne_one`);
* the trivial group `Spec k` has one point with values in every algebra
  (`subsingleton_points_self`);
* every point is the image of the universal point, the identity of `H`, under the map of
  points induced by the point itself (`eq_map_universal`), and the maps of points commute
  with inverses (`map_inv_hom`);
* for a finite group `G`, the elements of `G` are points of the constant group scheme of `G`,
  whose coordinate ring is the algebra of functions on `G`, and they multiply there as in `G`,
  in the same order (`Points.evalPoint_mul`, `Points.evalPoint_injective`); with values in a
  domain these are all the points (`Points.evalPoint_surjective`,
  `constantPointsHom_bijective`), so that the group of complex points of the constant group
  scheme of the symmetric group on three letters is this group
  (`nonempty_perm_mulEquiv_points_complex`), while an algebra with a nontrivial idempotent has
  more points (`not_surjective_constantPointsHom_prod`);
* the functor of points of the multiplicative group is the functor of units
  (`pointsMultiplicativeIso`); it sends an algebra map to the composition with it
  (`points_map_hom`); the points of the constant group scheme of the symmetric group on three
  letters do not commute (`exists_points_obj_not_commute`), and the bijection of
  `pointsCorepresentableBy` between points and algebra maps out of the coordinate ring is
  compatible with the product of a finite group (`homEquiv_evalHom_mul`);
* the functor of points is the functor represented by the group object `Spec H` of the
  opposite of the category of commutative `k`-algebras, with the group structure that Mathlib
  gives to the maps into a group object (`pointsIsoYoneda`).
-/

namespace AffineGroup.Points

open MonoidAlgebra

section Diagonalisable

variable {k : Type*} [CommRing k] {M : Type*} [CommGroup M] {R : Type*} [CommRing R]
  [Algebra k R]

/-- The product of two points of the diagonalisable group `Spec k[M]`, on a character. -/
theorem mul_hom_single (g h : Points k (MonoidAlgebra k M) R) (m : M) :
    (g * h).hom (single m 1) = g.hom (single m 1) * h.hom (single m 1) :=
  MonoidAlgebra.convMul_algHom_single_one g h m

/-- The unit point of the diagonalisable group `Spec k[M]`, on a character. -/
theorem one_hom_single (m : M) : (1 : Points k (MonoidAlgebra k M) R).hom (single m 1) = 1 := by
  rw [one_hom_apply, MonoidAlgebra.counit_single]
  simp

/-- The inverse of a point of the diagonalisable group `Spec k[M]`, on a character. -/
theorem inv_hom_single (g : Points k (MonoidAlgebra k M) R) (m : M) :
    g⁻¹.hom (single m 1) = g.hom (single m⁻¹ 1) := by
  rw [inv_hom_apply, MonoidAlgebra.antipode_single]
  simp

/-- The points of the diagonalisable group `Spec k[M]` with values in `R` are the characters
of `M` with values in `R`, multiplied pointwise. -/
noncomputable def charEquiv : Points k (MonoidAlgebra k M) R ≃* (M →* R) where
  toFun g := (MonoidAlgebra.lift k R M).symm g.hom
  invFun χ := of (MonoidAlgebra.lift k R M χ)
  left_inv g := by
    apply WithConv.ofConv_injective
    exact (MonoidAlgebra.lift k R M).apply_symm_apply g.hom
  right_inv χ := (MonoidAlgebra.lift k R M).symm_apply_apply χ
  map_mul' g h := by
    ext m
    simpa [MonoidAlgebra.lift_symm_apply] using mul_hom_single g h m

theorem charEquiv_apply (g : Points k (MonoidAlgebra k M) R) (m : M) :
    charEquiv g m = g.hom (single m 1) :=
  MonoidAlgebra.lift_symm_apply g.hom m

end Diagonalisable

section Multiplicative

variable {k : Type*} [CommRing k] {R : Type*} [CommRing R] [Algebra k R]

/-- The points of the multiplicative group `Spec k[ℤ]` with values in `R` are the units of
`R`: a point goes to its value on the character `1`. -/
noncomputable def unitsEquiv : Points k (MonoidAlgebra k (Multiplicative ℤ)) R ≃* Rˣ :=
  (charEquiv.trans MonoidHom.toHomUnitsMulEquiv).trans (zpowersMulHom Rˣ).symm

theorem unitsEquiv_apply (g : Points k (MonoidAlgebra k (Multiplicative ℤ)) R) :
    (unitsEquiv g : R) = g.hom (single (Multiplicative.ofAdd 1) 1) := by
  simp [unitsEquiv, charEquiv_apply]

/-- The multiplicative group over the rational numbers has a rational point other than the
unit: the point `2`. -/
theorem exists_ne_one : ∃ g : Points ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) ℚ, g ≠ 1 := by
  refine ⟨unitsEquiv.symm (Units.mk0 2 two_ne_zero), fun h => ?_⟩
  have h2 := congrArg unitsEquiv h
  rw [MulEquiv.apply_symm_apply, map_one] at h2
  have h3 := congrArg Units.val h2
  norm_num at h3

end Multiplicative

section General

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {R : Type*} [CommRing R] [Algebra k R] {S : Type*} [CommRing S] [Algebra k S]

/-- The trivial group `Spec k` has exactly one point with values in every algebra. -/
theorem subsingleton_points_self : Subsingleton (Points k k R) :=
  ⟨fun g h => Points.ext fun x => by
    rw [← mul_one x, ← smul_eq_mul, map_smul, map_smul, map_one, map_one]⟩

/-- Every point is the image of the universal point, the identity of `H`, under the map of
points induced by the point itself. -/
theorem eq_map_universal (g : Points k H R) : g = map g.hom (of (AlgHom.id k H)) :=
  rfl

/-- The maps of points commute with inverses: the inverse of a point, followed by an algebra
map, is the point followed by the map, composed with the antipode. -/
theorem map_inv_hom (f : R →ₐ[k] S) (g : Points k H R) (x : H) :
    (map f g)⁻¹.hom x = f (g.hom (HopfAlgebra.antipode k x)) :=
  rfl

/-- The product of a point with its inverse is the unit: on an element `x` of `H`, the counit
of `x`. -/
theorem mul_inv_hom_apply (g : Points k H R) (x : H) :
    (g * g⁻¹).hom x = algebraMap k R (Coalgebra.counit (R := k) x) := by
  rw [mul_inv_cancel, one_hom_apply]

end General

section Constant

variable {k : Type*} [CommRing k] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {R : Type*} [CommRing R] [Algebra k R]

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- The point of the constant group scheme of a finite group `G`, with coordinate ring the
functions on `G`, given by an element `a` of `G`: the evaluation of functions at `a`. -/
noncomputable def evalPoint (a : G) : Points k (G → k) R :=
  of ((Algebra.ofId k R).comp (Pi.evalAlgHom k (fun _ : G => k) a))

theorem evalPoint_hom_apply (a : G) (f : G → k) :
    (evalPoint a : Points k (G → k) R).hom f = algebraMap k R (f a) :=
  rfl

/-- The points of the constant group scheme given by the elements of `G` multiply as in
`G`, in the same order. -/
theorem evalPoint_mul (a b : G) :
    (evalPoint a * evalPoint b : Points k (G → k) R) = evalPoint (a * b) := by
  ext f
  have h : Bialgebra.comulAlgHom k (G → k) f = Hadic.FunctionMonoid.comul k G f := rfl
  rw [mul_hom, AlgHom.comp_apply, AlgHom.comp_apply, h, Hadic.FunctionMonoid.comul_apply]
  simp only [map_sum, map_smul, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, evalPoint_hom_apply, Pi.single_apply]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [Algebra.smul_def]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [Ne.symm hx]
  · simp

/-- Different elements of `G` give different points with values in a nonzero ring. -/
theorem evalPoint_injective [Nontrivial R] :
    Function.Injective (evalPoint : G → Points k (G → k) R) := by
  intro a b h
  by_contra hab
  have h1 := congrArg (fun g : Points k (G → k) R => g.hom (Pi.single a 1)) h
  simp only [evalPoint_hom_apply, Pi.single_eq_same, map_one] at h1
  rw [Pi.single_eq_of_ne (Ne.symm hab), map_zero] at h1
  exact one_ne_zero h1

/-- Over a domain, every point of the constant group scheme of `G` is given by an element of
`G`: the spectrum of a domain is connected. -/
theorem evalPoint_surjective [IsDomain R] :
    Function.Surjective (evalPoint : G → Points k (G → k) R) := by
  intro g
  have hsum : ∑ a : G, g.hom (Pi.single a 1) = 1 := by
    rw [← map_sum, Finset.univ_sum_single]
    exact map_one g.hom
  obtain ⟨a, ha⟩ : ∃ a, g.hom (Pi.single a 1) ≠ 0 := by
    by_contra h
    rw [Finset.sum_eq_zero fun a _ => by_contra fun ha => h ⟨a, ha⟩] at hsum
    exact zero_ne_one hsum
  have hidem : g.hom (Pi.single a 1) * g.hom (Pi.single a 1) = g.hom (Pi.single a 1) := by
    rw [← map_mul, ← Pi.single_mul, mul_one]
  have h1 : g.hom (Pi.single a 1) = 1 := mul_left_cancel₀ ha (hidem.trans (mul_one _).symm)
  refine ⟨a, ext fun f => ?_⟩
  rw [evalPoint_hom_apply]
  have h2 : f * Pi.single a 1 = f a • Pi.single a (1 : k) := by
    ext b
    by_cases hb : b = a
    · subst hb
      simp
    · simp [Pi.single_eq_of_ne hb]
  calc algebraMap k R (f a) = g.hom (f a • Pi.single a 1) := by
        rw [map_smul, h1, Algebra.algebraMap_eq_smul_one]
    _ = g.hom (f * Pi.single a 1) := by rw [h2]
    _ = g.hom f := by rw [map_mul, h1, mul_one]

end Constant

end AffineGroup.Points

namespace AffineGroup

open CategoryTheory MonoidAlgebra

section Functor

universe u

variable (k : Type u) [CommRing k]

/-- The functor of points applies an algebra map to a point by composing with it. -/
theorem points_map_hom (H : Type u) [CommRing H] [HopfAlgebra k H] {R S : CommAlgCat.{u} k}
    (f : R ⟶ S) (g : (points k H).obj R) :
    Points.hom ((points k H).map f g) = f.hom.comp (Points.hom g) :=
  rfl

/-- The product of two points of the diagonalisable group `Spec k[M]` in the functor of
points is the pointwise product of characters. -/
theorem points_obj_mul_single (M : Type u) [CommGroup M] (R : CommAlgCat.{u} k)
    (g h : (points k (MonoidAlgebra k M)).obj R) (m : M) :
    Points.hom (g * h) (single m 1) = Points.hom g (single m 1) * Points.hom h (single m 1) :=
  Points.mul_hom_single g h m

/-- The functor that sends a commutative `k`-algebra to its group of units. -/
def unitsFunctor : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of Rˣ
  map f := GrpCat.ofHom (Units.map f.hom.toMonoidHom)

/-- The functor of points of the multiplicative group `Spec k[ℤ]` is the functor of units: a
point goes to its value on the character `1`. -/
noncomputable def pointsMultiplicativeIso :
    points k (MonoidAlgebra k (Multiplicative ℤ)) ≅ unitsFunctor k :=
  NatIso.ofComponents (fun R => (Points.unitsEquiv (k := k) (R := R)).toGrpIso) fun {R S} f => by
    ext g
    apply Units.ext
    exact (Points.unitsEquiv_apply
      (Points.map f.hom (g : Points k (MonoidAlgebra k (Multiplicative ℤ)) R))).trans
        (congrArg f.hom
          (Points.unitsEquiv_apply (g : Points k (MonoidAlgebra k (Multiplicative ℤ)) R)).symm)

theorem pointsMultiplicativeIso_hom_app (R : CommAlgCat.{u} k)
    (g : (points k (MonoidAlgebra k (Multiplicative ℤ))).obj R) :
    Units.val (α := R) ((pointsMultiplicativeIso k).hom.app R g) =
      Points.hom g (single (Multiplicative.ofAdd 1) 1) :=
  Points.unitsEquiv_apply g

/-- The multiplicative group over the rational numbers has a rational point other than the
unit. -/
theorem exists_points_obj_ne_one :
    ∃ g : (points ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))).obj (CommAlgCat.of ℚ ℚ), g ≠ 1 :=
  Points.exists_ne_one

/-- The trivial group `Spec k` has exactly one point with values in every algebra. -/
theorem subsingleton_points_obj_self (R : CommAlgCat.{u} k) :
    Subsingleton ((points k k).obj R) :=
  Points.subsingleton_points_self

section Constant

variable (G : Type u) [Group G] [Fintype G] [DecidableEq G]

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- The elements of a finite group `G` are points of the constant group scheme of `G`, whose
coordinate ring is the algebra of functions on `G`, with values in every algebra, and they
multiply there as in `G`. -/
noncomputable def constantPointsHom (R : CommAlgCat.{u} k) : G →* (points k (G → k)).obj R where
  toFun a := (Points.evalPoint a : Points k (G → k) R)
  map_one' := Points.ext fun _ => rfl
  map_mul' a b := (Points.evalPoint_mul a b).symm

theorem constantPointsHom_hom_apply (R : CommAlgCat.{u} k) (a : G) (f : G → k) :
    Points.hom (constantPointsHom k G R a) f = algebraMap k R (f a) :=
  rfl

/-- The elements of `G` are different points of the constant group scheme, with values in a
nonzero algebra. -/
theorem constantPointsHom_injective (R : CommAlgCat.{u} k) [Nontrivial R] :
    Function.Injective (constantPointsHom k G R) :=
  Points.evalPoint_injective

/-- The maps of the functor of points fix the points of the constant group scheme that are
given by elements of `G`. -/
theorem points_map_constantPointsHom {R S : CommAlgCat.{u} k} (f : R ⟶ S) (a : G) :
    (points k (G → k)).map f (constantPointsHom k G R a) = constantPointsHom k G S a := by
  apply Points.ext
  intro x
  change f.hom (algebraMap k R (x a)) = algebraMap k S (x a)
  exact f.hom.commutes _

/-- The algebra map from the functions on `G` to an algebra `R` that evaluates at an element
of `G`. -/
noncomputable def evalHom (R : CommAlgCat.{u} k) (a : G) : CommAlgCat.of k (G → k) ⟶ R :=
  CommAlgCat.ofHom ((Algebra.ofId k R).comp (Pi.evalAlgHom k (fun _ : G => k) a))

/-- The points of the constant group scheme of `G` that correspond to the evaluations at the
elements of `G`, under the bijection between points and algebra maps out of the coordinate
ring, multiply as in `G`, in the same order: the evaluation at `a` times the evaluation at `b`
is the evaluation at `a * b`. -/
theorem homEquiv_evalHom_mul (R : CommAlgCat.{u} k) (a b : G) :
    ((pointsCorepresentableBy k (G → k)).homEquiv (evalHom k G R a) : (points k (G → k)).obj R) *
        (pointsCorepresentableBy k (G → k)).homEquiv (evalHom k G R b) =
      (pointsCorepresentableBy k (G → k)).homEquiv (evalHom k G R (a * b)) :=
  Points.evalPoint_mul a b

/-- The group of rational points of the constant group scheme of the symmetric group on three
letters is not commutative. -/
theorem exists_points_obj_not_commute :
    ∃ g h : (points ℚ (Equiv.Perm (Fin 3) → ℚ)).obj (CommAlgCat.of ℚ ℚ), g * h ≠ h * g := by
  refine ⟨constantPointsHom ℚ (Equiv.Perm (Fin 3)) (CommAlgCat.of ℚ ℚ) (Equiv.swap 0 1),
    constantPointsHom ℚ (Equiv.Perm (Fin 3)) (CommAlgCat.of ℚ ℚ) (Equiv.swap 1 2), fun h => ?_⟩
  rw [← map_mul, ← map_mul] at h
  have h2 := constantPointsHom_injective ℚ (Equiv.Perm (Fin 3)) (CommAlgCat.of ℚ ℚ) h
  exact absurd h2 (by decide)

/-- The group of points of the constant group scheme of `G` with values in a domain is `G`:
every point is given by exactly one element of `G`. -/
theorem constantPointsHom_bijective (R : CommAlgCat.{u} k) [IsDomain R] :
    Function.Bijective (constantPointsHom k G R) :=
  ⟨constantPointsHom_injective k G R, Points.evalPoint_surjective⟩

/-- The group of complex points of the constant group scheme over `ℚ` of the symmetric group on
three letters is this symmetric group. -/
theorem nonempty_perm_mulEquiv_points_complex :
    Nonempty (Equiv.Perm (Fin 3) ≃*
      (points ℚ (Equiv.Perm (Fin 3) → ℚ)).obj (CommAlgCat.of ℚ ℂ)) :=
  ⟨MulEquiv.ofBijective (constantPointsHom ℚ (Equiv.Perm (Fin 3)) (CommAlgCat.of ℚ ℂ))
    (constantPointsHom_bijective ℚ (Equiv.Perm (Fin 3)) (CommAlgCat.of ℚ ℂ))⟩

/-- Over an algebra with a nontrivial idempotent the constant group scheme has more points:
with values in `ℚ × ℚ`, the point that evaluates at the identity in the first factor and at a
transposition in the second is not given by an element of the group. -/
theorem not_surjective_constantPointsHom_prod :
    ¬ Function.Surjective
      (constantPointsHom ℚ (Equiv.Perm (Fin 3)) (CommAlgCat.of ℚ (ℚ × ℚ))) := by
  intro h
  obtain ⟨a, ha⟩ := h (Points.of ((Pi.evalAlgHom ℚ (fun _ : Equiv.Perm (Fin 3) => ℚ) 1).prod
    (Pi.evalAlgHom ℚ (fun _ : Equiv.Perm (Fin 3) => ℚ) (Equiv.swap 0 1))))
  have h1 := congrArg (fun g : Points ℚ (Equiv.Perm (Fin 3) → ℚ) (ℚ × ℚ) =>
    g.hom (Pi.single 1 1)) ha
  have h2 : (algebraMap ℚ (ℚ × ℚ) ((Pi.single 1 1 : Equiv.Perm (Fin 3) → ℚ) a)) =
      ((Pi.single 1 1 : Equiv.Perm (Fin 3) → ℚ) 1,
        (Pi.single 1 1 : Equiv.Perm (Fin 3) → ℚ) (Equiv.swap 0 1)) := h1
  have e1 : (Pi.single 1 1 : Equiv.Perm (Fin 3) → ℚ) 1 = 1 := Pi.single_eq_same _ _
  have e2 : (Pi.single 1 1 : Equiv.Perm (Fin 3) → ℚ) (Equiv.swap 0 1) = 0 :=
    Pi.single_eq_of_ne (by decide) _
  rw [e1, e2] at h2
  have h3 := congrArg Prod.fst h2
  have h4 := congrArg Prod.snd h2
  simp only [Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h3 h4
  rw [h3] at h4
  exact one_ne_zero h4

end Constant

section Yoneda

open MonObj Opposite

open scoped TensorProduct

variable (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The group of points with values in `R` is the group of maps from `Spec R` to the group
object `Spec H` of the opposite of the category of commutative `k`-algebras. -/
noncomputable def pointsEquivHom (R : CommAlgCat.{u} k) :
    (points k H).obj R ≃* (op R ⟶ op (CommAlgCat.of k H)) where
  toFun g := (CommAlgCat.ofHom (Points.hom g)).op
  invFun φ := Points.of φ.unop.hom
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' f g := by
    apply Quiver.Hom.unop_inj
    ext x
    simp only [Hom.mul_def]
    have h : ∀ t : H ⊗[k] H, (Algebra.TensorProduct.lift (Points.hom f) (Points.hom g)
        fun _ _ => Commute.all _ _) t = Algebra.TensorProduct.lmul' k
          (Algebra.TensorProduct.map (Points.hom f) (Points.hom g) t) := fun t =>
      DFunLike.congr_fun (Algebra.TensorProduct.ext' (fun a b => by simp) :
        Algebra.TensorProduct.lift (Points.hom f) (Points.hom g) (fun _ _ => Commute.all _ _) =
          (Algebra.TensorProduct.lmul' k).comp
            (Algebra.TensorProduct.map (Points.hom f) (Points.hom g))) t
    exact (h (CoalgebraStruct.comul x)).symm

/-- The functor of points of `Spec H` is the functor represented by the group object `Spec H`
of the opposite of the category of commutative `k`-algebras, with the group structure on the
maps into a group object. -/
noncomputable def pointsIsoYoneda :
    points k H ≅ opOp (CommAlgCat.{u} k) ⋙ yonedaGrpObj (op (CommAlgCat.of k H)) :=
  NatIso.ofComponents (fun R => (pointsEquivHom k H R).toGrpIso)
    fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

theorem pointsIsoYoneda_hom_app (R : CommAlgCat.{u} k) (g : (points k H).obj R) :
    ((pointsIsoYoneda k H).hom.app R g : op R ⟶ op (CommAlgCat.of k H)) =
      (CommAlgCat.ofHom (Points.hom g)).op :=
  rfl

end Yoneda

end Functor

end AffineGroup
