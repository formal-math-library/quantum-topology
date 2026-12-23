/-
The fibres of the D-module of the logarithm on the multiplicative group, as modules over the points
of the de Rham prestack.
-/
import Canon.Lemmas.ComplementaryLemmas.LogCrystal.Logarithm
import Canon.RingTheory.ReducedQuotient
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.IsTensorProduct

/-!
# The D-module of the logarithm on the multiplicative group

A left D-module on a functor of points `X` is a family of modules over the points
`x ∈ X(A / nil A)` of the de Rham prestack, compatible with change of algebra. For the
multiplicative group the functions `c + b log t` on the lifts of `x` to units of `A` form such a
module: two lifts differ by a unipotent unit, whose logarithm is defined. It is free with basis
`1, log (t / u)` for every lift `u`, and it is an extension of the structure sheaf by itself.

## Main definitions

* `ComplementaryLemmas.LogCrystal.Lift x`: the units over a unit of the reduced quotient.
* `ComplementaryLemmas.LogCrystal.fibre x`: the functions `c + b log t` on the lifts.
* `ComplementaryLemmas.LogCrystal.evalEquiv u`: the coordinates at a lift.
* `ComplementaryLemmas.LogCrystal.restrict f x`: change of algebra.

## Main results

* `ComplementaryLemmas.LogCrystal.isBaseChange_restrict`: the fibres are compatible with base change.
* `ComplementaryLemmas.LogCrystal.restrict_id`, `ComplementaryLemmas.LogCrystal.restrict_comp`: functoriality.
* `ComplementaryLemmas.LogCrystal.exact_constant_slope`: the extension.
-/

universe u

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.LogCrystal

variable {k : Type u} [Field k] {A B C : CommAlgCat.{u} k}

/-- The points over an algebra of the de Rham prestack of the multiplicative group: the units of
the reduced quotient. -/
abbrev Point (A : CommAlgCat.{u} k) : Type u := ((CommAlgCat.nilradicalReduction k).obj A)ˣ

/-- Change of algebra on points. -/
abbrev Point.map (f : A ⟶ B) : Point A →* Point B :=
  Units.map ((CommAlgCat.nilradicalReduction k).map f).hom.toMonoidHom

/-- Change of algebra along the identity. -/
theorem Point.map_id (x : Point A) : Point.map (𝟙 A) x = x :=
  Units.ext (by rw [Units.coe_map, CategoryTheory.Functor.map_id]; rfl)

/-- Change of algebra along a composite. -/
theorem Point.map_comp (f : A ⟶ B) (g : B ⟶ C) (x : Point A) :
    Point.map (f ≫ g) x = Point.map g (Point.map f x) :=
  Units.ext (by rw [Units.coe_map, CategoryTheory.Functor.map_comp]; rfl)

/-- The point of a unit. -/
abbrev Point.mk : Aˣ →* Point A := Units.map ((CommAlgCat.toReduction k).app A).hom.toMonoidHom

/-- The units of an algebra over a unit of its reduced quotient. -/
abbrev Lift (x : Point A) : Type u := {u : Aˣ // Point.mk u = x}

/-- Two lifts differ by a unipotent unit. -/
theorem isNilpotent_div {x : Point A} (u v : Lift x) :
    IsNilpotent (((v.1 * u.1⁻¹ : Aˣ) : A) - 1) := by
  have h : Ideal.Quotient.mk (nilradical A) ((v.1 * u.1⁻¹ : Aˣ) : A) = 1 := by
    have : Point.mk (v.1 * u.1⁻¹) = 1 := by
      rw [map_mul, map_inv, u.2, v.2, mul_inv_cancel]
    exact congrArg Units.val this
  exact mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_sub, h, map_one, sub_self]))

/-- Every unit of the reduced quotient has a lift. -/
theorem Point.mk_surjective : Function.Surjective (Point.mk (A := A)) := fun x => by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := nilradical A) x.1
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I := nilradical A) x⁻¹.1
  have h : IsNilpotent (r * s - 1) := by
    refine mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    rw [map_sub, map_mul, hr, hs, map_one]
    exact sub_eq_zero.2 x.mul_inv
  have hu : IsUnit (r * s) := by simpa using h.isUnit_one_add
  exact ⟨(isUnit_of_mul_isUnit_left hu).unit, Units.ext hr⟩

instance (x : Point A) : Nonempty (Lift x) := nonempty_subtype.2 (Point.mk_surjective x)

/-- The functions `c + b log t` on the lifts of a point: pairs of a function and its slope `b`. -/
def fibre (x : Point A) : Submodule A ((Lift x → A) × A) where
  carrier := {p | ∀ u v, p.1 v = p.1 u + log k ((v.1 * u.1⁻¹ : Aˣ) : A) * p.2}
  zero_mem' u v := by simp
  add_mem' {p q} hp hq u v := by
    simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add, hp u v, hq u v]
    ring
  smul_mem' c p hp u v := by
    simp only [Prod.smul_fst, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, hp u v]
    ring

/-- The function is determined by its slope and its value at one lift. -/
theorem fibre_apply {x : Point A} (p : fibre x) (u v : Lift x) :
    p.1.1 v = p.1.1 u + log k ((v.1 * u.1⁻¹ : Aˣ) : A) * p.1.2 := p.2 u v

variable [CharZero k]

/-- The coordinates of a function at a lift: its value and its slope. -/
def evalEquiv {x : Point A} (u : Lift x) : fibre x ≃ₗ[A] A × A where
  toFun p := (p.1.1 u, p.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨(fun v => c.1 + log k ((v.1 * u.1⁻¹ : Aˣ) : A) * c.2, c.2), fun v w => by
    have h : ((w.1 * u.1⁻¹ : Aˣ) : A) = ((w.1 * v.1⁻¹ : Aˣ) : A) * ((v.1 * u.1⁻¹ : Aˣ) : A) := by
      rw [← Units.val_mul, mul_assoc, inv_mul_cancel_left]
    dsimp only
    rw [h, log_mul (isNilpotent_div v w) (isNilpotent_div u v)]
    ring⟩
  left_inv p := Subtype.ext (Prod.ext (funext fun v => (p.2 u v).symm) rfl)
  right_inv c := Prod.ext (by simp [log_one]) rfl

/-- Change of algebra on lifts. -/
def Lift.map (f : A ⟶ B) {x : Point A} {y : Point B} (h : Point.map f x = y) (u : Lift x) :
    Lift y :=
  ⟨Units.map f.hom.toMonoidHom u.1, (congrArg (Point.map f) u.2).trans h⟩

/-- Change of algebra on the functions `c + b log t`. -/
def restrict (f : A ⟶ B) {x : Point A} {y : Point B} (h : Point.map f x = y) :
    fibre x →ₛₗ[f.hom.toRingHom] fibre y where
  toFun p := (evalEquiv ((Classical.arbitrary (Lift x)).map f h)).symm
    (f.hom (p.1.1 (Classical.arbitrary _)), f.hom p.1.2)
  map_add' p q := by
    rw [← map_add]
    congr 1
    exact Prod.ext (map_add f.hom _ _) (map_add f.hom _ _)
  map_smul' c p := by
    rw [← map_smul]
    congr 1
    exact Prod.ext (map_mul f.hom _ _) (map_mul f.hom _ _)

/-- The value of the restriction at the image of a lift. -/
theorem evalEquiv_restrict (f : A ⟶ B) {x : Point A} {y : Point B} (h : Point.map f x = y)
    (p : fibre x) (u : Lift x) :
    evalEquiv (u.map f h) (restrict f h p) = (f.hom (p.1.1 u), f.hom p.1.2) := by
  refine Prod.ext ?_ rfl
  let v : Lift x := Classical.arbitrary _
  change f.hom (p.1.1 v) + log k (((u.map f h).1 * (v.map f h).1⁻¹ : Bˣ) : B) * f.hom p.1.2 = _
  rw [fibre_apply p v u, map_add, map_mul, map_log f.hom (isNilpotent_div v u)]
  congr 3
  rw [Units.val_mul, Units.val_mul, map_mul]
  rfl

/-- The value of the restriction at an arbitrary lift determines it. -/
theorem fibre_ext {x : Point A} {p q : fibre x} (u : Lift x)
    (h : p.1.1 u = q.1.1 u) (h' : p.1.2 = q.1.2) : p = q :=
  (evalEquiv u).injective (Prod.ext h h')

/-- Restriction along the identity. -/
theorem restrict_id {x : Point A} (h : Point.map (𝟙 A) x = x) (p : fibre x) :
    restrict (𝟙 A) h p = p :=
  (evalEquiv ((Classical.arbitrary (Lift x)).map (𝟙 A) h)).injective
    (evalEquiv_restrict (𝟙 A) h p _)

/-- Restriction along a composite. -/
theorem restrict_comp (f : A ⟶ B) (g : B ⟶ C) {x : Point A} {y : Point B} {z : Point C}
    (h : Point.map f x = y) (h' : Point.map g y = z) (h'' : Point.map (f ≫ g) x = z)
    (p : fibre x) : restrict (f ≫ g) h'' p = restrict g h' (restrict f h p) := by
  let u : Lift x := Classical.arbitrary _
  have h1 := evalEquiv_restrict f h p u
  have h2 := evalEquiv_restrict g h' (restrict f h p) (u.map f h)
  have h3 := evalEquiv_restrict (f ≫ g) h'' p u
  refine (evalEquiv (u.map (f ≫ g) h'')).injective (h3.trans (Eq.trans ?_ h2.symm))
  exact Prod.ext (congrArg g.hom (congrArg Prod.fst h1).symm)
    (congrArg g.hom (congrArg Prod.snd h1).symm)

/-- The constant functions. -/
def constant (x : Point A) : A →ₗ[A] fibre x where
  toFun c := ⟨(fun _ => c, 0), fun _ _ => by simp⟩
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero 0).symm)
  map_smul' c _ := Subtype.ext (Prod.ext rfl (mul_zero c).symm)

/-- The slope of a function. -/
def slope (x : Point A) : fibre x →ₗ[A] A :=
  LinearMap.snd A _ _ ∘ₗ (fibre x).subtype

/-- Constant functions restrict to constant functions. -/
theorem restrict_constant (f : A ⟶ B) {x : Point A} {y : Point B} (h : Point.map f x = y) (c : A) :
    restrict f h (constant x c) = constant y (f.hom c) :=
  (evalEquiv ((Classical.arbitrary (Lift x)).map f h)).injective ((evalEquiv_restrict f h _ _).trans
    (Prod.ext rfl (map_zero f.hom)))

/-- The slope of a restriction. -/
theorem slope_restrict (f : A ⟶ B) {x : Point A} {y : Point B} (h : Point.map f x = y)
    (p : fibre x) : slope y (restrict f h p) = f.hom (slope x p) := rfl

/-- **The extension** of the structure sheaf by itself. -/
theorem exact_constant_slope (x : Point A) :
    Function.Injective (constant x) ∧ Function.Exact (constant x) (slope x) ∧
      Function.Surjective (slope x) := by
  let u : Lift x := Classical.arbitrary _
  refine ⟨fun a b h => congrArg (fun p : fibre x => p.1.1 u) h,
    fun p => ⟨fun h => ⟨p.1.1 u, ?_⟩, ?_⟩, fun b => ⟨(evalEquiv u).symm (0, b), rfl⟩⟩
  · exact fibre_ext u rfl h.symm
  · rintro ⟨c, rfl⟩
    rfl

/-- **Compatibility with base change**: over a homomorphism the restriction is an extension of
scalars. -/
theorem isBaseChange_restrict (f : A ⟶ B) {x : Point A} {y : Point B} (h : Point.map f x = y) :
    letI := f.hom.toRingHom.toAlgebra
    letI := Module.compHom (fibre y) f.hom.toRingHom
    haveI : IsScalarTower A B (fibre y) := ⟨fun a b m => mul_smul (f.hom a) b m⟩
    IsBaseChange B ({ toFun := restrict f h
                      map_add' := map_add _
                      map_smul' := map_smulₛₗ (restrict f h) } : fibre x →ₗ[A] fibre y) := by
  let := f.hom.toRingHom.toAlgebra
  let := Module.compHom (fibre y) f.hom.toRingHom
  have : IsScalarTower A B (fibre y) := ⟨fun a b m => mul_smul (f.hom a) b m⟩
  let u : Lift x := Classical.arbitrary _
  refine IsBaseChange.of_equiv ((LinearEquiv.baseChange A B _ _ (evalEquiv u)).trans
    ((TensorProduct.prodRight A B B A A).trans
      (((TensorProduct.AlgebraTensorModule.rid A B B).prodCongr
        (TensorProduct.AlgebraTensorModule.rid A B B)).trans
          (evalEquiv (u.map f h)).symm))) fun p => ?_
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_eq]
  refine (Prod.ext ?_ ?_ : _ = _).trans (evalEquiv_restrict f h p u).symm
  · exact (Algebra.smul_def (R := A) (A := B) _ 1).trans (mul_one _)
  · exact (Algebra.smul_def (R := A) (A := B) _ 1).trans (mul_one _)

end ComplementaryLemmas.LogCrystal
