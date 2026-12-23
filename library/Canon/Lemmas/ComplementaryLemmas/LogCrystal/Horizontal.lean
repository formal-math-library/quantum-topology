/-
The D-module of the logarithm on the multiplicative group has no more horizontal sections than the
constants, so it is not equivariant for the group.
-/
import Canon.Lemmas.ComplementaryLemmas.LogCrystal.Fibre
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The D-module of the logarithm is not equivariant

A horizontal section of the D-module of the functions `c + b log t` on the multiplicative group is
a constant function: at the universal point it has a Laurent polynomial `P` as value and a Laurent
polynomial `b` as slope, and moving the coordinate `t` to `t (1 + ε)` gives `t P' = b` and
`t b' = 0`. So the D-module, which is an extension of the structure sheaf by itself, is not
equivariant for the multiplicative group, although the structure sheaf is.

## Main results

* `ComplementaryLemmas.LogCrystal.slope_eq_zero`: horizontal sections have slope zero.
* `ComplementaryLemmas.LogCrystal.not_equivariant`: there is no natural isomorphism of the fibres at `x`
  and at `g x`.
-/

universe u

open CategoryTheory LaurentPolynomial

noncomputable section

namespace ComplementaryLemmas.LogCrystal

variable {k : Type u} [Field k]

/-- The homomorphism from Laurent polynomials with `t ↦ t (1 + ε)`. -/
def shear : k[T;T⁻¹] →ₐ[k] DualNumber k[T;T⁻¹] :=
  AddMonoidAlgebra.lift k (DualNumber k[T;T⁻¹]) ℤ
    { toFun n := TrivSqZeroExt.inl (T n.toAdd) + TrivSqZeroExt.inr (n.toAdd • T n.toAdd)
      map_one' := by simp
      map_mul' m n := by
        ext1
        · simp [T_add, -T_mul]
        · simp [T_add, -T_mul, add_smul]
          ring }

/-- The value on a monomial. -/
theorem shear_T (n : ℤ) : shear (T n : k[T;T⁻¹]) =
    TrivSqZeroExt.inl (T n) + TrivSqZeroExt.inr (n • T n) :=
  AddMonoidAlgebra.lift_of _ (Multiplicative.ofAdd n)

/-- The reduction of the homomorphism is the inclusion. -/
theorem fst_shear (p : k[T;T⁻¹]) : (shear p).fst = p := by
  have : (TrivSqZeroExt.fstHom k k[T;T⁻¹] k[T;T⁻¹]).comp shear = AlgHom.id k _ := by
    ext
    simp [shear_T]
  exact DFunLike.congr_fun this p

/-- The coefficients of the first order part are multiplied by the exponents. -/
theorem snd_shear (p : k[T;T⁻¹]) (n : ℤ) : (shear p).snd.coeff n = n * p.coeff n := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, TrivSqZeroExt.snd_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | C_mul_T m a =>
    have h : (C a * T m : k[T;T⁻¹]) = a • T m := (smul_eq_C_mul a _).symm
    rw [h, map_smul, shear_T]
    rw [TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add, ← Int.cast_smul_eq_zsmul k, T, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with hmn
    · rw [hmn]
      simp only [smul_eq_mul]
      ring
    · simp

/-- The Laurent polynomials, as an algebra. -/
abbrev laurent (k : Type u) [Field k] : CommAlgCat.{u} k := CommAlgCat.of k k[T;T⁻¹]

/-- The dual numbers over the Laurent polynomials, as an algebra. -/
abbrev laurentDual (k : Type u) [Field k] : CommAlgCat.{u} k :=
  CommAlgCat.of k (DualNumber k[T;T⁻¹])

/-- The inclusion of the Laurent polynomials into the dual numbers. -/
abbrev inclusion (k : Type u) [Field k] : laurent k ⟶ laurentDual k :=
  CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k k[T;T⁻¹] k[T;T⁻¹])

/-- The inclusion moved to first order along the group. -/
abbrev moved (k : Type u) [Field k] : laurent k ⟶ laurentDual k := CommAlgCat.ofHom shear

/-- The coordinate, as a unit. -/
def coordinate (k : Type u) [Field k] : (laurent k)ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add, add_neg_cancel, T_zero]
  inv_val := by rw [← T_add, neg_add_cancel, T_zero]

/-- Both inclusions agree on reduced quotients. -/
theorem map_moved_eq (x : Point (laurent k)) :
    Point.map (moved k) x = Point.map (inclusion k) x := by
  obtain ⟨u, rfl⟩ := Point.mk_surjective x
  refine Units.ext (Ideal.Quotient.eq.2 (mem_nilradical.2 ⟨2, ?_⟩))
  change (shear (u : k[T;T⁻¹]) - TrivSqZeroExt.inl (u : k[T;T⁻¹])) ^ 2 = 0
  have h : shear (u : k[T;T⁻¹]) - TrivSqZeroExt.inl (u : k[T;T⁻¹]) =
      TrivSqZeroExt.inr (shear (u : k[T;T⁻¹])).snd :=
    TrivSqZeroExt.ext (by simp [fst_shear]) (by simp)
  rw [h, pow_two, TrivSqZeroExt.inr_mul_inr]

/-- The quotient `1 + ε` of both images of the coordinate. -/
abbrev ratio (k : Type u) [Field k] : (laurentDual k)ˣ :=
  Units.map (moved k).hom.toMonoidHom (coordinate k) *
    (Units.map (inclusion k).hom.toMonoidHom (coordinate k))⁻¹

/-- The logarithm of `1 + ε` is `ε`. -/
theorem log_ratio : log k (ratio k : laurentDual k) = TrivSqZeroExt.inr 1 := by
  have h : (ratio k : laurentDual k) = 1 + TrivSqZeroExt.inr 1 := by
    rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul]
    change shear (T 1) = (1 + TrivSqZeroExt.inr 1) * TrivSqZeroExt.inl (T 1)
    rw [shear_T, add_mul, one_mul, one_smul, TrivSqZeroExt.inr_mul_inl]
    simp
  have h' : (1 + TrivSqZeroExt.inr 1 - 1 : DualNumber k[T;T⁻¹]) = TrivSqZeroExt.inr 1 :=
    add_sub_cancel_left _ _
  rw [h, log_of_sq_eq_zero]
  · exact h'
  · exact (congrArg (· ^ 2) h').trans ((pow_two _).trans (TrivSqZeroExt.inr_mul_inr _ _ _))

variable [CharZero k]

/-- A function on the lifts of the coordinate whose two images agree has slope zero. -/
theorem slope_coordinate (p : fibre (Point.mk (coordinate k)))
    (h : restrict (moved k) (map_moved_eq _) p = restrict (inclusion k) rfl p) :
    slope _ p = 0 := by
  let u : Lift (Point.mk (coordinate k)) := ⟨coordinate k, rfl⟩
  have h1 := evalEquiv_restrict (moved k) (map_moved_eq _) p u
  have h2 := evalEquiv_restrict (inclusion k) rfl p u
  have h3 := fibre_apply (restrict (inclusion k) rfl p) (u.map (inclusion k) rfl)
    (u.map (moved k) (map_moved_eq _))
  rw [← h] at h3 h2
  have e1 : (restrict (moved k) (map_moved_eq _) p).1.1 (u.map (moved k) (map_moved_eq _)) =
    shear (p.1.1 u) := congrArg Prod.fst h1
  have e2 : (restrict (moved k) (map_moved_eq _) p).1.1 (u.map (inclusion k) rfl) =
    TrivSqZeroExt.inl (p.1.1 u) := congrArg Prod.fst h2
  have e3 : (restrict (moved k) (map_moved_eq _) p).1.2 = shear p.1.2 := congrArg Prod.snd h1
  have e4 : (restrict (moved k) (map_moved_eq _) p).1.2 = TrivSqZeroExt.inl p.1.2 :=
    congrArg Prod.snd h2
  rw [e1, e2, e4] at h3
  have h5 := h3.trans (congrArg
    (fun l => TrivSqZeroExt.inl (p.1.1 u) + l * TrivSqZeroExt.inl p.1.2) log_ratio)
  have h6 : (shear (p.1.1 u)).snd = p.1.2 := by
    have := congrArg TrivSqZeroExt.snd h5
    rw [TrivSqZeroExt.inr_mul_inl] at this
    simpa using this
  have h7 : (shear p.1.2).snd = 0 := by
    rw [← e3, e4]
    exact TrivSqZeroExt.snd_inl _ _
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
  have h8 := snd_shear (p.1.1 u) n
  have h9 := snd_shear p.1.2 n
  rw [h6] at h8
  rw [h7, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at h9
  change p.1.2.coeff n = 0
  rcases h9 with h9 | h9
  · rw [h8, h9, zero_mul]
  · exact h9

omit [CharZero k] in
/-- Every unit is the image of the coordinate. -/
theorem exists_map_coordinate {A : CommAlgCat.{u} k} (u : Aˣ) :
    ∃ f : laurent k ⟶ A, Units.map f.hom.toMonoidHom (coordinate k) = u := by
  refine ⟨CommAlgCat.ofHom (AddMonoidAlgebra.lift k A ℤ
    ((Units.coeHom A).comp (zpowersHom Aˣ u))), Units.ext ?_⟩
  refine (AddMonoidAlgebra.lift_of _ (Multiplicative.ofAdd 1)).trans ?_
  simp

/-- **Horizontal sections have slope zero.** -/
theorem slope_eq_zero (s : ∀ (A : CommAlgCat.{u} k) (x : Point A), fibre x)
    (hs : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : Point A),
      restrict f rfl (s A x) = s B (Point.map f x))
    (A : CommAlgCat.{u} k) (x : Point A) : slope x (s A x) = 0 := by
  have hs' {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : Point A) (y : Point B)
      (h : Point.map f x = y) : restrict f h (s A x) = s B y := by
    subst h
    exact hs f x
  obtain ⟨u, rfl⟩ := Point.mk_surjective x
  obtain ⟨f, rfl⟩ := exists_map_coordinate u
  have h := slope_coordinate (s _ (Point.mk (coordinate k)))
    ((hs' _ _ _ (map_moved_eq _)).trans (hs' _ _ _ rfl).symm)
  have e := hs' f (Point.mk (coordinate k))
    (Point.mk (Units.map f.hom.toMonoidHom (coordinate k))) rfl
  rw [← e]
  exact (congrArg f.hom h).trans (map_zero f.hom)

/-- The function `a + b log t` at the point one, for scalars `a` and `b`. -/
def germ (A : CommAlgCat.{u} k) (a b : k) : fibre (1 : Point A) :=
  (evalEquiv ⟨1, map_one Point.mk⟩).symm (algebraMap k A a, algebraMap k A b)

/-- These functions are compatible with change of algebra. -/
theorem restrict_germ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (a b : k) :
    restrict f (map_one _) (germ A a b) = germ B a b := by
  let u : Lift (1 : Point A) := ⟨1, map_one Point.mk⟩
  have hu : u.map f (map_one _) = ⟨1, map_one Point.mk⟩ := Subtype.ext (map_one _)
  have h := evalEquiv_restrict f (map_one _) (germ A a b) u
  have h' : (germ A a b).1.1 u = algebraMap k A a :=
    congrArg Prod.fst ((evalEquiv u).apply_symm_apply (algebraMap k A a, algebraMap k A b))
  rw [hu, h'] at h
  refine (evalEquiv ⟨1, map_one Point.mk⟩).injective (h.trans
    (Eq.trans ?_ ((evalEquiv _).apply_symm_apply _).symm))
  exact Prod.ext (f.hom.commutes a) (f.hom.commutes b)

/-- Restrictions along equal homomorphisms agree. -/
theorem restrict_congr {A B : CommAlgCat.{u} k} {f g : A ⟶ B} (e : f = g) {x : Point A}
    {y : Point B} (h : Point.map f x = y) (h' : Point.map g x = y) (p : fibre x) :
    restrict f h p = restrict g h' p := by
  subst e
  rfl

/-- **The D-module of the logarithm is not equivariant**: there is no natural isomorphism of its
fibres at `x` and at `g x`. -/
theorem not_equivariant :
    ¬ ∃ φ : ∀ (A : CommAlgCat.{u} k) (g x : Point A), fibre x ≃ₗ[A] fibre (g * x),
      ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (g x : Point A) (p : fibre x),
        restrict f (map_mul _ g x) (φ A g x p) =
          φ B (Point.map f g) (Point.map f x) (restrict f rfl p) := by
  rintro ⟨φ, hφ⟩
  have hφ' {A B : CommAlgCat.{u} k} (f : A ⟶ B) (g x : Point A) (y : Point B)
      (h : Point.map f x = y) (p : fibre x) : restrict f ((map_mul _ g x).trans (by rw [h]))
        (φ A g x p) = φ B (Point.map f g) y (restrict f h p) := by
    subst h
    exact hφ f g x p
  have hone (A : CommAlgCat.{u} k) (y : Point A) : Point.map (𝟙 A) (y * 1) = y := by
    rw [mul_one, Point.map_id]
  have key (a b : k) (A : CommAlgCat.{u} k) (y : Point A) :
      slope _ (restrict (𝟙 A) (hone A y) (φ A y 1 (germ A a b))) = 0 := by
    refine slope_eq_zero (fun A y => restrict (𝟙 A) (hone A y) (φ A y 1 (germ A a b)))
      (fun {A B} f y => ?_) A y
    have h1 := hφ' f y 1 1 (map_one _) (germ A a b)
    rw [restrict_germ] at h1
    rw [← h1, ← restrict_comp (h'' := ?_), ← restrict_comp (h'' := ?_)]
    · exact restrict_congr ((Category.id_comp f).trans (Category.comp_id f).symm) _ _ _
    · rw [Point.map_comp, Point.map_id, mul_one]
    · rw [mul_one, Point.map_comp, Point.map_id]
  obtain ⟨p, hp⟩ := (φ (CommAlgCat.of k k) 1 1).surjective ((evalEquiv ⟨1, by simp⟩).symm (0, 1))
  let u : Lift (1 : Point (CommAlgCat.of k k)) := ⟨1, map_one Point.mk⟩
  have hg : germ (CommAlgCat.of k k) (p.1.1 u) p.1.2 = p := (evalEquiv u).symm_apply_apply p
  have h := key (p.1.1 u) p.1.2 (CommAlgCat.of k k) 1
  rw [hg, hp] at h
  exact one_ne_zero (α := k) h

end ComplementaryLemmas.LogCrystal
