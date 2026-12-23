import Canon.CategoryTheory.Bicategory.Semistrict.Prefusion
import Canon.Lemmas.Bicategory.GradedWords.CopiesPrefusion
import Canon.Lemmas.Bicategory.GradedWords.CopiesSemilinear
import Canon.Lemmas.Bicategory.GradedWords.Dimension
import Canon.Lemmas.Bicategory.GradedWords.Pauli.Dimension
import Canon.Lemmas.Bicategory.GradedWords.Spherical
import Canon.Lemmas.Bicategory.GradedScalar
import Canon.Lemmas.Bicategory.OrderedMonoidSemistrict
import Canon.Lemmas.Bicategory.PlanarTraceCyclic
import Canon.Lemmas.Bicategory.Prefusion.NonExamples
import Canon.Lemmas.Bicategory.Semistrict.Basic
import Canon.Lemmas.Bicategory.Semistrict.Dimension
import Canon.Lemmas.Bicategory.Semistrict.DualSymm
import Canon.Lemmas.Bicategory.Semistrict.SphericalTrace
import Canon.Lemmas.Bicategory.ZeroObjectSemistrict

/-!
# Tests for duals of objects, prefusion 2-categories and their dimensions

Three semistrict monoidal 2-categories are used.  In the 2-category of the monotone maps of the
natural numbers (`OrderedMonoidGray.semistrict (ℕ →o ℕ)`: the objects are the monotone maps,
the tensor product is composition, and there is a 1-morphism from `f` to `g` when `f ≤ g`) a
right dual of an object is an upper adjoint, so that duals are not symmetric.  In the
2-category of scalars graded by a monoid (`GradedScalar.semistrict Q K`: an object is an
element of `Q`, a 1-morphism `x ⟶ y` is a scalar, zero when `x ≠ y`, and a 2-morphism is a
scalar, zero when its two 1-morphisms differ) any two objects are joined by a 1-morphism and
any two parallel 1-morphisms by a 2-morphism, and a right dual is an inverse: the two
composites of a counit and a unit are isomorphic to identities only for scalars which are not
zero.  In the 2-category of a zero object and a unit one of the two composites can be the
identity without the other.  The 2-category
of words of graded finite sets (`GradedWords.semistrict c`) is a prefusion 2-category when the
grading group is finite.  With its pivotal structure (`GradedWords.pivotal c`) the 2-spherical
trace of a 2-endomorphism of a word is the trace of its matrix, so the dimension of a word is
the number of its multi-indices, the trace pairing is the trace of the product of two matrices,
and the abbreviated dimension of the only object is the order of the grading group.

A fourth 2-category separates the three factors of the abbreviated dimension.  In the words
with two Pauli involutions (`GradedWords.Pauli.semistrict b`) there are four simple objects up to
equivalence, two in each of two components, the category of 1-endomorphisms of each has dimension
`4 |G|`, and with the spherical pivotal structure of a suitable character the objects of odd class
have dimension `-1`.  So their abbreviated dimension is `-8 |G|`.

The tensor products of a prefusion 2-category are linear over the field.  In two copies of the
words over the complex numbers (`GradedWords.Copies.conjugate`) all other conditions hold, but
`A ⊗ -` conjugates the scalars for the objects `A` of the second copy.

Isomorphic 1-morphisms have equal dimensions, and simple ones have dimensions other than zero.
The dimension of objects is `1` on the unit, multiplicative, invariant under duals in a
spherical 2-category and never zero on a simple object.  The reciprocal of the abbreviated
dimension is the weight of an edge in the state sum: the general test `sum_objDim_div_simpleDim`
is the identity `Σ dim X / d X = dim B` over one simple object of each class, in which the
factor `n` makes each component count once, and its value for the four classes of the Pauli
2-category is `1 / (2 |G|)`.

The dimensions and the trace pairing are defined with the back 2-spherical trace.  In every
spherical 2-category the front 2-spherical trace gives the same scalars.

Right duals and left duals of objects are the same in every prefusion 2-category
(`isRightDual_comm`), though not among the monotone maps.
-/

namespace CategoryTheory.Bicategory.SemistrictPrefusionSanity

open SemistrictMonoidal GradedWords

open OrderedMonoidGray (double half)

universe w' w v u

section Dual

/-- The semistrict monoidal 2-category of the monotone maps of the natural numbers: the tensor
product of two maps is their composite, and there is a 1-morphism from `f` to `g` when
`f ≤ g`. -/
abbrev monotoneMaps : SemistrictMonoidal (LocallyDiscrete (ℕ →o ℕ)) :=
  OrderedMonoidGray.semistrict (ℕ →o ℕ)

/-- In the 2-category of the monotone maps of the natural numbers, `g` is a right dual of `f`
exactly when `f` is a lower adjoint of `g`: `f a ≤ b` exactly when `a ≤ g b`. -/
theorem isRightDual_iff_galoisConnection (f g : ℕ →o ℕ) :
    monotoneMaps.IsRightDual ⟨f⟩ ⟨g⟩ ↔ GaloisConnection f g := by
  constructor
  · rintro ⟨e, i, -, -⟩ a b
    have he : f * g ≤ 1 := OrderedMonoidGray.le_of_cell e
    have hi : 1 ≤ g * f := OrderedMonoidGray.le_of_cell i
    exact ⟨fun h => (hi a).trans (g.monotone h), fun h => (f.monotone h).trans (he b)⟩
  · intro h
    have he : f * g ≤ 1 := fun b => h.l_u_le b
    have hi : 1 ≤ g * f := fun a => h.le_u_l a
    exact ⟨OrderedMonoidGray.cell he, OrderedMonoidGray.cell hi,
      ⟨eqToIso (OrderedMonoidGray.cell_eq _ _)⟩, ⟨eqToIso (OrderedMonoidGray.cell_eq _ _)⟩⟩

/-- Halving is a right dual of doubling. -/
theorem isRightDual_double_half :
    monotoneMaps.IsRightDual ⟨double⟩ ⟨half⟩ :=
  (isRightDual_iff_galoisConnection _ _).2 OrderedMonoidGray.galoisConnection_double_half

/-- Doubling is not a right dual of halving: a right dual need not be a left dual. -/
theorem not_isRightDual_half_double :
    ¬monotoneMaps.IsRightDual ⟨half⟩ ⟨double⟩ := fun h =>
  OrderedMonoidGray.not_galoisConnection_half_double
    ((isRightDual_iff_galoisConnection _ _).1 h)

/-- Doubling has no right dual other than halving. -/
theorem eq_half_of_isRightDual_double (g : ℕ →o ℕ)
    (h : monotoneMaps.IsRightDual ⟨double⟩ ⟨g⟩) :
    g = half :=
  OrderHom.ext _ _ (funext fun _ =>
    ((isRightDual_iff_galoisConnection _ _).1 h).u_unique
      OrderedMonoidGray.galoisConnection_double_half (fun _ => rfl))

/-- The constant map `1` has no right dual and is a right dual of no object: it is neither a
lower nor an upper adjoint. -/
theorem not_isRightDual_const (g : ℕ →o ℕ) :
    ¬monotoneMaps.IsRightDual ⟨OrderHom.const ℕ 1⟩ ⟨g⟩ ∧
      ¬monotoneMaps.IsRightDual ⟨g⟩ ⟨OrderHom.const ℕ 1⟩ := by
  constructor
  · intro h
    have h0 := ((isRightDual_iff_galoisConnection _ _).1 h 0 0).2 (Nat.zero_le _)
    exact absurd h0 (by decide)
  · intro h
    have h2 : (2 : ℕ) ≤ 1 := ((isRightDual_iff_galoisConnection _ _).1 h 2 (g 2)).1 le_rfl
    exact absurd h2 (by decide)

/-- In the 2-category of scalars graded by a monoid `Q`, with scalars in which `0 ≠ 1`, an
element `x'` is a right dual of `x` exactly when it is an inverse of `x`.  The composite
1-morphisms of a counit `e` and a unit `i` have the product of the scalars of `e` and `i`, and
this product is `1` only when `e` and `i` are 1-morphisms from the unit object to itself. -/
theorem isRightDual_gradedScalar_iff {Q K : Type} [Monoid Q] [CommMonoidWithZero K]
    [Nontrivial K] (x x' : Q) :
    (GradedScalar.semistrict Q K).IsRightDual ⟨x⟩ ⟨x'⟩ ↔ x * x' = 1 ∧ x' * x = 1 := by
  constructor
  · rintro ⟨e, i, ⟨φ⟩, -⟩
    have h := congrArg GradedScalar.val (GradedScalar.eq_of_iso φ)
    simp only [GradedScalar.val_comp, GradedScalar.val_eqToHom, GradedScalar.val_id,
      GradedScalar.val_tensorLeft, GradedScalar.val_tensorRight, one_mul, mul_one] at h
    have he : GradedScalar.val e ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h
      exact zero_ne_one h
    have hi : GradedScalar.val i ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at h
      exact zero_ne_one h
    refine ⟨?_, ?_⟩
    · by_contra hne
      exact he (GradedScalar.val_eq_zero e fun h' => hne (congrArg GradedScalar.Obj.as h'))
    · by_contra hne
      exact hi (GradedScalar.val_eq_zero i fun h' =>
        hne (congrArg GradedScalar.Obj.as h').symm)
  · rintro ⟨h, h'⟩
    refine ⟨GradedScalar.hom 1 (Or.inl (GradedScalar.Obj.ext h)),
      GradedScalar.hom 1 (Or.inl (GradedScalar.Obj.ext h'.symm)),
      ⟨eqToIso (GradedScalar.hom_ext ?_)⟩, ⟨eqToIso (GradedScalar.hom_ext ?_)⟩⟩
    · simp only [GradedScalar.val_comp, GradedScalar.val_eqToHom, GradedScalar.val_id,
        GradedScalar.val_tensorLeft, GradedScalar.val_tensorRight, GradedScalar.val_hom, one_mul]
    · simp only [GradedScalar.val_comp, GradedScalar.val_eqToHom, GradedScalar.val_id,
        GradedScalar.val_tensorLeft, GradedScalar.val_tensorRight, GradedScalar.val_hom, one_mul]

/-- Among the integers graded by the natural numbers under multiplication there are
1-morphisms `e : 2 ⊗ 3 ⟶ I` and `i : I ⟶ 3 ⊗ 2`, the zero scalars, and there is a 2-morphism
between any two parallel 1-morphisms, again the zero scalar; but `3` is not a right dual of
`2`: for no such pair are the two composite 1-morphisms isomorphic to identities. -/
theorem not_isRightDual_two_three :
    Nonempty ((GradedScalar.semistrict ℕ ℤ).tensorObj ⟨2⟩ ⟨3⟩ ⟶
        (GradedScalar.semistrict ℕ ℤ).tensorUnit) ∧
      Nonempty ((GradedScalar.semistrict ℕ ℤ).tensorUnit ⟶
        (GradedScalar.semistrict ℕ ℤ).tensorObj ⟨3⟩ ⟨2⟩) ∧
      (∀ (x y : GradedScalar.Obj ℕ ℤ) (f g : x ⟶ y), Nonempty (f ⟶ g)) ∧
      ¬(GradedScalar.semistrict ℕ ℤ).IsRightDual ⟨2⟩ ⟨3⟩ :=
  ⟨GradedScalar.nonempty_hom _ _, GradedScalar.nonempty_hom _ _,
    fun _ _ => GradedScalar.nonempty_cell, fun h =>
    absurd ((isRightDual_gradedScalar_iff 2 3).1 h).1 (by decide)⟩

/-- Among the rational numbers graded by the two signs every object is a right dual of
itself. -/
theorem isRightDual_sign (u : ℤˣ) :
    (GradedScalar.semistrict ℤˣ ℚ).IsRightDual ⟨u⟩ ⟨u⟩ :=
  (isRightDual_gradedScalar_iff u u).2 ⟨Int.units_mul_self u, Int.units_mul_self u⟩

/-- With a zero object `0` next to the unit `I` there are a counit `0 ⊗ I ⟶ I` and a unit
`I ⟶ I ⊗ 0` whose first composite is isomorphic to the identity of `0`, but `I` is not a right
dual of `0`, because the second composite is zero and the identity of `I` is not. -/
theorem not_isRightDual_zero_unit :
    (∃ (e : ZeroObject.semistrict.tensorObj (ZeroObject.obj false) (ZeroObject.obj true) ⟶
          ZeroObject.semistrict.tensorUnit)
        (i : ZeroObject.semistrict.tensorUnit ⟶
          ZeroObject.semistrict.tensorObj (ZeroObject.obj true) (ZeroObject.obj false)),
      Nonempty (eqToHom (ZeroObject.semistrict.tensorObj_unit_right _).symm ≫
          (ZeroObject.semistrict.tensorLeft (ZeroObject.obj false)).obj i ≫
          eqToHom (ZeroObject.semistrict.tensorObj_assoc _ _ _).symm ≫
          (ZeroObject.semistrict.tensorRight (ZeroObject.obj false)).obj e ≫
          eqToHom (ZeroObject.semistrict.tensorObj_unit_left _) ≅ 𝟙 (ZeroObject.obj false))) ∧
      ¬ZeroObject.semistrict.IsRightDual (ZeroObject.obj false) (ZeroObject.obj true) := by
  refine ⟨⟨⟨⟨false, rfl⟩⟩, ⟨⟨false, rfl⟩⟩, ⟨eqToIso (ZeroObject.cell_ext ?_)⟩⟩, ?_⟩
  · exact (ZeroObject.val_eq_false_of_source _ rfl).trans rfl
  · rintro ⟨e, i, -, ⟨ψ⟩⟩
    have h := ZeroObject.val_eq_of_iso ψ
    have he : ZeroObject.val e = false := ZeroObject.val_eq_false_of_source e rfl
    simp [ZeroObject.semistrict] at h
    exact Bool.false_ne_true (he.symm.trans h.2.2.2.1)

/-- In the same 2-category the second composite alone does not make `0` a right dual of `I`: it
is isomorphic to the identity of `0`, but the first composite is zero on `I`. -/
theorem not_isRightDual_unit_zero :
    (∃ (e : ZeroObject.semistrict.tensorObj (ZeroObject.obj true) (ZeroObject.obj false) ⟶
          ZeroObject.semistrict.tensorUnit)
        (i : ZeroObject.semistrict.tensorUnit ⟶
          ZeroObject.semistrict.tensorObj (ZeroObject.obj false) (ZeroObject.obj true)),
      Nonempty (𝟙 (ZeroObject.obj false) ≅
          eqToHom (ZeroObject.semistrict.tensorObj_unit_left _).symm ≫
          (ZeroObject.semistrict.tensorRight (ZeroObject.obj false)).obj i ≫
          eqToHom (ZeroObject.semistrict.tensorObj_assoc _ _ _) ≫
          (ZeroObject.semistrict.tensorLeft (ZeroObject.obj false)).obj e ≫
          eqToHom (ZeroObject.semistrict.tensorObj_unit_right _))) ∧
      ¬ZeroObject.semistrict.IsRightDual (ZeroObject.obj true) (ZeroObject.obj false) := by
  refine ⟨⟨⟨⟨false, rfl⟩⟩, ⟨⟨false, rfl⟩⟩, ⟨eqToIso (ZeroObject.cell_ext ?_)⟩⟩, ?_⟩
  · exact (ZeroObject.val_eq_false_of_source _ rfl).symm
  · rintro ⟨e, i, ⟨φ⟩, -⟩
    have h := ZeroObject.val_eq_of_iso φ
    have he : ZeroObject.val e = false := ZeroObject.val_eq_false_of_source e rfl
    simp [ZeroObject.semistrict] at h
    exact Bool.false_ne_true (he.symm.trans ((Bool.and_true _).symm.trans h.2.2.2.1))

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- The unit object of a semistrict monoidal 2-category is a right dual of itself. -/
theorem isRightDual_tensorUnit (M : SemistrictMonoidal B) :
    M.IsRightDual M.tensorUnit M.tensorUnit := by
  refine ⟨eqToHom (M.tensorObj_unit_left _), eqToHom (M.tensorObj_unit_left _).symm,
    ⟨eqToIso ?_⟩, ⟨eqToIso ?_⟩⟩
  · rw [tensorLeft_eqToHom, tensorRight_eqToHom]
    simp
  · rw [tensorLeft_eqToHom, tensorRight_eqToHom]
    simp

end Dual

section Prefusion

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type} [DecidableEq G] [AddCommGroup G] {k : Type} [Field k]

/-- The 2-category of words of graded finite sets over a finite group is a prefusion
2-category. -/
theorem isPrefusion_words [Fintype G] (c : Bichar G k) : (semistrict c).IsPrefusion k where
  locallyLinear := locallyLinear_deloop G k
  isPresemisimple := isPresemisimple_deloop G k
  isFiniteSemisimpleCategory := isFiniteSemisimpleCategory_deloop G k
  finite_simple := finite_simple_deloop G k
  tensorLeft_map_add := fun _ _ _ _ _ _ _ => rfl
  tensorLeft_map_smul := fun _ _ _ _ _ _ _ => rfl
  tensorRight_map_add := fun _ _ _ _ _ _ _ => rfl
  tensorRight_map_smul := fun _ _ _ _ _ _ _ => rfl
  exists_isRightDual := fun A => ⟨A, (Word.nil : Word G k), (Word.nil : Word G k),
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
  exists_isLeftDual := fun A => ⟨A, (Word.nil : Word G k), (Word.nil : Word G k),
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
  isSimple_tensorUnit := isSimple_deloop _

/-- The 2-category of words of finite sets graded by the integers is not a prefusion
2-category: the lines of the integers are infinitely many simple 1-morphisms, no two of them
isomorphic. -/
theorem not_isPrefusion_int (c : Bichar ℤ k) : ¬(semistrict c).IsPrefusion k := by
  intro h
  have hfin := (h.isFiniteSemisimpleCategory (MonoidalSingleObj.star (Word ℤ k))
    (MonoidalSingleObj.star (Word ℤ k))).finite_simpleClasses
  let F : ℤ → {x : _root_.Quotient (isIsomorphicSetoid (Word ℤ k)) // Simple x.out} := fun n =>
    ⟨_root_.Quotient.mk _ (line n), by
      obtain ⟨e⟩ : Nonempty ((_root_.Quotient.mk (isIsomorphicSetoid (Word ℤ k)) (line n)).out ≅
          line n) := _root_.Quotient.mk_out (s := isIsomorphicSetoid (Word ℤ k)) (line n)
      have := simple_line (k := k) n
      exact Simple.of_iso e⟩
  have hF : Function.Injective F := fun m n hmn => by
    obtain ⟨e⟩ : Nonempty ((line m : Word ℤ k) ≅ line n) :=
      _root_.Quotient.exact (congrArg Subtype.val hmn)
    exact eq_of_line_iso_line e
  have : Finite ℤ := Finite.of_injective F hF
  exact not_finite ℤ

/-- An object whose label times the label of `A'` is not `1` does not have `A'` as a right
dual: the counit would be a zero 1-morphism. -/
theorem not_isRightDual_copies {Q R : Type} [Monoid Q] [MulOneClass R] {φ : Q →* R}
    (b : Bichar G k) {A A' : Copies G k φ} (h : φ (A.as * A'.as) ≠ φ 1) :
    ¬(Copies.semistrict φ b).IsRightDual A A' := by
  rintro ⟨e, i, ⟨ψ⟩, -⟩
  have he : Limits.IsZero e.obj := e.isZero h
  have hz : Limits.IsZero (Word.nil : Word G k) := by
    refine Limits.IsZero.of_iso ?_ (show (Word.nil : Word G k) ≅ _ from
      ⟨ψ.inv, ψ.hom, ψ.inv_hom_id, ψ.hom_inv_id⟩)
    simp only [Copies.comp_obj, Copies.eqToHom_obj]
    exact isZero_append_right _ (isZero_append_right _ (isZero_append_right _
      (isZero_append_left _ he)))
  exact Copies.not_isZero_id A ((Copies.isZero_iff _).2 hz)

/-- In the copies of the 2-category of words indexed by `{0, 1}` under multiplication every
1-morphism has adjoints and every object is simple, but the object `0` has no dual, so this is
not a prefusion 2-category. -/
theorem not_isPrefusion_zero_one :
    ¬(Copies.semistrict (G := PUnit.{1}) (MonoidHom.id (ZMod 2))
      (Bichar.trivial PUnit.{1} k)).IsPrefusion k := by
  intro h
  obtain ⟨A', hA⟩ := h.exists_isRightDual ⟨0⟩
  exact not_isRightDual_copies _ (by simp) hA

/-- The copies of the 2-category of words indexed by the group of the integers, the 2-vector
spaces graded by the integers, have infinitely many classes of simple objects, so they are not a
prefusion 2-category. -/
theorem not_isPrefusion_graded_int :
    ¬(Copies.semistrict (G := PUnit.{1}) (MonoidHom.id (Multiplicative ℤ))
      (Bichar.trivial PUnit.{1} k)).IsPrefusion k := fun h =>
  Copies.not_finite_simple (φ := (MonoidHom.id (Multiplicative ℤ) : _ → _))
    (by rw [MonoidHom.coe_id, Set.range_id]; exact Set.infinite_univ) h.finite_simple

/-- Over the complex numbers there are two copies of the 2-category of words in which `A ⊗ -`
conjugates the entries of the matrices for the objects `A` of the second copy. So `A ⊗ -` is
additive in the 2-morphisms but not linear, and this is not a prefusion 2-category. -/
theorem not_isPrefusion_conjugate : ¬Copies.conjugate.IsPrefusion ℂ := fun h =>
  let ⟨A, _, r, hne⟩ := Copies.exists_conjugate_tensorLeft_map_smul_ne
  hne (h.tensorLeft_map_smul A r _)

/-- The monoidal 2-category with one object, one 1-morphism and one 2-morphism is presemisimple,
has finitely many classes of simple objects and has duals, but it is not a prefusion 2-category:
its unit is a zero object. -/
theorem not_isPrefusion_punit :
    letI := OrderedMonoidGray.punitPreadditiveHom
    letI := OrderedMonoidGray.punitLinearHom k
    haveI := OrderedMonoidGray.punit_locallyLinear k
    Presemisimple k (LocallyDiscrete PUnit.{1}) ∧
      (∀ A B : LocallyDiscrete PUnit.{1}, IsFiniteSemisimpleCategory (A ⟶ B) k) ∧
      Finite (Quot fun X Y : {X : LocallyDiscrete PUnit.{1} // IsSimple X} =>
        Nonempty (Bicategory.Equivalence X.1 Y.1)) ∧
      (∀ A B : LocallyDiscrete PUnit.{1}, OrderedMonoidGray.punitSemistrict.IsRightDual A B) ∧
      ¬OrderedMonoidGray.punitSemistrict.IsPrefusion k :=
  letI := OrderedMonoidGray.punitPreadditiveHom
  letI := OrderedMonoidGray.punitLinearHom k
  haveI := OrderedMonoidGray.punit_locallyLinear k
  ⟨OrderedMonoidGray.punit_isPresemisimple k,
    OrderedMonoidGray.punit_isFiniteSemisimpleCategory k, OrderedMonoidGray.punit_finite_simple,
    fun _ _ => ⟨OrderedMonoidGray.cell le_rfl, OrderedMonoidGray.cell le_rfl,
      ⟨eqToIso (OrderedMonoidGray.cell_eq _ _)⟩, ⟨eqToIso (OrderedMonoidGray.cell_eq _ _)⟩⟩,
    fun h => OrderedMonoidGray.punit_not_isSimple _ h.isSimple_tensorUnit⟩

end Prefusion

section EndUnit

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {k : Type w'} [Field k]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  {M : SemistrictMonoidal B} (h : M.IsPrefusion k)

/-- The inverse of the identification of the 2-endomorphisms of the identity of the unit object
with the field sends a scalar `r` to `r • 𝟙`. -/
theorem endUnitEquiv_symm_apply (r : k) :
    h.endUnitEquiv.symm r = r • 𝟙 (𝟙 M.tensorUnit) := by
  change (algebraMap k (End (𝟙 M.tensorUnit))) r = _
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

/-- The inverse of the identification is the structure map of the algebra of the
2-endomorphisms of the identity of the unit object. -/
theorem endUnitEquiv_symm_toAlgHom :
    (h.endUnitEquiv.symm : k →ₐ[k] End (𝟙 M.tensorUnit)) = Algebra.ofId k _ :=
  rfl

/-- The identification sends the 2-morphism `r • 𝟙` to the scalar `r`. -/
theorem endUnitEquiv_smul_id (r : k) : h.endUnitEquiv (r • 𝟙 (𝟙 M.tensorUnit)) = r := by
  rw [← endUnitEquiv_symm_apply h, AlgEquiv.apply_symm_apply]

/-- Every 2-endomorphism of the identity of the unit object is the multiple of the identity
2-morphism by its scalar. -/
theorem eq_endUnitEquiv_smul_id (φ : End (𝟙 M.tensorUnit)) :
    φ = h.endUnitEquiv φ • 𝟙 (𝟙 M.tensorUnit) := by
  rw [← endUnitEquiv_symm_apply h, AlgEquiv.symm_apply_apply]

/-- The identification sends the composite of two 2-endomorphisms to the product of their
scalars. -/
theorem endUnitEquiv_comp (φ ψ : End (𝟙 M.tensorUnit)) :
    h.endUnitEquiv (φ ≫ ψ) = h.endUnitEquiv φ * h.endUnitEquiv ψ := by
  rw [mul_comm]
  exact map_mul h.endUnitEquiv ψ φ

/-- The identification is the only isomorphism of algebras from the 2-endomorphisms of the
identity of the unit object to the field. -/
theorem eq_endUnitEquiv (e : End (𝟙 M.tensorUnit) ≃ₐ[k] k) : e = h.endUnitEquiv := by
  ext φ
  conv_lhs => rw [eq_endUnitEquiv_smul_id h φ]
  rw [map_smul]
  change _ • e 1 = _
  rw [map_one, smul_eq_mul, mul_one]

end EndUnit

section Dimension

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {k : Type w'} [Field k]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  {M : SemistrictMonoidal B} (h : M.IsPrefusion k) {P : M.PlanarPivotal} (V : Pivotal P)

/-- The dimension of a 1-morphism is the trace pairing of its identity 2-morphism with
itself. -/
theorem dim_eq_tracePairing {A X : B} (f : A ⟶ X) :
    h.dim V f = h.tracePairing V f f (𝟙 f) (𝟙 f) := by
  change _ = h.endUnitEquiv (V.backTrace (𝟙 f ≫ 𝟙 f))
  rw [Category.comp_id]
  rfl

/-- The trace pairing with an identity 2-morphism is the trace: the scalar of the back
2-spherical trace. -/
theorem tracePairing_id {A X : B} (f : A ⟶ X) (α : f ⟶ f) :
    h.tracePairing V f f α (𝟙 f) = h.endUnitEquiv (V.backTrace α) := by
  change h.endUnitEquiv (V.backTrace (𝟙 f ≫ α)) = _
  rw [Category.id_comp]

/-- In a spherical 2-category the dimension of a 1-morphism is also the scalar of the front
2-spherical trace of its identity 2-morphism: the choice of the back trace in the definition
does not matter. -/
theorem dim_eq_frontTrace (hV : V.IsSpherical) {A X : B} (f : A ⟶ X) :
    h.dim V f = h.endUnitEquiv (V.frontTrace (𝟙 f)) := by
  rw [hV.frontTrace_eq_backTrace]
  rfl

/-- In a spherical 2-category the dimension of an object is also the scalar of the front
2-spherical trace of the identity 2-morphism of its identity 1-morphism. -/
theorem objDim_eq_frontTrace (hV : V.IsSpherical) (A : B) :
    h.objDim V A = h.endUnitEquiv (V.frontTrace (𝟙 (𝟙 A))) :=
  dim_eq_frontTrace h V hV (𝟙 A)

/-- In a spherical 2-category the trace pairing is also the scalar of the front 2-spherical
trace of the composite: the choice of the back trace in the definition does not matter. -/
theorem tracePairing_eq_frontTrace (hV : V.IsSpherical) {A X : B} (f g : A ⟶ X) (α : f ⟶ g)
    (β : g ⟶ f) : h.tracePairing V f g α β = h.endUnitEquiv (V.frontTrace (β ≫ α)) := by
  rw [hV.frontTrace_eq_backTrace]
  rfl

/-- The unit object has dimension `1`. -/
theorem objDim_unit : h.objDim V M.tensorUnit = 1 :=
  h.objDim_tensorUnit V

/-- The dimension of objects is multiplicative under the tensor product. -/
theorem objDim_mul (A X : B) :
    h.objDim V (M.tensorObj A X) = h.objDim V A * h.objDim V X :=
  h.objDim_tensorObj V A X

/-- In a spherical 2-category an object and its dual have the same dimension. -/
theorem objDim_dual (hV : V.IsSpherical) (A : B) :
    h.objDim V (V.dualObj A) = h.objDim V A :=
  h.objDim_dualObj V hV A

/-- The dimension of a simple object is not zero. -/
theorem objDim_simple_ne_zero (A : {A : B // IsSimple A}) : h.objDim V A.1 ≠ 0 :=
  h.objDim_ne_zero V A.2

/-- In characteristic zero the quotients `dim X / d X` over one simple object `X` of each class
sum to the dimension of the underlying 2-category, the sum over components of the inverse
dimensions of the categories of endomorphisms (proof of Corollary B.5 of Douglas and Reutter):
dividing by `d X`, which has the factor `n`, counts each component once. -/
theorem sum_objDim_div_simpleDim [CharZero k] {ι : Type*} [Fintype ι]
    (s : ι → {X : B // IsSimple X})
    (hinj : ∀ i j, Nonempty (Bicategory.Equivalence (s i).1 (s j).1) → i = j)
    (hsurj : ∀ X : {X : B // IsSimple X}, ∃ i, Nonempty (Bicategory.Equivalence X.1 (s i).1)) :
    ∑ i, h.objDim V (s i).1 / h.simpleDim V (s i) = Bicategory.dim B k :=
  h.sum_objDim_div_simpleDim V s hinj hsurj

/-- The quotient `dim X / d X` loses the dimension of `X` altogether (Corollary B.5 of Douglas and
Reutter): it is the inverse of the dimension of the category of endomorphisms of `X` times the
number of classes in the component of `X`. -/
theorem objDim_div_simpleDim (X : {X : B // IsSimple X}) :
    h.objDim V X.1 / h.simpleDim V X =
      (homDim k X.1 X.1 * (numSimpleClassesInComponent X : k))⁻¹ := by
  rw [IsPrefusion.simpleDim, mul_assoc, div_mul_eq_div_div, div_div,
    div_mul_cancel_left₀ (h.objDim_ne_zero V X.2)]

/-- Isomorphic 1-morphisms have the same dimension. -/
theorem dim_congr {A X : B} {f g : A ⟶ X} (e : f ≅ g) : h.dim V f = h.dim V g := by
  change h.endUnitEquiv (V.backTrace (𝟙 f)) = h.endUnitEquiv (V.backTrace (𝟙 g))
  rw [← e.hom_inv_id, V.backTrace_comp_comm, e.inv_hom_id]

/-- The dimension of a simple 1-morphism is not zero. -/
theorem dim_simple_ne_zero {A X : B} (f : A ⟶ X) [Simple f] : h.dim V f ≠ 0 :=
  h.dim_ne_zero V f

/-- The trace pairing is symmetric: `⟨α, β⟩ = ⟨β, α⟩`. -/
theorem tracePairing_symm {A X : B} (f g : A ⟶ X) (α : f ⟶ g) (β : g ⟶ f) :
    h.tracePairing V f g α β = h.tracePairing V g f β α :=
  h.tracePairing_comm V f g α β

end Dimension

section Words

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type} [DecidableEq G] [AddCommGroup G] {k : Type} [Field k] [IsAlgClosed k]
  (c : Bichar G k) (h : (semistrict c).IsPrefusion k)

/-- In the 2-category of words the 2-endomorphisms of the identity of the unit object are the
matrices with one entry, and the identification with the field takes the entry. -/
theorem endUnitEquiv_words (φ : End (𝟙 (semistrict c).tensorUnit)) :
    h.endUnitEquiv φ = φ.toFun [] [] := by
  conv_rhs => rw [eq_endUnitEquiv_smul_id h φ]
  change _ = h.endUnitEquiv φ *
    (𝟙 (Word.nil : Word G k) : (Word.nil : Word G k) ⟶ Word.nil).toFun [] []
  rw [id_toFun, if_pos ⟨rfl, (Ix_nil_eq (G := G)).symm ▸ Finset.mem_singleton_self _⟩, mul_one]

/-- In the pivotal 2-category of words the scalar of the back 2-spherical trace of a
2-endomorphism of a word is the trace of its matrix. -/
theorem endUnitEquiv_backTrace_words {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    h.endUnitEquiv ((pivotal c).backTrace α) = Hom.trace (l := f) α := by
  rw [endUnitEquiv_words]
  exact toFun_backTrace_apply c α

/-- The dimension of a word is the number of its multi-indices. -/
theorem dim_words {A X : Deloop G k} (f : A ⟶ X) :
    h.dim (pivotal c) f = ((Ix (Word.letters f)).card : k) := by
  change h.endUnitEquiv ((pivotal c).backTrace (𝟙 f)) = _
  rw [endUnitEquiv_backTrace_words]
  exact trace_id _

/-- The lines have dimension `1`. -/
theorem dim_line (g : G) :
    h.dim (pivotal c) (A := MonoidalSingleObj.star _) (X := MonoidalSingleObj.star _)
      (line g : Word G k) = 1 := by
  rw [dim_words, Ix_line, Finset.card_singleton, Nat.cast_one]

/-- The zero word has dimension `0`. -/
theorem dim_zero :
    h.dim (pivotal c) (A := MonoidalSingleObj.star _) (X := MonoidalSingleObj.star _)
      (Word.of [∅] : Word G k) = 0 := by
  rw [dim_words]
  change ((Ix ([∅] : List (Finset (G × ℕ)))).card : k) = 0
  simp [Ix]

/-- The dimension of a composite of words is the product of their dimensions. -/
theorem dim_comp_words {A X Y : Deloop G k} (f : A ⟶ X) (g : X ⟶ Y) :
    h.dim (pivotal c) (f ≫ g) = h.dim (pivotal c) f * h.dim (pivotal c) g := by
  rw [dim_words, dim_words, dim_words, ← trace_id, ← trace_id, ← trace_id, ← trace_tensorHom]
  exact congrArg Hom.trace ((tensorHom_eq _ _).trans (tensorHom_id_id _ _)).symm

/-- The only object of the 2-category of words has dimension `1`. -/
theorem objDim_words (A : Deloop G k) : h.objDim (pivotal c) A = 1 := by
  change h.dim (pivotal c) (𝟙 A) = 1
  rw [dim_words]
  change ((Ix ([] : List (Finset (G × ℕ)))).card : k) = 1
  rw [Ix_nil_eq, Finset.card_singleton, Nat.cast_one]

/-- The abbreviated dimension of the only object of the 2-category of words of finite sets
graded by a finite group `G` is `|G|`: the object has dimension `1`, its category of
1-endomorphisms has dimension `|G|`, and its component contains one class of simple
objects. -/
theorem simpleDim_words [Fintype G] (X : {X : Deloop G k // IsSimple X}) :
    h.simpleDim (pivotal c) X = (Fintype.card G : k) := by
  change h.objDim (pivotal c) X.1 * homDim k X.1 X.1 * (numSimpleClassesInComponent X : k) = _
  rw [objDim_words, homDim_deloop, numSimpleClassesInComponent_deloop, Nat.cast_one, one_mul,
    mul_one]

/-- The dimension of the only object of the 2-category of words is recovered from the squared
dimensions of its simple 1-endomorphisms, the lines, divided by the abbreviated dimension
(Corollary B.4 of Douglas and Reutter).  The abbreviated dimension therefore contains the
dimension of the category of 1-endomorphisms as a factor and not as a divisor. -/
theorem sum_sq_dim_div_simpleDim_words [Fintype G] [CharZero k]
    (X : {X : Deloop G k // IsSimple X}) :
    ∑ g : G, h.dim (pivotal c) (A := MonoidalSingleObj.star _) (X := MonoidalSingleObj.star _)
        (line g : Word G k) ^ 2 / h.simpleDim (pivotal c) X = h.objDim (pivotal c) X.1 := by
  simp only [dim_line, simpleDim_words, objDim_words, one_pow, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  field_simp

/-- The trace pairing of two morphisms of words in opposite directions is the trace of the
product of their matrices. -/
theorem tracePairing_words {A X : Deloop G k} (f g : A ⟶ X) (α : f ⟶ g) (β : g ⟶ f) :
    h.tracePairing (pivotal c) f g α β =
      ∑ x ∈ Ix (Word.letters g), ∑ y ∈ Ix (Word.letters f), β.toFun x y * α.toFun y x := by
  change h.endUnitEquiv ((pivotal c).backTrace (β ≫ α)) = _
  rw [endUnitEquiv_backTrace_words]
  rfl

/-- The trace pairing of the 2-category of words is symmetric. -/
theorem tracePairing_symm_words {A X : Deloop G k} (f g : A ⟶ X) (α : f ⟶ g) (β : g ⟶ f) :
    h.tracePairing (pivotal c) f g α β = h.tracePairing (pivotal c) g f β α := by
  change h.endUnitEquiv ((pivotal c).backTrace (β ≫ α)) =
    h.endUnitEquiv ((pivotal c).backTrace (α ≫ β))
  rw [endUnitEquiv_backTrace_words, endUnitEquiv_backTrace_words]
  exact trace_comp_comm (l := g) (l' := f) β α

/-- The trace pairing of the 2-category of words is nondegenerate: a morphism of words whose
pairing with every morphism in the opposite direction is zero is zero. -/
theorem eq_zero_of_tracePairing_words {A X : Deloop G k} (f g : A ⟶ X) (α : f ⟶ g)
    (hα : ∀ β : g ⟶ f, h.tracePairing (pivotal c) f g α β = 0) : α = 0 := by
  apply hom_ext_valid
  intro y hy x hx
  rw [zero_toFun]
  by_cases hdeg : deg y = deg x
  · let β : (g : Word G k) ⟶ f :=
      { toFun := fun u v => if u = x ∧ v = y then 1 else 0
        supp := fun u v huv => by
          have huv' : u = x ∧ v = y := by
            by_contra hn
            exact huv (if_neg hn)
          rw [huv'.1, huv'.2]
          exact ⟨hx, hy, hdeg.symm⟩ }
    have hβ := hα β
    rw [tracePairing_words, Finset.sum_eq_single x, Finset.sum_eq_single y] at hβ
    · change (if x = x ∧ y = y then (1 : k) else 0) * α.toFun y x = 0 at hβ
      rwa [if_pos ⟨rfl, rfl⟩, one_mul] at hβ
    · intro y' _ hne
      change (if x = x ∧ y' = y then (1 : k) else 0) * α.toFun y' x = 0
      rw [if_neg fun h' => hne h'.2, zero_mul]
    · intro h'
      exact absurd hy h'
    · intro x' _ hne
      refine Finset.sum_eq_zero fun y' _ => ?_
      change (if x' = x ∧ y' = y then (1 : k) else 0) * α.toFun y' x' = 0
      rw [if_neg fun h' => hne h'.1, zero_mul]
    · intro h'
      exact absurd hx h'
  · exact Hom.eq_zero_of_deg_ne α hdeg

end Words

section Pauli

/-- For a finite group of degrees the 2-category of words with two Pauli involutions is a
prefusion 2-category: every object is simple and is its own dual. -/
theorem isPrefusion_pauli {G : Type} [DecidableEq G] [AddCommGroup G] [Finite G] {k : Type}
    [Field k] [CharZero k] (b : Bichar G k) : (Pauli.semistrict b).IsPrefusion k where
  locallyLinear := Pauli.locallyLinear
  isPresemisimple := Pauli.isPresemisimple
  isFiniteSemisimpleCategory := Pauli.isFiniteSemisimpleCategory
  finite_simple := Pauli.finite_simple
  tensorLeft_map_add := fun _ _ _ _ _ _ _ => rfl
  tensorLeft_map_smul := fun _ _ _ _ _ _ _ => rfl
  tensorRight_map_add := fun _ _ _ _ _ _ _ => rfl
  tensorRight_map_smul := fun _ _ _ _ _ _ _ => rfl
  exists_isRightDual := fun A =>
    ⟨A, Pauli.ev b A, Pauli.coev b A, ⟨Pauli.cuspC b A⟩, ⟨Pauli.cuspD b A⟩⟩
  exists_isLeftDual := fun A =>
    ⟨A, Pauli.ev b A, Pauli.coev b A, ⟨Pauli.cuspC b A⟩, ⟨Pauli.cuspD b A⟩⟩
  isSimple_tensorUnit := Pauli.isSimple _

variable {G : Type} [DecidableEq G] [AddCommGroup G] {k : Type} [Field k] [IsAlgClosed k]
  (b : Bichar G k) (χ : AddChar (ZMod 8 × ZMod 2) k)

/-- An object of the 2-category of words with two Pauli involutions has the dimension
`χ (2 X) ^ 2`. -/
theorem objDim_pauli (h : (Pauli.semistrict b).IsPrefusion k) (X : Pauli G k) :
    h.objDim (Pauli.pivotal b χ) X = χ (X.as + X.as) ^ 2 := by
  change h.endUnitEquiv ((Pauli.pivotal b χ).backTrace (𝟙 (𝟙 X))) = _
  rw [Pauli.backTrace_id_id, endUnitEquiv_smul_id, sq]

/-- The abbreviated dimension of an object of the 2-category of words with two Pauli involutions
is the product of its dimension `χ (2 X) ^ 2`, the dimension `4 |G|` of its category of
1-endomorphisms and the number `2` of classes of simple objects in its component. -/
theorem simpleDim_pauli {G : Type} [DecidableEq G] [AddCommGroup G] [Fintype G] {k : Type}
    [Field k] [IsAlgClosed k] [CharZero k] (b : Bichar G k)
    (χ : AddChar (ZMod 8 × ZMod 2) k) (h : (Pauli.semistrict b).IsPrefusion k)
    (X : {X : Pauli G k // IsSimple X}) :
    h.simpleDim (Pauli.pivotal b χ) X =
      χ (X.1.as + X.1.as) ^ 2 * (8 * (Fintype.card G : k)) := by
  change h.objDim (Pauli.pivotal b χ) X.1 * homDim k X.1 X.1 *
    (numSimpleClassesInComponent X : k) = _
  rw [objDim_pauli, Pauli.homDim_self, Pauli.numSimpleClassesInComponent_eq]
  push_cast
  ring

variable [Fintype G] [CharZero k] (h : (Pauli.semistrict b).IsPrefusion k)

/-- For a suitable character the pivotal structure is spherical and, in either component, an
object of odd class has dimension `-1` and abbreviated dimension `-8 |G|`, with `4 |G|` as the
dimension of its category of 1-endomorphisms and `2` classes of simple objects in its component,
out of `4`. -/
theorem exists_simpleDim_pauli_neg :
    ∃ χ : AddChar (ZMod 8 × ZMod 2) k, (Pauli.pivotal b χ).IsSpherical ∧
      ∀ X : {X : Pauli G k // IsSimple X}, X.1.as.1 = 1 →
        h.objDim (Pauli.pivotal b χ) X.1 = -1 ∧ homDim k X.1 X.1 = 4 * (Fintype.card G : k) ∧
        numSimpleClassesInComponent X = 2 ∧
        Nat.card (Quot fun X Y : {X : Pauli G k // IsSimple X} =>
          Nonempty (Bicategory.Equivalence X.1 Y.1)) = 4 ∧
        h.simpleDim (Pauli.pivotal b χ) X = -(8 * (Fintype.card G : k)) := by
  obtain ⟨χ, hχ⟩ := Pauli.exists_char (k := k)
  refine ⟨χ, Pauli.isSpherical b χ, fun X hX => ?_⟩
  have h2 : ∀ x : ZMod 8 × ZMod 2, x.1 = 1 → x + x = (1, 0) + (1, 0) := by decide
  have hd : χ (X.1.as + X.1.as) ^ 2 = -1 := by
    rw [h2 _ hX, AddChar.map_add_eq_mul, ← hχ]
    ring
  refine ⟨(objDim_pauli b χ h X.1).trans hd, Pauli.homDim_self _,
    Pauli.numSimpleClassesInComponent_eq X, Pauli.natCard_simpleClasses, ?_⟩
  rw [simpleDim_pauli, hd, neg_one_mul]

/-- The unit object, of class `0`, has abbreviated dimension `8 |G|`. -/
theorem simpleDim_pauli_unit (X : {X : Pauli G k // IsSimple X})
    (hX : X.1 = (Pauli.semistrict b).tensorUnit) :
    h.simpleDim (Pauli.pivotal b χ) X = 8 * (Fintype.card G : k) := by
  rw [simpleDim_pauli, hX]
  change χ (0 + 0) ^ 2 * _ = _
  rw [add_zero, AddChar.map_zero_eq_one, one_pow, one_mul]

include b in
/-- The 2-category of words with two Pauli involutions has two components, each with two
classes of simple objects whose categories of endomorphisms have dimension `4 |G|`, so its
dimension is `1 / (2 |G|)`: the four quotients `dim X / d X` are each `1 / (8 |G|)`. -/
theorem dim_pauli : Bicategory.dim (Pauli G k) k = (2 * (Fintype.card G : k))⁻¹ := by
  classical
  have h := isPrefusion_pauli (k := k) b
  obtain ⟨χ, hχ⟩ := Pauli.exists_char (k := k)
  let R := fun X Y : {X : Pauli G k // IsSimple X} =>
    Nonempty (Bicategory.Equivalence X.1 Y.1)
  have hR : _root_.Equivalence R :=
    equivalence_nonempty_equivalence fun X : {X : Pauli G k // IsSimple X} => X.1
  have : Finite (Quot R) := h.finite_simple
  have := Fintype.ofFinite (Quot R)
  have hsum := h.sum_objDim_div_simpleDim (Pauli.pivotal b χ) (fun q : Quot R => q.out)
    (fun q q' he => by rw [← Quot.out_eq q, ← Quot.out_eq q']; exact Quot.sound he)
    (fun X => ⟨Quot.mk R X, hR.eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq (Quot.mk R X)).symm)⟩)
  rw [← hsum]
  have hterm : ∀ X : {X : Pauli G k // IsSimple X}, h.objDim (Pauli.pivotal b χ) X.1 /
      h.simpleDim (Pauli.pivotal b χ) X = (8 * (Fintype.card G : k))⁻¹ := fun X => by
    have hne := h.objDim_ne_zero (Pauli.pivotal b χ) X.2
    rw [objDim_pauli] at hne
    rw [simpleDim_pauli, objDim_pauli, div_mul_eq_div_div, div_self hne, one_div]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card (α := Quot R),
    Pauli.natCard_simpleClasses, R]
  rw [nsmul_eq_mul]
  field_simp
  norm_num

end Pauli

section LeftDual

/-- In a prefusion 2-category right duals and left duals are the same, since its 1-morphisms have
adjoints. -/
theorem isRightDual_comm {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {k : Type w'}
    [Field k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    {M : SemistrictMonoidal B} (h : M.IsPrefusion k) {A A' : B} :
    M.IsRightDual A A' ↔ M.IsRightDual A' A :=
  have hadj := fun {a b : B} (f : a ⟶ b) => (h.isPresemisimple.2.1 f).1
  ⟨.symm hadj, .symm hadj⟩

end LeftDual

end CategoryTheory.Bicategory.SemistrictPrefusionSanity
