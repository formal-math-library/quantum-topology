import Canon.Algebra.TwoElementSet.Functor
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Logic.Equiv.Bool

/-!
# Tests for the functor from two-element sets to infinite cyclic groups
-/

namespace TwoElementSet.FunctorSanity

open CategoryTheory

universe u

/-- A type with two members as an object of the groupoid of two-element sets. -/
def obj (S : Type u) (h : Nat.card S = 2) : TwoElementSetGroupoid.{u} :=
  ⟨⟨S, h⟩⟩

/-- A bijection as a morphism of two-element sets. -/
def hom {S T : TwoElementSetGroupoid.{u}} (e : S.of.obj ≃ T.of.obj) : S ⟶ T :=
  ⟨ObjectProperty.isoMk _ e.toIso⟩

@[simp]
theorem toEquiv_hom {S T : TwoElementSetGroupoid.{u}} (e : S.of.obj ≃ T.of.obj)
    (s : S.of.obj) : TwoElementSetGroupoid.toEquiv (hom e) s = e s :=
  rfl

theorem eq_or_eq {S : Type u} (h : Nat.card S = 2) {s t : S} (hst : s ≠ t) (x : S) :
    x = s ∨ x = t := by
  obtain ⟨a, b, -, hab⟩ := Nat.card_eq_two_iff.1 h
  have mem : ∀ y : S, y = a ∨ y = b := fun y => by
    have : y ∈ ({a, b} : Set S) := hab ▸ Set.mem_univ y
    simpa using this
  rcases mem s with rfl | rfl <;> rcases mem t with rfl | rfl <;> rcases mem x with rfl | rfl <;>
    simp_all

/-- The two members give opposite generators. -/
theorem generator_eq_neg (S : TwoElementSetGroupoid.{u}) {s t : S.of.obj} (hst : s ≠ t) :
    (cyclicGroup.of t : cyclicGroupFunctor.obj S) = -(cyclicGroup.of s) := by
  have h : (cyclicGroup.of s + cyclicGroup.of t : cyclicGroup S.of.obj) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨s, t, hst, rfl⟩)
  exact (neg_eq_of_add_eq_zero_right h).symm

open Classical in
/-- The group of every two-element set is infinite cyclic: it is identified with `ℤ`, a chosen
member going to `1` and the other one to `-1`. -/
theorem exists_equiv_int (S : TwoElementSetGroupoid.{u}) (s : S.of.obj) :
    ∃ φ : cyclicGroupFunctor.obj S ≃+ ℤ, φ (cyclicGroup.of s) = 1 ∧
      ∀ t, t ≠ s → φ (cyclicGroup.of t) = -1 := by
  let f : cyclicGroup S.of.obj →+ ℤ := QuotientAddGroup.lift (relations S.of.obj)
    (Finsupp.liftAddHom fun x => zmultiplesHom ℤ (if x = s then (1 : ℤ) else -1)) <| by
      rw [relations, AddSubgroup.closure_le]
      rintro x ⟨a, b, hab, rfl⟩
      rcases eq_or_eq S.of.property hab s with h | h <;>
        simp [h, hab, hab.symm]
  have hof : ∀ x, f (cyclicGroup.of x) = if x = s then (1 : ℤ) else -1 := fun x => by
    change Finsupp.liftAddHom (fun x => zmultiplesHom ℤ (if x = s then (1 : ℤ) else -1))
      (Finsupp.single x 1) = _
    simp
  let φ : cyclicGroup S.of.obj ≃+ ℤ := AddMonoidHom.toAddEquiv f
    (zmultiplesHom (cyclicGroup S.of.obj) (cyclicGroup.of s))
    (cyclicGroup.hom_ext fun t => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, zmultiplesHom_apply, hof]
      by_cases h : t = s
      · rw [if_pos h, h, one_zsmul]
      · rw [if_neg h, neg_one_zsmul]
        exact (generator_eq_neg S (Ne.symm h)).symm)
    (AddMonoidHom.ext_int (by simp [hof]))
  exact ⟨φ, (hof s).trans (if_pos rfl), fun t ht => (hof t).trans (if_neg ht)⟩

/-- Every group in the image is a copy of `ℤ`. -/
theorem nonempty_equiv_int (S : TwoElementSetGroupoid.{u}) :
    Nonempty (cyclicGroupFunctor.obj S ≃+ ℤ) := by
  obtain ⟨s, -, -, -⟩ := Nat.card_eq_two_iff.1 S.of.property
  exact ⟨(exists_equiv_int S s).choose⟩

/-- A bijection acts on generators by its values. -/
theorem map_generator {S T : TwoElementSetGroupoid.{u}} (b : S ⟶ T) (s : S.of.obj) :
    cyclicGroupFunctor.map b (cyclicGroup.of s) =
      (cyclicGroup.of (TwoElementSetGroupoid.toEquiv b s) : cyclicGroupFunctor.obj T) :=
  cyclicGroup.map_of _ s

/-- A bijection of a two-element set with no fixed member reverses the sign. -/
theorem map_of_forall_ne (S : TwoElementSetGroupoid.{u}) (b : S ⟶ S)
    (hb : ∀ s, TwoElementSetGroupoid.toEquiv b s ≠ s) (x : cyclicGroupFunctor.obj S) :
    cyclicGroupFunctor.map b x = -x := by
  have key : (cyclicGroupFunctor.map b).hom = -AddMonoidHom.id (cyclicGroupFunctor.obj S) :=
    cyclicGroup.hom_ext fun s => (map_generator b s).trans (generator_eq_neg S (hb s).symm)
  exact DFunLike.congr_fun key x

/-- Two bijections between two-element sets with equal induced homomorphisms are equal: the two
bijections give the two isomorphisms of infinite cyclic groups. -/
theorem toEquiv_eq_of_map_eq {S T : TwoElementSetGroupoid.{u}} (b c : S ⟶ T)
    (h : cyclicGroupFunctor.map b = cyclicGroupFunctor.map c) :
    TwoElementSetGroupoid.toEquiv b = TwoElementSetGroupoid.toEquiv c := by
  refine Equiv.ext fun s => ?_
  have h1 := (map_generator b s).symm.trans
    ((congrArg (fun f => f (cyclicGroup.of s : cyclicGroupFunctor.obj S)) h).trans
      (map_generator c s))
  by_contra hne
  obtain ⟨φ, hφ, hφ'⟩ := exists_equiv_int T (TwoElementSetGroupoid.toEquiv b s)
  have h2 := congrArg φ h1
  rw [hφ, hφ' _ (Ne.symm hne)] at h2
  norm_num at h2

/-- Every bijection induces an isomorphism of groups. -/
theorem bijective_map {S T : TwoElementSetGroupoid.{u}} (b : S ⟶ T) :
    Function.Bijective (cyclicGroupFunctor.map b) :=
  (cyclicGroup.map (TwoElementSetGroupoid.toEquiv b)).bijective

/-- On the truth values the exchange sends the generator of `true` to that of `false`, which is
its negative and a different element. -/
theorem map_boolNot :
    cyclicGroupFunctor.map (hom (S := obj Bool (by simp)) (T := obj Bool (by simp)) Equiv.boolNot)
        (cyclicGroup.of true : cyclicGroup Bool) = (cyclicGroup.of false : cyclicGroup Bool) ∧
      (cyclicGroup.of false : cyclicGroup Bool) ≠ cyclicGroup.of true := by
  refine ⟨map_generator _ _, fun h => ?_⟩
  obtain ⟨φ, hφ, hφ'⟩ := exists_equiv_int (obj Bool (by simp)) true
  have h1 := congrArg φ h
  exact absurd ((hφ' false Bool.false_ne_true).symm.trans (h1.trans hφ)) (by norm_num)

/-- The orientations of a real vector space with a basis form an object, as the orientation set
of a determinant line does. -/
theorem exists_obj_orientation {V : Type u} [AddCommGroup V] [Module ℝ V] {ι : Type}
    [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ V) :
    ∃ S : TwoElementSetGroupoid.{u}, Nonempty (S.of.obj ≃ Orientation ℝ V ι) := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis e
  refine ⟨obj (Orientation ℝ V ι) (Nat.card_eq_two_iff.2
    ⟨e.orientation, -e.orientation, Module.Ray.ne_neg_self _, Set.eq_univ_of_forall fun x => ?_⟩),
    ⟨Equiv.refl _⟩⟩
  simpa using Orientation.eq_or_eq_neg x e.orientation (Module.finrank_eq_card_basis e).symm

/-- A set with three members is no object of the groupoid. -/
theorem not_exists_obj_fin_three :
    ¬ ∃ S : TwoElementSetGroupoid.{0}, Nonempty (S.of.obj ≃ Fin 3) := by
  rintro ⟨S, ⟨e⟩⟩
  have h : Nat.card S.of.obj = 2 := S.of.property
  rw [Nat.card_congr e, Nat.card_fin] at h
  omega

end TwoElementSet.FunctorSanity
