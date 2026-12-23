import Canon.CategoryTheory.Monoidal.RigCategory.Sanity
import Canon.CategoryTheory.Monoidal.RigModuleCategory
import Canon.Lemmas.CategoryTheory.RigCategory.DiscreteAdd
import Canon.Lemmas.CategoryTheory.RigCategory.RegularModule

/-!
# Tests for module categories over `Vect`

* `Vect` over a commutative rig acts on itself by the tensor product: a module category over
  `Vect`.  There `Rᵃ` acts on `Rᵇ` as `R^(ab)`, and over a nontrivial rig as no other `Rⁿ`; for
  rational vector spaces, `ℚ²` sends `ℚ³` to `ℚ⁶`.  The associator, unitor, distributor and
  annihilator of the action are the associator and the left unitor of the tensor product, the
  right distributor and the left annihilator of `Vect`, and the monoidal structure of `X ⊗ -`
  is given by the left distributor and the right annihilator.
* In every module category over `Vect` the action is by multiples: `R⁰` sends every object to
  the zero object, `R¹` acts as the identity, and `Rⁿ⁺¹ ⊗ v` is the sum of `Rⁿ ⊗ v` and `v`, so
  that `R² ⊗ v` is `v ⊕ v`.
* The distributor cannot be replaced by a multiple of it such as its negative.
* A discrete category is a module category over `Vect` only when it is trivial: the zero map
  from the zero space to `R` forces every object to be the zero object.  So the category with
  one object is a module category over `Vect`, the zero one, and the discrete category of a
  nontrivial monoid is not.
-/

namespace CategoryTheory

namespace RigModuleCategorySanity

universe v' u' u

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Limits
open FinFreeSemimoduleCat FinFreeSemimoduleCatSanity RigCategorySanity

section Vect

variable (R : Type u) [CommSemiring R]

/-- The rig category structure of `Vect` used for module categories is the one of the tests of
rig categories: the sum of `Rᵃ` and `Rᵇ` is `Rᵃ⁺ᵇ`, the zero object is `R⁰`. -/
theorem symmetricRig_eq : symmetricRig R = vectSymmetricRig R :=
  rfl

/-- `Vect` over a commutative rig `R` acts on itself by the tensor product: its additive side
carries a module category structure over `Vect` whose action is the tensor product, `X` acting
as the functor `X ⊗ -`. -/
theorem exists_regular :
    ∃ m : RigModuleCategory R (AddSide (symmetricRig R).toRigCategory),
      m.act = (curriedTensor (FinFreeSemimoduleCat R) :
        FinFreeSemimoduleCat R ⥤ AddSide (symmetricRig R).toRigCategory ⥤
          AddSide (symmetricRig R).toRigCategory) :=
  ⟨regularModule R, rfl⟩

/-- In the module category `Vect` over itself `Rᵃ` acts on `Rᵇ` as `R^(ab)`. -/
theorem regularModule_act_pow (a b : ℕ) :
    Nonempty (((regularModule R : RigModuleCategory R _).act.obj (pow R a)).obj (pow R b) ≅
      pow R (a * b)) :=
  tensor_pow_iso a b

/-- Over a nontrivial rig the rank of `Rᵃ` acting on `Rᵇ` is the product of the ranks and
nothing else. -/
theorem regularModule_act_pow_iff [Nontrivial R] (a b n : ℕ) :
    Nonempty (((regularModule R : RigModuleCategory R _).act.obj (pow R a)).obj (pow R b) ≅
      pow R n) ↔ n = a * b := by
  obtain ⟨e⟩ := tensor_pow_iso (R := R) a b
  exact ⟨fun ⟨f⟩ => (pow_iso_iff.1 ⟨e.symm ≪≫ f⟩).symm, fun h => h ▸ ⟨e⟩⟩

/-- Rational vector spaces of finite dimension: in `Vect` over `ℚ` acting on itself, `ℚ²`
sends `ℚ³` to `ℚ⁶`. -/
theorem regularModule_rat :
    Nonempty (((regularModule ℚ : RigModuleCategory ℚ _).act.obj (pow ℚ 2)).obj (pow ℚ 3) ≅
      pow ℚ 6) :=
  regularModule_act_pow ℚ 2 3

/-- In the module category `Vect` over itself the associator of the action is the associator
of the tensor product and the unitor of the action is its left unitor. -/
theorem regularModule_assoc_unit (X Y Z : FinFreeSemimoduleCat R) :
    ((regularModule R : RigModuleCategory R _).assoc X Y).hom.app Z = (α_ X Y Z).hom ∧
      (regularModule R : RigModuleCategory R _).unit.hom.app X = (λ_ X).hom :=
  ⟨rfl, rfl⟩

/-- In the module category `Vect` over itself the distributor of the action is the right
distributor of `Vect`, which identifies `(X ⊕ Y) ⊗ Z` with `(X ⊗ Z) ⊕ (Y ⊗ Z)`, and the
annihilator of the action is the left annihilator `0 ⊗ X ≅ 0`. -/
theorem regularModule_distrib_annih (X Y Z : FinFreeSemimoduleCat R) :
    ((regularModule R : RigModuleCategory R _).distrib X Y).hom.app Z =
        ((symmetricRig R).distribRight X Y Z).hom ∧
      (regularModule R : RigModuleCategory R _).annih.hom.app X =
        ((symmetricRig R).annihLeft X).hom :=
  ⟨rfl, rfl⟩

/-- In the module category `Vect` over itself the isomorphisms
`X ⊗ (Y ⊕ Z) ≅ (X ⊗ Y) ⊕ (X ⊗ Z)` and `X ⊗ 0 ≅ 0` of the monoidal functor `X ⊗ -` are the
left distributor and the right annihilator of `Vect`. -/
theorem regularModule_δ_η (X Y Z : FinFreeSemimoduleCat R) :
    δ ((regularModule R : RigModuleCategory R _).act.obj X) Y Z =
        ((symmetricRig R).distribLeft X Y Z).hom ∧
      η ((regularModule R : RigModuleCategory R _).act.obj X) =
        ((symmetricRig R).annihRight X).hom :=
  ⟨rfl, rfl⟩

end Vect

section Multiples

variable {R : Type u} [CommSemiring R] {V : Type u'} [Category.{v'} V] [MonoidalCategory V]
  [SymmetricCategory V] (m : RigModuleCategory R V)

/-- `R¹` is the unit `R` of the tensor product of `Vect`. -/
theorem pow_one_iso : Nonempty (pow R 1 ≅ 𝟙_ (FinFreeSemimoduleCat R)) :=
  ⟨ObjectProperty.isoMk _ (LinearEquiv.funUnique (Fin 1) R R).toModuleIsoₛ⟩

/-- In a module category over `Vect` the zero space `R⁰` sends every object to the zero object
of `V`. -/
theorem act_pow_zero (v : V) : Nonempty ((m.act.obj (pow R 0)).obj v ≅ 𝟙_ V) := by
  obtain ⟨e⟩ := vect_zero R
  exact ⟨(m.act.mapIso e.symm).app v ≪≫ m.annih.app v⟩

/-- In a module category over `Vect` the line `R¹` acts as the identity. -/
theorem act_pow_one (v : V) : Nonempty ((m.act.obj (pow R 1)).obj v ≅ v) := by
  obtain ⟨e⟩ := pow_one_iso (R := R)
  exact ⟨(m.act.mapIso e).app v ≪≫ m.unit.app v⟩

/-- In a module category over `Vect` the space `Rⁿ⁺¹` sends `v` to the sum of `Rⁿ ⊗ v` and
`v`: by induction `Rⁿ ⊗ v` is the sum of `n` copies of `v`. -/
theorem act_pow_succ (n : ℕ) (v : V) :
    Nonempty ((m.act.obj (pow R (n + 1))).obj v ≅ (m.act.obj (pow R n)).obj v ⊗ v) := by
  obtain ⟨e⟩ := vect_add_pow R n 1
  obtain ⟨u⟩ := act_pow_one m v
  exact ⟨(m.act.mapIso e.symm).app v ≪≫ (m.distrib (pow R n) (pow R 1)).app v ≪≫
    whiskerLeftIso _ u⟩

/-- In a module category over `Vect` the plane `R²` sends `v` to `v ⊕ v`. -/
theorem act_pow_two (v : V) : Nonempty ((m.act.obj (pow R 2)).obj v ≅ v ⊗ v) := by
  obtain ⟨e⟩ := act_pow_succ m 1 v
  obtain ⟨u⟩ := act_pow_one m v
  exact ⟨e ≪≫ whiskerRightIso u v⟩

/-- The distributor has no other sign: multiplied by an endomorphism `s` of the identity functor,
by `-1` for instance, it satisfies the unit condition only where `s` is the identity. -/
theorem eq_id_of_distrib_comp (s : 𝟭 V ⟶ 𝟭 V) (X : FinFreeSemimoduleCat R) (v : V)
    (h : (m.distrib (symmetricRig R).add.tensorUnit X).hom.app v ≫ s.app _ ≫
      m.annih.hom.app v ▷ (m.act.obj X).obj v ≫ (λ_ ((m.act.obj X).obj v)).hom =
        (m.act.map ((symmetricRig R).add.leftUnitor X).hom).app v) :
    s.app ((m.act.obj X).obj v) = 𝟙 _ := by
  have hs := s.naturality
    (m.annih.hom.app v ▷ (m.act.obj X).obj v ≫ (λ_ ((m.act.obj X).obj v)).hom)
  rw [← cancel_epi ((m.act.map ((symmetricRig R).add.leftUnitor X).hom).app v)]
  refine Eq.trans ?_ (h.trans (Category.comp_id _).symm)
  rw [← m.distrib_addLeftUnitor X v, Category.assoc]
  exact congrArg _ hs

end Multiples

section Discrete

attribute [local instance] Discrete.addSymmetric

variable (R : Type) [CommSemiring R] (A : Type) [AddCommMonoid A]

/-- The zero module category: the discrete category of a monoid with one element is a module
category over `Vect`, every space acting as the identity. -/
noncomputable def trivialModule [Subsingleton A] : RigModuleCategory R (Discrete A) :=
  letI (X : FinFreeSemimoduleCat R) :
      (((Functor.const (FinFreeSemimoduleCat R)).obj (𝟭 (Discrete A))).obj X).Braided :=
    inferInstanceAs (𝟭 (Discrete A)).Braided
  { act := (Functor.const _).obj (𝟭 (Discrete A))
    map_isMonoidal := fun _ => NatTrans.isMonoidal_discrete _
    assoc := fun _ _ => NatIso.ofComponents (fun _ => Iso.refl _)
      (by intros; exact Subsingleton.elim _ _)
    unit := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; exact Subsingleton.elim _ _)
    distrib := fun _ _ => NatIso.ofComponents
      (fun a => Discrete.eqToIso (Subsingleton.elim a.as (a.as + a.as)))
      (by intros; exact Subsingleton.elim _ _)
    annih := NatIso.ofComponents (fun a => Discrete.eqToIso (Subsingleton.elim a.as 0))
      (by intros; exact Subsingleton.elim _ _)
    assoc_isMonoidal := fun _ _ => NatTrans.isMonoidal_discrete _
    unit_isMonoidal := NatTrans.isMonoidal_discrete _
    distrib_isMonoidal := fun _ _ => NatTrans.isMonoidal_discrete _
    annih_isMonoidal := NatTrans.isMonoidal_discrete _
    assoc_naturality := by intros; exact Subsingleton.elim _ _
    distrib_naturality := by intros; exact Subsingleton.elim _ _
    assoc_associator := by intros; exact Subsingleton.elim _ _
    assoc_leftUnitor := by intros; exact Subsingleton.elim _ _
    assoc_rightUnitor := by intros; exact Subsingleton.elim _ _
    distrib_addAssociator := by intros; exact Subsingleton.elim _ _
    distrib_addLeftUnitor := by intros; exact Subsingleton.elim _ _
    distrib_addRightUnitor := by intros; exact Subsingleton.elim _ _
    distrib_addBraiding := by intros; exact Subsingleton.elim _ _
    assoc_distribLeft := by intros; exact Subsingleton.elim _ _
    assoc_distribRight := by intros; exact Subsingleton.elim _ _
    assoc_annihLeft := by intros; exact Subsingleton.elim _ _
    assoc_annihRight := by intros; exact Subsingleton.elim _ _ }

/-- A discrete category is a module category over `Vect` only when it is trivial: the
discrete category of a commutative monoid `A`, with the sum of `A`, carries a module category
structure over `Vect` exactly when `A` has one element.  For the zero map from the zero space
to `R` acts as a morphism from `0 ⊗ a ≅ 0` to `R ⊗ a ≅ a`. -/
theorem nonempty_discrete_iff :
    Nonempty (RigModuleCategory R (Discrete A)) ↔ Subsingleton A := by
  constructor
  · rintro ⟨m⟩
    have h : ∀ a : A, a = 0 := fun a =>
      (Discrete.eq_of_hom (m.unit.hom.app ⟨a⟩)).symm.trans
        ((Discrete.eq_of_hom ((m.act.map (initial.to (𝟙_ (FinFreeSemimoduleCat R)))).app
          ⟨a⟩)).symm.trans (Discrete.eq_of_hom (m.annih.hom.app ⟨a⟩)))
    exact ⟨fun a b => (h a).trans (h b).symm⟩
  · intro h
    exact ⟨trivialModule R A⟩

/-- Something that is not a module category over `Vect`: the discrete category of a nontrivial
commutative monoid, the natural numbers with their sum for instance, carries no module category
structure over `Vect` at all. -/
theorem isEmpty_discrete_of_nontrivial [Nontrivial A] :
    IsEmpty (RigModuleCategory R (Discrete A)) :=
  not_nonempty_iff.1 fun h => not_subsingleton A ((nonempty_discrete_iff R A).1 h)

/-- The zero module category over `Vect`: the category with one object and one morphism. -/
theorem nonempty_discrete_unit : Nonempty (RigModuleCategory R (Discrete Unit)) :=
  (nonempty_discrete_iff R Unit).2 inferInstance

end Discrete

end RigModuleCategorySanity

end CategoryTheory
