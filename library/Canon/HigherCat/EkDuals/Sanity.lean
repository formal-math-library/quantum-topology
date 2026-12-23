import Canon.HigherCat.EkDuals
import Canon.HigherCat.Duals.Sanity
import Canon.HigherCat.Duals.Witnesses.BarAdjoints
import Canon.HigherCat.GammaComplete.Sanity
import Canon.Lemmas.HigherCat.StrictModel
import Canon.HigherCat.KTuplyMonoidal.Sanity
import Canon.Lemmas.HigherCat.DeloopingSpaceKMonoidal
import Canon.Lemmas.HigherCat.LevelwiseAdjoints
import Canon.Lemmas.HigherCat.MonoidNerveKMonoidal

/-!
# Tests of duals in E_k-monoidal higher categories

`HigherCat.HasEkDuals S` is tested on `E_k`-monoidal higher categories of three kinds.

* Monoidal categories, `k = 1`. A partially ordered monoid, not assumed commutative, is a
  monoidal category whose delooping is its double nerve; it has duals exactly when every
  element `x` has a left dual `y`, with `1 ≤ y * x` and `x * y ≤ 1`, and a right dual. The
  integers have duals, the natural numbers do not, and the unbounded monotone self-maps of
  the natural numbers have all duals on one side and not on the other. The vector spaces of
  finite dimension under the tensor product have duals, all vector spaces do not.
* Commutative monoids, for every `k ≥ 1`. A commutative monoid is an `E_k`-monoidal set with
  the k-fold bar construction as delooping, and duals are inverses: it has duals exactly when
  it is a group. The integers have duals for every `k`, the natural numbers for none.
* No monoidal product, `k = 0`, where the condition is empty.

Only the `k`-morphisms of the delooping are concerned: the morphisms below `k` have adjoints
for free, and the ordered group of integers has duals although the morphisms of the monoidal
category, the inequalities, have no adjoints.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

/-! ### The condition is on the delooping -/

section Delooping

variable {n k : ℕ}

/-- Having duals is a condition on the delooping alone: two `E_k`-monoidal structures, on any
two higher categories, with isomorphic deloopings have duals together. -/
theorem hasEkDuals_iff_of_iso {C C' : NUpleSimplicialSpace.{u} n}
    {S : KTuplyMonoidalStructure k C} {S' : KTuplyMonoidalStructure k C'}
    (e : S.delooping ≅ S'.delooping) : HasEkDuals S ↔ HasEkDuals S' :=
  admitsAdjoints_iff_of_nupleIso e

/-- An `E_k`-monoidal structure carried to an isomorphic higher category has duals exactly
when the given one has. -/
theorem hasEkDuals_ofIso_iff {C C' : NUpleSimplicialSpace.{u} n}
    (S : KTuplyMonoidalStructure k C) (e : C ≅ C') : HasEkDuals (S.ofIso e) ↔ HasEkDuals S :=
  Iff.rfl

/-- The morphisms below `k` of the delooping have adjoints for free, and having duals says
the same about its `k`-morphisms. So the delooping has adjoints, as an `(∞, n + k)`-category,
exactly when the `E_k`-monoidal `(∞, n)`-category has duals and its own morphisms, the
`j`-morphisms of the delooping with `k < j < k + n`, have adjoints. -/
theorem KTuplyMonoidalStructure.hasAdjoints_delooping_iff {C : NUpleSimplicialSpace.{u} n}
    (S : KTuplyMonoidalStructure k C) (hk : 0 < k) (hn : 0 < n) :
    HasAdjoints S.delooping ↔
      HasEkDuals S ∧ ∀ j : ℕ, k < j → j < k + n → AdmitsAdjoints j S.delooping := by
  rw [S.isKMonoidal.hasAdjoints_iff (Nat.le_add_right k n)]
  constructor
  · intro h
    exact ⟨h k hk le_rfl (Nat.lt_add_of_pos_right hn),
      fun j hkj hj => h j (hk.trans hkj) hkj.le hj⟩
  · rintro ⟨h1, h2⟩ j _ hkj hj
    obtain rfl | hlt := Nat.eq_or_lt_of_le hkj
    · exact h1
    · exact h2 j hlt hj

/-- The default outside the range of the source: with no monoidal product, `k = 0`, every
structure has duals. -/
theorem hasEkDuals_of_zero {C : NUpleSimplicialSpace.{u} n} (S : KTuplyMonoidalStructure 0 C) :
    HasEkDuals S :=
  admitsAdjoints_of_eq_zero_or_lt _ (Or.inl rfl)

end Delooping

/-! ### Monoidal categories: partially ordered monoids -/

section Ordered

variable (M : Type u) [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- A partially ordered monoid `M` whose product is monotone in both arguments, not assumed
commutative, is a monoidal category: there is a morphism from `x` to `y` exactly when
`x ≤ y`, and the tensor product is the product of `M`. Its delooping is the double nerve of
`M`. It has duals exactly when every element `x` has a left dual, an element `y` with a
coevaluation `1 ≤ y * x` and an evaluation `x * y ≤ 1`, and a right dual, an element `y` with
`1 ≤ x * y` and `y * x ≤ 1`. -/
theorem hasEkDuals_ofDelooping_monoidNerve_iff :
    HasEkDuals (KTuplyMonoidalStructure.ofDelooping (n := 1)
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M))
        (isKMonoidal_one_ofBisimplicial_monoidNerve M fun _ _ => le_antisymm)) ↔
      ∀ x : M, (∃ y, 1 ≤ y * x ∧ x * y ≤ 1) ∧ ∃ y, 1 ≤ x * y ∧ y * x ≤ 1 :=
  admitsAdjoints_monoidNerve_iff

end Ordered

/-- The ordered group of integers under addition, a monoidal category, has duals: the dual of
an integer is its negative. -/
theorem hasEkDuals_ofDelooping_monoidNerve_int :
    HasEkDuals (KTuplyMonoidalStructure.ofDelooping (n := 1)
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℤ)))
      (isKMonoidal_one_ofBisimplicial_monoidNerve (Multiplicative ℤ) fun _ _ => le_antisymm)) :=
  admitsAdjoints_int

/-- The ordered monoid of natural numbers under addition, a monoidal category, does not have
duals: the object `1` has no dual. -/
theorem not_hasEkDuals_ofDelooping_monoidNerve_nat :
    ¬ HasEkDuals (KTuplyMonoidalStructure.ofDelooping (n := 1)
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℕ)))
      (isKMonoidal_one_ofBisimplicial_monoidNerve (Multiplicative ℕ) fun _ _ => le_antisymm)) :=
  not_admitsAdjoints_nat

/-- Both duals are asked. In the monoidal category of the unbounded monotone self-maps of the
natural numbers, with composition as the tensor product, every object `x` has a left dual
`y`, with `1 ≤ y * x` and `x * y ≤ 1`, and there are no duals: the successor map has no right
dual. -/
theorem forall_exists_dual_and_not_hasEkDuals_ofDelooping_monoidNerve_unboundedEnd :
    (∀ x : UnboundedEnd, ∃ y : UnboundedEnd, 1 ≤ y * x ∧ x * y ≤ 1) ∧
      ¬ HasEkDuals (KTuplyMonoidalStructure.ofDelooping (n := 1)
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve UnboundedEnd))
        (isKMonoidal_one_ofBisimplicial_monoidNerve UnboundedEnd
          fun _ _ => UnboundedEnd.eq_of_le_of_le)) :=
  ⟨UnboundedEnd.exists_left_adjoint, not_admitsAdjoints_unboundedEnd⟩

/-- Having duals does not ask for adjoints of the morphisms of the monoidal category itself.
The ordered group of integers has duals, and the 2-morphisms of its delooping, the
inequalities between integers, do not have adjoints: the inequality `0 ≤ 1` cannot be
reversed. -/
theorem hasEkDuals_and_not_admitsAdjoints_two_delooping_monoidNerve_int :
    HasEkDuals (KTuplyMonoidalStructure.ofDelooping (n := 1)
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℤ)))
        (isKMonoidal_one_ofBisimplicial_monoidNerve (Multiplicative ℤ)
          fun _ _ => le_antisymm)) ∧
      ¬ AdmitsAdjoints 2 (KTuplyMonoidalStructure.ofDelooping (n := 1)
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℤ)))
        (isKMonoidal_one_ofBisimplicial_monoidNerve (Multiplicative ℤ)
          fun _ _ => le_antisymm)).delooping := by
  refine ⟨admitsAdjoints_int, ?_⟩
  show ¬ AdmitsAdjoints 2
    (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℤ)))
  exact not_admitsAdjoints_two_int

/-! ### Monoidal categories: vector spaces -/

section Vect

variable (K : Type u) [Field K]

/-- A symmetric monoidal category in Segal's form, a functor `A` from Segal's category to
complete Segal spaces, is a monoidal category when the symmetry is forgotten, with a strict model
`Y` of the bar construction of `A` as delooping. It has duals exactly when the symmetric monoidal
category has duals: when every object of `A⟨1⟩` has a dual. -/
theorem hasEkDuals_ofDelooping_iff_hasDuals (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (hA : IsSymmetricMonoidalComplete A) {Y : NUpleSimplicialSpace.{u} (1 + 1)}
    (φ : deloopingSpace A ⟶ Y) (hφ : ∀ K, IsWeakEquivalence (φ.app K)) (hY : IsKMonoidal 1 0 Y) :
    HasEkDuals (KTuplyMonoidalStructure.ofDelooping (n := 1) Y hY) ↔ HasDuals A :=
  (admitsAdjoints_iff_of_levelwise 1 φ (fun K => (isHybrid_one_deloopingSpace hA).2.1 K.unop)
    (fun K => hY.1.2.1 K.unop) hφ).symm.trans (hasDuals_iff_of_le_one A le_rfl).symm

/-- A symmetric monoidal category in Segal's form is a monoidal category: the bar construction of
`A` has a strict model. -/
theorem exists_isKMonoidal_one_of_isSymmetricMonoidalComplete
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (hA : IsSymmetricMonoidalComplete A) :
    ∃ (Y : NUpleSimplicialSpace.{u} (1 + 1)) (φ : deloopingSpace A ⟶ Y),
      (∀ K, IsWeakEquivalence (φ.app K)) ∧ IsKMonoidal 1 0 Y :=
  exists_isKMonoidal_of_isHybrid (k := 1) (m := 0) (isHybrid_one_deloopingSpace hA) fun j hj => by
    obtain rfl : j = 0 := by omega
    exact hA.1.isJConnected_zero_deloopingSpace

/-- The vector spaces of finite dimension over a field, a monoidal category under the tensor
product, have duals. -/
theorem hasEkDuals_ofDelooping_fdVectGamma {Y : NUpleSimplicialSpace.{u + 1} (1 + 1)}
    (φ : deloopingSpace (fdVectGamma K) ⟶ Y) (hφ : ∀ K, IsWeakEquivalence (φ.app K))
    (hY : IsKMonoidal 1 0 Y) :
    HasEkDuals (KTuplyMonoidalStructure.ofDelooping (n := 1) Y hY) :=
  (hasEkDuals_ofDelooping_iff_hasDuals _
    (GammaCompleteSanity.isSymmetricMonoidalComplete_fdVectGamma K) φ hφ hY).2
    (hasDuals_fdVectGamma K)

/-- All vector spaces over a field, a monoidal category under the tensor product, do not have
duals: a vector space of infinite dimension has no dual. -/
theorem not_hasEkDuals_ofDelooping_vectGamma {Y : NUpleSimplicialSpace.{u + 1} (1 + 1)}
    (φ : deloopingSpace (vectGamma K) ⟶ Y) (hφ : ∀ K, IsWeakEquivalence (φ.app K))
    (hY : IsKMonoidal 1 0 Y) :
    ¬ HasEkDuals (KTuplyMonoidalStructure.ofDelooping (n := 1) Y hY) := fun h =>
  not_hasDuals_vectGamma K ((hasEkDuals_ofDelooping_iff_hasDuals _
    (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K) φ hφ hY).1 h)

end Vect

/-! ### Commutative monoids: `E_k`-monoidal sets for every `k` -/

section Bar

variable (A : Type u) [AddCommMonoid A]

/-- A commutative monoid `A` is an `E_k`-monoidal set for every `k`, with its k-fold bar
construction as delooping. An `E_k`-monoidal structure with this delooping, for some `k ≥ 1`,
has duals exactly when every element of `A` has an inverse: the `k`-morphisms of the bar
construction are the elements of `A`, composed by addition, the morphisms between them are
identities only, and a dual is an inverse. -/
theorem hasEkDuals_iff_forall_isAddUnit_of_delooping_eq_bar (k : ℕ)
    {C : NUpleSimplicialSpace.{u} 0} (S : KTuplyMonoidalStructure (k + 1) C)
    (hS : S.delooping = bar (k + 1) A) : HasEkDuals S ↔ ∀ x : A, IsAddUnit x := by
  have h : HasEkDuals S ↔ AdmitsAdjoints (k + 1) (bar (k + 1) A) := hS ▸ Iff.rfl
  rw [h, admitsAdjoints_bar_iff]
  exact forall_congr' fun x =>
    ⟨fun ⟨y, hy⟩ => IsAddUnit.of_add_eq_zero y hy, fun hx => hx.exists_neg⟩

/-- The `E_k`-monoidal structure of a commutative monoid given by the bar construction, for
`k ≥ 1`, has duals exactly when the monoid is a group. -/
theorem hasEkDuals_ofAddCommMonoid_iff (k : ℕ) :
    HasEkDuals (KTuplyMonoidalStructure.ofAddCommMonoid (k + 1) A) ↔ ∀ x : A, IsAddUnit x :=
  hasEkDuals_iff_forall_isAddUnit_of_delooping_eq_bar A k _ rfl

/-- The integers under addition have duals as an `E_k`-monoidal set, for every `k ≥ 1`: the
dual of an integer is its negative. -/
theorem hasEkDuals_ofAddCommMonoid_int (k : ℕ) :
    HasEkDuals (KTuplyMonoidalStructure.ofAddCommMonoid (k + 1) ℤ) :=
  (hasEkDuals_ofAddCommMonoid_iff ℤ k).2 fun x => (AddGroup.isAddUnit x)

/-- The natural numbers under addition do not have duals as an `E_k`-monoidal set with the
k-fold bar construction as delooping, for any `k ≥ 1`: the element `1` has no inverse. This
holds for `k ≥ 2` as well, where the 1-morphisms of the delooping have adjoints for free. -/
theorem not_hasEkDuals_of_delooping_eq_bar_nat (k : ℕ) {C : NUpleSimplicialSpace.{0} 0}
    (S : KTuplyMonoidalStructure (k + 1) C) (hS : S.delooping = bar (k + 1) ℕ) :
    ¬ HasEkDuals S := fun h => by
  have h1 := (hasEkDuals_iff_forall_isAddUnit_of_delooping_eq_bar ℕ k S hS).1 h 1
  rw [isAddUnit_iff_eq_zero] at h1
  exact one_ne_zero h1

/-- The same for the `E_k`-monoidal structure of the natural numbers given by the bar
construction. -/
theorem not_hasEkDuals_ofAddCommMonoid_nat (k : ℕ) :
    ¬ HasEkDuals (KTuplyMonoidalStructure.ofAddCommMonoid (k + 1) ℕ) :=
  not_hasEkDuals_of_delooping_eq_bar_nat k _ rfl

end Bar

end HigherCat
