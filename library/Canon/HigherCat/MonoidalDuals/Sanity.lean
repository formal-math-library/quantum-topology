import Canon.HigherCat.MonoidalDuals
import Canon.HigherCat.Duals.Sanity

/-!
# Tests of duals in monoidal n-uple simplicial spaces

The notions of `Canon.HigherCat.MonoidalDuals` are tested on monoidal categories given as
bisimplicial spaces: there duals for objects are adjoints for the 1-morphisms of the 2-category
with one object. For a preordered monoid, not assumed commutative, a right dual of `x` is an
element `y` with `x * y ≤ 1` and `1 ≤ y * x`; preordered groups have duals, the natural numbers
under addition have none, and the unbounded monotone self-maps of the natural numbers have right
duals without having left duals. The lines graded by a monoid have duals exactly when the monoid
is a group, as for the symmetric group on three letters, whose product is not commutative.

For a symmetric monoidal structure, a functor out of Segal's category, both notions are those
of `Canon.HigherCat.Duals`: so the Picard `∞`-groupoid of the even and the odd line has duals in
every dimension, the ordered group of integers regarded as a 2-category has duals for objects
without having duals, and all vector spaces under the tensor product do not have duals for
objects. With no index the condition on objects remains: a commutative monoid, as an
`∞`-groupoid, has duals exactly when it is a group. With at least one index, having duals is
having adjoints in the bar construction.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

open NUpleSimplicialSpace (extensionFunctor)

/-! ### Symmetric monoidal structures -/

section Gamma

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The monoidal structure underlying a symmetric monoidal one, a functor `A` out of Segal's
category, is `A` restricted along Segal's functor from the opposite of the simplex category. Its
underlying n-uple simplicial space is `A⟨1⟩`. -/
theorem ofSimplex_comp_obj_one : (SegalGamma.ofSimplex ⋙ A).obj (op ⦋1⦌) = A.obj (1 : ℕ) :=
  rfl

/-- The bar construction of the monoidal structure underlying `A` is the bar construction of
`A`. -/
theorem joinFirst_obj_ofSimplex_comp :
    (joinFirst n).obj (SegalGamma.ofSimplex ⋙ A) = deloopingSpace A :=
  rfl

/-- For a symmetric monoidal structure, duals for objects are adjoints for the 1-morphisms of
its bar construction. -/
theorem hasDualsForObjects_ofSimplex_comp_iff :
    HasDualsForObjects (SegalGamma.ofSimplex ⋙ A) ↔ AdmitsAdjoints 1 (deloopingSpace A) :=
  Iff.rfl

/-- For a symmetric monoidal structure, a functor `A` out of Segal's category, having duals as
a monoidal structure is having duals in the sense of `HasDuals`. -/
theorem hasMonoidalDuals_ofSimplex_comp_iff :
    HasMonoidalDuals (SegalGamma.ofSimplex ⋙ A) ↔ HasDuals A :=
  Iff.rfl

end Gamma

/-! ### Monoidal categories: simplicial objects in simplicial spaces -/

section Bisimplicial

variable (Y : SimplicialObject (SimplicialObject SSet.{u}))

/-- The bar construction of a simplicial object in simplicial spaces, a bisimplicial space `Y`
whose first direction is the monoidal structure, is `Y` regarded as a 2-uple simplicial space. -/
def joinFirstOfSimplicialIso :
    (joinFirst 1).obj (Y ⋙ NUpleSimplicialSpace.ofSimplicial) ≅
      NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 Y :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro k k' f
    have hL : ((joinFirst 1).obj (Y ⋙ NUpleSimplicialSpace.ofSimplicial)).map f =
        ((Y ⋙ NUpleSimplicialSpace.ofSimplicial).map (f.unop 0).op).app
            (op fun j : Fin 1 => k.unop j.succ) ≫
          ((Y ⋙ NUpleSimplicialSpace.ofSimplicial).obj (op (k'.unop 0))).map
            (Quiver.Hom.op fun j : Fin 1 => f.unop j.succ) := rfl
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rw [hL]
    rfl)

/-- A monoidal category, given as a bisimplicial space `Y` whose first direction composes the
objects by the monoidal product and whose second direction composes morphisms, has duals for
objects exactly when every 1-morphism of the 2-category with one object that `Y` is has a left
adjoint and a right adjoint. -/
theorem hasDualsForObjects_comp_ofSimplicial_iff :
    HasDualsForObjects (Y ⋙ NUpleSimplicialSpace.ofSimplicial) ↔
      ∀ f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌, (∃ g, AdmitsAdjoints.IsAdjointPair Y g f) ∧
        ∃ g, AdmitsAdjoints.IsAdjointPair Y f g :=
  (admitsAdjoints_iff_of_nupleIso (joinFirstOfSimplicialIso Y)).trans
    (admitsAdjoints_ofBisimplicial_iff Y)

end Bisimplicial

/-! ### Duals and adjoints in the bar construction -/

section Remark

variable {n : ℕ} (M : SimplicialObject (NUpleSimplicialSpace.{u} n))

/-- With at most one index, having duals is having duals for objects: there are no morphisms
of higher dimension that could lack adjoints. -/
theorem hasMonoidalDuals_iff_of_le_one (hn : n ≤ 1) :
    HasMonoidalDuals M ↔ HasDualsForObjects M :=
  ⟨fun h => h.1, fun h => ⟨h, hasAdjoints_of_le_one _ hn⟩⟩

/-- For `0 < j`, the bisimplicial space of `(j + 1)`-morphisms and `(j + 2)`-morphisms of the
bar construction of `M` is the bisimplicial space of `j`-morphisms and `(j + 1)`-morphisms of
the underlying n-uple simplicial space `M_1`. -/
noncomputable def cellsJoinFirstIso (j : ℕ) (hj : 0 < j) :
    ((joinFirst n).obj M).cells (j + 1) ≅ (M.obj (op ⦋1⦌)).cells j :=
  Functor.curry.mapIso (Functor.isoWhiskerLeft (prodOpEquiv SimplexCategory).inverse
    (Functor.isoWhiskerRight
        (NatIso.op (eqToIso (cellIndexFunctor_succ_comp_unconsFunctor (n := n) j hj))).symm
        ((prodOpEquiv SimplexCategory).functor ⋙ Functor.uncurry.obj M) ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro x y f
        change ((M.map (𝟙 (op ⦋1⦌))).app _ ≫
          (M.obj (op ⦋1⦌)).map ((cellIndexFunctor j n).map f.unop).op) ≫
            𝟙 _ = 𝟙 _ ≫ (M.obj (op ⦋1⦌)).map ((cellIndexFunctor j n).map f.unop).op
        rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
          Category.comp_id])))

/-- For `0 < j`, the bar construction of `M` admits adjoints for `(j + 1)`-morphisms exactly
when `M_1` admits adjoints for `j`-morphisms. -/
theorem admitsAdjoints_succ_joinFirst_iff (j : ℕ) (hj : 0 < j) :
    AdmitsAdjoints (j + 1) ((joinFirst n).obj M) ↔ AdmitsAdjoints j (M.obj (op ⦋1⦌)) :=
  (admitsAdjoints_iff_of_iso (cellsJoinFirstIso M j hj)).trans
    (admitsAdjoints_iff_of_iso (Iso.refl _)).symm

/-- For `0 < n`, a monoidal n-uple simplicial space has duals exactly when its bar construction
has adjoints: duals for objects are adjoints for the 1-morphisms of the bar construction, and
adjoints for the `j`-morphisms of `M_1` are adjoints for its `(j + 1)`-morphisms. -/
theorem hasMonoidalDuals_iff_hasAdjoints_joinFirst (hn : 0 < n) :
    HasMonoidalDuals M ↔ HasAdjoints ((joinFirst n).obj M) := by
  constructor
  · rintro ⟨h1, h2⟩ j hj0 hjn
    obtain rfl | hj1 := Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj0)
    · exact h1
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact (admitsAdjoints_succ_joinFirst_iff M i (by omega)).2 (h2 i (by omega) (by omega))
  · intro h
    exact ⟨h 1 Nat.one_pos (Nat.succ_lt_succ hn), fun j hj0 hjn =>
      (admitsAdjoints_succ_joinFirst_iff M j hj0).1
        (h (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hjn))⟩

end Remark

/-! ### Preordered monoids: monoidal categories with at most one morphism between objects -/

section Monoid

variable (M : Type u) [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- A preordered monoid `M`, not assumed commutative, is a monoidal category with the elements
of `M` as objects, a morphism from `x` to `y` exactly when `x ≤ y`, and the multiplication as
monoidal product. It has duals for objects exactly when every element `x` has a right dual, an
element `y` with an evaluation `x * y ≤ 1` and a coevaluation `1 ≤ y * x`, and a left dual, an
element `y` with `y * x ≤ 1` and `1 ≤ x * y`. -/
theorem hasDualsForObjects_monoidNerve_iff :
    HasDualsForObjects (monoidNerve M ⋙ NUpleSimplicialSpace.ofSimplicial) ↔
      ∀ x : M, (∃ y, 1 ≤ y * x ∧ x * y ≤ 1) ∧ ∃ y, 1 ≤ x * y ∧ y * x ≤ 1 :=
  (admitsAdjoints_iff_of_nupleIso (joinFirstOfSimplicialIso (monoidNerve M))).trans
    admitsAdjoints_monoidNerve_iff

/-- A preordered monoid has duals exactly when every element has a right dual and a left
dual: as a monoidal category it has no morphisms of higher dimension. -/
theorem hasMonoidalDuals_monoidNerve_iff :
    HasMonoidalDuals (monoidNerve M ⋙ NUpleSimplicialSpace.ofSimplicial) ↔
      ∀ x : M, (∃ y, 1 ≤ y * x ∧ x * y ≤ 1) ∧ ∃ y, 1 ≤ x * y ∧ y * x ≤ 1 :=
  (hasMonoidalDuals_iff_of_le_one _ le_rfl).trans (hasDualsForObjects_monoidNerve_iff M)

/-- A preordered group has duals: the dual of an element, on both sides, is its inverse. -/
theorem hasMonoidalDuals_monoidNerve_of_group (G : Type u) [Group G] [Preorder G]
    [MulLeftMono G] [MulRightMono G] :
    HasMonoidalDuals (monoidNerve G ⋙ NUpleSimplicialSpace.ofSimplicial) :=
  (hasMonoidalDuals_monoidNerve_iff G).2 fun x =>
    ⟨⟨x⁻¹, (inv_mul_cancel x).symm.le, (mul_inv_cancel x).le⟩,
      ⟨x⁻¹, (mul_inv_cancel x).symm.le, (inv_mul_cancel x).le⟩⟩

/-- The ordered group of integers has duals as a monoidal category. -/
theorem hasMonoidalDuals_monoidNerve_int :
    HasMonoidalDuals (monoidNerve (Multiplicative ℤ) ⋙ NUpleSimplicialSpace.ofSimplicial) :=
  hasMonoidalDuals_monoidNerve_of_group _

/-- The ordered monoid of natural numbers under addition does not have duals for objects: a
dual `y` of `1` would satisfy `1 + y = 0`. -/
theorem not_hasDualsForObjects_monoidNerve_nat :
    ¬ HasDualsForObjects (monoidNerve (Multiplicative ℕ) ⋙ NUpleSimplicialSpace.ofSimplicial) := by
  rw [hasDualsForObjects_monoidNerve_iff]
  intro h
  obtain ⟨y, -, h2⟩ := (h (Multiplicative.ofAdd 1)).2
  have h3 : Multiplicative.toAdd (y * Multiplicative.ofAdd 1) ≤
      Multiplicative.toAdd (1 : Multiplicative ℕ) := h2
  rw [toAdd_mul, toAdd_ofAdd, toAdd_one] at h3
  omega

/-- The ordered monoid of natural numbers under addition does not have duals. -/
theorem not_hasMonoidalDuals_monoidNerve_nat :
    ¬ HasMonoidalDuals (monoidNerve (Multiplicative ℕ) ⋙ NUpleSimplicialSpace.ofSimplicial) :=
  fun h => not_hasDualsForObjects_monoidNerve_nat h.1

/-- Duals on one side do not suffice. In the monoidal category of the unbounded monotone
self-maps of the natural numbers, with composition as the monoidal product, which is not
commutative, every object `x` has a right dual, but there are no duals for objects: the
successor map has no left dual. -/
theorem forall_exists_right_dual_and_not_hasDualsForObjects_unboundedEnd :
    (∀ x : UnboundedEnd, ∃ y : UnboundedEnd, 1 ≤ y * x ∧ x * y ≤ 1) ∧
      ¬ HasDualsForObjects (monoidNerve UnboundedEnd ⋙ NUpleSimplicialSpace.ofSimplicial) := by
  refine ⟨UnboundedEnd.exists_left_adjoint, fun h => ?_⟩
  exact UnboundedEnd.not_exists_right_adjoint_succ
    (((hasDualsForObjects_monoidNerve_iff UnboundedEnd).1 h UnboundedEnd.succ).2)

end Monoid

/-! ### Lines graded by a monoid: a monoidal category that need not be symmetric -/

section Lines

variable (A : Type u) [Monoid A]

/-- The lines graded by a monoid `A`, over the field with two elements, form a monoidal category
whose objects are the elements of `A`, with the multiplication as monoidal product, and whose
morphisms from `a` to `b` are the scalars `0` and, when `a = b`, `1`. It has duals for objects
exactly when every element of `A` is invertible: when `A` is a group. -/
theorem hasDualsForObjects_lineNerve_iff :
    HasDualsForObjects (lineNerve A ⋙ NUpleSimplicialSpace.ofSimplicial) ↔ ∀ x : A, IsUnit x :=
  (admitsAdjoints_iff_of_nupleIso (joinFirstOfSimplicialIso (lineNerve A))).trans
    admitsAdjoints_lineNerve_iff

/-- The lines graded by a monoid have duals exactly when the monoid is a group. -/
theorem hasMonoidalDuals_lineNerve_iff :
    HasMonoidalDuals (lineNerve A ⋙ NUpleSimplicialSpace.ofSimplicial) ↔ ∀ x : A, IsUnit x :=
  (hasMonoidalDuals_iff_of_le_one _ le_rfl).trans (hasDualsForObjects_lineNerve_iff A)

/-- The lines graded by the symmetric group on three letters, a monoidal category whose
monoidal product is not commutative, have duals. -/
theorem hasMonoidalDuals_lineNerve_perm :
    HasMonoidalDuals (lineNerve (Equiv.Perm (Fin 3)) ⋙ NUpleSimplicialSpace.ofSimplicial) :=
  (hasMonoidalDuals_lineNerve_iff _).2 fun x => Group.isUnit x

/-- The lines graded by the words in two letters do not have duals for objects: the line of a
letter has no dual. -/
theorem not_hasDualsForObjects_lineNerve_freeMonoid :
    ¬ HasDualsForObjects (lineNerve (FreeMonoid Bool) ⋙ NUpleSimplicialSpace.ofSimplicial) := by
  rw [hasDualsForObjects_lineNerve_iff]
  intro h
  obtain ⟨y, hy, -⟩ := isUnit_iff_exists.1 (h (FreeMonoid.of true))
  have h1 := congrArg FreeMonoid.length hy
  rw [FreeMonoid.length_mul, FreeMonoid.length_of, FreeMonoid.length_one] at h1
  omega

end Lines

/-! ### Symmetric monoidal examples -/

section Examples

/-- The ordered group of integers, a symmetric monoidal category, has duals as a monoidal
category. -/
theorem isSymmetricMonoidal_and_hasMonoidalDuals_orderedGamma_int :
    IsSymmetricMonoidal (orderedGamma (Multiplicative ℤ)) ∧
      HasMonoidalDuals (SegalGamma.ofSimplex ⋙ orderedGamma (Multiplicative ℤ)) :=
  ⟨isSymmetricMonoidal_orderedGamma _, hasDuals_orderedGamma_int⟩

/-- The ordered monoid of natural numbers under addition, a symmetric monoidal category, does
not have duals for objects. -/
theorem isSymmetricMonoidal_and_not_hasDualsForObjects_orderedGamma_nat :
    IsSymmetricMonoidal (orderedGamma (Multiplicative ℕ)) ∧
      ¬ HasDualsForObjects (SegalGamma.ofSimplex ⋙ orderedGamma (Multiplicative ℕ)) :=
  ⟨isSymmetricMonoidal_orderedGamma _, not_admitsAdjoints_deloopingSpace_orderedGamma_nat⟩

/-- Having duals depends on the dimension in which a monoidal category is regarded. The
ordered group of integers, regarded as a monoidal 2-category with only identity 2-morphisms,
has duals for objects and does not have duals: its 1-morphisms, the inequalities, have no
adjoints. -/
theorem hasDualsForObjects_and_not_hasMonoidalDuals_orderedGamma_int_extension :
    HasDualsForObjects
        (SegalGamma.ofSimplex ⋙ (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1)) ∧
      ¬ HasMonoidalDuals
        (SegalGamma.ofSimplex ⋙ (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1)) :=
  ⟨hasDuals_orderedGamma_int.1, not_hasDuals_orderedGamma_int_extension⟩

/-- The Picard `∞`-groupoid of the even and the odd line, with the sign as a path from each
line to itself, has duals in every dimension in which it is regarded. -/
theorem hasMonoidalDuals_gammaSpace_lineChains_iteratedExtension (k : ℕ) :
    HasMonoidalDuals (SegalGamma.ofSimplex ⋙
      (gammaSpace lineChains ⋙ NUpleSimplicialSpace.iteratedExtensionFunctor 0 k)) :=
  hasDuals_gammaSpace_lineChains_comp_iteratedExtensionFunctor k

/-- A commutative monoid with only identity morphisms has duals, in every dimension in which
it is regarded, exactly when it is a group. -/
theorem hasMonoidalDuals_monoidGamma_iff (N : Type u) [AddCommMonoid N] (n : ℕ) :
    HasMonoidalDuals (SegalGamma.ofSimplex ⋙ monoidGamma n N) ↔ ∀ x : N, IsAddUnit x :=
  hasDuals_monoidGamma_iff N n

/-- For `n = 0` duals for objects are still asked. The natural numbers under addition, as a
monoidal `∞`-groupoid with the numbers as objects and only constant paths, do not have duals
for objects: the object `1` has no inverse. -/
theorem not_hasDualsForObjects_gammaSet_nat :
    ¬ HasDualsForObjects (SegalGamma.ofSimplex ⋙
      (((Functor.const SimplexCategoryᵒᵖ).obj (AddCommMonCat.of ℕ) ⋙ gammaSet).flip ⋙
        Functor.const (Fin 0 → SimplexCategory)ᵒᵖ)) := fun h =>
  not_hasDuals_monoidGamma_nat 0 ⟨h, hasAdjoints_of_le_one _ (Nat.zero_le 1)⟩

/-- The natural numbers under addition, as a monoidal `∞`-groupoid with only constant paths,
do not have duals. -/
theorem not_hasMonoidalDuals_gammaSet_nat :
    ¬ HasMonoidalDuals (SegalGamma.ofSimplex ⋙
      (((Functor.const SimplexCategoryᵒᵖ).obj (AddCommMonCat.of ℕ) ⋙ gammaSet).flip ⋙
        Functor.const (Fin 0 → SimplexCategory)ᵒᵖ)) := fun h =>
  not_hasDualsForObjects_gammaSet_nat h.1

/-- The integers under addition, as a monoidal `∞`-groupoid with only constant paths, have
duals: the dual of an integer is its negative. -/
theorem hasMonoidalDuals_gammaSet_int :
    HasMonoidalDuals (SegalGamma.ofSimplex ⋙
      (((Functor.const SimplexCategoryᵒᵖ).obj (AddCommMonCat.of ℤ) ⋙ gammaSet).flip ⋙
        Functor.const (Fin 0 → SimplexCategory)ᵒᵖ)) :=
  hasDuals_monoidGamma_int 0

/-- The category of all vector spaces over a field under the tensor product does not have
duals for objects: a vector space of infinite dimension has no dual. -/
theorem not_hasDualsForObjects_vectGamma (K : Type u) [Field K] :
    ¬ HasDualsForObjects (SegalGamma.ofSimplex ⋙ vectGamma K) := fun h =>
  not_hasDuals_vectGamma K ((hasDuals_iff_of_le_one _ le_rfl).2 h)

end Examples

end HigherCat
