/-
The orientation skew cube.
-/
import Canon.Khovanov.SkewCube
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The orientation skew cube

A finite set `T` has an orientation group `E(T)`: the free abelian group on the linear orders on
`T`, in which two linear orders are identified up to the sign of the permutation that carries one
to the other.  It is infinite cyclic, and a linear order on `T` is one of its two generators.
Putting a new element `a` in front of the linear orders on `T` gives an isomorphism
`E(T) → E(Ta)`, and the isomorphisms for two new elements anticommute.  So the orientation groups
of the subsets of an index set `I` form a skew-commutative `I`-cube of abelian groups.  Tensoring
a commutative cube with it turns the commutative square faces into anticommutative ones.

## Main definitions

* `KhovanovB.SetOrdering T`: the linear orders on a finite set `T`.
* `KhovanovB.OrientationGroup T`: the orientation group `E(T)`.
* `KhovanovB.orientationMap T a ha`: the map `E(T) → E(Ta)` induced by `x ↦ ax`.
* `KhovanovB.orientationCube I`: the orientation skew cube `E_I`.
-/

namespace KhovanovB

universe u

open CategoryTheory

variable {I : Type u} [DecidableEq I]

/-- The linear orders on a finite set `T`, each given by the list of the elements of `T` from
the first to the last: a list of elements of `T` without repetition in which every element of
`T` occurs. -/
abbrev SetOrdering (T : Finset I) : Type u :=
  {l : List {i // i ∈ T} // l.Nodup ∧ ∀ t, t ∈ l}

/-- The relators of the orientation group of `T`: the elements `x - ε y` of the free abelian
group on the linear orders on `T`, for every two linear orders `x`, `y`, where `ε` is the sign of
the permutation `σ` of `T` that carries `x` to `y` entry by entry.  So `ε = 1` when `y` is
obtained from `x` by an even number of transpositions of two elements, and `ε = -1` when the
number is odd. -/
def orientationRelators (T : Finset I) : Set (FreeAbelianGroup (SetOrdering T)) :=
  {v | ∃ (x y : SetOrdering T) (σ : Equiv.Perm {i // i ∈ T}), y.1 = x.1.map σ ∧
    v = FreeAbelianGroup.of x - (Equiv.Perm.sign σ : ℤ) • FreeAbelianGroup.of y}

/-- The orientation group `E(T)` of a finite set `T`: the free abelian group on the linear
orders on `T`, modulo the relations `x = ε y` for every two linear orders `x`, `y`, with `ε = 1`
when `y` is obtained from `x` by an even number of transpositions of two elements and `ε = -1`
otherwise. -/
abbrev OrientationGroup (T : Finset I) : Type u :=
  FreeAbelianGroup (SetOrdering T) ⧸ AddSubgroup.closure (orientationRelators T)

/-- The class in `E(T)` of a linear order on `T`. -/
def OrientationGroup.mk {T : Finset I} (x : SetOrdering T) : OrientationGroup T :=
  QuotientAddGroup.mk (FreeAbelianGroup.of x)

/-- An element of `T` as an element of `T` with a new element `a` added. -/
def insertIncl (T : Finset I) (a : I) (t : {i // i ∈ T}) : {i // i ∈ insert a T} :=
  ⟨t.1, Finset.mem_insert_of_mem t.2⟩

/-- The linear order `ax` on `T` with a new element `a` added, for a linear order `x` on `T`:
`a` comes first, followed by the elements of `T` in the order `x`. -/
def SetOrdering.cons {T : Finset I} {a : I} (ha : a ∉ T) (x : SetOrdering T) :
    SetOrdering (insert a T) :=
  ⟨⟨a, Finset.mem_insert_self a T⟩ :: x.1.map (insertIncl T a),
    List.nodup_cons.2 ⟨fun h => by
      obtain ⟨t, -, ht⟩ := List.mem_map.1 h
      have e : t.1 = a := congrArg Subtype.val ht
      exact ha (e ▸ t.2),
      x.2.1.map fun s t h => Subtype.ext (congrArg Subtype.val h :)⟩,
    fun t => by
      by_cases h : t.1 = a
      · exact List.mem_cons.2 (Or.inl (Subtype.ext h))
      · exact List.mem_cons_of_mem _ (List.mem_map.2
          ⟨⟨t.1, (Finset.mem_insert.1 t.2).resolve_left h⟩, x.2.2 _, rfl⟩)⟩

/-- The elements of `T` among the elements of `T` with a new element added. -/
def insertEquiv (T : Finset I) (a : I) :
    {i // i ∈ T} ≃ {j : {i // i ∈ insert a T} // j.1 ∈ T} where
  toFun t := ⟨insertIncl T a t, t.2⟩
  invFun j := ⟨j.1.1, j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The map `x ↦ ax` carries the relators of the orientation group of `T` to relators of the
orientation group of `Ta`. -/
theorem closure_orientationRelators_le_comap (T : Finset I) (a : I) (ha : a ∉ T) :
    AddSubgroup.closure (orientationRelators T) ≤
      (AddSubgroup.closure (orientationRelators (insert a T))).comap
        (FreeAbelianGroup.map (SetOrdering.cons ha)) := by
  rw [AddSubgroup.closure_le]
  rintro _ ⟨x, y, σ, hy, rfl⟩
  refine AddSubgroup.subset_closure
    ⟨x.cons ha, y.cons ha, σ.extendDomain (insertEquiv T a), ?_, ?_⟩
  · have h1 : σ.extendDomain (insertEquiv T a) ⟨a, Finset.mem_insert_self a T⟩ =
        ⟨a, Finset.mem_insert_self a T⟩ :=
      Equiv.Perm.extendDomain_apply_not_subtype σ (insertEquiv T a) ha
    have h2 : ∀ t : {i // i ∈ T}, σ.extendDomain (insertEquiv T a) (insertIncl T a t) =
        insertIncl T a (σ t) :=
      fun t => Equiv.Perm.extendDomain_apply_image σ (insertEquiv T a) t
    simp only [SetOrdering.cons, List.map_cons, List.map_map, h1, hy]
    exact congrArg _ (List.map_congr_left fun t _ => (h2 t).symm)
  · rw [Equiv.Perm.sign_extendDomain, map_sub, map_zsmul, FreeAbelianGroup.map_of_apply,
      FreeAbelianGroup.map_of_apply]

/-- The map `E(T) → E(Ta)`, for `a` outside `T`, that sends the class of a linear order `x` on
`T` to the class of `ax`. -/
def orientationMap (T : Finset I) (a : I) (ha : a ∉ T) :
    OrientationGroup T →+ OrientationGroup (insert a T) :=
  QuotientAddGroup.map _ _ (FreeAbelianGroup.map (SetOrdering.cons ha))
    (closure_orientationRelators_le_comap T a ha)

/-- The map `E(T) → E(Ta)` sends the class of a linear order `x` to the class of `ax`. -/
theorem orientationMap_mk (T : Finset I) (a : I) (ha : a ∉ T) (x : SetOrdering T) :
    orientationMap T a ha (OrientationGroup.mk x) = OrientationGroup.mk (x.cons ha) := by
  unfold orientationMap OrientationGroup.mk
  rw [QuotientAddGroup.map_mk, FreeAbelianGroup.map_of_apply]

/-- In `E(T)` the class of a linear order `x` is `ε` times the class of `y`, where `ε` is the
sign of the permutation that carries `x` to `y`. -/
theorem OrientationGroup.mk_eq_zsmul {T : Finset I} (x y : SetOrdering T)
    (σ : Equiv.Perm {i // i ∈ T}) (h : y.1 = x.1.map σ) :
    OrientationGroup.mk x = (Equiv.Perm.sign σ : ℤ) • OrientationGroup.mk y := by
  have hmem : FreeAbelianGroup.of x - (Equiv.Perm.sign σ : ℤ) • FreeAbelianGroup.of y ∈
      orientationRelators T := ⟨x, y, σ, h, rfl⟩
  have h' := AddSubgroup.neg_mem _ (AddSubgroup.subset_closure hmem)
  rw [neg_sub', sub_neg_eq_add] at h'
  unfold OrientationGroup.mk
  rw [← QuotientAddGroup.mk_zsmul]
  exact QuotientAddGroup.eq.2 h'

/-- A linear order on a set as a linear order on an equal set. -/
def SetOrdering.cast {T₁ T₂ : Finset I} (h : T₁ = T₂) (x : SetOrdering T₁) :
    SetOrdering T₂ :=
  ⟨x.1.map fun t => ⟨t.1, h ▸ t.2⟩, by
    subst h
    simpa using x.2⟩

/-- The identification of the orientation groups of two equal sets carries the class of a linear
order to the class of the same linear order. -/
theorem OrientationGroup.eqToHom_mk {T₁ T₂ : Finset I} (h : T₁ = T₂)
    (x : SetOrdering T₁) :
    (eqToHom (congrArg (fun T => AddCommGrpCat.of (OrientationGroup T)) h)).hom
        (OrientationGroup.mk x) = OrientationGroup.mk (x.cast h) := by
  subst h
  simp [SetOrdering.cast]

/-- The two composites `E(T) → E(Ta) → E(Tab)` and `E(T) → E(Tb) → E(Tab)` add up to zero: the
first sends the class of `x` to the class of `bax`, the second to the class of `abx`. -/
theorem orientationMap_anticomm (T : Finset I) (a b : I) (ha : a ∉ T) (hb : b ∉ T)
    (hab : b ∉ insert a T) (hba : a ∉ insert b T) :
    AddCommGrpCat.ofHom (orientationMap T a ha) ≫
        AddCommGrpCat.ofHom (orientationMap (insert a T) b hab) +
      AddCommGrpCat.ofHom (orientationMap T b hb) ≫
        AddCommGrpCat.ofHom (orientationMap (insert b T) a hba) ≫
          eqToHom (congrArg (fun T => AddCommGrpCat.of (OrientationGroup T))
            (Finset.insert_comm a b T)) = 0 := by
  have hne : a ≠ b := fun e => hab (e ▸ Finset.mem_insert_self _ _)
  refine AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _
    (FreeAbelianGroup.lift_ext _ _ fun x => ?_))
  have e := OrientationGroup.eqToHom_mk (Finset.insert_comm a b T) ((x.cons hb).cons hba)
  have r := OrientationGroup.mk_eq_zsmul ((x.cons ha).cons hab)
    (((x.cons hb).cons hba).cast (Finset.insert_comm a b T))
    (Equiv.swap ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_self a T)⟩
      ⟨b, Finset.mem_insert_self b _⟩) (by
      simp only [SetOrdering.cons, SetOrdering.cast, List.map_cons, List.map_map]
      refine congrArg₂ List.cons (Equiv.swap_apply_right _ _).symm
        (congrArg₂ List.cons (Equiv.swap_apply_left _ _).symm
          (List.map_congr_left fun t _ => ?_))
      have h1 : t.1 ≠ a := fun h => ha (h ▸ t.2)
      have h2 : t.1 ≠ b := fun h => hb (h ▸ t.2)
      exact (Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Subtype.val h))
        (fun h => h2 (congrArg Subtype.val h))).symm)
  rw [Equiv.Perm.sign_swap fun h => hne (congrArg Subtype.val h)] at r
  show orientationMap (insert a T) b hab (orientationMap T a ha (OrientationGroup.mk x)) +
    (eqToHom (congrArg (fun T => AddCommGrpCat.of (OrientationGroup T))
      (Finset.insert_comm a b T))).hom (orientationMap (insert b T) a hba
        (orientationMap T b hb (OrientationGroup.mk x))) = 0
  rw [orientationMap_mk, orientationMap_mk, orientationMap_mk, orientationMap_mk, e, r]
  simp

/-- The **orientation skew cube** `E_I` of an index set `I`: the skew-commutative `I`-cube of
abelian groups whose object at a subset `T` is the orientation group `E(T)`, the free abelian
group on the linear orders on `T` modulo the relations `x = ε y` for every two linear orders
`x`, `y`, with `ε = 1` when `y` is obtained from `x` by an even number of transpositions of two
elements and `ε = -1` otherwise, a group isomorphic to `ℤ`; and whose structure map from `T` to
`Ta`, for `a` outside `T`, is the isomorphism `E(T) → E(Ta)` that sends the class of a linear
order `x` on `T` to the class of `ax`, the linear order on `Ta` in which `a` comes first and the
elements of `T` follow in the order `x`.

See more: khovanov-functor-valued-tangles p.32
See more: khovanov-functor-valued-tangles p.32
Convention: the index set is any type with decidable equality and the subsets are its finite subsets, which are all its subsets when `I` is finite, as for `KhovanovB.SkewCube`; a linear order on `T` is the list of the elements of `T` from the first to the last. -/
def orientationCube (I : Type u) [DecidableEq I] : SkewCube I AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of (OrientationGroup T)
  map T a ha := AddCommGrpCat.ofHom (orientationMap T a ha)
  anticomm := orientationMap_anticomm

end KhovanovB
