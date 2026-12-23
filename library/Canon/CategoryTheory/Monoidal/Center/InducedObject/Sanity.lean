/-
Tests for induced and coinduced objects of the Drinfeld centre.
-/
import Canon.CategoryTheory.Monoidal.Center.InducedObject
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Tests for induced objects of the centre

* An adjoint of forgetting gives induced objects at every object, and conversely.
* An induced object is unique up to a unique isomorphism under the map from `X`.
* For sets with the cartesian product every object of the centre has the symmetry as half-braiding,
  so a set with its symmetry is induced and coinduced from itself through its identity; a map
  which is not bijective exhibits neither.
* For the subsets of a group with the pointwise product an element induces its conjugacy class and,
  unless it is central, coinduces the empty set: induction is not the identity, and the two sides
  differ.
-/

noncomputable section

namespace CategoryTheory.Center.InducedObjectSanity

open MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A left adjoint of forgetting gives induced objects, through the unit. -/
theorem isInducedObject_of_adjunction {L : C ⥤ Center C} (adj : L ⊣ Center.forget C) (X : C) :
    IsInducedObject (L.obj X) (adj.unit.app X) := fun Z =>
  (show (fun f : L.obj X ⟶ Z => adj.unit.app X ≫ f.f) = adj.homEquiv X Z from
    funext fun f => (Adjunction.homEquiv_unit adj (X := X) (Y := Z) (f := f)).symm) ▸
    (adj.homEquiv X Z).bijective

/-- A right adjoint of forgetting gives coinduced objects, through the counit. -/
theorem isCoinducedObject_of_adjunction {R : C ⥤ Center C} (adj : Center.forget C ⊣ R) (X : C) :
    IsCoinducedObject (R.obj X) (adj.counit.app X) := fun Z =>
  (show (fun f : Z ⟶ R.obj X => f.f ≫ adj.counit.app X) = (adj.homEquiv Z X).symm from
    funext fun f => (Adjunction.homEquiv_counit adj (X := Z) (Y := X) (g := f)).symm) ▸
    (adj.homEquiv Z X).symm.bijective

/-- Conversely, induced objects at every object make forgetting a right adjoint. -/
theorem isRightAdjoint_forget
    (h : ∀ X : C, ∃ (Y : Center C) (i : X ⟶ Y.1), IsInducedObject Y i) :
    (Center.forget C).IsRightAdjoint := by
  refine Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (funext fun X => eq_true ?_)
  obtain ⟨Y, i, hi⟩ := h X
  exact Functor.CorepresentableBy.isCorepresentable
    { homEquiv := fun {Z} => Equiv.ofBijective _ (hi Z)
      homEquiv_comp := fun g f => (Category.assoc i f.f g.f).symm }

/-- Two objects induced from one are isomorphic by exactly one map under the object. -/
theorem existsUnique_comparison {X : C} {Y Y' : Center C} {i : X ⟶ Y.1} {i' : X ⟶ Y'.1}
    (h : IsInducedObject Y i) :
    ∃! f : Y ⟶ Y', i ≫ f.f = i' := by
  exact (h Y').existsUnique i'

/-- The comparison of two induced objects is an isomorphism. -/
theorem nonempty_iso {X : C} {Y Y' : Center C} {i : X ⟶ Y.1} {i' : X ⟶ Y'.1}
    (h : IsInducedObject Y i) (h' : IsInducedObject Y' i') : Nonempty (Y ≅ Y') := by
  obtain ⟨f, hf⟩ := (h Y').2 i'
  obtain ⟨g, hg⟩ := (h' Y).2 i
  simp only at hf hg
  refine ⟨⟨f, g, (h Y).1 ?_, (h' Y').1 ?_⟩⟩
  · simp [reassoc_of% hf, hg]
  · simp [reassoc_of% hg, hf]

end General

section Sets

/-- For sets, the half-braiding of every object of the centre is the symmetry. -/
theorem halfBraiding_apply (Z : Center (Type)) (U : Type) (z : Z.1) (u : U) :
    (Z.2.β U).hom (z, u) = (u, z) := by
  have hnat : ∀ {V W : Type} (g : V ⟶ W) (z : Z.1) (v : V),
      (Z.2.β W).hom (z, g v) =
        (g ((Z.2.β V).hom (z, v)).1, ((Z.2.β V).hom (z, v)).2) := fun g z v => by
    exact congrArg (fun m : Z.1 ⊗ _ ⟶ _ ⊗ Z.1 => m (z, v)) (Z.2.naturality g)
  have hpre : ∀ z, ((Z.2.β PUnit).hom (z, PUnit.unit)).2 = z := fun z => by
    have hinj : Function.Injective fun z => (Z.2.β PUnit).hom (z, PUnit.unit) := fun a b h =>
      congrArg (fun q : Z.1 × PUnit => q.1) (((Z.2.β PUnit).toEquiv).injective h)
    have hm := congrArg (fun m : Z.1 ⊗ (PUnit × PUnit) ⟶ (PUnit × PUnit) ⊗ Z.1 =>
      (m (z, (PUnit.unit, PUnit.unit))).2) (Z.2.monoidal PUnit PUnit)
    have hn := hnat (↾fun _ : PUnit => ((PUnit.unit : PUnit), (PUnit.unit : PUnit))) z PUnit.unit
    exact hinj (Prod.ext rfl (hm.symm.trans (congrArg (fun q : (PUnit × PUnit) × Z.1 => q.2) hn)))
  have := hnat (↾fun _ : PUnit => u) z PUnit.unit
  exact this.trans (Prod.ext rfl (hpre z))

/-- For sets every map underlies a morphism of the centre. -/
def homMk {Y Z : Center (Type)} (g : Y.1 ⟶ Z.1) : Y ⟶ Z where
  f := g
  comm U := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨y, u⟩ := p
    simp only [types_comp_apply]
    exact (halfBraiding_apply Z U (g y) u).trans
      (congrArg (U ◁ g) (halfBraiding_apply Y U y u)).symm

/-- The set `X` with the symmetry is induced from `X` through the identity. -/
theorem isInducedObject_ofBraided (X : Type) :
    IsInducedObject (((Center.ofBraided (Type)).obj X)) (𝟙 X) := fun Z => by
  exact ⟨fun f g h => Center.ext _ _ ((Category.id_comp f.f).symm.trans
      (h.trans (Category.id_comp g.f))), fun g => ⟨homMk g, Category.id_comp g⟩⟩

/-- The set `X` with the symmetry is coinduced from `X` through the identity. -/
theorem isCoinducedObject_ofBraided (X : Type) :
    IsCoinducedObject (((Center.ofBraided (Type)).obj X)) (𝟙 X) := fun Z => by
  exact ⟨fun f g h => Center.ext _ _ ((Category.comp_id f.f).symm.trans
      (h.trans (Category.comp_id g.f))), fun g => ⟨homMk g, Category.comp_id g⟩⟩

/-- A map which is not onto does not induce: a one-point set into two points. -/
theorem not_isInducedObject_inclusion :
    ¬ IsInducedObject ((Center.ofBraided (Type)).obj Bool) (↾fun _ : PUnit => true) := fun h => by
  have := (h ((Center.ofBraided (Type)).obj Bool)).1
    (a₁ := homMk (↾fun _ : Bool => true)) (a₂ := homMk (↾id)) rfl
  have e : true = false := congrArg (fun m : Bool ⟶ Bool => m false)
    (congrArg Center.Hom.f this)
  exact Bool.false_ne_true e.symm

/-- A map which identifies two points does not induce. -/
theorem not_isInducedObject_projection :
    ¬ IsInducedObject ((Center.ofBraided (Type)).obj PUnit) (↾fun _ : Bool => PUnit.unit) :=
  fun h => by
  obtain ⟨f, hf⟩ := (h ((Center.ofBraided (Type)).obj Bool)).2 (↾id)
  have e₁ : f.f PUnit.unit = false := ConcreteCategory.congr_hom hf (false : Bool)
  have e₂ : f.f PUnit.unit = true := ConcreteCategory.congr_hom hf (true : Bool)
  exact Bool.false_ne_true (e₁.symm.trans e₂)

/-- A map which identifies two points does not coinduce. -/
theorem not_isCoinducedObject_projection :
    ¬ IsCoinducedObject ((Center.ofBraided (Type)).obj Bool) (↾fun _ : Bool => PUnit.unit) :=
  fun h => by
  have := (h ((Center.ofBraided (Type)).obj Bool)).1
    (a₁ := homMk (↾fun _ : Bool => true)) (a₂ := homMk (↾id)) rfl
  have e : true = false := congrArg (fun m : Bool ⟶ Bool => m false)
    (congrArg Center.Hom.f this)
  exact Bool.false_ne_true e.symm

/-- A map which is not onto does not coinduce. -/
theorem not_isCoinducedObject_inclusion :
    ¬ IsCoinducedObject ((Center.ofBraided (Type)).obj PUnit) (↾fun _ : PUnit => true) :=
  fun h => by
  obtain ⟨f, hf⟩ := (h ((Center.ofBraided (Type)).obj Bool)).2 (↾id)
  have e : true = false := congrArg (fun m : Bool ⟶ Bool => m false) hf
  exact Bool.false_ne_true e.symm

end Sets

section Subsets

open scoped Pointwise

/-- The subsets of `G` ordered by inclusion, to carry the pointwise product as tensor product. -/
@[ext] structure SubsetsOf (G : Type) where
  /-- The set of elements. -/
  elems : Set G

variable {G : Type} [Group G]

instance instPreorderSubsetsOf : Preorder (SubsetsOf G) := Preorder.lift SubsetsOf.elems

instance instMonoidalCategoryStructSubsetsOf : MonoidalCategoryStruct (SubsetsOf G) where
  tensorObj a b := ⟨a.elems * b.elems⟩
  whiskerLeft _ _ _ f := homOfLE (Set.mul_subset_mul_left (leOfHom f))
  whiskerRight f _ := homOfLE (Set.mul_subset_mul_right (leOfHom f))
  tensorUnit := ⟨1⟩
  associator _ _ _ := eqToIso (SubsetsOf.ext (mul_assoc _ _ _))
  leftUnitor _ := eqToIso (SubsetsOf.ext (one_mul _))
  rightUnitor _ := eqToIso (SubsetsOf.ext (mul_one _))
  tensorHom f g := homOfLE (Set.mul_subset_mul (leOfHom f) (leOfHom g))

instance instMonoidalCategorySubsetsOf : MonoidalCategory (SubsetsOf G) where
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- A set closed under conjugation is an object of the centre of the subsets. -/
def invariantObj (S : Set G) (hS : ∀ c, ∀ a ∈ S, c * a * c⁻¹ ∈ S) : Center (SubsetsOf G) :=
  ⟨⟨S⟩, {
    β := fun U => eqToIso (SubsetsOf.ext (show S * U.elems = U.elems * S by
      ext x
      constructor
      · rintro ⟨a, ha, u, hu, rfl⟩
        exact ⟨u, hu, u⁻¹ * a * u, by simpa using hS u⁻¹ a ha, by group⟩
      · rintro ⟨u, hu, a, ha, rfl⟩
        exact ⟨u * a * u⁻¹, hS u a ha, u, hu, by group⟩))
    monoidal := fun _ _ => Subsingleton.elim _ _
    naturality := fun _ => Subsingleton.elim _ _ }⟩

/-- The underlying set of an object of the centre is closed under conjugation. -/
theorem conj_mem (Z : Center (SubsetsOf G)) {a : G} (ha : a ∈ Z.1.elems) (c : G) :
    c * a * c⁻¹ ∈ Z.1.elems := by
  obtain ⟨b, hb, u, hu, hbu⟩ :=
    leOfHom (Z.2.β ⟨{c}⟩).inv (show c * a ∈ ({c} : Set G) * Z.1.elems from ⟨c, rfl, a, ha, rfl⟩)
  obtain rfl : u = c := hu
  rw [← hbu]
  simpa using hb

/-- A morphism of the centre of the subsets is an inclusion. -/
def homOfSubset {Y Z : Center (SubsetsOf G)} (h : Y.1.elems ⊆ Z.1.elems) : Y ⟶ Z where
  f := homOfLE h
  comm _ := Subsingleton.elim _ _

/-- An element induces its conjugacy class. -/
theorem isInducedObject_conjugates (g : G) :
    IsInducedObject (X := (⟨{g}⟩ : SubsetsOf G))
      (invariantObj {h | IsConj g h} fun c _ ha => ha.trans (isConj_iff.2 ⟨c, rfl⟩))
      (homOfLE (Set.singleton_subset_iff.2 (IsConj.refl g))) := fun Z =>
  ⟨fun _ _ _ => Center.ext _ _ (Subsingleton.elim _ _), fun f => ⟨homOfSubset fun _ ha => by
    obtain ⟨c, rfl⟩ := isConj_iff.1 ha
    exact conj_mem Z (leOfHom f (Set.mem_singleton g)) c, Subsingleton.elim _ _⟩⟩

/-- An element which is not central coinduces the empty set. -/
theorem isCoinducedObject_empty {g c : G} (hc : c * g * c⁻¹ ≠ g) :
    IsCoinducedObject (X := (⟨{g}⟩ : SubsetsOf G))
      (invariantObj ∅ fun _ _ ha => ha.elim) (homOfLE (Set.empty_subset _)) := fun Z =>
  ⟨fun _ _ _ => Center.ext _ _ (Subsingleton.elim _ _), fun f => ⟨homOfSubset fun a ha => by
    have ha' : a = g := leOfHom f ha
    subst ha'
    exact (hc (leOfHom f (conj_mem Z ha c))).elim, Subsingleton.elim _ _⟩⟩

/-- In the permutations of three letters the class of a transposition, which is what it induces,
consists of the three transpositions. -/
theorem conjugates_swap :
    {h : Equiv.Perm (Fin 3) | IsConj (Equiv.swap 0 1) h} =
      {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by
  ext h
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, isConj_iff]
  revert h
  decide

/-- For a transposition of three letters no object induced from it has it alone as its underlying
set. -/
theorem not_isInducedObject_singleton (Y : Center (SubsetsOf (Equiv.Perm (Fin 3))))
    (i : (⟨{Equiv.swap 0 1}⟩ : SubsetsOf (Equiv.Perm (Fin 3))) ⟶ Y.1) (h : IsInducedObject Y i) :
    Y.1.elems ≠ {Equiv.swap 0 1} := fun hY => by
  obtain ⟨e⟩ := nonempty_iso h (isInducedObject_conjugates (Equiv.swap 0 1))
  have hmem : Equiv.swap 0 2 ∈ Y.1.elems := leOfHom e.inv.f
    ((conjugates_swap ▸ Or.inr (Or.inl rfl) :
      Equiv.swap 0 2 ∈ {h : Equiv.Perm (Fin 3) | IsConj (Equiv.swap 0 1) h}))
  rw [hY, Set.mem_singleton_iff] at hmem
  exact absurd hmem (by decide)

end Subsets

end CategoryTheory.Center.InducedObjectSanity

end
