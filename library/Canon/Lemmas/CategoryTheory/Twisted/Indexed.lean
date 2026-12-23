/-
Families of objects of a differential graded symmetric monoidal category, as a category of its own.
-/
import Canon.Lemmas.CategoryTheory.Twisted.HomotopyEquivalence

/-!
# Families of objects closed under unions

Let `x : S → C` be a family of objects of a differential graded symmetric monoidal category, with a
binary operation on `S` and closed isomorphisms between the unions of objects of the family and the
objects at the products of their indices. Then the morphisms between the objects of the family form
a differential graded symmetric monoidal category whose objects are the elements of `S`. No
coherence is asked of the isomorphisms. The category is small if `S` is, however large `C` may be.

## Main definitions

* `CategoryTheory.ObjectFamily`: a family with isomorphisms between unions.
* `CategoryTheory.ObjectFamily.Index`: the category of its indices.
-/

universe w v u u' v' t

noncomputable section

namespace CategoryTheory

open ChainDGCategory ChainFactorization DGSymmetricMonoidalCategory

/-- A family of objects of `C` whose unions belong to it up to closed isomorphisms. -/
structure ObjectFamily (R : Type w) [CommRing R] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear R C] [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] {S : Type t}
    (op : S → S → S) where
  /-- The objects. -/
  obj : S → C
  /-- The isomorphisms. -/
  iso : ∀ s t, tensorObj (obj s) (obj t) ≅ obj (op s t)
  iso_mem : ∀ s t, closedDegZero C (iso s t).hom

namespace ObjectFamily

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] {S : Type t} {op : S → S → S}
  (x : ObjectFamily R C op)

theorem inv_mem (s t : S) : closedDegZero C (x.iso s t).inv :=
  closedDegZero_iso_inv _ (x.iso_mem s t)

section Charts

variable {P P' Q Q' T T' : C} {s s' t t' r r' : S} {e : P ⟶ x.obj s} {e' : P' ⟶ x.obj s'}
  {k : Q ⟶ x.obj t} {k' : Q' ⟶ x.obj t'} {m : T ⟶ x.obj r}

/-- The morphism from a union of two objects to an object of the family that morphisms from the two
objects give. -/
def chart (e : P ⟶ x.obj s) (k : Q ⟶ x.obj t) : tensorObj P Q ⟶ x.obj (op s t) :=
  tensorHom e k ≫ (x.iso s t).hom

theorem closedDegZero_chart (he : closedDegZero C e) (hk : closedDegZero C k) :
    closedDegZero C (x.chart e k) :=
  (closedDegZero C).comp_mem _ _ (closedDegZero_tensorHom he hk) (x.iso_mem s t)

theorem isIso_chart [IsIso e] [IsIso k] (he : closedDegZero C e) (hk : closedDegZero C k) :
    IsIso (x.chart e k) :=
  have := isIso_tensorHom he hk
  inferInstanceAs (IsIso (tensorHom e k ≫ (x.iso s t).hom))

theorem chart_id (s t : S) : x.chart (𝟙 (x.obj s)) (𝟙 (x.obj t)) = (x.iso s t).hom := by
  rw [chart, tensorHom_id, Category.id_comp]

/-- The union of two morphisms between objects of the family. -/
def union (s s' t t' : S) : (x.obj s ⟶ x.obj s') →ₗ[R] (x.obj t ⟶ x.obj t') →ₗ[R]
    (x.obj (op s t) ⟶ x.obj (op s' t')) :=
  tensorHom.compr₂ (Linear.leftComp R _ (x.iso s t).inv ∘ₗ Linear.rightComp R _ (x.iso s' t').hom)

theorem union_apply (f : x.obj s ⟶ x.obj s') (g : x.obj t ⟶ x.obj t') :
    x.union s s' t t' f g = (x.iso s t).inv ≫ tensorHom f g ≫ (x.iso s' t').hom := rfl

theorem chart_union {f : P ⟶ P'} {g : Q ⟶ Q'} {f' : x.obj s ⟶ x.obj s'} {g' : x.obj t ⟶ x.obj t'}
    (he : e ∈ homDeg _ _ 0) (hk : k' ∈ homDeg _ _ 0) (hf : e ≫ f' = f ≫ e') (hg : k ≫ g' = g ≫ k') :
    x.chart e k ≫ x.union s s' t t' f' g' = tensorHom f g ≫ x.chart e' k' := by
  rw [chart, chart, union_apply, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
    ← Category.assoc, tensorHom_comp_of_left _ _ _ he, tensorHom_comp_of_right _ _ _ hk, hf, hg]

theorem isIso_chart_id (s t : S) : IsIso (x.chart (𝟙 (x.obj s)) (𝟙 (x.obj t))) :=
  x.isIso_chart ((closedDegZero C).id_mem _) ((closedDegZero C).id_mem _)

/-- The associator of the objects of the family. -/
def associator (s t r : S) : x.obj (op (op s t) r) ≅ x.obj (op s (op t r)) :=
  have h₁ := x.isIso_chart (e := (x.iso s t).hom) (k := 𝟙 (x.obj r)) (x.iso_mem s t)
    ((closedDegZero C).id_mem _)
  have h₂ := x.isIso_chart (e := 𝟙 (x.obj s)) (k := (x.iso t r).hom) ((closedDegZero C).id_mem _)
    (x.iso_mem t r)
  (@asIso _ _ _ _ _ h₁).symm ≪≫ DGSymmetricMonoidalCategory.associator _ _ _ ≪≫
    @asIso _ _ _ _ _ h₂

theorem chart_associator (he : closedDegZero C e) :
    x.chart (x.chart e k) m ≫ (x.associator s t r).hom =
      (DGSymmetricMonoidalCategory.associator P Q T).hom ≫ x.chart e (x.chart k m) := by
  have h₁ : x.chart (x.chart e k) m =
      tensorHom (tensorHom e k) m ≫ x.chart (x.iso s t).hom (𝟙 (x.obj r)) := by
    rw [chart, chart, chart, ← Category.assoc, tensorHom_comp_of_right _ _ _ (id_mem _),
      Category.comp_id]
  have h₂ : x.chart e (x.chart k m) =
      tensorHom e (tensorHom k m) ≫ x.chart (𝟙 (x.obj s)) (x.iso t r).hom := by
    rw [chart, chart, chart, ← Category.assoc, tensorHom_comp_of_left _ _ _ he.1,
      Category.comp_id]
  have h₃ := x.isIso_chart (e := (x.iso s t).hom) (k := 𝟙 (x.obj r)) (x.iso_mem s t)
    ((closedDegZero C).id_mem _)
  rw [h₁, h₂, associator, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc,
    IsIso.hom_inv_id_assoc, Iso.trans_hom, asIso_hom, ← Category.assoc, associator_naturality,
    Category.assoc]

/-- The symmetry of the objects of the family. -/
def braiding (s t : S) : x.obj (op s t) ≅ x.obj (op t s) :=
  (x.iso s t).symm ≪≫ DGSymmetricMonoidalCategory.braiding _ _ ≪≫ x.iso t s

theorem chart_braiding (he : closedDegZero C e) (hk : closedDegZero C k) :
    x.chart e k ≫ (x.braiding s t).hom =
      (DGSymmetricMonoidalCategory.braiding P Q).hom ≫ x.chart k e := by
  rw [chart, chart, braiding, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, ← Category.assoc, tensorHom_comp_braiding he hk, Category.assoc]

end Charts

section Laws

variable {s s' t t' r r' : S}

theorem closedDegZero_id (s : S) : closedDegZero C (𝟙 (x.obj s)) := (closedDegZero C).id_mem _

theorem closedDegZero_chart_id (s t : S) :
    closedDegZero C (x.chart (𝟙 (x.obj s)) (𝟙 (x.obj t))) :=
  x.closedDegZero_chart (x.closedDegZero_id s) (x.closedDegZero_id t)

theorem id_comp_eq (f : x.obj s ⟶ x.obj t) : 𝟙 (x.obj s) ≫ f = f ≫ 𝟙 (x.obj t) := by
  rw [Category.id_comp, Category.comp_id]

theorem chart_id_union (f : x.obj s ⟶ x.obj s') (g : x.obj t ⟶ x.obj t') :
    x.chart (𝟙 (x.obj s)) (𝟙 (x.obj t)) ≫ x.union s s' t t' f g =
      tensorHom f g ≫ x.chart (𝟙 (x.obj s')) (𝟙 (x.obj t')) :=
  x.chart_union (id_mem _) (id_mem _) (x.id_comp_eq f) (x.id_comp_eq g)

theorem isIso_chart₃ (s t r : S) : IsIso (x.chart (x.chart (𝟙 (x.obj s)) (𝟙 (x.obj t)))
    (𝟙 (x.obj r))) :=
  have := x.isIso_chart_id s t
  x.isIso_chart (x.closedDegZero_chart_id s t) (x.closedDegZero_id r)

theorem union_associator (f : x.obj s ⟶ x.obj s') (g : x.obj t ⟶ x.obj t')
    (h : x.obj r ⟶ x.obj r') :
    x.union _ _ _ _ (x.union _ _ _ _ f g) h ≫ (x.associator s' t' r').hom =
      (x.associator s t r).hom ≫ x.union _ _ _ _ f (x.union _ _ _ _ g h) := by
  have := x.isIso_chart₃ s t r
  rw [← cancel_epi (x.chart (x.chart (𝟙 (x.obj s)) (𝟙 (x.obj t))) (𝟙 (x.obj r))), ← Category.assoc,
    x.chart_union (x.closedDegZero_chart_id s t).1 (id_mem _) (x.chart_id_union f g)
      (x.id_comp_eq h), Category.assoc, x.chart_associator (x.closedDegZero_id s'),
    ← Category.assoc, associator_naturality, ← Category.assoc,
    x.chart_associator (x.closedDegZero_id s), Category.assoc, Category.assoc,
    x.chart_union (id_mem _) (x.closedDegZero_chart_id t' r').1 (x.id_comp_eq f)
      (x.chart_id_union g h)]

theorem union_pentagon (s t r q : S) :
    x.union _ _ _ _ (x.associator s t r).hom (𝟙 (x.obj q)) ≫ (x.associator s (op t r) q).hom ≫
        x.union _ _ _ _ (𝟙 (x.obj s)) (x.associator t r q).hom =
      (x.associator (op s t) r q).hom ≫ (x.associator s t (op r q)).hom := by
  have h₃ := x.isIso_chart₃ s t r
  have := x.isIso_chart (x.closedDegZero_chart (x.closedDegZero_chart_id s t)
    (x.closedDegZero_id r)) (x.closedDegZero_id q)
  have h₁ := x.chart_union (x.closedDegZero_chart (x.closedDegZero_chart_id s t)
    (x.closedDegZero_id r)).1 (id_mem _) (x.chart_associator (k := 𝟙 (x.obj t)) (m := 𝟙 (x.obj r))
      (x.closedDegZero_id s)) (x.id_comp_eq (𝟙 (x.obj q)))
  have h₂ := x.chart_union (id_mem _) (x.closedDegZero_chart (x.closedDegZero_id t)
    (x.closedDegZero_chart_id r q)).1 (x.id_comp_eq (𝟙 (x.obj s))) (x.chart_associator
      (k := 𝟙 (x.obj r)) (m := 𝟙 (x.obj q)) (x.closedDegZero_id t))
  rw [← cancel_epi (x.chart (x.chart (x.chart (𝟙 (x.obj s)) (𝟙 (x.obj t))) (𝟙 (x.obj r)))
      (𝟙 (x.obj q))), ← Category.assoc, h₁,
    Category.assoc, ← Category.assoc (x.chart _ _), x.chart_associator (x.closedDegZero_id s),
    Category.assoc, h₂, ← Category.assoc (x.chart _ _),
    x.chart_associator (x.closedDegZero_chart_id s t), Category.assoc,
    x.chart_associator (x.closedDegZero_id s), ← Category.assoc, ← Category.assoc,
    Category.assoc (tensorHom _ _), pentagon, Category.assoc]

theorem union_hexagon (s t r : S) :
    (x.associator s t r).hom ≫ (x.braiding s (op t r)).hom ≫ (x.associator t r s).hom =
      x.union _ _ _ _ (x.braiding s t).hom (𝟙 (x.obj r)) ≫ (x.associator t s r).hom ≫
        x.union _ _ _ _ (𝟙 (x.obj t)) (x.braiding s r).hom := by
  have := x.isIso_chart₃ s t r
  have h₁ := x.chart_union (x.closedDegZero_chart_id s t).1 (id_mem _) (x.chart_braiding
    (x.closedDegZero_id s) (x.closedDegZero_id t)) (x.id_comp_eq (𝟙 (x.obj r)))
  have h₂ := x.chart_union (id_mem _) (x.closedDegZero_chart_id r s).1 (x.id_comp_eq (𝟙 (x.obj t)))
    (x.chart_braiding (x.closedDegZero_id s) (x.closedDegZero_id r))
  rw [← cancel_epi (x.chart (x.chart (𝟙 (x.obj s)) (𝟙 (x.obj t))) (𝟙 (x.obj r))), ← Category.assoc,
    x.chart_associator (x.closedDegZero_id s), Category.assoc, ← Category.assoc (x.chart _ _),
    x.chart_braiding (x.closedDegZero_id s) (x.closedDegZero_chart_id t r), Category.assoc,
    x.chart_associator (x.closedDegZero_id t), ← Category.assoc (x.chart _ _), h₁, Category.assoc,
    ← Category.assoc (x.chart _ _), x.chart_associator (x.closedDegZero_id t), Category.assoc, h₂,
    ← Category.assoc, ← Category.assoc,
    Category.assoc (DGSymmetricMonoidalCategory.associator _ _ _).hom, hexagon, Category.assoc,
    Category.assoc]

theorem union_braiding {p q : ℤ} {f : x.obj s ⟶ x.obj s'} {g : x.obj t ⟶ x.obj t'}
    (hf : f ∈ homDeg _ _ p) (hg : g ∈ homDeg _ _ q) :
    x.union _ _ _ _ f g ≫ (x.braiding s' t').hom =
      (p * q).negOnePow • ((x.braiding s t).hom ≫ x.union _ _ _ _ g f) := by
  have := x.isIso_chart_id s t
  rw [← cancel_epi (x.chart (𝟙 (x.obj s)) (𝟙 (x.obj t))), ← Category.assoc, x.chart_id_union,
    Category.assoc,
    x.chart_braiding (x.closedDegZero_id s') (x.closedDegZero_id t'), ← Category.assoc,
    braiding_naturality hf hg, Units.smul_def, Units.smul_def, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, ← Category.assoc (x.chart _ _), x.chart_braiding (x.closedDegZero_id s)
      (x.closedDegZero_id t), Category.assoc, Category.assoc, x.chart_id_union]

theorem braiding_braiding (s t : S) :
    (x.braiding s t).hom ≫ (x.braiding t s).hom = 𝟙 (x.obj (op s t)) := by
  have := x.isIso_chart_id s t
  rw [← cancel_epi (x.chart (𝟙 (x.obj s)) (𝟙 (x.obj t))), ← Category.assoc,
    x.chart_braiding (x.closedDegZero_id s)
    (x.closedDegZero_id t), Category.assoc, x.chart_braiding (x.closedDegZero_id t)
      (x.closedDegZero_id s), ← Category.assoc, symmetry, Category.id_comp, Category.comp_id]

theorem union_id (s t : S) :
    x.union _ _ _ _ (𝟙 (x.obj s)) (𝟙 (x.obj t)) = 𝟙 (x.obj (op s t)) := by
  rw [union_apply, tensorHom_id, Category.id_comp, Iso.inv_hom_id]

theorem union_comp {s'' t'' : S} {p q : ℤ} {f : x.obj s ⟶ x.obj s'} (f' : x.obj s' ⟶ x.obj s'')
    (g : x.obj t ⟶ x.obj t') {g' : x.obj t' ⟶ x.obj t''} (hf : f ∈ homDeg _ _ p)
    (hg : g' ∈ homDeg _ _ q) : x.union _ _ _ _ f g ≫ x.union _ _ _ _ f' g' =
      (p * q).negOnePow • x.union _ _ _ _ (f ≫ f') (g ≫ g') := by
  have := x.isIso_chart_id s t
  rw [← cancel_epi (x.chart (𝟙 (x.obj s)) (𝟙 (x.obj t))), ← Category.assoc, x.chart_id_union,
    Category.assoc, x.chart_id_union,
    ← Category.assoc, tensorHom_comp _ _ hf hg, Units.smul_def, Units.smul_def,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, x.chart_id_union]

theorem union_mem {p q : ℤ} {f : x.obj s ⟶ x.obj s'} {g : x.obj t ⟶ x.obj t'}
    (hf : f ∈ homDeg _ _ p) (hg : g ∈ homDeg _ _ q) :
    x.union _ _ _ _ f g ∈ homDeg _ _ (p + q) :=
  comp_mem_of_left (x.inv_mem s t).1 (comp_mem_of_right (tensorHom_mem hf hg) (x.iso_mem s' t').1)

theorem d_union {p : ℤ} {f : x.obj s ⟶ x.obj s'} (g : x.obj t ⟶ x.obj t')
    (hf : f ∈ homDeg _ _ p) : d _ _ (x.union _ _ _ _ f g) =
      x.union _ _ _ _ (d _ _ f) g + p.negOnePow • x.union _ _ _ _ f (d _ _ g) := by
  simp only [union_apply, d_comp_of_left (x.inv_mem s t), d_comp_of_right _ (x.iso_mem s' t'),
    d_tensorHom g hf, Preadditive.add_comp, Preadditive.comp_add, Units.smul_def,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul]

theorem associator_mem (s t r : S) : closedDegZero C (x.associator s t r).hom := by
  have h₁ := x.closedDegZero_chart (x.iso_mem s t) (x.closedDegZero_id r)
  have h₂ := x.closedDegZero_chart (x.closedDegZero_id s) (x.iso_mem t r)
  have := x.isIso_chart (x.iso_mem s t) (x.closedDegZero_id r)
  exact (closedDegZero C).comp_mem _ _ (closedDegZero_inv _ h₁)
    ((closedDegZero C).comp_mem _ _ (DGSymmetricMonoidalCategory.associator_mem _ _ _) h₂)

theorem braiding_mem (s t : S) : closedDegZero C (x.braiding s t).hom :=
  (closedDegZero C).comp_mem _ _ (x.inv_mem s t) ((closedDegZero C).comp_mem _ _
    (DGSymmetricMonoidalCategory.braiding_mem _ _) (x.iso_mem t s))

end Laws

/-- The indices of a family of objects, as the objects of a category with the morphisms of `C`. -/
@[ext, nolint unusedArguments]
structure Index (_ : ObjectFamily R C op) : Type t where
  /-- The index. -/
  val : S

namespace Index

variable {x}

instance : Category (Index x) where
  Hom a b := x.obj a.val ⟶ x.obj b.val
  id a := 𝟙 (x.obj a.val)
  comp f g := CategoryStruct.comp (obj := C) f g
  id_comp f := Category.id_comp (obj := C) f
  comp_id f := Category.comp_id (obj := C) f
  assoc f g h := Category.assoc (obj := C) f g h

instance : Preadditive (Index x) where
  homGroup a b := inferInstanceAs (AddCommGroup (x.obj a.val ⟶ x.obj b.val))
  add_comp _ _ _ f f' g := Preadditive.add_comp (C := C) _ _ _ f f' g
  comp_add _ _ _ f g g' := Preadditive.comp_add (C := C) _ _ _ f g g'

instance : Linear R (Index x) where
  homModule a b := inferInstanceAs (Module R (x.obj a.val ⟶ x.obj b.val))
  smul_comp _ _ _ r f g := Linear.smul_comp (C := C) _ _ _ r f g
  comp_smul _ _ _ f r g := Linear.comp_smul (C := C) _ _ _ f r g

instance : ChainDGCategory R (Index x) where
  homDeg a b := homDeg (x.obj a.val) (x.obj b.val)
  decomposition a b := ChainDGCategory.decomposition (x.obj a.val) (x.obj b.val)
  d a b := d (x.obj a.val) (x.obj b.val)
  d_mem h := d_mem (C := C) h
  d_d f := d_d (C := C) f
  id_mem a := id_mem (x.obj a.val)
  comp_mem hf hg := comp_mem (C := C) hf hg
  d_comp f _ hg := d_comp (C := C) f hg

/-- An isomorphism of two objects of the family. -/
def isoMk {a b : Index x} (e : x.obj a.val ≅ x.obj b.val) : a ≅ b where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

instance : DGSymmetricMonoidalCategory R (Index x) where
  tensorObj a b := ⟨op a.val b.val⟩
  tensorHom {a a' b b'} := x.union a.val a'.val b.val b'.val
  tensorHom_mem hf hg := x.union_mem hf hg
  d_tensorHom g hf := x.d_union g hf
  tensorHom_id a b := x.union_id a.val b.val
  tensorHom_comp f' g _ hf hg' := x.union_comp f' g hf hg'
  associator a b c := isoMk (x.associator a.val b.val c.val)
  associator_mem a b c := x.associator_mem a.val b.val c.val
  associator_naturality f g h := x.union_associator f g h
  braiding a b := isoMk (x.braiding a.val b.val)
  braiding_mem a b := x.braiding_mem a.val b.val
  braiding_naturality hf hg := x.union_braiding hf hg
  pentagon a b c e := x.union_pentagon a.val b.val c.val e.val
  hexagon a b c := x.union_hexagon a.val b.val c.val
  symmetry a b := x.braiding_braiding a.val b.val

variable (x)

/-- The functor from the indices of a family of objects to the objects. -/
@[simps obj μ]
def eval : DGSymmetricMonoidalFunctor R (Index x) C where
  obj a := x.obj a.val
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem hf := hf
  map_d _ := rfl
  μ a b := (x.iso a.val b.val).hom
  μ_mem a b := x.iso_mem a.val b.val
  μ_natural f g := by
    have h := x.chart_id_union f g
    rw [x.chart_id, x.chart_id] at h
    exact h.symm
  associativity a b c := by
    have h := x.chart_associator (k := 𝟙 (x.obj b.val)) (m := 𝟙 (x.obj c.val))
      (x.closedDegZero_id a.val)
    rw [x.chart_id, x.chart_id, chart, chart, Category.assoc] at h
    exact h
  symmetry a b := by
    have h := x.chart_braiding (x.closedDegZero_id a.val) (x.closedDegZero_id b.val)
    rw [x.chart_id, x.chart_id] at h
    exact h.symm

end Index

section Map

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] [ChainDGCategory R D]
  [DGSymmetricMonoidalCategory R D] {x} {y : ObjectFamily R D op}
  {F : DGSymmetricMonoidalFunctor R C D} (e : ∀ s, F.obj (x.obj s) ≅ y.obj s)

/-- The map of morphisms of the functor `ObjectFamily.map`. -/
def mapHom (s t : S) : (x.obj s ⟶ x.obj t) →ₗ[R] (y.obj s ⟶ y.obj t) :=
  Linear.leftComp R _ (e s).inv ∘ₗ Linear.rightComp R _ (e t).hom ∘ₗ
    LeftModule.restrictScalarsMonoidalMap F (x.obj s) (x.obj t)

theorem mapHom_apply {s t : S} (f : x.obj s ⟶ x.obj t) :
    mapHom e s t f = (e s).inv ≫ F.map f ≫ (e t).hom := rfl

theorem hom_mapHom {s t : S} (f : x.obj s ⟶ x.obj t) :
    (e s).hom ≫ mapHom e s t f = F.map f ≫ (e t).hom := by
  rw [mapHom_apply, Iso.hom_inv_id_assoc]

variable (he : ∀ s, closedDegZero D (e s).hom)

include he in
theorem isIso_chart_hom (s t : S) : IsIso (y.chart (e s).hom (e t).hom) :=
  y.isIso_chart (he s) (he t)

/-- The comparison maps of the functor `ObjectFamily.map`. -/
def comparison (s t : S) : y.obj (op s t) ⟶ y.obj (op s t) :=
  have := isIso_chart_hom e he s t
  inv (y.chart (e s).hom (e t).hom) ≫ F.μ (x.obj s) (x.obj t) ≫ F.map (x.iso s t).hom ≫
    (e (op s t)).hom

theorem chart_comparison (s t : S) : y.chart (e s).hom (e t).hom ≫ comparison e he s t =
    (F.μ (x.obj s) (x.obj t) ≫ F.map (x.iso s t).hom) ≫ (e (op s t)).hom := by
  have := isIso_chart_hom e he s t
  rw [comparison, IsIso.hom_inv_id_assoc, Category.assoc]

theorem comparison_natural {s s' t t' : S} (f : x.obj s ⟶ x.obj s') (g : x.obj t ⟶ x.obj t') :
    y.union _ _ _ _ (mapHom e s s' f) (mapHom e t t' g) ≫ comparison e he s' t' =
      comparison e he s t ≫ mapHom e _ _ (x.union _ _ _ _ f g) := by
  have := isIso_chart_hom e he s t
  have h : F.map (x.iso s t).hom ≫ F.map (x.union _ _ _ _ f g) =
      F.map (tensorHom f g) ≫ F.map (x.iso s' t').hom := by
    rw [← F.map_comp, ← F.map_comp, union_apply, Iso.hom_inv_id_assoc]
  rw [← cancel_epi (y.chart (e s).hom (e t).hom), ← Category.assoc,
    y.chart_union (he s).1 (he t').1 (hom_mapHom e f) (hom_mapHom e g), Category.assoc,
    chart_comparison, ← Category.assoc (y.chart _ _), chart_comparison]
  simp only [Category.assoc, hom_mapHom]
  rw [reassoc_of% h, reassoc_of% F.μ_natural f g]

theorem comparison_symmetry (s t : S) : (y.braiding s t).hom ≫ comparison e he t s =
    comparison e he s t ≫ mapHom e _ _ (x.braiding s t).hom := by
  have := isIso_chart_hom e he s t
  have h : F.map (x.iso s t).hom ≫ F.map (x.braiding s t).hom =
      F.map (DGSymmetricMonoidalCategory.braiding _ _).hom ≫ F.map (x.iso t s).hom := by
    rw [← F.map_comp, ← F.map_comp, braiding, Iso.trans_hom, Iso.symm_hom, Iso.trans_hom,
      Iso.hom_inv_id_assoc]
  rw [← cancel_epi (y.chart (e s).hom (e t).hom), ← Category.assoc, y.chart_braiding (he s) (he t),
    Category.assoc, chart_comparison, ← Category.assoc (y.chart _ _), chart_comparison]
  simp only [Category.assoc, hom_mapHom]
  rw [reassoc_of% h, reassoc_of% F.symmetry (x.obj s) (x.obj t)]

theorem comparison_associativity (s t r : S) :
    y.union _ _ _ _ (comparison e he s t) (𝟙 (y.obj r)) ≫ comparison e he (op s t) r ≫
        mapHom e _ _ (x.associator s t r).hom =
      (y.associator s t r).hom ≫ y.union _ _ _ _ (𝟙 (y.obj s)) (comparison e he t r) ≫
        comparison e he s (op t r) := by
  have h₀ := isIso_chart_hom e he s t
  have hst := y.closedDegZero_chart (he s) (he t)
  have := y.isIso_chart hst (he r)
  have h₁ : tensorHom (F.μ (x.obj s) (x.obj t) ≫ F.map (x.iso s t).hom) (𝟙 (F.obj (x.obj r))) ≫
      F.μ _ _ = tensorHom (F.μ _ _) (𝟙 _) ≫ F.μ _ _ ≫
        F.map (tensorHom (x.iso s t).hom (𝟙 (x.obj r))) := by
    rw [← F.μ_natural, ← Category.assoc, tensorHom_comp_of_right _ _ _ (F.map_mem (id_mem _)),
      F.map_id, Category.comp_id]
  have h₂ : tensorHom (𝟙 (F.obj (x.obj s))) (F.μ (x.obj t) (x.obj r) ≫ F.map (x.iso t r).hom) ≫
      F.μ _ _ = tensorHom (𝟙 _) (F.μ _ _) ≫ F.μ _ _ ≫
        F.map (tensorHom (𝟙 (x.obj s)) (x.iso t r).hom) := by
    rw [← F.μ_natural, ← Category.assoc, tensorHom_comp_of_left _ _ _ (id_mem _), F.map_id,
      Category.comp_id]
  have h₃ : F.map (tensorHom (x.iso s t).hom (𝟙 (x.obj r))) ≫ F.map (x.iso (op s t) r).hom ≫
      F.map (x.associator s t r).hom = F.map (DGSymmetricMonoidalCategory.associator _ _ _).hom ≫
        F.map (tensorHom (𝟙 (x.obj s)) (x.iso t r).hom) ≫ F.map (x.iso s (op t r)).hom := by
    have h := x.chart_associator (k := 𝟙 (x.obj t)) (m := 𝟙 (x.obj r)) (x.closedDegZero_id s)
    rw [x.chart_id, x.chart_id] at h
    simp only [← F.map_comp]
    exact congrArg F.map ((Category.assoc _ _ _).symm.trans h)
  rw [← cancel_epi (y.chart (y.chart (e s).hom (e t).hom) (e r).hom), ← Category.assoc,
    y.chart_union hst.1 (he r).1 (chart_comparison e he s t)
      ((Category.comp_id _).trans (Category.id_comp _).symm), Category.assoc,
    ← Category.assoc (y.chart _ _), chart_comparison, ← Category.assoc (y.chart _ _),
    y.chart_associator (he s), Category.assoc (DGSymmetricMonoidalCategory.associator _ _ _).hom,
    ← Category.assoc (y.chart _ _), y.chart_union (he s).1 (he (op t r)).1
      ((Category.comp_id _).trans (Category.id_comp _).symm) (chart_comparison e he t r),
    Category.assoc (tensorHom _ _), chart_comparison]
  simp only [Category.assoc, hom_mapHom]
  rw [reassoc_of% h₁, reassoc_of% h₃, reassoc_of% h₂, reassoc_of% F.associativity]

theorem comparison_mem (s t : S) : closedDegZero D (comparison e he s t) :=
  have := isIso_chart_hom e he s t
  (closedDegZero D).comp_mem _ _ (closedDegZero_inv _ (y.closedDegZero_chart (he s) (he t)))
    ((closedDegZero D).comp_mem _ _ (F.μ_mem _ _) ((closedDegZero D).comp_mem _ _
      (F.closedDegZero_map (x.iso_mem s t)) (he _)))

instance isIso_comparison [hμ : ∀ X Y, IsIso (F.μ X Y)] (s t : S) : IsIso (comparison e he s t) :=
  have := isIso_chart_hom e he s t
  have : IsIso (F.map (x.iso s t).hom) := Functor.map_isIso F.toFunctor _
  inferInstanceAs (IsIso (inv _ ≫ F.μ _ _ ≫ F.map (x.iso s t).hom ≫ (e (op s t)).hom))

include he in
theorem mapHom_mem {s t : S} {n : ℤ} {f : x.obj s ⟶ x.obj t} (hf : f ∈ homDeg _ _ n) :
    mapHom e s t f ∈ homDeg _ _ n :=
  comp_mem_of_left (closedDegZero_iso_inv _ (he s)).1 (comp_mem_of_right (F.map_mem hf) (he t).1)

include he in
theorem mapHom_d {s t : S} (f : x.obj s ⟶ x.obj t) :
    mapHom e s t (d _ _ f) = d _ _ (mapHom e s t f) := by
  rw [mapHom_apply, mapHom_apply, d_comp_of_left (closedDegZero_iso_inv _ (he s)),
    d_comp_of_right _ (he t), F.map_d]

/-- A monoidal functor that takes one family of objects to another one, up to closed isomorphisms,
induces a functor between the categories of their indices. It is the identity on objects. -/
@[simps obj μ]
def map : DGSymmetricMonoidalFunctor R (Index x) (Index y) where
  obj a := ⟨a.val⟩
  map {a b} f := mapHom e a.val b.val f
  map_id a := by
    show (e a.val).inv ≫ F.map (𝟙 (x.obj a.val)) ≫ (e a.val).hom = 𝟙 (y.obj a.val)
    rw [F.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp {a b c} f g := by
    show (e a.val).inv ≫ F.map (CategoryStruct.comp (obj := C) f g) ≫ (e c.val).hom =
      ((e a.val).inv ≫ F.map f ≫ (e b.val).hom) ≫ (e b.val).inv ≫ F.map g ≫ (e c.val).hom
    simp only [F.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  map_add f g := map_add (mapHom e _ _) f g
  map_smul r f := map_smul (mapHom e _ _) r f
  map_mem hf := mapHom_mem e he hf
  map_d f := mapHom_d e he f
  μ a b := comparison e he a.val b.val
  μ_mem a b := comparison_mem e he a.val b.val
  μ_natural f g := comparison_natural e he f g
  associativity a b c := comparison_associativity e he a.val b.val c.val
  symmetry a b := comparison_symmetry e he a.val b.val

instance isIso_μ_map [∀ X Y, IsIso (F.μ X Y)] (a b : Index x) : IsIso ((map e he).μ a b) :=
  Iso.isIso_hom (Index.isoMk (a := (⟨op a.val b.val⟩ : Index y)) (b := ⟨op a.val b.val⟩)
    (asIso (comparison e he a.val b.val)))

theorem isHomologyIso_map (a b : Index x)
    (h : IsHomologyIso (d (x.obj a.val) (x.obj b.val)) (d _ _)
      (LeftModule.restrictScalarsMonoidalMap F (x.obj a.val) (x.obj b.val))) :
    IsHomologyIso (d a b) (d ((map e he).obj a) ((map e he).obj b))
      (LeftModule.restrictScalarsMonoidalMap (map e he) a b) :=
  have ha := isHomologyIso_leftComp (homotopyEquivalences_of_isIso (e a.val).inv
    (closedDegZero_iso_inv _ (he a.val))) (y.obj b.val)
  have hb := isHomologyIso_rightComp (F.obj (x.obj a.val)) (homotopyEquivalences_of_isIso _
    (he b.val))
  (h.comp hb).comp ha

end Map

end ObjectFamily

end CategoryTheory

end
