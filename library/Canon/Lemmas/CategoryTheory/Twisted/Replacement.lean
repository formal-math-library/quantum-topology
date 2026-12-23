/-
Replacing an object of a differential graded symmetric monoidal category by a resolution.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Indexed
import Canon.Lemmas.CategoryTheory.Twisted.Powers
import Canon.Lemmas.CategoryTheory.Twisted.Squares

/-!
# Replacing an object by a resolution

Let `A : U ⟶ Y` be a closed morphism of a differential graded symmetric monoidal category.

## Main definitions

* `CategoryTheory.ClosedArrow.Cylinder`: factorisations of a closed morphism as in its mapping
  cylinder.
-/

universe w v u v' u' t

noncomputable section

namespace CategoryTheory

open ChainDGCategory ChainFactorization DGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R] {S : Type t} {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear R C] [ChainDGCategory R C]

namespace ClosedArrow

/-- A closed morphism is split if it has a retraction of degree `0`, which need not be closed. -/
def IsSplit (i : ClosedArrow R C) : Prop :=
  ∃ r ∈ homDeg i.target i.source 0, i.hom ≫ r = 𝟙 i.source

theorem IsSplit.extends {i : ClosedArrow R C} (h : IsSplit i) (j : ClosedArrow R C) :
    Extends i j := by
  obtain ⟨r, -, h⟩ := h
  exact fun f => ⟨r ≫ f, by rw [← Category.assoc, h, Category.id_comp]⟩

section Transfer

variable {i j : ClosedArrow R C} {f : i ⟶ j} {Z Z' : C} {g : Z ⟶ Z'}

/-- If the sides of a square are homotopy equivalences, its ends induce quasi-isomorphisms on the
same complexes of morphisms, up to homotopy equivalence. -/
theorem isHomologyIso_leftComp_of_square (h₁ : homotopyEquivalences C (left i j f))
    (h₂ : homotopyEquivalences C (right i j f)) (hg : homotopyEquivalences C g)
    (h : IsHomologyIso (d j.target Z') (d j.source Z') (Linear.leftComp R Z' j.hom)) :
    IsHomologyIso (d i.target Z) (d i.source Z) (Linear.leftComp R Z i.hom) := by
  have comm (W : C) : Linear.leftComp R W i.hom ∘ₗ d i.target W =
      d i.source W ∘ₗ Linear.leftComp R W i.hom :=
    LinearMap.ext fun x => (d_comp_of_left i.hom_mem x).symm
  refine IsHomologyIso.of_comp_left (comm Z) (isHomologyIso_rightComp _ hg) ?_
  have h' : IsHomologyIso (d i.target Z') (d i.source Z') (Linear.leftComp R Z' i.hom) := by
    refine IsHomologyIso.of_comp_right (comm Z') (isHomologyIso_leftComp h₂ Z') ?_
    convert h.comp (isHomologyIso_leftComp h₁ Z') using 1
    ext x
    simp only [LinearMap.comp_apply, Linear.leftComp_apply, ← Category.assoc, w]
  convert (isHomologyIso_rightComp _ hg).comp h' using 1
  ext x
  simp only [LinearMap.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply, Category.assoc]

theorem isHomologyIso_rightComp_of_square (h₁ : homotopyEquivalences C (left i j f))
    (h₂ : homotopyEquivalences C (right i j f)) (hg : homotopyEquivalences C g)
    (h : IsHomologyIso (d Z' j.source) (d Z' j.target) (Linear.rightComp R Z' j.hom)) :
    IsHomologyIso (d Z i.source) (d Z i.target) (Linear.rightComp R Z i.hom) := by
  have comm (W : C) : Linear.rightComp R W i.hom ∘ₗ d W i.source =
      d W i.target ∘ₗ Linear.rightComp R W i.hom :=
    LinearMap.ext fun x => (d_comp_of_right x i.hom_mem).symm
  refine IsHomologyIso.of_comp_right (comm Z) (isHomologyIso_leftComp hg _) ?_
  have h' : IsHomologyIso (d Z' i.source) (d Z' i.target) (Linear.rightComp R Z' i.hom) := by
    refine IsHomologyIso.of_comp_left (comm Z') (isHomologyIso_rightComp Z' h₂) ?_
    convert (isHomologyIso_rightComp Z' h₁).comp h using 1
    ext x
    simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc, w]
  convert h'.comp (isHomologyIso_leftComp hg _) using 1
  ext x
  simp only [LinearMap.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply, Category.assoc]

end Transfer

/-- A factorisation of a closed morphism `A : U ⟶ Y` as in its mapping cylinder: a split closed
morphism `U ⟶ V`, and a homotopy equivalence `V ⟶ Y` with a closed section. -/
structure Cylinder (A : ClosedArrow R C) where
  /-- The cylinder. -/
  obj : C
  /-- The inclusion of the source. -/
  top : A.source ⟶ obj
  top_mem : closedDegZero C top
  /-- The inclusion of the target. -/
  base : A.target ⟶ obj
  base_mem : closedDegZero C base
  /-- The projection to the target. -/
  proj : obj ⟶ A.target
  proj_mem : closedDegZero C proj
  top_proj : top ≫ proj = A.hom
  base_proj : base ≫ proj = 𝟙 A.target
  exists_retraction : ∃ r ∈ homDeg obj A.source 0, top ≫ r = 𝟙 A.source
  exists_homotopy : ∃ h ∈ homDeg obj obj 1, d obj obj h = proj ≫ base - 𝟙 obj

namespace Cylinder

variable {A : ClosedArrow R C} (c : Cylinder A)

/-- The inclusion of the source, as a closed morphism. -/
@[simps]
def topArrow : ClosedArrow R C := ⟨A.source, c.obj, c.top, c.top_mem⟩

/-- The inclusion of the target, as a closed morphism. -/
@[simps]
def baseArrow : ClosedArrow R C := ⟨A.target, c.obj, c.base, c.base_mem⟩

theorem isSplit_topArrow : IsSplit c.topArrow := c.exists_retraction

theorem isSplit_baseArrow : IsSplit c.baseArrow := ⟨c.proj, c.proj_mem.1, c.base_proj⟩

theorem homotopyEquivalences_base : homotopyEquivalences C c.base := by
  obtain ⟨h, hh, e⟩ := c.exists_homotopy
  exact homotopyEquivalences_of_inverse c.base_mem c.proj_mem (zero_mem _)
    (by rw [map_zero, c.base_proj, sub_self]) hh e

theorem homotopyEquivalences_proj : homotopyEquivalences C c.proj := by
  obtain ⟨h, hh, e⟩ := c.exists_homotopy
  exact homotopyEquivalences_of_inverse c.proj_mem c.base_mem hh e (zero_mem _)
    (by rw [map_zero, c.base_proj, sub_self])

/-- The square from the inclusion of the source to `A`. -/
def topSquare : c.topArrow ⟶ A :=
  mk' (𝟙 A.source) c.proj ((Category.id_comp _).trans c.top_proj.symm)

end Cylinder

variable [DGSymmetricMonoidalCategory R C]

theorem IsSplit.union {i j : ClosedArrow R C} (hi : IsSplit i) (hj : IsSplit j) :
    IsSplit (union i j) := by
  obtain ⟨r, hr, h⟩ := hi
  obtain ⟨r', hr', h'⟩ := hj
  exact ⟨tensorHom r r', by simpa only [add_zero] using! tensorHom_mem hr hr',
    (tensorHom_comp_of_left _ _ _ i.hom_mem.1).trans (by rw [h, h', tensorHom_id]; rfl)⟩

/-- The identity of an object, as a closed morphism. -/
@[simps]
def ofObj (R : Type w) [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    [ChainDGCategory R C] (X : C) : ClosedArrow R C := ⟨X, X, 𝟙 X, (closedDegZero C).id_mem X⟩

omit [DGSymmetricMonoidalCategory R C] in
theorem isSplit_ofObj (X : C) : IsSplit (ofObj R X) := ⟨𝟙 X, id_mem X, Category.comp_id _⟩

theorem isSplit_power {i : ClosedArrow R C} (hi : IsSplit i) {j : ClosedArrow R C}
    (hj : IsSplit j) : ∀ n, IsSplit (power i n j)
  | 0 => hj
  | n + 1 => hi.union (isSplit_power hi hj n)

theorem closedIso_ofObj_union (X Y : C) :
    ClosedIso (ClosedArrow.union (ofObj R X) (ofObj R Y)) (ofObj R (tensorObj X Y)) :=
  ⟨isoMk (i := ClosedArrow.union (ofObj R X) (ofObj R Y)) (j := ofObj R (tensorObj X Y))
    (Iso.refl _) (Iso.refl _) ((Category.id_comp _).trans
      ((tensorHom_id X Y).symm.trans (Category.comp_id _).symm)),
    ⟨id_mem (tensorObj X Y), id_mem (tensorObj X Y)⟩,
    hom_ext ((closedDegZero C).id_mem _).2 ((closedDegZero C).id_mem _).2⟩

/-- A class of closed morphisms that contains the identities and is closed under composition and
under isomorphisms. -/
structure IsStable (Q : ClosedArrow R C → Prop) : Prop where
  id X : Q (ofObj R X)
  iso {i j : ClosedArrow R C} : ClosedIso i j → Q i → Q j
  comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : closedDegZero C f) (hg : closedDegZero C g) :
    Q ⟨X, Y, f, hf⟩ → Q ⟨Y, Z, g, hg⟩ → Q ⟨X, Z, f ≫ g, (closedDegZero C).comp_mem _ _ hf hg⟩

theorem homotopyEquivalences_of_closedIso {i j : ClosedArrow R C} (e : i ≅ j)
    (he : closedDegZero (ClosedArrow R C) e.hom) :
    homotopyEquivalences C (left i j e.hom) ∧ homotopyEquivalences C (right i j e.hom) := by
  have h₁ : IsIso (left i j e.hom) := Functor.map_isIso (sourceFunctor R C).toFunctor e.hom
  have h₂ : IsIso (right i j e.hom) := Functor.map_isIso (targetFunctor R C).toFunctor e.hom
  exact ⟨homotopyEquivalences_of_isIso _ ((sourceFunctor R C).closedDegZero_map he),
    homotopyEquivalences_of_isIso _ ((targetFunctor R C).closedDegZero_map he)⟩

/-- The closed morphisms that induce a quasi-isomorphism on the morphisms to `Z`. -/
theorem isStable_leftComp (Z : C) : IsStable fun f : ClosedArrow R C =>
    IsHomologyIso (d f.target Z) (d f.source Z) (Linear.leftComp R Z f.hom) where
  id X := isHomologyIso_leftComp (homotopyEquivalences_of_isIso (𝟙 X) (ofObj R X).hom_mem) Z
  iso h h' := by
    obtain ⟨e, he⟩ := h.symm
    exact isHomologyIso_leftComp_of_square (homotopyEquivalences_of_closedIso e he).1
      (homotopyEquivalences_of_closedIso e he).2
      (homotopyEquivalences_of_isIso (𝟙 Z) ((closedDegZero C).id_mem Z)) h'
  comp hf hg h h' := by
    convert h'.comp h using 1
    ext x
    simp only [LinearMap.comp_apply, Linear.leftComp_apply, Category.assoc]

/-- The closed morphisms that induce a quasi-isomorphism on the morphisms from `W`. -/
theorem isStable_rightComp (W : C) : IsStable fun f : ClosedArrow R C =>
    IsHomologyIso (d W f.source) (d W f.target) (Linear.rightComp R W f.hom) where
  id X := isHomologyIso_rightComp W (homotopyEquivalences_of_isIso (𝟙 X) (ofObj R X).hom_mem)
  iso h h' := by
    obtain ⟨e, he⟩ := h.symm
    exact isHomologyIso_rightComp_of_square (homotopyEquivalences_of_closedIso e he).1
      (homotopyEquivalences_of_closedIso e he).2
      (homotopyEquivalences_of_isIso (𝟙 W) ((closedDegZero C).id_mem W)) h'
  comp hf hg h h' := by
    convert h.comp h' using 1
    ext x
    simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc]

theorem isHomologyIso_leftComp_of_iso {f : ClosedArrow R C} {Z Z' : C} (h : ClosedIso Z Z')
    (hf : IsHomologyIso (d f.target Z') (d f.source Z') (Linear.leftComp R Z' f.hom)) :
    IsHomologyIso (d f.target Z) (d f.source Z) (Linear.leftComp R Z f.hom) := by
  obtain ⟨e, he⟩ := h
  have h₁ := homotopyEquivalences_of_closedIso (Iso.refl f) ((closedDegZero _).id_mem f)
  exact isHomologyIso_leftComp_of_square h₁.1 h₁.2 (homotopyEquivalences_of_isIso e.hom he) hf

theorem isHomologyIso_rightComp_of_iso {f : ClosedArrow R C} {W W' : C} (h : ClosedIso W W')
    (hf : IsHomologyIso (d W' f.source) (d W' f.target) (Linear.rightComp R W' f.hom)) :
    IsHomologyIso (d W f.source) (d W f.target) (Linear.rightComp R W f.hom) := by
  obtain ⟨e, he⟩ := h
  have h₁ := homotopyEquivalences_of_closedIso (Iso.refl f) ((closedDegZero _).id_mem f)
  exact isHomologyIso_rightComp_of_square h₁.1 h₁.2 (homotopyEquivalences_of_isIso e.hom he) hf

namespace IsStable

variable {Q : ClosedArrow R C → Prop} (hQ : IsStable Q) {P : C → Prop} {f g : ClosedArrow R C}

include hQ

theorem union (hf : ∀ X, P X → Q (union f (ofObj R X))) (hg : ∀ X, P X → Q (union g (ofObj R X)))
    (h₁ : P g.source) (h₂ : P f.target) : Q (ClosedArrow.union f g) := by
  have h := hQ.comp (f := tensorHom f.hom (𝟙 g.source)) (g := tensorHom (𝟙 f.target) g.hom)
    (closedDegZero_tensorHom f.hom_mem ((closedDegZero C).id_mem _))
    (closedDegZero_tensorHom ((closedDegZero C).id_mem _) g.hom_mem) (hf _ h₁)
    (hQ.iso (.braid g (ofObj R f.target)) (hg _ h₂))
  have e : tensorHom f.hom (𝟙 g.source) ≫ tensorHom (𝟙 f.target) g.hom =
      tensorHom f.hom g.hom := by
    rw [tensorHom_comp_of_left _ _ _ f.hom_mem.1, Category.id_comp, Category.comp_id]
  simp only [e] at h
  exact h

variable (hP : ∀ X Y, P X → P Y → P (tensorObj X Y))

include hP

theorem union_ofObj (hf : ∀ X, P X → Q (ClosedArrow.union f (ofObj R X))) {X : C} (hX : P X) (Y : C)
    (hY : P Y) : Q (ClosedArrow.union (ClosedArrow.union f (ofObj R X)) (ofObj R Y)) :=
  hQ.iso ((ClosedIso.assoc _ _ _).trans
    ((ClosedIso.refl f).tensor (closedIso_ofObj_union X Y))).symm (hf _ (hP X Y hX hY))

theorem union_power (hf : ∀ X, P X → Q (ClosedArrow.union f (ofObj R X))) (h₁ : P f.source)
    (h₂ : P f.target) {X : C} (hX : P X) :
    ∀ n, P (DGSymmetricMonoidalCategory.power f n (ofObj R X)).source ∧ ∀ Y, P Y →
      Q (ClosedArrow.union (DGSymmetricMonoidalCategory.power f n (ofObj R X)) (ofObj R Y))
  | 0 => ⟨hX, fun Y _ => hQ.iso (closedIso_ofObj_union X Y).symm (hQ.id _)⟩
  | n + 1 => by
    obtain ⟨hn, h⟩ := union_power hf h₁ h₂ hX n
    exact ⟨hP _ _ h₁ hn, fun Y hY => hQ.iso (ClosedIso.assoc _ _ _).symm
      (hQ.union hf (hQ.union_ofObj hP h hY) (hP _ _ hn hY) h₂)⟩

/-- If a stable class contains the unions of `f` with identities, it contains the unions of copies
of `f` and identities. -/
theorem power (hf : ∀ X, P X → Q (ClosedArrow.union f (ofObj R X))) (h₁ : P f.source)
    (h₂ : P f.target) {X : C} (hX : P X) :
    ∀ n, Q (DGSymmetricMonoidalCategory.power f n (ofObj R X))
  | 0 => hQ.id X
  | n + 1 => hQ.union hf (hQ.union_power hP hf h₁ h₂ hX n).2 (hQ.union_power hP hf h₁ h₂ hX n).1 h₂

end IsStable

section Power

variable {P : C → Prop} (hP : ∀ X Y, P X → P Y → P (tensorObj X Y)) {U X Y : C} {f : U ⟶ Y}
  (hf : closedDegZero C f) (h₁ : P U) (h₂ : P Y) (hX : P X) (n : ℕ)

include hP h₁ h₂ hX

/-- Morphisms from unions of copies of `f`. -/
theorem isHomologyIso_leftComp_power {Z : C} (h : ∀ X, P X → IsHomologyIso (d (tensorObj Y X) Z)
      (d (tensorObj U X) Z) (Linear.leftComp R Z (tensorHom f (𝟙 X)))) :
    IsHomologyIso (d (power ⟨U, Y, f, hf⟩ n (ofObj R X)).target Z)
      (d (power ⟨U, Y, f, hf⟩ n (ofObj R X)).source Z)
        (Linear.leftComp R Z (power ⟨U, Y, f, hf⟩ n (ofObj R X)).hom) :=
  (isStable_leftComp Z).power (f := ⟨U, Y, f, hf⟩) hP h h₁ h₂ hX n

/-- Morphisms to unions of copies of `f`. -/
theorem isHomologyIso_rightComp_power {W : C} (h : ∀ X, P X → IsHomologyIso (d W (tensorObj U X))
      (d W (tensorObj Y X)) (Linear.rightComp R W (tensorHom f (𝟙 X)))) :
    IsHomologyIso (d W (power ⟨U, Y, f, hf⟩ n (ofObj R X)).source)
      (d W (power ⟨U, Y, f, hf⟩ n (ofObj R X)).target)
        (Linear.rightComp R W (power ⟨U, Y, f, hf⟩ n (ofObj R X)).hom) :=
  (isStable_rightComp W).power (f := ⟨U, Y, f, hf⟩) hP h h₁ h₂ hX n

end Power

omit [DGSymmetricMonoidalCategory R C] in
/-- A square whose sides are homotopy equivalences. -/
def HasSquare (i j : ClosedArrow R C) : Prop :=
  ∃ f : i ⟶ j, homotopyEquivalences C (left i j f) ∧ homotopyEquivalences C (right i j f)

theorem HasSquare.power {i j : ClosedArrow R C} (h : HasSquare i j) (X : C) :
    ∀ n, HasSquare (power i n (ofObj R X)) (power j n (ofObj R X))
  | 0 => ⟨𝟙 _, homotopyEquivalences_of_isIso (𝟙 X) ((closedDegZero C).id_mem X),
      homotopyEquivalences_of_isIso (𝟙 X) ((closedDegZero C).id_mem X)⟩
  | n + 1 => by
    obtain ⟨f, h₁, h₂⟩ := h
    obtain ⟨g, h₃, h₄⟩ := HasSquare.power ⟨f, h₁, h₂⟩ X n
    exact ⟨tensorHom f g, homotopyEquivalences_tensorHom h₁ h₃,
      homotopyEquivalences_tensorHom h₂ h₄⟩

theorem homotopyEquivalences_power {i : ClosedArrow R C} (h : homotopyEquivalences C i.hom)
    (X : C) : ∀ n, homotopyEquivalences C (power i n (ofObj R X)).hom
  | 0 => homotopyEquivalences_of_isIso (𝟙 X) ((closedDegZero C).id_mem X)
  | n + 1 => homotopyEquivalences_tensorHom h (homotopyEquivalences_power h X n)

omit [DGSymmetricMonoidalCategory R C] in
theorem Cylinder.hasSquare {A : ClosedArrow R C} (c : Cylinder A) : HasSquare c.topArrow A :=
  ⟨c.topSquare, homotopyEquivalences_of_isIso (𝟙 A.source) ((closedDegZero C).id_mem _),
    c.homotopyEquivalences_proj⟩

omit [DGSymmetricMonoidalCategory R C] in
theorem closedIso_ofObj {X Y : C} (h : ClosedIso X Y) : ClosedIso (ofObj R X) (ofObj R Y) := by
  obtain ⟨e, he⟩ := h
  exact ⟨isoMk (i := ofObj R X) (j := ofObj R Y) e e
    ((Category.comp_id _).trans (Category.id_comp _).symm), ⟨he.1, he.1⟩, hom_ext he.2 he.2⟩

theorem closedIso_source_power (i j : ClosedArrow R C) :
    ∀ n, ClosedIso (power i n j).source (power i.source n j.source)
  | 0 => .refl _
  | n + 1 => (ClosedIso.refl _).tensor (closedIso_source_power i j n)

theorem closedIso_target_power (i j : ClosedArrow R C) :
    ∀ n, ClosedIso (power i n j).target (power i.target n j.target)
  | 0 => .refl _
  | n + 1 => (ClosedIso.refl _).tensor (closedIso_target_power i j n)

end ClosedArrow

section Functor

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] [ChainDGCategory R D]
  [DGSymmetricMonoidalCategory R C] [DGSymmetricMonoidalCategory R D]
  (F : DGSymmetricMonoidalFunctor R C D)

theorem DGSymmetricMonoidalFunctor.closedIso_map {X Y : C} (h : ClosedIso X Y) :
    ClosedIso (F.obj X) (F.obj Y) := by
  obtain ⟨e, he⟩ := h
  exact ⟨F.mapIso e, F.closedDegZero_map he⟩

theorem DGSymmetricMonoidalFunctor.closedIso_power [h : ∀ X Y, IsIso (F.μ X Y)] (c X : C)
    (n : ℕ) : ClosedIso (power (F.obj c) n (F.obj X)) (F.obj (power c n X)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    exact ((ClosedIso.refl _).tensor ih).trans ⟨@asIso _ _ _ _ _ (h _ _), F.μ_mem _ _⟩

end Functor

/-- The unions of copies of an object with the objects `o s`, as a family. -/
def ObjectFamily.powers [DGSymmetricMonoidalCategory R C] {op : S → S → S} (c : C) (n : S → ℕ)
    (o : S → C) (hn : ∀ s t, n (op s t) = n s + n t)
    (ho : ∀ s t, ClosedIso (tensorObj (o s) (o t)) (o (op s t))) : ObjectFamily R C op :=
  have h (s t : S) : ClosedIso (tensorObj (power c (n s) (o s)) (power c (n t) (o t)))
      (power c (n (op s t)) (o (op s t))) :=
    hn s t ▸ (ClosedIso.power_power c _ _ (n t) (n s)).trans (.power c (ho s t) _)
  { obj s := power c (n s) (o s)
    iso s t := (h s t).choose
    iso_mem s t := (h s t).choose_spec }

end CategoryTheory

end
