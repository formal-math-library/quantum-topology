/-
The colimit of a sequence of linear categories as systems of objects stable from some index on.
-/
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Stable systems along a sequence of functors

For a sequence of `R`-linear functors `F n : C n ⥤ C (n + 1)`, a stable system is a family of
objects `X n` with isomorphisms `F n (X n) ≅ X (n + 1)` from some index on, and a map of systems
is the germ of a family of maps commuting with them from some index on.  If each `C n` has an
object, the category of stable systems is the colimit of the categories `C n`.  For the categories
of modules on the members of an ind-scheme, with pushforward along the closed immersions, stable
systems are the modules on the ind-scheme.

## Main definitions

* `CategoryTheory.StableSystem F`: the stable systems.
* `CategoryTheory.StableSystemCat R F`: the `R`-linear category of stable systems.
-/

noncomputable section

universe w v u

namespace CategoryTheory

variable (R : Type w) [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
  (F : ∀ n, C n ⥤ C (n + 1)) [∀ n, (F n).Additive] [∀ n, (F n).Linear R]

/-- An **object of the colimit of a sequence of categories** `C n` along functors
`F n : C n ⥤ C (n + 1)`: a family of objects `X n` with isomorphisms `F n (X n) ≅ X (n + 1)` from an
index `start` on.

See more: standard textbooks
Convention: the members before `start` are part of the data but do not matter up to isomorphism; only the type of objects, whose maps and composition are the category structure StableSystem.category on it; an object of one C n is taken with its images in the later ones; no systems if some C n has no objects. -/
structure StableSystem where
  /-- The members. -/
  obj : ∀ n, C n
  /-- An index from which the system is stable. -/
  start : ℕ
  /-- The transition isomorphisms. -/
  iso : ∀ n, start ≤ n → ((F n).obj (obj n) ≅ obj (n + 1))

namespace StableSystem

variable {F} (A B D : StableSystem F)

/-- A family of maps commutes with the transition isomorphisms from the index `m` on. -/
def CompatibleFrom (m : ℕ) (f : ∀ n, A.obj n ⟶ B.obj n) : Prop :=
  ∀ n, m ≤ n → ∀ (hA : A.start ≤ n) (hB : B.start ≤ n),
    (F n).map (f n) ≫ (B.iso n hB).hom = (A.iso n hA).hom ≫ f (n + 1)

/-- The families of maps that commute with the transition isomorphisms from some index on. -/
def compatibleFamilies (R : Type w) [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
    [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
    [∀ n, (F n).Additive] [∀ n, (F n).Linear R] (A B : StableSystem F) :
    Submodule R (∀ n, A.obj n ⟶ B.obj n) where
  carrier := {f | ∃ m, CompatibleFrom A B m f}
  zero_mem' := ⟨0, fun n _ _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨m, hf⟩ ⟨m', hg⟩
    refine ⟨max m m', fun n hn hA hB => ?_⟩
    simp only [Pi.add_apply, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add,
      hf n ((le_max_left _ _).trans hn) hA hB, hg n ((le_max_right _ _).trans hn) hA hB]
  smul_mem' := by
    rintro c f ⟨m, hf⟩
    exact ⟨m, fun n hn hA hB => by
      simp only [Pi.smul_apply, Functor.map_smul, Linear.smul_comp, Linear.comp_smul,
        hf n hn hA hB]⟩

/-- The families that vanish from some index on. -/
def eventuallyZero : Submodule R (compatibleFamilies R A B) where
  carrier := {f | ∃ m, ∀ n, m ≤ n → f.1 n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨m, hf⟩ ⟨m', hg⟩
    exact ⟨max m m', fun n hn => by
      simp [hf n ((le_max_left _ _).trans hn), hg n ((le_max_right _ _).trans hn)]⟩
  smul_mem' := by
    rintro c f ⟨m, hf⟩
    exact ⟨m, fun n hn => by simp [hf n hn]⟩

/-- The maps of stable systems: germs of compatible families. -/
abbrev Hom : Type (max v 0) :=
  compatibleFamilies R A B ⧸ eventuallyZero R A B

variable {R A B D}

/-- The germ of a compatible family. -/
def Hom.mk (f : compatibleFamilies R A B) : Hom R A B :=
  Submodule.Quotient.mk f

theorem Hom.mk_eq_mk {f g : compatibleFamilies R A B} :
    Hom.mk f = Hom.mk g ↔ ∃ m, ∀ n, m ≤ n → f.1 n = g.1 n := by
  rw [Hom.mk, Hom.mk, Submodule.Quotient.eq]
  refine exists_congr fun m => forall₂_congr fun n _ => ?_
  change f.1 n - g.1 n = 0 ↔ _
  exact sub_eq_zero

theorem Hom.mk_congr {f g : compatibleFamilies R A B} (h : ∀ n, f.1 n = g.1 n) :
    Hom.mk f = Hom.mk g :=
  congrArg Hom.mk (Subtype.ext (funext h))

theorem comp_mem_compatibleFamilies {f : ∀ n, A.obj n ⟶ B.obj n} {g : ∀ n, B.obj n ⟶ D.obj n}
    (hf : f ∈ compatibleFamilies R A B) (hg : g ∈ compatibleFamilies R B D) :
    (fun n => f n ≫ g n) ∈ compatibleFamilies R A D := by
  obtain ⟨m, hf⟩ := hf
  obtain ⟨m', hg⟩ := hg
  refine ⟨max (max m m') B.start, fun n hn hA hD => ?_⟩
  have hB : B.start ≤ n := (le_max_right _ _).trans hn
  have h1 := hf n (((le_max_left _ _).trans (le_max_left _ _)).trans hn) hA hB
  have h2 := hg n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) hB hD
  rw [Functor.map_comp, Category.assoc, h2, reassoc_of% h1]

/-- The composite of compatible families. -/
def compFamily (f : compatibleFamilies R A B) (g : compatibleFamilies R B D) :
    compatibleFamilies R A D :=
  ⟨fun n => f.1 n ≫ g.1 n, comp_mem_compatibleFamilies f.2 g.2⟩

theorem Hom.comp_congr {f f' : compatibleFamilies R A B} {g g' : compatibleFamilies R B D}
    (hf : Hom.mk f = Hom.mk f') (hg : Hom.mk g = Hom.mk g') :
    Hom.mk (compFamily f g) = Hom.mk (compFamily f' g') := by
  obtain ⟨m, hm⟩ := Hom.mk_eq_mk.1 hf
  obtain ⟨m', hm'⟩ := Hom.mk_eq_mk.1 hg
  exact Hom.mk_eq_mk.2 ⟨max m m', fun n hn => by
    simp only [compFamily, hm n ((le_max_left _ _).trans hn), hm' n ((le_max_right _ _).trans hn)]⟩

/-- The composite of germs. -/
def Hom.comp : Hom R A B → Hom R B D → Hom R A D :=
  Quotient.map₂ compFamily fun _ _ hf _ _ hg =>
    Quotient.exact (Hom.comp_congr (Quotient.sound hf) (Quotient.sound hg))

theorem Hom.comp_mk (f : compatibleFamilies R A B) (g : compatibleFamilies R B D) :
    (Hom.mk f).comp (Hom.mk g) = Hom.mk (compFamily f g) :=
  rfl

variable (R) in
/-- The identity germ. -/
def Hom.id (A : StableSystem F) : Hom R A A :=
  Hom.mk ⟨fun n => 𝟙 (A.obj n), ⟨0, fun n _ hA _ => by simp⟩⟩

theorem Hom.mk_surjective : Function.Surjective (Hom.mk (R := R) (A := A) (B := B)) :=
  Submodule.Quotient.mk_surjective _

variable (R F) in
/-- The category of stable systems: the maps are the germs of compatible families, composed member
by member. -/
@[reducible]
protected def category : Category.{max v 0} (StableSystem F) where
  Hom A B := Hom R A B
  id A := Hom.id R A
  comp f g := f.comp g
  id_comp f := by
    obtain ⟨f, rfl⟩ := Hom.mk_surjective f
    exact Hom.mk_congr fun n => Category.id_comp _
  comp_id f := by
    obtain ⟨f, rfl⟩ := Hom.mk_surjective f
    exact Hom.mk_congr fun n => Category.comp_id _
  assoc f g h := by
    obtain ⟨f, rfl⟩ := Hom.mk_surjective f
    obtain ⟨g, rfl⟩ := Hom.mk_surjective g
    obtain ⟨h, rfl⟩ := Hom.mk_surjective h
    exact Hom.mk_congr fun n => Category.assoc _ _ _

variable (R F) in
/-- Maps of stable systems are added member by member. -/
@[reducible]
protected def preadditive : @Preadditive (StableSystem F) (StableSystem.category R F) :=
  letI := StableSystem.category R F
  { homGroup A B := Submodule.Quotient.addCommGroup (eventuallyZero R A B)
    add_comp _ _ _ f f' g := by
      obtain ⟨f, rfl⟩ := Hom.mk_surjective f
      obtain ⟨f', rfl⟩ := Hom.mk_surjective f'
      obtain ⟨g, rfl⟩ := Hom.mk_surjective g
      exact Hom.mk_congr fun n => Preadditive.add_comp _ _ _ _ _ _
    comp_add _ _ _ f g g' := by
      obtain ⟨f, rfl⟩ := Hom.mk_surjective f
      obtain ⟨g, rfl⟩ := Hom.mk_surjective g
      obtain ⟨g', rfl⟩ := Hom.mk_surjective g'
      exact Hom.mk_congr fun n => Preadditive.comp_add _ _ _ _ _ _ }

variable (R F) in
/-- Maps of stable systems are multiplied by scalars member by member. -/
@[reducible]
protected def linear : @Linear R _ (StableSystem F) (StableSystem.category R F)
    (StableSystem.preadditive R F) :=
  letI := StableSystem.category R F
  letI := StableSystem.preadditive R F
  { homModule A B := Submodule.Quotient.module (eventuallyZero R A B)
    smul_comp _ _ _ c f g := by
      obtain ⟨f, rfl⟩ := Hom.mk_surjective f
      obtain ⟨g, rfl⟩ := Hom.mk_surjective g
      exact Hom.mk_congr fun n => Linear.smul_comp _ _ _ _ _ _
    comp_smul _ _ _ f c g := by
      obtain ⟨f, rfl⟩ := Hom.mk_surjective f
      obtain ⟨g, rfl⟩ := Hom.mk_surjective g
      exact Hom.mk_congr fun n => Linear.comp_smul _ _ _ _ _ _ }

end StableSystem

/-- The **colimit of a sequence of linear categories** `C n` along linear functors `F n`, as the
category of stable systems: families of objects `X n` with isomorphisms `F n (X n) ≅ X (n + 1)`
from some index on, with the germs of compatible families of maps.

See more: standard textbooks
Convention: the linear colimit in the weak sense, up to equivalence; the members of a system before its index of stability do not matter up to isomorphism; the ring of scalars is recorded in the type, which is the type of objects of the linear category in the body; no systems if some C n has no objects. -/
def StableSystemCat (R : Type w) [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
    [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] (F : ∀ n, C n ⥤ C (n + 1))
    [∀ n, (F n).Additive] [∀ n, (F n).Linear R] : Type (max u v) :=
  (⟨StableSystem F, StableSystem.category R F, StableSystem.preadditive R F,
    StableSystem.linear R F⟩ :
    (D : Type (max u v)) × (_ : Category.{v} D) × (_ : Preadditive D) × Linear R D).1

namespace StableSystemCat

open StableSystem

instance : Category.{max v 0} (StableSystemCat R F) where
  Hom A B := StableSystem.Hom R A B
  id A := StableSystem.Hom.id R A
  comp f g := f.comp g
  id_comp := (StableSystem.category R F).id_comp
  comp_id := (StableSystem.category R F).comp_id
  assoc := (StableSystem.category R F).assoc

instance : Preadditive (StableSystemCat R F) where
  homGroup A B := inferInstanceAs (AddCommGroup (StableSystem.Hom R A B))
  add_comp := (StableSystem.preadditive R F).add_comp
  comp_add := (StableSystem.preadditive R F).comp_add

instance : Linear R (StableSystemCat R F) where
  homModule A B := inferInstanceAs (Module R (StableSystem.Hom R A B))
  smul_comp := (StableSystem.linear R F).smul_comp
  comp_smul := (StableSystem.linear R F).comp_smul

end StableSystemCat

end CategoryTheory

end
