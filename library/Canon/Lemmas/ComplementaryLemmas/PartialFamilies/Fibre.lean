import Canon.Lemmas.ComplementaryLemmas.PartialFamilies.Fibration
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Mathlib.CategoryTheory.Category.RelCat
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The fibres of the partial families

The fibre of the nerve of the finite families of finite sets over the pointed set `⟨n⟩` is the
nerve of the category of `n`-tuples of finite sets and relations: partial families with elements in
one member have one element.

## Main definitions and results

* `ComplementaryLemmas.PartialFamilies.Relations`: categories of sets and relations.
* `ComplementaryLemmas.PartialFamilies.Family.fam`: the functor from tuples of finite sets to families.
* `ComplementaryLemmas.PartialFamilies.Family.fibreIso`: the fibres.
* `ComplementaryLemmas.PartialFamilies.Family.toTuple`: finite sets as tuples of length one.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace ComplementaryLemmas.PartialFamilies

/-- The category of relations between the sets of a family. -/
abbrev Relations {T : Type} (F : T → Type) : Type :=
  InducedCategory RelCat.{0} fun t => RelCat.graphFunctor.obj (F t)

namespace Relations

variable {T : Type} {F : T → Type} {A B : Relations F}

/-- Two elements are related by a morphism. -/
def Rel (f : A ⟶ B) (a : F A) (b : F B) : Prop :=
  (a, b) ∈ f.hom.rel

/-- The morphism of a relation. -/
def ofRel (R : F A → F B → Prop) : A ⟶ B :=
  InducedCategory.homMk (.ofRel {p | R p.1 p.2})

/-- Morphisms with the same relation are equal. -/
theorem hom_ext {f g : A ⟶ B} (h : ∀ a b, Rel f a b ↔ Rel g a b) : f = g :=
  InducedCategory.hom_ext (RelCat.Hom.ext _ _ (Set.ext fun p => h p.1 p.2))

end Relations

open Relations (Rel)

/-- The category of finite sets, each given by the number of its elements, and relations. -/
abbrev FinRel : Type := Relations Fin

namespace Family

/-- The functor from tuples of finite sets to families. -/
def fam (n : ℕ) : (Fin n → FinRel) ⥤ Family where
  obj X := ⟨n, X⟩
  map {X Y} φ :=
    { index := some
      rel := fun j x b => ∃ a : Fin (X j), x = single (X := ⟨n, X⟩) j a ∧ Rel (φ j) a b
      index_eq := by
        rintro j _ b ⟨a, rfl, -⟩ i hi
        by_contra h
        exact hi (single_of_ne (fun h' => h (congrArg some h')) _)
      exists_ne := by
        rintro j _ b ⟨a, rfl, -⟩
        exact ⟨j, single_self_ne_none (X := ⟨n, X⟩) j a⟩ }
  map_id X := hom_ext rfl fun j x b =>
    ⟨fun ⟨a, h, h'⟩ => by
      obtain rfl : a = b := h'
      exact h, fun h => ⟨b, h, rfl⟩⟩
  map_comp {X Y Z} φ ψ := hom_ext rfl fun j x c =>
    ⟨fun ⟨a, h, b, h', h''⟩ => ⟨single j b, total_single_iff.2 ⟨a, h, h'⟩, b, rfl, h''⟩,
      fun ⟨_, h, b, hb, h'⟩ => by
        obtain ⟨a, h, h''⟩ := total_single_iff.1 (hb ▸ h)
        exact ⟨a, h, b, h'', h'⟩⟩

/-- A tuple of relations relates a partial family with one element to the elements related to this
element. -/
theorem rel_fam_map_single {n : ℕ} {X Y : Fin n → FinRel} {φ : X ⟶ Y} {i : Fin n}
    {a : Fin (X i)} {b : Fin (Y i)} :
    ((fam n).map φ).rel i (single (X := ⟨n, X⟩) i a) b ↔ Rel (φ i) a b :=
  ⟨fun ⟨_, h, h'⟩ => single_injective (X := ⟨n, X⟩) i h ▸ h', fun h => ⟨a, rfl, h⟩⟩

/-- The relation of a morphism that does not change the index set. -/
theorem rel_iff_of_index_eq {n : ℕ} {X Y : Fin n → FinRel} (f : (fam n).obj X ⟶ (fam n).obj Y)
    (hf : f.index = some) {j : Fin n} {x : Part ⟨n, X⟩} {b : Fin (Y j)} :
    f.rel j x b ↔ ∃ a : Fin (X j), x = single (X := ⟨n, X⟩) j a ∧
      f.rel j (single (X := ⟨n, X⟩) j a) b := by
  refine ⟨fun h => ?_, fun ⟨a, ha, h⟩ => ha ▸ h⟩
  obtain ⟨a, rfl⟩ := exists_eq_single (X := ⟨n, X⟩) (i := j) (fun i hi => by
    have := f.index_eq h i hi
    rw [hf] at this
    exact Option.some.inj this) (f.exists_ne h)
  exact ⟨a, rfl, h⟩

/-- A morphism that does not change the index set is a tuple of relations. -/
theorem exists_fam_map_eq {n : ℕ} {X Y : Fin n → FinRel} (f : (fam n).obj X ⟶ (fam n).obj Y)
    (hf : f.index = some) : ∃ φ : X ⟶ Y, (fam n).map φ = f :=
  ⟨fun j => Relations.ofRel fun a b => f.rel j (single (X := ⟨n, X⟩) j a) b,
    hom_ext hf.symm fun _ _ _ => (rel_iff_of_index_eq f hf).symm⟩

/-- A vertex of the fibre over `⟨n⟩` is a family of `n` finite sets. -/
theorem exists_of_mem_fibre_zero {n : ℕ} (x : (nerve Family) _⦋0⦌)
    (hx : x ∈ (fibre proj (NFin.pt n)).obj (op ⦋0⦌)) :
    ∃ X : Fin n → FinRel, x = ComposableArrows.mk₀ ((fam n).obj X) := by
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : X.card = n := congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).down)
    ((vertex_mem_fibre_iff proj _ _).1 hx)
  exact ⟨X.mem, rfl⟩

/-- An edge of the fibre over `⟨n⟩` is a tuple of `n` relations. -/
theorem exists_of_mem_fibre_one {n : ℕ} (e : (nerve Family) _⦋1⦌)
    (he : e ∈ (fibre proj (NFin.pt n)).obj (op ⦋1⦌)) :
    ∃ (X Y : Fin n → FinRel) (φ : X ⟶ Y), e = ComposableArrows.mk₁ ((fam n).map φ) := by
  obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 he
  obtain ⟨⟨n₁, X⟩, ⟨n₂, Y⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h : ComposableArrows.mk₁ (index.map f) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{0} n)) :=
    (nerveMap_app_mk₁ index f).symm.trans
      (hψ.symm.trans (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  obtain rfl : n₁ = n := congrArg (fun s : ComposableArrows FinPtd.{0} 1 => (s.obj 0).down) h
  obtain rfl : n₂ = n₁ := congrArg (fun s : ComposableArrows FinPtd.{0} 1 => (s.obj 1).down) h
  obtain ⟨φ, rfl⟩ := exists_fam_map_eq (X := X) (Y := Y) f (mk₁_injective h)
  exact ⟨X, Y, φ, rfl⟩

/-- The nerve of the functor from tuples takes values in the fibre over `⟨n⟩`. -/
theorem range_nerveMap_fam_le (n : ℕ) :
    Subcomplex.range (nerveMap (fam n)) ≤ fibre proj (NFin.pt n) :=
  range_le_fibre proj _ _ (nerveMap_const (J := Fin n → FinRel) (FinPtd.of.{0} n))

/-- The functor from tuples to families is injective on objects. -/
theorem fam_obj_injective (n : ℕ) : Function.Injective (fam n).obj := fun _ _ h =>
  eq_of_heq (Family.mk.inj h).2

instance faithful_fam (n : ℕ) : (fam n).Faithful where
  map_injective {X Y} φ ψ h := funext fun i => Relations.hom_ext fun a b => by
    rw [← rel_fam_map_single, ← rel_fam_map_single, h]

/-- **The fibre over `⟨n⟩` is the nerve of the category of tuples of `n` finite sets.** -/
noncomputable def fibreIso (n : ℕ) : nerve (Fin n → FinRel) ≅ (fibre proj (NFin.pt n) : SSet.{0}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (fam n)) (range_nerveMap_fam_le n)) :=
    isIso_lift_nerveMap (fam n) (fam_obj_injective n) _ _
      (fun y hy => by
        obtain ⟨X, rfl⟩ := exists_of_mem_fibre_zero y hy
        exact ⟨ComposableArrows.mk₀ X, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨X, Y, φ, rfl⟩ := exists_of_mem_fibre_one y hy
        exact ⟨ComposableArrows.mk₁ φ, nerveMap_app_mk₁ _ _⟩)
  asIso (Subcomplex.lift (nerveMap (fam n)) (range_nerveMap_fam_le n))

/-- The fibre over `⟨n⟩` is included by the functor from tuples. -/
theorem fibreIso_hom_ι (n : ℕ) :
    (fibreIso n).hom ≫ (fibre proj (NFin.pt n)).ι = nerveMap (fam n) :=
  rfl

/-- The functor from finite sets to tuples of length one. -/
def toTuple : FinRel ⥤ (Fin 1 → FinRel) :=
  Functor.pi' fun _ => 𝟭 FinRel

/-- The nerve of the functor to tuples of length one is an isomorphism. -/
instance isIso_nerveMap_toTuple : IsIso (nerveMap toTuple) := by
  have h : Pi.eval (fun _ : Fin 1 => FinRel) 0 ⋙ toTuple = 𝟭 _ := by
    refine CategoryTheory.Functor.hext (fun X => funext fun i => ?_) fun X Y f => ?_
    · exact congrArg X (Subsingleton.elim 0 i)
    · refine Function.hfunext rfl fun i j h => ?_
      obtain rfl := eq_of_heq h
      obtain rfl := Subsingleton.elim 0 i
      rfl
  exact ⟨nerveMap (Pi.eval (fun _ : Fin 1 => FinRel) 0), rfl, congrArg nerveMap h⟩

end Family

end ComplementaryLemmas.PartialFamilies
