import Canon.AlgebraicTopology.Quasicategory.Correspondence
import Canon.CategoryTheory.Correspondence
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Join.Basic
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Yoneda

/-!
# Tests for correspondences between categories

* The objects of a correspondence from `C` to `D` are those of `C` and those of `D`, no object
  is both, the arrows between objects of `C` are those of `C`, and no arrow goes from an object
  of `D` to an object of `C`.
* The arrows from objects of `C` to objects of `D` form a functor `Cᵒᵖ ⥤ D ⥤ Type`, the
  distributor of the correspondence.
* The join of `C` and `D` is a correspondence from `C` to `D` with exactly one arrow from every
  object of `C` to every object of `D`; the product `C × [1]` is a correspondence from `C` to
  `C` whose arrows from `c` to `c'` are the arrows of `C`.
* A category over `[1]` with no object over `1` is a correspondence to the empty category only.
* The category `[1]` is a correspondence from a point to a point, with an arrow from the point
  of `C` to the point of `D` and none back; small cases in which a correspondence has no arrow
  or no object beyond those of `C` and `D`, and keeps isomorphic objects of `C` apart.
* For `C`, `D` and `M` in one pair of universes, these are the correspondences
  `CategoryTheory.Correspondence C D` from which the library builds distributors and collages.
-/

namespace CategoryTheory.CatCorrespondence.Sanity

universe v₃ u₃ v₁ v₂ u₁ u₂

open Opposite

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- No arrow of a correspondence goes from an object of `D` to an object of `C`. -/
theorem isEmpty_hom_inr_inl (M : CatCorrespondence.{v₃, u₃} C D) (c : C) (d : D) :
    IsEmpty (M.inr.obj d ⟶ M.inl.obj c) := by
  refine ⟨fun f => ?_⟩
  have h := leOfHom (M.proj.map f)
  rw [M.proj_inr, M.proj_inl] at h
  exact absurd h (by decide)

/-- Every object of a correspondence is an object of `C` or an object of `D`. -/
theorem exists_inl_or_exists_inr (M : CatCorrespondence.{v₃, u₃} C D) (m : M.Total) :
    (∃ c : C, M.inl.obj c = m) ∨ ∃ d : D, M.inr.obj d = m := by
  have h : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases h (M.proj.obj m) with h | h
  · exact Or.inl (M.exists_inl m h)
  · exact Or.inr (M.exists_inr m h)

/-- No object of a correspondence is both an object of `C` and an object of `D`. -/
theorem inl_ne_inr (M : CatCorrespondence.{v₃, u₃} C D) (c : C) (d : D) :
    M.inl.obj c ≠ M.inr.obj d := by
  intro h
  have h₀ := M.proj_inl c
  rw [h, M.proj_inr] at h₀
  exact absurd h₀ (by decide)

/-- The arrows of a correspondence between two objects of `C` are the arrows of `C`. -/
theorem bijective_map_inl (M : CatCorrespondence.{v₃, u₃} C D) (c c' : C) :
    Function.Bijective (M.inl.map : (c ⟶ c') → (M.inl.obj c ⟶ M.inl.obj c')) :=
  ⟨M.inl_faithful.map_injective, M.inl_full.map_surjective⟩

/-- The arrows of a correspondence between two objects of `D` are the arrows of `D`. -/
theorem bijective_map_inr (M : CatCorrespondence.{v₃, u₃} C D) (d d' : D) :
    Function.Bijective (M.inr.map : (d ⟶ d') → (M.inr.obj d ⟶ M.inr.obj d')) :=
  ⟨M.inr_faithful.map_injective, M.inr_full.map_surjective⟩

/-- A category over `[1]` all of whose objects lie over `0` is a correspondence from `C` to `D`
only if `D` has no object. -/
theorem isEmpty_of_forall_proj_eq_zero (M : CatCorrespondence.{v₃, u₃} C D)
    (h : ∀ m : M.Total, M.proj.obj m = 0) : IsEmpty D :=
  ⟨fun d => absurd ((M.proj_inr d).symm.trans (h _)) (by decide)⟩

/-- The distributor of a correspondence `M` from `C` to `D`: the functor `Cᵒᵖ ⥤ D ⥤ Type`
sending `c` and `d` to the set of arrows of `M` from `c` to `d`. -/
def distributor (M : CatCorrespondence.{v₃, u₃} C D) : Cᵒᵖ ⥤ D ⥤ Type v₃ :=
  M.inl.op ⋙ coyoneda ⋙ (Functor.whiskeringLeft D M.Total (Type v₃)).obj M.inr

theorem distributor_obj_obj (M : CatCorrespondence.{v₃, u₃} C D) (c : C) (d : D) :
    ((distributor M).obj (op c)).obj d = (M.inl.obj c ⟶ M.inr.obj d) :=
  rfl

/-- An arrow `g` of `D` acts on the distributor by composition after the arrows of `M`. -/
theorem distributor_obj_map (M : CatCorrespondence.{v₃, u₃} C D) (c : C) {d d' : D} (g : d ⟶ d')
    (x : M.inl.obj c ⟶ M.inr.obj d) :
    ((distributor M).obj (op c)).map g x = x ≫ M.inr.map g :=
  rfl

/-- An arrow `f` of `C` acts on the distributor by composition before the arrows of `M`. -/
theorem distributor_map_app (M : CatCorrespondence.{v₃, u₃} C D) {c c' : C} (f : c ⟶ c') (d : D)
    (x : M.inl.obj c' ⟶ M.inr.obj d) :
    ((distributor M).map f.op).app d x = M.inl.map f ≫ x :=
  rfl

/-- The join of `C` and `D`, over `[1]` by sending `C` to `0` and `D` to `1`. -/
def join (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    CatCorrespondence.{max v₁ v₂, max u₁ u₂} C D where
  Total := Join C D
  proj := Join.mkFunctor ((Functor.const C).obj (0 : Fin 2)) ((Functor.const D).obj (1 : Fin 2))
    { app := fun _ => homOfLE (show (0 : Fin 2) ≤ 1 by decide) }
  inl := Join.inclLeft C D
  inr := Join.inclRight C D
  inl_full := inferInstance
  inl_faithful := inferInstance
  inr_full := inferInstance
  inr_faithful := inferInstance
  inl_injective := fun _ _ h => Join.left.inj h
  inr_injective := fun _ _ h => Join.right.inj h
  proj_inl := fun _ => rfl
  proj_inr := fun _ => rfl
  exists_inl := fun m h => by
    cases m with
    | left c => exact ⟨c, rfl⟩
    | right d => exact absurd (show (1 : Fin 2) = 0 from h) (by decide)
  exists_inr := fun m h => by
    cases m with
    | left c => exact absurd (show (0 : Fin 2) = 1 from h) (by decide)
    | right d => exact ⟨d, rfl⟩

/-- In the join there is exactly one arrow from an object of `C` to an object of `D`. -/
theorem exists_unique_hom (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    ∃ M : CatCorrespondence.{max v₁ v₂, max u₁ u₂} C D,
      ∀ (c : C) (d : D), Nonempty (Unique (M.inl.obj c ⟶ M.inr.obj d)) :=
  ⟨join C D, fun c d => ⟨inferInstanceAs (Unique (Join.left c ⟶ Join.right d))⟩⟩

/-- The product `C × [1]`, over `[1]` by the second projection, with `C` included at `0` and at
`1`. -/
def cylinder (C : Type u₁) [Category.{v₁} C] : CatCorrespondence.{v₁, u₁} C C where
  Total := C × Fin 2
  proj := Prod.snd C (Fin 2)
  inl := Prod.sectL C (0 : Fin 2)
  inr := Prod.sectL C (1 : Fin 2)
  inl_full := ⟨fun f => ⟨f.1, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩
  inl_faithful := ⟨fun h => (Prod.mk.inj h).1⟩
  inr_full := ⟨fun f => ⟨f.1, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩
  inr_faithful := ⟨fun h => (Prod.mk.inj h).1⟩
  inl_injective := fun _ _ h => (Prod.mk.inj h).1
  inr_injective := fun _ _ h => (Prod.mk.inj h).1
  proj_inl := fun _ => rfl
  proj_inr := fun _ => rfl
  exists_inl := fun m h => ⟨m.1, Prod.ext rfl h.symm⟩
  exists_inr := fun m h => ⟨m.1, Prod.ext rfl h.symm⟩

/-- Some correspondence from `C` to `C` has the arrows of `C` as its arrows from the first copy
of `C` to the second. -/
theorem exists_hom_equiv (C : Type u₁) [Category.{v₁} C] :
    ∃ M : CatCorrespondence.{v₁, u₁} C C,
      ∀ c c' : C, Nonempty ((M.inl.obj c ⟶ M.inr.obj c') ≃ (c ⟶ c')) :=
  ⟨cylinder C, fun c c' =>
    ⟨show (((c, (0 : Fin 2)) : C × Fin 2) ⟶ (c', (1 : Fin 2))) ≃ (c ⟶ c') from
      { toFun := fun f => f.1
        invFun := fun f => (f, homOfLE (show (0 : Fin 2) ≤ 1 by decide))
        left_inv := fun f => Prod.ext rfl (Subsingleton.elim _ _)
        right_inv := fun _ => rfl }⟩⟩

/-- The category `[1]` itself, over `[1]` by the identity: a correspondence from a category
with one object and one arrow to another such. -/
def walking : CatCorrespondence.{0, 0} (Discrete PUnit.{1}) (Discrete PUnit.{1}) where
  Total := Fin 2
  proj := 𝟭 (Fin 2)
  inl := (Functor.const _).obj 0
  inr := (Functor.const _).obj 1
  inl_full := ⟨fun _ => ⟨eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _⟩⟩
  inl_faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  inr_full := ⟨fun _ => ⟨eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _⟩⟩
  inr_faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  inl_injective := fun _ _ _ => Subsingleton.elim _ _
  inr_injective := fun _ _ _ => Subsingleton.elim _ _
  proj_inl := fun _ => rfl
  proj_inr := fun _ => rfl
  exists_inl := fun _ h => ⟨⟨PUnit.unit⟩, h.symm⟩
  exists_inr := fun _ h => ⟨⟨PUnit.unit⟩, h.symm⟩

/-- Some correspondence from a point to a point has an arrow from the point of `C` to the point
of `D`. -/
theorem exists_hom_inl_inr_punit :
    ∃ M : CatCorrespondence.{0, 0} (Discrete PUnit.{1}) (Discrete PUnit.{1}),
      Nonempty (M.inl.obj ⟨PUnit.unit⟩ ⟶ M.inr.obj ⟨PUnit.unit⟩) :=
  ⟨walking, ⟨show (0 : Fin 2) ⟶ 1 from homOfLE (by decide)⟩⟩

/-- No correspondence from a point to a point has an arrow from the point of `D` to the point
of `C`. -/
theorem not_exists_hom_inr_inl_punit :
    ¬ ∃ M : CatCorrespondence.{0, 0} (Discrete PUnit.{1}) (Discrete PUnit.{1}),
      Nonempty (M.inr.obj ⟨PUnit.unit⟩ ⟶ M.inl.obj ⟨PUnit.unit⟩) :=
  fun ⟨M, ⟨f⟩⟩ => (isEmpty_hom_inr_inl M _ _).false f

/-- A correspondence from the category with two objects and no arrow between them has no arrow
between these two objects. -/
theorem isEmpty_hom_inl_of_discrete
    (M : CatCorrespondence.{0, 0} (Discrete Bool) (Discrete PEmpty.{1})) :
    IsEmpty (M.inl.obj ⟨false⟩ ⟶ M.inl.obj ⟨true⟩) :=
  ⟨fun f => by
    obtain ⟨g, -⟩ := M.inl_full.map_surjective f
    exact absurd (Discrete.eq_of_hom g) (by decide)⟩

/-- A correspondence to the category with two objects and no arrow between them has no arrow
between these two objects. -/
theorem isEmpty_hom_inr_of_discrete
    (M : CatCorrespondence.{0, 0} (Discrete PEmpty.{1}) (Discrete Bool)) :
    IsEmpty (M.inr.obj ⟨false⟩ ⟶ M.inr.obj ⟨true⟩) :=
  ⟨fun f => by
    obtain ⟨g, -⟩ := M.inr_full.map_surjective f
    exact absurd (Discrete.eq_of_hom g) (by decide)⟩

/-- A correspondence from the empty category to the empty category has no object. -/
theorem isEmpty_total_of_isEmpty
    (M : CatCorrespondence.{0, 0} (Discrete PEmpty.{1}) (Discrete PEmpty.{1})) :
    IsEmpty M.Total :=
  ⟨fun m => by
    rcases exists_inl_or_exists_inr M m with ⟨c, -⟩ | ⟨d, -⟩
    · exact c.as.elim
    · exact d.as.elim⟩

/-- Two isomorphic objects of `C` remain two objects of a correspondence: the fibre is `C`
itself and not only a category equivalent to `C`. -/
theorem inl_ne_of_codiscrete
    (M : CatCorrespondence.{0, 0} (Codiscrete Bool) (Discrete PEmpty.{1})) :
    M.inl.obj ⟨false⟩ ≠ M.inl.obj ⟨true⟩ :=
  fun h => absurd (congrArg Codiscrete.as (M.inl_injective h)) (by decide)

section Collage

universe v u

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

/-- The correspondences `CategoryTheory.Correspondence C D`, whose distributors and collages
the library builds for `C`, `D` and `M` in one pair of universes, are the correspondences
`CatCorrespondence C D` with `M` in these universes. -/
def correspondenceEquiv : Correspondence C D ≃ CatCorrespondence.{v, u} C D where
  toFun M :=
    { Total := M.carrier
      proj := M.p
      inl := M.inl
      inr := M.inr
      inl_full := M.full_inl
      inl_faithful := M.faithful_inl
      inr_full := M.full_inr
      inr_faithful := M.faithful_inr
      inl_injective := M.inl_obj_injective
      inr_injective := M.inr_obj_injective
      proj_inl := M.inl_p
      proj_inr := M.inr_p
      exists_inl := M.exists_inl
      exists_inr := M.exists_inr }
  invFun M :=
    { carrier := M.Total
      p := M.proj
      inl := M.inl
      inr := M.inr
      inl_p := M.proj_inl
      inr_p := M.proj_inr
      full_inl := M.inl_full
      faithful_inl := M.inl_faithful
      full_inr := M.inr_full
      faithful_inr := M.inr_faithful
      inl_obj_injective := M.inl_injective
      inr_obj_injective := M.inr_injective
      exists_inl := M.exists_inl
      exists_inr := M.exists_inr }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The distributor of a correspondence of the library is the distributor of the same
correspondence in the present sense: both send `c` and `d` to the arrows of `M` from `c` to
`d`. -/
theorem distributor_correspondenceEquiv (M : Correspondence C D) (c : C) (d : D) :
    ((distributor (correspondenceEquiv M)).obj (op c)).obj d = (M.distributor.obj d).obj (op c) :=
  rfl

/-- The collage of a distributor `P` from `C` to `D`, as a correspondence in the present sense,
has `P c d` as its set of arrows from `c` to `d`. -/
theorem hom_correspondenceEquiv_collage (P : Distributor.{v} C D) (c : C) (d : D) :
    ((correspondenceEquiv P.collage).inl.obj c ⟶ (correspondenceEquiv P.collage).inr.obj d) =
      (P.obj d).obj (op c) :=
  rfl

end Collage

end CategoryTheory.CatCorrespondence.Sanity
