/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/HoFunctorMonoidal.lean
  Copyright (c) 2025 Joël Riou. Authors: Joël Riou
-/
import Canon.AlgebraicGeometry.Spectral.CartierDuality
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.RingTheory.Flat.Basic

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SSet Opposite TypeCat SimplicialObject.Truncated

noncomputable section

namespace HT.Witnesses.AlgebraicGeometry.Spectral.CartierDuality

/-- The vertex of `Fun(A, B)` named by a map `f : A ⟶ B`. -/
def vtx {A B : SSet.{u}} (f : A ⟶ B) : ((ihom A).obj B) _⦋0⦌ :=
  yonedaEquiv (curry (fst A Δ[0] ≫ f))

/-- `N(C) × N(D) → N(C × D)`. -/
def nerveProd (C D : Type u) [Category.{v} C] [Category.{v} D] :
    nerve C ⊗ nerve D ⟶ nerve (C × D) where
  app _ := ↾fun p => p.1.prod' p.2
  naturality _ _ _ := rfl

/-- The functor `ho N(D) ⥤ D`. -/
def toCat (D : Type u) [Category.{v} D] :
    ((truncation 2).obj (nerve D)).HomotopyCategory ⥤ D :=
  Truncated.HomotopyCategory.lift (fun x => nerveEquiv x) (fun e => nerve.homEquiv e)
    (fun x => nerve.homEquiv_id x) (fun h => nerve.homEquiv_comp h)

/-- `Fun(N C, N D) → Fun(ho N C, D)` on homotopy categories. -/
def funToCat (C D : Type u) [Category.{v} C] [Category.{v} D] :
    ((truncation 2).obj ((ihom (nerve C)).obj (nerve D))).HomotopyCategory ⥤
      (((truncation 2).obj (nerve C)).HomotopyCategory ⥤ D) :=
  (Truncated.HomotopyCategory.BinaryProduct.curriedInverse _ _).flip ⋙
    (Functor.whiskeringRight _ _ _).obj
      (Truncated.mapHomotopyCategory ((truncation 2).map ((ihom.ev (nerve C)).app (nerve D))) ⋙
        toCat D)

open Truncated Truncated.HomotopyCategory in
/-- `curriedInverse` on an edge, at a vertex. -/
theorem curriedInverse_map_homMk_app {X Y : Truncated.{u} 2} {x₀ x₁ : X _⦋0⦌₂} (e : Edge x₀ x₁)
    (y : Y _⦋0⦌₂) :
    ((BinaryProduct.curriedInverse X Y).map (homMk e)).app (mk y) =
      homMk (V := X ⊗ Y) (x₀ := (x₀, y)) (x₁ := (x₁, y)) (e.tensor (.id y)) := by
  unfold BinaryProduct.curriedInverse
  erw [lift_map_homMk]
  rfl

/-- `funToCat` on the vertex of `N F`, at an object. -/
theorem funToCat_obj_obj {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) (c : C) :
    ((funToCat C D).obj (Truncated.HomotopyCategory.mk (vtx (nerveMap F)))).obj
      (Truncated.HomotopyCategory.mk (nerveEquiv.symm c)) = F.obj c := rfl

/-- `funToCat` on the vertex of `N F`, at the edge of a morphism. -/
theorem funToCat_obj_map {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) {c c' : C}
    (g : c ⟶ c') :
    ((funToCat C D).obj (Truncated.HomotopyCategory.mk (vtx (nerveMap F)))).map
      (Truncated.HomotopyCategory.homMk (nerve.edgeMk g)) = F.map g := by
  dsimp only [funToCat, Functor.comp_obj, Functor.flip_obj_map, Functor.whiskeringRight_obj_obj,
    Functor.comp_map]
  erw [curriedInverse_map_homMk_app, Truncated.mapHomotopyCategory_homMk]
  unfold toCat
  erw [Truncated.HomotopyCategory.lift_map_homMk]
  change nerve.homEquiv ((nerve.edgeMk g).map (nerveMap F)) = _
  erw [nerve.homEquiv_apply]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Helper (Yoneda through the homotopy category): if the vertices of `Fun(N C, N(Type))` named by
`Hom(B, -)` and `Hom(B', -)` are isomorphic in the homotopy category, then `B ≅ B'`. -/
theorem nonempty_iso_of_coyoneda {C : Type (v + 1)} [Category.{v} C] {B B' : C}
    (e : SSet.hoObj (vtx (nerveMap (coyoneda.obj (op B)))) ≅
      SSet.hoObj (vtx (nerveMap (coyoneda.obj (op B'))))) :
    Nonempty (B ≅ B') := by
  let α := (funToCat C (Type v)).mapIso e
  let b := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve C)) (nerveEquiv.symm B)
  let b' := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve C)) (nerveEquiv.symm B')
  let x : B ⟶ B' := α.inv.app b' (𝟙 B')
  let y : B' ⟶ B := α.hom.app b (𝟙 B)
  have h₁ := NatTrans.naturality_apply α.hom (Truncated.HomotopyCategory.homMk (nerve.edgeMk x))
    (𝟙 B)
  have h₂ := NatTrans.naturality_apply α.inv (Truncated.HomotopyCategory.homMk (nerve.edgeMk y))
    (𝟙 B')
  erw [funToCat_obj_map, funToCat_obj_map] at h₁ h₂
  refine ⟨⟨x, y, ?_, ?_⟩⟩
  · exact (h₂.symm.trans (congrArg (α.inv.app b) (Category.id_comp y))).trans
      (Iso.hom_inv_id_app_apply α b (𝟙 B))
  · exact (h₁.symm.trans (congrArg (α.hom.app b') (Category.id_comp x))).trans
      (Iso.inv_hom_id_app_apply α b' (𝟙 B'))

variable (R : Type) [CommRing R]

/-- The units functor `B ↦ Bˣ`, written additively, as a `ℤ`-module. -/
def unitsFunctor : CommAlgCat.{0} R ⥤ ModuleCat.{0} ℤ where
  obj B := ModuleCat.of ℤ (Additive Bˣ)
  map f := ModuleCat.ofHom (Units.map f.hom.toMonoidHom).toAdditive.toIntLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The commutative `R`-algebra of a vertex of `N(CAlg_R)`. -/
abbrev algOf (B : (nerve (CommAlgCat.{0} R)) _⦋0⦌) : CommAlgCat.{0} R := nerveEquiv B

/- `AlgebrasOver` takes its units in the commutative group objects of the `∞`-category of spaces, so
the nerves of the classical 1-categories above are not a model of it. What follows is about the
classical finite flat algebras themselves. -/

/-- The commutative `R`-algebra `R` is finite and flat as an `R`-module. -/
theorem isFiniteFlat_base :
    Module.Finite R (algOf R (nerveEquiv.symm (CommAlgCat.of R R))) ∧
      Module.Flat R (algOf R (nerveEquiv.symm (CommAlgCat.of R R))) :=
  ⟨Module.Finite.self R, Module.Flat.self⟩

/-- Being finite and flat as an `R`-module depends only on the corepresented functor. -/
theorem isFiniteFlat_of_iso {B B' : (nerve (CommAlgCat.{0} R)) _⦋0⦌}
    (e : SSet.hoObj (vtx (nerveMap (coyoneda.obj (op (algOf R B))))) ≅
      SSet.hoObj (vtx (nerveMap (coyoneda.obj (op (algOf R B'))))))
    (h : Module.Finite R (algOf R B) ∧ Module.Flat R (algOf R B)) :
    Module.Finite R (algOf R B') ∧ Module.Flat R (algOf R B') := by
  obtain ⟨hfin, hflat⟩ := h
  obtain ⟨i⟩ := nonempty_iso_of_coyoneda e
  let l := (CommAlgCat.algEquivOfIso i).toLinearEquiv
  exact ⟨Module.Finite.equiv l, Module.Flat.of_linearEquiv l.symm⟩

end HT.Witnesses.AlgebraicGeometry.Spectral.CartierDuality
