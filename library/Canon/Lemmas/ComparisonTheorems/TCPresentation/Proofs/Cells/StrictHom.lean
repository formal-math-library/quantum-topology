import Canon.Bridge.Proofs.HigherCat.Completion.StageMorphisms
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Diagram

/-!
# Strict spaces of morphisms and universes

A natural family of maps between multi-simplicial spaces of two universes acts on strict spaces of
morphisms, bijectively if it is bijective.

## Main definitions

* `ComparisonTheorems.TCPresentation.strictHom`: the family on a strict space of morphisms.
-/

universe a b c v u

open CategoryTheory Simplicial Opposite Canon Canon.MultiSimplicialSpace
open BraidedDualizability.BrTensModel.Small (UTrans UHom)

namespace ComparisonTheorems.TCPresentation

section Diagram

variable {J : Type u} [Category.{v} J]

/-- The family of a map of diagrams of one universe. -/
def ofHom {F G : J ⥤ SSet.{a}} (φ : F ⟶ G) : UTrans F G where
  app j :=
    { app m x := (φ.app j).app m x
      naturality g x := NatTrans.naturality_apply (φ.app j) g x }
  natural f m x := congrArg (fun t ↦ t.app m x) (φ.naturality f)

/-- The composite of two families. -/
def compTrans {F : J ⥤ SSet.{a}} {G : J ⥤ SSet.{b}} {H : J ⥤ SSet.{c}} (S : UTrans F G)
    (T : UTrans G H) : UTrans F H where
  app j :=
    { app m x := (T.app j).app m ((S.app j).app m x)
      naturality g x := (congrArg _ ((S.app j).naturality g x)).trans ((T.app j).naturality g _) }
  natural f m x := (congrArg _ (S.natural f m x)).trans (T.natural f m _)

end Diagram

/-- The image of an object. -/
abbrev onObject {n : ℕ} {X : MultiSimplicialSpace.{a} n} {Y : MultiSimplicialSpace.{b} n}
    (T : UTrans X Y) (x : X.Object) : Y.Object :=
  (T.app (op (MultiSimplex.zero n))).app (op ⦋0⦌) x

variable {n : ℕ} {X : MultiSimplicialSpace.{a} (n + 1)} {Y : MultiSimplicialSpace.{b} (n + 1)}
  (T : UTrans X Y)

/-- The image of a 1-morphism with a given end has the image of the object as this end. -/
theorem app_mem_ofSimplex {x : X.Object} {k : MultiSimplex n} {m : SimplexCategoryᵒᵖ}
    {σ : ((X.slice.obj (op ⦋1⦌)).obj (op k)).obj m} (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌)
    (h : ((X.slice.map θ.op).app (op k)).app m σ ∈
      (SSet.Subcomplex.ofSimplex (objectSimplex x k)).obj m) :
    ((Y.slice.map θ.op).app (op k)).app m ((T.app (op ((MultiSimplex.cons n).obj (⦋1⦌, k)))).app m
      σ) ∈ (SSet.Subcomplex.ofSimplex (objectSimplex (onObject T x) k)).obj m := by
  obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨f, ?_⟩
  refine Eq.trans ?_ (T.natural (((MultiSimplex.cons n).map
    (X := (⦋0⦌, k)) (Y := (⦋1⦌, k)) (θ, 𝟙 k)).op) m σ)
  refine Eq.trans ?_ (congrArg ((T.app _).app m) hf)
  refine Eq.trans ?_ ((T.app _).naturality _ _).symm
  exact congrArg _ (T.natural _ _ x).symm

/-- The family on a strict space of morphisms. -/
def strictHom (x y : X.Object) : UTrans (Hom x y) (Hom (onObject T x) (onObject T y)) where
  app _ :=
    { app m σ := ⟨(T.app _).app m σ.1, app_mem_ofSimplex T _ σ.2.1, app_mem_ofSimplex T _ σ.2.2⟩
      naturality g σ := Subtype.ext ((T.app _).naturality g σ.1) }
  natural _ m σ := Subtype.ext (T.natural _ m σ.1)

variable {T}

/-- The family on a strict space of morphisms of a bijective family is bijective. -/
theorem isBijective_strictHom (h : T.IsBijective) (x y : X.Object) :
    (strictHom T x y).IsBijective := fun k m ↦ by
  refine ⟨fun σ τ e ↦ Subtype.ext ((h _ _).1 (congrArg Subtype.val e)), fun τ ↦ ?_⟩
  have hx : onObject (T.inv h) (onObject T x) = x := (h _ _).1 ((T.app _).app_inv (h _) _ _)
  have hy : onObject (T.inv h) (onObject T y) = y := (h _ _).1 ((T.app _).app_inv (h _) _ _)
  have h₁ := app_mem_ofSimplex (T.inv h) _ τ.2.1
  have h₀ := app_mem_ofSimplex (T.inv h) _ τ.2.2
  rw [hx] at h₁
  rw [hy] at h₀
  exact ⟨⟨_, h₁, h₀⟩, Subtype.ext ((T.app _).app_inv (h _) _ _)⟩

end ComparisonTheorems.TCPresentation
