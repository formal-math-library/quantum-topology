/-
Bimodule functors on ind-objects given by filtered diagrams.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Bimodule
import Canon.Lemmas.CategoryTheory.IndDiagram.Cocontinuous
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Bimodule functors on filtered diagrams

* `CategoryTheory.IndDiagram.bimoduleFunctor`: a bimodule functor, applied to diagrams.
* `CategoryTheory.IndDiagram.bimoduleFunctorCompIso`: two bimodule functors whose composite is
  isomorphic to the identity have this property on diagrams.
-/

universe u

namespace CategoryTheory.IndDiagram

open Limits MonoidalCategory TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k]
variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
variable {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
variable {M : Type (u + 1)} [Category.{u} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable {N : Type (u + 1)} [Category.{u} N] [MonoidalLeftAction A N] [MonoidalRightAction B N]

attribute [local instance] leftAction rightAction bimoduleCategory

section LeftLinear

variable (Φ : M ⥤ N) [Φ.LeftLinear A]

theorem mapLeftLineator_naturality {a a' : A} {m m' : M} (f : a ⟶ a') (g : m ⟶ m') :
    Φ.map (f ⊵ₗ m ≫ a' ⊴ₗ g) ≫ δₗ Φ a' m' = δₗ Φ a m ≫ f ⊵ₗ Φ.obj m ≫ a' ⊴ₗ Φ.map g := by
  rw [Φ.map_comp, Category.assoc, δₗ_naturality_right, δₗ_naturality_left_assoc]

theorem mapLeftLineator_inv_naturality {a a' : A} {m m' : M} (f : a ⟶ a') (g : m ⟶ m') :
    (f ⊵ₗ Φ.obj m ≫ a' ⊴ₗ Φ.map g) ≫ μₗ Φ a' m' = μₗ Φ a m ≫ Φ.map (f ⊵ₗ m ≫ a' ⊴ₗ g) := by
  rw [Φ.map_comp, Category.assoc, μₗ_naturality_right, μₗ_naturality_left_assoc]

/-- The left lineator of a functor on diagrams, index by index. -/
def mapLeftLineator (X : IndDiagram A) (Y : IndDiagram M) :
    mapObj Φ (X ⊙ₗ Y) ≅ X ⊙ₗ mapObj Φ Y where
  hom := level (fun i => i) (fun i => δₗ Φ (X.F.obj i.1) (Y.F.obj i.2))
    fun u => ⟨u, mapLeftLineator_naturality Φ _ _⟩
  inv := level (fun i => i) (fun i => μₗ Φ (X.F.obj i.1) (Y.F.obj i.2))
    fun u => ⟨u, mapLeftLineator_inv_naturality Φ _ _⟩
  hom_inv_id := hom_ext fun _ => congrArg Point.mk (Functor.LeftLinear.δₗ_comp_μₗ _ _ _)
  inv_hom_id := hom_ext fun _ => congrArg Point.mk (Functor.LeftLinear.μₗ_comp_δₗ _ _ _)

theorem rep_mapLeftLineator (X : IndDiagram A) (Y : IndDiagram M) (i : X.J) (j : Y.J) :
    Rep (X := mapObj Φ (X ⊙ₗ Y)) (Y := X ⊙ₗ mapObj Φ Y) (j := (i, j)) (k := (i, j))
      (mapLeftLineator Φ X Y).hom (δₗ Φ (X.F.obj i) (Y.F.obj j)) :=
  rfl

/-- A functor that commutes with left actions does so on diagrams. -/
@[instance_reducible]
def mapLeftLinear : (map Φ).LeftLinear (IndDiagram A) :=
  leftLinearOfLineator _ (mapLeftLineator Φ)
    (fun {X X'} s Y => hom_ext fun i => by
      obtain ⟨i', f, hf⟩ := exists_rep s i.1
      have h := rep_mapHom Φ (rep_leftActionHomLeft (s := s) hf Y i.2)
      have h' := rep_leftActionHomLeft (s := s) hf (mapObj Φ Y) i.2
      exact (h.comp (rep_mapLeftLineator Φ X' Y i' i.2)).eq
        ((rep_mapLeftLineator Φ X Y i.1 i.2).comp h') (δₗ_naturality_left Φ f _))
    (fun X {Y Y'} t => hom_ext fun i => by
      obtain ⟨j', g, hg⟩ := exists_rep t i.2
      have h := rep_mapHom Φ (rep_leftActionHomRight X i.1 (t := t) hg)
      have h' := rep_leftActionHomRight X i.1 (rep_mapHom Φ (s := t) hg)
      exact (h.comp (rep_mapLeftLineator Φ X Y' i.1 j')).eq
        ((rep_mapLeftLineator Φ X Y i.1 i.2).comp h') (δₗ_naturality_right Φ _ g))
    (fun _ _ _ => hom_ext fun _ => congrArg Point.mk (δₗ_associativity _ _ _ _))
    fun _ => hom_ext fun _ => congrArg Point.mk (δₗ_unitality_hom _ _)

end LeftLinear

section RightLinear

variable (Φ : M ⥤ N) [Φ.RightLinear B]

theorem mapRightLineator_naturality {m m' : M} {b b' : B} (g : m ⟶ m') (f : b ⟶ b') :
    Φ.map (g ⊵ᵣ b ≫ m' ⊴ᵣ f) ≫ δᵣ Φ m' b' = δᵣ Φ m b ≫ Φ.map g ⊵ᵣ b ≫ Φ.obj m' ⊴ᵣ f := by
  rw [Φ.map_comp, Category.assoc, δᵣ_naturality_right, δᵣ_naturality_left_assoc]

theorem mapRightLineator_inv_naturality {m m' : M} {b b' : B} (g : m ⟶ m') (f : b ⟶ b') :
    (Φ.map g ⊵ᵣ b ≫ Φ.obj m' ⊴ᵣ f) ≫ μᵣ Φ m' b' = μᵣ Φ m b ≫ Φ.map (g ⊵ᵣ b ≫ m' ⊴ᵣ f) := by
  rw [Φ.map_comp, Category.assoc, μᵣ_naturality_right, μᵣ_naturality_left_assoc]

/-- The right lineator of a functor on diagrams, index by index. -/
def mapRightLineator (Y : IndDiagram M) (X : IndDiagram B) :
    mapObj Φ (Y ⊙ᵣ X) ≅ mapObj Φ Y ⊙ᵣ X where
  hom := level (fun i => i) (fun i => δᵣ Φ (Y.F.obj i.1) (X.F.obj i.2))
    fun u => ⟨u, mapRightLineator_naturality Φ _ _⟩
  inv := level (fun i => i) (fun i => μᵣ Φ (Y.F.obj i.1) (X.F.obj i.2))
    fun u => ⟨u, mapRightLineator_inv_naturality Φ _ _⟩
  hom_inv_id := hom_ext fun _ => congrArg Point.mk (Functor.RightLinear.δᵣ_comp_μᵣ _ _ _)
  inv_hom_id := hom_ext fun _ => congrArg Point.mk (Functor.RightLinear.μᵣ_comp_δᵣ _ _ _)

theorem rep_mapRightLineator (Y : IndDiagram M) (X : IndDiagram B) (j : Y.J) (i : X.J) :
    Rep (X := mapObj Φ (Y ⊙ᵣ X)) (Y := mapObj Φ Y ⊙ᵣ X) (j := (j, i)) (k := (j, i))
      (mapRightLineator Φ Y X).hom (δᵣ Φ (Y.F.obj j) (X.F.obj i)) :=
  rfl

/-- A functor that commutes with right actions does so on diagrams. -/
@[instance_reducible]
def mapRightLinear : (map Φ).RightLinear (IndDiagram B) :=
  rightLinearOfLineator _ (mapRightLineator Φ)
    (fun Y {X X'} s => hom_ext fun i => by
      obtain ⟨i', f, hf⟩ := exists_rep s i.2
      have h := rep_mapHom Φ (rep_rightActionHomRight Y i.1 (s := s) hf)
      have h' := rep_rightActionHomRight (mapObj Φ Y) i.1 (s := s) hf
      exact (h.comp (rep_mapRightLineator Φ Y X' i.1 i')).eq
        ((rep_mapRightLineator Φ Y X i.1 i.2).comp h') (δᵣ_naturality_right Φ _ f))
    (fun {Y Y'} t X => hom_ext fun i => by
      obtain ⟨j', g, hg⟩ := exists_rep t i.1
      have h := rep_mapHom Φ (rep_rightActionHomLeft (t := t) hg X i.2)
      have h' := rep_rightActionHomLeft (rep_mapHom Φ (s := t) hg) X i.2
      exact (h.comp (rep_mapRightLineator Φ Y' X j' i.2)).eq
        ((rep_mapRightLineator Φ Y X i.1 i.2).comp h') (δᵣ_naturality_left Φ g _))
    (fun _ _ _ => hom_ext fun _ => congrArg Point.mk (δᵣ_associativity _ _ _ _))
    fun _ => hom_ext fun _ => congrArg Point.mk (δᵣ_unitality_hom _ _)

end RightLinear

section CompIso

variable {Φ : M ⥤ N} {Ψ : N ⥤ M} (e : Φ ⋙ Ψ ≅ 𝟭 M)

/-- The isomorphism from a composite of two functors to the identity, at a diagram. -/
def mapCompIsoApp (X : IndDiagram M) : mapObj Ψ (mapObj Φ X) ≅ X where
  hom := level (fun j => j) (fun j => e.hom.app (X.F.obj j)) fun u => ⟨u, e.hom.naturality _⟩
  inv := level (fun j => j) (fun j => e.inv.app (X.F.obj j)) fun u => ⟨u, e.inv.naturality _⟩
  hom_inv_id := hom_ext fun _ => congrArg Point.mk (e.hom_inv_id_app _)
  inv_hom_id := hom_ext fun _ => congrArg Point.mk (e.inv_hom_id_app _)

theorem rep_mapCompIsoApp (X : IndDiagram M) (j : X.J) :
    Rep (X := mapObj Ψ (mapObj Φ X)) (j := j) (k := j) (mapCompIsoApp e X).hom
      (e.hom.app (X.F.obj j)) :=
  rfl

/-- Two functors whose composite is isomorphic to the identity have this property on diagrams. -/
def mapCompIso : map Φ ⋙ map Ψ ≅ 𝟭 (IndDiagram M) :=
  NatIso.ofComponents (mapCompIsoApp e) fun {X Y} s => hom_ext fun j => by
    obtain ⟨j', f, hf⟩ := exists_rep s j
    exact ((rep_mapHom Ψ (rep_mapHom Φ hf)).comp (rep_mapCompIsoApp e Y j')).eq
      ((rep_mapCompIsoApp e X j).comp hf) (e.hom.naturality f)

end CompIso

variable [Preadditive M] [Linear k M] [BimoduleCategory A B M]
variable [Preadditive N] [Linear k N] [BimoduleCategory A B N]
variable [EssentiallySmall.{u} M] [HasFiniteColimits M] [HasFiniteColimits N]

/-- A bimodule functor, applied to diagrams. -/
def bimoduleFunctor (F : BimoduleFunctor k A B M N) :
    BimoduleFunctor k (IndDiagram A) (IndDiagram B) (IndDiagram M) (IndDiagram N) where
  toFunctor := map F.toFunctor
  leftLinear := mapLeftLinear F.toFunctor
  rightLinear := mapRightLinear F.toFunctor
  isRightExactLinear := (isCocontinuousLinear_map F.isRightExactLinear).isRightExactLinear
  middle _ _ _ := hom_ext fun _ => congrArg Point.mk (F.middle _ _ _)

/-- Two bimodule functors whose composite is isomorphic to the identity have this property on
diagrams. -/
def bimoduleFunctorCompIso [EssentiallySmall.{u} N] {F : BimoduleFunctor k A B M N}
    {G : BimoduleFunctor k A B N M} (e : F.comp G ≅ BimoduleFunctor.id k A B M) :
    (bimoduleFunctor F).comp (bimoduleFunctor G) ≅
      BimoduleFunctor.id k (IndDiagram A) (IndDiagram B) (IndDiagram M) := by
  let i : F.toFunctor ⋙ G.toFunctor ≅ 𝟭 M :=
    ⟨e.hom.1, e.inv.1, congrArg Subtype.val e.hom_inv_id, congrArg Subtype.val e.inv_hom_id⟩
  exact
    { hom := ⟨(mapCompIso i).hom,
        ⟨fun _ _ => hom_ext fun _ => congrArg Point.mk (e.hom.2.1 _ _),
          fun _ _ => hom_ext fun _ => congrArg Point.mk (e.hom.2.2 _ _)⟩⟩
      inv := ⟨(mapCompIso i).inv,
        ⟨fun _ _ => hom_ext fun _ => congrArg Point.mk (e.inv.2.1 _ _),
          fun _ _ => hom_ext fun _ => congrArg Point.mk (e.inv.2.2 _ _)⟩⟩
      hom_inv_id := Subtype.ext (mapCompIso i).hom_inv_id
      inv_hom_id := Subtype.ext (mapCompIso i).inv_hom_id }

end CategoryTheory.IndDiagram
