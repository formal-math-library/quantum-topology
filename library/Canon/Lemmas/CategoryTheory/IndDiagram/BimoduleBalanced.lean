/-
Balanced functors of bimodule categories on ind-objects given by filtered diagrams.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Balanced
import Canon.Lemmas.CategoryTheory.IndDiagram.Bimodule

/-!
# Balanced functors of bimodule categories on filtered diagrams

* `CategoryTheory.IndDiagram.balancedLeftLinear`, `CategoryTheory.IndDiagram.balancedRightLinear`:
  a balanced functor that commutes with outer actions does so on diagrams.
* `CategoryTheory.IndDiagram.balancedBimoduleStructure`: the compatibilities hold on diagrams.
-/

universe u

namespace CategoryTheory.IndDiagram

open Limits MonoidalCategory TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

/-- A square with two opposite sides inverted. -/
theorem inv_square {X : Type*} [Category* X] {a b a' b' : X} {d : a ⟶ b} {m : b ⟶ a} {d' : a' ⟶ b'}
    {m' : b' ⟶ a'} {p : a ⟶ a'} {q : b ⟶ b'} (h : p ≫ d' = d ≫ q) (h₁ : m ≫ d = 𝟙 b)
    (h₂ : d' ≫ m' = 𝟙 a') : q ≫ m' = m ≫ p := by
  rw [← Category.comp_id p, ← h₂, reassoc_of% h, reassoc_of% h₁]

variable {k : Type u} [Field k]
variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
variable {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]

variable {F : BalancedFunctor k B M N P} [∀ n : N, Functor.LeftLinear (F.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (F.functor.obj m) C] (hF : F.IsBimoduleBalanced A C)

include hF

theorem leftLineator_naturality {a a' : A} {m m' : M} {n n' : N} (f : a ⟶ a') (g : m ⟶ m')
    (h : n ⟶ n') :
    ((F.functor.map (f ⊵ₗ m ≫ a' ⊴ₗ g)).app n ≫ (F.functor.obj (a' ⊙ₗ m')).map h) ≫
        δₗ (F.functor.flip.obj n') a' m' =
      δₗ (F.functor.flip.obj n) a m ≫ f ⊵ₗ (F.functor.obj m).obj n ≫
        a' ⊴ₗ ((F.functor.map g).app n ≫ (F.functor.obj m').map h) := by
  have h₁ : (F.functor.map (f ⊵ₗ m)).app n ≫ δₗ (F.functor.flip.obj n) a' m =
      δₗ (F.functor.flip.obj n) a m ≫ f ⊵ₗ (F.functor.obj m).obj n :=
    δₗ_naturality_left (F.functor.flip.obj n) f m
  have h₂ : (F.functor.map (a' ⊴ₗ g)).app n ≫ δₗ (F.functor.flip.obj n) a' m' =
      δₗ (F.functor.flip.obj n) a' m ≫ a' ⊴ₗ (F.functor.map g).app n :=
    δₗ_naturality_right (F.functor.flip.obj n) a' g
  rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc, hF.1, reassoc_of% h₂,
    reassoc_of% h₁, MonoidalLeftAction.actionHomRight_comp]

theorem leftLineator_inv_naturality {a a' : A} {m m' : M} {n n' : N} (f : a ⟶ a') (g : m ⟶ m')
    (h : n ⟶ n') :
    (f ⊵ₗ (F.functor.obj m).obj n ≫ a' ⊴ₗ ((F.functor.map g).app n ≫ (F.functor.obj m').map h)) ≫
        μₗ (F.functor.flip.obj n') a' m' =
      μₗ (F.functor.flip.obj n) a m ≫ (F.functor.map (f ⊵ₗ m ≫ a' ⊴ₗ g)).app n ≫
        (F.functor.obj (a' ⊙ₗ m')).map h :=
  inv_square (leftLineator_naturality hF f g h) (Functor.LeftLinear.μₗ_comp_δₗ _ _ _)
    (Functor.LeftLinear.δₗ_comp_μₗ _ _ _)

theorem rightLineator_naturality {m m' : M} {n n' : N} {c c' : C} (f : m ⟶ m') (g : n ⟶ n')
    (h : c ⟶ c') :
    ((F.functor.map f).app (n ⊙ᵣ c) ≫ (F.functor.obj m').map (g ⊵ᵣ c ≫ n' ⊴ᵣ h)) ≫
        δᵣ (F.functor.obj m') n' c' =
      δᵣ (F.functor.obj m) n c ≫ ((F.functor.map f).app n ≫ (F.functor.obj m').map g) ⊵ᵣ c ≫
        (F.functor.obj m').obj n' ⊴ᵣ h := by
  rw [Category.assoc, Functor.map_comp, Category.assoc, δᵣ_naturality_right,
    δᵣ_naturality_left_assoc, reassoc_of% (hF.2.1 f n c), MonoidalRightAction.comp_actionHomLeft,
    Category.assoc]

theorem rightLineator_inv_naturality {m m' : M} {n n' : N} {c c' : C} (f : m ⟶ m') (g : n ⟶ n')
    (h : c ⟶ c') :
    (((F.functor.map f).app n ≫ (F.functor.obj m').map g) ⊵ᵣ c ≫ (F.functor.obj m').obj n' ⊴ᵣ h) ≫
        μᵣ (F.functor.obj m') n' c' =
      μᵣ (F.functor.obj m) n c ≫ (F.functor.map f).app (n ⊙ᵣ c) ≫
        (F.functor.obj m').map (g ⊵ᵣ c ≫ n' ⊴ᵣ h) :=
  inv_square (rightLineator_naturality hF f g h) (Functor.RightLinear.μᵣ_comp_δᵣ _ _ _)
    (Functor.RightLinear.δᵣ_comp_μᵣ _ _ _)

attribute [local instance] leftAction rightAction bimoduleCategory

/-- The left lineator of a balanced functor of diagrams, index by index. -/
def leftLineator (X : IndDiagram A) (Y : IndDiagram M) (Z : IndDiagram N) :
    mapObj₂ F.functor (X ⊙ₗ Y) Z ≅ X ⊙ₗ mapObj₂ F.functor Y Z where
  hom := level (fun i => (i.1.1, (i.1.2, i.2)))
    (fun i => δₗ (F.functor.flip.obj (Z.F.obj i.2)) (X.F.obj i.1.1) (Y.F.obj i.1.2))
    fun u => ⟨(u.1.1, (u.1.2, u.2)), leftLineator_naturality hF _ _ _⟩
  inv := level (fun i => ((i.1, i.2.1), i.2.2))
    (fun i => μₗ (F.functor.flip.obj (Z.F.obj i.2.2)) (X.F.obj i.1) (Y.F.obj i.2.1))
    fun u => ⟨((u.1, u.2.1), u.2.2), leftLineator_inv_naturality hF _ _ _⟩
  hom_inv_id := hom_ext fun _ => congrArg Point.mk (Functor.LeftLinear.δₗ_comp_μₗ _ _ _)
  inv_hom_id := hom_ext fun _ => congrArg Point.mk (Functor.LeftLinear.μₗ_comp_δₗ _ _ _)

/-- The right lineator of a balanced functor of diagrams, index by index. -/
def rightLineator (X : IndDiagram M) (Y : IndDiagram N) (Z : IndDiagram C) :
    mapObj₂ F.functor X (Y ⊙ᵣ Z) ≅ mapObj₂ F.functor X Y ⊙ᵣ Z where
  hom := level (fun i => ((i.1, i.2.1), i.2.2))
    (fun i => δᵣ (F.functor.obj (X.F.obj i.1)) (Y.F.obj i.2.1) (Z.F.obj i.2.2))
    fun u => ⟨((u.1, u.2.1), u.2.2), rightLineator_naturality hF _ _ _⟩
  inv := level (fun i => (i.1.1, (i.1.2, i.2)))
    (fun i => μᵣ (F.functor.obj (X.F.obj i.1.1)) (Y.F.obj i.1.2) (Z.F.obj i.2))
    fun u => ⟨(u.1.1, (u.1.2, u.2)), rightLineator_inv_naturality hF _ _ _⟩
  hom_inv_id := hom_ext fun _ => congrArg Point.mk (Functor.RightLinear.δᵣ_comp_μᵣ _ _ _)
  inv_hom_id := hom_ext fun _ => congrArg Point.mk (Functor.RightLinear.μᵣ_comp_δᵣ _ _ _)

theorem rep_leftLineator (X : IndDiagram A) (Y : IndDiagram M) (Z : IndDiagram N) (i : X.J)
    (j : Y.J) (l : Z.J) : Rep (X := mapObj₂ F.functor (X ⊙ₗ Y) Z) (Y := X ⊙ₗ mapObj₂ F.functor Y Z)
      (j := ((i, j), l)) (k := (i, (j, l))) (leftLineator hF X Y Z).hom
      (δₗ (F.functor.flip.obj (Z.F.obj l)) (X.F.obj i) (Y.F.obj j)) :=
  rfl

theorem rep_rightLineator (X : IndDiagram M) (Y : IndDiagram N) (Z : IndDiagram C) (i : X.J)
    (j : Y.J) (l : Z.J) : Rep (X := mapObj₂ F.functor X (Y ⊙ᵣ Z)) (Y := mapObj₂ F.functor X Y ⊙ᵣ Z)
      (j := (i, (j, l))) (k := ((i, j), l)) (rightLineator hF X Y Z).hom
      (δᵣ (F.functor.obj (X.F.obj i)) (Y.F.obj j) (Z.F.obj l)) :=
  rfl

/-- A balanced functor that commutes with left actions does so on diagrams. -/
@[instance_reducible]
def balancedLeftLinear (Z : IndDiagram N) :
    ((map₂ F.functor).flip.obj Z).LeftLinear (IndDiagram A) :=
  leftLinearOfLineator _ (fun X Y => leftLineator hF X Y Z)
    (fun {X X'} s Y => hom_ext fun i => by
      obtain ⟨i', f, hf⟩ := exists_rep s i.1.1
      have h := rep_mapHomLeft F.functor (rep_leftActionHomLeft hf Y i.1.2) Z i.2
      exact (h.comp (rep_leftLineator hF X' Y Z i' i.1.2 i.2)).eq
        ((rep_leftLineator hF X Y Z i.1.1 i.1.2 i.2).comp
          (rep_leftActionHomLeft hf (mapObj₂ F.functor Y Z) (i.1.2, i.2)))
        (δₗ_naturality_left (F.functor.flip.obj (Z.F.obj i.2)) f _))
    (fun X {Y Y'} t => hom_ext fun i => by
      obtain ⟨j', g, hg⟩ := exists_rep t i.1.2
      have h := rep_mapHomLeft F.functor (rep_leftActionHomRight X i.1.1 (t := t) hg) Z i.2
      have h' := rep_leftActionHomRight X i.1.1 (rep_mapHomLeft F.functor (s := t) hg Z i.2)
      exact (h.comp (rep_leftLineator hF X Y' Z i.1.1 j' i.2)).eq
        ((rep_leftLineator hF X Y Z i.1.1 i.1.2 i.2).comp h')
        (δₗ_naturality_right (F.functor.flip.obj (Z.F.obj i.2)) _ g))
    (fun _ _ _ => hom_ext fun _ => congrArg Point.mk (δₗ_associativity _ _ _ _))
    fun _ => hom_ext fun _ => congrArg Point.mk (δₗ_unitality_hom _ _)

/-- A balanced functor that commutes with right actions does so on diagrams. -/
@[instance_reducible]
def balancedRightLinear (X : IndDiagram M) :
    ((map₂ F.functor).obj X).RightLinear (IndDiagram C) :=
  rightLinearOfLineator _ (fun Y Z => rightLineator hF X Y Z)
    (fun Y {Z Z'} s => hom_ext fun i => by
      obtain ⟨l', f, hf⟩ := exists_rep s i.2.2
      have h := rep_mapHomRight F.functor X i.1 (rep_rightActionHomRight Y i.2.1 (s := s) hf)
      have h' := rep_rightActionHomRight (mapObj₂ F.functor X Y) (i.1, i.2.1) (s := s) hf
      exact (h.comp (rep_rightLineator hF X Y Z' i.1 i.2.1 l')).eq
        ((rep_rightLineator hF X Y Z i.1 i.2.1 i.2.2).comp h')
        (δᵣ_naturality_right (F.functor.obj (X.F.obj i.1)) _ f))
    (fun {Y Y'} t Z => hom_ext fun i => by
      obtain ⟨j', g, hg⟩ := exists_rep t i.2.1
      have h := rep_mapHomRight F.functor X i.1 (rep_rightActionHomLeft (t := t) hg Z i.2.2)
      have h' := rep_rightActionHomLeft (rep_mapHomRight F.functor X i.1 (t := t) hg) Z i.2.2
      exact (h.comp (rep_rightLineator hF X Y' Z i.1 j' i.2.2)).eq
        ((rep_rightLineator hF X Y Z i.1 i.2.1 i.2.2).comp h')
        (δᵣ_naturality_left (F.functor.obj (X.F.obj i.1)) g _))
    (fun _ _ _ => hom_ext fun _ => congrArg Point.mk (δᵣ_associativity _ _ _ _))
    fun _ => hom_ext fun _ => congrArg Point.mk (δᵣ_unitality_hom _ _)

/-- A balanced functor of bimodule categories is one on diagrams. -/
def balancedBimoduleStructure [EssentiallySmall.{u} M] [HasFiniteColimits M]
    [EssentiallySmall.{u} N] [HasFiniteColimits N] [HasFiniteColimits P] :
    (balancedFunctor F).BimoduleStructure (IndDiagram A) (IndDiagram C) :=
  ⟨(balancedLeftLinear hF, balancedRightLinear hF), by
    refine ⟨fun X Y {Z Z'} s => hom_ext fun i => ?_, fun {X X'} s Y Z => hom_ext fun i => ?_,
      fun _ _ _ _ => hom_ext fun _ => congrArg Point.mk (hF.2.2.1 _ _ _ _),
      fun _ _ _ _ => hom_ext fun _ => congrArg Point.mk (hF.2.2.2.1 _ _ _ _),
      fun _ _ _ _ => hom_ext fun _ => congrArg Point.mk (hF.2.2.2.2 _ _ _ _)⟩
    · obtain ⟨l', f, hf⟩ := exists_rep s i.2
      have h := rep_mapHomRight F.functor (X ⊙ₗ Y) i.1 (t := s) hf
      have h' := rep_leftActionHomRight X i.1.1 (rep_mapHomRight F.functor Y i.1.2 (t := s) hf)
      exact (h.comp (rep_leftLineator hF X Y Z' i.1.1 i.1.2 l')).eq
        ((rep_leftLineator hF X Y Z i.1.1 i.1.2 i.2).comp h') (hF.1 _ _ f)
    · obtain ⟨i', f, hf⟩ := exists_rep s i.1
      have h := rep_mapHomLeft F.functor (s := s) hf (Y ⊙ᵣ Z) i.2
      have h' := rep_rightActionHomLeft (rep_mapHomLeft F.functor (s := s) hf Y i.2.1) Z i.2.2
      exact (h.comp (rep_rightLineator hF X' Y Z i' i.2.1 i.2.2)).eq
        ((rep_rightLineator hF X Y Z i.1 i.2.1 i.2.2).comp h') (hF.2.1 f _ _)⟩

end CategoryTheory.IndDiagram
