/-
The squares of standard handles of index one as equations of cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardParallel
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardPosition

/-!
# Squares of two handles of index one

Forward equations of cells for two handles of index one on a standard closed composite, each a
handle inserted or two components joined: two loops at one component, a loop and an edge which
meet, two edges in a chain and two edges apart.

## Main definitions

* `BordismPresentation.StandardSquare.insertHandle`: a handle inserted at a place of a component.

## Main results

* `loops_one`, `loop_edge`, `edges_chain`, `edges_apart`: the squares.
* `eqToHom_torusAt`: equal components pass an automorphism of a torus in them.
-/

universe w v u₁

open CategoryTheory Bicategory
open BordismPresentation.MappingClass
open BordismPresentation.StandardHandle (closed joinFirst genus)

noncomputable section

namespace BordismPresentation.StandardSquare

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A handle inserted after the first `i` tori of a component. -/
abbrev insertHandle (g i : ℕ) : surface D g ⟶ surface D (g + 1) :=
  D.unit ◁ insertAt D g i ▷ D.counit

/-- Two cells inserted at the front of a row, in either order. -/
theorem insert_twice {B : Type*} [Bicategory B] {o p q : B} (f : o ⟶ p) (g : p ⟶ q) (T : p ⟶ p)
    {R : p ⟶ p} (x : 𝟙 p ⟶ R) :
    f ◁ ((λ_ T).inv ≫ x ▷ T) ▷ g ≫ f ◁ (R ◁ ((λ_ T).inv ≫ x ▷ T)) ▷ g =
      f ◁ ((λ_ T).inv ≫ x ▷ T) ▷ g ≫
        f ◁ ((λ_ (R ≫ T)).inv ≫ x ▷ (R ≫ T)) ▷ g := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, ← comp_whiskerRight]
  refine congrArg (fun z => f ◁ z ▷ g) ?_
  generalize hy : (λ_ T).inv ≫ x ▷ T = y
  calc y ≫ R ◁ y = (λ_ T).inv ≫ (x ▷ T ≫ R ◁ y) := by
        conv_lhs => arg 1; rw [← hy]
        rw [Category.assoc]
    _ = (λ_ T).inv ≫ 𝟙 p ◁ y ≫ x ▷ (R ≫ T) := by rw [whisker_exchange]
    _ = _ := by rw [← leftUnitor_inv_naturality_assoc]

/-- **Two loops at one component.** -/
theorem loops_one (a : ℕ) (hs : List ℕ) :
    genus D a ▷ closed D hs ≫ insertHandle D (a + 1) 1 ▷ closed D hs =
      genus D a ▷ closed D hs ≫ genus D (a + 1) ▷ closed D hs :=
  (comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ closed D hs)
    (insert_twice D.unit D.counit (tower D a) D.epsilonDagger)).trans (comp_whiskerRight _ _ _))

/-- **A loop and an edge which meet.** -/
theorem loop_edge (a b : ℕ) (hs : List ℕ) :
    genus D a ▷ closed D (b :: hs) ≫ joinFirst D (a + 1) b hs =
      joinFirst D a b hs ≫ genus D (b + a) ▷ closed D hs := by
  dsimp only [joinFirst, closed]
  rw [Category.assoc, ← comp_whiskerRight, ← StandardHandle.genus_join_first, comp_whiskerRight]
  simp

/-- **Two edges in a chain.** -/
theorem edges_chain (a b c : ℕ) (hs : List ℕ) :
    joinFirst D a b (c :: hs) ≫ joinFirst D (b + a) c hs =
      surface D a ◁ joinFirst D b c hs ≫ joinFirst D a (c + b) hs ≫
        eqToHom (congrArg (fun n => closed D (n :: hs)) (Nat.add_assoc c b a)) := by
  have e := congrArg (fun z => z ▷ closed D hs) (StandardHandle.join_assoc D a b c)
  simp only [comp_whiskerRight, eqToHom_whiskerRight] at e
  dsimp only [joinFirst, closed]
  calc _ = 𝟙 _ ⊗≫ (StandardHandle.join D a b ▷ surface D c ▷ closed D hs ≫
        StandardHandle.join D (b + a) c ▷ closed D hs) := by bicategory
    _ = _ := by
        rw [e]
        bicategory

/-- **Two edges apart.** -/
theorem edges_apart (a b c d : ℕ) (hs : List ℕ) :
    joinFirst D a b (c :: d :: hs) ≫ surface D (b + a) ◁ joinFirst D c d hs =
      surface D a ◁ (surface D b ◁ joinFirst D c d hs) ≫ joinFirst D a b ((d + c) :: hs) := by
  dsimp only [joinFirst, closed]
  generalize (α_ (surface D c) (surface D d) (closed D hs)).inv ≫
    StandardHandle.join D c d ▷ closed D hs = z
  rw [Category.assoc, ← whisker_exchange]
  simp

variable {D}

/-- An equality of components passes an automorphism of a torus in them. -/
theorem eqToHom_torusAt {n n' : ℕ} (e : n = n') (k : ℕ) (x : Aut (torus D)) :
    eqToHom (StandardHandle.surface_congr D e) ≫ (surfaceHom D n' (torusAt D n' k x)).hom =
      (surfaceHom D n (torusAt D n k x)).hom ≫ eqToHom (StandardHandle.surface_congr D e) := by
  subst e
  simp

end BordismPresentation.StandardSquare
