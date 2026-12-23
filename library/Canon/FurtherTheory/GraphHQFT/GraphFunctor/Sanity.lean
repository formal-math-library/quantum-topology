/-
Tests of the functor from the coloured G-graphs in the strip to their colours.
-/
import Canon.FurtherTheory.GraphHQFT.GraphCat.Sanity
import Canon.FurtherTheory.GraphHQFT.GraphFunctor

/-!
# Tests for the functor of coloured `G`-graphs

* Values on elementary graphs, and uniqueness: they determine the functor.
* The functor turns closures into traces and commutes with the action of `G`.  It is full, and not
  faithful.
* Graphs coloured by lines: the invariants in `k` of the unknot, of the Hopf link and of a trefoil with
  a coupon.  Two strands can wind round each other any number of times.
* On coloured ribbon graphs the functor is that of Reshetikhin and Turaev.
-/

namespace FurtherTheory.GraphHQFT.GraphFunctorSanity

open CategoryTheory MonoidalCategory TensorCat CrossedRibbon GraphDiagramSanity
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open Equiv (swap)
open GraphCat (homMk)
open GraphCatSanity (line)
open RibbonDiagramB (dualRow)

universe w w' v u

noncomputable section

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C} (hS : S.IsGRibbon)

/-- A signed colour goes to its object or to the dual of its object, and rows side by side go to the
tensor product. -/
theorem obj_row (V : Colour S) (X Y : GraphCat S) :
    (graphFunctor hS).obj (FreeMonoidalCategory.of (V, true)) = V.obj ∧
      (graphFunctor hS).obj (FreeMonoidalCategory.of (V, false)) = (V.objᘁ : C) ∧
      (graphFunctor hS).obj (𝟙_ (GraphCat S)) = 𝟙_ C ∧
      (graphFunctor hS).obj (X ⊗ Y) = (graphFunctor hS).obj X ⊗ (graphFunctor hS).obj Y :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A coupon goes to its colour.  So the functor is full. -/
theorem map_coupon (X Y : GraphCat S)
    (f : (rowFunctor S).obj X ⟶ (rowFunctor S).obj Y) :
    (graphFunctor hS).map (homMk (.coupon X Y f)) = f :=
  rfl

/-- The functor is not faithful: a coupon coloured by the identity is not a strand. -/
theorem exists_map_eq (X : GraphCat S) :
    ∃ f : X ⟶ X, f ≠ 𝟙 X ∧ (graphFunctor hS).map f = (graphFunctor hS).map (𝟙 X) :=
  ⟨homMk (.coupon X X (𝟙 _)), fun h => absurd (GraphCat.homMk_eq_iff.1 h).numCoupons_eq
    (by simp [GraphDiagram.numCoupons]), ((graphFunctor hS).map_id X).symm⟩

/-- Two graphs side by side go to the tensor product of their morphisms. -/
theorem map_tensorHom {X Y X' Y' : GraphCat S} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (graphFunctor hS).map (f ⊗ₘ g) = (graphFunctor hS).map f ⊗ₘ (graphFunctor hS).map g := by
  obtain ⟨D, rfl⟩ := GraphCat.exists_homMk f
  obtain ⟨D', rfl⟩ := GraphCat.exists_homMk g
  rfl

/-- The closure of a graph goes to the trace. -/
theorem map_closure {X : GraphCat S} (D : GraphDiagram S X X) :
    (graphFunctor hS).map (homMk D.closure) =
      PivotalCategoryB.leftTrace ((graphFunctor hS).map (homMk D)) :=
  D.eval_closure

/-- The functor commutes with the action of `G` on graphs and on their colours. -/
theorem map_conj (g : G) {X Y : GraphCat S} (D : GraphDiagram S X Y) :
    (graphFunctor hS).map (homMk (D.conj g)) ≫ (moveIso g Y).hom =
      (moveIso g X).hom ≫ (S.action.F g).map ((graphFunctor hS).map (homMk D)) :=
  D.eval_conj hS.isPivotalFunctor g

/-- **Uniqueness.**  The values on elementary graphs determine the functor. -/
theorem map_unique
    (F : ∀ {X Y : GraphCat S}, (X ⟶ Y) → ((rowFunctor S).obj X ⟶ (rowFunctor S).obj Y))
    (hcomp : ∀ {X Y Z : GraphCat S} (f : X ⟶ Y) (g : Y ⟶ Z), F (f ≫ g) = F f ≫ F g)
    (htensor : ∀ {X Y X' Y' : GraphCat S} (f : X ⟶ Y) (g : X' ⟶ Y'), F (f ⊗ₘ g) = F f ⊗ₘ F g)
    (hstrands : ∀ {X Y : Row S} (s : X ⟶ Y), F (GraphCat.strands.map s) = (rowFunctor S).map s)
    (hcrossing : ∀ X Y : GraphCat S, F (homMk (.crossing X Y _ rfl)) =
      (S.braiding _ _ (component_rowDegree X) ((rowFunctor S).obj Y)).hom ≫
        (moveIso (rowDegree X) Y).inv ▷ (rowFunctor S).obj X)
    (hcup : ∀ X : GraphCat S, F (homMk (.cup X _ rfl)) = (GraphDiagram.rowPairing X).coevaluation')
    (hcap : ∀ X : GraphCat S, F (homMk (.cap X _ rfl)) = (GraphDiagram.rowPairing X).evaluation')
    (hcoupon : ∀ (X Y : GraphCat S) (f : (rowFunctor S).obj X ⟶ (rowFunctor S).obj Y),
      F (homMk (.coupon X Y f)) = f) {X Y : GraphCat S} (f : X ⟶ Y) :
    F f = (graphFunctor hS).map f := by
  obtain ⟨D, rfl⟩ := GraphCat.exists_homMk f
  induction D with
  | strands s => exact hstrands s
  | comp f g hf hg => exact (hcomp (homMk f) (homMk g)).trans (congrArg₂ (· ≫ ·) hf hg)
  | tensor f g hf hg => exact (htensor (homMk f) (homMk g)).trans (congrArg₂ (· ⊗ₘ ·) hf hg)
  | crossing X Y Y' h =>
    subst h
    exact hcrossing X Y
  | crossingInv X Y Y' h =>
    subst h
    have h₁ : F (homMk (.crossing X Y _ rfl)) ≫ F (homMk (.crossingInv X Y _ rfl)) = 𝟙 _ :=
      (hcomp _ _).symm.trans ((congrArg (fun t => F t) (GraphCat.crossing X Y _ rfl).hom_inv_id).trans
        ((hstrands (𝟙 (X.tensor Y))).trans ((rowFunctor S).map_id _)))
    have h₂ : F (homMk (.crossing X Y _ rfl)) =
        (GraphDiagram.crossingIso (component_rowDegree X) Y).hom := hcrossing X Y
    rw [h₂] at h₁
    exact ((Iso.eq_inv_comp _).2 h₁).trans (Category.comp_id _)
  | cup X X' h =>
    subst h
    exact hcup X
  | cap X X' h =>
    subst h
    exact hcap X
  | coupon X Y f => exact hcoupon X Y f

end General

/-! ### Graphs coloured by lines -/

section Lines

attribute [local instance] chargePivotal

/-- The functor for the graphs coloured by lines. -/
abbrev F : StrongMonoidalFunctor (GraphCat lines) (PointedSkel ℚ (S₃ × Multiplicative ℤ)) :=
  graphFunctor (isGRibbon_chargedLines ℚ S₃ _)

/-- The scalar of an endomorphism of the unit line. -/
theorem endScalar_line (f : 𝟙_ (PointedSkel ℚ (S₃ × Multiplicative ℤ)) ⟶ 𝟙_ _) :
    endScalar ℚ f = f.1 := by
  have h : f = f.1 • 𝟙 _ := PointedSkel.hom_ext (by simp)
  rw [h, endScalar_smul_id ℚ (PointedSkel.id_ne_zero _)]
  simp

/-- The invariant of an unknot of charge `1`. -/
theorem endScalar_unknot (a : S₃) :
    endScalar ℚ (F.map (homMk (GraphDiagram.id (strand 1 a 1)).closure)) = -1 :=
  (endScalar_line _).trans (val_unknot a)

/-- The invariant of the Hopf link whose components have the charges `m` and `n`. -/
theorem endScalar_hopf (m n : ℤ) :
    endScalar ℚ (F.map (homMk (fullTwist m n).closure)) = (-1) ^ (m + n) * 4 ^ (m * n) :=
  (endScalar_line _).trans (val_hopf m n)

/-- The invariant of a trefoil with a coupon, coloured by the three transpositions. -/
theorem endScalar_trefoil (f) : endScalar ℚ (F.map (homMk (trefoil f))) = 8 * f.1 :=
  (endScalar_line _).trans (val_trefoil f)

/-- Two strands that wind round each other once. -/
def winding : End (line 1 1 1 ⊗ line 1 1 1) :=
  homMk (fullTwist 1 1)

/-- Each winding multiplies the value by `4`. -/
theorem map_winding_pow (n : ℕ) : (F.map (winding ^ n)).1 = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (F.map winding).1 = 4 := by
      change (fullTwist 1 1).eval.1 = 4
      rw [fullTwist, val_comp, val_cross]
      norm_num
    rw [pow_succ, End.mul_def, F.map_comp, PointedSkel.comp_val, ih, h, pow_succ, mul_comm]

/-- Two strands can wind round each other any number of times. -/
theorem winding_pow_injective : Function.Injective fun n : ℕ => winding ^ n := fun m n e =>
  pow_right_injective₀ (by norm_num) (by norm_num) ((map_winding_pow m).symm.trans
    ((congrArg (fun t => (F.map t).1) e).trans (map_winding_pow n)))

end Lines

/-! ### Coloured ribbon graphs -/

section Ribbon

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {γ : Grading G C}
  {hγ : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) X}

/-- On coloured ribbon graphs the functor is that of Reshetikhin and Turaev. -/
theorem map_ofRibbon (hS : (BraidedGCrossed.ofBraided k γ hγ).IsGRibbon)
    (h₁ : ∀ X, γ.component 1 X) {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) :
    (graphFunctor hS).map (homMk (GraphDiagram.ofRibbon h₁ D)) ≫ (ofRowIso k hγ h₁ Y).hom =
      (ofRowIso k hγ h₁ X).hom ≫
        RibbonDiagramB.eval (pivotalTwist C pivotalIso pivotalIso_naturality) D :=
  GraphDiagram.eval_ofRibbon h₁ D

end Ribbon

end

end FurtherTheory.GraphHQFT.GraphFunctorSanity
