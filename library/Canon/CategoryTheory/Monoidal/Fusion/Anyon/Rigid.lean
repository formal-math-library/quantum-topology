import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic


noncomputable section
universe v u
namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerCategory C]
variable (C) in
def DualityAxiom : Prop :=
  ∀ a : SimpleClass C, ∃ (ā : SimpleClass C) (ξ : 𝟙_ C ⟶ a.1.out ⊗ ā.1.out)
    (η : 𝟙_ C ⟶ ā.1.out ⊗ a.1.out), vacuumSplitLeft a.1.out ≫ ξ ▷ a.1.out ≫
        (α_ _ _ _).hom ≫ (vacuumSplitRight a.1.out ≫ a.1.out ◁ η)† ≠ 0

structure NormalizedCupCap (a ā : C) where
  cup : 𝟙_ C ⟶ a ⊗ ā
  cupBar : 𝟙_ C ⟶ ā ⊗ a
  zigzag_left : cup ▷ a ≫ (α_ a ā a).hom ≫ a ◁ cupBar† = (λ_ a).hom ≫ (ρ_ a).inv
  zigzag_bar_left : ā ◁ cup ≫ (α_ ā a ā).inv ≫ cupBar† ▷ ā = (ρ_ ā).hom ≫ (λ_ ā).inv
  zigzag_right : a ◁ cupBar ≫ (α_ a ā a).inv ≫ cup† ▷ a = (ρ_ a).hom ≫ (λ_ a).inv
  zigzag_bar_right : cupBar ▷ ā ≫ (α_ ā a ā).hom ≫ ā ◁ cup† = (λ_ ā).hom ≫ (ρ_ ā).inv
  loop : cup ≫ cup† = cupBar ≫ cupBar†

namespace NormalizedCupCap

variable {a ā : C} (P : NormalizedCupCap a ā)

@[instance_reducible]
def pairing : ExactPairing a ā :=
  ⟨P.cup, P.cupBar†, P.zigzag_bar_left, P.zigzag_left⟩

@[instance_reducible]
def pairingBar : ExactPairing ā a :=
  ⟨P.cupBar, P.cup†, P.zigzag_right, P.zigzag_bar_right⟩

def dim [IsAbsolutelySimple ℂ (𝟙_ C)] : ℝ :=
  ‖IsAbsolutelySimple.scalar ℂ (P.cup ≫ P.cup†)‖

@[instance_reducible]
def turnPairing (Q : NormalizedCupCap ā a) (own : Bool) : ExactPairing a ā :=
  cond own P.pairing Q.pairingBar

def lineSnake (Q : NormalizedCupCap ā a) : (n : ℕ) → (Fin (2 * n) → Bool) → (a ⟶ a)
  | 0, _ => 𝟙 a
  | n + 1, d => (λ_ a).inv ≫ (P.turnPairing Q (!d ⟨0, by omega⟩)).coevaluation' ▷ a ≫
      (α_ a ā a).hom ≫ a ◁ (P.turnPairing Q (d ⟨1, by omega⟩)).evaluation' ≫ (ρ_ a).hom ≫
        lineSnake Q n fun i => d ⟨i + 2, by omega⟩

def lineLoop (Q : NormalizedCupCap ā a) (n : ℕ) (d : Fin (2 * (n + 1)) → Bool) : 𝟙_ C ⟶ 𝟙_ C :=
  (P.turnPairing Q (!d ⟨0, by omega⟩)).coevaluation' ≫
    P.lineSnake Q n (fun i => d ⟨i + 1, by omega⟩) ▷ ā ≫
      (cond (d ⟨2 * n + 1, by omega⟩) P.pairingBar Q.pairing).evaluation'

variable {b bBar c cBar : C} (Pb : NormalizedCupCap b bBar)

variable [IsAbsolutelySimple ℂ (𝟙_ C)]

end NormalizedCupCap

def PlanarCut (C : Type u) : Type u := List C

structure PlanarLayer (x y : PlanarCut C) : Type (max u v) where
  left : List C
  dom : List C
  cod : List C
  right : List C
  vertex : tensorList dom ⟶ tensorList cod
  src : (x : List C) = left ++ (dom ++ right)
  tgt : (y : List C) = left ++ (cod ++ right)

instance : Quiver (PlanarCut C) := ⟨PlanarLayer⟩

abbrev OrientedPlanarGraph (bs as : List C) : Type _ := Quiver.Path (V := PlanarCut C) bs as

def PlanarLayer.eval {x y : PlanarCut C} (L : PlanarLayer x y) :
    tensorList (x : List C) ⟶ tensorList (y : List C) :=
  eqToHom (congrArg tensorList L.src) ≫ (tensorListAppendIso L.left _).hom ≫
    tensorList L.left ◁ ((tensorListAppendIso L.dom L.right).hom ≫ L.vertex ▷ _ ≫
      (tensorListAppendIso L.cod L.right).inv) ≫
    (tensorListAppendIso L.left _).inv ≫ eqToHom (congrArg tensorList L.tgt).symm

def planarGraphValue : {x y : PlanarCut C} → Quiver.Path x y →
    (tensorList (x : List C) ⟶ tensorList (y : List C))
  | _, _, .nil => 𝟙 _
  | _, _, .cons p L => planarGraphValue p ≫ PlanarLayer.eval L

end CategoryTheory.MonoidalCategory
