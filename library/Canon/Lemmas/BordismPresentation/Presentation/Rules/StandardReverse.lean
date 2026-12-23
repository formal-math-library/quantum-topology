/-
The reversed standard handle cells and the cancellation of handles which meet once.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.AnomalyCylinder
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardCells

/-!
# Reversed standard handles and cancellation

The cells `ν†`, `μ†` and `ε`, whiskered, give the standard handles reversed in time: a component
without handles removed, a component split, a handle removed.  A split followed by the removal of
the new component is nothing, and so is a handle inserted, changed inside and removed, when this
composite is nothing on the handle alone; in an anomaly-free modular object this holds for the
twist of a tube.

## Main definitions

* `BordismPresentation.StandardHandle.death`, `BordismPresentation.StandardHandle.split`,
  `BordismPresentation.StandardHandle.lower`: the reversed standard handles.

## Main results

* `BordismPresentation.StandardHandle.split_death_first`: cancellation of indices two and three.
* `BordismPresentation.StandardHandle.genus_lower`: cancellation of indices one and two.
-/

open CategoryTheory Bicategory
open BordismPresentation.MappingClass

universe w v u₁

noncomputable section

namespace BordismPresentation.StandardHandle

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The first component, without handles, removed. -/
def death (hs : List ℕ) : closed D (0 :: hs) ⟶ closed D hs :=
  (D.unit ◁ (λ_ D.counit).hom) ▷ closed D hs ≫ D.nuDagger ▷ closed D hs ≫ (λ_ _).hom

/-- A component split in two. -/
def split (a b : ℕ) : surface D (b + a) ⟶ surface D a ≫ surface D b :=
  D.unit ◁ (towerAdd D a b).inv ▷ D.counit ⊗≫ (D.unit ≫ tower D a) ◁ D.muDagger ▷
    (tower D b ≫ D.counit) ⊗≫ 𝟙 _

/-- The first component split in two, in a standard composite. -/
abbrev splitFirst (a b : ℕ) (hs : List ℕ) :
    closed D ((b + a) :: hs) ⟶ closed D (a :: b :: hs) :=
  split D a b ▷ closed D hs ≫ (α_ _ _ _).hom

/-- The first handle of a component removed. -/
def lower (a : ℕ) : surface D (a + 1) ⟶ surface D a :=
  D.unit ◁ (D.epsilon ▷ tower D a ≫ (λ_ (tower D a)).hom) ▷ D.counit

/-- **A component split off at the start and removed is nothing.** -/
theorem split_death_first
    (hD : D.BiadjointLaw)
    (h : ℕ) (hs : List ℕ) : splitFirst D 0 h hs ≫ death D (h :: hs) = 𝟙 _ := by
  dsimp only [death, split, splitFirst, closed, surface, tower, towerAdd, Nat.add_zero]
  calc _ = 𝟙 _ ⊗≫ rightZigzag D.muDagger D.nuDagger ▷ (tower D h ≫ D.counit) ▷ closed D hs
        ⊗≫ 𝟙 _ := by
        dsimp only [rightZigzag]
        bicategory
    _ = _ := by
        rw [hD.2.2.2.2]
        bicategory

/-- **A handle inserted, changed inside and removed.**  It is nothing when it is nothing on the
handle alone. -/
theorem genus_lower {x : Aut (torus D)} (hx : D.epsilonDagger ≫ x.hom ≫ D.epsilon = 𝟙 (𝟙 D.obj))
    (a : ℕ) : genus D a ≫ (surfaceHom D (a + 1) (torusAt D (a + 1) 1 x)).hom ≫ lower D a = 𝟙 _ := by
  calc _ = D.unit ◁ ((λ_ (tower D a)).inv ≫ (D.epsilonDagger ≫ x.hom ≫ D.epsilon) ▷ tower D a ≫
        (λ_ (tower D a)).hom) ▷ D.counit := by
        show genus D a ≫ (D.unit ◁ (x.hom ▷ tower D a) ▷ D.counit) ≫ lower D a = _
        dsimp only [genus, lower, surface, tower]
        simp
    _ = _ := by
        rw [hx]
        simp

/-- **A handle inserted, the other tube twisted, and removed.**  This is nothing as well. -/
theorem genus_rightTube_lower (hD : D.IsAnomalyFree) (a : ℕ) :
    genus D a ≫ (surfaceHom D (a + 1) (torusAt D (a + 1) 1 (rightTube D))).hom ≫ lower D a =
      𝟙 _ :=
  genus_lower D (by
    refine Eq.trans ?_ (bubble_twist_eq_id' D hD)
    show D.epsilonDagger ≫ (D.comul ◁ ((λ_ D.mul).inv ≫
      ModularObjectData.factorLoop (𝟙 _) D.twist.hom ▷ D.mul ≫ (λ_ D.mul).hom)) ≫ D.epsilon = _
    unfold ModularObjectData.bubble ModularObjectData.factorLoop
    bicategory) a

end BordismPresentation.StandardHandle
