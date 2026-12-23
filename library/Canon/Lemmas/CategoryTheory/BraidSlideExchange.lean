/-
Two chains of moves, each beside the other point at rest outside its own path.
-/
import Canon.Lemmas.CategoryTheory.BraidSlideChain

/-!
# Chains of two points in the two orders

A point may rest at a virtual position next to the first or the last position of its chain. Moving
one point along its chain while the other rests, and then the other, differs from the other order
only by the two steps between the virtual and the true positions at the start and at the end
(`BraidSlide.chainSecond_comp_chainFirst`), as soon as these steps form squares with the links of
the other chain and the links of the two chains form squares.

The configuration is a function `conf` of the two positions; `BraidSlide.gapSlot` is the one of two
points in given gaps, the order being given where they share a gap.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.BraidSlide

/-- The configuration of two points in the gaps `g` and `h`, the second one first when they share
a gap and `c`. -/
@[reducible] def gapSlot : ℕ → ℕ → Bool → Slot
  | 0, 0, c => bif c then .secondHere 0 else .firstHere 0
  | 0, h + 1, _ => .firstHere (h + 1)
  | g + 1, 0, _ => .secondHere (g + 1)
  | g + 1, h + 1, c => .behind (gapSlot g h c)

/-- The first point of `gapSlot g h c` lies in the gap `g`. -/
theorem gapFirst_gapSlot : ∀ g h c, (gapSlot g h c).gapFirst = g
  | 0, 0, c => by cases c <;> rfl
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | g + 1, h + 1, c => congrArg (· + 1) (gapFirst_gapSlot g h c)

/-- The second point of `gapSlot g h c` lies in the gap `h`. -/
theorem gapSecond_gapSlot : ∀ g h c, (gapSlot g h c).gapSecond = h
  | 0, 0, c => by cases c <;> rfl
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | g + 1, h + 1, c => congrArg (· + 1) (gapSecond_gapSlot g h c)

/-- In `gapSlot g h c` the second point comes first when `h < g`, or when `h = g` and `c` holds. -/
theorem secondBefore_gapSlot : ∀ g h c,
    (gapSlot g h c).secondBefore = (decide (h < g) || (decide (h = g) && c))
  | 0, 0, c => by cases c <;> rfl
  | 0, _ + 1, _ => by simp [Slot.secondBefore]
  | _ + 1, 0, _ => by simp [Slot.secondBefore]
  | g + 1, h + 1, c => by
    simp [Slot.secondBefore, secondBefore_gapSlot g h c]

/-- Exchanging the points of `gapSlot g h c` gives `gapSlot h g (!c)`. -/
theorem swap_gapSlot : ∀ g h c, (gapSlot g h c).swap = gapSlot h g (!c)
  | 0, 0, c => by cases c <;> rfl
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | g + 1, h + 1, c => congrArg Slot.behind (swap_gapSlot g h c)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (S T : C) (l : List C)

/-- Exchanging the two points twice gives back the configuration. -/
theorem swap_swap : ∀ p : Slot, p.swap.swap = p
  | .firstHere _ => rfl
  | .secondHere _ => rfl
  | .behind p => congrArg Slot.behind (swap_swap p)

/-- Exchanging the names of equal configurations. -/
theorem swapPair_congr {p q : Slot} (h : p = q) :
    (swapPair S T p l).hom = eqToHom (congrArg (pairWord S T · l) h) ≫ (swapPair S T q l).hom ≫
      eqToHom (congrArg (pairWord T S ·.swap l) h.symm) := by
  subst h
  simp

/-- Exchanging the names twice changes nothing. -/
theorem swapPair_comp_swapPair : ∀ (p : Slot) (l : List C),
    (swapPair S T p l).hom ≫ (swapPair T S p.swap l).hom =
      eqToHom (congrArg (pairWord S T · l) (swap_swap p)).symm
  | .firstHere _, _ => by simp [swapPair]
  | .secondHere _, _ => by simp [swapPair]
  | .behind p, [] => swapPair_comp_swapPair p []
  | .behind p, X :: l => by
    simp only [swapPair, whiskerLeftIso_hom, ← whiskerLeft_comp, swapPair_comp_swapPair p l,
      whiskerLeft_eqToHom]

variable [BraidedCategory C]

/-- A move between equal configurations changes nothing. -/
theorem moveFirst_of_eq (o o' : Bool) {p q : Slot} (h : p = q) :
    (moveFirst o o' S T l p q).hom = eqToHom (congrArg (pairWord S T · l) h) := by
  subst h
  simp [moveFirst]

/-- A move between equal configurations changes nothing. -/
theorem moveSecond_of_eq (o o' : Bool) {p q : Slot} (h : p = q) :
    (moveSecond o o' S T l p q).hom = eqToHom (congrArg (pairWord S T · l) h) := by
  subst h
  simp [moveSecond]

/-- Moves between equal configurations are equal. -/
theorem moveFirst_congr (o o' : Bool) {p q p' q' : Slot} (hp : p = p') (hq : q = q') :
    (moveFirst o o' S T l p q).hom = eqToHom (congrArg (pairWord S T · l) hp) ≫
      (moveFirst o o' S T l p' q').hom ≫ eqToHom (congrArg (pairWord S T · l) hq.symm) := by
  subst hp hq
  simp

/-- Moves between equal configurations are equal. -/
theorem moveSecond_congr (o o' : Bool) {p q p' q' : Slot} (hp : p = p') (hq : q = q') :
    (moveSecond o o' S T l p q).hom = eqToHom (congrArg (pairWord S T · l) hp) ≫
      (moveSecond o o' S T l p' q').hom ≫ eqToHom (congrArg (pairWord S T · l) hq.symm) := by
  subst hp hq
  simp

section Chains

variable {α : Type*} {conf : α → α → Slot}
  (hS : ∀ a b b', (conf a b).gapFirst = (conf a b').gapFirst)
  (hT : ∀ a a' b, (conf a b).gapSecond = (conf a' b).gapSecond)
include hS hT

/-- **The two orders of two chains.** The first point runs from `a` along `L` and rests at `va`
before or at `vz` after; the second from `b` along `K`, resting at `vb` or `vw`. The two orders
differ by the steps from rest at both ends. -/
theorem chainSecond_comp_chainFirst {va a vz vb b vw : α} {L K : List (Bool × α)}
    {σ ρ π τ : Bool} (hLK : ∀ x ∈ links a L, ∀ y ∈ links b K, SquareOK conf x y)
    (hσ : ∀ y ∈ links b K, SquareOK conf (σ, va, a) y)
    (hρ : ∀ x ∈ links a L, SquareOK conf x (ρ, vb, b))
    (hπ : ∀ y ∈ links b K, SquareOK conf (π, chainEnd a L, vz) y)
    (hτ : ∀ x ∈ links a L, SquareOK conf x (τ, chainEnd b K, vw))
    (h₁ : conf va (chainEnd b K) = conf a (chainEnd b K))
    (h₂ : conf a (chainEnd b K) = conf a vw)
    (h₃ : conf (chainEnd a L) vb = conf (chainEnd a L) b)
    (h₄ : conf (chainEnd a L) b = conf vz b) :
    (chainSecond S T l conf va b K).hom ≫
        eqToHom (congrArg (pairWord S T · l) (h₁.trans h₂)) ≫
        (chainFirst S T l conf a L vw).hom =
      ((moveFirst σ σ S T l (conf va b) (conf a b)).hom ≫
          (moveSecond ρ ρ S T l (conf a b) (conf a vb)).hom) ≫
        ((chainFirst S T l conf a L vb).hom ≫
          eqToHom (congrArg (pairWord S T · l) (h₃.trans h₄)) ≫
          (chainSecond S T l conf vz b K).hom) ≫
        (moveFirst π π S T l (conf vz (chainEnd b K))
            (conf (chainEnd a L) (chainEnd b K))).hom ≫
          (moveSecond τ τ S T l (conf (chainEnd a L) (chainEnd b K))
            (conf (chainEnd a L) vw)).hom := by
  have g₁ := congrArg Iso.hom (grid S T l hS hT va [(σ, a)] b K fun x hx y hy => by
    simp only [links, List.mem_singleton] at hx
    subst hx
    exact hσ y hy)
  have g₂ := congrArg Iso.hom (grid S T l hS hT a L (chainEnd b K) [(τ, vw)] fun x hx y hy => by
    simp only [links, List.mem_singleton] at hy
    subst hy
    exact hτ x hx)
  have g₃ := congrArg Iso.hom (grid S T l hS hT a L vb [(ρ, b)] fun x hx y hy => by
    simp only [links, List.mem_singleton] at hy
    subst hy
    exact hρ x hx)
  have g₄ := congrArg Iso.hom (grid S T l hS hT (chainEnd a L) [(π, vz)] b K fun x hx y hy => by
    simp only [links, List.mem_singleton] at hx
    subst hx
    exact hπ y hy)
  have g := congrArg Iso.hom (grid S T l hS hT a L b K hLK)
  simp only [chainFirst, chainSecond, chainEnd, Iso.trans_hom, Iso.refl_hom,
    Category.comp_id] at g₁ g₂ g₃ g₄ g
  rw [moveFirst_of_eq S T l σ σ h₁] at g₁
  rw [moveSecond_of_eq S T l τ τ h₂] at g₂
  rw [moveSecond_of_eq S T l ρ ρ h₃] at g₃
  rw [moveFirst_of_eq S T l π π h₄] at g₄
  have e₂ : (chainFirst S T l conf a L b).hom =
      (moveSecond ρ ρ S T l (conf a b) (conf a vb)).hom ≫ (chainFirst S T l conf a L vb).hom ≫
        eqToHom (congrArg (pairWord S T · l) h₃) := by
    rw [← g₃, ← Category.assoc, ← Iso.trans_hom, moveSecond_trans]
    simp [moveSecond]
  have e₄ : (chainSecond S T l conf (chainEnd a L) b K).hom =
      eqToHom (congrArg (pairWord S T · l) h₄) ≫ (chainSecond S T l conf vz b K).hom ≫
        (moveFirst π π S T l (conf vz (chainEnd b K))
          (conf (chainEnd a L) (chainEnd b K))).hom := by
    rw [← Category.assoc, ← g₄, Category.assoc, ← Iso.trans_hom, moveFirst_trans]
    simp [moveFirst]
  calc _ = ((chainSecond S T l conf va b K).hom ≫
          eqToHom (congrArg (pairWord S T · l) h₁)) ≫
          eqToHom (congrArg (pairWord S T · l) h₂) ≫
          (chainFirst S T l conf a L vw).hom := by simp
    _ = (moveFirst σ σ S T l (conf va b) (conf a b)).hom ≫
          ((chainSecond S T l conf a b K).hom ≫
            (chainFirst S T l conf a L (chainEnd b K)).hom) ≫
          (moveSecond τ τ S T l (conf (chainEnd a L) (chainEnd b K))
            (conf (chainEnd a L) vw)).hom := by
        rw [g₁, g₂]
        simp only [Category.assoc]
    _ = _ := by
        rw [g, e₂, e₄]
        simp only [Category.assoc, eqToHom_trans_assoc]

end Chains

/-- The steps at an end where the first leaves the configuration unchanged. -/
theorem moves_of_eq_left {σ ρ : Bool} {p q r P : Slot} (hr : r = p) (hp : p = P)
    (hq : q = P.swap) :
    (moveFirst σ σ S T l p r).hom ≫ (moveSecond ρ ρ S T l r q).hom ≫ (swapPair S T q l).hom =
      eqToHom (congrArg (pairWord S T · l) hp) ≫ (moveSecond ρ ρ S T l P P.swap).hom ≫
        (swapPair S T P.swap l).hom ≫ eqToHom (congrArg (pairWord T S ·.swap l) hq.symm) := by
  subst hr hp hq
  simp [moveFirst]

/-- The steps at an end where the second leaves the configuration unchanged. -/
theorem moves_of_eq_right {σ ρ : Bool} {p q r P : Slot} (hr : r = q) (hp : p = P)
    (hq : q = P.swap) :
    (moveFirst σ σ S T l p r).hom ≫ (moveSecond ρ ρ S T l r q).hom ≫ (swapPair S T q l).hom =
      eqToHom (congrArg (pairWord S T · l) hp) ≫ (moveFirst σ σ S T l P P.swap).hom ≫
        (swapPair S T P.swap l).hom ≫ eqToHom (congrArg (pairWord T S ·.swap l) hq.symm) := by
  subst hr hp hq
  simp [moveSecond]

end CategoryTheory.BraidSlide
