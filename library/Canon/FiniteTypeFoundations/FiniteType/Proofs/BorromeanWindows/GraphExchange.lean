/-
Windows in disjoint slots and the exchange of two graphs.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Incidences
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Slots

/-!
# Exchange of two graphs

Windows in two slots side by side commute, so the composites with two juxtaposed differences
which fill the slots in the two orders are equal.

## Main definitions

* `FiniteTypeFoundations.SixStrands.openHom`, `closeHom`: the rows around the two slots.

## Main results

* `FiniteTypeFoundations.WordPresentation.swapGraphs`: the relation.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Matrix
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

namespace SixStrands

/-- The right legs beside the strands. -/
abbrev rest : RibbonCat :=
  ofList (List.replicate 6 false)

/-- The six strands with the slot on the left. -/
abbrev leftSlot : RibbonCat :=
  (𝟙_ RibbonCat ⊗ ThreeStrands.strands) ⊗ (ThreeStrands.strands ⊗ rest)

/-- The six strands with the slot on the right. -/
abbrev rightSlot : RibbonCat :=
  (ThreeStrands.strands ⊗ ThreeStrands.strands) ⊗ rest

/-- From the slot on the left to the slot on the right. -/
abbrev toRight : leftSlot ⟶ rightSlot :=
  (λ_ ThreeStrands.strands).hom ▷ (ThreeStrands.strands ⊗ rest) ≫
    (α_ ThreeStrands.strands ThreeStrands.strands rest).inv

/-- From the slot on the right to the slot on the left. -/
abbrev toLeft : rightSlot ⟶ leftSlot :=
  (α_ ThreeStrands.strands ThreeStrands.strands rest).hom ≫
    (λ_ ThreeStrands.strands).inv ▷ (ThreeStrands.strands ⊗ rest)

/-- The cups and shuffles below the strands. -/
def openHom : 𝟙_ RibbonCat ⟶ leftSlot :=
  ofWord (openingSlabs 6) (show IsPath [] (openingSlabs 6)
      (List.replicate 6 true ++ List.replicate 6 false) by repeat' first | rfl | constructor)

/-- The shuffles above the strands. -/
def closeHom : rightSlot ⟶ ofList (pairSigns 6) :=
  ofWord (closingSlabs 6) (show IsPath (List.replicate 6 true ++ List.replicate 6 false)
      (closingSlabs 6) (pairSigns 6) by repeat' first | rfl | constructor)

/-- The window in the slot on the left. -/
abbrev windowLeft : leftSlot ⟶ leftSlot :=
  (𝟙_ RibbonCat ◁ upHom (squareWindow ThreeStrands.left ThreeStrands.right)) ▷
    (ThreeStrands.strands ⊗ rest)

/-- The window in the slot on the right. -/
abbrev windowRight : rightSlot ⟶ rightSlot :=
  (ThreeStrands.strands ◁ upHom (squareWindow ThreeStrands.left ThreeStrands.right)) ▷ rest

/-- The four words which windows in slots side by side give are those of the other order. -/
theorem slots_comm {X : Type*} [AddCommGroup X] (P : (𝟙_ RibbonCat ⟶ ofList (pairSigns 6)) → X)
    (o : 𝟙_ RibbonCat ⟶ leftSlot) (c : rightSlot ⟶ ofList (pairSigns 6))
    (u : ThreeStrands.strands ⟶ ThreeStrands.strands) :
    P (o ≫ toRight ≫ c) -
        P (o ≫ (𝟙_ RibbonCat ◁ u) ▷ (ThreeStrands.strands ⊗ rest) ≫ toRight ≫ c) -
      (P (o ≫ toRight ≫ (ThreeStrands.strands ◁ u) ▷ rest ≫ c) -
        P (o ≫ (𝟙_ RibbonCat ◁ u) ▷ (ThreeStrands.strands ⊗ rest) ≫ toRight ≫
          (ThreeStrands.strands ◁ u) ▷ rest ≫ c)) =
    P ((o ≫ toRight) ≫ toLeft ≫ toRight ≫ c) -
        P ((o ≫ toRight) ≫ (ThreeStrands.strands ◁ u) ▷ rest ≫ toLeft ≫ toRight ≫ c) -
      (P ((o ≫ toRight) ≫ toLeft ≫ (𝟙_ RibbonCat ◁ u) ▷ (ThreeStrands.strands ⊗ rest) ≫
          toRight ≫ c) -
        P ((o ≫ toRight) ≫ (ThreeStrands.strands ◁ u) ▷ rest ≫ toLeft ≫
          (𝟙_ RibbonCat ◁ u) ▷ (ThreeStrands.strands ⊗ rest) ≫ toRight ≫ c)) := by
  have hc : (𝟙_ RibbonCat ◁ u) ▷ (ThreeStrands.strands ⊗ rest) ≫ toRight ≫
      (ThreeStrands.strands ◁ u) ▷ rest = toRight ≫ (ThreeStrands.strands ◁ u) ▷ rest ≫ toLeft ≫
        (𝟙_ RibbonCat ◁ u) ▷ (ThreeStrands.strands ⊗ rest) ≫ toRight := by
    simp only [toLeft, toRight]
    calc _ = 𝟙 _ ⊗≫ (u ▷ ThreeStrands.strands ≫ ThreeStrands.strands ◁ u) ▷ rest ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (ThreeStrands.strands ◁ u ≫ u ▷ ThreeStrands.strands) ▷ rest ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by monoidal
  have hback : toRight ≫ toLeft = 𝟙 leftSlot := by simp [toRight, toLeft]
  have hforth : toLeft ≫ toRight = 𝟙 rightSlot := by simp [toRight, toLeft]
  simp only [Category.assoc, reassoc_of% hback, reassoc_of% hforth, reassoc_of% hc]
  abel

/-- Three arcs hooking the slot on the left, between the cups and the other slot. -/
abbrev hookedLeft : ofList (pairSigns 3) ⟶ rightSlot :=
  (ρ_ _).inv ≫ hookedSlot (hooks (pt true) (pt true) (pt true)) openHom toRight

/-- Three arcs hooking the slot on the right, between the cups and the other slot. -/
abbrev hookedRight : ofList (pairSigns 3) ⟶ leftSlot :=
  (ρ_ _).inv ≫ hookedSlot (hooks (pt true) (pt true) (pt true)) (openHom ≫ toRight) toLeft

/-- The word of the six arcs with the slot on the left hooked from below. -/
def leftSlabs (w : List (ℕ × Bool)) : List (Slab RibbonCat.sig) :=
  (openingSlabs 6).map (Slab.addLeft (pairSigns 3)) ++
    hookSlabs [] (List.replicate 3 true ++ List.replicate 6 false) ++
    upwardCrossings 6 [] (List.replicate 6 false) w ++ closingSlabs 6

/-- The word of the six arcs with the slot on the right hooked from below. -/
def rightSlabs (w : List (ℕ × Bool)) : List (Slab RibbonCat.sig) :=
  (openingSlabs 6).map (Slab.addLeft (pairSigns 3)) ++
    RibbonCat.braidSlabs [] (pairSigns 3) (List.replicate 3 true)
      (List.replicate 3 true ++ List.replicate 6 false) ++
    hookSlabs (List.replicate 3 true) (List.replicate 6 false) ++
    upwardCrossings 6 [] (List.replicate 6 false) w ++ closingSlabs 6

/-- The word with both slots hooked, the upper one on the right. -/
def leftRightSlabs : List (Slab RibbonCat.sig) :=
  (openingSlabs 6).map (Slab.addLeft (pairSigns (3 + 3))) ++
    (hookSlabs [] (List.replicate 3 true ++ List.replicate 6 false)).map
      (Slab.addLeft (pairSigns 3)) ++
    RibbonCat.braidSlabs [] (pairSigns 3) (List.replicate 3 true)
      (List.replicate 3 true ++ List.replicate 6 false) ++
    hookSlabs (List.replicate 3 true) (List.replicate 6 false) ++ closingSlabs 6

/-- The word with both slots hooked, the upper one on the left. -/
def rightLeftSlabs : List (Slab RibbonCat.sig) :=
  (openingSlabs 6).map (Slab.addLeft (pairSigns (3 + 3))) ++
    (RibbonCat.braidSlabs [] (pairSigns 3) (List.replicate 3 true)
        (List.replicate 3 true ++ List.replicate 6 false) ++
      hookSlabs (List.replicate 3 true) (List.replicate 6 false)).map
      (Slab.addLeft (pairSigns 3)) ++
    hookSlabs [] (List.replicate 3 true ++ List.replicate 6 false) ++ closingSlabs 6

end SixStrands

open SixStrands

variable {Pres : ∀ {n m : ℕ}, (ofList (pairSigns m) ⟶ ofList (pairSigns n)) →
  LagrangianClass n m → Prop}

variable (hW : WordPresentation Pres) {E B : LagrangianClass 3 0} (hE : Pres capsWord E)
  (hB : Pres windowWord B) (hL : LinkingCalculus)
  (hunit : ∀ {g f : ℕ} (c : LagrangianClass g f), LagrangianClass.tensor c (idClass 0) = c)
  (hfac : FiltrationFactors E B)
  (hbr : ∀ {g f k : ℕ} (M₀ : LagrangianClass g f) (R : LagrangianClass g (f + 3 * k)),
    pairBracket E B M₀ R ∈ yFiltration M₀ k)

include hW hE hB

/-- The four words which two windows in the two slots give. -/
theorem WordPresentation.compL_two_slots {x x' : LagrangianClass 6 (3 + 3)}
    {y₀ y₁ z₀ z₁ : LagrangianClass 6 3}
    (hx : Pres (hookedWordTwo hookedLeft closeHom) x)
    (hx' : Pres (hookedWordTwo hookedRight (toRight ≫ closeHom)) x')
    (hy₀ : Pres (hookedWord openHom (toRight ≫ closeHom)) y₀)
    (hy₁ : Pres (hookedWord openHom (toRight ≫ windowRight ≫ closeHom)) y₁)
    (hz₀ : Pres (hookedWord (openHom ≫ toRight) (toLeft ≫ toRight ≫ closeHom)) z₀)
    (hz₁ : Pres (hookedWord (openHom ≫ toRight) (toLeft ≫ windowLeft ≫ toRight ≫ closeHom))
      z₁) :
    compL (classVec x) (tensorL (pairVec E B) (pairVec E B)) =
      compL (classVec x') (tensorL (pairVec E B) (pairVec E B)) := by
  have ey : ∀ g : rightSlot ⟶ ofList (pairSigns 6),
      hookedLeft ≫ g = hookedWord openHom (toRight ≫ g) := fun g => by
    simp only [hookedLeft, hookedWord, Category.assoc, hookedSlot_comp]
  have ez : ∀ g : leftSlot ⟶ ofList (pairSigns 6),
      hookedRight ≫ g = hookedWord (openHom ≫ toRight) (toLeft ≫ g) := fun g => by
    simp only [hookedRight, hookedWord, Category.assoc, hookedSlot_comp]
  rw [← ey] at hy₀ hy₁
  rw [← ez] at hz₀ hz₁
  have h₁ := hy₁; have k₁ := hz₁
  simp only [windowRight, windowLeft, ThreeStrands.upHom_squareWindow] at h₁ k₁
  rw [hW.compL_hooked_two hE hB hx hy₀ h₁, hW.compL_hooked_two hE hB hx' hz₀ k₁]
  rw [ey] at hy₀ h₁
  rw [ez] at hz₀ k₁
  rw [LinearMap.map_sub₂, LinearMap.map_sub₂, hW.compL_hooked hE hB hy₀,
    hW.compL_hooked hE hB h₁, hW.compL_hooked hE hB hz₀, hW.compL_hooked hE hB k₁]
  exact slots_comm (fun φ => presVec Pres φ) openHom closeHom ThreeStrands.window

include hL hunit hfac hbr

/-- **Two graphs may be exchanged.** -/
theorem WordPresentation.swapGraphs (M₀ : LagrangianClass 6 0)
    (R R' : LagrangianClass 6 (0 + 3 * 2))
    (hR : R.HasIncidences [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5)] [])
    (hR' : R'.HasIncidences [(0, 3), (1, 4), (2, 5), (3, 0), (4, 1), (5, 2)] []) :
    pairBracket E B M₀ R - pairBracket E B M₀ R' ∈ yFiltration M₀ 3 := by
  obtain ⟨x', hx', hxl'⟩ := hW.exists_incidences (m := 0 + 3 * 2) rightLeftSlabs
    (φ := hookedWordTwo hookedRight (toRight ≫ closeHom))
    (h := by repeat' first | rfl | constructor)
    (l := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5)]) (q := [])
    (new := (List.finRange 6).map Sum.inl)
    (by rw [hookedRight, hookedWordTwo, hookedSlot, hooks_pt]; rfl)
    (by decide +kernel)
  obtain ⟨x, hx, hxl⟩ := hW.exists_incidences (m := 0 + 3 * 2) leftRightSlabs
    (φ := hookedWordTwo hookedLeft closeHom)
    (h := by repeat' first | rfl | constructor)
    (l := [(0, 3), (1, 4), (2, 5), (3, 0), (4, 1), (5, 2)]) (q := [])
    (new := (List.finRange 6).map Sum.inl)
    (by rw [hookedLeft, hookedWordTwo, hookedSlot, hooks_pt]; rfl)
    (by decide +kernel)
  obtain ⟨y₀, hy₀, -⟩ := hW.exists_incidences (m := 3) (leftSlabs [])
    (φ := hookedWord openHom (toRight ≫ closeHom))
    (h := by repeat' first | rfl | constructor)
    (l := [(0, 0), (1, 1), (2, 2)]) (q := []) (new := (List.finRange 6).map Sum.inl)
    (by rw [hookedWord, hookedSlot, hooks_pt]; rfl) (by decide +kernel)
  obtain ⟨y₁, hy₁, -⟩ := hW.exists_incidences (m := 3) (leftSlabs (windowCrossings 3))
    (φ := hookedWord openHom (toRight ≫ windowRight ≫ closeHom))
    (h := by repeat' first | rfl | constructor)
    (l := [(0, 0), (1, 1), (2, 2)]) (q := []) (new := (List.finRange 6).map Sum.inl)
    (by rw [hookedWord, hookedSlot, hooks_pt]; rfl) (by decide +kernel)
  obtain ⟨z₀, hz₀, -⟩ := hW.exists_incidences (m := 3) (rightSlabs [])
    (φ := hookedWord (openHom ≫ toRight) (toLeft ≫ toRight ≫ closeHom))
    (h := by repeat' first | rfl | constructor)
    (l := [(3, 0), (4, 1), (5, 2)]) (q := []) (new := (List.finRange 6).map Sum.inl)
    (by rw [hookedWord, hookedSlot, hooks_pt]; rfl) (by decide +kernel)
  obtain ⟨z₁, hz₁, -⟩ := hW.exists_incidences (m := 3) (rightSlabs (windowCrossings 0))
    (φ := hookedWord (openHom ≫ toRight) (toLeft ≫ windowLeft ≫ toRight ≫ closeHom))
    (h := by repeat' first | rfl | constructor)
    (l := [(3, 0), (4, 1), (5, 2)]) (q := []) (new := (List.finRange 6).map Sum.inl)
    (by rw [hookedWord, hookedSlot, hooks_pt]; rfl) (by decide +kernel)
  have h := hW.compL_two_slots hE hB hx hx' hy₀ hy₁ hz₀ hz₁
  have hpp : pairPower E B 0 2 = tensorL (pairVec E B) (pairVec E B) :=
    congrArg (fun v => tensorL v (pairVec E B)) (hW.pairPower_one hE hB)
  have hm := hL.pairBracket_relation hunit hfac hbr (R := ![R, R']) (x := ![x', x])
    (l := ![[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5)],
      [(0, 3), (1, 4), (2, 5), (3, 0), (4, 1), (5, 2)]]) (q := fun _ => [])
    (![1, -1] : Fin 2 → ℚ)
    (Fin.forall_fin_two.2 ⟨hR, hR'⟩) (Fin.forall_fin_two.2 ⟨hxl', hxl⟩)
    (by simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, one_smul, neg_smul, hpp]
        exact (add_neg_eq_zero).2 h.symm) M₀
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using hm

end FiniteTypeFoundations

end
