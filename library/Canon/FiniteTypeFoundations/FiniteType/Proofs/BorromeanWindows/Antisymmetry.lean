/-
Antisymmetry of brackets with the Borromean pair in the leaves.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Slots
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Incidences

/-!
# Antisymmetry in the leaves

Three strands between three cups and three caps: a Borromean window on them and the window
conjugated by a crossing have product one, by the braid relation.  Each inserts a composite with
the difference of the pair, so two brackets whose leaves differ by an exchange cancel.

## Main definitions

* `FiniteTypeFoundations.threeSlabs`: the hooked word around given crossings.

## Main results

* `FiniteTypeFoundations.WordPresentation.swapLeaves`: the relation.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Matrix
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

namespace ThreeStrands

/-- The right legs beside the strands. -/
abbrev rest : RibbonCat :=
  ofList [false, false, false]

/-- The cups and shuffles below the strands. -/
def openHom : 𝟙_ RibbonCat ⟶ (𝟙_ RibbonCat ⊗ strands) ⊗ rest :=
  ofWord (openingSlabs 3)
    (show IsPath [] (openingSlabs 3) [true, true, true, false, false, false] by
    repeat' first | rfl | constructor)

/-- The shuffles above the strands. -/
def closeHom : (𝟙_ RibbonCat ⊗ strands) ⊗ rest ⟶ ofList (pairSigns 3) :=
  ofWord (closingSlabs 3)
    (show IsPath [true, true, true, false, false, false] (closingSlabs 3) (pairSigns 3) by
    repeat' first | rfl | constructor)

/-- An element below the window. -/
abbrev lower (p : (Aut strands)ᵐᵒᵖ) : 𝟙_ RibbonCat ⟶ (𝟙_ RibbonCat ⊗ strands) ⊗ rest :=
  openHom ≫ (𝟙_ RibbonCat ◁ upHom p) ▷ rest

/-- An element above the window. -/
abbrev upper (q : (Aut strands)ᵐᵒᵖ) : (𝟙_ RibbonCat ⊗ strands) ⊗ rest ⟶ ofList (pairSigns 3) :=
  (𝟙_ RibbonCat ◁ upHom q) ▷ rest ≫ closeHom

end ThreeStrands

open ThreeStrands

variable {Pres : ∀ {n m : ℕ}, (ofList (pairSigns m) ⟶ ofList (pairSigns n)) →
  LagrangianClass n m → Prop}

/-- A window between two elements, as a difference of presented classes. -/
theorem WordPresentation.compL_three (hW : WordPresentation Pres) {E B : LagrangianClass 3 0}
    (hE : Pres capsWord E) (hB : Pres windowWord B) {p q : (Aut ThreeStrands.strands)ᵐᵒᵖ}
    {x : LagrangianClass 3 3} (hx : Pres (hookedWord (lower p) (upper q)) x) :
    compL (classVec x) (pairVec E B) =
      presVec Pres (openHom ≫ (𝟙_ RibbonCat ◁ upHom (p * q)) ▷ rest ≫ closeHom) -
        presVec Pres (openHom ≫
          (𝟙_ RibbonCat ◁ upHom (p * squareWindow left right * q)) ▷ rest ≫ closeHom) := by
  refine (hW.compL_hooked hE hB hx).trans ?_
  simp only [upHom_mul, upHom_squareWindow, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  congr 2
  · exact (Category.assoc _ _ _).trans (congrArg (openHom ≫ ·) (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans (congrArg (openHom ≫ ·)
      (((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans rfl))))

/-- Two conjugates of the window with product one give composites which cancel. -/
theorem WordPresentation.compL_three_add (hW : WordPresentation Pres) {E B : LagrangianClass 3 0}
    (hE : Pres capsWord E) (hB : Pres windowWord B)
    {p p' q q' : (Aut ThreeStrands.strands)ᵐᵒᵖ} (hp : p * q = 1) (hp' : p' * q' = 1)
    (h : p * squareWindow left right * q * (p' * squareWindow left right * q') = 1)
    {x y : LagrangianClass 3 3}
    (hx : Pres (hookedWord (lower p) (upper (q * (p' * squareWindow left right * q')))) x)
    (hy : Pres (hookedWord (lower p') (upper q')) y) :
    compL (classVec x) (pairVec E B) + compL (classVec y) (pairVec E B) = 0 := by
  have e1 := hW.compL_three hE hB hx
  rw [← mul_assoc p q, hp, one_mul, ← mul_assoc (p * squareWindow left right) q, h] at e1
  rw [e1, hW.compL_three hE hB hy, hp']
  abel

/-- The hooked word around given crossings. -/
def threeSlabs (p q : List (ℕ × Bool)) : List (Slab RibbonCat.sig) :=
  (openingSlabs 3 ++ upwardCrossings 3 [] [false, false, false] p).map
      (Slab.addLeft (pairSigns 3)) ++
    hookSlabs [] [false, false, false] ++ upwardCrossings 3 [] [false, false, false] q ++
    closingSlabs 3

/-- The class of a hooked word with given crossings, with its incidences. -/
theorem WordPresentation.exists_three (hW : WordPresentation Pres)
    {p q : (Aut ThreeStrands.strands)ᵐᵒᵖ} (u w : List (ℕ × Bool)) {l : List (ℕ × ℕ)}
    {h : IsPath (pairSigns 3) (threeSlabs u w) (pairSigns 3)}
    (e : hookedWord (lower p) (upper q) = ofWord (threeSlabs u w) h)
    (hr : ReadsIncidences (threeSlabs u w) 3 (0 + 3 * 1)
      [Sum.inl 0, Sum.inl 1, Sum.inl 2] l []) :
    ∃ x : LagrangianClass 3 (0 + 3 * 1), Pres (hookedWord (lower p) (upper q)) x ∧
      x.HasIncidences l [] :=
  hW.exists_incidences (m := 0 + 3 * 1) (threeSlabs u w) (h := h) e hr

variable (hW : WordPresentation Pres) {E B : LagrangianClass 3 0} (hE : Pres capsWord E)
  (hB : Pres windowWord B) (hL : LinkingCalculus)
  (hunit : ∀ {g f : ℕ} (c : LagrangianClass g f), LagrangianClass.tensor c (idClass 0) = c)
  (hfac : FiltrationFactors E B)
  (hbr : ∀ {g f k : ℕ} (M₀ : LagrangianClass g f) (R : LagrangianClass g (f + 3 * k)),
    pairBracket E B M₀ R ∈ yFiltration M₀ k)

include hW hE hB hL hunit hfac hbr

/-- **Antisymmetry in the leaves.** -/
theorem WordPresentation.swapLeaves (M₀ : LagrangianClass 3 0)
    (R R' R'' : LagrangianClass 3 (0 + 3 * 1)) (hR : R.HasIncidences [(0, 0), (1, 1), (2, 2)] [])
    (hR' : R'.HasIncidences [(0, 1), (1, 0), (2, 2)] [])
    (hR'' : R''.HasIncidences [(0, 0), (1, 2), (2, 1)] []) :
    pairBracket E B M₀ R' + pairBracket E B M₀ R ∈ yFiltration M₀ 2 ∧
      pairBracket E B M₀ R'' + pairBracket E B M₀ R ∈ yFiltration M₀ 2 := by
  constructor
  · let X : (Aut ThreeStrands.strands)ᵐᵒᵖ := left⁻¹ * (right * right) * left
    obtain ⟨x, hx, hxl⟩ := hW.exists_three (p := left⁻¹)
      (q := left * (X * squareWindow left right * X⁻¹)) (l := [(0, 1), (1, 0), (2, 2)])
      [(0, false)]
      ([(0, true), (0, false), (1, true), (1, true), (0, true)] ++ windowCrossings 0 ++
        [(0, false), (1, false), (1, false), (0, true)])
      (h := by repeat' first | rfl | constructor)
      (by rw [hookedWord, hookedSlot, hooks_pt]; rfl) (by decide +kernel)
    obtain ⟨y, hy, hyl⟩ := hW.exists_three (p := X) (q := X⁻¹) (l := [(0, 0), (1, 1), (2, 2)])
      [(0, false), (1, true), (1, true), (0, true)]
      [(0, false), (1, false), (1, false), (0, true)]
      (h := by repeat' first | rfl | constructor)
      (by rw [hookedWord, hookedSlot, hooks_pt]; rfl) (by decide +kernel)
    have h := hW.compL_three_add hE hB (inv_mul_cancel left) (mul_inv_cancel X)
      (squareWindow_antisymm_left braid) hx hy
    have hm := hL.pairBracket_relation hunit hfac hbr (R := ![R', R]) (x := ![x, y])
      (l := ![[(0, 1), (1, 0), (2, 2)], [(0, 0), (1, 1), (2, 2)]]) (q := fun _ => [])
      (fun _ => (1 : ℚ))
      (Fin.forall_fin_two.2 ⟨hR', hR⟩) (Fin.forall_fin_two.2 ⟨hxl, hyl⟩)
      (by simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, one_smul,
        hW.pairPower_one hE hB]; exact h) M₀
    simpa [Fin.sum_univ_two] using hm
  · let Z : (Aut ThreeStrands.strands)ᵐᵒᵖ := left * (right * right) * left⁻¹
    obtain ⟨x, hx, hxl⟩ := hW.exists_three (p := Z)
      (q := Z⁻¹ * (right⁻¹ * squareWindow left right * right)) (l := [(0, 0), (1, 1), (2, 2)])
      [(0, true), (1, true), (1, true), (0, false)]
      ([(0, true), (1, false), (1, false), (0, false), (1, false)] ++ windowCrossings 0 ++
        [(1, true)])
      (h := by repeat' first | rfl | constructor)
      (by rw [hookedWord, hookedSlot, hooks_pt]; rfl) (by decide +kernel)
    obtain ⟨y, hy, hyl⟩ := hW.exists_three (p := right⁻¹) (q := right)
      (l := [(0, 0), (1, 2), (2, 1)]) [(1, false)] [(1, true)]
      (h := by repeat' first | rfl | constructor)
      (by rw [hookedWord, hookedSlot, hooks_pt]; rfl) (by decide +kernel)
    have h := hW.compL_three_add hE hB (mul_inv_cancel Z) (inv_mul_cancel right)
      (squareWindow_antisymm_right braid) hx hy
    have hm := hL.pairBracket_relation hunit hfac hbr (R := ![R'', R]) (x := ![y, x])
      (l := ![[(0, 0), (1, 2), (2, 1)], [(0, 0), (1, 1), (2, 2)]]) (q := fun _ => [])
      (fun _ => (1 : ℚ))
      (Fin.forall_fin_two.2 ⟨hR'', hR⟩) (Fin.forall_fin_two.2 ⟨hyl, hxl⟩)
      (by simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, one_smul,
        hW.pairPower_one hE hB]; exact (add_comm _ _).trans h) M₀
    simpa [Fin.sum_univ_two] using hm

end FiniteTypeFoundations

end
