/-
Additivity of brackets with the Borromean pair in a leaf.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.BandHooks
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Slots

/-!
# Additivity in a leaf

A window with a band of two strands is the product of a conjugate of the window of the second
strand and a conjugate of the window of the first.  So the composite with the difference of the
pair which hooks the band is the sum of the two which hook its strands.

## Main definitions

* `FiniteTypeFoundations.FourStrands.openHom`, `closeHom`: the rows around the slots.

## Main results

* `FiniteTypeFoundations.WordPresentation.addLeaf`: the relation.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Matrix
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

namespace FourStrands

/-- The right legs beside the strands. -/
abbrev rest : RibbonCat :=
  ofList (List.replicate 4 false)

/-- A band of two strands and two strands. -/
abbrev banded : RibbonCat :=
  (pt true ⊗ pt true) ⊗ (pt true ⊗ pt true)

/-- The cups and shuffles below the strands. -/
def openHom : 𝟙_ RibbonCat ⟶ strands ⊗ rest :=
  ofWord (openingSlabs 4) (show IsPath [] (openingSlabs 4)
      (List.replicate 4 true ++ List.replicate 4 false) by repeat' first | rfl | constructor)

/-- The shuffles above the strands. -/
def closeHom : strands ⊗ rest ⟶ ofList (pairSigns 4) :=
  ofWord (closingSlabs 4) (show IsPath (List.replicate 4 true ++ List.replicate 4 false)
      (closingSlabs 4) (pairSigns 4) by repeat' first | rfl | constructor)

/-- The cups and shuffles below a band and two strands. -/
def openBand : 𝟙_ RibbonCat ⟶ (𝟙_ RibbonCat ⊗ banded) ⊗ rest :=
  ofWord (openingSlabs 4) (show IsPath [] (openingSlabs 4)
      (List.replicate 4 true ++ List.replicate 4 false) by repeat' first | rfl | constructor)

/-- The shuffles above a band and two strands. -/
def closeBand : (𝟙_ RibbonCat ⊗ banded) ⊗ rest ⟶ ofList (pairSigns 4) :=
  ofWord (closingSlabs 4) (show IsPath (List.replicate 4 true ++ List.replicate 4 false)
      (closingSlabs 4) (pairSigns 4) by repeat' first | rfl | constructor)

/-- The commutator of the clasps of a band with a strand and of two strands. -/
abbrev bandWindow : (Aut strands)ᵐᵒᵖ :=
  middle * (left * left) * middle * (right * right) * (middle * (left * left) * middle)⁻¹ *
    (right * right)⁻¹

theorem upHom_squareWindow :
    upHom (squareWindow middle right) = pt true ◁ ThreeStrands.window := by
  simp only [ThreeStrands.window, borromean, clasp, Pivotal.monodromy, Bool.not_true,
    braiding_pt_pt]
  rfl

theorem openBand_window :
    openBand ≫ (𝟙_ RibbonCat ◁ borromean true true (pt true ⊗ pt true) (pt true) (pt true)) ▷
        rest ≫ closeBand = openHom ≫ upHom bandWindow ▷ rest ≫ closeHom := by
  simp only [borromean, clasp, Pivotal.monodromy, Bool.not_true, braiding_pt_pt,
    BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    braiding_inv_pt_tensor, braiding_inv_band]
  rfl

/-- An element below the window. -/
abbrev lower (p : (Aut strands)ᵐᵒᵖ) : 𝟙_ RibbonCat ⟶ strands ⊗ rest :=
  openHom ≫ upHom p ▷ rest

/-- An element above the window. -/
abbrev upper (q : (Aut strands)ᵐᵒᵖ) : strands ⊗ rest ⟶ ofList (pairSigns 4) :=
  upHom q ▷ rest ≫ closeHom

/-- The hooked word around given crossings. -/
def fourSlabs (p q : List (ℕ × Bool)) : List (Slab RibbonCat.sig) :=
  (openingSlabs 4 ++ upwardCrossings 4 [] (List.replicate 4 false) p).map
      (Slab.addLeft (pairSigns 3)) ++
    RibbonCat.braidSlabs [] (pairSigns 3) [true]
      (List.replicate 3 true ++ List.replicate 4 false) ++
    hookSlabs [true] (List.replicate 4 false) ++
    upwardCrossings 4 [] (List.replicate 4 false) q ++ closingSlabs 4

/-- The word with a hooked band. -/
def bandedSlabs : List (Slab RibbonCat.sig) :=
  (openingSlabs 4).map (Slab.addLeft (pairSigns 3)) ++
    bandHookSlabs [] (List.replicate 4 false) ++ closingSlabs 4

end FourStrands

open FourStrands

variable {Pres : ∀ {n m : ℕ}, (ofList (pairSigns m) ⟶ ofList (pairSigns n)) →
  LagrangianClass n m → Prop}

variable (hW : WordPresentation Pres) {E B : LagrangianClass 3 0} (hE : Pres capsWord E)
  (hB : Pres windowWord B) (hL : LinkingCalculus)
  (hunit : ∀ {g f : ℕ} (c : LagrangianClass g f), LagrangianClass.tensor c (idClass 0) = c)
  (hfac : FiltrationFactors E B)
  (hbr : ∀ {g f k : ℕ} (M₀ : LagrangianClass g f) (R : LagrangianClass g (f + 3 * k)),
    pairBracket E B M₀ R ∈ yFiltration M₀ k)

include hW hE hB

/-- A window between two elements on four strands, as a difference of presented classes. -/
theorem WordPresentation.compL_four {p q : (Aut FourStrands.strands)ᵐᵒᵖ}
    {x : LagrangianClass 4 3}
    (hx : Pres (hookedWord (L := pt true) (FourStrands.lower p) (FourStrands.upper q)) x) :
    compL (classVec x) (pairVec E B) =
      presVec Pres (FourStrands.openHom ≫ upHom (p * q) ▷ rest ≫ FourStrands.closeHom) -
        presVec Pres (FourStrands.openHom ≫
          upHom (p * squareWindow middle FourStrands.right * q) ▷ rest ≫
            FourStrands.closeHom) := by
  refine (hW.compL_hooked hE hB hx).trans ?_
  simp only [upHom_mul, FourStrands.upHom_squareWindow, comp_whiskerRight, Category.assoc]
  exact congrArg₂ (fun u v => u - v) (congrArg (presVec Pres) (Category.assoc _ _ _))
    (congrArg (presVec Pres) (Category.assoc _ _ _))

/-- The composite which hooks a band, as a difference of presented classes. -/
theorem WordPresentation.compL_band {x : LagrangianClass 4 3}
    (hx : Pres (hookedWord openBand closeBand) x) :
    compL (classVec x) (pairVec E B) =
      presVec Pres (FourStrands.openHom ≫ upHom (1 : (Aut FourStrands.strands)ᵐᵒᵖ) ▷ rest ≫
          FourStrands.closeHom) -
        presVec Pres (FourStrands.openHom ≫ upHom bandWindow ▷ rest ≫ FourStrands.closeHom) := by
  refine (hW.compL_hooked hE hB hx).trans ?_
  exact congrArg₂ (fun u v => u - v) (congrArg (presVec Pres) rfl)
    (congrArg (presVec Pres) openBand_window)

include hL hunit hfac hbr

/-- **Additivity in a leaf.** -/
theorem WordPresentation.addLeaf (M₀ : LagrangianClass 4 0)
    (R R₁ R₂ : LagrangianClass 4 (0 + 3 * 1))
    (hR : R.HasIncidences [(0, 0), (1, 0), (2, 1), (3, 2)] [])
    (hR₁ : R₁.HasIncidences [(0, 0), (2, 1), (3, 2)] [])
    (hR₂ : R₂.HasIncidences [(1, 0), (2, 1), (3, 2)] []) :
    pairBracket E B M₀ R - (pairBracket E B M₀ R₁ + pairBracket E B M₀ R₂) ∈
      yFiltration M₀ 2 := by
  let P : (Aut FourStrands.strands)ᵐᵒᵖ :=
    middle * (FourStrands.left * FourStrands.left) * middle⁻¹
  let W : (Aut FourStrands.strands)ᵐᵒᵖ := squareWindow middle FourStrands.right
  obtain ⟨x, hx, hxl⟩ := hW.exists_incidences (m := 0 + 3 * 1) bandedSlabs
    (φ := hookedWord openBand closeBand) (h := by repeat' first | rfl | constructor)
    (l := [(0, 0), (1, 0), (2, 1), (3, 2)]) (q := []) (new := (List.finRange 4).map Sum.inl)
    (by rw [hookedWord, hookedSlot, hooks_band]; rfl) (by decide +kernel)
  obtain ⟨y, hy, hyl⟩ := hW.exists_incidences (m := 0 + 3 * 1)
    (fourSlabs [(1, true), (0, true), (0, true), (1, false)]
      ([(1, true), (0, false), (0, false), (1, false), (0, false)] ++ windowCrossings 1 ++
        [(0, true)]))
    (φ := hookedWord (L := pt true) (FourStrands.lower P)
      (FourStrands.upper (P⁻¹ * (FourStrands.left⁻¹ * W * FourStrands.left))))
    (h := by repeat' first | rfl | constructor)
    (l := [(1, 0), (2, 1), (3, 2)]) (q := []) (new := (List.finRange 4).map Sum.inl)
    (by rw [hookedWord, hookedSlot, hooks_pt]; rfl) (by decide +kernel)
  obtain ⟨z, hz, hzl⟩ := hW.exists_incidences (m := 0 + 3 * 1)
    (fourSlabs [(0, false)] [(0, true)])
    (φ := hookedWord (L := pt true) (FourStrands.lower FourStrands.left⁻¹)
      (FourStrands.upper FourStrands.left))
    (h := by repeat' first | rfl | constructor)
    (l := [(0, 0), (2, 1), (3, 2)]) (q := []) (new := (List.finRange 4).map Sum.inl)
    (by rw [hookedWord, hookedSlot, hooks_pt]; rfl) (by decide +kernel)
  have ex := hW.compL_band hE hB hx
  have ey := hW.compL_four hE hB hy
  have ez := hW.compL_four hE hB hz
  have hid : bandWindow = P * W * (P⁻¹ * (FourStrands.left⁻¹ * W * FourStrands.left)) := by
    rw [← mul_assoc]
    exact squareWindow_band FourStrands.braid_left FourStrands.commute
  rw [mul_inv_cancel_left, ← hid] at ey
  rw [inv_mul_cancel] at ez
  have h : compL (classVec x) (pairVec E B) - compL (classVec z) (pairVec E B) -
      compL (classVec y) (pairVec E B) = 0 := by
    rw [ex, ey, ez]; abel
  have hm := hL.pairBracket_relation hunit hfac hbr (R := ![R, R₁, R₂]) (x := ![x, z, y])
    (l := ![[(0, 0), (1, 0), (2, 1), (3, 2)], [(0, 0), (2, 1), (3, 2)],
      [(1, 0), (2, 1), (3, 2)]]) (q := fun _ => [])
    (![1, -1, -1] : Fin 3 → ℚ)
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (by simp only [Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val, one_smul, neg_smul,
          hW.pairPower_one hE hB, ← sub_eq_add_neg]
        exact h) M₀
  simpa [Fin.sum_univ_three, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hm

end FiniteTypeFoundations

end
