/-
The calculus of the Borromean pair.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Antisymmetry
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.GraphExchange
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Ihx
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PairTransfer

/-!
# The calculus of the Borromean pair

Let words present classes, three arcs the first class of a pair and three arcs with a Borromean
window the second.  If surgeries along Y-graphs factor through some pair whose difference lies in
the first step of the filtration by differences of this one, the four relations hold for this
pair, so it has the whole calculus.

## Main results

* `FiniteTypeFoundations.WordPresentation.pairRelations`: the four relations.
* `FiniteTypeFoundations.WordPresentation.pairCalculus`: the calculus.
-/

noncomputable section

namespace FiniteTypeFoundations

open TangleB TangleB.RibbonCat

variable {Pres : ∀ {n m : ℕ}, (ofList (pairSigns m) ⟶ ofList (pairSigns n)) →
  LagrangianClass n m → Prop}

variable (hW : WordPresentation Pres) {E B : LagrangianClass 3 0} (hE : Pres capsWord E)
  (hB : Pres windowWord B) (hL : LinkingCalculus)
  (hunit : ∀ {g f : ℕ} (c : LagrangianClass g f), LagrangianClass.tensor c (idClass 0) = c)

include hW hE hB hL hunit

/-- **The four relations for the Borromean pair.** -/
theorem WordPresentation.pairRelations (hfac : FiltrationFactors E B)
    (hbr : ∀ {g f k : ℕ} (M₀ : LagrangianClass g f) (R : LagrangianClass g (f + 3 * k)),
      pairBracket E B M₀ R ∈ yFiltration M₀ k) : PairRelations E B :=
  have hlaws : LeafLaws E B :=
    { addLeaf := fun M₀ R R₁ R₂ h h₁ h₂ _ =>
        hW.addLeaf hE hB hL hunit hfac hbr M₀ R R₁ R₂ h h₁ h₂
      swapLeaves := fun M₀ R R' R'' h h' h'' _ =>
        hW.swapLeaves hE hB hL hunit hfac hbr M₀ R R' R'' h h' h''
      swapGraphs := fun M₀ R R' h h' _ => hW.swapGraphs hE hB hL hunit hfac hbr M₀ R R' h h' }
  have hP : LeafCalculus E B :=
    { hlaws with
      linking := hL
      tensor_idClass_zero := hunit
      factors := hfac
      bracket_mem := fun M₀ R _ => hbr M₀ R }
  { hlaws with ihx := fun M₀ R R₁ R₂ h h₁ h₂ _ => hW.ihx hE hB hP M₀ R R₁ R₂ h h₁ h₂ }

/-- **The calculus of the Borromean pair.** -/
theorem WordPresentation.pairCalculus {E₀ Y₀ : LagrangianClass 3 0}
    (hfac : SurgeriesFactor E₀ Y₀)
    (hbr : ∀ {g f k : ℕ} (M₀ : LagrangianClass g f) (R : LagrangianClass g (f + 3 * k)),
      pairBracket E₀ Y₀ M₀ R ∈ yFiltration M₀ k)
    (hY : pairVec E₀ Y₀ ∈ pairFiltration E B 3 0 1) : PairCalculus E B :=
  (hW.pairRelations hE hB hL hunit (hfac.filtrationFactors_of_mem hL hunit hY)
    (fun M₀ R => hfac.pairBracket_mem_of_mem hL hunit hbr M₀ R)).pairCalculus hL hunit hfac hbr hY

end FiniteTypeFoundations

end
