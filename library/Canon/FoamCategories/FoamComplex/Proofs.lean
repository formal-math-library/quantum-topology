/-
Invariance of the sl_n foam complexes of coloured framed links: the proof.
-/
import Canon.FoamCategories.FoamComplex.Statements
import Canon.Lemmas.FoamCategories.Bending.BentRelations
import Canon.Lemmas.FoamCategories.Invariance.Assembly
import Canon.Lemmas.FoamCategories.Invariance.Braid
import Canon.Lemmas.FoamCategories.Invariance.BraidMove
import Canon.Lemmas.FoamCategories.Invariance.CurlMoves
import Canon.Lemmas.FoamCategories.Invariance.Interchange
import Canon.Lemmas.FoamCategories.Invariance.InverseSlides
import Canon.Lemmas.FoamCategories.Invariance.TurnSlides
import Canon.Lemmas.FoamCategories.Invariance.ZigZagMoves

/-!
# Invariance of the foam complexes: the proof

Each move of regular isotopy and the first framed Reidemeister move keep the complex of the layers
that they change up to homotopy, so the complexes of framed isotopic diagrams are homotopy
equivalent.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup
  Diagram.Layered

namespace FoamCat

universe u

variable {k : Type u} [Field k] {n : ℕ}

/-- Each move keeps the complex of the layers that it changes, up to homotopy. -/
theorem nonempty_pathComplex_move (M M' : List (LinkLayer n)) (p q : List (Strand n))
    (hM : Move Strand.reverse PEmpty.elim PEmpty.elim M M' ∨ CurlMove M M') (s : ℕ)
    (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)) (hΦ : IsFoamation n Φ)
    (w w' : List (Strand n)) (h : IsTanglePath w (M.map (Layer.whisker p q)) w')
    (h' : IsTanglePath w (M'.map (Layer.whisker p q)) w') (he : Even w.length)
    (hfit : FitsStage s (M.map (Layer.whisker p q)))
    (hfit' : FitsStage s (M'.map (Layer.whisker p q)))
    (hspare : FitsStage (s - 1) (M.map (Layer.whisker p q)))
    (_ : FitsStage (s - 1) (M'.map (Layer.whisker p q))) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h).1
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h').1) := by
  have hcomm : ∀ (i j : Fin (2 * s - 1)) (inverse : Bool), (i : ℕ) < j →
      ∀ (nu nu' : Fin (2 * s) → ℤ) (hl : wordAct (act (glRoot (2 * s))) [((1 : ℤˣ), j)] nu = nu'),
        CommutesAlong (killedCrossingPair k n i inverse nu) (killedCrossingPair k n i inverse nu')
          (killedWord n [((1 : ℤˣ), j)] nu nu' hl 0) :=
    fun i j inverse hij nu nu' hl => commutesAlong_killedCrossingPair hij inverse nu nu' hl
  rcases hM with hM | hM
  · obtain ⟨g, g', mid, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, over, rfl, rfl⟩ |
      ⟨z, x, over, rfl, rfl⟩ | ⟨x, y, over, rfl, rfl⟩ | ⟨x, y, z, over, rfl, rfl⟩ | ⟨_, f, _⟩ :=
      hM
    · exact nonempty_pathComplex_interchange hΦ hcomm g g' mid p q w w' h h' he hfit hfit' hspare
    · exact nonempty_pathComplex_zigzag hΦ x p q w w' h h' he hfit
    · exact nonempty_pathComplex_zagzig hΦ x p q w w' h h' he hfit
    · exact nonempty_pathComplex_capSlide hΦ z x over p q w w' h h' he hspare
    · exact nonempty_pathComplex_cupSlide hΦ z x over p q w w' h h' he hspare
    · exact nonempty_pathComplex_inverse hΦ x y over p q w w' h h' he hspare
    · exact nonempty_pathComplex_braid hΦ x y z over p q w w' h h' he hspare
        fun a b hab inverse lam l₁ l₂ l₁' l₂' mu h₁ h₂ h₃ h₁' h₂' h₃' _ hr =>
          nonempty_rickard_braid a b hab inverse lam l₁ l₂ l₁' l₂' mu h₁ h₂ h₃ h₁' h₂' h₃' hr
    · exact f.elim
  · exact nonempty_pathComplex_curl hΦ hM p q w w' h h' he hspare

/-- Catalogue: qt-thm-w-invariance-of-sl-n-foam-complexes-of-coloured-li

Route: as published, invariance is checked move by move (`nonempty_pathComplex_move`, to which
`exists_stage_directComplex_homotopyEquiv` reduces it). The results of Cautis and Kamnitzer that the
published proof cites for the second and third moves are proved here: Rickard complexes are
invertible (`nonempty_pathComplex_inverse`) and satisfy the braid relation
(`nonempty_rickard_braid`, `nonempty_pathComplex_braid`). The isotopies of zig-zags are
isomorphisms of webs (`nonempty_pathComplex_zigzag`, `nonempty_pathComplex_zagzig`), webs slide
through crossings by `nonempty_slide_block`, and the change of framing, for which the published
proof follows Wu, follows from the collapse of a crossing next to a turn and a zig-zag, with no
cancellation of multiples (`nonempty_killedTurn_member`, `FoamCat.nonempty_pathComplex_curl`).
Departures: in place of Kassel's list, the moves are those of layered diagrams, so pieces side by
side are interchanged (`nonempty_pathComplex_interchange`) and crossings are pushed through turns
(`nonempty_pathComplex_cupSlide`, `nonempty_pathComplex_capSlide`); crossings built by turns from
left-directed ones are traded for the Rickard complexes at their own nodes
(`nonempty_ladderComplex_directComplex`), so one second move covers all orientations;
invertibility and the braid relation are proved only beside a spare label `n`, which stabilisation
provides, by slides of raising letters through crossings (`commutesAlong_killedCrossingPair`,
`slidesLetters_of_raising`), not for every integrable 2-representation; the collapse next to a turn
takes the lowest term and invertibility in place of Gaussian elimination; and foamations exist by
`FoamCat.respectsRelations`. -/
theorem foamComplex_invariance_proved (n : ℕ) (_hn : 2 ≤ n) (k : Type u) [Field k] [CharZero k] :
    (∀ m, 1 ≤ m → ∃ Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n), IsFoamation n Φ) ∧
      ∀ D D' : LinkDiagram n, FramedIsotopic D D' → ∃ s₀, ∀ s, s₀ ≤ s →
        ∀ (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)) (hΦ : IsFoamation n Φ),
          IsWebComplex (foamComplex hΦ D) ∧
          Nonempty (HomotopyEquiv (foamComplex hΦ D) (foamComplex hΦ D')) ∧
          ∀ i j : ℤ, Nonempty (foamHomology (foamComplex hΦ D) i j ≅
            foamHomology (foamComplex hΦ D') i j) :=
  foamComplex_invariance_of_moves (fun _ => respectsRelations) nonempty_pathComplex_move

end FoamCat
