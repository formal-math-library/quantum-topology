/-
A word passes a block of strands crossing it.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FramePlat
import Canon.Lemmas.Kontsevich.Combinatorial.WordEq

/-!
# Words past crossed blocks

The crossings of two blocks of strands are the crossing of their products, so a word on the
strands of one block goes through them to the other side.

## Main results

* `FiniteTypeFoundations.ofWord_blockWord`: the crossings of two blocks as one crossing.
* `FiniteTypeFoundations.wordEq_blockWord_left`, `FiniteTypeFoundations.wordEq_blockWord_right`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings
open Kontsevich.Plat (WordEq)

noncomputable section

namespace FiniteTypeFoundations

/-- The crossings of two blocks stand among their strands. -/
theorem lt_of_mem_blockWord {p : Bool} : ∀ {a b : ℕ} {c : ℕ × Bool},
    c ∈ blockWord p a b → c.1 + 1 < a + b
  | 0, _, _, h => by simp [blockWord] at h
  | a + 1, b, c, h => by
    simp only [blockWord, shiftBy, moveWord, List.mem_append, List.mem_map, List.mem_range] at h
    rcases h with ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩
    · have := lt_of_mem_blockWord he
      simp only
      omega
    · simp only
      omega

/-- A block carried past no strands. -/
theorem blockWord_zero_right (p : Bool) : ∀ a, blockWord p a 0 = []
  | 0 => rfl
  | a + 1 => by simp [blockWord, blockWord_zero_right p a, shiftBy, moveWord]

/-- The crossings of two blocks lead from one order to the other. -/
theorem isPath_blockWord (p : Bool) (A B : List Bool) :
    IsPath (A ++ B) (crossingSlabs (blockWord p A.length B.length) (A ++ B)) (B ++ A) := by
  have h := isPath_crossingSlabs (blockWord p A.length B.length) (M := A ++ B) fun c hc => by
    simpa using lt_of_mem_blockWord hc
  have e := permuteBy_blockWord p A B []
  simp only [List.append_nil] at e
  rwa [e] at h

/-- **The crossings of two blocks are the crossing of their products.** -/
theorem ofWord_blockWord (p : Bool) (A B : List Bool)
    (h : IsPath (A ++ B) (crossingSlabs (blockWord p A.length B.length) (A ++ B)) (B ++ A)) :
    RibbonCat.ofWord _ h =
      (crossPair p (ofList A) (ofList B) : ofList (A ++ B) ⟶ ofList (B ++ A)) := by
  have e : permuteBy (blockWord p A.length B.length) (A ++ B) = B ++ A := by
    simpa using permuteBy_blockWord p A B []
  have h' : IsPath (A ++ B) (crossingSlabs (blockWord p A.length B.length) (A ++ B))
      (permuteBy (blockWord p A.length B.length) (A ++ B)) := e.symm ▸ h
  have hcast : ∀ {N : List Bool} (he : permuteBy (blockWord p A.length B.length) (A ++ B) = N)
      (h : IsPath (A ++ B) (crossingSlabs (blockWord p A.length B.length) (A ++ B)) N),
      RibbonCat.ofWord _ h = RibbonCat.ofWord _ h' ≫ eqToHom (congrArg ofList he) := by
    rintro N rfl h; simp
  rw [hcast e h, ofWord_crossingSlabs _ _ (fun c hc => by simpa using lt_of_mem_blockWord hc) h']
  -- the word on the one-letter bands
  have hb := crossTo_blockWord p (A.map pt) (B.map pt) ([] : List RibbonCat)
  simp only [List.length_map] at hb
  have key : ∀ (L : List RibbonCat) (_ : (A ++ B).map pt = L)
      (x : Σ M : List RibbonCat, prodList L ⟶ prodList M)
      (_ : crossTo (blockWord p A.length B.length) L = x) {Z : RibbonCat}
      (k : prodList (permuteBy (blockWord p A.length B.length) ((A ++ B).map pt)) = Z)
      (i : prodList ((A ++ B).map pt) = prodList L) (k' : prodList x.1 = Z),
      crossWord (blockWord p A.length B.length) ((A ++ B).map pt) ≫ eqToHom k =
        eqToHom i ≫ x.2 ≫ eqToHom k' := by
    rintro _ rfl x rfl Z k i k'
    exact (Category.id_comp _).symm
  simp only [Category.assoc, eqToHom_trans]
  rw [key _ (by simp) _ hb _ (by simp) (by simp [← List.map_append, prodList_map_pt])]
  simp [appendIso_hom, appendIso_inv, associator_hom_eq, associator_inv_eq,
    whiskerRight_prodList_nil]
  have cast : ∀ {X X' Y Y' : RibbonCat} (hX : X = X') (hY : Y = Y') (i : X' ⊗ Y' = X ⊗ Y)
      (k : Y ⊗ X = Y' ⊗ X'),
      eqToHom i ≫ crossPair p X Y ≫ eqToHom k = crossPair p X' Y' := by
    rintro X X' Y Y' rfl rfl i k
    simp
  exact cast (prodList_map_pt A) (prodList_map_pt B) _ _

variable {p : Bool} {W : List (Slab RibbonCat.sig)}

/-- **A word on the left block comes out on the right.** -/
theorem wordEq_blockWord_left {A A' : List Bool} (B : List Bool) (hW : IsPath A W A') :
    WordEq (A ++ B) (B ++ A')
      (W.map (Slab.addRight B) ++ crossingSlabs (blockWord p A'.length B.length) (A' ++ B))
      (crossingSlabs (blockWord p A.length B.length) (A ++ B) ++ W.map (Slab.addLeft B)) := by
  refine ⟨(hW.addRight B).append (isPath_blockWord p A' B),
    (isPath_blockWord p A B).append (hW.addLeft B), ?_⟩
  rw [RibbonCat.ofWord_append (hW.addRight B) (isPath_blockWord p A' B),
    RibbonCat.ofWord_append (isPath_blockWord p A B) (hW.addLeft B),
    RibbonCat.ofWord_map_addRight B hW, RibbonCat.ofWord_map_addLeft B hW, ofWord_blockWord,
    ofWord_blockWord]
  cases p
  · exact BraidedCategory.braiding_inv_naturality_left (C := RibbonCat) _ _
  · exact BraidedCategory.braiding_naturality_left (C := RibbonCat) _ _

/-- **A word on the right block comes out on the left.** -/
theorem wordEq_blockWord_right (A : List Bool) {B B' : List Bool} (hW : IsPath B W B') :
    WordEq (A ++ B) (B' ++ A)
      (W.map (Slab.addLeft A) ++ crossingSlabs (blockWord p A.length B'.length) (A ++ B'))
      (crossingSlabs (blockWord p A.length B.length) (A ++ B) ++ W.map (Slab.addRight A)) := by
  refine ⟨(hW.addLeft A).append (isPath_blockWord p A B'),
    (isPath_blockWord p A B).append (hW.addRight A), ?_⟩
  rw [RibbonCat.ofWord_append (hW.addLeft A) (isPath_blockWord p A B'),
    RibbonCat.ofWord_append (isPath_blockWord p A B) (hW.addRight A),
    RibbonCat.ofWord_map_addRight A hW, RibbonCat.ofWord_map_addLeft A hW, ofWord_blockWord,
    ofWord_blockWord]
  cases p
  · exact BraidedCategory.braiding_inv_naturality_right (C := RibbonCat) _ _
  · exact BraidedCategory.braiding_naturality_right (C := RibbonCat) _ _

end FiniteTypeFoundations

end
