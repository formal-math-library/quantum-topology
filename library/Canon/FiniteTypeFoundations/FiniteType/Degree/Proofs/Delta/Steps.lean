/-
Delta steps of words are surgeries along Y-graphs.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Insertion
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.DeltaTangle

/-!
# Delta steps are surgeries along Y-graphs

The commutator of two double crossings is, up to a conjugation by these, the Brunnian word of
three strands.  Insertion of this word, and of its inverse, turns a delta step of a word into a
surgery along a Y-graph of the presented classes.

## Main results

* `FiniteTypeFoundations.exists_isWordOfClass_of_deltaStep`: a delta step of a word changes
  the class of a presented tangle at most by a surgery along a Y-graph.
-/

open CategoryTheory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open Canon.BraidWord (brunnianWord invWord)
open Canon.SlabTangle (IsRealised)

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ}

/-- The slabs of the Brunnian word of three strands and of its inverse. -/
theorem braidSlabs_brunnianWord (l r : List Bool) (s t u : Bool) :
    braidSlabs l r (brunnianWord 1) ![s, t, u] =
        doubleCrossing false (l ++ [s]) t u r ++ doubleCrossing false l s t (u :: r) ++
          doubleCrossing true (l ++ [s]) t u r ++ doubleCrossing true l s t (u :: r) ∧
      braidSlabs l r (invWord (brunnianWord 1)) ![s, t, u] =
        doubleCrossing false l s t (u :: r) ++ doubleCrossing false (l ++ [s]) t u r ++
          doubleCrossing true l s t (u :: r) ++ doubleCrossing true (l ++ [s]) t u r := by
  constructor <;>
    simp [brunnianWord, invWord, braidSlabs, doubleCrossing, List.finRange_succ,
      Canon.BraidGroup.left, Canon.BraidGroup.right, Equiv.swap_apply_def]

/-- Two double crossings of opposite signs cancel. -/
theorem ofWord_doubleCrossing_cancel (p : Bool) (l : List Bool) (s t : Bool) (r : List Bool)
    (h : IsPath (S := RibbonCat.sig) (l ++ s :: t :: r) (doubleCrossing p l s t r)
      (l ++ s :: t :: r))
    (h' : IsPath (S := RibbonCat.sig) (l ++ s :: t :: r) (doubleCrossing (!p) l s t r)
      (l ++ s :: t :: r)) :
    ofWord _ h ≫ ofWord _ h' = 𝟙 _ := by
  have b : ∀ (q a c : Bool), IsPath (S := RibbonCat.sig) (l ++ a :: c :: r)
      [⟨l, .box (q, a, c), r⟩] (l ++ c :: a :: r) := fun q a c =>
    ⟨by simp [Slab.src, Autonomous.WordCat.Gen.dom],
      by simp [IsPath, Slab.tgt, Autonomous.WordCat.Gen.cod]⟩
  have hc : ∀ (q a c : Bool), ofWord _ (b q a c) ≫ ofWord _ (b (!q) c a) = 𝟙 _ := fun q a c => by
    rw [← ofWord_append, ← ofWord_nil]
    exact ofWord_cross_cancel q l a c r _ _
  have e1 : ofWord _ h = ofWord _ (b p s t) ≫ ofWord _ (b p t s) := rfl
  have e2 : ofWord _ h' = ofWord _ (b (!p) s t) ≫ ofWord _ (b (!p) t s) := rfl
  rw [e1, e2, Category.assoc, ← Category.assoc (ofWord _ (b p t s)), hc, Category.id_comp, hc]

/-- Replacing the middle of a word by one of the same morphism keeps the class of the word. -/
theorem wordClass_eq_of_ofWord_eq {v w : List Bool} {W W' : List (Slab RibbonCat.sig)}
    (h : IsPath v W w) (h' : IsPath v W' w) (e : ofWord W h = ofWord W' h') :
    FramedHom.stacking.wordClass W h = FramedHom.stacking.wordClass W' h' := by
  rw [← FramedHom.stacking.real_ofWord, e, FramedHom.stacking.real_ofWord]

/-- The word `W` is that of a tangle with standard ends which presents the class `x`. -/
def IsWordOfClass (k : ℕ) (v w : List Bool) (W : List (Slab RibbonCat.sig))
    (x : CobordismClass g f) : Prop :=
  ∃ (hW : IsPath v W w) (S : FramedTangleB (g + f) k), HasStandardEnds S ∧
    (FramedHom.stacking.wordClass W hW).IsClassOf S ∧ IsPresentedClass S x

theorem IsWordOfClass.of_eq {v w : List Bool} {W W' : List (Slab RibbonCat.sig)}
    {x : CobordismClass g f} (h : IsWordOfClass k v w W x) (hW : IsPath v W w)
    (hW' : IsPath v W' w) (e : ofWord W hW = ofWord W' hW') : IsWordOfClass k v w W' x := by
  obtain ⟨_, S, hS, hc, hx⟩ := h
  exact ⟨hW', S, hS, wordClass_eq_of_ofWord_eq hW hW' e ▸ hc, hx⟩

/-- A realised word of three strands is inserted by a surgery along a Y-graph. -/
theorem IsWordOfClass.insert {w : Canon.BraidWord 3} (hw : IsRealised 1 w) {v u : List Bool}
    {W₁ W₂ : List (Slab RibbonCat.sig)} {l r : List Bool} {s t z : Bool}
    (h₁ : IsPath v W₁ (l ++ [s, t, z] ++ r)) (h₂ : IsPath (l ++ [s, t, z] ++ r) W₂ u)
    (hp : IsPath v (W₁ ++ braidSlabs l r w ![s, t, z] ++ W₂) u) {x : CobordismClass g f}
    (h : IsWordOfClass k v u (W₁ ++ W₂) x) :
    ∃ M M' : Cobordism g f, Quot.mk _ M = x ∧ M.IsYGraphSurgery M' ∧
      IsWordOfClass k v u (W₁ ++ braidSlabs l r w ![s, t, z] ++ W₂) (Quot.mk _ M') := by
  obtain ⟨_, S, hS, hc, hx⟩ := h
  have e : List.ofFn ![s, t, z] = [s, t, z] := by simp
  obtain ⟨B, M, M', hB, hMx, hBM, -, -, hcl, -, hY⟩ :=
    exists_insertion (N := 1) one_pos hw (colm := ![s, t, z]) hS hx (e.symm ▸ h₁) (e.symm ▸ h₂) hc
  exact ⟨M, M', hMx, hY rfl, hp, B, hB, hcl hp, hBM⟩

/-- A delta step, in either direction, is a surgery along a Y-graph or keeps the class. -/
theorem exists_isWordOfClass_of_deltaStep {v u : List Bool}
    {W W' : List (Slab RibbonCat.sig)} (h : DeltaStep v u W W') :
    (∀ x : CobordismClass g f, IsWordOfClass k v u W x →
      ∃ y, IsWordOfClass k v u W' y ∧
        (x = y ∨ ∃ M N : Cobordism g f,
          Quot.mk _ M = x ∧ Quot.mk _ N = y ∧ M.IsYGraphSurgery N)) ∧
    ∀ x : CobordismClass g f, IsWordOfClass k v u W' x →
      ∃ y, IsWordOfClass k v u W y ∧
        (x = y ∨ ∃ M N : Cobordism g f,
          Quot.mk _ M = x ∧ Quot.mk _ N = y ∧ M.IsYGraphSurgery N) := by
  cases h with
  | same h h' e =>
    exact ⟨fun x hx => ⟨x, hx.of_eq h h' e, .inl rfl⟩,
      fun x hx => ⟨x, hx.of_eq h' h e.symm, .inl rfl⟩⟩
  | insert W₁ W₂ l s t z r h₁ h₂ =>
    have hX : ∀ p, IsPath (S := RibbonCat.sig) (l ++ [s, t, z] ++ r)
        (doubleCrossing p l s t (z :: r)) (l ++ [s, t, z] ++ r) := fun p => by
      simp [doubleCrossing, IsPath, Slab.src, Slab.tgt, Autonomous.WordCat.Gen.dom,
        Autonomous.WordCat.Gen.cod]
    have hA : ∀ p, IsPath (S := RibbonCat.sig) (l ++ [s, t, z] ++ r)
        (doubleCrossing p (l ++ [s]) t z r) (l ++ [s, t, z] ++ r) := fun p => by
      simp [doubleCrossing, IsPath, Slab.src, Slab.tgt, Autonomous.WordCat.Gen.dom,
        Autonomous.WordCat.Gen.cod]
    have cX : ∀ p, ofWord _ (hX p) ≫ ofWord _ (hX (!p)) = 𝟙 _ := fun p => by
      have key : ∀ (O : List Bool) (e : O = l ++ s :: t :: z :: r)
          (h : IsPath O (doubleCrossing p l s t (z :: r)) O)
          (h' : IsPath O (doubleCrossing (!p) l s t (z :: r)) O),
          ofWord _ h ≫ ofWord _ h' = 𝟙 _ := by
        rintro O rfl h h'
        exact ofWord_doubleCrossing_cancel p l s t (z :: r) h h'
      exact key _ (by simp) _ _
    have cA : ∀ p, ofWord _ (hA p) ≫ ofWord _ (hA (!p)) = 𝟙 _ := fun p => by
      have key : ∀ (O : List Bool) (e : O = (l ++ [s]) ++ t :: z :: r)
          (h : IsPath O (doubleCrossing p (l ++ [s]) t z r) O)
          (h' : IsPath O (doubleCrossing (!p) (l ++ [s]) t z r) O),
          ofWord _ h ≫ ofWord _ h' = 𝟙 _ := by
        rintro O rfl h h'
        exact ofWord_doubleCrossing_cancel p (l ++ [s]) t z r h h'
      exact key _ (by simp) _ _
    have cX' : ∀ {O : List Bool} (p) (F : ofList (l ++ [s, t, z] ++ r) ⟶ ofList O),
        ofWord _ (hX p) ≫ ofWord _ (hX (!p)) ≫ F = F := fun p F => by
      rw [← Category.assoc, cX, Category.id_comp]
    have cA' : ∀ {O : List Bool} (p) (F : ofList (l ++ [s, t, z] ++ r) ⟶ ofList O),
        ofWord _ (hA p) ≫ ofWord _ (hA (!p)) ≫ F = F := fun p F => by
      rw [← Category.assoc, cA, Category.id_comp]
    obtain ⟨eB, eI⟩ := braidSlabs_brunnianWord l r s t z
    set up := doubleCrossing true l s t (z :: r) ++ doubleCrossing true (l ++ [s]) t z r with hup
    set down := doubleCrossing false (l ++ [s]) t z r ++ doubleCrossing false l s t (z :: r)
      with hdown
    have hupP := (hX true).append (hA true)
    have hdownP := (hA false).append (hX false)
    have hI : IsPath (S := RibbonCat.sig) (l ++ [s, t, z] ++ r)
        (braidSlabs l r (invWord (brunnianWord 1)) ![s, t, z]) (l ++ [s, t, z] ++ r) := by
      rw [eI]
      exact (((hX false).append (hA false)).append (hX true)).append (hA true)
    have hB : IsPath (S := RibbonCat.sig) (l ++ [s, t, z] ++ r)
        (braidSlabs l r (brunnianWord 1) ![s, t, z]) (l ++ [s, t, z] ++ r) := by
      rw [eB]
      exact (((hA false).append (hX false)).append (hA true)).append (hX true)
    have hbor : IsPath (S := RibbonCat.sig) (l ++ [s, t, z] ++ r) (borromeanSlabs l s t z r)
        (l ++ [s, t, z] ++ r) :=
      (((hX true).append (hA true)).append (hX false)).append (hA false)
    have eIw : ofWord _ hI = ofWord _ (hX false) ≫ ofWord _ (hA false) ≫ ofWord _ (hX true) ≫
        ofWord _ (hA true) := by
      rw [ofWord_congr eI hI ((((hX false).append (hA false)).append (hX true)).append (hA true)),
        ofWord_append (((hX false).append (hA false)).append (hX true)) (hA true),
        ofWord_append ((hX false).append (hA false)) (hX true), ofWord_append (hX false) (hA false)]
      simp only [Category.assoc]
    have eBw : ofWord _ hB = ofWord _ (hA false) ≫ ofWord _ (hX false) ≫ ofWord _ (hA true) ≫
        ofWord _ (hX true) := by
      rw [ofWord_congr eB hB ((((hA false).append (hX false)).append (hA true)).append (hX true)),
        ofWord_append (((hA false).append (hX false)).append (hA true)) (hX true),
        ofWord_append ((hA false).append (hX false)) (hA true), ofWord_append (hA false) (hX false)]
      simp only [Category.assoc]
    have ebw : ofWord _ hbor = ofWord _ (hX true) ≫ ofWord _ (hA true) ≫ ofWord _ (hX false) ≫
        ofWord _ (hA false) := by
      show ofWord _ ((((hX true).append (hA true)).append (hX false)).append (hA false)) = _
      rw [ofWord_append (((hX true).append (hA true)).append (hX false)) (hA false),
        ofWord_append ((hX true).append (hA true)) (hX false), ofWord_append (hX true) (hA true)]
      simp only [Category.assoc]
    have cXf := fun {O} F => cX' (O := O) false F
    have cAf := fun {O} F => cA' (O := O) false F
    have cXt := fun {O} F => cX' (O := O) true F
    have cAt := fun {O} F => cA' (O := O) true F
    simp only [Bool.not_false, Bool.not_true] at cXf cAf cXt cAt
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · -- the word `X A` and `A' X'` around the inverse Brunnian word
      have h0 : IsWordOfClass k v u ((W₁ ++ up) ++ (down ++ W₂)) x := by
        refine hx.of_eq (h₁.append h₂) ((h₁.append hupP).append (hdownP.append h₂)) ?_
        rw [ofWord_append h₁ h₂, ofWord_append (h₁.append hupP) (hdownP.append h₂),
          ofWord_append h₁ hupP, ofWord_append hdownP h₂, ofWord_append (hX true) (hA true),
          ofWord_append (hA false) (hX false)]
        simp only [Category.assoc, cAt, cXt]
      obtain ⟨M, M', hMx, hY, hnew⟩ :=
        h0.insert (Canon.SlabTangle.isRealised_invWord_brunnianWord 1) (h₁.append hupP)
          (hdownP.append h₂) (((h₁.append hupP).append hI).append (hdownP.append h₂))
      refine ⟨Quot.mk _ M', hnew.of_eq (((h₁.append hupP).append hI).append (hdownP.append h₂))
        ((h₁.append hbor).append h₂) ?_, .inr ⟨M, M', hMx, rfl, hY⟩⟩
      rw [ofWord_append ((h₁.append hupP).append hI) (hdownP.append h₂),
        ofWord_append (h₁.append hupP) hI, ofWord_append h₁ hupP, ofWord_append hdownP h₂,
        ofWord_append (h₁.append hbor) h₂, ofWord_append h₁ hbor,
        ofWord_append (hX true) (hA true), ofWord_append (hA false) (hX false), eIw, ebw]
      simp only [Category.assoc, cAt, cXt]
    · -- the Brunnian word undoes it
      have hpre := (((h₁.append hbor).append (hX true)).append (hA true))
      have h0 : IsWordOfClass k v u
          ((((W₁ ++ borromeanSlabs l s t z r) ++ doubleCrossing true l s t (z :: r)) ++
            doubleCrossing true (l ++ [s]) t z r) ++ (down ++ W₂)) x := by
        refine hx.of_eq ((h₁.append hbor).append h₂) (hpre.append (hdownP.append h₂)) ?_
        rw [ofWord_append (h₁.append hbor) h₂, ofWord_append hpre (hdownP.append h₂),
          ofWord_append ((h₁.append hbor).append (hX true)) (hA true),
          ofWord_append (h₁.append hbor) (hX true), ofWord_append hdownP h₂,
          ofWord_append (hA false) (hX false)]
        simp only [Category.assoc, cAt, cXt]
      obtain ⟨M, M', hMx, hY, hnew⟩ :=
        h0.insert (Canon.SlabTangle.isRealised_brunnianWord 1) hpre (hdownP.append h₂)
          ((hpre.append hB).append (hdownP.append h₂))
      refine ⟨Quot.mk _ M', hnew.of_eq ((hpre.append hB).append (hdownP.append h₂))
        (h₁.append h₂) ?_, .inr ⟨M, M', hMx, rfl, hY⟩⟩
      rw [ofWord_append (hpre.append hB) (hdownP.append h₂), ofWord_append hpre hB,
        ofWord_append ((h₁.append hbor).append (hX true)) (hA true),
        ofWord_append (h₁.append hbor) (hX true), ofWord_append h₁ hbor,
        ofWord_append hdownP h₂, ofWord_append h₁ h₂, ofWord_append (hA false) (hX false), eBw,
        ebw]
      simp only [Category.assoc, cAt, cXt, cAf, cXf]

end FiniteTypeFoundations

end
