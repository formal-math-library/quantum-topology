/-
Words of crossings on sign words are maps of bands.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Crossings
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.CrossList
import Canon.Lemmas.Tangle.Ribbon.Braiding

/-!
# Crossings of words and maps of bands

The morphism of a word of crossings on a sign word is that of the word of crossings on the list of
its one-letter bands, up to the equality of their product with the object of the sign word.

## Main results

* `FiniteTypeFoundations.ofWord_crossingSlabs`,
  `FiniteTypeFoundations.ofWord_crossingSlabs_eq_wordMap`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- The product of the one-letter bands is the object of the sign word. -/
theorem prodList_map_pt : ∀ M : List Bool, prodList (M.map pt) = ofList M
  | [] => rfl
  | s :: M => (congrArg (pt s ⊗ ·) (prodList_map_pt M)).trans rfl

/-- A morphism of two strands beside others, with the product bracketed to the right. -/
theorem whiskerRight_eq_conj {a b c d : Bool} (r : List Bool) (f : pt a ⊗ pt b ⟶ pt c ⊗ pt d)
    {A : RibbonCat} (e : A = ofList r) (e₁ : ofList (a :: b :: r) = pt a ⊗ (pt b ⊗ A))
    (e₂ : pt c ⊗ (pt d ⊗ A) = ofList (c :: d :: r)) :
    (f ▷ ofList r : ofList (a :: b :: r) ⟶ ofList (c :: d :: r)) =
      eqToHom e₁ ≫ ((α_ _ _ A).inv ≫ f ▷ A ≫ (α_ _ _ A).hom) ≫ eqToHom e₂ := by
  cases e.symm
  rw [show eqToHom e₁ = 𝟙 (ofList (a :: b :: r)) from rfl,
    show eqToHom e₂ = 𝟙 (ofList (c :: d :: r)) from rfl]
  exact ((Category.id_comp _).trans ((Category.comp_id _).trans
    ((Category.id_comp _).trans (Category.comp_id _)))).symm

/-- A strand beside an equality. -/
theorem pt_whiskerLeft_eqToHom (s : Bool) {X Y : RibbonCat} (h : X = Y)
    (h' : pt s ⊗ X = pt s ⊗ Y) :
    pt s ◁ eqToHom h = eqToHom h' := by
  subst h; simp

/-- A crossing with one more strand on its left. -/
theorem ofWord_slab_cons (s : Bool) (l : List Bool) (a b : Bool) (r : List Bool) (p : Bool)
    {N : List Bool} (S S' : Slab RibbonCat.sig) (hN : N = l ++ b :: a :: r)
    (hS : S = ⟨s :: l, .box (p, a, b), r⟩) (hS' : S' = ⟨l, .box (p, a, b), r⟩)
    (h : IsPath (s :: (l ++ a :: b :: r)) [S] (s :: N)) (h' : IsPath (l ++ a :: b :: r) [S'] N) :
    RibbonCat.ofWord [S] h = (show ofList (s :: (l ++ a :: b :: r)) ⟶ ofList (s :: N) from
      pt s ◁ RibbonCat.ofWord [S'] h') := by
  subst hN hS hS'
  rw [show RibbonCat.ofWord _ h = _ from RibbonCat.ofWord_singleton (s :: l) (.box (p, a, b)) r h,
    show RibbonCat.ofWord _ h' = _ from RibbonCat.ofWord_singleton l (.box (p, a, b)) r h']
  exact (MonoidalCategory.tensor_whiskerLeft (pt s) (ofList l) _).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- One crossing is a crossing of bands. -/
theorem ofWord_crossingSlab : ∀ (i : ℕ) (p : Bool) (M : List Bool) (_ : i + 1 < M.length)
    (h : IsPath M [crossingSlab i p M] (swapAt i M)) ,
    RibbonCat.ofWord _ h = eqToHom (prodList_map_pt M).symm ≫ crossList p i (M.map pt) ≫
      eqToHom ((congrArg prodList (map_swapAt pt i M).symm).trans (prodList_map_pt (swapAt i M)))
  | 0, p, [], hi, _ => by simp at hi
  | 0, p, [s], hi, _ => by simp at hi
  | 0, p, s :: t :: r, _, h => by
    have hh : RibbonCat.ofWord _ h = crossPair p (pt s) (pt t) ▷ ofList r := by
      cases p
      · rw [show crossPair false (pt s) (pt t) = (X t s).inv by
          simp [crossPair, braiding_pt_pt]]
        refine (RibbonCat.ofWord_singleton [] (.box (false, s, t)) r h).trans ?_
        exact id_whiskerLeft _ |>.trans (by simp; rfl)
      · rw [show crossPair true (pt s) (pt t) = (X s t).hom by
          simp [crossPair, braiding_pt_pt]]
        refine (RibbonCat.ofWord_singleton [] (.box (true, s, t)) r h).trans ?_
        exact id_whiskerLeft _ |>.trans (by simp; rfl)
    rw [hh]
    exact whiskerRight_eq_conj r _ (prodList_map_pt r) _ _
  | i + 1, p, s :: M, hi, h => by
    obtain ⟨l, a, b, r, rfl, hl⟩ := exists_eq_append_two (i := i) (M := M) (by simpa using hi)
    have h' : IsPath (l ++ a :: b :: r) [crossingSlab i p (l ++ a :: b :: r)]
        (swapAt i (l ++ a :: b :: r)) := by
      obtain ⟨h1, h2⟩ := h
      exact ⟨(List.cons_inj_right s).1 h1, (List.cons_inj_right s).1 h2⟩
    have hh : RibbonCat.ofWord _ h = pt s ◁ RibbonCat.ofWord _ h' := by
      subst hl
      exact ofWord_slab_cons s l a b r p _ _ (swapAt_append l a b r)
        (crossingSlab_eq p (l := s :: l) rfl) (crossingSlab_eq p rfl) h h'
    rw [hh, ofWord_crossingSlab i p _ (by simpa using hi) h']
    simp only [MonoidalCategory.whiskerLeft_comp]
    rw [pt_whiskerLeft_eqToHom s _ (congrArg (pt s ⊗ ·) (prodList_map_pt _).symm),
      pt_whiskerLeft_eqToHom s _ (congrArg (pt s ⊗ ·)
        ((congrArg prodList (map_swapAt pt i _).symm).trans (prodList_map_pt _)))]
    rfl

/-- A word of crossings on a sign word is the morphism of the word on the one-letter bands. -/
theorem ofWord_crossingSlabs : ∀ (w : List (ℕ × Bool)) (M : List Bool),
    (∀ c ∈ w, c.1 + 1 < M.length) → ∀ h : IsPath M (crossingSlabs w M) (permuteBy w M),
    RibbonCat.ofWord _ h = eqToHom (prodList_map_pt M).symm ≫ crossWord w (M.map pt) ≫
      eqToHom ((congrArg prodList (map_permuteBy pt w M).symm).trans
        (prodList_map_pt (permuteBy w M)))
  | [], M, _, h => by
    refine (RibbonCat.ofWord_nil M).trans ?_
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm
  | c :: w, M, hb, h => by
    have h₁ : IsPath M [crossingSlab c.1 c.2 M] (swapAt c.1 M) :=
      isPath_crossingSlab c.2 (hb c List.mem_cons_self)
    have h₂ : IsPath (swapAt c.1 M) (crossingSlabs w (swapAt c.1 M))
        (permuteBy w (swapAt c.1 M)) :=
      isPath_crossingSlabs w fun d hd => by
        rw [length_swapAt]; exact hb d (List.mem_cons_of_mem _ hd)
    have e : RibbonCat.ofWord _ h = RibbonCat.ofWord _ h₁ ≫ RibbonCat.ofWord _ h₂ :=
      RibbonCat.ofWord_append h₁ h₂
    rw [e, ofWord_crossingSlab _ _ _ (hb c List.mem_cons_self) h₁,
      ofWord_crossingSlabs w _ (fun d hd => by
        rw [length_swapAt]; exact hb d (List.mem_cons_of_mem _ hd)) h₂]
    have glue : ∀ {X : RibbonCat} {L L' : List RibbonCat} (f : X ⟶ prodList L) (_ : L = L')
        {P Y Z : RibbonCat} (i : P = X) (a : prodList L = Y) (b : Y = prodList L')
        (k : prodList (permuteBy w L') = Z) (d : prodList (permuteBy w L) = Z),
        (eqToHom i ≫ f ≫ eqToHom a) ≫ eqToHom b ≫ crossWord w L' ≫ eqToHom k =
          eqToHom i ≫ (f ≫ crossWord w L) ≫ eqToHom d := by
      rintro X L L' f rfl P Y Z i a b k d
      subst a
      simp
    exact glue _ (map_swapAt pt c.1 M).symm _ _ _ _ _

/-- A word of crossings which returns a sign word is its map of the one-letter bands. -/
theorem ofWord_crossingSlabs_eq_wordMap {w : List (ℕ × Bool)} {M : List Bool}
    (hb : ∀ c ∈ w, c.1 + 1 < M.length) (hw : permuteBy w M = M)
    (h : IsPath M (crossingSlabs w M) M) :
    RibbonCat.ofWord _ h = eqToHom (prodList_map_pt M).symm ≫ wordMap w (M.map pt) ≫
      eqToHom (prodList_map_pt M) := by
  have h' : IsPath M (crossingSlabs w M) (permuteBy w M) := hw.symm ▸ h
  have e : ∀ {N : List Bool} (he : permuteBy w M = N) (h : IsPath M (crossingSlabs w M) N),
      RibbonCat.ofWord _ h = RibbonCat.ofWord _ h' ≫ eqToHom (congrArg ofList he) := by
    rintro N rfl h; simp
  rw [e hw h, ofWord_crossingSlabs w M hb h', wordMap,
    dif_pos (show permuteBy w (M.map pt) = M.map pt by rw [← map_permuteBy, hw])]
  simp only [Category.assoc, eqToHom_trans]

end FiniteTypeFoundations

end
