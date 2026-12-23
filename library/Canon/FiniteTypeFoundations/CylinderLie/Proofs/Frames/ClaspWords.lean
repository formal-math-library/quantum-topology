/-
Words of clasps and selective clasps.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.ClaspPass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.SelectiveHook
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCapTensor
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WordMaps

/-!
# Words of clasps

A word of clasps permutes nothing.  A strand clasped with some of the strands to its right, carried
over the others, is the selective clasp of the one-letter bands.

## Main definitions

* `FiniteTypeFoundations.claspsWord`: the crossings of a list of clasps.
* `FiniteTypeFoundations.selPos`, `signBands`: the positions and bands of selected signs.

## Main results

* `FiniteTypeFoundations.claspsWord_pure`, `wordProd_claspsWord_over`.
* `FiniteTypeFoundations.ofWord_selWord`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- The crossings of a list of clasps, from the bottom up. -/
def claspsWord (ps : List (ℕ × ℕ)) : List (ℕ × Bool) :=
  ps.flatMap fun pq => claspAt pq.1 pq.2

theorem claspsWord_append (ps qs : List (ℕ × ℕ)) :
    claspsWord (ps ++ qs) = claspsWord ps ++ claspsWord qs :=
  List.flatMap_append

theorem claspsWord_cons (pq : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    claspsWord (pq :: ps) = claspAt pq.1 pq.2 ++ claspsWord ps :=
  List.flatMap_cons

/-- Clasps further to the right. -/
theorem shiftBy_claspAt {k p q : ℕ} (h : p < q) :
    shiftBy k (claspAt p q) = claspAt (p + k) (q + k) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = p + d + 1 := ⟨q - p - 1, by omega⟩
  rw [claspAt_add, show p + d + 1 + k = (p + k) + d + 1 by omega, claspAt_add]
  simp [shiftBy, List.map_map, Function.comp_def, Nat.add_assoc]

/-- Clasps further to the right. -/
theorem shiftBy_claspsWord (k : ℕ) : ∀ ps : List (ℕ × ℕ), (∀ pq ∈ ps, pq.1 < pq.2) →
    shiftBy k (claspsWord ps) = claspsWord (ps.map fun pq => (pq.1 + k, pq.2 + k))
  | [], _ => rfl
  | pq :: ps, h => by
    rw [claspsWord_cons, shiftBy, List.map_append, ← shiftBy, ← shiftBy,
      shiftBy_claspAt (h pq List.mem_cons_self),
      shiftBy_claspsWord k ps fun x hx => h x (List.mem_cons_of_mem _ hx), List.map_cons,
      claspsWord_cons]

/-- **A list of clasps permutes nothing**, and its crossings lie among its strands. -/
theorem claspsWord_pure {α : Type*} (M : List α) :
    ∀ ps : List (ℕ × ℕ), (∀ pq ∈ ps, pq.1 < pq.2 ∧ pq.2 < M.length) →
      permuteBy (claspsWord ps) M = M ∧ ∀ c ∈ claspsWord ps, c.1 + 1 < M.length
  | [], _ => ⟨rfl, by simp [claspsWord]⟩
  | (p, q) :: ps, h => by
    obtain ⟨hp, hb⟩ := claspsWord_pure M ps fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨hpq, hq⟩ := h (p, q) List.mem_cons_self
    have e : M = M.take p ++ (M[p] :: ((M.drop (p + 1)).take (q - p - 1) ++ [M[q]]) ++
        M.drop (q + 1)) := by
      conv_lhs => rw [← List.take_append_drop p M, ← List.getElem_cons_drop (by omega : p < _),
        ← List.take_append_drop (q - p - 1) (M.drop (p + 1)), List.drop_drop,
        show p + 1 + (q - p - 1) = q by omega, ← List.getElem_cons_drop hq]
      simp
    have hone : permuteBy (claspAt p q) M = M := by
      rw [e]
      refine permuteBy_claspAt _ _ _ _ _ ?_ ?_ <;> simp <;> omega
    refine ⟨by rw [claspsWord_cons, permuteBy_append, hone, hp], fun c hc => ?_⟩
    rw [claspsWord_cons, List.mem_append] at hc
    rcases hc with hc | hc
    · simp [claspAt, undoCrossings] at hc
      rcases hc with ⟨i, hi, rfl⟩ | rfl | ⟨i, hi, rfl⟩ <;> simp <;> omega
    · exact hb c hc

/-- A path of clasps. -/
theorem isPath_claspsWord {M : List Bool} {ps : List (ℕ × ℕ)}
    (h : ∀ pq ∈ ps, pq.1 < pq.2 ∧ pq.2 < M.length) :
    IsPath M (crossingSlabs (claspsWord ps) M) M := by
  obtain ⟨hp, hb⟩ := claspsWord_pure M ps h
  simpa [hp] using isPath_crossingSlabs (claspsWord ps) hb

/-- The slabs of two lists of clasps. -/
theorem crossingSlabs_claspsWord_append {M : List Bool} {ps qs : List (ℕ × ℕ)}
    (h : ∀ pq ∈ ps, pq.1 < pq.2 ∧ pq.2 < M.length) :
    crossingSlabs (claspsWord (ps ++ qs)) M =
      crossingSlabs (claspsWord ps) M ++ crossingSlabs (claspsWord qs) M := by
  rw [claspsWord_append, crossingSlabs_append, (claspsWord_pure M ps h).1]

/-- Clasps carried over one more strand. -/
theorem claspAt_over {p q : ℕ} (h : p + 1 < q) :
    claspAt p q = (p, true) :: (claspAt (p + 1) q ++ [(p, false)]) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = p + 1 + d + 1 := ⟨q - p - 2, by omega⟩
  simp [claspAt, undoCrossings, List.range_succ_eq_map, List.map_map, Function.comp_def,
    show p + (d + 1) - (p + 1) = d by omega, add_comm, add_left_comm]

variable {G : Type*} [Group G] (s : ℕ → G)

/-- **Clasps carried over one strand**: that strand is crossed once for all of them. -/
theorem wordProd_claspsWord_over (p : ℕ) : ∀ js : List ℕ, (∀ q ∈ js, p + 1 < q) →
    wordProd s (claspsWord (js.map fun q => (p, q))) =
      wordProd s ([(p, true)] ++ claspsWord (js.map fun q => (p + 1, q)) ++ [(p, false)])
  | [], _ => by simp [claspsWord, wordProd]
  | q :: js, h => by
    rw [List.map_cons, List.map_cons, claspsWord_cons, claspsWord_cons, wordProd_append,
      wordProd_claspsWord_over p js fun x hx => h x (List.mem_cons_of_mem _ hx),
      claspAt_over (h q List.mem_cons_self), ← List.singleton_append (l := _ ++ [(p, false)])]
    simp only [wordProd_append]
    simp [wordProd]
    group

/-- The positions of the selected entries. -/
def selPos {α : Type*} : List (Bool × α) → List ℕ
  | [] => []
  | (true, _) :: L => 0 :: (selPos L).map (· + 1)
  | (false, _) :: L => (selPos L).map (· + 1)

/-- The selected positions lie in the list. -/
theorem lt_of_mem_selPos {α : Type*} : ∀ (L : List (Bool × α)), ∀ j ∈ selPos L, j < L.length
  | [], j, h => by simp [selPos] at h
  | (true, _) :: L, j, h => by
    simp only [selPos, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨i, hi, rfl⟩
    · simp
    · have := lt_of_mem_selPos L i hi; simp; omega
  | (false, _) :: L, j, h => by
    simp only [selPos, List.mem_map] at h
    obtain ⟨i, hi, rfl⟩ := h
    have := lt_of_mem_selPos L i hi; simp; omega

/-- The selected signs as one-letter bands. -/
abbrev signBands (L : List (Bool × Bool)) : List (Bool × RibbonCat) :=
  L.map fun x => (x.1, pt x.2)

/-- The product of the bands of signs is the word of signs. -/
theorem prodList_signBands : ∀ L : List (Bool × Bool),
    prodList ((signBands L).map Prod.snd) = ofList (L.map Prod.snd)
  | [] => rfl
  | x :: L => congrArg (pt x.2 ⊗ ·) (prodList_signBands L)

/-- The morphism of a single crossing at the start. -/
private theorem ofWord_headSlab (p : Bool) (b a : Bool) (R : List Bool)
    (h : IsPath (b :: a :: R) [(⟨[], .box (p, b, a), R⟩ : Slab RibbonCat.sig)] (a :: b :: R)) :
    ofWord _ h = (show ofList (b :: a :: R) ⟶ ofList (a :: b :: R) from
      crossPair p (pt b) (pt a) ▷ ofList R) := by
  have hc : crossPair p (pt b) (pt a) = proj.map (Autonomous.WordCat.genHom
      (S := RibbonCat.sig) (.box (p, b, a))) := by
    cases p <;> simp [crossPair, braiding_pt_pt] <;> rfl
  refine (ofWord_singleton [] (.box (p, b, a)) R h).trans ?_
  refine (id_whiskerLeft _).trans ?_
  rw [hc]
  simp
  rfl

/-- **The crossings of a strand clasped with selected strands to its right** are the selective
clasp of their bands. -/
theorem ofWord_selWord (b : Bool) : ∀ (L : List (Bool × Bool))
    (h : IsPath (b :: L.map Prod.snd)
      (crossingSlabs (claspsWord ((selPos L).map fun j => (0, j + 1))) (b :: L.map Prod.snd))
      (b :: L.map Prod.snd)),
    ofWord _ h = (show ofList (b :: L.map Prod.snd) ⟶ ofList (b :: L.map Prod.snd) from
      pt b ◁ eqToHom (prodList_signBands L).symm ≫ selClasp (pt b) (signBands L) ≫
        pt b ◁ eqToHom (prodList_signBands L))
  | [], h => by
    refine (ofWord_nil _).trans ?_
    show 𝟙 _ = _ ≫ selClasp (pt b) [] ≫ _
    simp [selClasp]
    rfl
  | (σ, a) :: L, h => by
    set R := L.map Prod.snd
    set ps := (selPos L).map fun j => (0, j + 1)
    have hR : ∀ pq ∈ ps, pq.1 < pq.2 ∧ pq.2 < (b :: R).length := fun pq hpq => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hpq
      have := lt_of_mem_selPos L j hj
      simp [R]; omega
    obtain ⟨hperm, hlt⟩ := claspsWord_pure (b :: R) ps hR
    -- the part carried over the first strand
    have p₁ : IsPath (b :: a :: R) [(⟨[], .box (true, b, a), R⟩ : Slab RibbonCat.sig)]
        (a :: b :: R) := ⟨rfl, rfl⟩
    have p₃ : IsPath (a :: b :: R) [(⟨[], .box (false, a, b), R⟩ : Slab RibbonCat.sig)]
        (b :: a :: R) := ⟨rfl, rfl⟩
    have q := isPath_claspsWord hR
    have p₂ : IsPath (a :: b :: R)
        ((crossingSlabs (claspsWord ps) (b :: R)).map (Slab.addLeft [a])) (a :: b :: R) :=
      q.addLeft (S := RibbonCat.sig) [a]
    have hshift : claspsWord ((selPos L).map fun j => (1, j + 1 + 1)) =
        shiftBy [a].length (claspsWord ps) := by
      rw [shiftBy_claspsWord _ ps fun x hx => (hR x hx).1, List.map_map]
      rfl
    have hW : crossingSlabs ([(0, true)] ++ claspsWord ((selPos L).map fun j => (1, j + 1 + 1)) ++
        [(0, false)]) (b :: a :: R) =
          [(⟨[], .box (true, b, a), R⟩ : Slab RibbonCat.sig)] ++
            (crossingSlabs (claspsWord ps) (b :: R)).map (Slab.addLeft [a]) ++
              [⟨[], .box (false, a, b), R⟩] := by
      have e1 : crossingSlabs [(0, true)] (b :: a :: R) = [⟨[], .box (true, b, a), R⟩] := rfl
      have e2 : permuteBy [(0, true)] (b :: a :: R) = [a] ++ b :: R := rfl
      have e3 : permuteBy (claspsWord ((selPos L).map fun j => (1, j + 1 + 1))) ([a] ++ b :: R) =
          [a] ++ b :: R := by rw [hshift, permuteBy_shiftBy, hperm]
      have e4 : crossingSlabs [(0, false)] ([a] ++ b :: R) =
          [⟨[], .box (false, a, b), R⟩] := rfl
      rw [crossingSlabs_append, crossingSlabs_append, permuteBy_append, e1, e2, e3, e4, hshift,
        crossingSlabs_append_left [a] _ _ hlt]
    have hmid := ofWord_selWord b L q
    have hpass : ofWord _ ((p₁.append p₂).append p₃) =
        (show ofList (b :: a :: R) ⟶ ofList (b :: a :: R) from
          pt b ◁ (pt a ◁ eqToHom (prodList_signBands L).symm) ≫
            passOne (pt b) (pt a) (selClasp (pt b) (signBands L)) ≫
              pt b ◁ (pt a ◁ eqToHom (prodList_signBands L))) := by
      rw [ofWord_append (p₁.append p₂) p₃, ofWord_append p₁ p₂, ofWord_headSlab,
        ofWord_headSlab, ofWord_map_addLeft [a] q p₂, hmid]
      have key : ∀ {X : RibbonCat} (e : prodList ((signBands L).map Prod.snd) = X)
          (f : pt b ⊗ prodList ((signBands L).map Prod.snd) ⟶
            pt b ⊗ prodList ((signBands L).map Prod.snd)),
          ((β_ (pt b) (pt a)).hom ▷ X ≫ (α_ (pt a) (pt b) X).hom ≫
            pt a ◁ (pt b ◁ eqToHom e.symm ≫ f ≫ pt b ◁ eqToHom e) ≫ (α_ (pt a) (pt b) X).inv) ≫
              (β_ (pt b) (pt a)).inv ▷ X =
            (α_ _ _ _).hom ≫ pt b ◁ (pt a ◁ eqToHom e.symm) ≫ passOne (pt b) (pt a) f ≫
              pt b ◁ (pt a ◁ eqToHom e) ≫ (α_ _ _ _).inv := by
        intro X e f
        subst e
        simp [passOne]
      have k := key (prodList_signBands L) (selClasp (pt b) (signBands L))
      rw [show crossPair true (pt b) (pt a) = (β_ (pt b) (pt a)).hom from if_pos rfl,
        show crossPair false (pt a) (pt b) = (β_ (pt b) (pt a)).inv from if_neg Bool.false_ne_true]
      refine Eq.trans ?_ (k.trans ?_)
      · exact congrArg (· ≫ _) (congrArg (_ ≫ ·)
          ((Category.id_comp _).trans (Category.comp_id _)).symm)
      · exact (Category.id_comp _).trans (congrArg (_ ≫ ·)
          (congrArg (_ ≫ ·) (Category.comp_id _)))
    -- the clasp with the first strand
    have hrest : ∀ h', ofWord (crossingSlabs (claspsWord ((selPos L).map fun j => (0, j + 1 + 1)))
        (b :: a :: R)) h' = ofWord _ ((p₁.append p₂).append p₃) := fun h' => by
      have hb : ∀ pq ∈ (selPos L).map (fun j => (0, j + 1 + 1)),
          pq.1 < pq.2 ∧ pq.2 < (b :: a :: R).length := fun pq hpq => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hpq
        have := lt_of_mem_selPos L j hj
        simp [R]; omega
      refine (ofWord_crossingSlabs_of_wordProd rfl (claspsWord_pure _ _ hb).2 ?_ ?_ h'
        (hW ▸ (p₁.append p₂).append p₃)).trans (ofWord_congr hW _ _)
      · intro c hc
        simp only [List.mem_append, List.mem_singleton, hshift, shiftBy, List.mem_map] at hc
        rcases hc with (rfl | ⟨d, hd, rfl⟩) | rfl
        · simp [R]
        · have := hlt d hd; simp at this ⊢; omega
        · simp [R]
      · have := wordProd_claspsWord_over (Braid.BraidGroup.σNat (b :: a :: R).length) 0
          ((selPos L).map fun j => j + 1 + 1) fun q hq => by
            obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq; omega
        simpa [List.map_map, Function.comp_def] using this
    cases σ
    · have e : (selPos ((false, a) :: L)).map (fun j => (0, j + 1)) =
          (selPos L).map fun j => (0, j + 1 + 1) := by simp [selPos, List.map_map, Function.comp_def]
      refine (ofWord_congr (by rw [e]; rfl) h _).trans
        ((hrest (by simpa [e, R] using h)).trans (hpass.trans ?_))
      exact congrArg₂ (· ≫ ·) (congrArg (pt b ◁ ·) (pt_whiskerLeft_eqToHom _ _ _))
        (congrArg₂ (· ≫ ·) rfl (congrArg (pt b ◁ ·) (pt_whiskerLeft_eqToHom _ _ _)))
    · have e : (selPos ((true, a) :: L)).map (fun j => (0, j + 1)) =
          (0, 1) :: (selPos L).map fun j => (0, j + 1 + 1) := by
        simp [selPos, List.map_map, Function.comp_def]
      have r₁ : IsPath (b :: a :: R)
          (crossingSlabs (claspAt 0 1) (b :: a :: R)) (b :: a :: R) := ⟨rfl, rfl, rfl⟩
      have r₂ := isPath_claspsWord (M := b :: a :: R)
        (ps := (selPos L).map fun j => (0, j + 1 + 1)) fun pq hpq => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hpq
          have := lt_of_mem_selPos L j hj
          simp [R]; omega
      have hS : crossingSlabs (claspsWord ((0, 1) :: (selPos L).map fun j => (0, j + 1 + 1)))
          (b :: a :: R) = crossingSlabs (claspAt 0 1) (b :: a :: R) ++
            crossingSlabs (claspsWord ((selPos L).map fun j => (0, j + 1 + 1))) (b :: a :: R) := by
        rw [claspsWord_cons, crossingSlabs_append]
        rfl
      refine (ofWord_congr (by rw [e]; exact hS) h (r₁.append r₂)).trans ?_
      rw [ofWord_append r₁ r₂, hrest r₂, hpass]
      have hclasp : ofWord _ r₁ = (show ofList (b :: a :: R) ⟶ ofList (b :: a :: R) from
          clasp false (pt b) (pt a) ▷ ofList R) := by
        have s₁ : IsPath (b :: a :: R) [(⟨[], .box (false, b, a), R⟩ : Slab RibbonCat.sig)]
            (a :: b :: R) := ⟨rfl, rfl⟩
        refine (ofWord_congr rfl r₁ (s₁.append p₃)).trans ((ofWord_append s₁ p₃).trans ?_)
        rw [ofWord_headSlab, ofWord_headSlab]
        exact (comp_whiskerRight _ _ _).symm
      rw [hclasp]
      have key : ∀ {X : RibbonCat} (e : prodList ((signBands L).map Prod.snd) = X)
          (f : pt b ⊗ (pt a ⊗ prodList ((signBands L).map Prod.snd)) ⟶
            pt b ⊗ (pt a ⊗ prodList ((signBands L).map Prod.snd))),
          ((α_ _ _ X).inv ≫ clasp false (pt b) (pt a) ▷ X ≫ (α_ _ _ X).hom) ≫
            pt b ◁ (pt a ◁ eqToHom e.symm) ≫ f ≫ pt b ◁ (pt a ◁ eqToHom e) =
          pt b ◁ (pt a ◁ eqToHom e.symm) ≫ ((α_ _ _ _).inv ≫ clasp false (pt b) (pt a) ▷ _ ≫
            (α_ _ _ _).hom ≫ f) ≫ pt b ◁ (pt a ◁ eqToHom e) := by
        intro X e f
        subst e
        simp
      refine (Eq.trans ?_ (key (prodList_signBands L)
        (passOne (pt b) (pt a) (selClasp (pt b) (signBands L))))).trans ?_
      · exact congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _)).symm
      · exact congrArg₂ (· ≫ ·) (congrArg (pt b ◁ ·) (pt_whiskerLeft_eqToHom _ _ _))
          (congrArg₂ (· ≫ ·) rfl (congrArg (pt b ◁ ·) (pt_whiskerLeft_eqToHom _ _ _)))

end FiniteTypeFoundations

end
