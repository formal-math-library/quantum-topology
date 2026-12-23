/-
Clasps carried to a selective hook.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.ClaspWords
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.SameClasses

/-!
# Carried clasps

Strands clasped with a variable on their right, each carried over those between, are an event
family, and at the band of some selected strands they are the clasps with each of these.

## Main results

* `FiniteTypeFoundations.exists_carriedFamily`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

namespace LinkedRings

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X Y Z : C}

/-- Families in succession at a band. -/
theorem cabledFamily_comp (F : ∀ a, X ⊗ a ⟶ Y ⊗ a) (G : ∀ a, Y ⊗ a ⟶ Z ⊗ a)
    (L : List (Bool × C)) :
    cabledFamily (fun a => F a ≫ G a) L = cabledFamily F L ≫ cabledFamily G L := by
  simp [cabledFamily]

/-- A morphism which does not see the band. -/
theorem cabledFamily_whiskerRight (f : X ⟶ Y) (L : List (Bool × C)) :
    cabledFamily (fun a => f ▷ a) L = f ▷ prodList (L.map Prod.snd) := by
  simp only [cabledFamily]
  calc _ = (X ◁ (sift L).hom ≫ f ▷ (prodList (selected L) ⊗ prodList (unselected L))) ≫
        Y ◁ (sift L).inv := by monoidal
    _ = _ := by
        rw [whisker_exchange, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
          Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- A family beside an object. -/
theorem cabledFamily_whiskerLeft (F : ∀ a, X ⊗ a ⟶ Y ⊗ a) (W : C) (L : List (Bool × C)) :
    cabledFamily (fun a => (α_ W X a).hom ≫ W ◁ F a ≫ (α_ W Y a).inv) L =
      (α_ W X _).hom ≫ W ◁ cabledFamily F L ≫ (α_ W Y _).inv := by
  simp only [cabledFamily]
  monoidal

end LinkedRings

variable {g f : ℕ} {v u : List Bool}

/-- The bands of signs at a word of signs. -/
private abbrev atSigns (l : List Bool) (L : List (Bool × Bool))
    (F : ∀ a, ofList l ⊗ a ⟶ ofList l ⊗ a) :
    ofList (l ++ L.map Prod.snd) ⟶ ofList (l ++ L.map Prod.snd) :=
  ofList l ◁ eqToHom (prodList_signBands L).symm ≫ cabledFamily F (signBands L) ≫
    ofList l ◁ eqToHom (prodList_signBands L)

private theorem atSigns_comp (l : List Bool) (L : List (Bool × Bool))
    (F G : ∀ a, ofList l ⊗ a ⟶ ofList l ⊗ a) :
    atSigns l L (fun a => F a ≫ G a) = atSigns l L F ≫ atSigns l L G := by
  simp only [atSigns, cabledFamily_comp]
  have key : ∀ {M M' : RibbonCat} (e : M = M') (x y : ofList l ⊗ M ⟶ ofList l ⊗ M),
      ofList l ◁ eqToHom e.symm ≫ (x ≫ y) ≫ ofList l ◁ eqToHom e =
        (ofList l ◁ eqToHom e.symm ≫ x ≫ ofList l ◁ eqToHom e) ≫
          ofList l ◁ eqToHom e.symm ≫ y ≫ ofList l ◁ eqToHom e := by
    rintro M M' rfl x y; simp
  exact key (prodList_signBands L) _ _

/-- **One strand clasped with a variable on its right.** -/
theorem exists_carriedClasp : ∀ (p : ℕ) (l : List Bool), p < l.length →
    ∃ F : ∀ a, ofList l ⊗ a ⟶ ofList l ⊗ a,
      (∀ (g f : ℕ) (v u : List Bool), IsEventFamily
        (fun φ : ofList v ⟶ ofList u => {x : CobordismClass g f | PresentsHom φ x}) F) ∧
      ∀ L : List (Bool × Bool), IsWordMap
        (crossingSlabs (claspsWord ((selPos L).map fun j => (p, l.length + j)))
          (l ++ L.map Prod.snd))
        (ofList l ◁ eqToHom (prodList_signBands L).symm ≫ cabledFamily F (signBands L) ≫
          ofList l ◁ eqToHom (prodList_signBands L))
  | p, [], h => absurd h (by simp)
  | 0, [b], _ => by
    refine ⟨fun a => clasp false (pt b) a, fun g f v u =>
      isEventFamily_clasp (RibbonCat.cup true) (cap' true) presentsHom_linkedPair' false _,
        fun L => ?_⟩
    have hb : ∀ pq ∈ (selPos L).map (fun j => (0, j + 1)),
        pq.1 < pq.2 ∧ pq.2 < (b :: L.map Prod.snd).length := fun pq hpq => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hpq
      have := lt_of_mem_selPos L j hj
      simp; omega
    have h := ofWord_selWord b L (isPath_claspsWord hb)
    refine ((?_ : IsWordMap _ _)).congr (W := crossingSlabs
      (claspsWord ((selPos L).map fun j => (0, j + 1))) (b :: L.map Prod.snd))
        (by simp [Nat.add_comm])
    refine ⟨isPath_claspsWord hb, Eq.trans ?_ h.symm⟩
    have key : cabledFamily (fun a => clasp false (pt b) a) (signBands L) =
        selClasp (pt b) (signBands L) := by
      rw [← sift_clasp]
      simp [cabledFamily]
    exact (congrArg (fun z => ofList [b] ◁ eqToHom (prodList_signBands L).symm ≫ z ≫
      ofList [b] ◁ eqToHom (prodList_signBands L)) key).trans rfl
  | p + 1, c :: l, h => by
    obtain ⟨F, hF, hW⟩ := exists_carriedClasp p l (by simpa using h)
    refine ⟨fun a => (α_ (pt c) (ofList l) a).hom ≫ pt c ◁ F a ≫ (α_ (pt c) (ofList l) a).inv,
      fun g f v u => (hF g f v u).whiskerLeft (pt c), fun L => ?_⟩
    have hb : ∀ pq ∈ (selPos L).map (fun j => (p, l.length + j)),
        pq.1 < pq.2 ∧ pq.2 < (l ++ L.map Prod.snd).length := fun pq hpq => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hpq
      have := lt_of_mem_selPos L j hj
      simp at h ⊢; omega
    obtain ⟨hp, he⟩ := (hW L).whiskerLeft [c]
    refine IsWordMap.congr (W := (crossingSlabs (claspsWord ((selPos L).map fun j =>
      (p, l.length + j))) (l ++ L.map Prod.snd)).map (Slab.addLeft [c])) ?_ ?_
    · refine ⟨hp, Eq.trans ?_ he⟩
      have key : ∀ {M M' : RibbonCat} (e : M = M') (x : ofList l ⊗ M ⟶ ofList l ⊗ M),
          (pt c ⊗ ofList l) ◁ eqToHom e.symm ≫
            ((α_ (pt c) (ofList l) M).hom ≫ pt c ◁ x ≫ (α_ (pt c) (ofList l) M).inv) ≫
              (pt c ⊗ ofList l) ◁ eqToHom e =
          (α_ (pt c) (ofList l) M').hom ≫
            pt c ◁ (ofList l ◁ eqToHom e.symm ≫ x ≫ ofList l ◁ eqToHom e) ≫
              (α_ (pt c) (ofList l) M').inv := by
        rintro M M' rfl x; simp
      refine (congrArg (fun z => _ ≫ z ≫ _) (cabledFamily_whiskerLeft F (pt c) (signBands L))).trans
        ?_
      exact (key (prodList_signBands L) _).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    · rw [← crossingSlabs_append_left [c] _ _ (claspsWord_pure _ _ hb).2, shiftBy_claspsWord _ _
        fun pq hpq => (hb pq hpq).1, List.map_map]
      simp [Function.comp_def, add_assoc, add_comm]
  | 0, b :: c :: l, _ => by
    obtain ⟨F, hF, hW⟩ := exists_carriedClasp 0 (b :: l) (by simp)
    let ov : ofList (b :: c :: l) ⟶ ofList (c :: b :: l) :=
      (β_ (pt b) (pt c)).hom ▷ ofList l
    let bk : ofList (c :: b :: l) ⟶ ofList (b :: c :: l) :=
      (β_ (pt b) (pt c)).inv ▷ ofList l
    refine ⟨fun a => ov ▷ a ≫ ((α_ (pt c) (ofList (b :: l)) a).hom ≫ pt c ◁ F a ≫
      (α_ (pt c) (ofList (b :: l)) a).inv) ≫ bk ▷ a, fun g f v u =>
        (isEventFamily_whiskerRight ov).comp
          (((hF g f v u).whiskerLeft (pt c)).comp (isEventFamily_whiskerRight bk)),
      fun L => ?_⟩
    set M := L.map Prod.snd with hM
    have hcab := (cabledFamily_comp _ _ (signBands L)).trans (congrArg₂ (· ≫ ·)
      (cabledFamily_whiskerRight ov (signBands L)) ((cabledFamily_comp _ _ _).trans
        (congrArg₂ (· ≫ ·) (cabledFamily_whiskerLeft F (pt c) (signBands L))
          (cabledFamily_whiskerRight bk (signBands L)))))
    obtain ⟨hp, he⟩ := (hW L).whiskerLeft [c]
    have hb : ∀ pq ∈ (selPos L).map (fun j => (0, l.length + 1 + j)),
        pq.1 < pq.2 ∧ pq.2 < (b :: (l ++ M)).length := fun pq hpq => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hpq
      have := lt_of_mem_selPos L j hj
      simp [M]; omega
    have p₁ : IsPath (b :: c :: (l ++ M))
        [(⟨[], .box (true, b, c), l ++ M⟩ : Slab RibbonCat.sig)] (c :: b :: (l ++ M)) := ⟨rfl, rfl⟩
    have p₃ : IsPath (c :: b :: (l ++ M))
        [(⟨[], .box (false, c, b), l ++ M⟩ : Slab RibbonCat.sig)] (b :: c :: (l ++ M)) := ⟨rfl, rfl⟩
    have head : ∀ (q : Bool) (x y : Bool) (h : IsPath (x :: y :: (l ++ M))
        [(⟨[], .box (q, x, y), l ++ M⟩ : Slab RibbonCat.sig)] (y :: x :: (l ++ M))),
        ofWord _ h = (crossPair q (pt x) (pt y) ▷ ofList l) ▷ ofList M := fun q x y h => by
      have hc : crossPair q (pt x) (pt y) = proj.map (Autonomous.WordCat.genHom
          (S := RibbonCat.sig) (.box (q, x, y))) := by
        cases q <;> simp [crossPair, braiding_pt_pt] <;> rfl
      refine (ofWord_singleton [] (.box (q, x, y)) (l ++ M) h).trans ?_
      rw [hc]
      refine (id_whiskerLeft _).trans ?_
      simp
      rfl
    have hmid : IsWordMap ((crossingSlabs
        (claspsWord ((selPos L).map fun j => (0, l.length + 1 + j))) (b :: (l ++ M))).map
          (Slab.addLeft [c])) (X := c :: b :: (l ++ M)) (Y := c :: b :: (l ++ M))
        ((α_ (pt c) (ofList (b :: l)) (ofList M)).hom ≫ pt c ◁ atSigns (b :: l) L F ≫
          (α_ (pt c) (ofList (b :: l)) (ofList M)).inv) :=
      ⟨hp, ((Category.id_comp _).trans (Category.comp_id _)).trans he⟩
    have h := (IsWordMap.comp ⟨p₁, (head true b c p₁).symm⟩
      (hmid.comp ⟨p₃, (head false c b p₃).symm⟩))
    obtain ⟨hA, hA'⟩ := h
    have hφ : ∀ {M' : RibbonCat} (e : prodList ((signBands L).map Prod.snd) = M'),
        ofList (b :: c :: l) ◁ eqToHom e.symm ≫
          (ov ▷ _ ≫ ((α_ (pt c) (ofList (b :: l)) _).hom ≫ pt c ◁ cabledFamily F (signBands L) ≫
            (α_ (pt c) (ofList (b :: l)) _).inv) ≫ bk ▷ _) ≫
          ofList (b :: c :: l) ◁ eqToHom e =
        ov ▷ M' ≫ ((α_ (pt c) (ofList (b :: l)) M').hom ≫
          pt c ◁ (ofList (b :: l) ◁ eqToHom e.symm ≫ cabledFamily F (signBands L) ≫
            ofList (b :: l) ◁ eqToHom e) ≫ (α_ (pt c) (ofList (b :: l)) M').inv) ≫ bk ▷ M' := by
      rintro M' rfl; simp
    have hnew : ∀ pq ∈ (selPos L).map (fun j => (0, (b :: c :: l).length + j)),
        pq.1 < pq.2 ∧ pq.2 < (b :: c :: (l ++ M)).length := fun pq hpq => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hpq
      have := lt_of_mem_selPos L j hj
      simp [M]; omega
    refine ⟨isPath_claspsWord hnew, ((congrArg (fun z => _ ≫ z ≫ _) hcab).trans
      (hφ (prodList_signBands L))).trans ?_⟩
    refine Eq.trans ?_ (hA'.trans (Eq.symm ?_))
    · rfl
    -- the clasps are carried over the first strand
    have hshift : claspsWord ((selPos L).map fun j => (1, l.length + 2 + j)) =
        shiftBy [c].length (claspsWord ((selPos L).map fun j => (0, l.length + 1 + j))) := by
      rw [shiftBy_claspsWord _ _ fun x hx => (hb x hx).1, List.map_map]
      simp [Function.comp_def, add_comm, add_left_comm]
    obtain ⟨hperm, hlt⟩ := claspsWord_pure _ _ hb
    have hS : crossingSlabs ([(0, true)] ++ claspsWord ((selPos L).map fun j => (1, l.length + 2 + j))
        ++ [(0, false)]) (b :: c :: (l ++ M)) =
          [(⟨[], .box (true, b, c), l ++ M⟩ : Slab RibbonCat.sig)] ++
            ((crossingSlabs (claspsWord ((selPos L).map fun j => (0, l.length + 1 + j)))
              (b :: (l ++ M))).map (Slab.addLeft [c]) ++ [⟨[], .box (false, c, b), l ++ M⟩]) := by
      rw [crossingSlabs_append, crossingSlabs_append, permuteBy_append, hshift,
        show permuteBy [(0, true)] (b :: c :: (l ++ M)) = [c] ++ b :: (l ++ M) from rfl,
        permuteBy_shiftBy, hperm, crossingSlabs_append_left [c] _ _ hlt, List.append_assoc]
      rfl
    refine (ofWord_crossingSlabs_of_wordProd rfl (claspsWord_pure _ _ hnew).2 ?_ ?_
      (isPath_claspsWord hnew) (hS ▸ hA)).trans (ofWord_congr hS _ _)
    · intro x hx
      simp only [List.mem_append, List.mem_singleton, hshift, shiftBy, List.mem_map] at hx
      rcases hx with (rfl | ⟨d, hd, rfl⟩) | rfl
      · simp
      · have := hlt d hd; simp at this ⊢; omega
      · simp
    · have := wordProd_claspsWord_over (Braid.BraidGroup.σNat (b :: c :: (l ++ M)).length) 0
        ((selPos L).map fun j => (b :: c :: l).length + j) fun q hq => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq; simp; omega
      simpa [List.map_map, Function.comp_def, add_assoc] using this

/-- **Strands clasped with a variable on their right**, in succession: an event family, which at
the band of selected strands is their clasps with each of these. -/
theorem exists_carriedFamily (l : List Bool) : ∀ ps : List ℕ, (∀ p ∈ ps, p < l.length) →
    ∃ F : ∀ a, ofList l ⊗ a ⟶ ofList l ⊗ a,
      (∀ (g f : ℕ) (v u : List Bool), IsEventFamily
        (fun φ : ofList v ⟶ ofList u => {x : CobordismClass g f | PresentsHom φ x}) F) ∧
      IsWordMap (crossingSlabs (claspsWord (ps.map fun p => (p, l.length))) (l ++ [true]))
        (X := l ++ [true]) (Y := l ++ [true]) (F (pt true)) ∧
      ∀ L : List (Bool × Bool), IsWordMap
        (crossingSlabs
          (claspsWord (ps.flatMap fun p => (selPos L).map fun j => (p, l.length + j)))
          (l ++ L.map Prod.snd))
        (ofList l ◁ eqToHom (prodList_signBands L).symm ≫ cabledFamily F (signBands L) ≫
          ofList l ◁ eqToHom (prodList_signBands L)) := by
  intro ps hps
  suffices ∃ F : ∀ a, ofList l ⊗ a ⟶ ofList l ⊗ a,
      (∀ (g f : ℕ) (v u : List Bool), IsEventFamily
        (fun φ : ofList v ⟶ ofList u => {x : CobordismClass g f | PresentsHom φ x}) F) ∧
      ∀ L : List (Bool × Bool), IsWordMap
        (crossingSlabs
          (claspsWord (ps.flatMap fun p => (selPos L).map fun j => (p, l.length + j)))
          (l ++ L.map Prod.snd)) (atSigns l L F) by
    obtain ⟨F, hF, hW⟩ := this
    refine ⟨F, hF, ?_, hW⟩
    obtain ⟨W, hW₀, e⟩ := exists_ofWord_eq (v := l ++ [true]) (u := l ++ [true]) (F (pt true))
    have h1 : IsWordMap W (X := l ++ [true]) (Y := l ++ [true]) (F (pt true)) := ⟨hW₀, e.symm⟩
    have hat : IsWordMap W (atSigns l [(true, true)] F) := by
      refine (((IsWordMap.eqToHom (X := [true]) (Y := [true])).whiskerLeft l).comp
        ((((IsWordMap.id (X := [true])).whiskerLeft l).comp
          (IsWordMap.assoc_inv.comp ((h1.whiskerRight []).comp (IsWordMap.assoc_hom.comp
            ((IsWordMap.id (X := [true])).whiskerLeft l))))).comp
              ((IsWordMap.eqToHom (X := [true]) (Y := [true])).whiskerLeft l))).congr ?_
      simp
      exact List.map_id'' (fun s => by simp [Slab.addRight]) W
    obtain ⟨_, h', e'⟩ := hat.wordEq ((hW [(true, true)]).congr
      (W' := crossingSlabs (claspsWord (ps.map fun p => (p, l.length))) (l ++ [true]))
        (by simp [selPos, List.map_eq_flatMap]))
    exact ⟨h', e.symm.trans e'⟩
  induction ps with
  | nil =>
    refine ⟨fun a => 𝟙 (ofList l) ▷ a, fun _ _ _ _ => isEventFamily_whiskerRight _, fun L => ?_⟩
    show IsWordMap [] _
    refine ⟨rfl, ?_⟩
    refine (congrArg (fun z => _ ≫ z ≫ _) (cabledFamily_whiskerRight (𝟙 (ofList l)) _)).trans ?_
    have key : ∀ {M M' : RibbonCat} (e : M = M'),
        ofList l ◁ eqToHom e.symm ≫ 𝟙 (ofList l) ▷ M ≫ ofList l ◁ eqToHom e =
          𝟙 (ofList l ⊗ M') := by
      rintro M M' rfl; simp
    exact (key (prodList_signBands L)).trans rfl
  | cons p ps ih =>
    obtain ⟨F, hF, hW⟩ := exists_carriedClasp p l (hps p List.mem_cons_self)
    obtain ⟨G, hG, hV⟩ := ih fun q hq => hps q (List.mem_cons_of_mem _ hq)
    refine ⟨fun a => F a ≫ G a, fun g f v u => (hF g f v u).comp (hG g f v u), fun L => ?_⟩
    rw [atSigns_comp]
    refine ((hW L).comp (hV L)).congr ?_
    rw [List.flatMap_cons, crossingSlabs_claspsWord_append]
    intro pq hpq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hpq
    have := lt_of_mem_selPos L j hj
    have := hps p List.mem_cons_self
    simp; omega

end FiniteTypeFoundations

end
