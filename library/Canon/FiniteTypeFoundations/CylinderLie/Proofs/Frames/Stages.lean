/-
An arc shared by two stacked plats.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.Carried
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.ClaspLine

/-!
# Stages of stacked plats

An arc from below which is clasped with strands on its left is met by an arc from above, whose
other leg is clasped with some strands on the right.  The classes are those of the clasps of each
strand on the left with each of the selected strands on the right.

## Main results

* `FiniteTypeFoundations.sameClasses_stage`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

namespace LinkedRings

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {s s' X Y : C}

/-- A selective hook on a family, without coherences left implicit. -/
private theorem hook_eq (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C) (r : X ⊗ s ⟶ Y ⊗ s) {Z : C}
    (sc : s' ⊗ Z ⟶ s' ⊗ Z) :
    X ◁ ((λ_ Z).inv ≫ η ▷ Z) ⊗≫ r ▷ (s' ⊗ Z) ⊗≫ Y ◁ (claspArcs η ev ▷ Z ≫
        ((α_ s s' Z).hom ≫ s ◁ sc ≫ (α_ s s' Z).inv ≫ ev ▷ Z ≫ (λ_ Z).hom)) =
      X ◁ ((λ_ Z).inv ≫ η ▷ Z) ≫ X ◁ (α_ s s' Z).hom ≫ (α_ X s _).inv ≫ r ▷ (s' ⊗ Z) ≫
        (α_ Y s _).hom ≫ Y ◁ (α_ s s' Z).inv ≫ Y ◁ (claspArcs η ev ▷ Z) ≫
          Y ◁ (α_ s s' Z).hom ≫ Y ◁ (s ◁ sc) ≫ Y ◁ (α_ s s' Z).inv ≫
            Y ◁ (ev ▷ Z ≫ (λ_ Z).hom) := by
  monoidal

end LinkedRings

/-- **An arc shared by two plats**: the strands clasped with it from the left are clasped with
each of the strands selected on the right, the nearer first. -/
theorem sameClasses_stage (l : List Bool) (L : List (Bool × Bool)) (ps : List ℕ)
    (hps : ∀ p ∈ ps, p < l.length) :
    SameClasses (l ++ L.map Prod.snd) (l ++ L.map Prod.snd)
      ([(⟨l, .cup true, L.map Prod.snd⟩ : Slab RibbonCat.sig)] ++
        crossingSlabs (claspsWord (ps.map fun p => (p, l.length)))
          (l ++ [true, false] ++ L.map Prod.snd) ++
        ((claspSlabs 1).map (Slab.addRight (L.map Prod.snd))).map (Slab.addLeft l) ++
        crossingSlabs (claspsWord ((selPos L).map fun j => (l.length + 1, l.length + 2 + j)))
          (l ++ [true, false] ++ L.map Prod.snd) ++
        [⟨l, .cap false, L.map Prod.snd⟩])
      (crossingSlabs (claspsWord (ps.flatMap fun p => (selPos L).map fun j => (p, l.length + j)))
        (l ++ L.map Prod.snd)) := by
  set M := L.map Prod.snd with hM
  obtain ⟨F, hF, hs, hP⟩ := exists_carriedFamily l ps hps
  have hb : ∀ pq ∈ (selPos L).map (fun j => (0, j + 1)),
      pq.1 < pq.2 ∧ pq.2 < (false :: M).length := fun pq hpq => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hpq
    have := lt_of_mem_selPos L j hj
    simp [M]; omega
  let sc : ofList (false :: M) ⟶ ofList (false :: M) :=
    pt false ◁ eqToHom (prodList_signBands L).symm ≫ selClasp (pt false) (signBands L) ≫
      pt false ◁ eqToHom (prodList_signBands L)
  have hsc : IsWordMap (crossingSlabs (claspsWord ((selPos L).map fun j => (0, j + 1)))
      (false :: M)) sc :=
    ⟨isPath_claspsWord hb, (ofWord_selWord false L _).symm⟩
  let left : ofList (l ++ M) ⟶ ofList (l ++ M) :=
    ofList l ◁ ((λ_ (ofList M)).inv ≫ RibbonCat.cup true ▷ ofList M) ≫
      ofList l ◁ (α_ (pt true) (pt false) (ofList M)).hom ≫ (α_ (ofList l) (pt true) _).inv ≫
        F (pt true) ▷ (pt false ⊗ ofList M) ≫ (α_ (ofList l) (pt true) _).hom ≫
          ofList l ◁ (α_ (pt true) (pt false) (ofList M)).inv ≫
            ofList l ◁ (claspArcs (RibbonCat.cup true) (cap' true) ▷ ofList M) ≫
              ofList l ◁ (α_ (pt true) (pt false) (ofList M)).hom ≫
                ofList l ◁ (pt true ◁ sc) ≫
                  ofList l ◁ (α_ (pt true) (pt false) (ofList M)).inv ≫
                    ofList l ◁ (cap' true ▷ ofList M ≫ (λ_ (ofList M)).hom)
  -- the word of the left side
  have hcup : IsWordMap [(⟨[], .cup true, []⟩ : Slab RibbonCat.sig)] (X := [])
      (Y := [true, false]) (RibbonCat.cup true) :=
    ⟨⟨rfl, rfl⟩, (ofWord_singleton_nil (.cup true) _).symm⟩
  have hcap : IsWordMap [(⟨[], .cap false, []⟩ : Slab RibbonCat.sig)] (X := [true, false])
      (Y := []) (cap' true) :=
    ⟨⟨rfl, rfl⟩, (ofWord_singleton_nil (.cap false) _).symm⟩
  have hclasp : IsWordMap (claspSlabs 1) (X := [true, false]) (Y := [true, false])
      (claspArcs (RibbonCat.cup true) (cap' true)) :=
    ⟨isPath_claspSlabs_one, ofWord_claspSlabs_one.symm⟩
  have hlam : IsWordMap [] (X := M) (Y := [] ++ M) (λ_ (ofList M)).inv := ⟨rfl, rfl⟩
  have hlam' : IsWordMap [] (X := [] ++ M) (Y := M) (λ_ (ofList M)).hom := ⟨rfl, rfl⟩
  have hα : IsWordMap [] (X := [true, false] ++ M) (Y := [true] ++ ([false] ++ M))
      (α_ (pt true) (pt false) (ofList M)).hom := IsWordMap.assoc_hom
  have hα' : IsWordMap [] (X := [true] ++ ([false] ++ M)) (Y := [true, false] ++ M)
      (α_ (pt true) (pt false) (ofList M)).inv := IsWordMap.assoc_inv
  have hleft := ((hlam.comp (hcup.whiskerRight M)).whiskerLeft l).comp ((hα.whiskerLeft l).comp
    (IsWordMap.assoc_inv.comp ((hs.whiskerRight (false :: M)).comp (IsWordMap.assoc_hom.comp
      ((hα'.whiskerLeft l).comp (((hclasp.whiskerRight M).whiskerLeft l).comp
        ((hα.whiskerLeft l).comp (((hsc.whiskerLeft [true]).whiskerLeft l).comp
          ((hα'.whiskerLeft l).comp
            (((hcap.whiskerRight M).comp hlam').whiskerLeft l))))))))))
  refine Eq.mp (congrArg (fun W => SameClasses (l ++ M) (l ++ M) W _) ?_)
    (IsWordMap.sameClasses (φ := left) hleft (hP L) fun g f v u => ?_)
  · -- the slabs
    have hl : ∀ pq ∈ ps.map (fun p => (p, l.length)),
        pq.1 < pq.2 ∧ pq.2 < (l ++ [true]).length := fun pq hpq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hpq
      have := hps p hp
      simp; omega
    have e₁ : (crossingSlabs (claspsWord (ps.map fun p => (p, l.length))) (l ++ [true])).map
        (Slab.addRight (false :: M)) =
          crossingSlabs (claspsWord (ps.map fun p => (p, l.length))) (l ++ [true, false] ++ M) := by
      rw [← (crossingSlabs_append_right (false :: M) _ _ (claspsWord_pure _ _ hl).2).1]
      simp
    have e₂ : ((crossingSlabs (claspsWord ((selPos L).map fun j => (0, j + 1))) (false :: M)).map
        (Slab.addLeft [true])).map (Slab.addLeft l) =
          crossingSlabs (claspsWord ((selPos L).map fun j => (l.length + 1, l.length + 2 + j)))
            (l ++ [true, false] ++ M) := by
      have e : (crossingSlabs (claspsWord ((selPos L).map fun j => (0, j + 1))) (false :: M)).map
          (Slab.addLeft (l ++ [true])) =
          crossingSlabs (claspsWord ((selPos L).map fun j => (l.length + 1, l.length + 2 + j)))
            (l ++ [true] ++ false :: M) := by
        rw [← crossingSlabs_append_left _ _ _ (claspsWord_pure _ _ hb).2,
          shiftBy_claspsWord _ _ fun x hx => (hb x hx).1, List.map_map]
        simp [Function.comp_def, add_comm, add_left_comm]
      rw [List.map_map, show (Slab.addLeft l ∘ Slab.addLeft [true] :
        Slab RibbonCat.sig → Slab RibbonCat.sig) = Slab.addLeft (l ++ [true]) from
          funext fun x => by simp [Slab.addLeft], e]
      simp
    simp only [List.map_nil, List.nil_append, List.map_append, List.append_assoc, e₁, e₂]
    simp [List.map_map, Slab.addLeft, Slab.addRight]
  · have h := (((hF g f v u).selHook (RibbonCat.cup true) (cap' true) presentsHom_linkedPair'
      (signBands L)).comp_left (ofList l ◁ eqToHom (prodList_signBands L).symm)).comp_right
        (ofList l ◁ eqToHom (prodList_signBands L))
    refine (SlotEq.of_eq ?_).trans (h.trans (.of_eq ?_))
    · have key : ∀ {Z : RibbonCat} (e : prodList ((signBands L).map Prod.snd) = Z),
          (ofList l ◁ eqToHom e.symm ≫
            (ofList l ◁ ((λ_ _).inv ≫ RibbonCat.cup true ▷ _) ⊗≫
              F (pt true) ▷ (pt (!true) ⊗ prodList ((signBands L).map Prod.snd)) ⊗≫
                ofList l ◁ (claspArcs (RibbonCat.cup true) (cap' true) ▷ _ ≫
                  LinkedRings.selHook (cap' true) (signBands L)))) ≫
              ofList l ◁ eqToHom e =
          ofList l ◁ ((λ_ Z).inv ≫ RibbonCat.cup true ▷ Z) ≫
            ofList l ◁ (α_ (pt true) (pt (!true)) Z).hom ≫ (α_ (ofList l) (pt true) _).inv ≫
              F (pt true) ▷ (pt (!true) ⊗ Z) ≫ (α_ (ofList l) (pt true) _).hom ≫
                ofList l ◁ (α_ (pt true) (pt (!true)) Z).inv ≫
                  ofList l ◁ (claspArcs (RibbonCat.cup true) (cap' true) ▷ Z) ≫
                    ofList l ◁ (α_ (pt true) (pt (!true)) Z).hom ≫
                      ofList l ◁ (pt true ◁ (pt (!true) ◁ eqToHom e.symm ≫
                        selClasp (pt (!true)) (signBands L) ≫ pt (!true) ◁ eqToHom e)) ≫
                        ofList l ◁ (α_ (pt true) (pt (!true)) Z).inv ≫
                          ofList l ◁ (cap' true ▷ Z ≫ (λ_ Z).hom) := by
        rintro Z rfl
        simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp,
          Category.comp_id, LinkedRings.selHook]
        exact hook_eq (RibbonCat.cup true) (cap' true) (F (pt true)) _
      exact (key (prodList_signBands L)).symm
    · simp only [Category.assoc]
      rfl

end FiniteTypeFoundations

end
