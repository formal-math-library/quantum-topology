/-
A frame as a plat on the legs of its leaves.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Bridge
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WordMaps
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.PlatParts
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FrameBraid
import Canon.Lemmas.Tangle.Ribbon.Realisation
import Canon.Lemmas.Tangle.Ribbon.TwistBlock

/-!
# A frame as a plat of its leaves

The word of a frame has the leaves between the bottom arcs of the product and the cups of its top
arcs.  With the cups carried to the left of the leaves it is a plat: the bands are the legs of the
bottom arcs and of the cups, the braid is a conjugate of the braid of the frame, and the leaves are
closed by caps with their framings.

## Main definitions

* `FiniteTypeFoundations.CylinderLie.carryCups`, `legsLastBraid`, `frameLegsBraid`: the conjugate
  of the braid.
* `FiniteTypeFoundations.CylinderLie.frameBands`, `frameEnds`, `frameTops`, `framedCap`, `frameCap`.

## Main results

* `FiniteTypeFoundations.CylinderLie.capBody_platSlabs`, `capBody_frame`: the word of a plat with
  framings on the leaves, as of a frame, is the plat of the leaves.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open Autonomous.WordCat (Slab IsPath)
open Braid.BraidGroup (σNat)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

section Strict

/-! ### The structure isomorphisms of rows of strands are equalities -/

variable {s s' : RibbonCat}

/-- The product of objects is strictly associative. -/
theorem associator_eq (u v w : RibbonCat) : (u ⊗ v) ⊗ w = u ⊗ (v ⊗ w) :=
  List.append_assoc u v w

theorem associator_inv_eq (u v w : RibbonCat) :
    (α_ u v w).inv = eqToHom (associator_eq u v w).symm := by
  rw [← cancel_epi (α_ u v w).hom, Iso.hom_inv_id, associator_hom_eq, eqToHom_trans]
  rfl

theorem tensorUnit_eq (X : RibbonCat) : X ⊗ 𝟙_ RibbonCat = X := List.append_nil X

theorem rightUnitor_inv_eq (X : RibbonCat) : (ρ_ X).inv = eqToHom (tensorUnit_eq X).symm := by
  rw [← cancel_epi (ρ_ X).hom, Iso.hom_inv_id, rightUnitor_hom_eq, eqToHom_trans]
  rfl

/-- A morphism beside no bands. -/
theorem whiskerRight_prodList_nil {X Y : RibbonCat} (f : X ⟶ Y) :
    f ▷ prodList ([] : List RibbonCat) =
      eqToHom (show X ⊗ prodList ([] : List RibbonCat) = X from tensorUnit_eq X) ≫ f ≫
        eqToHom (show Y = Y ⊗ prodList ([] : List RibbonCat) from (tensorUnit_eq Y).symm) := by
  have h := whiskerRight_id f
  rw [rightUnitor_hom_eq, rightUnitor_inv_eq] at h
  exact h

/-- The product of two lists of bands is that of one list. -/
theorem prodList_append : ∀ L R : List RibbonCat,
    prodList L ⊗ prodList R = prodList (L ++ R)
  | [], _ => rfl
  | a :: L, R => (associator_eq a (prodList L) (prodList R)).trans
      (congrArg (a ⊗ ·) (prodList_append L R))

theorem appendIso_hom : ∀ L R : List RibbonCat,
    (appendIso L R).hom = eqToHom (prodList_append L R)
  | [], _ => leftUnitor_hom_eq _
  | a :: L, R => by
    show (α_ a (prodList L) (prodList R)).hom ≫ a ◁ (appendIso L R).hom = _
    rw [appendIso_hom L R, associator_hom_eq, whiskerLeft_eqToHom]
    exact eqToHom_trans _ _

theorem appendIso_inv (L R : List RibbonCat) :
    (appendIso L R).inv = eqToHom (prodList_append L R).symm := by
  rw [← cancel_epi (appendIso L R).hom, Iso.hom_inv_id, appendIso_hom, eqToHom_trans]
  rfl

/-- The product of the legs of arcs is the row of arcs. -/
theorem prodList_legsList (s s' : RibbonCat) : ∀ n,
    prodList (legsList s s' n) = arcsObj s s' n
  | 0 => rfl
  | n + 1 => (congrArg (fun A => s ⊗ (s' ⊗ A)) (prodList_legsList s s' n)).trans
      (associator_eq s s' (arcsObj s s' n)).symm

theorem legsIso_hom : ∀ n, (legsIso s s' n).hom = eqToHom (prodList_legsList s s' n)
  | 0 => rfl
  | n + 1 => by
    show s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' (arcsObj s s' n)).inv = _
    have e : (α_ s s' (arcsObj s s' n)).inv = eqToHom (associator_eq s s' (arcsObj s s' n)).symm := by
      rw [← cancel_epi (α_ s s' (arcsObj s s' n)).hom, Iso.hom_inv_id, associator_hom_eq]
      rw [eqToHom_trans]; rfl
    rw [legsIso_hom n, e, whiskerLeft_eqToHom, whiskerLeft_eqToHom]
    exact eqToHom_trans _ _

theorem legsIso_inv (n : ℕ) :
    (legsIso s s' n).inv = eqToHom (prodList_legsList s s' n).symm := by
  rw [← cancel_epi (legsIso s s' n).hom, Iso.hom_inv_id, legsIso_hom, eqToHom_trans]
  rfl

/-- The row of arcs of signs `+ -` is the object of their signs. -/
theorem arcsObj_eq_ofList : ∀ n, arcsObj (pt true) (pt false) n = ofList (pairSigns n)
  | 0 => rfl
  | n + 1 => congrArg ((pt true ⊗ pt false) ⊗ ·) (arcsObj_eq_ofList n)

theorem arcsIso_hom : ∀ n, (arcsIso n).hom = eqToHom (arcsObj_eq_ofList n)
  | 0 => rfl
  | n + 1 => by
    show (pt true ⊗ pt false) ◁ (arcsIso n).hom = _
    rw [arcsIso_hom n, whiskerLeft_eqToHom]
    rfl

theorem arcsIso_inv (n : ℕ) : (arcsIso n).inv = eqToHom (arcsObj_eq_ofList n).symm := by
  rw [← cancel_epi (arcsIso n).hom, Iso.hom_inv_id, arcsIso_hom, eqToHom_trans]
  rfl

/-- The legs of arcs of signs `+ -` are their strands. -/
theorem legsList_eq_map : ∀ n, legsList (pt true) (pt false) n = (pairSigns n).map pt
  | 0 => rfl
  | n + 1 => by
    rw [legsList, legsList_eq_map n]
    rfl

end Strict

section Bands

variable {C : Type*} [Category C] [MonoidalCategory C]

namespace LinkedRings.BandMap

/-- The morphisms of two lists. -/
def append : ∀ {L M L' M' : List C}, BandMap L M → BandMap L' M' →
    BandMap (L ++ L') (M ++ M')
  | _, _, _, _, .nil, r' => r'
  | _, _, _, _, .cons f r, r' => .cons f (append r r')

theorem hom_append : ∀ {L M L' M' : List C} (r : BandMap L M) (r' : BandMap L' M'),
    (appendIso L L').hom ≫ (r.append r').hom = (r.hom ⊗ₘ r'.hom) ≫ (appendIso M M').hom
  | _, _, L', M', .nil, r' => by
    show (λ_ (prodList L')).hom ≫ r'.hom = (𝟙 (𝟙_ C) ⊗ₘ r'.hom) ≫ (λ_ (prodList M')).hom
    rw [id_tensorHom, leftUnitor_naturality]
  | _, _, L', M', .cons (a := a) (b := b) (L := L) (M := M) f r, r' => by
    show ((α_ a (prodList L) (prodList L')).hom ≫ a ◁ (appendIso L L').hom) ≫
        (f ⊗ₘ (r.append r').hom) = ((f ⊗ₘ r.hom) ⊗ₘ r'.hom) ≫
      (α_ b (prodList M) (prodList M')).hom ≫ b ◁ (appendIso M M').hom
    rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      hom_append r r', associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id]

end LinkedRings.BandMap

/-- An endomorphism of the first leg of each arc, as morphisms of the legs. -/
def legTwists {s s' : C} : ∀ {n}, (Fin n → (s ⟶ s)) →
    BandMap (legsList s s' n) (legsList s s' n)
  | 0, _ => .nil
  | _ + 1, θ => .cons (θ 0) (.cons (𝟙 s') (legTwists fun i => θ i.succ))

/-- An endomorphism of the first leg of each arc, on the row of arcs. -/
def arcTwists {s s' : C} : ∀ {n}, (Fin n → (s ⟶ s)) → (arcsObj s s' n ⟶ arcsObj s s' n)
  | 0, _ => 𝟙 _
  | _ + 1, θ => θ 0 ▷ s' ⊗ₘ arcTwists fun i => θ i.succ

theorem legTwists_hom {s s' : C} : ∀ {n} (θ : Fin n → (s ⟶ s)),
    (legTwists (s' := s') θ).hom ≫ (legsIso s s' n).hom = (legsIso s s' n).hom ≫ arcTwists θ
  | 0, _ => rfl
  | n + 1, θ => by
    show (θ 0 ⊗ₘ (𝟙 s' ⊗ₘ (legTwists fun i => θ i.succ).hom)) ≫
        (s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' _).inv) =
      (s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' _).inv) ≫
        (θ 0 ▷ s' ⊗ₘ arcTwists fun i => θ i.succ)
    rw [Category.assoc, ← tensorHom_id (θ 0), ← associator_inv_naturality, ← id_tensorHom,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, legTwists_hom]
    simp

/-- Caps after endomorphisms of the first legs. -/
theorem capsList_twists {s s' : C} : ∀ {n} (θ : Fin n → (s ⟶ s))
    (κ : Fin n → (s ⊗ s' ⟶ 𝟙_ C)),
    capsList (fun i => θ i ▷ s' ≫ κ i) = arcTwists θ ≫ capsList κ
  | 0, _, _ => (Category.comp_id _).symm
  | n + 1, θ, κ => by
    show (θ 0 ▷ s' ≫ κ 0 ⊗ₘ capsList fun i : Fin n => θ i.succ ▷ s' ≫ κ i.succ) ≫ _ =
      (θ 0 ▷ s' ⊗ₘ arcTwists fun i => θ i.succ) ≫ (κ 0 ⊗ₘ capsList fun i => κ i.succ) ≫ _
    rw [capsList_twists, ← tensorHom_comp_tensorHom, Category.assoc]

/-- A block carried past one which is capped, between a cup and caps. -/
theorem cup_carry_caps {b a c : C} [BraidedCategory C] (η : 𝟙_ C ⟶ c) (κb : b ⟶ 𝟙_ C)
    (κa : a ⟶ 𝟙_ C) (F : (b ⊗ a) ⊗ c ⟶ (b ⊗ a) ⊗ c) :
    ((ρ_ b).inv ≫ b ◁ η) ▷ a ≫ (α_ b c a).hom ≫ b ◁ (β_ c a).hom ≫ (α_ b a c).inv ≫ F ≫
        (α_ b a c).hom ≫ b ◁ (β_ c a).inv ≫ (α_ b c a).inv ≫
          ((κb ▷ c ≫ (λ_ c).hom) ⊗ₘ κa) ≫ (ρ_ c).hom =
      (ρ_ (b ⊗ a)).inv ≫ (b ⊗ a) ◁ η ≫ F ≫ ((κb ⊗ₘ κa) ≫ (λ_ (𝟙_ C)).hom) ▷ c ≫ (λ_ c).hom := by
  have bot : ((ρ_ b).inv ≫ b ◁ η) ▷ a ≫ (α_ b c a).hom ≫ b ◁ (β_ c a).hom ≫ (α_ b a c).inv =
      (ρ_ (b ⊗ a)).inv ≫ (b ⊗ a) ◁ η := by
    calc _ = 𝟙 _ ⊗≫ b ◁ (η ▷ a ≫ (β_ c a).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [BraidedCategory.braiding_naturality_left]; simp; monoidal
  have top : (α_ b a c).hom ≫ b ◁ (β_ c a).inv ≫ (α_ b c a).inv ≫
        ((κb ▷ c ≫ (λ_ c).hom) ⊗ₘ κa) ≫ (ρ_ c).hom =
      ((κb ⊗ₘ κa) ≫ (λ_ (𝟙_ C)).hom) ▷ c ≫ (λ_ c).hom := by
    calc _ = 𝟙 _ ⊗≫ b ◁ ((β_ c a).inv ≫ c ◁ κa) ⊗≫ κb ▷ c ⊗≫ 𝟙 _ := by
          rw [MonoidalCategory.tensorHom_def']; monoidal
      _ = 𝟙 _ ⊗≫ b ◁ (κa ▷ c) ⊗≫ κb ▷ c ⊗≫ 𝟙 _ := by
          rw [← BraidedCategory.braiding_inv_naturality_left]; simp; monoidal
      _ = _ := by rw [MonoidalCategory.tensorHom_def']; monoidal
  simp only [← Category.assoc] at bot ⊢
  rw [bot]
  simp only [Category.assoc] at top ⊢
  rw [top]

/-- A plat with its braid given after the cups are carried over the leaves. -/
theorem plat_carry {b a c Pb Pc Pa PL L M A : C} [BraidedCategory C] (ib : Pb ≅ b) (ic : Pc ≅ c)
    (ia : Pa ≅ a) (p : Pb ⊗ Pc ≅ PL) (q : PL ⊗ Pa ≅ L) (e : M ≅ b ⊗ (a ⊗ c)) (T : A ⟶ a)
    (η : 𝟙_ C ⟶ c) (κb : b ⟶ 𝟙_ C) (κa : a ⟶ 𝟙_ C) (G : M ⟶ M) :
    let E := q.symm ≪≫ whiskerRightIso p.symm Pa ≪≫ α_ Pb Pc Pa ≪≫
      tensorIso ib (tensorIso ic ia)
    (((ρ_ b).inv ≫ (ib.inv ⊗ₘ (η ≫ ic.inv)) ≫ p.hom) ⊗ₘ (T ≫ ia.inv)) ≫ q.hom ≫
        (E.hom ≫ b ◁ (β_ c a).hom ≫ e.inv) ≫ G ≫ (e.hom ≫ b ◁ (β_ c a).inv ≫ E.inv) ≫
          q.inv ≫ ((p.inv ≫ ((ib.hom ≫ κb) ⊗ₘ ic.hom) ≫ (λ_ c).hom) ⊗ₘ (ia.hom ≫ κa)) ≫
            (ρ_ c).hom =
      b ◁ T ≫ (ρ_ (b ⊗ a)).inv ≫ (b ⊗ a) ◁ η ≫
        ((α_ b a c).hom ≫ e.inv ≫ G ≫ e.hom ≫ (α_ b a c).inv) ≫
          ((κb ⊗ₘ κa) ≫ (λ_ (𝟙_ C)).hom) ▷ c ≫ (λ_ c).hom := by
  intro E
  have top : E.inv ≫ q.inv ≫
      ((p.inv ≫ ((ib.hom ≫ κb) ⊗ₘ ic.hom) ≫ (λ_ c).hom) ⊗ₘ (ia.hom ≫ κa)) =
      (α_ b c a).inv ≫ ((κb ▷ c ≫ (λ_ c).hom) ⊗ₘ κa) := by
    simp only [E, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, tensorIso_inv, Category.assoc,
      Iso.hom_inv_id_assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Iso.hom_inv_id_assoc,
      associator_inv_naturality_assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc,
      tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, tensorHom_id]
  have bot : (((ρ_ b).inv ≫ (ib.inv ⊗ₘ (η ≫ ic.inv)) ≫ p.hom) ⊗ₘ (T ≫ ia.inv)) ≫ q.hom ≫
      E.hom = b ◁ T ≫ ((ρ_ b).inv ≫ b ◁ η) ▷ a ≫ (α_ b c a).hom := by
    simp only [E, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, tensorIso_hom,
      Iso.hom_inv_id_assoc]
    rw [← tensorHom_id p.inv, tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Category.comp_id, ← associator_naturality,
      tensorHom_comp_tensorHom_assoc, Category.assoc, tensorHom_comp_tensorHom, Category.assoc,
      Iso.inv_hom_id, Iso.inv_hom_id, Category.comp_id, id_tensorHom,
      MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have k := cup_carry_caps η κb κa ((α_ b a c).hom ≫ e.inv ≫ G ≫ e.hom ≫ (α_ b a c).inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at k ⊢
  rw [reassoc_of% bot, reassoc_of% top, k]

/-- The braiding of equal objects. -/
theorem braiding_eqToHom [BraidedCategory C] {X X' Y Y' : C} (h : X = X') (k : Y = Y') :
    (β_ X Y).hom = eqToHom (by rw [h, k]) ≫ (β_ X' Y').hom ≫ eqToHom (by rw [h, k]) := by
  subst h k
  simp

end Bands

section Words

open LinkedRings

/-- Curls on the first strands of a row of pairs. -/
def twistRow {n : ℕ} (ts : Fin n → ℤ) : List (Slab RibbonCat.sig) :=
  (List.finRange n).flatMap fun a : Fin n =>
    twistSlabs (ts a) true ((pairSigns n).take (2 * a)) ((pairSigns n).drop (2 * a + 1))

theorem pairSigns_succ_left (n : ℕ) : pairSigns (n + 1) = true :: false :: pairSigns n := rfl

/-- The curls of one pair more. -/
theorem twistRow_succ {n : ℕ} (ts : Fin (n + 1) → ℤ) :
    twistRow ts = twistSlabs (ts 0) true [] (false :: pairSigns n) ++
      (twistRow fun a => ts a.succ).map (Slab.addLeft [true, false]) := by
  simp [twistRow, List.finRange_succ, pairSigns_succ_left, List.flatMap_map, List.map_flatMap,
    twistSlabs_map_addLeft, Nat.mul_add]

/-- Curls of the last pairs only. -/
theorem twistRow_add : ∀ {g m : ℕ} (ts : Fin (g + m) → ℤ),
    (∀ i : Fin g, ts (Fin.castAdd m i) = 0) →
      twistRow ts = (twistRow fun a => ts (Fin.natAdd g a)).map (Slab.addLeft (pairSigns g)) := by
  intro g m ts h
  have e : List.finRange (g + m) =
      (List.finRange g).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd g) := by
    simp only [← List.ofFn_id, List.map_ofFn]
    exact List.ofFn_add
  rw [twistRow, e, List.flatMap_append, List.flatMap_map, List.flatMap_eq_nil_iff.2 fun i _ => by
    simp [h i, twistSlabs], List.nil_append, twistRow, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  rw [twistSlabs_map_addLeft, pairSigns_add, Fin.val_natAdd,
    show 2 * (g + a.val) = (pairSigns g).length + 2 * a.val by rw [length_pairSigns]; omega,
    List.take_length_add_append, add_assoc, List.drop_length_add_append]

theorem isPath_twistRow : ∀ {n : ℕ} (ts : Fin n → ℤ),
    IsPath (pairSigns n) (twistRow ts) (pairSigns n)
  | 0, _ => rfl
  | n + 1, ts => by
    rw [twistRow_succ]
    exact (isPath_twistSlabs (ts 0) true [] (false :: pairSigns n)).append
      ((isPath_twistRow fun a => ts a.succ).addLeft (S := RibbonCat.sig) [true, false])

/-- The curls of a row are twists of the arcs. -/
theorem ofWord_twistRow : ∀ {n : ℕ} (ts : Fin n → ℤ)
    (h : IsPath (pairSigns n) (twistRow ts) (pairSigns n)),
    RibbonCat.ofWord _ h = (arcsIso n).inv ≫
      arcTwists (fun a => (twistAut true ^ ts a).hom) ≫ (arcsIso n).hom
  | 0, ts, h => by
    show 𝟙 (𝟙_ RibbonCat) = 𝟙 (𝟙_ RibbonCat) ≫ 𝟙 (𝟙_ RibbonCat) ≫ 𝟙 (𝟙_ RibbonCat)
    simp
  | n + 1, ts, h => by
    have p₁ : IsPath (pairSigns (n + 1)) (twistSlabs (ts 0) true [] (false :: pairSigns n))
        (pairSigns (n + 1)) := isPath_twistSlabs (ts 0) true [] (false :: pairSigns n)
    have p₂ : IsPath (pairSigns (n + 1)) ((twistRow fun a => ts a.succ).map
        (Slab.addLeft [true, false])) (pairSigns (n + 1)) :=
      (isPath_twistRow fun a => ts a.succ).addLeft (S := RibbonCat.sig) [true, false]
    have q : IsPath [true, false] (twistSlabs (ts 0) true [] [false]) [true, false] :=
      isPath_twistSlabs (ts 0) true [] [false]
    have e₁ : RibbonCat.ofWord _ p₁ = (show ofList (pairSigns (n + 1)) ⟶ ofList (pairSigns (n + 1))
        from ((twistAut true ^ ts 0).hom ▷ pt false) ▷ ofList (pairSigns n)) := by
      have q' : IsPath (pairSigns (n + 1)) ((twistSlabs (ts 0) true [] [false]).map
          (Slab.addRight (pairSigns n))) (pairSigns (n + 1)) :=
        q.addRight (S := RibbonCat.sig) (pairSigns n)
      refine (RibbonCat.ofWord_congr (twistSlabs_map_addRight (ts 0) true (pairSigns n) [] [false]).symm
        p₁ q').trans ?_
      refine (RibbonCat.ofWord_map_addRight (pairSigns n) q q').trans ?_
      exact congrArg (· ▷ ofList (pairSigns n))
        ((RibbonCat.ofWord_twistSlabs_right (ts 0) true false q (isPath_twistSlabs _ _ [] [])).trans
          (congrArg (· ▷ pt false) (RibbonCat.ofWord_twistSlabs _ _ _)))
    have e₂ : RibbonCat.ofWord _ p₂ = (show ofList (pairSigns (n + 1)) ⟶ ofList (pairSigns (n + 1))
        from (pt true ⊗ pt false) ◁ ((arcsIso n).inv ≫
          arcTwists (fun a => (twistAut true ^ ts a.succ).hom) ≫ (arcsIso n).hom)) :=
      (RibbonCat.ofWord_map_addLeft [true, false] (isPath_twistRow _) p₂).trans
        (congrArg ((pt true ⊗ pt false) ◁ ·) (ofWord_twistRow _ _))
    have key : ∀ {S A B : RibbonCat} (θ : S ⟶ S) (T : B ⟶ B) (I : B ≅ A),
        θ ▷ A ≫ S ◁ (I.inv ≫ T ≫ I.hom) = S ◁ I.inv ≫ (θ ⊗ₘ T) ≫ S ◁ I.hom := by
      intros S A B θ T I
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc]
      rw [← reassoc_of% (whisker_exchange θ I.inv)]
    refine (RibbonCat.ofWord_congr (twistRow_succ ts) h (p₁.append p₂)).trans ?_
    refine (RibbonCat.ofWord_append p₁ p₂).trans ((congrArg₂ (· ≫ ·) e₁ e₂).trans ?_)
    exact key _ _ (arcsIso n)

/-- Caps of pairs, the first lowest, are the row of caps. -/
theorem ofWord_leftCapSlabs : ∀ (n : ℕ) (h : IsPath (pairSigns n) (leftCapSlabs n) []),
    RibbonCat.ofWord _ h = (arcsIso n).inv ≫ capsList fun _ => cap' true
  | 0, h => by
    show 𝟙 (𝟙_ RibbonCat) = 𝟙 (𝟙_ RibbonCat) ≫ 𝟙 (𝟙_ RibbonCat)
    simp
  | n + 1, h => by
    have e : leftCapSlabs (n + 1) =
        [(⟨[], .cap false, pairSigns n⟩ : Slab RibbonCat.sig)] ++ leftCapSlabs n := by
      simp [leftCapSlabs, List.range_succ_eq_map, Function.comp_def]
    have p₁ : IsPath (pairSigns (n + 1)) [(⟨[], .cap false, pairSigns n⟩ : Slab RibbonCat.sig)]
        (pairSigns n) := ⟨rfl, rfl⟩
    have p₂ := isPath_leftCapSlabs n
    refine (RibbonCat.ofWord_congr e h (p₁.append p₂)).trans ?_
    refine (RibbonCat.ofWord_append p₁ p₂).trans ?_
    rw [ofWord_leftCapSlabs n p₂]
    have e₁ : RibbonCat.ofWord _ p₁ = (show ofList (pairSigns (n + 1)) ⟶ ofList (pairSigns n) from
        cap' true ▷ ofList (pairSigns n) ≫ (λ_ _).hom) := by
      refine (RibbonCat.ofWord_singleton [] (.cap false) (pairSigns n) p₁).trans ?_
      exact (id_whiskerLeft _).trans ((Category.id_comp _).trans
        ((Category.comp_id _).trans (Category.comp_id _).symm))
    have key : ∀ {S A B : RibbonCat} (κ : S ⟶ 𝟙_ RibbonCat) (T : B ⟶ 𝟙_ RibbonCat) (I : B ≅ A),
        (κ ▷ A ≫ (λ_ A).hom) ≫ I.inv ≫ T = S ◁ I.inv ≫ (κ ⊗ₘ T) ≫ (λ_ (𝟙_ RibbonCat)).hom := by
      intros S A B κ T I
      rw [MonoidalCategory.tensorHom_def]
      simp only [Category.assoc]
      rw [← leftUnitor_naturality, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ← reassoc_of% (whisker_exchange κ I.inv)]
    rw [e₁]
    exact key _ _ (arcsIso n)

end Words

namespace CylinderLie

variable {g m : ℕ}

/-- The braid which carries the legs of the cups of a frame over those of the leaves. -/
def carryCups (g m : ℕ) : BraidGroup (2 * (g + m + g)) :=
  wordProd (σNat _) (shiftBy (2 * g) (blockWord true (2 * g) (2 * m)))

/-- A pure braid of the strands of a frame, with the legs of the leaves last. -/
def legsLastBraid (y : ↥(PureBraidGroup (2 * (g + m + g)))) :
    ↥(PureBraidGroup (2 * (g + m + g))) :=
  ⟨(carryCups g m)⁻¹ * y.1 * carryCups g m, Subgroup.Normal.conj_mem' inferInstance _ y.2 _⟩

/-- The braid of a frame with the legs of its leaves last. -/
abbrev frameLegsBraid (col : Fin m → LeafSite g m) : ↥(PureBraidGroup (2 * (g + m + g))) :=
  legsLastBraid (frameBraid col)

/-- The bands of a frame: the legs of the bottom arcs of the product and of the cups. -/
def frameBands (g : ℕ) : List RibbonCat :=
  legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) g

theorem frameBands_length {g : ℕ} : (frameBands g).length = 2 * (g + g) := by
  simp [frameBands, length_legsList]
  omega

theorem length_frameBands (g m : ℕ) :
    (frameBands g ++ legsList (pt true) (pt false) m).length = 2 * (g + m + g) := by
  simp [frameBands, length_legsList]
  omega

/-- The ends of the product and cups to their right. -/
def frameEnds (g : ℕ) : ofList (pairSigns g) ⟶ prodList (frameBands g) :=
  (ρ_ (ofList (pairSigns g))).inv ≫
    (((arcsIso g).inv ≫ (legsIso (pt true) (pt false) g).inv) ⊗ₘ
      (cupsMany (cup true) g ≫ (legsIso (pt true) (pt false) g).inv)) ≫
    (appendIso (legsList (pt true) (pt false) g) (legsList (pt true) (pt false) g)).hom

/-- Caps on the legs of the bottom arcs; the cups are the top arcs of the product. -/
def frameTops (g : ℕ) : prodList (frameBands g) ⟶ ofList (pairSigns g) :=
  (appendIso (legsList (pt true) (pt false) g) (legsList (pt true) (pt false) g)).inv ≫
    (((legsIso _ _ g).hom ≫ capsList fun _ => cap' true) ⊗ₘ
      ((legsIso _ _ g).hom ≫ (arcsIso g).hom)) ≫ (λ_ _).hom

/-- The cap of a leaf with the framing `t`. -/
def framedCap (t : ℤ) : pt true ⊗ pt false ⟶ 𝟙_ RibbonCat :=
  (twistAut true ^ t).hom ▷ pt false ≫ cap' true

/-- The cap of the leaf `a` of a frame with its framing. -/
abbrev frameCap (col : Fin m → LeafSite g m) (a : Fin m) : pt true ⊗ pt false ⟶ 𝟙_ RibbonCat :=
  framedCap (frameTwists col (Fin.natAdd g a))

theorem lt_of_mem_carry {c : ℕ × Bool}
    (hc : c ∈ shiftBy (2 * g) (blockWord true (2 * g) (2 * m))) : c.1 + 1 < 2 * (g + m + g) := by
  have key : ∀ a b : ℕ, ∀ d ∈ blockWord true a b, d.1 + 1 < a + b := by
    intro a b
    induction a with
    | zero => simp [blockWord]
    | succ a ih =>
      intro d hd
      simp only [blockWord, shiftBy, moveWord, List.mem_append, List.mem_map,
        List.mem_range] at hd
      rcases hd with ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩
      · have := ih e he
        simp only
        omega
      · simp only
        omega
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  have := key _ _ d hd
  simp only
  omega

theorem prodList_frameBands (g m : ℕ) :
    prodList (frameBands g ++ legsList (pt true) (pt false) m) =
      ofList (pairSigns g) ⊗ (ofList (pairSigns g) ⊗ ofList (pairSigns m)) := by
  rw [← prodList_append, frameBands, ← prodList_append, associator_eq]
  simp only [prodList_legsList, arcsObj_eq_ofList]

/-- The bands of a frame in the order of its word. -/
theorem prodList_frameOrder (g m : ℕ) :
    prodList ((pairSigns (g + m + g)).map pt) =
      ofList (pairSigns g) ⊗ (ofList (pairSigns m) ⊗ ofList (pairSigns g)) := by
  rw [prodList_map_pt, pairSigns_add, pairSigns_add]
  exact List.append_assoc _ _ _

/-- The cups carried over the leaves. -/
def cupsCarryIso (g m : ℕ) : prodList (frameBands g ++ legsList (pt true) (pt false) m) ≅
    prodList ((pairSigns (g + m + g)).map pt) :=
  eqToIso (prodList_frameBands g m) ≪≫
    whiskerLeftIso (ofList (pairSigns g)) (β_ (ofList (pairSigns g)) (ofList (pairSigns m))) ≪≫
      eqToIso (prodList_frameOrder g m).symm

private theorem crossTo_cast {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {w : List (ℕ × Bool)} {L L' M M' : List C} (hL : L = L') (hM : M' = M)
    {f : prodList L' ⟶ prodList M'} (h : crossTo w L' = ⟨M', f⟩) :
    crossTo w L = ⟨M, eqToHom (congrArg prodList hL) ≫ f ≫ eqToHom (congrArg prodList hM)⟩ := by
  subst hL hM
  simpa using h

/-- The word which carries the cups over the leaves, on the bands. -/
theorem crossTo_carry (g m : ℕ) :
    crossTo (shiftBy (2 * g) (blockWord true (2 * g) (2 * m)))
        (frameBands g ++ legsList (pt true) (pt false) m) =
      ⟨(pairSigns (g + m + g)).map pt, (cupsCarryIso g m).hom⟩ := by
  set Q := legsList (pt true) (pt false) g
  set A := legsList (pt true) (pt false) m
  have h := (crossTo_shiftBy Q (blockWord true Q.length A.length) (Q ++ (A ++ []))).trans
    (congrArg (preTo Q) (crossTo_blockWord true Q A []))
  rw [show Q.length = 2 * g from length_legsList _ _ _,
    show A.length = 2 * m from length_legsList _ _ _] at h
  refine (crossTo_cast (L := frameBands g ++ A) (M := (pairSigns (g + m + g)).map pt)
    (by simp [frameBands, Q]) (by simp [Q, A, legsList_eq_map, pairSigns_add]) h).trans ?_
  refine congrArg (Sigma.mk _) ?_
  rw [cupsCarryIso, Iso.trans_hom, Iso.trans_hom, whiskerLeftIso_hom, eqToIso.hom, eqToIso.hom,
    braiding_eqToHom ((prodList_legsList _ _ g).trans (arcsObj_eq_ofList g)).symm
    ((prodList_legsList _ _ m).trans (arcsObj_eq_ofList m)).symm]
  simp only [MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom]
  have move : ∀ {X X' Y Y' : RibbonCat} (hX : X = X') (f : Y ⟶ Y'),
      X ◁ f = eqToHom (by rw [hX]) ≫ X' ◁ f ≫ eqToHom (by rw [hX]) := by
    rintro X X' Y Y' rfl f
    simp
  rw [move ((prodList_legsList _ _ g).trans (arcsObj_eq_ofList g)).symm (β_ _ _).hom]
  simp [crossPair, appendIso_hom, appendIso_inv, associator_hom_eq, associator_inv_eq,
    whiskerRight_prodList_nil, Q, A]

/-- **The braid of the plat is the braid of the frame carried under the cups.** -/
theorem braidMap_legsLastBraid (y : ↥(PureBraidGroup (2 * (g + m + g)))) :
    (cupsCarryIso g m).hom ≫ braidMap ((pairSigns (g + m + g)).map pt)
        (by simp [length_pairSigns]) y =
      braidMap (frameBands g ++ legsList (pt true) (pt false) m) (length_frameBands g m)
        (legsLastBraid y) ≫ (cupsCarryIso g m).hom := by
  refine bandsHom_conj (vg := braidWordOf _ (shiftBy (2 * g) (blockWord true (2 * g) (2 * m))))
    _ _ ?_ ?_
  · rw [positions_braidWordOf fun c hc => lt_of_mem_carry hc]
    exact crossTo_carry g m
  · rw [mk_braidWordOf]
    show carryCups g m * ((carryCups g m)⁻¹ * y.1 * carryCups g m) = _
    simp only [carryCups, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The crossings of a pure braid are its map of the bands. -/
theorem ofWord_pureCrossings {N : ℕ} (M : List Bool) (hM : M.length = N)
    {v : List (Fin (N - 1) × Bool)} (hv : BraidGroup.mk N (FreeGroup.mk v) ∈ PureBraidGroup N)
    (h : IsPath M (crossingSlabs (positions v) M) M) :
    RibbonCat.ofWord _ h = eqToHom (prodList_map_pt M).symm ≫
      braidMap (M.map pt) (by simpa using hM) ⟨_, hv⟩ ≫ eqToHom (prodList_map_pt M) := by
  rw [ofWord_crossingSlabs_eq_wordMap (fun c hc => hM ▸ lt_of_mem_positions hc)
    (permuteBy_positions_of_mem hv hM) h, braidMap, bandsHom_mk]

/-- A pure braid passes morphisms of the bands. -/
theorem braidMap_natural {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {n : ℕ} {L : List C} (hL : L.length = n) (r : BandMap L L) (x : ↥(PureBraidGroup n)) :
    braidMap L hL x ≫ r.hom = r.hom ≫ braidMap L hL x := by
  obtain ⟨v, hv⟩ := exists_mk_eq x.1
  rw [show x = ⟨_, hv ▸ x.2⟩ from Subtype.ext hv.symm, braidMap, bandsHom_mk]
  exact BandMap.wordMap_natural r
    (permuteBy_positions_of_mem (hv ▸ x.2) (by simpa using hL))

theorem ofWord_cast {v v' w w' : List Bool} {W : List (Slab RibbonCat.sig)} (hv : v = v')
    (hw : w = w') (h : IsPath v W w) (h' : IsPath v' W w') :
    RibbonCat.ofWord W h = eqToHom (congrArg ofList hv) ≫ RibbonCat.ofWord W h' ≫
      eqToHom (congrArg ofList hw.symm) := by
  subst hv hw
  simp

/-- **A plat with its framings on the leaves is a plat of the leaves.** -/
theorem capBody_platSlabs {ts : Fin (g + m) → ℤ} (hts : ∀ i : Fin g, ts (Fin.castAdd m i) = 0)
    {v : List (Fin (2 * (g + m + g) - 1) × Bool)} {y : ↥(PureBraidGroup (2 * (g + m + g)))}
    (hv : BraidGroup.mk _ (FreeGroup.mk v) = y.1)
    (hW : IsPath (pairSigns (g + m)) (platSlabs g (g + m) ts (positions v)) (pairSigns g)) :
    capBody (platSlabs g (g + m) ts (positions v)) hW =
      leafPlat (length_frameBands g m) (frameEnds g) (legsLastBraid y) (frameTops g)
        (fun a => framedCap (ts (Fin.natAdd g a))) := by
  set P := pairSigns g with hP
  set V := pairSigns g ++ pairSigns m with hV
  set t : Fin m → ℤ := fun a => ts (Fin.natAdd g a)
  -- the pieces of the word
  let W₁ := (twistRow t).map (Slab.addLeft P)
  let W₂ := (cupSlabs g).map (Slab.addLeft V)
  let W₃ := crossingSlabs (positions v) (pairSigns (g + m + g))
  let W₄ := ((leftCapSlabs g).map (Slab.addRight (pairSigns m)) ++ leftCapSlabs m).map (Slab.addRight P)
  have hWR : platSlabs g (g + m) ts (positions v) =
      W₁ ++ W₂ ++ W₃ ++ W₄ := by
    have e₁ := twistRow_add ts hts
    simp only [W₁, W₂, W₄, ← leftCapSlabs_add, hV, ← pairSigns_add]
    rw [platSlabs]
    show twistRow ts ++ _ ++ _ ++ _ = _
    rw [e₁]
    simp only [hP, t, W₃]
    simp only [cupSlabs, leftCapSlabs, List.map_map, Function.comp_def, Slab.addLeft, Slab.addRight,
      ← pairSigns_add, List.append_assoc]
    refine congrArg _ (congrArg _ (congrArg _ (List.map_congr_left fun i hi => ?_)))
    rw [List.mem_range] at hi
    congr 2
    omega
  have hVP : pairSigns (g + m + g) = V ++ P := by rw [pairSigns_add, pairSigns_add]
  have p₁ : IsPath V W₁ V := (isPath_twistRow t).addLeft (S := RibbonCat.sig) P
  have p₂ : IsPath V W₂ (V ++ P) := by
    simpa [W₂] using (isPath_cupSlabs g).addLeft (S := RibbonCat.sig) V
  have hmem : BraidGroup.mk _ (FreeGroup.mk v) ∈ PureBraidGroup (2 * (g + m + g)) := hv.symm ▸ y.2
  have hy : y = ⟨_, hmem⟩ := Subtype.ext hv.symm
  have hb : ∀ c ∈ positions v, c.1 + 1 < (pairSigns (g + m + g)).length := fun c hc => by
    rw [length_pairSigns]; exact lt_of_mem_positions hc
  have hw := permuteBy_positions_of_mem hmem (length_pairSigns (g + m + g))
  have p₃' : IsPath (pairSigns (g + m + g)) W₃ (pairSigns (g + m + g)) := by
    have h := isPath_crossingSlabs (positions v) hb
    rwa [hw] at h
  have p₃ : IsPath (V ++ P) W₃ (V ++ P) := hVP ▸ p₃'
  have pC : IsPath V ((leftCapSlabs g).map (Slab.addRight (pairSigns m)) ++ leftCapSlabs m) [] :=
    ((isPath_leftCapSlabs g).addRight (S := RibbonCat.sig) (pairSigns m)).append (isPath_leftCapSlabs m)
  have p₄ : IsPath (V ++ P) W₄ P := pC.addRight (S := RibbonCat.sig) P
  have p := ((p₁.append p₂).append p₃).append p₄
  -- their morphisms
  let b : RibbonCat := ofList (pairSigns g)
  let a : RibbonCat := ofList (pairSigns m)
  let θ : Fin m → (pt true ⟶ pt true) := fun a => (twistAut true ^ t a).hom
  have m₁ : RibbonCat.ofWord W₁ p₁ = (b ◁ ((arcsIso m).inv ≫ arcTwists θ ≫ (arcsIso m).hom) :
      b ⊗ a ⟶ b ⊗ a) :=
    (RibbonCat.ofWord_map_addLeft P (isPath_twistRow t) p₁).trans
      (congrArg (b ◁ ·) (ofWord_twistRow t _))
  have m₂ : RibbonCat.ofWord W₂ p₂ = ((ρ_ (b ⊗ a)).inv ≫ (b ⊗ a) ◁ (cupsMany (cup true) g ≫ (arcsIso g).hom) :
      b ⊗ a ⟶ (b ⊗ a) ⊗ b) := by
    have q : IsPath (V ++ []) W₂ (V ++ P) := (isPath_cupSlabs g).addLeft (S := RibbonCat.sig) V
    refine (ofWord_cast (List.append_nil V).symm rfl p₂ q).trans ?_
    rw [rightUnitor_inv_eq, RibbonCat.ofWord_map_addLeft V (isPath_cupSlabs g) q, ofWord_cupSlabs]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  have m₃ : RibbonCat.ofWord W₃ p₃ = ((α_ b a b).hom ≫ eqToHom (prodList_frameOrder g m).symm ≫
        braidMap ((pairSigns (g + m + g)).map pt) (by simp [length_pairSigns]) y ≫
          eqToHom (prodList_frameOrder g m) ≫ (α_ b a b).inv :
      (b ⊗ a) ⊗ b ⟶ (b ⊗ a) ⊗ b) := by
    refine (ofWord_cast hVP.symm hVP.symm p₃ p₃').trans ?_
    rw [ofWord_pureCrossings _ (length_pairSigns _) hmem p₃', ← hy, associator_hom_eq,
      associator_inv_eq]
    simp [eqToHom_trans_assoc]
    rfl
  have m₄ : RibbonCat.ofWord W₄ p₄ = (((((arcsIso g).inv ≫ capsList fun _ => cap' true) ⊗ₘ
          ((arcsIso m).inv ≫ capsList fun _ => cap' true)) ≫ (λ_ (𝟙_ RibbonCat)).hom) ▷ b ≫
        (λ_ b).hom : (b ⊗ a) ⊗ b ⟶ b) := by
    refine (RibbonCat.ofWord_map_addRight P pC p₄).trans ?_
    rw [show (λ_ b).hom = 𝟙 b from leftUnitor_hom_eq b]
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine congrArg (· ▷ b) ?_
    have q₁ := (isPath_leftCapSlabs g).addRight (S := RibbonCat.sig) (pairSigns m)
    refine (RibbonCat.ofWord_append q₁ (isPath_leftCapSlabs m)).trans ?_
    rw [RibbonCat.ofWord_map_addRight (pairSigns m) (isPath_leftCapSlabs g) q₁, ofWord_leftCapSlabs,
      ofWord_leftCapSlabs]
    have key : ∀ {A B : RibbonCat} (f : A ⟶ 𝟙_ RibbonCat) (h : B ⟶ 𝟙_ RibbonCat),
        f ▷ B ≫ (λ_ B).hom ≫ h = (f ⊗ₘ h) ≫ (λ_ (𝟙_ RibbonCat)).hom := by
      intro A B f h
      rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
    refine Eq.trans ?_ (key _ _)
    exact congrArg (_ ≫ ·) (Category.id_comp _).symm
  have hl : capBody (platSlabs g (g + m) ts (positions v)) hW =
      b ◁ (arcsIso m).hom ≫ RibbonCat.ofWord (W₁ ++ W₂ ++ W₃ ++ W₄) p := by
    rw [capBody]
    refine congrArg (_ ≫ ·) ?_
    refine ((congrArg (_ ≫ ·) ((RibbonCat.ofWord_congr hWR hW (hWR ▸ hW)).trans
      (ofWord_cast (pairSigns_add g m) rfl _ p))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (eqToHom_trans _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _)))
  refine hl.trans ((congrArg (_ ≫ ·) ((RibbonCat.ofWord_append ((p₁.append p₂).append p₃) p₄).trans
    (congrArg₂ (· ≫ ·) ((RibbonCat.ofWord_append (p₁.append p₂) p₃).trans
      (congrArg₂ (· ≫ ·) ((RibbonCat.ofWord_append p₁ p₂).trans (congrArg₂ (· ≫ ·) m₁ m₂)) m₃))
      m₄))).trans ?_)
  -- the plat
  let ib : prodList (legsList (pt true) (pt false) g) ≅ b := legsIso (pt true) (pt false) g ≪≫ arcsIso g
  let ia : prodList (legsList (pt true) (pt false) m) ≅ a := legsIso (pt true) (pt false) m ≪≫ arcsIso m
  let e : prodList ((pairSigns (g + m + g)).map pt) ≅ b ⊗ (a ⊗ b) :=
    eqToIso (prodList_frameOrder g m)
  have hE : (eqToIso (prodList_frameBands g m) : prodList (((legsList (pt true) (pt false) g) ++ (legsList (pt true) (pt false) g)) ++ (legsList (pt true) (pt false) m)) ≅ b ⊗ (b ⊗ a)) =
      (appendIso ((legsList (pt true) (pt false) g) ++ (legsList (pt true) (pt false) g)) (legsList (pt true) (pt false) m)).symm ≪≫ whiskerRightIso (appendIso (legsList (pt true) (pt false) g) (legsList (pt true) (pt false) g)).symm (prodList (legsList (pt true) (pt false) m)) ≪≫
        α_ (prodList (legsList (pt true) (pt false) g)) (prodList (legsList (pt true) (pt false) g)) (prodList (legsList (pt true) (pt false) m)) ≪≫ tensorIso ib (tensorIso ib ia) := by
    ext
    simp [ib, ia, appendIso_inv, legsIso_hom, arcsIso_hom, associator_hom_eq,
      associator_inv_eq,
      MonoidalCategory.tensorHom_def]
    rfl
  have hκ : capsList (fun a => framedCap (ts (Fin.natAdd g a))) = arcTwists θ ≫ capsList fun _ => cap' true :=
    capsList_twists θ fun _ => cap' true
  have hnat := braidMap_natural (length_frameBands g m)
    ((BandMap.id (frameBands g)).append (legTwists (s' := pt false) θ)) (legsLastBraid y)
  have happ := BandMap.hom_append (BandMap.id (frameBands g)) (legTwists (s' := pt false) θ)
  rw [BandMap.hom_id, id_tensorHom] at happ
  have hcarry : braidMap (frameBands g ++ (legsList (pt true) (pt false) m)) (length_frameBands g m) (legsLastBraid y) =
      (cupsCarryIso g m).hom ≫ braidMap ((pairSigns (g + m + g)).map pt)
        (by simp [length_pairSigns]) y ≫ (cupsCarryIso g m).inv := by
    rw [reassoc_of% (braidMap_legsLastBraid y), Iso.hom_inv_id, Category.comp_id]
  have hpl : leafPlat (length_frameBands g m) (frameEnds g) (legsLastBraid y) (frameTops g)
        (fun a => framedCap (ts (Fin.natAdd g a))) =
      (frameEnds g ⊗ₘ ((legsIso (pt true) (pt false) m).inv ≫ (legTwists θ).hom)) ≫
        (appendIso (frameBands g) (legsList (pt true) (pt false) m)).hom ≫
          braidMap (frameBands g ++ (legsList (pt true) (pt false) m)) (length_frameBands g m) (legsLastBraid y) ≫
            (appendIso (frameBands g) (legsList (pt true) (pt false) m)).inv ≫ (frameTops g ⊗ₘ
              ((legsIso (pt true) (pt false) m).hom ≫ capsList fun _ => cap' true)) ≫
                (ρ_ _).hom := by
    have h1 : (legsIso (pt true) (pt false) m).hom ≫ arcTwists θ ≫ (capsList fun _ => cap' true) =
        (legTwists θ).hom ≫ (legsIso (pt true) (pt false) m).hom ≫
          capsList fun _ => cap' true := by
      rw [reassoc_of% (legTwists_hom (s' := pt false) θ)]
    have h2 : (appendIso (frameBands g) (legsList (pt true) (pt false) m)).inv ≫ prodList (frameBands g) ◁ (legTwists θ).hom =
        ((BandMap.id (frameBands g)).append (legTwists θ)).hom ≫
          (appendIso (frameBands g) (legsList (pt true) (pt false) m)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, happ, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have h3 : prodList (frameBands g) ◁ (legTwists θ).hom ≫ (frameTops g ⊗ₘ
        ((legsIso (pt true) (pt false) m).hom ≫ capsList fun _ => cap' true)) =
        (frameTops g ⊗ₘ ((legTwists θ).hom ≫ (legsIso (pt true) (pt false) m).hom ≫
          capsList fun _ => cap' true)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [leafPlat, hκ, h1, ← h3, Category.assoc, reassoc_of% h2, reassoc_of% hnat, reassoc_of% happ,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have hT : (legsIso (pt true) (pt false) m).inv ≫ (legTwists θ).hom =
      (arcTwists θ ≫ (arcsIso m).hom) ≫ ia.inv := by
    simp [ia, Iso.inv_comp_eq, ← reassoc_of% (legTwists_hom (s' := pt false) θ)]
  rw [hpl, hcarry, hT]
  have k := plat_carry ib ib ia (appendIso (legsList (pt true) (pt false) g) (legsList (pt true) (pt false) g)) (appendIso ((legsList (pt true) (pt false) g) ++ (legsList (pt true) (pt false) g)) (legsList (pt true) (pt false) m)) e
    (arcTwists θ ≫ (arcsIso m).hom) (cupsMany (cup true) g ≫ (arcsIso g).hom)
    ((arcsIso g).inv ≫ capsList fun _ => cap' true)
    ((arcsIso m).inv ≫ capsList fun _ => cap' true)
    (braidMap ((pairSigns (g + m + g)).map pt) (by simp [length_pairSigns]) y)
  dsimp only at k
  rw [← hE] at k
  simp only [e, ib, ia, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, Category.assoc,
    Iso.hom_inv_id_assoc] at k
  simp only [frameEnds, frameTops, cupsCarryIso, ia, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, eqToIso.hom, eqToIso.inv, Category.assoc, Iso.hom_inv_id_assoc]
  have key : ∀ {X Y Z U S : RibbonCat} (I : X ≅ Y) (θ' : X ⟶ X) (r : b ⊗ Y ⟶ Z) (c : Z ⟶ U)
      (F : U ⟶ U) (t : U ⟶ S),
      b ◁ I.hom ≫ ((b ◁ (I.inv ≫ θ' ≫ I.hom) ≫ r ≫ c) ≫ F) ≫ t =
        b ◁ (θ' ≫ I.hom) ≫ r ≫ c ≫ F ≫ t := by
    intros; simp
  have flat : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : RibbonCat} (f₁ : X₀ ⟶ X₁) (f₂ : X₁ ⟶ X₂) (f₃ : X₂ ⟶ X₃)
      (f₄ : X₃ ⟶ X₄) (f₅ : X₄ ⟶ X₅) (f₆ : X₅ ⟶ X₆),
      (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) ≫ f₆ = f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ := by
    intros; simp
  refine (key (arcsIso m) _ _ _ _ _).trans (Eq.trans ?_ k.symm)
  congr 3
  exact flat _ _ _ _ _ _

/-- **The word of a frame is a plat of its leaves.** -/
theorem capBody_frame (col : Fin m → LeafSite g m)
    (hW : IsPath (pairSigns (g + m))
      (platSlabs g (g + m) (frameTwists col) (frameCrossings col)) (pairSigns g)) :
    capBody (platSlabs g (g + m) (frameTwists col) (frameCrossings col)) hW =
      leafPlat (length_frameBands g m) (frameEnds g) (frameLegsBraid col) (frameTops g)
        (frameCap col) := by
  obtain ⟨v, hv, hmk⟩ := exists_word_frameBraid col
  have h := capBody_platSlabs (ts := frameTwists col) (fun i => by simp [frameTwists]) hmk
    (hv.symm ▸ hW)
  simp only [hv] at h
  exact h

/-- A frame is presented by the plat of its leaves. -/
theorem IsFrame.exists_leafPlat {col : Fin m → LeafSite g m} {R : LagrangianClass g (g + m)}
    (hR : IsFrame col R) :
    ∃ (WR : List (Slab RibbonCat.sig)) (hW : IsPath (pairSigns (g + m)) WR (pairSigns g)),
      PresentsWord (pairSigns (g + m)) (pairSigns g) WR R.1 ∧
        capBody WR hW = leafPlat (length_frameBands g m) (frameEnds g) (frameLegsBraid col)
          (frameTops g) (frameCap col) :=
  ⟨_, hR.2.isPath, hR.2, capBody_frame col _⟩

end CylinderLie

end FiniteTypeFoundations

end
