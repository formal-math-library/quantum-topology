/-
The plat of the normal form with the twists of its leaves at the ends.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.MovesSound
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.NormalPlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Product
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.TwistPowers
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.BesideRows
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LeafEnds
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LeafReadOff

/-!
# Twists at the ends of a plat

With the cups and caps of the product part carried to the right of the leaves, the ends and the
legs are the first strands.  So a braid of these, read in this order below the cups, is a braid of
the ends and legs before the plat, and one read in this order above the permutation is one after
the plat.

## Main definitions

* `FiniteTypeFoundations.endsLegsIso`, `botMap`, `platEnd`, `topMap`, `pairsLast`.
* `FiniteTypeFoundations.endPairs`: the pairs of the cups and of the caps of a plat.

## Main results

* `FiniteTypeFoundations.bandsMap_comp_botMap`, `topMap_comp_bandsMap`: the braids pass.
* `FiniteTypeFoundations.leafPlat_endsPlat`: the plat with twists at its ends is a product.
* `FiniteTypeFoundations.exists_moves_endsPlat`: moves to such a plat.
* `FiniteTypeFoundations.slotEq_plug_slide_endPairs`: slides over the pairs of a plat.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open Autonomous.WordCat (Slab IsPath)
open Braid.BraidGroup (σNat)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- **A braid passes a word of crossings**, conjugated by it. -/
theorem braidMap_conj_comp {N : ℕ} {w : List (ℕ × Bool)} {L M : List C}
    {κ : prodList L ⟶ prodList M}
    (hκ : crossTo w L = ⟨M, κ⟩) (hL : L.length = N) (hM : M.length = N)
    (z : ↥(PureBraidGroup N)) :
    braidMap L hL (MulAut.conjNormal (wordProd (σNat N) w)⁻¹ z) ≫ κ = κ ≫ braidMap M hM z := by
  refine (bandsHom_conj (vg := braidWordOf N w) hL hM ?_ ?_).symm
  · rw [crossTo_positions_braidWordOf w L hL, hκ]
  · rw [MulAut.conjNormal_apply, mk_braidWordOf]
    group

/-- Straight bands after a pure braid. -/
theorem braidMap_inclLE {K N : ℕ} (h : K ≤ N) (A B : List C) (hA : A.length = K)
    (hAB : (A ++ B).length = N) (x : ↥(PureBraidGroup K)) :
    braidMap (A ++ B) hAB (PureBraidGroup.inclLE h x) =
      (appendIso A B).inv ≫ braidMap A hA x ▷ prodList B ≫ (appendIso A B).hom := by
  subst hA
  obtain rfl : N = A.length + B.length := by simpa using hAB.symm
  have e : PureBraidGroup.inclLE h x = besideBraid x (1 : ↥(PureBraidGroup B.length)) := by
    refine Subtype.ext ?_
    rw [Braid.BraidGroup.coe_inclLE]
    show _ = BraidGroup.shiftHom 0 _ x.1 * BraidGroup.shiftHom A.length _ 1
    rw [map_one, mul_one]
  rw [e, braidMap_besideBraid, braidMap_one, tensorHom_id]

/-- A cup passes to the right of bands, over them. -/
theorem cup_pass_right (Z : C) {a : C} (b : C) (η : 𝟙_ C ⟶ a) :
    ((ρ_ Z).inv ≫ Z ◁ η) ▷ b ≫ (α_ Z a b).hom ≫ Z ◁ (β_ a b).hom ≫ (α_ Z b a).inv =
      (ρ_ (Z ⊗ b)).inv ≫ (Z ⊗ b) ◁ η := by
  calc _ = 𝟙 _ ⊗≫ Z ◁ (η ▷ b ≫ (β_ a b).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [BraidedCategory.braiding_naturality_left]; simp; monoidal

/-- A cap to the right of bands comes back, over them. -/
theorem cap_pass_right (Z : C) {a : C} (b : C) (ε : a ⟶ 𝟙_ C) :
    (α_ Z a b).hom ≫ Z ◁ (β_ a b).hom ≫ (α_ Z b a).inv ≫ (Z ⊗ b) ◁ ε ≫ (ρ_ (Z ⊗ b)).hom =
      (Z ◁ ε ≫ (ρ_ Z).hom) ▷ b := by
  calc _ = 𝟙 _ ⊗≫ Z ◁ ((β_ a b).hom ≫ b ◁ ε) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← BraidedCategory.braiding_naturality_left]; simp; monoidal

end General

variable {g a n : ℕ}

/-- The ends of the product and the legs of leaves as bands. -/
def endsLegsIso (g n : ℕ) : ofList (pairSigns g) ⊗ arcsObj (pt true) (pt false) n ≅
    prodList (legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) n) :=
  tensorIso ((arcsIso g).symm ≪≫ (legsIso (pt true) (pt false) g).symm)
    (legsIso (pt true) (pt false) n).symm ≪≫ appendIso _ _

theorem length_endsLegs (g n : ℕ) :
    (legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) n).length =
      2 * g + 2 * n := by
  simp [length_legsList]

/-- A pure braid of two rows of arcs, on the ends and the legs. -/
theorem endsLegsIso_bandsMap (x : ↥(PureBraidGroup (2 * g + 2 * n))) :
    (endsLegsIso g n).hom ≫ braidMap _ (length_endsLegs g n) x ≫ (endsLegsIso g n).inv =
      (arcsIso g).inv ▷ arcsObj (pt true) (pt false) n ≫ bandsMap x ≫
        (arcsIso g).hom ▷ arcsObj (pt true) (pt false) n := by
  have e : endsLegsIso g n = whiskerRightIso (arcsIso g).symm _ ≪≫
      bandsIso (pt true) (pt false) g n := by
    refine Iso.ext ?_
    simp [endsLegsIso, bandsIso, legsJoin, MonoidalCategory.tensorHom_def, whisker_exchange_assoc]
  rw [e, bandsMap]
  simp

/-- The cups of a plat beside the leaves. -/
def botMap (g a n : ℕ) : ofList (pairSigns g) ⊗ arcsObj (pt true) (pt false) n ⟶
    prodList (endBands g a ++ legsList (pt true) (pt false) n) :=
  (platCups g a ⊗ₘ (legsIso (pt true) (pt false) n).inv) ≫ (appendIso _ _).hom

/-- The caps of a plat on its last pairs. -/
def platEnd (g a : ℕ) : prodList (endBands g a) ⟶ ofList (pairSigns g) :=
  (appendIso _ _).inv ≫ ((legsIso (pt true) (pt false) g).hom ≫ (arcsIso g).hom ⊗ₘ
    (legsIso (pt true) (pt false) a).hom ≫ capsMany (cap' true) a) ≫ (ρ_ _).hom

/-- The caps of a plat beside the leaves. -/
def endTop (g a n : ℕ) : prodList (endBands g a ++ legsList (pt true) (pt false) n) ⟶
    ofList (pairSigns g) ⊗ arcsObj (pt true) (pt false) n :=
  (appendIso _ _).inv ≫ (platEnd g a ⊗ₘ (legsIso (pt true) (pt false) n).hom)

/-- The permutation and the caps of a plat beside the leaves. -/
def topMap (g a n : ℕ) (w : List (ℕ × Bool)) (hb : permuteBy w (endBands g a) = endBands g a) :
    prodList (endBands g a ++ legsList (pt true) (pt false) n) ⟶
      ofList (pairSigns g) ⊗ arcsObj (pt true) (pt false) n :=
  (appendIso _ _).inv ≫ (platTop g a w hb ⊗ₘ (legsIso (pt true) (pt false) n).hom)

/-- The crossings which carry `a` pairs after `g` past `n`. -/
def pairsLast (g a n : ℕ) : List (ℕ × Bool) :=
  shiftBy (2 * g) (blockWord true (2 * a) (2 * n))

/-- The objects of the rows of legs. -/
theorem prodList_legs (n : ℕ) :
    prodList (legsList (pt true) (pt false) n) = ofList (pairSigns n) :=
  (prodList_legsList _ _ n).trans (arcsObj_eq_ofList n)

/-- The bands of the ends and the legs. -/
theorem prodList_endBands_legs (g a n : ℕ) :
    prodList (endBands g a ++ legsList (pt true) (pt false) n) =
      ofList (pairSigns g) ⊗ (ofList (pairSigns a) ⊗ ofList (pairSigns n)) := by
  rw [← prodList_append, endBands, ← prodList_append, associator_eq, prodList_legs, prodList_legs,
    prodList_legs]

/-- The bands with the pairs last. -/
theorem prodList_endsLast (g a n : ℕ) :
    prodList (legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) n ++
        legsList (pt true) (pt false) a) =
      ofList (pairSigns g) ⊗ (ofList (pairSigns n) ⊗ ofList (pairSigns a)) := by
  rw [← prodList_append, ← prodList_append, associator_eq, prodList_legs, prodList_legs,
    prodList_legs]

/-- The pairs carried over the leaves. -/
def pairsLastIso (g a n : ℕ) :
    prodList (endBands g a ++ legsList (pt true) (pt false) n) ≅
      prodList (legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) n ++
        legsList (pt true) (pt false) a) :=
  eqToIso (prodList_endBands_legs g a n) ≪≫
    whiskerLeftIso (ofList (pairSigns g)) (β_ (ofList (pairSigns a)) (ofList (pairSigns n))) ≪≫
      eqToIso (prodList_endsLast g a n).symm

/-- The word which carries the pairs, on the bands. -/
theorem crossTo_pairsLast (g a n : ℕ) :
    crossTo (pairsLast g a n) (endBands g a ++ legsList (pt true) (pt false) n) =
      ⟨_, (pairsLastIso g a n).hom⟩ := by
  set Q := legsList (pt true) (pt false) g
  set A := legsList (pt true) (pt false) a
  set R := legsList (pt true) (pt false) n
  have h := (crossTo_shiftBy Q (blockWord true A.length R.length) (A ++ (R ++ []))).trans
    (congrArg (preTo Q) (crossTo_blockWord true A R []))
  rw [show Q.length = 2 * g from length_legsList _ _ _,
    show A.length = 2 * a from length_legsList _ _ _,
    show R.length = 2 * n from length_legsList _ _ _] at h
  have cast : ∀ {w : List (ℕ × Bool)} {L L' M M' : List RibbonCat} (hL : L = L') (hM : M' = M)
      {f : prodList L' ⟶ prodList M'}, crossTo w L' = ⟨M', f⟩ →
      crossTo w L = ⟨M, eqToHom (congrArg prodList hL) ≫ f ≫ eqToHom (congrArg prodList hM)⟩ := by
    intro w L L' M M' hL hM f h
    subst hL hM
    simpa using h
  refine (cast (L := endBands g a ++ R) (M := Q ++ R ++ A) (by simp [endBands, Q, A]) (by simp)
    h).trans ?_
  refine congrArg (Sigma.mk _) ?_
  rw [pairsLastIso, Iso.trans_hom, Iso.trans_hom, whiskerLeftIso_hom, eqToIso.hom, eqToIso.hom,
    braiding_eqToHom (prodList_legs a).symm (prodList_legs n).symm]
  simp only [MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom]
  have move : ∀ {X X' Y Y' : RibbonCat} (hX : X = X') (f : Y ⟶ Y'),
      X ◁ f = eqToHom (by rw [hX]) ≫ X' ◁ f ≫ eqToHom (by rw [hX]) := by
    rintro X X' Y Y' rfl f
    simp
  rw [move (prodList_legs g).symm (β_ _ _).hom]
  simp [crossPair, appendIso_hom, appendIso_inv, associator_hom_eq, associator_inv_eq,
    whiskerRight_prodList_nil, Q, A, R]

/-- **Carried cups** are cups to the right of the ends and legs. -/
theorem botMap_pairsLast (g a n : ℕ) :
    botMap g a n ≫ (pairsLastIso g a n).hom = (endsLegsIso g n).hom ≫ (ρ_ _).inv ≫
      prodList (legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) n) ◁
        (cupsMany (RibbonCat.cup true) a ≫ (legsIso (pt true) (pt false) a).inv) ≫
        (appendIso _ _).hom := by
  have key : ∀ {Z An Pa Pg Pn PE PL PM PM₀ Qa Qn : RibbonCat} (φ : 𝟙_ RibbonCat ⟶ Qa)
      (hg : Z = Pg) (ha : Qa = Pa) (hAn : An = Pn) (hn : An = Qn) (hE : Pg ⊗ Pa = PE)
      (hL : PE ⊗ Pn = PL) (h₁ : PL = Z ⊗ (Qa ⊗ Qn)) (h₂ : Z ⊗ (Qn ⊗ Qa) = PM)
      (hM₀ : Pg ⊗ Pn = PM₀) (hM : PM₀ ⊗ Pa = PM),
      ((((ρ_ Z).inv ≫ (eqToHom hg ⊗ₘ (φ ≫ eqToHom ha)) ≫ eqToHom hE) ⊗ₘ eqToHom hAn) ≫
          eqToHom hL) ≫ eqToHom h₁ ≫ Z ◁ (β_ Qa Qn).hom ≫ eqToHom h₂ =
        ((eqToHom hg ⊗ₘ eqToHom hAn) ≫ eqToHom hM₀) ≫ (ρ_ PM₀).inv ≫
          PM₀ ◁ (φ ≫ eqToHom ha) ≫ eqToHom hM := by
    intro Z An Pa Pg Pn PE PL PM PM₀ Qa Qn φ hg ha hAn hn hE hL h₁ h₂ hM₀ hM
    subst hg ha hAn hn hE hL hM₀ hM
    simp only [eqToHom_refl, Category.comp_id, id_tensorHom, tensorHom_id, id_whiskerRight,
      Category.id_comp]
    rw [← associator_hom_eq Z Qa An, ← associator_inv_eq Z An Qa]
    exact cup_pass_right Z An φ
  have e : ∀ k, (arcsIso k).inv ≫ (legsIso (pt true) (pt false) k).inv =
      eqToHom (prodList_legs k).symm := fun k => by
    rw [legsIso_inv, arcsIso_inv, eqToHom_trans]
  have e' : cupsMany (RibbonCat.cup true) a ≫ (legsIso (pt true) (pt false) a).inv =
      (cupsMany (RibbonCat.cup true) a ≫ (arcsIso a).hom) ≫ eqToHom (prodList_legs a).symm := by
    rw [legsIso_inv, arcsIso_hom, Category.assoc, eqToHom_trans]
  simp only [botMap, platCups, endsLegsIso, pairsLastIso, Iso.trans_hom, tensorIso_hom,
    Iso.symm_hom, whiskerLeftIso_hom, eqToIso.hom]
  rw [e, e', legsIso_inv, appendIso_hom, appendIso_hom, appendIso_hom, appendIso_hom]
  exact key (cupsMany (RibbonCat.cup true) a ≫ (arcsIso a).hom) _ _ _ (arcsObj_eq_ofList n) _ _ _
    _ _ _

/-- **Carried caps** are caps to the right of the ends and legs. -/
theorem pairsLast_endTop (g a n : ℕ) :
    endTop g a n = (pairsLastIso g a n).hom ≫ (appendIso _ _).inv ≫
      prodList (legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) n) ◁
        ((legsIso (pt true) (pt false) a).hom ≫ capsMany (cap' true) a) ≫ (ρ_ _).hom ≫
        (endsLegsIso g n).inv := by
  have key : ∀ {Z An Pa Pg Pn PE PL PM PM₀ Qa Qn : RibbonCat} (ψ : Qa ⟶ 𝟙_ RibbonCat)
      (hg : Pg = Z) (ha : Pa = Qa) (hAn : Pn = An) (hn : An = Qn) (hE : PE = Pg ⊗ Pa)
      (hL : PL = PE ⊗ Pn) (h₁ : PL = Z ⊗ (Qa ⊗ Qn)) (h₂ : Z ⊗ (Qn ⊗ Qa) = PM)
      (hM₀ : PM₀ = Pg ⊗ Pn) (hM : PM = PM₀ ⊗ Pa),
      eqToHom hL ≫ ((eqToHom hE ≫ (eqToHom hg ⊗ₘ (eqToHom ha ≫ ψ)) ≫ (ρ_ Z).hom) ⊗ₘ
          eqToHom hAn) =
        (eqToHom h₁ ≫ Z ◁ (β_ Qa Qn).hom ≫ eqToHom h₂) ≫ eqToHom hM ≫
          PM₀ ◁ (eqToHom ha ≫ ψ) ≫ (ρ_ PM₀).hom ≫ eqToHom hM₀ ≫
            (eqToHom hg ⊗ₘ eqToHom hAn) := by
    intro Z An Pa Pg Pn PE PL PM PM₀ Qa Qn ψ hg ha hAn hn hE hL h₁ h₂ hM₀ hM
    subst hg ha hAn hn hE hL hM₀ hM
    simp only [eqToHom_refl, Category.id_comp, id_tensorHom, tensorHom_id, Category.assoc,
      id_whiskerRight, Category.comp_id]
    rw [← associator_hom_eq Pg Pa Pn, ← associator_inv_eq Pg Pn Pa]
    exact (cap_pass_right Pg Pn ψ).symm
  have e : ∀ k, (legsIso (pt true) (pt false) k).hom ≫ (arcsIso k).hom =
      eqToHom (prodList_legs k) := fun k => by
    rw [legsIso_hom, arcsIso_hom, eqToHom_trans]
  have e' : (legsIso (pt true) (pt false) a).hom ≫ capsMany (cap' true) a =
      eqToHom (prodList_legs a) ≫ (arcsIso a).inv ≫ capsMany (cap' true) a := by
    rw [legsIso_hom, arcsIso_inv, eqToHom_trans_assoc]
  simp only [endTop, platEnd, endsLegsIso, pairsLastIso, Iso.trans_hom, Iso.trans_inv,
    tensorIso_inv, Iso.symm_inv, whiskerLeftIso_hom, eqToIso.hom]
  rw [e, e', legsIso_hom, appendIso_inv, appendIso_inv, appendIso_inv, appendIso_inv]
  exact key ((arcsIso a).inv ≫ capsMany (cap' true) a) _ _ _ (arcsObj_eq_ofList n) _ _ _ _ _ _

/-- The strands of the ends and legs among all. -/
theorem endsLegs_le (g a n : ℕ) : 2 * g + 2 * n ≤ 2 * (g + a) + 2 * n := by omega

theorem length_endBands_legs (g a n : ℕ) :
    (endBands g a ++ legsList (pt true) (pt false) n).length = 2 * (g + a) + 2 * n := by
  simp [endBands, length_legsList]
  omega

/-- **A braid below the cups** is one before the plat. -/
theorem bandsMap_comp_botMap (x : ↥(PureBraidGroup (2 * g + 2 * n))) :
    botMap g a n ≫ braidMap _ (length_endBands_legs g a n)
        (MulAut.conjNormal (wordProd (σNat _) (pairsLast g a n))⁻¹
          (PureBraidGroup.inclLE (endsLegs_le g a n) x)) =
      (endsLegsIso g n).hom ≫ braidMap _ (length_endsLegs g n) x ≫ (endsLegsIso g n).inv ≫
        botMap g a n := by
  have hM : (legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) n ++
      legsList (pt true) (pt false) a).length = 2 * (g + a) + 2 * n := by
    simp [length_legsList]; omega
  rw [← cancel_mono (pairsLastIso g a n).hom, Category.assoc, Category.assoc,
    braidMap_conj_comp (crossTo_pairsLast g a n) _ hM, ← Category.assoc, botMap_pairsLast,
    braidMap_inclLE (endsLegs_le g a n) _ _ (length_endsLegs g n) hM]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, botMap_pairsLast,
    Iso.inv_hom_id_assoc]

/-- The permutation of a plat beside the legs. -/
theorem crossTo_platWord {w : List (ℕ × Bool)} (hw : ∀ c ∈ w, c.1 + 1 < 2 * (g + a))
    (hb : permuteBy w (endBands g a) = endBands g a) :
    crossTo w (endBands g a ++ legsList (pt true) (pt false) n) =
      ⟨_, (appendIso _ _).inv ≫ (crossWord w (endBands g a) ≫ eqToHom (congrArg prodList hb)) ▷
        prodList (legsList (pt true) (pt false) n) ≫ (appendIso _ _).hom⟩ := by
  rw [crossTo_appendTo _ w _ fun c hc => by
    have := hw c hc; simp [endBands, length_legsList]; omega]
  exact congrArg (appendTo _) (sigma_cast hb _)

/-- The top is the permutation, then the caps. -/
theorem topMap_eq {w : List (ℕ × Bool)} (hb : permuteBy w (endBands g a) = endBands g a) :
    topMap g a n w hb = ((appendIso _ _).inv ≫ (crossWord w (endBands g a) ≫
        eqToHom (congrArg prodList hb)) ▷ prodList (legsList (pt true) (pt false) n) ≫
        (appendIso _ _).hom) ≫ endTop g a n := by
  rw [topMap, endTop, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]
  rfl

/-- **A braid above the permutation** is one after the plat. -/
theorem topMap_comp_bandsMap {w : List (ℕ × Bool)} (hw : ∀ c ∈ w, c.1 + 1 < 2 * (g + a))
    (hb : permuteBy w (endBands g a) = endBands g a) (x : ↥(PureBraidGroup (2 * g + 2 * n))) :
    braidMap _ (length_endBands_legs g a n)
        (MulAut.conjNormal (wordProd (σNat _) (w ++ pairsLast g a n))⁻¹
          (PureBraidGroup.inclLE (endsLegs_le g a n) x)) ≫ topMap g a n w hb =
      topMap g a n w hb ≫ (endsLegsIso g n).hom ≫ braidMap _ (length_endsLegs g n) x ≫
        (endsLegsIso g n).inv := by
  have hM : (legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) n ++
      legsList (pt true) (pt false) a).length = 2 * (g + a) + 2 * n := by
    simp [length_legsList]; omega
  have hconj : ∀ z : ↥(PureBraidGroup (2 * (g + a) + 2 * n)),
      MulAut.conjNormal (wordProd (σNat _) (w ++ pairsLast g a n))⁻¹ z =
        MulAut.conjNormal (wordProd (σNat _) w)⁻¹
          (MulAut.conjNormal (wordProd (σNat _) (pairsLast g a n))⁻¹ z) := fun z => by
    rw [wordProd_append, mul_inv_rev, map_mul, MulAut.mul_apply]
  rw [hconj, topMap_eq, ← Category.assoc,
    braidMap_conj_comp (crossTo_platWord hw hb) _ (length_endBands_legs g a n), Category.assoc,
    Category.assoc, pairsLast_endTop, ← Category.assoc (braidMap _ _ _),
    braidMap_conj_comp (crossTo_pairsLast g a n) _ hM,
    braidMap_inclLE (endsLegs_le g a n) _ _ (length_endsLegs g n) hM]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc]

/-- **A plat with twists below and above is the product part between the twists.** -/
theorem leafPlat_endsPlat {w : List (ℕ × Bool)} (hw : ∀ c ∈ w, c.1 + 1 < 2 * (g + a))
    (hb : permuteBy w (endBands g a) = endBands g a)
    (x₀ : ↥(PureBraidGroup (2 * (g + a)))) (xB xT : ↥(PureBraidGroup (2 * g + 2 * n)))
    (κ : Fin n → (pt true ⊗ pt false ⟶ 𝟙_ RibbonCat)) :
    leafPlat (length_endBands_legs g a n) (platCups g a)
        (MulAut.conjNormal (wordProd (σNat _) (w ++ pairsLast g a n))⁻¹
            (PureBraidGroup.inclLE (endsLegs_le g a n) xT) *
          PureBraidGroup.inclLE (Nat.le_add_right _ _) x₀ *
          MulAut.conjNormal (wordProd (σNat _) (pairsLast g a n))⁻¹
            (PureBraidGroup.inclLE (endsLegs_le g a n) xB))
        (platTop g a w hb) κ =
      productPlat xB xT (platCups g a ≫ braidMap (endBands g a)
        (by simp [endBands, length_legsList]; omega) x₀ ≫ platTop g a w hb) κ := by
  have hT : (appendIso (endBands g a) (legsList (pt true) (pt false) n)).inv ≫
      (platTop g a w hb ⊗ₘ (legsIso (pt true) (pt false) n).hom ≫ capsList κ) ≫ (ρ_ _).hom =
      topMap g a n w hb ≫ ofList (pairSigns g) ◁ capsList κ ≫ (ρ_ _).hom := by
    rw [topMap, Category.assoc, ← id_tensorHom (ofList (pairSigns g)),
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [leafPlat, hT, ← Category.assoc (platCups g a ⊗ₘ _) (appendIso _ _).hom, ← botMap,
    braidMap_mul, braidMap_mul, Category.assoc, Category.assoc,
    ← Category.assoc (braidMap _ _ _) (topMap g a n w hb), topMap_comp_bandsMap hw hb,
    ← Category.assoc (botMap g a n), bandsMap_comp_botMap,
    braidMap_inclLE _ _ _ (by simp [endBands, length_legsList]; omega) (length_endBands_legs g a n)]
  simp only [Category.assoc, botMap, topMap, Iso.hom_inv_id_assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.comp_id, Iso.inv_hom_id, tensorHom_id]
  rw [reassoc_of% (endsLegsIso_bandsMap xB), reassoc_of% (endsLegsIso_bandsMap xT)]
  simp only [productPlat, comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]

/-- The pairs of the cups of a plat and, in the order below its permutation, of its caps. -/
def endPairs (g a : ℕ) (w : List (ℕ × Bool)) : Set (ℕ × ℕ) :=
  {p | ∃ k < a, p = (2 * (g + k), 2 * (g + k) + 1) ∨
    p = ((permuteBy w (List.range (2 * (g + a)))).getD (2 * (g + k)) 0,
      (permuteBy w (List.range (2 * (g + a)))).getD (2 * (g + k) + 1) 0)}

/-- The place to which a word of crossings brings a strand. -/
theorem toPerm_wordProd_eq {N : ℕ} {w : List (ℕ × Bool)} {x i : Fin N}
    (h : (permuteBy w (List.range N))[(i : ℕ)]? = some (x : ℕ)) :
    BraidGroup.toPerm N (wordProd (σNat N) w) x = i := by
  have e := permuteBy_positions_ofFn (braidWordOf N w) fun j : Fin N => (j : ℕ)
  rw [permuteBy_braidWordOf w List.length_ofFn, mk_braidWordOf,
    show List.ofFn (fun j : Fin N => (j : ℕ)) = List.range N from
      List.ext_getElem (by simp) fun j h₁ h₂ => by simp] at e
  rw [e, List.getElem?_ofFn, dif_pos i.isLt, Option.some.injEq] at h
  exact ((Equiv.symm_apply_eq _).1 (Fin.ext h)).symm

/-- The places after the pairs are carried past the leaves. -/
theorem getElem?_pairsLast (g a n i : ℕ) (hi : i < 2 * (g + a) + 2 * n) :
    (permuteBy (pairsLast g a n) (List.range (2 * (g + a) + 2 * n)))[i]? =
      some (if i < 2 * g then i else if i < 2 * g + 2 * n then i + 2 * a else i - 2 * n) := by
  obtain ⟨A, B, C, hA, hB, hC, e⟩ : ∃ A B C : List ℕ, A = List.range' 0 (2 * g) ∧
      B = List.range' (2 * g) (2 * a) ∧ C = List.range' (2 * g + 2 * a) (2 * n) ∧
      List.range (2 * (g + a) + 2 * n) = A ++ (B ++ C) := by
    refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
    rw [List.range_eq_range', show 2 * (g + a) + 2 * n = 2 * g + (2 * a + 2 * n) by omega,
      ← List.range'_append_1, ← List.range'_append_1, Nat.zero_add]
  have hlA : A.length = 2 * g := by simp [hA]
  have hlB : B.length = 2 * a := by simp [hB]
  have hlC : C.length = 2 * n := by simp [hC]
  have h : permuteBy (pairsLast g a n) (A ++ (B ++ C)) = A ++ (C ++ B) := by
    rw [pairsLast, ← hlA, permuteBy_shiftBy, ← hlB, ← hlC]
    simpa using permuteBy_blockWord true B C []
  rw [e, h]
  simp only [List.getElem?_append, hlA, hlC]
  subst hA hB hC
  split_ifs <;> first
    | omega
    | (rw [List.getElem?_range' (by omega)]; simp only [Option.some.injEq]; omega)

/-- Straight strands after a word on the first ones. -/
theorem getElem?_permuteBy_range {N M : ℕ} {w : List (ℕ × Bool)} (hw : ∀ c ∈ w, c.1 + 1 < M)
    (hM : M ≤ N) (i : ℕ) (hi : i < N) :
    (permuteBy w (List.range N))[i]? =
      some (if i < M then (permuteBy w (List.range M)).getD i 0 else i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [List.range_add, (permuteBy_append_of_lt (G := fun _ _ => 0) _ fun c hc => by
    rw [List.length_range]; exact hw c hc).1]
  simp only [List.getElem?_append, length_permuteBy, List.length_range]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa [length_permuteBy] using h)]
    exact List.getElem?_eq_getElem _
  · simp [List.getElem?_map, List.getElem?_range (show i - M < d by omega)]
    omega

/-- A permutation of the first strands, then the pairs carried past the leaves. -/
theorem getElem?_platWord (g a n i : ℕ) {w : List (ℕ × Bool)}
    (hw : ∀ c ∈ w, c.1 + 1 < 2 * (g + a)) (hi : i < 2 * (g + a) + 2 * n) :
    (permuteBy (w ++ pairsLast g a n) (List.range (2 * (g + a) + 2 * n)))[i]? =
      some (if i < 2 * g then (permuteBy w (List.range (2 * (g + a)))).getD i 0
        else if i < 2 * g + 2 * n then i + 2 * a
        else (permuteBy w (List.range (2 * (g + a)))).getD (i - 2 * n) 0) := by
  obtain ⟨L, hL⟩ : ∃ L, L = permuteBy w (List.range (2 * (g + a) + 2 * n)) := ⟨_, rfl⟩
  have hlen : L.length = 2 * (g + a) + 2 * n := by simp [hL, length_permuteBy]
  have e : L = (List.range (2 * (g + a) + 2 * n)).map fun j => L.getD j 0 :=
    List.ext_getElem (by simp [hlen]) fun j h₁ h₂ => by simp [List.getElem?_eq_getElem h₁]
  rw [permuteBy_append, ← hL, e, ← map_permuteBy, List.getElem?_map, getElem?_pairsLast g a n i hi]
  simp only [Option.map_some, List.getD_eq_getElem?_getD, hL]
  split_ifs with h₁ h₂
  all_goals
    rw [getElem?_permuteBy_range hw (by omega) _ (by omega)]
    first
      | rw [if_pos (by omega)]
      | rw [if_neg (by omega)]
    simp [List.getD_eq_getElem?_getD]

/-- The legs go after the ends. -/
theorem toPerm_legs {w : List (ℕ × Bool)} (hw : ∀ c ∈ w, c.1 + 1 < 2 * (g + a))
    (b : Fin (2 * (g + a) + 2 * n)) (hb : 2 * (g + a) ≤ b.val) :
    (2 * g ≤ (BraidGroup.toPerm _ (wordProd (σNat _) (w ++ pairsLast g a n)) b).val ∧
      (BraidGroup.toPerm _ (wordProd (σNat _) (w ++ pairsLast g a n)) b).val < 2 * g + 2 * n) := by
  rw [toPerm_wordProd_eq (x := b) (i := ⟨b.val - 2 * a, by omega⟩) (by
    rw [getElem?_platWord g a n _ hw (by omega), if_neg (by simp only; omega),
      if_pos (by simp only; omega)]
    simp only [Option.some.injEq]
    omega)]
  constructor <;> simp only <;> omega

/-- The cap pairs are pairs of distinct strands. -/
theorem endPairs_lt {w : List (ℕ × Bool)} {p : ℕ × ℕ} (hp : p ∈ endPairs g a w) :
    p.1 < 2 * (g + a) ∧ p.2 < 2 * (g + a) ∧ p.1 ≠ p.2 := by
  obtain ⟨L, hL⟩ : ∃ L, L = permuteBy w (List.range (2 * (g + a))) := ⟨_, rfl⟩
  have hlen : L.length = 2 * (g + a) := by simp [hL, length_permuteBy]
  have hnd : L.Nodup := hL ▸ (permuteBy_perm _ _).nodup_iff.2 List.nodup_range
  obtain ⟨k, hk, rfl | rfl⟩ := hp
  · exact ⟨by simp only; omega, by simp only; omega, by simp⟩
  · simp only [← hL]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have hlt : ∀ z ∈ L, z < 2 * (g + a) := fun z hz =>
      List.mem_range.1 ((permuteBy_perm _ _).mem_iff.1 (hL ▸ hz))
    refine ⟨hlt _ (List.getElem_mem _), hlt _ (List.getElem_mem _), fun e => ?_⟩
    rw [hnd.getElem_inj_iff] at e
    omega

/-- **Twists of legs with ends and legs go to the ends of a plat.** -/
theorem exists_sameLinking_endsPlat {w : List (ℕ × Bool)} (hw : ∀ c ∈ w, c.1 + 1 < 2 * (g + a))
    (x₀ : ↥(PureBraidGroup (2 * (g + a))))
    (l : List (Fin (2 * (g + a) + 2 * n) × Fin (2 * (g + a) + 2 * n) × Bool))
    (hl : ∀ z ∈ l, 2 * (g + a) ≤ z.2.1.val ∧ ((∃ i < 2 * g, z.1.val = i ∨
      z.1.val = (permuteBy w (List.range (2 * (g + a)))).getD i 0) ∨ 2 * (g + a) ≤ z.1.val)) :
    ∃ xB xT : ↥(PureBraidGroup (2 * g + 2 * n)),
      xB ∈ Subgroup.closure {z | ∃ c b : Fin (2 * g + 2 * n), 2 * g ≤ b.val ∧ z = pureA c b} ∧
      xT ∈ Subgroup.closure {z | ∃ c b : Fin (2 * g + 2 * n), 2 * g ≤ b.val ∧ z = pureA c b} ∧
      PureBraid.SameLinking (2 * (g + a))
        (PureBraidGroup.inclLE (Nat.le_add_right _ _) x₀ * PureBraid.twists l)
        (MulAut.conjNormal (wordProd (σNat _) (w ++ pairsLast g a n))⁻¹
            (PureBraidGroup.inclLE (endsLegs_le g a n) xT) *
          PureBraidGroup.inclLE (Nat.le_add_right _ _) x₀ *
          MulAut.conjNormal (wordProd (σNat _) (pairsLast g a n))⁻¹
            (PureBraidGroup.inclLE (endsLegs_le g a n) xB)) := by
  refine PureBraid.exists_sameLinking_ends (K := 2 * g) (endsLegs_le g a n) _ _
    (fun b hb => by simpa using toPerm_legs (g := g) (a := a) (n := n) (w := []) (by simp) b hb)
    (fun b hb => toPerm_legs hw b hb) _ l fun z hz => ?_
  obtain ⟨hb, hc⟩ := hl z hz
  refine ⟨hb, ?_⟩
  rcases hc with ⟨i, hi, hc | hc⟩ | hc
  · refine Or.inl ?_
    rw [toPerm_wordProd_eq (x := z.1) (i := ⟨i, by omega⟩) (by
      rw [getElem?_pairsLast g a n _ (by omega), if_pos hi, hc])]
    simp only
    omega
  · refine Or.inr ?_
    rw [toPerm_wordProd_eq (x := z.1) (i := ⟨i, by omega⟩) (by
      rw [getElem?_platWord g a n _ hw (by omega), if_pos hi, hc])]
    simp only
    omega
  · exact Or.inr (toPerm_legs hw z.1 hc).2

/-- **Moves carry the twists of the leaves to the ends of a connected plat.** -/
theorem exists_moves_endsPlat {w : List (ℕ × Bool)} (hw : ∀ c ∈ w, c.1 + 1 < 2 * (g + a))
    (hconn : ∀ h : ℕ → Prop, (∀ i < 2 * g, h i) →
      (∀ i < 2 * g, h ((permuteBy w (List.range (2 * (g + a)))).getD i 0)) →
      (∀ k < a, h (2 * (g + k)) ↔ h (2 * (g + k) + 1)) →
      (∀ k < a, h ((permuteBy w (List.range (2 * (g + a)))).getD (2 * (g + k)) 0) ↔
        h ((permuteBy w (List.range (2 * (g + a)))).getD (2 * (g + k) + 1) 0)) →
      ∀ p < 2 * (g + a), h p)
    (y : ↥(PureBraidGroup (2 * (g + a) + 2 * n))) (t : Fin n → ℤ) :
    ∃ (x₀ : ↥(PureBraidGroup (2 * (g + a)))) (xB xT : ↥(PureBraidGroup (2 * g + 2 * n))),
      xB ∈ Subgroup.closure {z | ∃ c b : Fin (2 * g + 2 * n), 2 * g ≤ b.val ∧
        z = pureA c b} ∧
      xT ∈ Subgroup.closure {z | ∃ c b : Fin (2 * g + 2 * n), 2 * g ≤ b.val ∧
        z = pureA c b} ∧
      PureBraid.LeafMoves (2 * (g + a)) (endPairs g a w) y t
        (MulAut.conjNormal (wordProd (σNat _) (w ++ pairsLast g a n))⁻¹
            (PureBraidGroup.inclLE (endsLegs_le g a n) xT) *
          PureBraidGroup.inclLE (Nat.le_add_right _ _) x₀ *
          MulAut.conjNormal (wordProd (σNat _) (pairsLast g a n))⁻¹
            (PureBraidGroup.inclLE (endsLegs_le g a n) xB))
        t (MonoidHom.id _) id := by
  obtain ⟨x₁, l, hx₁, hl, hmoves⟩ := PureBraid.exists_moves_ends
    (pairs := endPairs g a w) (E := {p | ∃ i < 2 * g,
      p = i ∨ p = (permuteBy w (List.range (2 * (g + a)))).getD i 0})
    (fun p hp => endPairs_lt hp)
    (fun Q hE hQ p hp => hconn Q (fun i hi => hE i ⟨i, hi, Or.inl rfl⟩)
      (fun i hi => hE _ ⟨i, hi, Or.inr rfl⟩) (fun k hk => hQ (_, _) ⟨k, hk, Or.inl rfl⟩)
      (fun k hk => hQ (_, _) ⟨k, hk, Or.inr rfl⟩) p hp) y t
  obtain ⟨x₀, rfl⟩ : x₁ ∈ (PureBraidGroup.inclLE
      (show 2 * (g + a) ≤ 2 * (g + a) + 2 * n by omega)).range := by
    refine (Subgroup.closure_le _).2 ?_ hx₁
    rintro _ ⟨c, b, hc, hb, rfl⟩
    exact ⟨pureA ⟨c.val, hc⟩ ⟨b.val, hb⟩, PureBraidGroup.inclLE_mk_A _ _ _⟩
  obtain ⟨xB, xT, hxB, hxT, hsame⟩ := exists_sameLinking_endsPlat hw x₀ l hl
  exact ⟨x₀, xB, xT, hxB, hxT, hmoves.trans (.same hsame)⟩

omit g a n in
/-- A row of caps has a cap at each place. -/
theorem hasCapAt_capsMany {C : Type*} [Category C] [MonoidalCategory C] {s s' : C}
    (ev : s ⊗ s' ⟶ 𝟙_ C) (m : ℕ) (i : Fin m) :
    HasCapAt ((legsIso s s' m).hom ≫ capsMany ev m) (2 * i.val) := by
  have e : ∀ k : ℕ, capsList (fun _ : Fin k => ev) = capsMany ev k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun f => (ev ⊗ₘ f) ≫ (λ_ (𝟙_ C)).hom) ih
  exact e m ▸ hasCapAt_capsList (fun _ => ev) i

/-- **Slides over the pairs of a plat** do not change it up to what the linking decides. -/
theorem slotEq_plug_slide_endPairs {w : List (ℕ × Bool)}
    (hw : ∀ c ∈ w, c.1 + 1 < 2 * (g + a))
    (hb : permuteBy w (endBands g a) = endBands g a)
    (hℓ : (endBands g a).length = 2 * (g + a))
    {v' w' : RibbonCat} {α : Type*} {Ψ : (v' ⟶ w') → α} (θ : ℤ → ∀ A : RibbonCat, A ⟶ A)
    (c : ↥(PureBraidGroup n)) (t : Fin n → ℤ)
    (hlin : ∀ x y : ↥(PureBraidGroup (2 * (g + a) + 2 * n)),
      PureBraid.SameLinking (2 * (g + a)) x y →
      SlotEq Ψ (plug (RibbonCat.cup true) (cap' true) c (framedPlat (s := pt true) (s' := pt false)
          (cap' true) (endBands g a) hℓ (platCups g a) (platTop g a w hb) θ x t))
        (plug (RibbonCat.cup true) (cap' true) c (framedPlat (s := pt true) (s' := pt false)
          (cap' true) (endBands g a) hℓ (platCups g a) (platTop g a w hb) θ y t)))
    (x : ↥(PureBraidGroup (2 * (g + a) + 2 * n))) {u v z : Fin (2 * (g + a) + 2 * n)} (e : ℤ)
    (hp : (u.val, v.val) ∈ endPairs g a w) (hzu : z ≠ u) (hzv : z ≠ v)
    (hz : 2 * (g + a) ≤ z.val) :
    SlotEq Ψ (plug (RibbonCat.cup true) (cap' true) c (framedPlat (s := pt true) (s' := pt false)
        (cap' true) (endBands g a) hℓ (platCups g a) (platTop g a w hb) θ
          (x * (pureA u z * pureA v z) ^ e) t))
      (plug (RibbonCat.cup true) (cap' true) c (framedPlat (s := pt true) (s' := pt false)
        (cap' true) (endBands g a) hℓ (platCups g a) (platTop g a w hb) θ x t)) := by
  have hlen := length_endBands_legs g a n
  have hM : (legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) n ++
      legsList (pt true) (pt false) a).length = 2 * (g + a) + 2 * n := by
    simp [length_legsList]; omega
  have hM₀ := length_endsLegs g n
  -- the plat as cups, a braid and caps
  have hplat : ∀ y : ↥(PureBraidGroup (2 * (g + a) + 2 * n)),
      framedPlat (s := pt true) (s' := pt false) (cap' true) (endBands g a) hℓ (platCups g a)
          (platTop g a w hb) θ y t =
        botMap g a n ≫ braidMap _ hlen y ≫ topMap g a n w hb ≫
          ofList (pairSigns g) ◁ capsList (fun i => θ (t i) (pt true) ▷ pt false ≫ cap' true) ≫
            (ρ_ _).hom := fun y => by
    rw [framedPlat, leafPlat, botMap, topMap, ← id_tensorHom (ofList (pairSigns g))]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, Category.comp_id]
  obtain ⟨k, hk, hp | hp⟩ := hp
  · obtain ⟨hu, hv⟩ := Prod.mk.inj hp
    obtain ⟨β, hβ⟩ : ∃ β, β = wordProd (σNat (2 * (g + a) + 2 * n)) (pairsLast g a n) := ⟨_, rfl⟩
    have hu' : (BraidGroup.toPerm _ β u).val = 2 * g + 2 * n + 2 * k := by
      rw [hβ, toPerm_wordProd_eq (x := u) (i := ⟨2 * g + 2 * n + 2 * k, by omega⟩) (by
        rw [getElem?_pairsLast g a n _ (by omega), if_neg (by simp only; omega),
          if_neg (by simp only; omega)]
        simp only [Option.some.injEq]
        omega)]
    have hv' : (BraidGroup.toPerm _ β v).val = 2 * g + 2 * n + 2 * k + 1 := by
      rw [hβ, toPerm_wordProd_eq (x := v) (i := ⟨2 * g + 2 * n + 2 * k + 1, by omega⟩) (by
        rw [getElem?_pairsLast g a n _ (by omega), if_neg (by simp only; omega),
          if_neg (by simp only; omega)]
        simp only [Option.some.injEq]
        omega)]
    refine (hlin _ _ (PureBraid.sameLinking_slide β (u := u) (v := v) hz e x).1).trans (.of_eq ?_)
    obtain ⟨d, hd⟩ : ∃ d, d = (pureA (BraidGroup.toPerm _ β u)
        (BraidGroup.toPerm _ β z) * pureA (BraidGroup.toPerm _ β v)
        (BraidGroup.toPerm _ β z)) ^ e := ⟨_, rfl⟩
    rw [← hd]
    have hcup := (((hasCupAt_cupsMany (s := pt true) (s' := pt false)
      (RibbonCat.cup true) (⟨k, hk⟩ : Fin a)).append
      (legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) n)).comp
        ((endsLegsIso g n).hom ≫ (ρ_ _).inv)).absorbs hM (u := BraidGroup.toPerm _ β u)
      (v := BraidGroup.toPerm _ β v) (w := BraidGroup.toPerm _ β z)
      (by simp [length_legsList]; omega) (by simp [length_legsList]; omega) ((BraidGroup.toPerm _ β).injective.ne hzu)
      ((BraidGroup.toPerm _ β).injective.ne hzv) e
    rw [← hd, Category.assoc (endsLegsIso g n).hom, ← botMap_pairsLast] at hcup
    have habs : botMap g a n ≫ braidMap _ hlen (MulAut.conjNormal β⁻¹ d) = botMap g a n := by
      rw [← cancel_mono (pairsLastIso g a n).hom, Category.assoc, hβ,
        braidMap_conj_comp (crossTo_pairsLast g a n) hlen hM, ← Category.assoc, hcup]
    rw [hplat, hplat, braidMap_mul, Category.assoc, ← Category.assoc (botMap g a n), habs]
  · obtain ⟨hu, hv⟩ := Prod.mk.inj hp
    obtain ⟨β, hβ⟩ : ∃ β, β =
        wordProd (σNat (2 * (g + a) + 2 * n)) (w ++ pairsLast g a n) := ⟨_, rfl⟩
    have hu' : (BraidGroup.toPerm _ β u).val = 2 * g + 2 * n + 2 * k := by
      rw [hβ, toPerm_wordProd_eq (x := u) (i := ⟨2 * g + 2 * n + 2 * k, by omega⟩) (by
        rw [getElem?_platWord g a n _ hw (by omega), if_neg (by simp only; omega),
          if_neg (by simp only; omega), hu]
        exact congrArg some (congrArg (List.getD _ · 0) (by simp only; omega)))]
    have hv' : (BraidGroup.toPerm _ β v).val = 2 * g + 2 * n + 2 * k + 1 := by
      rw [hβ, toPerm_wordProd_eq (x := v) (i := ⟨2 * g + 2 * n + 2 * k + 1, by omega⟩) (by
        rw [getElem?_platWord g a n _ hw (by omega), if_neg (by simp only; omega),
          if_neg (by simp only; omega), hv]
        exact congrArg some (congrArg (List.getD _ · 0) (by simp only; omega)))]
    refine (hlin _ _ (PureBraid.sameLinking_slide β (u := u) (v := v) hz e x).2).trans (.of_eq ?_)
    obtain ⟨d, hd⟩ : ∃ d, d = (pureA (BraidGroup.toPerm _ β u)
        (BraidGroup.toPerm _ β z) * pureA (BraidGroup.toPerm _ β v)
        (BraidGroup.toPerm _ β z)) ^ e := ⟨_, rfl⟩
    rw [← hd]
    have hcap := (((hasCapAt_capsMany (s := pt true) (s' := pt false)
      (cap' true) a ⟨k, hk⟩).append
      (legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) n)).comp
        ((ρ_ _).hom ≫ (endsLegsIso g n).inv)).absorbs hM (u := BraidGroup.toPerm _ β u)
      (v := BraidGroup.toPerm _ β v) (w := BraidGroup.toPerm _ β z)
      (by simp only; omega) (by simp only; omega) ((BraidGroup.toPerm _ β).injective.ne hzu)
      ((BraidGroup.toPerm _ β).injective.ne hzv) e
    rw [← hd, Category.assoc] at hcap
    have habs : braidMap _ hlen (MulAut.conjNormal β⁻¹ d) ≫ topMap g a n w hb =
        topMap g a n w hb := by
      rw [hβ, wordProd_append, mul_inv_rev, map_mul, MulAut.mul_apply, topMap_eq,
        ← Category.assoc, braidMap_conj_comp (crossTo_platWord hw hb) hlen hlen, Category.assoc,
        pairsLast_endTop, ← Category.assoc (braidMap _ hlen _),
        braidMap_conj_comp (crossTo_pairsLast g a n) hlen hM]
      simp only [Category.assoc] at hcap ⊢
      rw [hcap]
    rw [hplat, hplat, braidMap_mul, Category.assoc, ← Category.assoc (braidMap _ hlen _)
      (topMap g a n w hb), habs]

end FiniteTypeFoundations

end
