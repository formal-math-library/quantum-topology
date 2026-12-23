/-
A plat of leaves which carry a product of braids, with the leaves doubled.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FramePlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Deletion
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.SlotRows
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.DoubledCaps
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.ShuffleStrands
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetFrames

/-!
# A plat with doubled leaves

Leaves which carry the product of two braids are, up to slots, two families of leaves, one for
each braid, on parallels of the legs.  The twists of parallels are their double braidings and
twists of each; sorted into the two families, the braid of the plat forgets to the given one on
either family.

## Main results

* `FiniteTypeFoundations.LinkedRings.plug_leafPlat_middle`: the plat between its ends.
* `FiniteTypeFoundations.CylinderLie.exists_doubledPlat`: the doubled plat.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open FiniteTypeFoundations.LinkedRings

universe u₁ u₂

noncomputable section

namespace FiniteTypeFoundations

namespace LinkedRings

variable {C : Type u₁} [Category.{u₂} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- **A plat under a braid is its middle between the morphisms of its ends.** -/
theorem plug_leafPlat_middle {Z T : C} {L : List C} {n N : ℕ}
    (hN : (L ++ legsList s s' n).length = N) (c : ↥(PureBraidGroup n)) (ι : Z ⟶ prodList L)
    (x : ↥(PureBraidGroup N)) (τ : prodList L ⟶ T) (κ : Fin n → (s ⊗ s' ⟶ 𝟙_ C)) :
    plug η ev c (leafPlat hN ι x τ κ) =
      ι ≫ ((ρ_ (prodList L)).inv ≫ prodList L ◁
          (clasped η ev n (braidMap (List.replicate n s) List.length_replicate c) ≫
            (legsIso s s' n).inv) ≫
        ((appendIso L (legsList s s' n)).hom ≫ braidMap (L ++ legsList s s' n) hN x ≫
          (appendIso L (legsList s s' n)).inv) ≫
        prodList L ◁ ((legsIso s s' n).hom ≫ capsList κ) ≫ (ρ_ (prodList L)).hom) ≫ τ := by
  have key : ∀ {A B : C} (j : 𝟙_ C ⟶ A) (e : A ⟶ B) (d : B ⟶ 𝟙_ C)
      (f : prodList L ⊗ B ⟶ prodList L ⊗ B),
      (ρ_ Z).inv ≫ Z ◁ j ≫ (ι ⊗ₘ e) ≫ f ≫ (τ ⊗ₘ d) ≫ (ρ_ T).hom =
        ι ≫ ((ρ_ (prodList L)).inv ≫ prodList L ◁ (j ≫ e) ≫ f ≫
          prodList L ◁ d ≫ (ρ_ (prodList L)).hom) ≫ τ := by
    intro A B j e d f
    simp only [Category.assoc, tensorHom_def' τ, tensorHom_def ι]
    rw [whisker_exchange_assoc ι j]
    monoidal
  rw [← key]
  simp [plug, leafPlat]

/-- Operations on first legs are event families if each is one. -/
theorem isEventFamily_of_mem_pairOps {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α} :
    ∀ {k : ℕ} (φ : Fin k → ∀ a : C, a ⟶ a),
      (∀ i (X : C), IsEventFamily Ψ fun a => X ◁ φ i a) →
      ∀ f ∈ pairOps φ, ∀ X : C, IsEventFamily Ψ fun a => X ◁ f a
  | 0, _, _ => fun f hf => by simp [pairOps] at hf
  | k + 1, φ, hφ => fun f hf X => by
    simp only [pairOps, List.mem_cons] at hf
    rcases hf with rfl | rfl | hf
    · exact hφ 0 X
    · exact (isEventFamily_whiskerRight (𝟙 X)).congr fun a => by simp
    · exact isEventFamily_of_mem_pairOps _ (fun i => hφ i.succ) f hf X

omit [BraidedCategory C] in
theorem capsList_const : ∀ k : ℕ, capsList (n := k) (fun _ => ev) = capsMany ev k
  | 0 => rfl
  | k + 1 => by simp [capsList, capsMany, capsList_const k]

end LinkedRings

namespace CylinderLie

variable {g m : ℕ}

private theorem prodList_frameBands_append (g : ℕ) (P : List RibbonCat) {p : RibbonCat}
    (hp : prodList P = p) :
    prodList (frameBands g ++ P) =
      arcsObj (pt true) (pt false) g ⊗ (arcsObj (pt true) (pt false) g ⊗ p) := by
  simp only [frameBands, List.append_assoc, ← prodList_append, prodList_legsList, hp]

private theorem prodList_midBands (g : ℕ) (P : List RibbonCat) {p : RibbonCat}
    (hp : prodList P = p) :
    prodList (legsList (pt true) (pt false) g ++ (P ++ legsList (pt true) (pt false) g)) =
      arcsObj (pt true) (pt false) g ⊗ (p ⊗ arcsObj (pt true) (pt false) g) := by
  simp only [← prodList_append, prodList_legsList, hp]

/-- The map of a braid on bands `P` in the middle, between the legs of the bottom arcs and of the
cups. -/
private def midMap (g : ℕ) {P : List RibbonCat} {p : RibbonCat} (hp : prodList P = p) {n : ℕ}
    (hn : (legsList (pt true) (pt false) g ++ (P ++ legsList (pt true) (pt false) g)).length = n)
    (y : ↥(PureBraidGroup n)) :
    arcsObj (pt true) (pt false) g ⊗ (p ⊗ arcsObj (pt true) (pt false) g) ⟶
      arcsObj (pt true) (pt false) g ⊗ (p ⊗ arcsObj (pt true) (pt false) g) :=
  eqToHom (prodList_midBands g P hp).symm ≫ braidMap _ hn y ≫ eqToHom (prodList_midBands g P hp)

private theorem braidMap_eq_wordMap {n : ℕ} {v : List (Fin (n - 1) × Bool)}
    {x : ↥(PureBraidGroup n)} (h : BraidGroup.mk n (FreeGroup.mk v) = x.1) (L : List RibbonCat)
    (hL : L.length = n) : braidMap L hL x = wordMap (positions v) L := by
  rw [show x = ⟨_, h ▸ x.2⟩ from Subtype.ext h.symm, braidMap, bandsHom_mk]

/-- Any bands in the places of the legs of the leaves are carried under the cups. -/
private theorem braidMap_carry {P : List RibbonCat} {p : RibbonCat} (hp : prodList P = p)
    (hP : P.length = 2 * m) (hL : (frameBands g ++ P).length = 2 * (g + m + g))
    (hn : (legsList (pt true) (pt false) g ++
      (P ++ legsList (pt true) (pt false) g)).length = 2 * (g + m + g))
    (y : ↥(PureBraidGroup (2 * (g + m + g)))) :
    eqToHom (prodList_frameBands_append g P hp).symm ≫
        braidMap (frameBands g ++ P) hL (legsLastBraid y) ≫
          eqToHom (prodList_frameBands_append g P hp) =
      arcsObj (pt true) (pt false) g ◁ (β_ (arcsObj (pt true) (pt false) g) p).hom ≫
        midMap g hp hn y ≫
          arcsObj (pt true) (pt false) g ◁ (β_ (arcsObj (pt true) (pt false) g) p).inv := by
  set Q := legsList (pt true) (pt false) g with hQ
  set b := arcsObj (pt true) (pt false) g
  have hb : prodList Q = b := prodList_legsList _ _ _
  have h := crossTo_block true Q Q P [] hb hp
  rw [show Q.length = 2 * g from length_legsList _ _ _, hP] at h
  have h' := crossTo_ofEq (L := frameBands g ++ P) (M := Q ++ (P ++ Q))
    (by simp [frameBands, hQ]) (by simp) h
  rw [whiskerLeft_cast hb, whiskerRight_prodList_nil] at h'
  obtain ⟨κ, hκ, hκe⟩ : ∃ κ : prodList (frameBands g ++ P) ⟶ prodList (Q ++ (P ++ Q)),
      crossTo (shiftBy (2 * g) (blockWord true (2 * g) (2 * m))) (frameBands g ++ P) = ⟨_, κ⟩ ∧
        κ = eqToHom (prodList_frameBands_append g P hp) ≫ b ◁ (β_ b p).hom ≫
          eqToHom (prodList_midBands g P hp).symm := by
    refine ⟨_, h', ?_⟩
    simp [crossPair, whiskerLeft_eqToHom, eqToHom_trans_assoc, MonoidalCategory.whiskerLeft_comp]
  have k := bandsHom_conj hL hn
    (vg := braidWordOf _ (shiftBy (2 * g) (blockWord true (2 * g) (2 * m))))
    (κ := κ) (w := legsLastBraid y) (z := y) (by
      rw [positions_braidWordOf fun c hc => lt_of_mem_carry hc]
      exact hκ) (by
      rw [mk_braidWordOf]
      show carryCups g m * ((carryCups g m)⁻¹ * y.1 * carryCups g m) = _
      simp only [carryCups, ← mul_assoc, mul_inv_cancel, one_mul])
  subst hκe
  simp only [midMap, Category.assoc] at k ⊢
  have e : braidMap (frameBands g ++ P) hL (legsLastBraid y) =
      (eqToHom (prodList_frameBands_append g P hp) ≫ b ◁ (β_ b p).hom ≫
        eqToHom (prodList_midBands g P hp).symm ≫ braidMap (Q ++ (P ++ Q)) hn y) ≫
          eqToHom (prodList_midBands g P hp) ≫ b ◁ (β_ b p).inv ≫
            eqToHom (prodList_frameBands_append g P hp).symm := by
    rw [k]
    simp [b]
  rw [e]
  simp [b, Q]

private theorem length_midBands (g m n : ℕ) (P : List RibbonCat) (hP : P.length = 2 * m)
    (hn : 2 * (g + m + g) = n) :
    (legsList (pt true) (pt false) g ++ (P ++ legsList (pt true) (pt false) g)).length = n := by
  simp [length_legsList, hP]
  omega

private theorem length_legsTwice (s s' : RibbonCat) (m : ℕ) :
    (legsList s s' m ++ legsList s s' m).length = 2 * (m + m) := by
  simp [length_legsList]
  omega

private theorem prodList_legsTwice (s s' : RibbonCat) (m : ℕ) :
    prodList (legsList s s' m ++ legsList s s' m) = arcsObj s s' m ⊗ arcsObj s s' m := by
  rw [← prodList_append, prodList_legsList]

/-- Between cups carried over them, a word and the braid it conjugates. -/
private theorem carried_conj {b p q : RibbonCat} (S : p ⟶ q) (T : q ⟶ q)
    (G : b ⊗ (q ⊗ b) ⟶ b ⊗ (q ⊗ b)) (X : b ⊗ (p ⊗ b) ⟶ b ⊗ (p ⊗ b))
    (h : b ◁ (S ▷ b) ≫ G ≫ b ◁ (T ▷ b) = X ≫ b ◁ (S ▷ b)) :
    b ◁ (b ◁ S) ≫ (b ◁ (β_ b q).hom ≫ G ≫ b ◁ (β_ b q).inv) ≫ b ◁ (b ◁ T) =
      (b ◁ (β_ b p).hom ≫ X ≫ b ◁ (β_ b p).inv) ≫ b ◁ (b ◁ S) := by
  have e₁ : b ◁ (b ◁ S) ≫ b ◁ (β_ b q).hom = b ◁ (β_ b p).hom ≫ b ◁ (S ▷ b) := by
    rw [← MonoidalCategory.whiskerLeft_comp, BraidedCategory.braiding_naturality_right,
      MonoidalCategory.whiskerLeft_comp]
  have e₂ : ∀ {p' : RibbonCat} (U : p' ⟶ q),
      b ◁ (β_ b p').inv ≫ b ◁ (b ◁ U) = b ◁ (U ▷ b) ≫ b ◁ (β_ b q).inv := fun U => by
    rw [← MonoidalCategory.whiskerLeft_comp, ← BraidedCategory.braiding_inv_naturality_left,
      MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, e₂]
  rw [reassoc_of% e₁, reassoc_of% h]

private theorem conj_middle {X Y LP LT LQ : RibbonCat} (eP : LP = Y) (eT : LT = Y) (eQ : LQ = X)
    (S : X ⟶ Y) (T : Y ⟶ Y) (GP : LP ⟶ LP) (GT : LT ⟶ LT) (GQ : LQ ⟶ LQ)
    (hP : GP = eqToHom (eP.trans eT.symm) ≫ GT ≫ eqToHom (eT.trans eP.symm))
    (h : (eqToHom eQ ≫ S ≫ eqToHom eT.symm) ≫ GT ≫ eqToHom eT ≫ T ≫ eqToHom eT.symm =
      GQ ≫ eqToHom eQ ≫ S ≫ eqToHom eT.symm) :
    S ≫ (eqToHom eP.symm ≫ GP ≫ eqToHom eP) ≫ T =
      (eqToHom eQ.symm ≫ GQ ≫ eqToHom eQ) ≫ S := by
  subst eP eT eQ hP
  simpa using h

/-- **The middle of the plat on pairs is that of two families**, sorted. -/
private theorem exists_sortedBraid (y : ↥(PureBraidGroup (2 * (g + m + g)))) (ts : Fin m → ℤ) :
    ∃ y₂ : ↥(PureBraidGroup (2 * (g + (m + m) + g))),
      (∀ (hL : (frameBands g ++ legsList (pt true ⊗ pt true) (pt false ⊗ pt false) m).length =
          2 * (g + m + g))
        (hL₂ : (frameBands g ++
          (legsList (pt true) (pt false) m ++ legsList (pt true) (pt false) m)).length =
            2 * (g + (m + m) + g)),
      arcsObj (pt true) (pt false) g ◁ (arcsObj (pt true) (pt false) g ◁
          shuffleArcs (pt true) (pt false) m) ≫
        (eqToHom (prodList_frameBands_append g _ (prodList_legsList _ _ m)).symm ≫
          braidMap _ hL (legsLastBraid y) ≫
            eqToHom (prodList_frameBands_append g _ (prodList_legsList _ _ m))) ≫
        arcsObj (pt true) (pt false) g ◁ (arcsObj (pt true) (pt false) g ◁
          arcTwists fun i => (pairMonodromy (pt true) ^ ts i).hom) =
      (eqToHom (prodList_frameBands_append g _ (prodList_legsTwice _ _ m)).symm ≫
          braidMap _ hL₂ (legsLastBraid y₂) ≫
            eqToHom (prodList_frameBands_append g _ (prodList_legsTwice _ _ m))) ≫
        arcsObj (pt true) (pt false) g ◁ (arcsObj (pt true) (pt false) g ◁
          shuffleArcs (pt true) (pt false) m)) ∧
      ∀ (c : Bool) (W : Finset (Fin (2 * (g + (m + m) + g)))),
        (∀ p, p ∈ W ↔ 2 * g + c.toNat * (2 * m) ≤ p.val ∧
          p.val < 2 * g + c.toNat * (2 * m) + 2 * m) →
        ∀ r : ↥(PureBraidGroup (2 * (g + (m + m) + g))) →*
          ↥(PureBraidGroup (2 * (g + (m + m) + g))),
        (∀ a b (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = PureBraidGroup.A a b →
          r x = if a ∈ W ∨ b ∈ W then 1 else x) →
        ∀ e : Fin (2 * (g + m + g)) → Fin (2 * (g + (m + m) + g)),
        (∀ p, (e p).val = if p.val < 2 * g + c.toNat * (2 * m) then p.val else p.val + 2 * m) →
        ∀ φ : ↥(PureBraidGroup (2 * (g + m + g))) →* ↥(PureBraidGroup (2 * (g + (m + m) + g))),
        (∀ (s t : Fin _) (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = PureBraidGroup.A s t →
          (φ x : BraidGroup _) = PureBraidGroup.A (e s) (e t)) → r y₂ = φ y := by
  set s := pt true with hs
  set s' := pt false with hs'
  set A := legsList s s' g with hA
  set Q := legsList s s' m with hQ
  set b := arcsObj s s' g
  have hlA : A.length = 2 * g := length_legsList _ _ _
  have hlQ : Q.length = 2 * m := length_legsList _ _ _
  have hlT : (twiceEach Q).length = 2 * (m + m) := by rw [length_twiceEach, hlQ]; omega
  have hn := length_midBands g m _ (pairEach Q) (by simp [hlQ]) rfl
  have hn₂ : (A ++ (twiceEach Q ++ A)).length = 2 * (g + (m + m) + g) :=
    length_midBands g (m + m) _ _ hlT rfl
  obtain ⟨ψ, hψ, hψr⟩ := exists_unpair Q A A hn hn₂
  obtain ⟨z, hz, hzr⟩ := exists_pairTwists ts A A hn₂
  set w := shiftBy (2 * g) (shuffleWord m)
  set v := braidWordOf (2 * (g + (m + m) + g)) w
  have hv : positions v = w := positions_braidWordOf fun c hc => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    have := lt_of_mem_shuffleWord m d hd
    simp only
    omega
  set B := BraidGroup.mk _ (FreeGroup.mk v)
  refine ⟨MulAut.conjNormal B⁻¹ (z * ψ y), fun hL hL₂ => ?_, fun c W hW r hr e he φ hφ =>
    forget_sortedPairs ψ z (fun σ W' hW' r' hr' e' he' φ' hφ' =>
      hψr σ W' (fun p => by rw [hW', hlA, hlQ]) r' hr' e' (fun q => by rw [he', hlA, hlQ]) φ' hφ')
      (fun W' r' hr' hp => hzr W' r' hr' (by rw [hlA]; exact hp)) hv c W hW r hr e he φ hφ y⟩
  -- the pairs are those of the legs
  have hP : prodList (pairEach Q) = arcsObj (s ⊗ s) (s' ⊗ s') m := by
    rw [hQ, ← legsList_pairEach, prodList_legsList]
  have hn' := length_midBands g m _ (legsList (s ⊗ s) (s' ⊗ s') m) (length_legsList _ _ _) rfl
  have hn₂' := length_midBands g (m + m) _ (Q ++ Q) (length_legsTwice _ _ _) rfl
  rw [braidMap_carry (prodList_legsList _ _ m) (length_legsList _ _ _) hL hn' y,
    braidMap_carry (prodList_legsTwice _ _ m) (length_legsTwice _ _ _) hL₂ hn₂']
  refine carried_conj _ _ _ _ ?_
  -- the word on the rows
  have k := crossTo_shuffleWord (s := s) (s' := s') m A A
  rw [hlA] at k
  have k' := crossTo_ofEq (L := A ++ ((Q ++ Q) ++ A)) (M := A ++ (twiceEach Q ++ A)) (by simp [hQ])
    rfl k
  have hbA : prodList A = b := prodList_legsList _ _ _
  obtain ⟨κ, hκ, hκe⟩ : ∃ κ : prodList (A ++ ((Q ++ Q) ++ A)) ⟶ prodList (A ++ (twiceEach Q ++ A)),
      crossTo w (A ++ ((Q ++ Q) ++ A)) = ⟨_, κ⟩ ∧
        κ = eqToHom (prodList_midBands g (Q ++ Q) (prodList_legsTwice s s' m)) ≫
          b ◁ (shuffleArcs s s' m ▷ b) ≫
            eqToHom ((prodList_twiceLegs A A m).trans (by rw [hbA])).symm := by
    refine ⟨_, k', ?_⟩
    rw [whiskerLeft_cast hbA, whiskerRight_cast hbA]
    simp [MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_trans_assoc]
  have hconj : κ ≫ braidMap (A ++ (twiceEach Q ++ A)) hn₂ (z * ψ y) =
      braidMap (A ++ ((Q ++ Q) ++ A)) hn₂' (MulAut.conjNormal B⁻¹ (z * ψ y)) ≫ κ :=
    bandsHom_conj hn₂' hn₂ (vg := v) (by rw [hv]; exact hκ) (by
      rw [MulAut.conjNormal_apply]
      simp only [B]
      group)
  have hpairs : braidMap (A ++ (legsList (s ⊗ s) (s' ⊗ s') m ++ A)) hn' y =
      eqToHom (by rw [legsList_pairEach]; exact prodList_unpair A Q A) ≫
        braidMap (A ++ (twiceEach Q ++ A)) hn₂ (ψ y) ≫
          eqToHom (by rw [legsList_pairEach]; exact (prodList_unpair A Q A).symm) := by
    rw [braidMap_congr (by rw [legsList_pairEach]) hn', hψ]
    simp [eqToHom_trans_assoc]
  have hT : braidMap (A ++ (twiceEach Q ++ A)) hn₂ (z * ψ y) =
      braidMap (A ++ (twiceEach Q ++ A)) hn₂ (ψ y) ≫
        eqToHom ((prodList_twiceLegs A A m).trans (by rw [hbA])) ≫
          b ◁ (arcTwists (fun i => (pairMonodromy s ^ ts i).hom) ▷ b) ≫
            eqToHom ((prodList_twiceLegs A A m).trans (by rw [hbA])).symm := by
    rw [braidMap_mul, hz, whiskerLeft_cast hbA, whiskerRight_cast hbA]
    simp [MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_trans_assoc]
  rw [hκe, hT] at hconj
  exact conj_middle _ _ _ _ _ _ _ _ hpairs hconj

private theorem prodList_frameBands_eq (g : ℕ) : prodList (frameBands g) =
    arcsObj (pt true) (pt false) g ⊗ arcsObj (pt true) (pt false) g := by
  simp only [frameBands, ← prodList_append, prodList_legsList]

private theorem whiskerLeft_frameBands (g : ℕ) {X Y : RibbonCat} (f : X ⟶ Y) :
    prodList (frameBands g) ◁ f =
      eqToHom (by rw [prodList_frameBands_eq, associator_eq]) ≫
        arcsObj (pt true) (pt false) g ◁ (arcsObj (pt true) (pt false) g ◁ f) ≫
          eqToHom (by rw [prodList_frameBands_eq, associator_eq]) := by
  rw [whiskerLeft_cast (prodList_frameBands_eq g), MonoidalCategory.tensor_whiskerLeft]
  simp [associator_hom_eq, associator_inv_eq, eqToHom_trans_assoc]

private theorem rowsIso_hom (s s' : RibbonCat) (m n : ℕ) :
    (rowsIso s s' m n).hom = eqToHom (arcsObj_add m n) := by
  simp [rowsIso, legsIso_hom, legsIso_inv, appendIso_hom, MonoidalCategory.tensorHom_def,
    whiskerLeft_eqToHom, eqToHom_whiskerRight]

/-- The plat on pairs is the plat on two rows, between arcs and the twisted caps. -/
private theorem pairsPlat_eq_rowsPlat {y : ↥(PureBraidGroup (2 * (g + m + g)))}
    {y₂ : ↥(PureBraidGroup (2 * (g + (m + m) + g)))} {ts : Fin m → ℤ}
    (hmid : ∀ (hL : (frameBands g ++
          legsList (pt true ⊗ pt true) (pt false ⊗ pt false) m).length = 2 * (g + m + g))
        (hL₂ : (frameBands g ++
          (legsList (pt true) (pt false) m ++ legsList (pt true) (pt false) m)).length =
            2 * (g + (m + m) + g)),
      arcsObj (pt true) (pt false) g ◁ (arcsObj (pt true) (pt false) g ◁
          shuffleArcs (pt true) (pt false) m) ≫
        (eqToHom (prodList_frameBands_append g _ (prodList_legsList _ _ m)).symm ≫
          braidMap _ hL (legsLastBraid y) ≫
            eqToHom (prodList_frameBands_append g _ (prodList_legsList _ _ m))) ≫
        arcsObj (pt true) (pt false) g ◁ (arcsObj (pt true) (pt false) g ◁
          arcTwists fun i => (pairMonodromy (pt true) ^ ts i).hom) =
      (eqToHom (prodList_frameBands_append g _ (prodList_legsTwice _ _ m)).symm ≫
          braidMap _ hL₂ (legsLastBraid y₂) ≫
            eqToHom (prodList_frameBands_append g _ (prodList_legsTwice _ _ m))) ≫
        arcsObj (pt true) (pt false) g ◁ (arcsObj (pt true) (pt false) g ◁
          shuffleArcs (pt true) (pt false) m))
    (hL : (frameBands g ++
      legsList (pt true ⊗ pt true) (pt false ⊗ pt false) m).length = 2 * (g + m + g))
    (J : 𝟙_ RibbonCat ⟶ arcsObj (pt true) (pt false) m ⊗ arcsObj (pt true) (pt false) m) :
    prodList (frameBands g) ◁ (J ≫ shuffleArcs (pt true) (pt false) m ≫
        (legsIso (pt true ⊗ pt true) (pt false ⊗ pt false) m).inv) ≫
      (appendIso (frameBands g) (legsList (pt true ⊗ pt true) (pt false ⊗ pt false) m)).hom ≫
      braidMap _ hL (legsLastBraid y) ≫
      (appendIso (frameBands g) (legsList (pt true ⊗ pt true) (pt false ⊗ pt false) m)).inv ≫
      prodList (frameBands g) ◁ ((legsIso (pt true ⊗ pt true) (pt false ⊗ pt false) m).hom ≫
        (arcTwists fun i => (pairMonodromy (pt true) ^ ts i).hom) ≫
          capsList fun i => (twistPowApp (ts i) (pt true) ⊗ₘ twistPowApp (ts i) (pt true)) ▷
            (pt false ⊗ pt false) ≫ pairCap (cap' true)) =
    prodList (frameBands g) ◁ (J ≫ (rowsIso (pt true) (pt false) m m).hom ≫
        (legsIso (pt true) (pt false) (m + m)).inv) ≫
      (appendIso (frameBands g) (legsList (pt true) (pt false) (m + m))).hom ≫
      braidMap _ (length_frameBands g (m + m)) (legsLastBraid y₂) ≫
      (appendIso (frameBands g) (legsList (pt true) (pt false) (m + m))).inv ≫
      prodList (frameBands g) ◁ ((legsIso (pt true) (pt false) (m + m)).hom ≫
        capsList fun a => framedCap (Fin.addCases ts ts a)) := by
  have hQQ := legsList_add (pt true) (pt false) m m
  have hκ : shuffleArcs (pt true) (pt false) m ≫
      capsList (fun i => (twistPowApp (ts i) (pt true) ⊗ₘ twistPowApp (ts i) (pt true)) ▷
        (pt false ⊗ pt false) ≫ pairCap (cap' true)) =
      eqToHom (arcsObj_add m m) ≫ capsList fun a => framedCap (Fin.addCases ts ts a) := by
    refine (shuffleArcs_capsList (cap' true) _).trans ?_
    refine Eq.trans ?_ (capsList_addCases rfl (fun i => framedCap (ts i))
      (fun i => framedCap (ts i)) _ (fun i => congrArg framedCap (Fin.addCases_left i))
      fun j => congrArg framedCap (Fin.addCases_right j)).symm
    simp only [twistPowApp_pt]
    rfl
  have h := congrArg (fun f => f ≫ arcsObj (pt true) (pt false) g ◁ (arcsObj (pt true) (pt false) g ◁
      capsList fun i => (twistPowApp (ts i) (pt true) ⊗ₘ twistPowApp (ts i) (pt true)) ▷
        (pt false ⊗ pt false) ≫ pairCap (cap' true)))
    (hmid hL (hQQ ▸ length_frameBands g (m + m)))
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hκ] at h
  rw [braidMap_congr (congrArg (frameBands g ++ ·) hQQ)]
  simp only [MonoidalCategory.whiskerLeft_comp, whiskerLeft_frameBands, rowsIso_hom, legsIso_inv,
    legsIso_hom, appendIso_hom, appendIso_inv, whiskerLeft_eqToHom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at h ⊢
  rw [reassoc_of% h]

/-- **The doubled plat.**  Leaves which carry `c * d` are two families which carry `c` and `d`,
with a braid which is the given one on either family when the other is forgotten. -/
theorem exists_doubledPlat {α : Type*} {v w : RibbonCat} {Ψ : (v ⟶ w) → α}
    (hpair : ∀ σ B E, SlotEq Ψ (linkedPair (cup true) (cap' true) σ B E) (clasp σ B E))
    (htwist : ∀ (t : ℤ) (X : RibbonCat), IsEventFamily Ψ fun a => X ◁ twistPowApp t a)
    {Z T : RibbonCat} (ι : Z ⟶ prodList (frameBands g)) (τ : prodList (frameBands g) ⟶ T)
    (c d : ↥(PureBraidGroup m)) (y : ↥(PureBraidGroup (2 * (g + m + g)))) (ts : Fin m → ℤ) :
    ∃ y₂ : ↥(PureBraidGroup (2 * (g + (m + m) + g))),
      SlotEq Ψ
        (plug (cup true) (cap' true) (c * d) (leafPlat (length_frameBands g m) ι (legsLastBraid y) τ
          fun a => framedCap (ts a)))
        (plug (cup true) (cap' true) (besideBraid c d)
          (leafPlat (length_frameBands g (m + m)) ι (legsLastBraid y₂) τ
            fun a => framedCap (Fin.addCases ts ts a))) ∧
      (∀ r : ↥(PureBraidGroup (2 * (g + (m + m) + g))) →*
          ↥(PureBraidGroup (2 * (g + (m + m) + g))),
        (∀ (a b : Fin _) (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = PureBraidGroup.A a b →
          r x = if a ∈ leafStrands g (m + m) 0 m ∨ b ∈ leafStrands g (m + m) 0 m then 1 else x) →
        ∀ e : Fin (2 * (g + m + g)) → Fin (2 * (g + (m + m) + g)),
        (∀ p, (e p).val = if p.val < 2 * g then p.val else p.val + 2 * m) →
        ∀ φ : ↥(PureBraidGroup (2 * (g + m + g))) →* ↥(PureBraidGroup (2 * (g + (m + m) + g))),
        (∀ (s t : Fin _) (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = PureBraidGroup.A s t →
          (φ x : BraidGroup _) = PureBraidGroup.A (e s) (e t)) → r y₂ = φ y) ∧
      (∀ r : ↥(PureBraidGroup (2 * (g + (m + m) + g))) →*
          ↥(PureBraidGroup (2 * (g + (m + m) + g))),
        (∀ (a b : Fin _) (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = PureBraidGroup.A a b →
          r x = if a ∈ leafStrands g (m + m) m (m + m) ∨ b ∈ leafStrands g (m + m) m (m + m) then 1
            else x) →
        ∀ e : Fin (2 * (g + m + g)) → Fin (2 * (g + (m + m) + g)),
        (∀ p, (e p).val = if p.val < 2 * (g + m) then p.val else p.val + 2 * m) →
        ∀ φ : ↥(PureBraidGroup (2 * (g + m + g))) →* ↥(PureBraidGroup (2 * (g + (m + m) + g))),
        (∀ (s t : Fin _) (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = PureBraidGroup.A s t →
          (φ x : BraidGroup _) = PureBraidGroup.A (e s) (e t)) → r y₂ = φ y) := by
  obtain ⟨y₂, hmid, hforget⟩ := exists_sortedBraid y ts
  refine ⟨y₂, ?_, fun r hr e he φ hφ => ?_, fun r hr e he φ hφ => ?_⟩
  rotate_left
  · exact hforget false _ (fun p => by simp [leafStrands]; omega) r hr e
      (fun p => by rw [he]; simp) φ hφ
  · exact hforget true _ (fun p => by simp [leafStrands]; omega) r hr e
      (fun p => by rw [he]; simp [Nat.mul_add]) φ hφ
  set η : 𝟙_ RibbonCat ⟶ pt true ⊗ pt false := cup true
  set ev : pt true ⊗ pt false ⟶ 𝟙_ RibbonCat := cap' true
  obtain ⟨vc, hvc⟩ := exists_mk_eq c.1
  obtain ⟨vd, hvd⟩ := exists_mk_eq d.1
  obtain ⟨vx, hvx⟩ := exists_mk_eq (legsLastBraid y).1
  have hlen : (frameBands g).length + 2 * m = 2 * (g + m + g) := by
    simp [frameBands, length_legsList]; omega
  let F := fun P : List RibbonCat => platFamily (frameBands g) vx P ≫
    prodList (frameBands g) ◁ bandOps (pairOps fun i => twistPowApp (ts i)) P
  have hF : IsEventFamilyEach Ψ (2 * m) F :=
    (isEventFamilyEach_platFamily η ev hpair (frameBands g)
      (hvx ▸ (legsLastBraid y).2) hlen).comp
      (isEventFamilyEach_bandOps _ (isEventFamily_of_mem_pairOps _ fun i X => htwist (ts i) X)
        (prodList (frameBands g)) (2 * m))
  have h := ((hF.doubleCappedRow η ev hpair
    (permuteBy_positions_of_mem (hvc ▸ c.2) List.length_range)
    (permuteBy_positions_of_mem (hvd ▸ d.2) List.length_range)).comp_right τ).comp_left ι
  refine ((SlotEq.of_eq ?_).trans h).trans (.of_eq ?_)
  · rw [plug_leafPlat_middle, braidMap_mul, braidMap_eq_wordMap hvc, braidMap_eq_wordMap hvd,
      braidMap_eq_wordMap hvx]
    simp only [F, platFamily]
    rw [← capsList_const]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc (prodList (frameBands g)) (bandOps _ _)]
    erw [bandOps_pairOps_capsList]
    simp [framedCap, twistPowApp_pt, ev]
    rfl
  · rw [plug_leafPlat_middle, clasped_besideBraid, 
      ← braidMap_eq_wordMap hvc _ List.length_replicate,
      ← braidMap_eq_wordMap hvd _ List.length_replicate]
    simp only [F, platFamily, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc (prodList (frameBands g)) (bandOps _ _),
      ← capsList_const, bandOps_pairOps_capsList]
    simp only [twistPowApp_pair, comp_whiskerRight, Category.assoc]
    rw [capsList_twists]
    rw [← braidMap_eq_wordMap hvx _ (by simp [frameBands, length_legsList]; omega)]
    have hM := pairsPlat_eq_rowsPlat hmid (by simp [frameBands, length_legsList]; omega)
      ((λ_ (𝟙_ RibbonCat)).inv ≫ (clasped η ev m (braidMap _ List.length_replicate c) ⊗ₘ
        clasped η ev m (braidMap _ List.length_replicate d)))
    simp only [Category.assoc] at hM
    exact congrArg (fun f => ι ≫ (ρ_ _).inv ≫ f) ((reassoc_of% hM) ((ρ_ _).hom ≫ τ))

end CylinderLie

end FiniteTypeFoundations

end
