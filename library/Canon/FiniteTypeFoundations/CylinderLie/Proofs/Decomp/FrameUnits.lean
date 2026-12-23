/-
Leaves split into the leaves of a frame.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FramePlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.CrossedBlocks
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCapTensor
import Canon.Lemmas.Braid.Combing.Generation
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetFrames
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LeafUnits

/-!
# Leaves split into the leaves of a frame

The braid of a frame with the legs of its leaves last is, modulo slides and commutators, the
twists of the arcs of the product followed by one letter for each clasped leaf or pair of leaves.
So a braid with the image of the empty frame after the legs are forgotten is carried by moves to
the braid of a frame.

## Main results

* `FiniteTypeFoundations.CylinderLie.exists_conj_legsLast`, `forget_frameLegsBraid`,
  `slideClass_frameLegsBraid`.
* `FiniteTypeFoundations.CylinderLie.exists_moves_frame`.
-/

open Braid Braid.PureBraidGroup
open Braid.BraidGroup (toPerm σNat)
open FiniteTypeFoundations FiniteTypeFoundations.PureBraid FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g n : ℕ}

/-- The strands of a frame counted with its legs last. -/
theorem two_mul_frame (g n : ℕ) : 2 * (g + n + g) = 2 * (g + g) + 2 * n := by omega

/-- A braid on as many strands. -/
private theorem exists_castHom {N M : ℕ} (h : N = M) :
    ∃ φ : ↥(PureBraidGroup N) →* ↥(PureBraidGroup M), (∀ y, h ▸ y = φ y) ∧
      ∀ a b, φ (pureA a b) = pureA (a.cast h) (b.cast h) := by
  subst h
  exact ⟨MonoidHom.id _, fun _ => rfl, fun _ _ => rfl⟩

/-- The place of a strand of a frame when the legs are carried last. -/
def legsPlace (g n : ℕ) (a : Fin (2 * (g + n + g))) : Fin (2 * (g + g) + 2 * n) :=
  (toPerm _ (carryCups g n)⁻¹ a).cast (two_mul_frame g n)

/-- The crossings which carry the cups, as a word. -/
theorem exists_word_carryCups (g n : ℕ) :
    ∃ v : List (Fin (2 * (g + n + g) - 1) × Bool),
      positions v = shiftBy (2 * g) (blockWord true (2 * g) (2 * n)) ∧
        BraidGroup.mk _ (FreeGroup.mk v) = carryCups g n :=
  ⟨_, positions_braidWordOf fun _ hc => lt_of_mem_carry hc, mk_braidWordOf _⟩

/-- Where the cups are carried from. -/
theorem val_carryCups (g n : ℕ) (a : Fin (2 * (g + n + g))) :
    (toPerm _ (carryCups g n) a).val = if a.val < 2 * g then a.val
      else if a.val < 2 * g + 2 * g then a.val + 2 * n else a.val - 2 * g := by
  obtain ⟨v, hv, hv'⟩ := exists_word_carryCups g n
  rw [← hv', toPerm_blockWord hv (by omega)]
  have := a.isLt
  split_ifs <;> omega

/-- The bottom arcs stay, the cups come next and the legs of the leaves last. -/
theorem val_legsPlace (g n : ℕ) (a : Fin (2 * (g + n + g))) :
    (legsPlace g n a).val = if a.val < 2 * g then a.val
      else if a.val < 2 * g + 2 * n then a.val + 2 * g else a.val - 2 * n := by
  have h := val_carryCups g n (toPerm _ (carryCups g n)⁻¹ a)
  rw [map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  simp only [legsPlace, Fin.val_cast, map_inv, Equiv.Perm.inv_def]
  have hlt := ((toPerm _ (carryCups g n)).symm a).isLt
  generalize ((toPerm _ (carryCups g n)).symm a).val = p at h hlt ⊢
  have := a.isLt
  split_ifs at h ⊢ <;> omega

/-- **A twist with the legs carried last** is the twist of the places, conjugated. -/
theorem exists_conj_legsLast (h : 2 * (g + n + g) = 2 * (g + g) + 2 * n)
    (a b : Fin (2 * (g + n + g))) :
    ∃ q : ↥(PureBraidGroup (2 * (g + g) + 2 * n)),
      h ▸ legsLastBraid (pureA a b) = q * pureA (legsPlace g n a) (legsPlace g n b) * q⁻¹ := by
  obtain ⟨φ, hφ, hφA⟩ := exists_castHom h
  obtain ⟨q, hq, e⟩ := Combing.exists_conj_A (carryCups g n)⁻¹ a b
  refine ⟨φ ⟨q, hq⟩, ?_⟩
  rw [hφ, show legsLastBraid (pureA a b) = ⟨q, hq⟩ *
    pureA (toPerm _ (carryCups g n)⁻¹ a) (toPerm _ (carryCups g n)⁻¹ b) * ⟨q, hq⟩⁻¹ from
      Subtype.ext (by rw [inv_inv] at e; simpa [legsLastBraid, pureA] using e)]
  simp only [legsPlace, map_mul, map_inv, hφA]

/-- The twists of the arcs of the product, among bands. -/
def productTwists (g : ℕ) : List (Fin (2 * (g + g)) × Fin (2 * (g + g)) × Bool) :=
  (List.finRange g).map fun i => (⟨2 * i.val + 1, by omega⟩, ⟨2 * g + 2 * i.val, by omega⟩, false)

/-- A product over lists is the product of their products. -/
private theorem prod_map_flatMap {ι κ M : Type*} [Monoid M] (F : ι → List κ) (c : κ → M) (l : List ι) :
    ((l.flatMap F).map c).prod = (l.map fun x => ((F x).map c).prod).prod := by
  induction l <;> simp [*]

/-- A product with factors which a homomorphism kills left out. -/
private theorem map_prod_filter {G H ι : Type*} [Group G] [Group H] (r : G →* H) (c : ι → G)
    (p : ι → Bool) : ∀ l : List ι, (∀ x ∈ l, p x = false → r (c x) = 1) →
      r (l.map c).prod = r ((l.filter p).map c).prod
  | [], _ => rfl
  | x :: l, h => by
    have ih := map_prod_filter r c p l fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases hp : p x <;> simp [hp, ih, h x List.mem_cons_self]

/-- **With the legs forgotten the braid of a frame** is the twists of the arcs of the product. -/
theorem forget_frameLegsBraid (col : Fin n → LeafSite g n)
    (h : 2 * (g + n + g) = 2 * (g + g) + 2 * n)
    (r : ↥(PureBraidGroup (2 * (g + g) + 2 * n)) →* ↥(PureBraidGroup (2 * (g + g) + 2 * n)))
    (hr : ∀ a b : Fin (2 * (g + g) + 2 * n), ∀ z : ↥(PureBraidGroup (2 * (g + g) + 2 * n)),
      (z : BraidGroup (2 * (g + g) + 2 * n)) = A a b →
      r z = if 2 * (g + g) ≤ a.val ∨ 2 * (g + g) ≤ b.val then 1 else z) :
    r (h ▸ frameLegsBraid col) = r (twists (bandTwists n (productTwists g))) := by
  obtain ⟨φ, hφ, hφA⟩ := exists_castHom h
  obtain ⟨r', hr'⟩ := PureBraid.exists_forget (leafStrands g n 0 n)
  let κ := MulAut.conjNormal (H := PureBraidGroup (2 * (g + n + g))) (carryCups g n)
  let Φ := φ.comp (κ.symm : ↥(PureBraidGroup (2 * (g + n + g))) →* _)
  have hΦ : ∀ z, Φ z = h ▸ legsLastBraid z := fun z => by
    rw [hφ]
    exact congrArg φ (Subtype.ext (by
      simp [κ, legsLastBraid, MulAut.conjNormal_symm_apply]))
  -- the forgotten strands of the frame are the forgotten legs
  have hkill : r.comp Φ = (r.comp Φ).comp r' := PureBraid.hom_ext fun a b => by
    show r (Φ (pureA a b)) = r (Φ (r' (pureA a b)))
    rw [hr' a b _ rfl]
    split_ifs with hab
    · obtain ⟨q, hq⟩ := exists_conj_legsLast h a b
      have e : r (pureA (legsPlace g n a) (legsPlace g n b)) = 1 := by
        rw [hr _ _ _ rfl, if_pos]
        simp only [leafStrands, Finset.mem_filter, Finset.mem_univ, true_and] at hab
        simp only [val_legsPlace]
        rcases hab with hab | hab
        · left; split_ifs <;> omega
        · right; split_ifs <;> omega
      rw [map_one, map_one, hΦ, hq]
      simp [e]
    · rfl
  let B := (List.finRange g).map fun i : Fin g =>
    claspBraid (2 * (g + n + g)) (2 * i.val + 1, 2 * g + 2 * i.val)
  -- the braid of the frame forgets to the conjugate of the twists of the product
  have hframe : r' (frameBraid col) = r' (κ B.prod) := by
    have hfil : (framePairs col).filter (avoids g 0 n) =
        (List.finRange g).reverse.map fun i : Fin g => (2 * i.val + 1, 2 * (g + n + i.val)) := by
      rw [framePairs, List.filter_append, List.filter_flatMap, List.filter_flatMap,
        List.flatMap_eq_nil_iff.2 fun a _ =>
          (filter_strands_inside (Nat.zero_le _) a.isLt (col a)).1, List.nil_append,
        List.map_eq_flatMap]
      refine List.flatMap_congr fun i _ => ?_
      rw [List.filter_append, List.filter_append, List.filter_flatMap, List.filter_flatMap,
        List.flatMap_eq_nil_iff.2 fun a _ =>
          (filter_strands_inside (Nat.zero_le _) a.isLt (col a)).2.1 i,
        List.flatMap_eq_nil_iff.2 fun a _ =>
          (filter_strands_inside (Nat.zero_le _) a.isLt (col a)).2.2 i]
      have := i.isLt
      simp [avoids]
      omega
    rw [frameBraid, map_prod_filter r' _ (avoids g 0 n) _ fun pq hpq hp => ?_,
      List.filter_reverse, hfil, ← List.map_reverse, List.reverse_reverse, List.map_map,
      map_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
    · refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      obtain ⟨v, hv, hv'⟩ := exists_word_carryCups g n
      have hi := i.isLt
      have e := PureBraid.forget_conj hr' v (by
        rw [hv]
        refine crossingsMeet_shiftBy_blockWord true (by simp; omega) (Or.inr fun k hk hk' => ?_)
        have hk'' : k < 2 * (g + n + g) := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk'', dif_pos, Option.getD_some,
          decide_eq_true_eq, hv', leafStrands, Finset.mem_filter, Finset.mem_univ, true_and,
          val_carryCups]
        split_ifs <;> omega) ⟨2 * i.val + 1, by omega⟩ ⟨2 * g + 2 * i.val, by omega⟩
      rw [hv'] at e
      simp only [Function.comp_apply, claspBraid]
      rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩]
      change r' (pureA _ _)⁻¹ = r' (κ (pureA _ _)⁻¹)
      rw [map_inv, map_inv κ, map_inv, inv_inj]
      refine Eq.trans ?_ e.symm
      have e₁ : toPerm _ (carryCups g n) ⟨2 * i.val + 1, by omega⟩ = ⟨2 * i.val + 1, by omega⟩ := by
        ext
        rw [val_carryCups, if_pos (by simp; omega)]
      have e₂ : toPerm _ (carryCups g n) ⟨2 * g + 2 * i.val, by omega⟩ =
          ⟨2 * (g + n + i.val), by omega⟩ := by
        ext
        rw [val_carryCups, if_neg (by simp), if_pos (by simp)]
        simp
        omega
      simp only [e₁, e₂]
      rfl
    · have := lt_of_mem_framePairs (List.mem_reverse.1 hpq)
      rw [claspBraid, dif_pos ⟨by omega, this.2⟩]
      change r' (pureA _ _)⁻¹ = 1
      rw [map_inv, hr' _ _ _ rfl, if_pos, inv_one]
      simp only [avoids, decide_eq_false_iff_not] at hp
      simp only [leafStrands, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hB : Φ (κ B.prod) = twists (bandTwists n (productTwists g)) := by
    show φ (κ.symm (κ B.prod)) = _
    rw [MulEquiv.symm_apply_apply, map_list_prod, twists]
    simp only [B, productTwists, bandTwists, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    have := i.isLt
    simp only [Function.comp_apply, claspBraid, Bool.false_eq_true, if_false]
    rw [dif_pos ⟨by omega, by omega⟩]
    change φ (pureA _ _)⁻¹ = _
    rw [map_inv, hφA]
    rfl
  rw [show h ▸ frameLegsBraid col = Φ (frameBraid col) from (hΦ _).symm, ← hB]
  calc r (Φ (frameBraid col)) = r (Φ (r' (frameBraid col))) := DFunLike.congr_fun hkill _
    _ = r (Φ (r' (κ B.prod))) := by rw [hframe]
    _ = r (Φ (κ B.prod)) := (DFunLike.congr_fun hkill _).symm

/-- The class of a clasp of a frame with the legs carried last, modulo slides. -/
def placedClass (g n : ℕ) (pq : ℕ × ℕ) :
    Abelianization ↥(PureBraidGroup (2 * (g + g) + 2 * n)) ⧸
      slideClasses (2 * (g + g)) (consecutivePairs (g + g)) (2 * (g + g) + 2 * n) :=
  slideClass (2 * (g + g)) (consecutivePairs (g + g))
    ((two_mul_frame g n) ▸ legsLastBraid (claspBraid (2 * (g + n + g)) pq))

/-- A clasp with the legs carried last has the class of the twist of the places. -/
theorem placedClass_eq {p q : ℕ} (hp : p < 2 * (g + n + g)) (hq : q < 2 * (g + n + g)) :
    placedClass g n (p, q) = twistClass (2 * (g + g)) (consecutivePairs (g + g))
      (legsPlace g n ⟨p, hp⟩, legsPlace g n ⟨q, hq⟩, false) := by
  obtain ⟨φ, hφ, -⟩ := exists_castHom (two_mul_frame g n)
  obtain ⟨c, hc⟩ := exists_conj_legsLast (two_mul_frame g n) ⟨p, hp⟩ ⟨q, hq⟩
  rw [hφ] at hc
  rw [placedClass, hφ, claspBraid, dif_pos ⟨hp, hq⟩,
    show legsLastBraid (⟨(A (⟨p, hp⟩ : Fin (2 * (g + n + g))) ⟨q, hq⟩)⁻¹,
      inv_mem (A_mem _ _)⟩ : ↥(PureBraidGroup (2 * (g + n + g)))) =
      (legsLastBraid (pureA ⟨p, hp⟩ ⟨q, hq⟩))⁻¹ from
        Subtype.ext (by simp [legsLastBraid, pureA, mul_assoc]),
    map_inv, map_inv, hc, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  rfl

/-- The letters of a place of a leaf: of a pair, at the first of its leaves. -/
def siteClass (a : Fin n) (x : LeafSite g n) :
    Abelianization ↥(PureBraidGroup (2 * (g + g) + 2 * n)) ⧸
      slideClasses (2 * (g + g)) (consecutivePairs (g + g)) (2 * (g + g) + 2 * n) :=
  match x with
  | .bottom i σ => twistClass _ _ (letterTwist (a, Sum.inl (i.castAdd g), σ))
  | .top i σ => twistClass _ _ (letterTwist (a, Sum.inl (i.natAdd g), σ))
  | .pair b σ => if a < b then twistClass _ _ (letterTwist (a, Sum.inr b, σ)) else 1
  | .free _ => 1

/-- The clasps of one leaf give its letter. -/
theorem prod_placedClass_strands (a : Fin n) (x : LeafSite g n)
    (hx : ∀ σ, x ≠ .pair a σ) :
    ((pairStrands a x).map (placedClass g n)).prod *
      ((∏ i, ((bottomStrands i a x).map (placedClass g n)).prod) *
        ∏ i, ((topStrands i a x).map (placedClass g n)).prod) = siteClass a x := by
  have ha := a.isLt
  cases x with
  | free t => simp [pairStrands, bottomStrands, topStrands, siteClass]
  | bottom j σ =>
    have hj := j.isLt
    have hσ := (!σ).toNat_le
    rw [Finset.prod_eq_single j (fun i _ hi => by simp [bottomStrands, hi.symm]) (by simp)]
    simp only [pairStrands, bottomStrands, topStrands, if_true, List.map_cons, List.map_nil,
      List.prod_nil, List.prod_singleton, Finset.prod_const_one, one_mul, mul_one, siteClass]
    rw [placedClass_eq (by omega) (by simp only [leafLeg]; omega)]
    have e₁ : legsPlace g n ⟨2 * j.val + 1, by omega⟩ = ⟨2 * j.val + 1, by omega⟩ := by
      ext; rw [val_legsPlace]; simp only; rw [if_pos (by omega)]
    have e₂ : legsPlace g n ⟨leafLeg g a !σ, by simp only [leafLeg]; omega⟩ =
        if σ then leftLeg (g + g) a else rightLeg (g + g) a := by
      ext
      rw [val_legsPlace, if_neg (by simp [leafLeg]; omega), if_pos (by simp [leafLeg]; omega)]
      cases σ <;> simp [leafLeg, leftLeg, rightLeg] <;> omega
    rw [e₁, e₂]
    have hs := slideClass_slide (ℓ := 2 * (g + g)) (pairs := consecutivePairs (g + g))
      (u := (⟨2 * j.val, by omega⟩ : Fin (2 * (g + g) + 2 * n))) (v := ⟨2 * j.val + 1, by omega⟩)
      (w := leftLeg (g + g) a)
      (Or.inl ⟨j.val, by omega, rfl⟩) (by simp [leftLeg, Fin.ext_iff]; omega)
      (by simp [leftLeg, Fin.ext_iff]; omega) (Or.inl (by simp [leftLeg]))
    cases σ
    · rw [if_neg Bool.false_ne_true]
      simp only [twistClass, letterTwist, letterStrand, Sum.elim_inl, Fin.val_castAdd,
        Bool.false_eq_true, if_false]
      rw [pureA_symm, slideClass_rightLeg a (by simp [leftLeg, Fin.ext_iff]; omega)
        (by simp [rightLeg, Fin.ext_iff]; omega), pureA_symm, hs, inv_inv, pureA_symm]
    · simp only [if_true, twistClass, letterTwist, letterStrand, Sum.elim_inl, Fin.val_castAdd,
        Bool.false_eq_true, if_false]
      rw [hs, inv_inv, pureA_symm]
  | top j σ =>
    have hj := j.isLt
    have hσ := σ.toNat_le
    simp only [pairStrands, bottomStrands, List.map_nil, List.prod_nil, Finset.prod_const_one,
      one_mul]
    rw [Finset.prod_eq_single j (fun i _ hi => by simp [topStrands, hi.symm]) (by simp)]
    simp only [topStrands, if_true, List.map_cons, List.map_nil, List.prod_singleton, siteClass]
    rw [placedClass_eq (by simp only [leafLeg]; omega) (by omega)]
    have e₁ : legsPlace g n ⟨2 * (g + n + j.val), by omega⟩ = ⟨2 * (g + j.val), by omega⟩ := by
      ext; rw [val_legsPlace]; simp only; split_ifs <;> omega
    have e₂ : legsPlace g n ⟨leafLeg g a σ, by simp only [leafLeg]; omega⟩ =
        if σ then rightLeg (g + g) a else leftLeg (g + g) a := by
      ext
      rw [val_legsPlace, if_neg (by simp [leafLeg]; omega), if_pos (by simp [leafLeg]; omega)]
      cases σ <;> simp [leafLeg, leftLeg, rightLeg] <;> omega
    rw [e₁, e₂]
    cases σ
    · simp [twistClass, letterTwist, letterStrand, add_comm j.val g]
    · simp only [if_true, twistClass, letterTwist, letterStrand, Sum.elim_inl, Fin.val_natAdd,
        Bool.false_eq_true, if_false]
      rw [slideClass_rightLeg a (by simp [leftLeg, Fin.ext_iff]; omega)
        (by simp [rightLeg, Fin.ext_iff]; omega), inv_inv]
  | pair b σ =>
    have hb := b.isLt
    have hne : b ≠ a := fun e => hx σ (by rw [e])
    have hσ := σ.toNat_le
    simp only [pairStrands, bottomStrands, topStrands, List.map_nil, List.prod_nil,
      Finset.prod_const_one, mul_one, siteClass]
    split_ifs with hab
    · rw [List.map_singleton, List.prod_singleton,
        placedClass_eq (by simp only [leafLeg]; omega) (by omega)]
      have e₁ : legsPlace g n ⟨2 * (g + b.val), by omega⟩ = leftLeg (g + g) b := by
        ext; rw [val_legsPlace]; simp only [leftLeg]; split_ifs <;> omega
      have e₂ : legsPlace g n ⟨leafLeg g a σ, by simp only [leafLeg]; omega⟩ =
          if σ then rightLeg (g + g) a else leftLeg (g + g) a := by
        ext
        rw [val_legsPlace, if_neg (by simp [leafLeg]; omega), if_pos (by simp [leafLeg]; omega)]
        cases σ <;> simp [leafLeg, leftLeg, rightLeg] <;> omega
      rw [e₁, e₂]
      cases σ
      · simp [twistClass, letterTwist, letterStrand, hne]
      · simp only [if_true, twistClass, letterTwist, letterStrand, Sum.elim_inr, if_neg hne,
          Bool.false_eq_true, if_false]
        rw [slideClass_rightLeg a (by simp [leftLeg, Fin.ext_iff, Fin.val_ne_of_ne hne])
          (by simp [leftLeg, rightLeg, Fin.ext_iff]; omega), inv_inv]
    · rfl

/-- **The braid of a frame modulo slides**: the twists of the product and the letters of the
leaves. -/
theorem slideClass_frameLegsBraid {col : Fin n → LeafSite g n} (hcol : IsFramePlaces col)
    (h : 2 * (g + n + g) = 2 * (g + g) + 2 * n) :
    slideClass (2 * (g + g)) (consecutivePairs (g + g)) (h ▸ frameLegsBraid col) =
      slideClass (2 * (g + g)) (consecutivePairs (g + g))
          (twists (bandTwists n (productTwists g))) * ∏ a, siteClass a (col a) := by
  obtain ⟨φ, hφ, -⟩ := exists_castHom h
  let κ := MulAut.conjNormal (H := PureBraidGroup (2 * (g + n + g))) (carryCups g n)
  have hκ : ∀ z, legsLastBraid z = κ.symm z := fun z =>
    Subtype.ext (by simp [κ, legsLastBraid, MulAut.conjNormal_symm_apply])
  have e : slideClass (2 * (g + g)) (consecutivePairs (g + g)) (h ▸ frameLegsBraid col) =
      ((framePairs col).map (placedClass g n)).prod := by
    rw [hφ, show frameLegsBraid col = κ.symm (frameBraid col) from hκ _, frameBraid,
      map_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map,
      List.map_reverse, List.prod_reverse]
    refine congrArg List.prod (List.map_congr_left fun pq _ => ?_)
    simp only [Function.comp_apply, placedClass, ← hκ, hφ]
  rw [e, framePairs, List.map_append, List.prod_append, prod_map_flatMap, prod_map_flatMap,
    List.map_reverse, List.prod_reverse, ← Fin.prod_univ_def, ← Fin.prod_univ_def]
  simp only [List.map_append, List.prod_append, prod_map_flatMap,
    ← Fin.prod_univ_def, List.map_singleton, List.prod_singleton, Finset.prod_mul_distrib]
  rw [Finset.prod_comm, Finset.prod_comm (f := fun i a =>
    ((topStrands i a (col a)).map (placedClass g n)).prod)]
  have hbase : ∏ i : Fin g, placedClass g n (2 * i.val + 1, 2 * (g + n + i.val)) =
      slideClass (2 * (g + g)) (consecutivePairs (g + g))
        (twists (bandTwists n (productTwists g))) := by
    rw [slideClass_twists, Fin.prod_univ_def]
    simp only [productTwists, bandTwists, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    have := i.isLt
    rw [placedClass_eq (by omega) (by omega)]
    simp only [Function.comp_apply]
    congr 2 <;> [skip; congr 1] <;> ext <;> rw [val_legsPlace] <;> simp <;> split_ifs <;> omega
  rw [hbase]
  conv_rhs => rw [← Finset.prod_congr rfl fun a _ => prod_placedClass_strands a (col a)
    fun σ e => (hcol a a σ e).1 rfl]
  simp only [Finset.prod_mul_distrib]
  generalize slideClass (2 * (g + g)) (consecutivePairs (g + g))
    (twists (bandTwists n (productTwists g))) = K
  rw [mul_left_comm _ K, mul_left_comm _ K]

/-- The place of the leaf `a` at an end of a letter. -/
def siteOfLetter (z : LeafLetter (g + g) n) (a : Fin n) : LeafSite g n :=
  z.2.1.elim (Fin.addCases (fun i => .bottom i z.2.2) fun i => .top i z.2.2)
    fun b => .pair (if a = z.1 then b else z.1) z.2.2

/-- The places of the leaves of letters, the others free. -/
def colOfLetters (t : Fin n → ℤ) : List (LeafLetter (g + g) n) → Fin n → LeafSite g n
  | [], a => .free (t a)
  | z :: L, a => if a ∈ letterEnds z then siteOfLetter z a else colOfLetters t L a

theorem colOfLetters_of_not_mem (t : Fin n → ℤ) : ∀ (L : List (LeafLetter (g + g) n)) {a : Fin n},
    a ∉ L.flatMap letterEnds → colOfLetters t L a = .free (t a)
  | [], _, _ => rfl
  | z :: L, a, ha => by
    simp only [List.flatMap_cons, List.mem_append, not_or] at ha
    rw [colOfLetters, if_neg ha.1, colOfLetters_of_not_mem t L ha.2]

/-- Letters with different ends give consistent places. -/
theorem isFramePlaces_colOfLetters (t : Fin n → ℤ) : ∀ {L : List (LeafLetter (g + g) n)},
    (L.flatMap letterEnds).Nodup → IsFramePlaces (colOfLetters t L)
  | [], _, a, b, σ, h => by simp [colOfLetters] at h
  | z :: L, hnd, a, b, σ, h => by
    obtain ⟨hz, hL, hdisj⟩ := List.nodup_append.1 (by simpa using hnd)
    by_cases ha : a ∈ letterEnds z
    · obtain ⟨c, o, s⟩ := z
      simp only [colOfLetters, ha, if_true, siteOfLetter] at h
      rcases o with P | d
      · induction P using Fin.addCases <;>
          simp only [Sum.elim_inl, Fin.addCases_left, Fin.addCases_right, reduceCtorEq] at h
      · have hcd : c ≠ d := by simpa [letterEnds] using hz
        simp only [Sum.elim_inr, LeafSite.pair.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases (by simpa [letterEnds] using ha : a = c ∨ a = d) with rfl | rfl <;>
          simp [colOfLetters, siteOfLetter, letterEnds, hcd, hcd.symm]
    · simp only [colOfLetters, ha, if_false] at h
      obtain ⟨hba, hb⟩ := isFramePlaces_colOfLetters t hL a b σ h
      refine ⟨hba, ?_⟩
      have hbm : b ∈ L.flatMap letterEnds := by
        by_contra hbm
        simp [colOfLetters_of_not_mem t L hbm] at hb
      rw [colOfLetters, if_neg fun hbz => hdisj b hbz b hbm rfl, hb]

/-- The framings of the places of letters. -/
theorem frameTwists_colOfLetters (t : Fin n → ℤ) : ∀ (L : List (LeafLetter (g + g) n)),
    (∀ a ∈ L.flatMap letterEnds, t a = 0) →
      (fun a => frameTwists (colOfLetters t L) (Fin.natAdd g a)) = t
  | [], _ => by funext a; simp [frameTwists, colOfLetters]
  | z :: L, ht => by
    funext a
    have ih := congrFun (frameTwists_colOfLetters t L fun b hb => ht b (by simp [hb])) a
    simp only [frameTwists, Fin.addCases_right, colOfLetters] at ih ⊢
    split_ifs with ha
    · rw [ht a (by simp [ha])]
      obtain ⟨c, P | d, s⟩ := z
      · induction P using Fin.addCases <;>
          simp only [siteOfLetter, Sum.elim_inl, Fin.addCases_left, Fin.addCases_right]
      · simp [siteOfLetter]
    · exact ih

/-- The letters are those of their places. -/
theorem prod_siteClass_colOfLetters (t : Fin n → ℤ) : ∀ {L : List (LeafLetter (g + g) n)},
    (L.flatMap letterEnds).Nodup → ∏ a, siteClass a (colOfLetters t L a) =
      (L.map fun z => twistClass (2 * (g + g)) (consecutivePairs (g + g)) (letterTwist z)).prod
  | [], _ => by simp [colOfLetters, siteClass]
  | z :: L, hnd => by
    obtain ⟨hz, hL, hdisj⟩ := List.nodup_append.1 (by simpa using hnd)
    have hsplit : ∀ a, siteClass a (colOfLetters t (z :: L) a) =
        (if a ∈ letterEnds z then siteClass a (siteOfLetter z a) else 1) *
          siteClass a (colOfLetters t L a) := fun a => by
      by_cases ha : a ∈ letterEnds z
      · rw [colOfLetters, if_pos ha, if_pos ha,
          colOfLetters_of_not_mem t L fun hm => hdisj a ha a hm rfl]
        simp [siteClass]
      · rw [colOfLetters, if_neg ha, if_neg ha, one_mul]
    rw [Finset.prod_congr rfl fun a _ => hsplit a, Finset.prod_mul_distrib,
      prod_siteClass_colOfLetters t hL, List.map_cons, List.prod_cons]
    congr 1
    obtain ⟨c, P | d, s⟩ := z
    · rw [Finset.prod_eq_single c (fun a _ ha => by simp [letterEnds, ha]) (by simp)]
      induction P using Fin.addCases <;>
        simp only [letterEnds, siteOfLetter, siteClass, Sum.elim_inl, Fin.addCases_left,
          Fin.addCases_right, List.mem_singleton, if_true]
    · have hcd : c ≠ d := by simpa [letterEnds] using hz
      rw [Finset.prod_eq_mul c d hcd (fun a _ ha => by simp [letterEnds, ha.1, ha.2]) (by simp)
        (by simp)]
      rcases lt_or_gt_of_ne hcd with hlt | hgt
      · simp [letterEnds, siteOfLetter, siteClass, hcd.symm, hlt, hlt.not_gt]
      · simp [letterEnds, siteOfLetter, siteClass, hcd.symm, hgt, hgt.not_gt,
          twistClass_swap hcd]

/-- **Leaves split into the leaves of a frame.** A braid whose image after the legs are forgotten
is that of the empty frame is carried by moves to the braid of a frame with its framings. -/
theorem exists_moves_frame {g n : ℕ} (x : ↥(PureBraidGroup (2 * (g + g) + 2 * n)))
    (t : Fin n → ℤ)
    (hx : ∀ r : ↥(PureBraidGroup (2 * (g + g) + 2 * n)) →* ↥(PureBraidGroup (2 * (g + g) + 2 * n)),
      (∀ a b : Fin (2 * (g + g) + 2 * n), ∀ z : ↥(PureBraidGroup (2 * (g + g) + 2 * n)),
        (z : BraidGroup (2 * (g + g) + 2 * n)) = PureBraidGroup.A a b →
        r z = if 2 * (g + g) ≤ a.val ∨ 2 * (g + g) ≤ b.val then 1 else z) →
      r x = r ((show 2 * (g + n + g) = 2 * (g + g) + 2 * n by omega) ▸
        frameLegsBraid (g := g) fun _ : Fin n => LeafSite.free 0)) :
    ∃ (n' : ℕ) (col : Fin n' → LeafSite g n')
      (ψ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n')) (π : Fin n' → Fin n),
      IsFramePlaces col ∧
      LeafMoves (2 * (g + g)) {p | ∃ i < g + g, p = (2 * i, 2 * i + 1)} x t
        ((show 2 * (g + n' + g) = 2 * (g + g) + 2 * n' by omega) ▸ frameLegsBraid col)
        (fun a => frameTwists col (Fin.natAdd g a)) ψ π := by
  obtain ⟨n', L, t', ψ, π, hnd, ht', hm⟩ := exists_moves_units (productTwists g) x t
    fun r hr => (hx r hr).trans (forget_frameLegsBraid _ _ r hr)
  refine ⟨n', colOfLetters t' L, (MonoidHom.id _).comp ψ, π ∘ id,
    isFramePlaces_colOfLetters t' hnd, hm.trans ?_⟩
  rw [frameTwists_colOfLetters t' L ht']
  refine LeafMoves.of_slideClass t' (fun r hr => ?_) ?_
  · rw [forget_frameLegsBraid _ _ r hr, unitsBraid, twists_append, map_mul,
      forget_twists_eq_one (l := L.map letterTwist) hr fun z hz => ?_, mul_one]
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
    exact Or.inl (le_letterTwist y)
  · rw [slideClass_frameLegsBraid (isFramePlaces_colOfLetters t' hnd),
      prod_siteClass_colOfLetters t' hnd, unitsBraid, twists_append, map_mul,
      slideClass_twists (L.map letterTwist), List.map_map]
    rfl

end FiniteTypeFoundations.CylinderLie

end
