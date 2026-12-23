/-
The braids of frames under a renaming of the leaves.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FrameUnits
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeletesClasp
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FormTrees

/-!
# The braids of frames under a renaming of the leaves

A braid of the legs which moves both legs of each leaf along a permutation, and then the deletion
of the last leaves, carry the braid of a frame to that of the frame at the restricted places,
modulo slides, with the same image when the legs are forgotten.

## Main results

* `FiniteTypeFoundations.CylinderLie.leafMoves_rename`: the moves between the two braids.
-/

open Braid Braid.PureBraidGroup
open Braid.BraidGroup (toPerm)
open FiniteTypeFoundations FiniteTypeFoundations.PureBraid

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g n m : ℕ}

/-- A braid of later strands fixes the twists of earlier ones. -/
theorem conjNormal_shiftHom_pureA {ℓ N p : ℕ} (h : ℓ + p ≤ N) (b : BraidGroup p) {a c : Fin N}
    (ha : a.val < ℓ) (hc : c.val < ℓ) :
    MulAut.conjNormal (BraidGroup.shiftHom ℓ h b) (pureA a c) = pureA a c := by
  have h₀ : 0 + ℓ ≤ N := by omega
  have e : BraidGroup.shiftHom 0 h₀ (A (⟨a.val, ha⟩ : Fin ℓ) ⟨c.val, hc⟩) = A a c :=
    PureBraid.shiftHom_A h₀ _ _ _ _ (by simp) (by simp)
  refine Subtype.ext ?_
  rw [MulAut.conjNormal_apply]
  show _ * A a c * _ = A a c
  rw [← e, ← ((commute_shiftHom h₀ h (by omega) _ b).eq), mul_inv_cancel_right]

/-- The place of a leaf clasped with `a`, or `a` itself. -/
private def partner (col : Fin m → LeafSite g m) (f : Fin n → Fin m) (i : Fin n) : Fin n :=
  match (col (f i)).restrict f with
  | .pair j _ => j
  | _ => i

/-- **The braid of a frame carried to the restricted places.**  `drop` forgets the legs of the
leaves after the first `n`, and `U` moves both legs of each leaf along `π`. -/
theorem leafMoves_rename {col : Fin m → LeafSite g m} (hcol : IsFramePlaces col)
    {f : Fin n → Fin m} (hf : Function.Injective f) (hnm : n ≤ m) (π : Equiv.Perm (Fin m))
    (hπ : ∀ a, π (Fin.castLE hnm a) = f a) (U : BraidGroup (2 * m))
    (hU : ∀ (j : Fin m) (d : ℕ) (hd : d < 2),
      (toPerm (2 * m) U ⟨2 * j.val + d, by omega⟩).val = 2 * (π j).val + d)
    (h : 2 * (g + g) + 2 * m ≤ 2 * (g + g) + 2 * m)
    (drop : ↥(PureBraidGroup (2 * (g + g) + 2 * m)) →* ↥(PureBraidGroup (2 * (g + g) + 2 * n)))
    (hdrop : ∀ a b : Fin (2 * (g + g) + 2 * m), drop (pureA a b) =
      if hh : a.val < 2 * (g + g) + 2 * n ∧ b.val < 2 * (g + g) + 2 * n then
        pureA ⟨a, hh.1⟩ ⟨b, hh.2⟩ else 1)
    (t : Fin n → ℤ) :
    LeafMoves (2 * (g + g)) (consecutivePairs (g + g))
      (drop (MulAut.conjNormal (BraidGroup.shiftHom (2 * (g + g)) h U)⁻¹
        (two_mul_frame g m ▸ frameLegsBraid col))) t
      (two_mul_frame g n ▸ frameLegsBraid fun a => (col (f a)).restrict f) t
      (MonoidHom.id _) id := by
  have hcol' : IsFramePlaces fun a => (col (f a)).restrict f := hcol.restrict hf
  set W := BraidGroup.shiftHom (2 * (g + g)) h U
  set σ : Equiv.Perm (Fin (2 * (g + g) + 2 * m)) := toPerm _ W⁻¹ with hσ
  let R : ↥(PureBraidGroup (2 * (g + g) + 2 * m)) →* ↥(PureBraidGroup (2 * (g + g) + 2 * n)) :=
    drop.comp (MulAut.conjNormal W⁻¹).toMonoidHom
  -- the permutation of the places
  have hlow : ∀ a : Fin _, a.val < 2 * (g + g) → σ a = a := fun a ha => by
    rw [hσ, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq,
      BraidGroup.toPerm_shiftHom_apply_of_notMem h U a (Or.inl ha)]
  have hleg : ∀ (a : Fin m) (d : ℕ) (hd : d < 2),
      σ ⟨2 * (g + g) + 2 * a.val + d, by omega⟩ =
        ⟨2 * (g + g) + 2 * (π.symm a).val + d, by omega⟩ := fun a d hd => by
    rw [hσ, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    have e := BraidGroup.toPerm_shiftHom_apply h U ⟨2 * (π.symm a).val + d, by omega⟩
    simp only [← add_assoc] at e
    rw [e]
    ext
    have e' := hU (π.symm a) d hd
    rw [Equiv.apply_symm_apply] at e'
    simp only [e']
    omega
  have hL : ∀ a : Fin m, σ (leftLeg (g + g) a) = leftLeg (g + g) (π.symm a) := fun a =>
    hleg a 0 Nat.two_pos
  have hR : ∀ a : Fin m, σ (rightLeg (g + g) a) = rightLeg (g + g) (π.symm a) := fun a =>
    hleg a 1 Nat.one_lt_two
  have hhigh : ∀ a : Fin (2 * (g + g) + 2 * m), 2 * (g + g) ≤ a.val →
      2 * (g + g) ≤ (σ a).val := fun a ha => by
    by_contra hc
    have e := hlow (σ a) (by omega)
    rw [σ.injective.eq_iff] at e
    omega
  -- the classes
  have hS : ∀ a b, slideClass (2 * (g + g)) (consecutivePairs (g + g)) (R (pureA a b)) =
      slideClass (2 * (g + g)) (consecutivePairs (g + g)) (drop (pureA (σ a) (σ b))) :=
    fun a b => by
    obtain ⟨q, hq, e⟩ := Combing.exists_conj_A W⁻¹ a b
    have e' : MulAut.conjNormal W⁻¹ (pureA a b) = (⟨q, hq⟩ : ↥(PureBraidGroup _)) *
        pureA (σ a) (σ b) * (⟨q, hq⟩ : ↥(PureBraidGroup _))⁻¹ :=
      Subtype.ext ((MulAut.conjNormal_apply _ _).trans e)
    show slideClass _ _ (drop (MulAut.conjNormal W⁻¹ (pureA a b))) = _
    rw [e']
    simp only [map_mul, map_inv, mul_inv_cancel_comm]
  let Φ : Abelianization ↥(PureBraidGroup (2 * (g + g) + 2 * m)) ⧸
      slideClasses (2 * (g + g)) (consecutivePairs (g + g)) _ →*
        Abelianization ↥(PureBraidGroup (2 * (g + g) + 2 * n)) ⧸
          slideClasses (2 * (g + g)) (consecutivePairs (g + g)) _ :=
    QuotientGroup.lift _ (Abelianization.lift ((slideClass _ _).comp R)) (by
      rw [slideClasses, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro _ ⟨u, v, w, huv, hu, hv, hw, rfl⟩
      show Abelianization.lift ((slideClass _ _).comp R) (Abelianization.of _) = 1
      rw [Abelianization.lift_apply_of, MonoidHom.comp_apply, map_mul, map_mul, hS, hS, hdrop,
        hdrop]
      have hσuv : ((σ v).val = (σ u).val + 1 ∧ ∃ a, (σ u).val = 2 * (g + g) + 2 * a) ∨
          ((u.val, v.val) ∈ consecutivePairs (g + g) ∧ σ u = u ∧ σ v = v) := by
        rcases huv with ⟨i, hi, hp⟩ | ⟨a, ha, ha'⟩
        · simp only [Prod.mk.injEq] at hp
          exact Or.inr ⟨⟨i, hi, by simp [hp]⟩, hlow _ (by omega), hlow _ (by omega)⟩
        · have hlt : a < m := by omega
          have eu : σ u = leftLeg (g + g) (π.symm ⟨a, hlt⟩) := by
            rw [show u = leftLeg (g + g) ⟨a, hlt⟩ from Fin.ext ha, hL]
          have ev : σ v = rightLeg (g + g) (π.symm ⟨a, hlt⟩) := by
            rw [show v = rightLeg (g + g) ⟨a, hlt⟩ from Fin.ext (by simp [rightLeg]; omega), hR]
          exact Or.inl ⟨by rw [eu, ev]; rfl, ⟨(π.symm ⟨a, hlt⟩).val, by rw [eu]; rfl⟩⟩
      by_cases hwn : (σ w).val < 2 * (g + g) + 2 * n
      swap
      · rw [dif_neg (fun hh => hwn hh.2), dif_neg (fun hh => hwn hh.2), map_one, one_mul]
      by_cases hun : (σ u).val < 2 * (g + g) + 2 * n
      · have hvn : (σ v).val < 2 * (g + g) + 2 * n := by
          rcases hσuv with ⟨e, a, ha⟩ | ⟨⟨i, hi, hp⟩, -, e⟩
          · omega
          · simp only [Prod.mk.injEq] at hp
            rw [e]
            omega
        rw [dif_pos ⟨hun, hwn⟩, dif_pos ⟨hvn, hwn⟩, slideClass_slide (u := ⟨σ u, hun⟩)
          (v := ⟨σ v, hvn⟩) (w := ⟨σ w, hwn⟩) ?_ ?_ ?_ ?_, mul_inv_cancel]
        · rcases hσuv with ⟨e, a, ha⟩ | ⟨hp, e, e'⟩
          · exact Or.inr ⟨a, ha, e⟩
          · exact Or.inl (by simpa [e, e'] using hp)
        · simpa [Fin.ext_iff] using Fin.val_ne_of_ne (σ.injective.ne hu)
        · simpa [Fin.ext_iff] using Fin.val_ne_of_ne (σ.injective.ne hv)
        · exact hw.imp (hhigh w) fun hh => ⟨hhigh u hh.1, hhigh v hh.2⟩
      · have hvn : ¬ (σ v).val < 2 * (g + g) + 2 * n := by
          rcases hσuv with ⟨e, a, ha⟩ | ⟨⟨i, hi, hp⟩, e, -⟩
          · omega
          · simp only [Prod.mk.injEq] at hp
            rw [e] at hun
            omega
        rw [dif_neg (fun hh => hun hh.1), dif_neg (fun hh => hvn hh.1), map_one, one_mul])
  have hΦ : ∀ y, Φ (slideClass _ _ y) = slideClass _ _ (R y) := fun y => rfl
  have hK : ∀ z : Fin (2 * (g + g) + 2 * m) × Fin (2 * (g + g) + 2 * m) × Bool,
      Φ (twistClass (2 * (g + g)) (consecutivePairs (g + g)) z) =
        if hh : (σ z.1).val < 2 * (g + g) + 2 * n ∧ (σ z.2.1).val < 2 * (g + g) + 2 * n then
          twistClass (2 * (g + g)) (consecutivePairs (g + g))
            ((⟨σ z.1, hh.1⟩, ⟨σ z.2.1, hh.2⟩, z.2.2) :
              Fin (2 * (g + g) + 2 * n) × Fin (2 * (g + g) + 2 * n) × Bool)
        else 1 := fun z => by
    obtain ⟨a, b, e⟩ := z
    cases e <;>
      simp only [twistClass, Bool.false_eq_true, if_false, if_true, map_inv, hΦ, hS, hdrop] <;>
        split_ifs <;> simp
  -- the leaves kept
  have hkeep : ∀ i : Fin n, π.symm (f i) = Fin.castLE hnm i := fun i => by
    rw [Equiv.symm_apply_eq, hπ]
  have hkept : ∀ a : Fin m, (π.symm a).val < n → ∃ i, f i = a := fun a ha =>
    ⟨⟨_, ha⟩, by rw [← hπ]; exact π.apply_symm_apply a⟩
  let K : Fin n → Fin n → Bool → Abelianization ↥(PureBraidGroup (2 * (g + g) + 2 * n)) ⧸
      slideClasses (2 * (g + g)) (consecutivePairs (g + g)) _ :=
    fun i j s => twistClass _ _ (letterTwist (i, Sum.inr j, s))
  have hband : ∀ (a : Fin m) (P : Fin (g + g)) (s : Bool),
      Φ (twistClass (2 * (g + g)) (consecutivePairs (g + g))
        (letterTwist ((a, Sum.inl P, s) : LeafLetter (g + g) m))) =
        if ha : (π.symm a).val < n then twistClass (2 * (g + g)) (consecutivePairs (g + g))
          (letterTwist ((⟨_, ha⟩, Sum.inl P, s) : LeafLetter (g + g) n)) else 1 := fun a P s => by
    have eP : σ ⟨2 * P.val, by omega⟩ = ⟨2 * P.val, by omega⟩ := hlow _
      (by have := P.isLt; dsimp; omega)
    have hP := P.isLt
    rw [hK]
    simp only [letterTwist, letterStrand, Sum.elim_inl, hL, eP]
    have hv : (leftLeg (g + g) (π.symm a)).val = 2 * (g + g) + 2 * (π.symm a).val := rfl
    by_cases ha : (π.symm a).val < n
    · rw [dif_pos ha, dif_pos (show (leftLeg (g + g) (π.symm a)).val < 2 * (g + g) + 2 * n ∧
        2 * P.val < 2 * (g + g) + 2 * n from ⟨by omega, by omega⟩)]
      rfl
    · rw [dif_neg ha, dif_neg]
      intro hh
      exact ha (by have := hh.1; omega)
  have hpair : ∀ (a b : Fin m) (s : Bool), a ≠ b →
      Φ (twistClass (2 * (g + g)) (consecutivePairs (g + g))
        (letterTwist ((a, Sum.inr b, s) : LeafLetter (g + g) m))) =
        if hh : (π.symm a).val < n ∧ (π.symm b).val < n then K ⟨_, hh.1⟩ ⟨_, hh.2⟩ s else 1 := by
    intro a b s hab
    have hne : (π.symm b).val ≠ (π.symm a).val := Fin.val_ne_of_ne (π.symm.injective.ne hab.symm)
    rw [hK]
    simp only [K, letterTwist, letterStrand, Sum.elim_inr, if_neg hab.symm, hL]
    simp only [Fin.mk.injEq, if_neg hne]
    have hva : (leftLeg (g + g) (π.symm a)).val = 2 * (g + g) + 2 * (π.symm a).val := rfl
    have hvb : (leftLeg (g + g) (π.symm b)).val = 2 * (g + g) + 2 * (π.symm b).val := rfl
    by_cases hh : (π.symm a).val < n ∧ (π.symm b).val < n
    · rw [dif_pos hh, dif_pos (show (leftLeg (g + g) (π.symm a)).val < 2 * (g + g) + 2 * n ∧
        (leftLeg (g + g) (π.symm b)).val < 2 * (g + g) + 2 * n from ⟨by omega, by omega⟩)]
      rfl
    · rw [dif_neg hh, dif_neg]
      intro h'
      exact hh ⟨by have := h'.1; omega, by have := h'.2; omega⟩
  let P : Fin m → Abelianization ↥(PureBraidGroup (2 * (g + g) + 2 * n)) ⧸
      slideClasses (2 * (g + g)) (consecutivePairs (g + g)) _ :=
    fun a => Φ (siteClass a (col a))
  let Q : Fin n → Abelianization ↥(PureBraidGroup (2 * (g + g) + 2 * n)) ⧸
      slideClasses (2 * (g + g)) (consecutivePairs (g + g)) _ :=
    fun i => siteClass i ((col (f i)).restrict f)
  -- the sites outside the range
  have hout : ∀ a ∉ Set.range f, P a = 1 := fun a ha => by
    have hn : ¬ (π.symm a).val < n := fun hh => ha (hkept a hh)
    show Φ (siteClass a (col a)) = 1
    rcases hc : col a with ⟨i, s⟩ | ⟨i, s⟩ | ⟨b, s⟩ | t₀ <;> simp only [siteClass]
    · rw [hband, dif_neg hn]
    · rw [hband, dif_neg hn]
    · split_ifs with hab
      · rw [hpair a b s hab.ne, dif_neg fun hh => hn hh.1]
      · exact map_one Φ
    · exact map_one Φ
  have hsame : ∀ i, (∀ b s, col (f i) = .pair b s → b ∉ Set.range f) → P (f i) = Q i :=
    fun i hi => by
    have hlt : (π.symm (f i)).val < n := by rw [hkeep]; exact i.isLt
    have ei : (⟨(π.symm (f i)).val, hlt⟩ : Fin n) = i := Fin.ext (by simp [hkeep])
    show Φ (siteClass (f i) (col (f i))) = siteClass i ((col (f i)).restrict f)
    rcases hc : col (f i) with ⟨j, s⟩ | ⟨j, s⟩ | ⟨b, s⟩ | t₀ <;>
      simp only [LeafSite.restrict, siteClass]
    · rw [hband, dif_pos hlt, ei]
    · rw [hband, dif_pos hlt, ei]
    · have hb := hi b s hc
      rw [dif_neg (fun hh : ∃ q, f q = b => hb hh)]
      split_ifs with hab
      · rw [hpair _ _ s hab.ne, dif_neg fun hh => hb (hkept b hh.2)]
      · exact map_one Φ
    · exact map_one Φ
  -- a kept pair, at whichever of its leaves
  have hboth : ∀ i j s, col (f i) = .pair (f j) s →
      Q i / P (f i) * (Q j / P (f j)) = 1 := fun i j s hc => by
    obtain ⟨hne, hc'⟩ := hcol _ _ _ hc
    have hij : i ≠ j := fun e => hne (by rw [e])
    have hres : ∀ k : Fin n, (LeafSite.pair (f k) s : LeafSite g m).restrict f = .pair k s :=
      fun k => by
        have hk : ∃ q, f q = f k := ⟨k, rfl⟩
        simp only [LeafSite.restrict, dif_pos hk, hf hk.choose_spec]
    have hlt : ∀ k : Fin n, (π.symm (f k)).val < n := fun k => by rw [hkeep]; exact k.isLt
    have hk : ∀ k : Fin n, (⟨(π.symm (f k)).val, hlt k⟩ : Fin n) = k := fun k =>
      Fin.ext (by simp [hkeep])
    have hQ : Q i * Q j = K i j s := by
      show siteClass i ((col (f i)).restrict f) * siteClass j ((col (f j)).restrict f) = _
      rw [hc, hc', hres, hres]
      rcases lt_or_gt_of_ne hij with hlt' | hlt'
      · simp [siteClass, hlt', hlt'.not_gt, K]
      · simp [siteClass, hlt', hlt'.not_gt, K, twistClass_swap hij]
    have hP : P (f i) * P (f j) = K i j s := by
      show Φ (siteClass (f i) (col (f i))) * Φ (siteClass (f j) (col (f j))) = _
      rw [hc, hc']
      rcases lt_or_gt_of_ne (hf.ne hij) with hlt' | hlt'
      · simp only [siteClass, hlt', hlt'.not_gt, if_true, if_false, map_one, mul_one]
        rw [hpair _ _ s hlt'.ne, dif_pos ⟨hlt i, hlt j⟩, hk, hk]
      · simp only [siteClass, hlt', hlt'.not_gt, if_true, if_false, map_one, one_mul]
        rw [hpair _ _ s hlt'.ne, dif_pos ⟨hlt j, hlt i⟩, hk, hk]
        exact twistClass_swap hij.symm s
    rw [div_mul_div_comm, hQ, hP, div_self']
  have hprod : ∏ a, P a = ∏ i, Q i := by
    rw [← Fintype.prod_of_injective f hf (fun i => P (f i)) P hout fun _ => rfl]
    symm
    rw [← div_eq_one, ← Finset.prod_div_distrib]
    refine Finset.prod_involution (fun i _ => partner col f i) (fun i _ => ?_) (fun i _ hne => ?_)
      (fun _ _ => Finset.mem_univ _) (fun i _ => ?_)
    all_goals by_cases hp : ∃ j s, col (f i) = .pair (f j) s
    all_goals try
      obtain ⟨j, s, hc⟩ := hp
      have hq : ∃ q, f q = f j := ⟨j, rfl⟩
      have hi' : ∃ q, f q = f i := ⟨i, rfl⟩
      have hj : partner col f i = j := by
        simp only [partner, hc, LeafSite.restrict, dif_pos hq, hf hq.choose_spec]
    · rw [hj]
      exact hboth i j s hc
    · have e := hsame i fun b s hc ⟨j, hj⟩ => hp ⟨j, s, by rw [hc, hj]⟩
      have hpi : partner col f i = i := by
        unfold partner
        rcases hc : col (f i) with ⟨j, s⟩ | ⟨j, s⟩ | ⟨b, s⟩ | t₀ <;>
          simp only [LeafSite.restrict]
        rw [dif_neg fun ⟨j, hj⟩ => hp ⟨j, s, by rw [hc, hj]⟩]
      rw [hpi, e]
      simp
    · rw [hj]
      exact fun e => (hcol _ _ _ hc).1 (by rw [e])
    · exact absurd (by rw [hsame i fun b s hc ⟨j, hj⟩ => hp ⟨j, s, by rw [hc, hj]⟩, div_self']) hne
    · rw [hj]
      simp only [partner, (hcol _ _ _ hc).2, LeafSite.restrict, dif_pos hi', hf hi'.choose_spec]
    · have hpi : partner col f i = i := by
        unfold partner
        rcases hc : col (f i) with ⟨j, s⟩ | ⟨j, s⟩ | ⟨b, s⟩ | t₀ <;>
          simp only [LeafSite.restrict]
        rw [dif_neg fun ⟨j, hj⟩ => hp ⟨j, s, by rw [hc, hj]⟩]
      rw [hpi, hpi]
  -- the twists of the product stay
  have hbase : R (twists (bandTwists m (productTwists g))) =
      twists (bandTwists n (productTwists g)) := by
    simp only [twists, map_list_prod, bandTwists, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun z _ => ?_)
    have h₁ := z.1.isLt
    have h₂ := z.2.1.isLt
    have e : R (pureA (z.1.castAdd (2 * m)) (z.2.1.castAdd (2 * m))) =
        pureA (z.1.castAdd (2 * n)) (z.2.1.castAdd (2 * n)) := by
      show drop (MulAut.conjNormal W⁻¹ _) = _
      rw [← map_inv, conjNormal_shiftHom_pureA h U⁻¹ (by simp) (by simp), hdrop,
        dif_pos ⟨by simp; omega, by simp; omega⟩]
      rfl
    simp only [Function.comp_apply]
    split_ifs <;> simp [map_inv, e]
  refine LeafMoves.of_slideClass t (fun r hr => ?_) ?_
  · obtain ⟨r', hr'⟩ := PureBraid.exists_forget
      (Finset.univ.filter fun a : Fin (2 * (g + g) + 2 * m) => 2 * (g + g) ≤ a.val)
    have hr₂ : ∀ a b : Fin (2 * (g + g) + 2 * m), ∀ z : ↥(PureBraidGroup _),
        (z : BraidGroup (2 * (g + g) + 2 * m)) = A a b →
        r' z = if 2 * (g + g) ≤ a.val ∨ 2 * (g + g) ≤ b.val then 1 else z := fun a b z hz => by
      simpa using hr' a b z hz
    have hkill : r.comp R = (r.comp R).comp r' := PureBraid.hom_ext fun a b => by
      show r (R (pureA a b)) = r (R (r' (pureA a b)))
      rw [hr₂ a b _ rfl]
      split_ifs with hab
      · obtain ⟨q, hq, e⟩ := Combing.exists_conj_A W⁻¹ a b
        have e' : MulAut.conjNormal W⁻¹ (pureA a b) = (⟨q, hq⟩ : ↥(PureBraidGroup _)) *
            pureA (σ a) (σ b) * (⟨q, hq⟩ : ↥(PureBraidGroup _))⁻¹ :=
          Subtype.ext ((MulAut.conjNormal_apply _ _).trans e)
        have e₂ : r (drop (pureA (σ a) (σ b))) = 1 := by
          rw [hdrop]
          split_ifs with hh
          · rw [hr _ _ _ rfl, if_pos]
            exact hab.imp (hhigh a) (hhigh b)
          · exact map_one r
        show r (drop (MulAut.conjNormal W⁻¹ (pureA a b))) = r (R 1)
        rw [e', map_one R, map_one r]
        simp only [map_mul, map_inv, e₂, mul_one, mul_inv_cancel]
      · rfl
    show r (R (two_mul_frame g m ▸ frameLegsBraid col)) = _
    calc r (R (two_mul_frame g m ▸ frameLegsBraid col))
        = r (R (r' (two_mul_frame g m ▸ frameLegsBraid col))) := DFunLike.congr_fun hkill _
      _ = r (R (r' (twists (bandTwists m (productTwists g))))) := by
          rw [forget_frameLegsBraid col _ r' hr₂]
      _ = r (R (twists (bandTwists m (productTwists g)))) := (DFunLike.congr_fun hkill _).symm
      _ = _ := by rw [hbase, forget_frameLegsBraid _ _ r hr]
  · show slideClass _ _ (R _) = _
    rw [← hΦ, slideClass_frameLegsBraid hcol, slideClass_frameLegsBraid hcol', map_mul, hΦ, hbase,
      map_prod]
    exact congrArg _ hprod

end FiniteTypeFoundations.CylinderLie

end
