/-
Bands that are pairs of parallel bands.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Slides
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FramePlat
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DoubledForgetting
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.PlaceStrands

/-!
# Pairs of parallel bands

A pure braid on bands some of which are pairs is a pure braid of the members, which with one
member of each pair forgotten is the braid placed on the others.  Double braidings inside the
pairs die when one member of each is forgotten.

## Main results

* `FiniteTypeFoundations.exists_unpair`: pairs as two bands.
-/

open CategoryTheory MonoidalCategory Braid
open TangleB TangleB.RibbonCat
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

open PureBraid

/-- Two parallels of each band. -/
abbrev twiceEach (Q : List RibbonCat) : List RibbonCat := Q.flatMap fun a => [a, a]

/-- The pair of parallels of each band. -/
abbrev pairEach (Q : List RibbonCat) : List RibbonCat := Q.map fun a => a ⊗ a

theorem length_twiceEach : ∀ Q : List RibbonCat, (twiceEach Q).length = 2 * Q.length
  | [] => rfl
  | a :: Q => by
    have := length_twiceEach Q
    simp [twiceEach] at this ⊢
    omega

/-- The product of the pairs is that of the bands. -/
theorem prodList_pairEach : ∀ Q : List RibbonCat,
    prodList (pairEach Q) = prodList (twiceEach Q)
  | [] => rfl
  | a :: Q => (congrArg ((a ⊗ a) ⊗ ·) (prodList_pairEach Q)).trans
      (associator_eq a a (prodList (twiceEach Q)))

/-- The product of bands with some paired. -/
theorem prodList_unpair (A Q R : List RibbonCat) :
    prodList (A ++ (pairEach Q ++ R)) = prodList (A ++ (twiceEach Q ++ R)) := by
  simp only [← prodList_append, prodList_pairEach]

/-- The same bands listed twice give the same map. -/
theorem braidMap_congr {n : ℕ} {L L' : List RibbonCat} (h : L = L') (hL : L.length = n)
    (x : ↥(PureBraidGroup n)) :
    braidMap L hL x = eqToHom (congrArg prodList h) ≫ braidMap L' (h ▸ hL) x ≫
      eqToHom (congrArg prodList h.symm) := by
  subst h
  simp

/-- A band which is a product goes into the block by an equality. -/
theorem intoBlock_eqToHom (A B R : List RibbonCat) {a : RibbonCat} (h : a = prodList B) :
    intoBlock A B R (eqToHom h) =
      eqToHom (by subst h; simp only [← prodList_append]; rfl) := by
  subst h
  simp only [intoBlock, appendIso_hom, appendIso_inv, eqToHom_refl, id_whiskerRight]
  erw [Category.id_comp, whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans]

/-- **Pairs as two bands.** -/
theorem exists_unpair : ∀ (Q A R : List RibbonCat) {n n' : ℕ}
    (hn : (A ++ (pairEach Q ++ R)).length = n) (hn' : (A ++ (twiceEach Q ++ R)).length = n'),
    ∃ ψ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n'),
      (∀ y, braidMap (A ++ (pairEach Q ++ R)) hn y = eqToHom (prodList_unpair A Q R) ≫
        braidMap (A ++ (twiceEach Q ++ R)) hn' (ψ y) ≫ eqToHom (prodList_unpair A Q R).symm) ∧
      ∀ (σ : ℕ → Bool) (W : Finset (Fin n')),
        (∀ p : Fin n', p ∈ W ↔ A.length ≤ p.val ∧ p.val < A.length + 2 * Q.length ∧
          (p.val - A.length) % 2 = (σ ((p.val - A.length) / 2)).toNat) →
        ∀ r : ↥(PureBraidGroup n') →* ↥(PureBraidGroup n'),
        (∀ a b (x : ↥(PureBraidGroup n')), (x : BraidGroup n') = PureBraidGroup.A a b →
          r x = if a ∈ W ∨ b ∈ W then 1 else x) →
        ∀ e : Fin n → Fin n', (∀ s, (e s).val = if s.val < A.length then s.val
          else if s.val < A.length + Q.length then
            A.length + 2 * (s.val - A.length) + (!σ (s.val - A.length)).toNat
          else s.val + Q.length) →
        ∀ φ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n'),
        (∀ s t (x : ↥(PureBraidGroup n)), (x : BraidGroup n) = PureBraidGroup.A s t →
          (φ x : BraidGroup n') = PureBraidGroup.A (e s) (e t)) →
        ∀ y, r (ψ y) = φ y
  | [], A, R, n, n', hn, hn' => by
    obtain rfl : n = n' := hn.symm.trans hn'
    refine ⟨MonoidHom.id _, fun y => by simp; rfl, fun σ W hW r hr e he φ hφ => ?_⟩
    intro y
    have hrid : r = MonoidHom.id _ := hom_ext fun a b => by
      rw [hr a b _ rfl, if_neg (by simp [hW]; omega)]
      rfl
    have hφid : φ = MonoidHom.id _ := hom_ext fun s t => Subtype.ext (by
      have h : ∀ q, e q = q := fun q => Fin.ext (by
        rw [he]; simp only [List.length_nil]; split_ifs <;> omega)
      rw [hφ s t _ rfl, h, h]
      rfl)
    rw [hrid, hφid]
    rfl
  | a :: Q, A, R, n, n', hn, hn' => by
    have hlQ := length_twiceEach Q
    obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by simp at hn' ⊢; omega⟩
    have hL : A ++ (pairEach (a :: Q) ++ R) = (A ++ [a ⊗ a]) ++ (pairEach Q ++ R) := by simp
    have hM : (A ++ [a ⊗ a]) ++ (twiceEach Q ++ R) = A ++ (a ⊗ a) :: (twiceEach Q ++ R) := by simp
    have hm : (A ++ (a ⊗ a) :: (twiceEach Q ++ R)).length = m := by
      simp at hn' ⊢; omega
    obtain ⟨ψ, hψ, hforget⟩ := exists_unpair Q (A ++ [a ⊗ a]) R (n := n) (n' := m)
      (hL ▸ hn) (hM ▸ hm)
    let M : Fin m := ⟨A.length, by simp at hm; omega⟩
    refine ⟨(doubleAt M).comp ψ, fun y => ?_, fun σ W hW r hr e he φ hφ y => ?_⟩
    · have hin := braidMap_intoPair (A := A) (B := twiceEach Q ++ R) (u := a) (v := a)
        (eqToHom (show a ⊗ a = prodList [a, a] from
          congrArg (a ⊗ ·) (tensorUnit_eq a).symm)) hm
        (hn' := by simp at hn' ⊢; omega) (M := M) rfl (ψ y)
      rw [intoBlock_eqToHom, comp_eqToHom_iff, Category.assoc] at hin
      rw [braidMap_congr hL hn, hψ, braidMap_congr hM, hin,
        braidMap_congr (show A ++ ([a, a] ++ (twiceEach Q ++ R)) =
          A ++ (twiceEach (a :: Q) ++ R) by simp [twiceEach])]
      simp [eqToHom_trans_assoc]
    · let c : Fin (m + 1) := if σ 0 then M.succ else M.castSucc
      have hc : c = M.castSucc ∨ c = M.succ := by cases h : σ 0 <;> simp [c, h]
      have hcv : c.val = A.length + (σ 0).toNat := by cases h : σ 0 <;> simp [c, M, h]
      let W₀ : Finset (Fin m) := Finset.univ.filter fun p => A.length + 1 ≤ p.val ∧
        p.val < A.length + 1 + 2 * Q.length ∧
          (p.val - (A.length + 1)) % 2 = (σ ((p.val - (A.length + 1)) / 2 + 1)).toNat
      have habove : ∀ s : Fin m, (c.succAbove s).val =
          if s.val < A.length + (σ 0).toNat then s.val else s.val + 1 := fun s => by
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hcv]
        split_ifs <;> simp
      have hσ := (σ 0).toNat_le
      obtain ⟨r₀, hr₀⟩ := PureBraid.exists_forget W₀
      obtain ⟨φc, -, hφc⟩ := CylinderLie.exists_place c.succAbove (Fin.strictMono_succAbove c)
      let e₀ : Fin n → Fin m := fun s => ⟨if s.val < A.length + 1 then s.val
          else if s.val < A.length + 1 + Q.length then
            A.length + 1 + 2 * (s.val - (A.length + 1)) + (!σ (s.val - (A.length + 1) + 1)).toNat
          else s.val + Q.length, by
        have := s.isLt
        have := (!σ (s.val - (A.length + 1) + 1)).toNat_le
        simp at hn hm ⊢
        split_ifs <;> omega⟩
      have hmono : StrictMono e₀ := fun s t h => by
        have := (!σ (s.val - (A.length + 1) + 1)).toNat_le
        have := (!σ (t.val - (A.length + 1) + 1)).toNat_le
        simp only [e₀, Fin.lt_def] at h ⊢
        split_ifs <;> omega
      obtain ⟨φ₀, -, hφ₀⟩ := CylinderLie.exists_place e₀ hmono
      have h₀ : r₀ (ψ y) = φ₀ y := hforget (fun j => σ (j + 1)) W₀ (fun p => by simp [W₀]) r₀ hr₀ e₀
        (fun s => by simp [e₀]) φ₀ hφ₀ y
      rw [MonoidHom.comp_apply, forget_doubleAt_copy hc (W := W₀) (W' := W)
        ((hW c).2 (by cases hs : σ 0 <;> simp [hcv, hs] <;> omega)) (fun s => ?_) hr₀ hr hφc, h₀]
      · have hcomp : φc.comp φ₀ = φ := hom_ext fun s t => Subtype.ext (by
          rw [MonoidHom.comp_apply, hφc (e₀ s) (e₀ t) _ (hφ₀ s t _ rfl), hφ s t _ rfl]
          have h : ∀ q, c.succAbove (e₀ q) = e q := fun q => Fin.ext (by
            have h1 := (!σ (q.val - (A.length + 1) + 1)).toNat_le
            rw [habove, he]
            simp only [e₀, List.length_cons]
            rcases lt_trichotomy q.val A.length with hq | hq | hq
            · split_ifs <;> omega
            · rw [hq]
              cases hs : σ 0 <;> simp [hs]
            · rw [show q.val - A.length = q.val - (A.length + 1) + 1 by omega]
              split_ifs <;> omega)
          rw [h, h])
        exact DFunLike.congr_fun hcomp y
      · simp only [hW, habove, W₀, Finset.mem_filter, Finset.mem_univ, true_and, List.length_cons]
        have hk : s.val ≤ A.length ∨ A.length + 1 ≤ s.val := by omega
        rcases hk with hk | hk
        · rcases hk.eq_or_lt with hk | hk
          · rw [hk]
            cases hs : σ 0 <;> simp [hs]
          · simp only [show s.val < A.length + (σ 0).toNat by omega, if_true]
            constructor <;> intro h <;> omega
        · have e : (s.val + 1 - A.length) / 2 = (s.val - (A.length + 1)) / 2 + 1 := by omega
          rw [if_neg (by omega), e]
          constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by omega, by omega, by omega⟩

end FiniteTypeFoundations

end
