import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitPair
import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Inclusion
import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Slide

/-!
# A component with a meridian

A strand with a meridian framed zero that links nothing else is deleted, wherever it runs.

## Main results

* `Export.ClosureSurgery.presented_pair`
-/

noncomputable section

open Canon Canon.BraidGroup Canon.BraidWord Canon.CableFormula Function
open scoped Manifold ContDiff

namespace Export.ClosureSurgery

variable {n m : ℕ}

/-- A fixed point of a permutation is a cycle of its own. -/
private theorem not_sameCycle {α : Type*} {σ : Equiv.Perm α} {a b : α} (hb : σ b = b)
    (h : a ≠ b) : ¬σ.SameCycle a b := fun hc => by
  obtain ⟨i, hi⟩ := hc.symm
  exact h (hi.symm.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hb i))

/-- Conjugation commutes with powers. -/
private theorem inv_mul_zpow_mul {G : Type*} [Group G] (g a : G) (r : ℤ) :
    g⁻¹ * a ^ r * g = (g⁻¹ * a * g) ^ r := by
  simpa using (conj_zpow (i := r) (a := g⁻¹) (b := a)).symm

/-- A slide over the meridian adds or removes one loop. -/
private theorem presented_loop_step (Z : BraidGroup (m + 2))
    (hZ : toPerm Z (Fin.last (m + 1)) = Fin.last (m + 1)) (h : BraidGroup (m + 1))
    (φ : Fin (m + 1) → ℤ) (f : ℤ) :
    let w := FreeGroup.lift (lastLoop (m + 1)) (loopAction h (FreeGroup.of (Fin.last m)))
    let s := natGen (m + 3) (m + 1)
    let ψ : Fin (m + 3) → ℤ := Fin.snoc (Fin.snoc φ f) 0
    presented (inclusion (m + 2).le_succ (Z * w) * s ^ 2) ψ =
        presented (inclusion (m + 2).le_succ Z * s ^ 2) ψ ∧
      presented (inclusion (m + 2).le_succ (w⁻¹ * Z) * s ^ (-2 : ℤ)) ψ =
        presented (inclusion (m + 2).le_succ Z * s ^ (-2 : ℤ)) ψ := by
  intro w s ψ
  set g := inclusion (m + 1).le_succ h * natGen (m + 2) m with hg
  set G := inclusion (m + 2).le_succ g with hG
  have hlast : lastLoop (m + 1) (Fin.last m) = natGen (m + 2) m ^ 2 :=
    lastLoop_of_succ_eq (k := Fin.last m) rfl
  have hw : g * lastLoop (m + 1) (Fin.last m) * g⁻¹ = w := by
    have e : w = inclusion (m + 1).le_succ h * lastLoop (m + 1) (Fin.last m) *
        (inclusion (m + 1).le_succ h)⁻¹ := by
      simp only [w, inclusion_conj, FreeGroup.lift_apply_of]
    rw [e, hlast, hg]
    group
  have hb : lastLoop (m + 2) (Fin.last m).castSucc = G⁻¹ * s ^ 2 * G := by
    rw [lastLoop_eq_conj_succ (k := (Fin.last m).castSucc) (show m + 1 < m + 2 by omega),
      lastLoop_of_succ_eq rfl]
    simp only [Fin.val_castSucc, Fin.val_last, hG, hg, map_mul,
      inclusion_natGen (show m + 2 ≤ m + 3 by omega) (show m < m + 2 - 1 by omega),
      inclusion_inclusion]
    have hc : Commute (inclusion (show m + 1 ≤ m + 3 by omega) h) (s ^ 2) :=
      (inclusion_commute_natGen _ le_rfl h).pow_right 2
    rw [mul_inv_rev, mul_assoc _ (inclusion _ h)⁻¹ (s ^ 2), hc.inv_left.eq]
    simp [s, mul_assoc]
  have hgp : toPerm g (Fin.last m).castSucc = Fin.last (m + 1) := by
    rw [hg, map_mul, Equiv.Perm.mul_apply, natGen_of_lt (by omega), toPerm_σ]
    erw [Equiv.swap_apply_left]
    exact toPerm_inclusion_last _ h
  have key : ∀ e : ℤ,
      presented (G⁻¹ * inclusion (m + 2).le_succ Z * G *
          (inclusion (m + 2).le_succ (lastLoop (m + 1) (Fin.last m)) * (G⁻¹ * s ^ 2 * G)) ^ e)
          (ψ ∘ toPerm G) =
        presented (inclusion (m + 2).le_succ Z * (s ^ 2) ^ e) ψ := by
    intro e
    have hsl := presented_pairSlide (m + 1) (g⁻¹ * Z * g) (FreeGroup.of (Fin.last m) ^ e)
      (ψ ∘ toPerm G)
    have h0 : (ψ ∘ toPerm G) (Fin.last (m + 2)) = 0 := by
      rw [Function.comp_apply, hG, toPerm_inclusion_last]
      exact Fin.snoc_last _ _
    have hwind : (loopWinding (g⁻¹ * Z * g) (FreeGroup.of (Fin.last m) ^ e)).toAdd = 0 := by
      rw [map_zpow, loopWinding, FreeGroup.lift_apply_of, if_neg (not_sameCycle ?_ ?_)]
      · simp
      · simp only [map_mul, map_inv, Equiv.Perm.mul_apply, hgp, hZ, Equiv.Perm.inv_eq_iff_eq]
      · exact (Fin.castSucc_ne_last _).symm
    have hframe : slideFraming (g⁻¹ * Z * g) (FreeGroup.of (Fin.last m) ^ e) (ψ ∘ toPerm G) =
        ψ ∘ toPerm G := by
      funext p
      induction p using Fin.lastCases with
      | last => simp only [slideFraming, Fin.lastCases_last]
      | cast p =>
        rw [slideFraming, Fin.lastCases_castSucc, hwind,
          show (ψ ∘ toPerm G) (Fin.last _) = 0 from h0]
        simp
    rw [hframe, h0, mul_zero, zpow_zero, mul_one, map_mul, map_mul, map_inv,
      map_zpow (pairLoop (m + 1)), map_zpow (outerLoop (m + 1)), pairLoop_of, outerLoop_of,
      hb] at hsl
    rw [hsl, ← presented_conj (inclusion (m + 2).le_succ Z * (s ^ 2) ^ e) G]
    congr 1
    have e' : (G⁻¹ * s ^ 2 * G) ^ e = G⁻¹ * (s ^ 2) ^ e * G := by
      simpa using conj_zpow (i := e) (a := G⁻¹) (b := s ^ 2)
    rw [e', ← hG]
    group
  have hconj : inclusion (m + 2).le_succ (lastLoop (m + 1) (Fin.last m)) =
      G⁻¹ * inclusion (m + 2).le_succ w * G := by
    rw [← hw, map_mul, map_mul, map_inv, ← hG]
    group
  constructor
  · have := key 1
    rw [zpow_one, zpow_one, hconj] at this
    rw [← this, ← presented_conj _ G]
    congr 1
    rw [map_mul]
    group
  · have := key (-1)
    rw [hconj, show (s ^ 2) ^ (-1 : ℤ) = s ^ (-2 : ℤ) by group] at this
    rw [← this, map_mul, map_inv, mul_assoc,
      ← presented_mul_comm _ (b := (inclusion (m + 2).le_succ w)⁻¹) (by
        rw [map_inv, toPerm_inclusion _ _ (toPerm_lift_lastLoop _), inv_one]),
      ← presented_conj _ G]
    congr 1
    group

/-- The loops of the component with a meridian come off. -/
theorem presented_pair_loop (β : BraidGroup m) (φ : Fin m → ℤ) (v : FreeGroup (Fin m))
    {e : ℤ} (he : e = 1 ∨ e = -1) (f : ℤ) :
    presented (inclusion (m + 1).le_succ
          (inclusion m.le_succ β * FreeGroup.lift (lastLoop m) v) * natGen (m + 2) m ^ (2 * e))
        (Fin.snoc (Fin.snoc φ f) 0) =
      presented (inclusion (m + 1).le_succ (inclusion m.le_succ β) *
        natGen (m + 2) m ^ (2 * e)) (Fin.snoc (Fin.snoc φ f) 0) := by
  obtain _ | m := m
  · rw [Subsingleton.elim v 1, map_one, mul_one]
  set ψ : Fin (m + 3) → ℤ := Fin.snoc (Fin.snoc φ f) 0
  set F : BraidGroup (m + 2) → Set (ClosedOrientedManifold 3) := fun Z =>
    presented (inclusion (m + 2).le_succ Z * natGen (m + 3) (m + 1) ^ (2 * e)) ψ with hF
  have hfix : ∀ (Z : BraidGroup (m + 2)) u, toPerm Z (Fin.last _) = Fin.last _ →
      toPerm (Z * FreeGroup.lift (lastLoop (m + 1)) u) (Fin.last _) = Fin.last _ ∧
        toPerm (FreeGroup.lift (lastLoop (m + 1)) u * Z) (Fin.last _) = Fin.last _ :=
      fun Z u h => by
    simp [toPerm_lift_lastLoop, h]
  rcases he with rfl | rfl
  · suffices key : ∀ u Z, toPerm Z (Fin.last _) = Fin.last _ →
        F (Z * FreeGroup.lift (lastLoop (m + 1)) u) = F Z from
      key v _ (toPerm_inclusion_last _ β)
    intro u
    induction u using FreeGroup.induction_on with
    | C1 => intro Z _; simp
    | of i =>
      intro Z hZ
      obtain ⟨h, hh⟩ := exists_loopAction i
      have := (presented_loop_step Z hZ h φ f).1
      rw [hh] at this
      simpa [hF, ψ] using this
    | inv_of i ih =>
      intro Z hZ
      have := ih (Z * (FreeGroup.lift (lastLoop (m + 1)) (FreeGroup.of i))⁻¹) (by
        rw [← map_inv]; exact (hfix Z _ hZ).1)
      rw [inv_mul_cancel_right] at this
      rw [map_inv, this]
    | mul x y hx hy =>
      intro Z hZ
      rw [map_mul, ← mul_assoc, hy _ (hfix Z x hZ).1, hx Z hZ]
  · suffices key : ∀ u Z, toPerm Z (Fin.last _) = Fin.last _ →
        F (FreeGroup.lift (lastLoop (m + 1)) u * Z) = F Z by
      have := key (loopAction β v) _ (toPerm_inclusion_last _ β)
      rwa [inclusion_conj, inv_mul_cancel_right] at this
    intro u
    induction u using FreeGroup.induction_on with
    | C1 => intro Z _; simp
    | of i =>
      intro Z hZ
      obtain ⟨h, hh⟩ := exists_loopAction i
      have := (presented_loop_step
        (FreeGroup.lift (lastLoop (m + 1)) (FreeGroup.of i) * Z) (hfix Z _ hZ).2 h φ f).2
      rw [hh, inv_mul_cancel_left] at this
      simpa [hF, ψ] using this.symm
    | inv_of i ih =>
      intro Z hZ
      have := ih ((FreeGroup.lift (lastLoop (m + 1)) (FreeGroup.of i))⁻¹ * Z) (by
        rw [← map_inv]; exact (hfix Z _ hZ).2)
      rw [mul_inv_cancel_left] at this
      rw [map_inv, this]
    | mul x y hx hy =>
      intro Z hZ
      rw [map_mul, mul_assoc, hx _ (hfix Z y hZ).2, hy Z hZ]

/-- Three positions turned around exchange the two generators. -/
private theorem presented_flip (b : BraidGroup m) (φ : Fin m → ℤ) (i j k l : ℤ) (x y z : ℤ) :
    presented (inclusion (show m ≤ m + 3 by omega) b *
        (natGen (m + 3) (m + 1) ^ i * natGen (m + 3) m ^ j *
          natGen (m + 3) (m + 1) ^ k * natGen (m + 3) m ^ l))
      (Fin.snoc (Fin.snoc (Fin.snoc φ x) y) z) =
    presented (inclusion (show m ≤ m + 3 by omega) b *
        (natGen (m + 3) m ^ i * natGen (m + 3) (m + 1) ^ j *
          natGen (m + 3) m ^ k * natGen (m + 3) (m + 1) ^ l))
      (Fin.snoc (Fin.snoc (Fin.snoc φ z) y) x) := by
  set s := natGen (m + 3) m with hs
  set t := natGen (m + 3) (m + 1) with ht
  set c := inclusion (show m ≤ m + 3 by omega) b
  have hbr : s * t * s = t * s * t := natGen_braid (by omega)
  set D := s * t * s with hD
  have h₁ : D⁻¹ * s * D = t := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    calc s * D = s * (t * s * t) := by rw [hbr]
      _ = D * t := by simp [hD, mul_assoc]
  have h₂ : D⁻¹ * t * D = s := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    calc t * D = t * s * t * s := by simp [hD, mul_assoc]
      _ = D * s := by rw [← hbr]
  have hp : ∀ (a a' : BraidGroup (m + 3)) (r : ℤ), D⁻¹ * a * D = a' →
      D⁻¹ * a ^ r * D = a' ^ r := fun a a' r h => by rw [inv_mul_zpow_mul, h]
  have hc : Commute c D :=
    ((inclusion_commute_natGen _ le_rfl b).mul_right
      (inclusion_commute_natGen _ (by omega) b)).mul_right (inclusion_commute_natGen _ le_rfl b)
  rw [← presented_conj _ D]
  congr 1
  · calc D⁻¹ * (c * (t ^ i * s ^ j * t ^ k * s ^ l)) * D
        = D⁻¹ * c * D * ((D⁻¹ * t ^ i * D) * (D⁻¹ * s ^ j * D) * (D⁻¹ * t ^ k * D) *
            (D⁻¹ * s ^ l * D)) := by group
      _ = _ := by
        rw [hp _ _ _ h₁, hp _ _ _ h₁, hp _ _ _ h₂, hp _ _ _ h₂, mul_assoc D⁻¹ c D, hc.eq,
          inv_mul_cancel_left]
  · have e₁ : ∀ a b c : ℤ, (Fin.snoc (Fin.snoc (Fin.snoc φ a) b) c : Fin (m + 3) → ℤ) ∘ toPerm s =
        Fin.snoc (Fin.snoc (Fin.snoc φ b) a) c := fun a b c => by
      rw [hs, ← inclusion_natGen (show m + 2 ≤ m + 3 by omega) (show m < m + 2 - 1 by omega),
        snoc_comp_toPerm_inclusion, snoc_snoc_comp_toPerm_natGen]
    rw [hD, map_mul, map_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc,
      ← Function.comp_assoc, e₁, ht, snoc_snoc_comp_toPerm_natGen, e₁]

/-- A blow-up shifts the framing of a split pair by one. -/
private theorem presented_hopfPair_succ (β : BraidGroup m) (φ : Fin m → ℤ) {e : ℤ}
    (he : e = 1 ∨ e = -1) (f : ℤ) :
    presented (inclusion (m + 1).le_succ (inclusion m.le_succ β) * natGen (m + 2) m ^ (2 * e))
        (Fin.snoc (Fin.snoc φ (f + 1)) 0) =
      presented (inclusion (m + 1).le_succ (inclusion m.le_succ β) *
        natGen (m + 2) m ^ (2 * e)) (Fin.snoc (Fin.snoc φ f) 0) := by
  set X := inclusion (m + 1).le_succ (inclusion m.le_succ β) * natGen (m + 2) m ^ (2 * e) with hX
  set c := inclusion (show m ≤ m + 3 by omega) β with hc
  set s := natGen (m + 3) m with hs
  set t := natGen (m + 3) (m + 1) with ht
  have hcs : Commute c s := inclusion_commute_natGen _ le_rfl β
  have hct : Commute c t := inclusion_commute_natGen _ (by omega) β
  have hXi : inclusion (m + 2).le_succ X = c * s ^ (2 * e) := by
    rw [hX, map_mul, map_zpow, inclusion_natGen _ (by omega), inclusion_inclusion,
      inclusion_inclusion]
  have hσ : toPerm (natGen (m + 2) m ^ (2 * e)) = 1 := by
    rw [map_zpow, zpow_mul, natGen_of_lt (by omega), toPerm_σ, zpow_two, Equiv.swap_mul_self,
      one_zpow]
  have hlast : toPerm X (Fin.last (m + 1)) = Fin.last (m + 1) := by
    rw [hX, map_mul, hσ, mul_one]; exact toPerm_inclusion_last _ _
  -- the slide over a blown-up strand
  have hframe : slideFraming X 1 (Fin.snoc (Fin.snoc (Fin.snoc φ 0) f) 1) =
      Fin.snoc (Fin.snoc (Fin.snoc φ 0) (f + 1)) 1 := by
    funext p
    induction p using Fin.lastCases with
    | last => simp [slideFraming]
    | cast p =>
      induction p using Fin.lastCases with
      | last => simp [slideFraming, Equiv.Perm.SameCycle.refl]
      | cast p =>
        have : ¬(toPerm X).SameCycle (Fin.last (m + 1)) p.castSucc := fun h =>
          not_sameCycle hlast (Fin.castSucc_ne_last p) h.symm
        simp [slideFraming, this]
  have hsl := presented_pairSlide (m + 1) X 1 (Fin.snoc (Fin.snoc (Fin.snoc φ 0) f) 1)
  rw [hframe, map_one, map_one, mul_one, presented_inclusion _ _ (.inl rfl),
    Fin.snoc_last, ← presented_conj X (natGen (m + 2) m),
    snoc_snoc_comp_toPerm_natGen] at hsl
  rw [show (natGen (m + 2) m)⁻¹ * X * natGen (m + 2) m = X from by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, hX, inclusion_inclusion]
    exact ((inclusion_commute_natGen _ le_rfl _).mul_left
      ((Commute.refl _).zpow_left _)).eq] at hsl
  rw [← hsl, hXi]
  -- turn the chain around, free the component from the blown-up strand and delete that strand
  have h := presented_flip β φ 0 (2 * e) 2 0 0 (f + 1) 1
  rw [← hc, ← hs, ← ht] at h
  simp only [zpow_zero, one_mul, mul_one] at h
  rw [mul_assoc, show (2 * 1 : ℤ) = 2 from rfl, h,
    ← mul_assoc, presented_mul_comm (c * t ^ (2 * e)) (by
      rw [map_zpow, hs, natGen_of_lt (by omega), toPerm_σ, zpow_two, Equiv.swap_mul_self]),
    ← mul_assoc, ← (hcs.zpow_right 2).eq]
  have hp : presented (c * s ^ 2 * t ^ (2 * e))
      (Fin.snoc (Fin.snoc (Fin.snoc φ 1) (f + 1)) 0) =
      presented (c * t ^ (2 * e)) (Fin.snoc (Fin.snoc (Fin.snoc φ 1) (f + 1)) 0) := by
    have := presented_pair_loop (inclusion m.le_succ β) (Fin.snoc φ 1)
      (FreeGroup.of (Fin.last m)) he (f + 1)
    rw [FreeGroup.lift_apply_of, lastLoop_of_succ_eq rfl, map_mul, inclusion_inclusion,
      inclusion_inclusion, map_pow, inclusion_natGen _ (by simp)] at this
    simp only [Fin.val_last, Nat.succ_eq_add_one] at this
    exact this
  rw [show c * s ^ (2 : ℤ) * t ^ (2 * e) = c * s ^ 2 * t ^ (2 * e) by norm_cast]
  refine Eq.trans ?_ hp.symm
  rw [← presented_conj _ (s * t)]
  have hbr : s * t * s = t * s * t := natGen_braid (by omega)
  have hst : (s * t)⁻¹ * t * (s * t) = s := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hbr]
  have hstz : (s * t)⁻¹ * t ^ (2 * e) * (s * t) = s ^ (2 * e) := by
    rw [inv_mul_zpow_mul, hst]
  calc presented X (Fin.snoc (Fin.snoc φ (f + 1)) 0)
      = presented (c * s ^ (2 * e))
          (Fin.snoc (Fin.snoc (Fin.snoc φ (f + 1)) 0) 1) := by
        rw [← hXi, presented_inclusion _ _ (.inl rfl)]
    _ = _ := by
      congr 1
      · calc c * s ^ (2 * e) = (s * t)⁻¹ * (c * (s * t)) *
              ((s * t)⁻¹ * t ^ (2 * e) * (s * t)) := by
              rw [hstz, (hcs.mul_right hct).eq, inv_mul_cancel_left]
          _ = _ := by group
      · rw [map_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc, hs,
          ← inclusion_natGen (show m + 2 ≤ m + 3 by omega) (show m < m + 2 - 1 by omega),
          snoc_comp_toPerm_inclusion, snoc_snoc_comp_toPerm_natGen, ht,
          snoc_snoc_comp_toPerm_natGen]

/-- A split pair with the component framed opposite to the clasp disappears. -/
private theorem presented_hopfPair_base (β : BraidGroup m) (φ : Fin m → ℤ) {e : ℤ}
    (he : e = 1 ∨ e = -1) :
    presented (inclusion (m + 1).le_succ (inclusion m.le_succ β) * natGen (m + 2) m ^ (2 * e))
        (Fin.snoc (Fin.snoc φ (-e)) 0) = presented β φ := by
  set B := inclusion (m + 1).le_succ (inclusion m.le_succ β) with hB
  set X := B * natGen (m + 2) m ^ (-e) with hX
  set c := inclusion (show m ≤ m + 3 by omega) β with hc
  set s := natGen (m + 3) m with hs
  set t := natGen (m + 3) (m + 1) with ht
  have hBi : inclusion (m + 2).le_succ B = c := by
    rw [hB, inclusion_inclusion, inclusion_inclusion]
  have hXi : inclusion (m + 2).le_succ X = c * s ^ (-e) := by
    rw [hX, map_mul, map_zpow, inclusion_natGen _ (by omega), hBi]
  have hcs : Commute c s := inclusion_commute_natGen _ le_rfl β
  have hct : Commute c t := inclusion_commute_natGen _ (by omega) β
  have hsw : toPerm (natGen (m + 2) m ^ (-e)) =
      Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) := by
    rcases he with rfl | rfl <;>
      simp only [neg_neg, zpow_neg, zpow_one, map_inv, natGen_of_lt (show m < m + 2 - 1 by omega),
        toPerm_σ, Equiv.swap_inv] <;> rfl
  have hX₁ : toPerm X (Fin.last (m + 1)) = (Fin.last m).castSucc := by
    rw [hX, map_mul, Equiv.Perm.mul_apply, hsw, Equiv.swap_apply_right, hB,
      toPerm_inclusion_castSucc, toPerm_inclusion_last]
  have hX₂ : toPerm X (Fin.last m).castSucc = Fin.last (m + 1) := by
    rw [hX, map_mul, Equiv.Perm.mul_apply, hsw, Equiv.swap_apply_left, hB, toPerm_inclusion_last]
  have hcyc : ∀ p, (toPerm X).SameCycle (Fin.last (m + 1)) p ↔
      p = Fin.last (m + 1) ∨ p = (Fin.last m).castSucc := by
    refine fun p => ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
      induction i with
      | zero => exact .inl rfl
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih ⟨i, by simp⟩ with h | h <;> rw [h]
        · exact .inr hX₁
        · exact .inl hX₂
    · rintro (rfl | rfl)
      · exact .refl _ _
      · exact hX₁ ▸ Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
  have hwind : (loopWinding X (FreeGroup.of (Fin.last m))).toAdd = 1 := by
    rw [loopWinding, FreeGroup.lift_apply_of, if_pos ((hcyc _).2 (.inr rfl))]
    simp
  have hframe : slideFraming X (FreeGroup.of (Fin.last m) ^ e)
      (Fin.snoc (Fin.snoc (Fin.snoc φ 0) 0) (-e)) =
      Fin.snoc (Fin.snoc (Fin.snoc φ e) e) (-e) := by
    funext p
    induction p using Fin.lastCases with
    | last => simp [slideFraming]
    | cast p =>
      induction p using Fin.lastCases with
      | last => simp [slideFraming, hwind, Equiv.Perm.SameCycle.refl]; ring
      | cast p =>
        induction p using Fin.lastCases with
        | last => simp [slideFraming, hwind, hcyc]; ring
        | cast p => simp [slideFraming, hcyc, Fin.ext_iff]; omega
  have hloop : lastLoop (m + 2) (Fin.last m).castSucc = s⁻¹ * t ^ 2 * s := by
    rw [lastLoop_eq_conj_succ (k := (Fin.last m).castSucc) (show m + 1 < m + 2 by omega),
      lastLoop_of_succ_eq rfl]
    simp [hs, ht]
  have hsl := presented_pairSlide (m + 1) X (FreeGroup.of (Fin.last m) ^ e)
    (Fin.snoc (Fin.snoc (Fin.snoc φ 0) 0) (-e))
  rw [hframe, hXi, map_zpow (pairLoop (m + 1)), map_zpow (outerLoop (m + 1)), pairLoop_of,
    outerLoop_of, Fin.snoc_last, hloop, lastLoop_of_succ_eq rfl, map_pow,
    inclusion_natGen (show m + 2 ≤ m + 3 by omega) (by simp)] at hsl
  simp only [Fin.val_last] at hsl
  -- the side with the pair loop is the rest with a split stabilised unknot
  have hL : presented (c * s ^ (-e) * (s ^ 2 * (s⁻¹ * t ^ 2 * s)) ^ e * t ^ (2 * -e))
      (Fin.snoc (Fin.snoc (Fin.snoc φ e) e) (-e)) = presented β φ := by
    have hg : toPerm (t ^ (-(2 * e))) = 1 := by
      rw [map_zpow, ← mul_neg, zpow_mul, ht, natGen_of_lt (by omega), toPerm_σ, zpow_two,
        Equiv.swap_mul_self, one_zpow]
    rw [show c * s ^ (-e) * (s ^ 2 * (s⁻¹ * t ^ 2 * s)) ^ e * t ^ (2 * -e) =
        (t ^ (-(2 * e)))⁻¹ * (c * s ^ e) * t ^ (-(2 * e)) by
      have hcg := (hct.zpow_right (-(2 * e))).inv_right.eq
      rw [← mul_assoc (t ^ (-(2 * e)))⁻¹ c, ← hcg]
      rcases he with rfl | rfl <;> group,
      presented_conj_of_pure _ hg]
    have hst : c * s ^ e = inclusion (m + 2).le_succ (stabilization m.succ_pos
        (inclusion m.le_succ β) (decide (e = 1))) := by
      rw [stabilization, map_mul, ← hB, hBi]
      rcases he with rfl | rfl <;>
        simp [hs, natGen_of_lt (show m < m + 3 - 1 by omega)]
    rw [hst, presented_inclusion _ _ (by omega)]
    convert (presented_stabilization (inclusion m.le_succ β) (Fin.snoc φ e) _).trans
      (presented_inclusion β φ he) using 2
    rw [Fin.snoc_last]
  -- the other side is the split pair with a stabilisation
  have hR : presented (c * s ^ (-e) * (s⁻¹ * t ^ 2 * s) ^ e)
      (Fin.snoc (Fin.snoc (Fin.snoc φ 0) 0) (-e)) =
      presented (B * natGen (m + 2) m ^ (2 * e)) (Fin.snoc (Fin.snoc φ (-e)) 0) := by
    rw [← presented_stabilization (B * natGen (m + 2) m ^ (2 * e))
      (Fin.snoc (Fin.snoc φ (-e)) 0) (decide (e = -1)), Fin.snoc_last]
    have hst : stabilization (m + 1).succ_pos (B * natGen (m + 2) m ^ (2 * e))
        (decide (e = -1)) = c * (s ^ (2 * e) * t ^ (-e)) := by
      rw [stabilization, map_mul, map_zpow, inclusion_natGen _ (by omega), hBi, mul_assoc]
      rcases he with rfl | rfl <;>
        simp [ht, natGen_of_lt (show m + 1 < m + 3 - 1 by omega)] <;> rfl
    rw [hst]
    rcases he with rfl | rfl
    · have hperm : (Fin.snoc (Fin.snoc (Fin.snoc φ 0) 0) (-1) : Fin (m + 3) → ℤ) ∘ toPerm s⁻¹ =
          Fin.snoc (Fin.snoc (Fin.snoc φ 0) 0) (-1) := by
        rw [map_inv, hs, natGen_of_lt (by omega), toPerm_σ, Equiv.swap_inv, ← toPerm_σ,
          ← natGen_of_lt, ← inclusion_natGen (show m + 2 ≤ m + 3 by omega)
            (show m < m + 2 - 1 by omega), snoc_comp_toPerm_inclusion,
          snoc_snoc_comp_toPerm_natGen]
      rw [← presented_conj _ s⁻¹, hperm,
        show s⁻¹⁻¹ * (c * s ^ (-1 : ℤ) * (s⁻¹ * t ^ 2 * s) ^ (1 : ℤ)) * s⁻¹ =
          c * s⁻¹ * t ^ 2 by rw [inv_inv, ← mul_assoc s, ← mul_assoc s, ← hcs.eq]; group,
        presented_mul_comm _ (by rw [map_pow, ht, natGen_of_lt (by omega), toPerm_σ, pow_two,
          Equiv.swap_mul_self]), ← mul_assoc, ← (hct.pow_right 2).eq, mul_assoc]
      have h := presented_flip β φ 2 (-1) 0 0 0 0 (-1)
      simpa using h
    · rw [show c * s ^ (-(-1) : ℤ) * (s⁻¹ * t ^ 2 * s) ^ (-1 : ℤ) =
          c * (t ^ (-2 : ℤ) * s ^ (1 : ℤ) * t ^ (0 : ℤ) * s ^ (0 : ℤ)) by group,
        presented_flip]
      simp [hc, hs, ht]
  rw [← hR, ← hsl, hL]

/-- A component of one strand with a zero-framed meridian disappears. -/
theorem presented_pair (β : BraidGroup m) (φ : Fin m → ℤ) (v : FreeGroup (Fin m))
    {e : ℤ} (he : e = 1 ∨ e = -1) (f : ℤ) :
    presented (inclusion (m + 1).le_succ
          (inclusion m.le_succ β * FreeGroup.lift (lastLoop m) v) * natGen (m + 2) m ^ (2 * e))
        (Fin.snoc (Fin.snoc φ f) 0) = presented β φ := by
  rw [presented_pair_loop β φ v he, ← presented_hopfPair_base β φ he]
  induction f using Int.inductionOn' (b := -e) with
  | zero => rfl
  | succ k _ ih => rw [presented_hopfPair_succ β φ he, ih]
  | pred k _ ih =>
    rw [← ih, ← presented_hopfPair_succ β φ he (k - 1), sub_add_cancel]

end Export.ClosureSurgery

end
