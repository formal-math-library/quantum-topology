/-
Twists at one strand of a pure braid.
-/
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.BraidDoubling
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FirstStrand
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetStrands
import Canon.Lemmas.Braid.Magnus.LowerCentral

/-!
# Twists at one strand

A conjugate of the square of the first generator by a braid which brings the first place to `p`
is a twist at `p`. Twists go to twists when straight strands are put before them and when they
are conjugated. A twist of a doubled strand is a twist of one of the two strands times twists of
the other.

## Main definitions

* `FiniteTypeFoundations.PureBraid.IsTwistAt`: a twist at a place.
* `FiniteTypeFoundations.PureBraid.shiftHomPure`: a straight strand before.

## Main results

* `FiniteTypeFoundations.PureBraid.isTwistAt_pureA`: the generators are twists at both strands.
* `FiniteTypeFoundations.PureBraid.exists_doubleAt_pureA`: the twists of a doubled strand.
-/

noncomputable section

open Braid Braid.BraidGroup Braid.PureBraidGroup Braid.Combing

namespace FiniteTypeFoundations.PureBraid

variable {n : ℕ}

/-- A conjugate of the square of the first generator by a braid which brings the first place
to `p`. -/
def IsTwistAt (p : ℕ) (x : ↥(PureBraidGroup n)) : Prop :=
  ∃ (i : Fin (n - 1)) (g : BraidGroup n), (i : ℕ) = 0 ∧
    (toPerm n g ⟨0, by have := i.isLt; omega⟩ : ℕ) = p ∧ (x : BraidGroup n) = g * σ i ^ 2 * g⁻¹

/-- A straight strand before the others. -/
def shiftHomPure (n : ℕ) : ↥(PureBraidGroup n) →* ↥(PureBraidGroup (n + 1)) :=
  ((shiftHom 1 (N := n + 1) (by omega : 1 + n ≤ n + 1)).comp
    (PureBraidGroup n).subtype).codRestrict _
    fun x => shiftHom_mem_pureBraidGroup 1 (by omega) x.2

theorem coe_shiftHomPure (x : ↥(PureBraidGroup n)) :
    (shiftHomPure n x : BraidGroup (n + 1)) =
      shiftHom 1 (N := n + 1) (by omega : 1 + n ≤ n + 1) (x : BraidGroup n) := rfl

/-- A conjugate of a twist is a twist at the place to which its strand is carried. -/
theorem IsTwistAt.conj {p : Fin n} {x : ↥(PureBraidGroup n)} (h : IsTwistAt p x)
    (g : BraidGroup n) : IsTwistAt (toPerm n g p) (MulAut.conjNormal g x) := by
  obtain ⟨i, β, hi, hp, hx⟩ := h
  refine ⟨i, g * β, hi, ?_, ?_⟩
  · rw [map_mul, Equiv.Perm.mul_apply, show toPerm n β ⟨0, _⟩ = p from Fin.ext hp]
  · rw [MulAut.conjNormal_apply, hx]
    group

/-- A straight strand before moves a twist one place to the right. -/
theorem IsTwistAt.shift {p : ℕ} {x : ↥(PureBraidGroup n)} (h : IsTwistAt p x) :
    IsTwistAt (p + 1) (shiftHomPure n x) := by
  obtain ⟨i, β, hi, hp, hx⟩ := h
  have hn : 2 ≤ n := by have := i.isLt; omega
  let i₀ : Fin (n + 1 - 1) := ⟨0, by omega⟩
  let i₁ : Fin (n + 1 - 1) := ⟨1, by omega⟩
  refine ⟨i₀, shiftHom 1 (by omega : 1 + n ≤ n + 1) β * (σ i₀ * σ i₁), rfl, ?_, ?_⟩
  · have e : toPerm (n + 1) (σ i₀ * σ i₁) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      rw [map_mul, Equiv.Perm.mul_apply,
        toPerm_σ_apply_of_ne i₁ ⟨0, _⟩ (by simp [i₁]) (by simp [i₁])]
      exact toPerm_σ_apply_left i₀
    rw [map_mul, Equiv.Perm.mul_apply, e,
      toPerm_shiftHom_apply_of_mem _ _ _ (by simp; omega)]
    simp only [Nat.sub_self, hp]
    omega
  · have hb : σ i₀ * σ i₁ * σ i₀ = σ i₁ * σ i₀ * σ i₁ := σ_braid rfl
    rw [coe_shiftHomPure, hx, map_mul, map_mul, map_pow, map_inv, shiftHom_σ,
      show (⟨1 + (i : ℕ), by omega⟩ : Fin (n + 1 - 1)) = i₁ from Fin.ext (by simp [i₁, hi])]
    generalize σ i₀ = a at hb
    generalize σ i₁ = b at hb
    generalize shiftHom 1 _ β = c
    have e : a * b * a * (a * b)⁻¹ = b := by rw [hb]; group
    calc c * b ^ 2 * c⁻¹ = c * (a * b * a * (a * b)⁻¹) ^ 2 * c⁻¹ := by rw [e]
      _ = _ := by rw [conj_pow]; group

/-- The generators are twists at both of their strands. -/
theorem isTwistAt_pureA {p s : Fin n} (h : p ≠ s) : IsTwistAt p (pureA p s) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := p.isLt; omega⟩
  have hm : 0 < m := by
    have := p.isLt; have := s.isLt
    by_contra h0
    exact h (Fin.ext (by omega))
  rcases lt_or_gt_of_ne h with hlt | hlt
  · obtain ⟨g, hg, h0, -⟩ := exists_conj_eq_A hm hlt
    exact ⟨⟨0, by omega⟩, g, rfl, congrArg Fin.val h0, hg⟩
  · obtain ⟨g, hg, -, h1⟩ := exists_conj_eq_A hm hlt
    refine ⟨⟨0, by omega⟩, g * σ ⟨0, by omega⟩, rfl, ?_, ?_⟩
    · rw [map_mul, Equiv.Perm.mul_apply, toPerm_σ_apply_left]
      exact congrArg Fin.val h1
    · show A p s = _
      rw [A_symm, hg]
      group

/-- The twist of a strand and a later one, with the former doubled. -/
private theorem doubled_A_of_lt (p : Fin n) : ∀ (d : ℕ) (h : (p : ℕ) + d + 1 < n),
    doubled p (A p ⟨p + d + 1, h⟩) =
      A p.castSucc ⟨p + d + 2, by omega⟩ * A p.succ ⟨p + d + 2, by omega⟩ := by
  intro d
  induction d with
  | zero =>
    intro h
    have hg : gen n p * gen n p = A p ⟨p + 0 + 1, h⟩ := gen_mul_gen p (by omega)
    have hg' : gen (n + 1) (p + 1) * gen (n + 1) (p + 1) =
        A p.succ ⟨p + 0 + 2, by omega⟩ := gen_mul_gen (n := n + 1) (p + 1) (by omega)
    have hg'' : gen (n + 1) p * gen (n + 1) p = A p.castSucc p.succ :=
      gen_mul_gen (n := n + 1) p (by omega)
    have hs : (toPerm n (gen n p)).symm p = ⟨p + 1, by omega⟩ := by
      rw [toPerm_gen (by omega), Equiv.symm_swap]
      exact Equiv.swap_apply_left _ _
    have hc : gen (n + 1) (p + 1) * A p.castSucc p.succ * (gen (n + 1) (p + 1))⁻¹ =
        A p.castSucc ⟨p + 0 + 2, by omega⟩ := by
      rw [gen_conj_A_of_ne _ (by omega) (by simp; omega) (by simp), toPerm_gen (by omega)]
      congr 1
      · exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
      · exact Equiv.swap_apply_left _ _
    rw [← hg, doubled_mul, doubled_gen (by omega), doubled_gen (by omega), hs, doubledGen_left,
      doubledGen_right, ← hc, ← hg', ← hg'']
    group
  | succ d ih =>
    intro h
    have h' : (p : ℕ) + d + 1 < n := by omega
    have e : A p ⟨p + (d + 1) + 1, h⟩ =
        gen n (p + d + 1) * A p ⟨p + d + 1, h'⟩ * (gen n (p + d + 1))⁻¹ := by
      rw [gen_of_lt (by omega), ← A_succ_right (show p < ⟨p + d + 1, h'⟩ by
        simp [Fin.lt_def])]
      rfl
    have hfix : toPerm n (gen n (p + d + 1)) p = p := by
      rw [toPerm_gen (by omega)]
      exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)
    have hsym : (toPerm n (gen n (p + d + 1))).symm p = p := by
      rw [Equiv.symm_apply_eq, hfix]
    rw [e, doubled_mul, doubled_mul, map_mul,
      PureBraidGroup.mem_iff.1 (A_mem p ⟨p + d + 1, h'⟩), mul_one, hsym, ih h', doubled_inv, hfix,
      doubled_gen (by omega), doubledGen_of_lt (by omega)]
    have hk : ∀ a : Fin (n + 1), (a : ℕ) ≤ p + 1 →
        gen (n + 1) (p + d + 1 + 1) * A a ⟨p + d + 2, by omega⟩ *
          (gen (n + 1) (p + d + 1 + 1))⁻¹ = A a ⟨p + (d + 1) + 2, by omega⟩ := fun a ha => by
      rw [gen_conj_A_of_ne _ (by omega) (by omega) (by simp), toPerm_gen (by omega)]
      congr 1
      · exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)
      · exact Equiv.swap_apply_left _ _
    rw [← hk p.castSucc (by simp), ← hk p.succ (by simp)]
    group

/-- The twist of a strand and an earlier one, with the former doubled. -/
private theorem doubled_A_of_gt : ∀ (d : ℕ) (t : Fin n) (h : (t : ℕ) + d + 1 < n),
    doubled ⟨t + d + 1, h⟩ (A t ⟨t + d + 1, h⟩) =
      (A (⟨t + d + 1, by omega⟩ : Fin (n + 1)) ⟨t + d + 2, by omega⟩)⁻¹ *
        A t.castSucc ⟨t + d + 2, by omega⟩ *
          A (⟨t + d + 1, by omega⟩ : Fin (n + 1)) ⟨t + d + 2, by omega⟩ *
            A t.castSucc ⟨t + d + 1, by omega⟩ := by
  intro d
  induction d with
  | zero =>
    intro t h
    have hg : gen n t * gen n t = A t ⟨t + 0 + 1, h⟩ := gen_mul_gen t (by omega)
    have hb := gen_mul_gen (n := n + 1) (t + 1) (by omega)
    have ha := gen_mul_gen (n := n + 1) t (by omega)
    have hs : (toPerm n (gen n t)).symm ⟨t + 0 + 1, h⟩ = t := by
      rw [toPerm_gen (by omega), Equiv.symm_swap]
      exact Equiv.swap_apply_right _ _
    have hc : gen (n + 1) (t + 1) * A t.castSucc ⟨t + 0 + 1, by omega⟩ *
        (gen (n + 1) (t + 1))⁻¹ = A t.castSucc ⟨t + 0 + 2, by omega⟩ := by
      rw [gen_conj_A_of_ne _ (by omega) (by simp; omega) (by simp), toPerm_gen (by omega)]
      congr 1
      · exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
      · exact Equiv.swap_apply_left _ _
    have hbr := gen_braid (n + 1) t (by omega)
    have e₁ : A (⟨t + 0 + 1, by omega⟩ : Fin (n + 1)) ⟨t + 0 + 2, by omega⟩ =
        gen (n + 1) (t + 1) * gen (n + 1) (t + 1) := hb.symm
    have e₂ : A t.castSucc (⟨t + 0 + 1, by omega⟩ : Fin (n + 1)) =
        gen (n + 1) t * gen (n + 1) t := ha.symm
    rw [← hg, doubled_mul, doubled_gen (by omega), doubled_gen (by omega), hs, doubledGen_left,
      doubledGen_right, e₁, ← hc, e₂]
    generalize gen (n + 1) (t : ℕ) = a at hbr
    generalize gen (n + 1) ((t : ℕ) + 1) = b at hbr
    have e : b⁻¹ * a * b = a * b * a⁻¹ := by
      calc b⁻¹ * a * b = b⁻¹ * (a * b * a) * a⁻¹ := by group
        _ = _ := by rw [hbr]; group
    calc a * b * (b * a) = (a * b * a⁻¹) * (a * b * a⁻¹) * (a * a) := by group
      _ = _ := by rw [← e]; group
  | succ d ih =>
    intro t h
    have h' : (t : ℕ) + d + 1 < n := by omega
    have e : A t ⟨t + (d + 1) + 1, h⟩ =
        gen n (t + d + 1) * A t ⟨t + d + 1, h'⟩ * (gen n (t + d + 1))⁻¹ := by
      rw [gen_of_lt (by omega), ← A_succ_right (show t < ⟨t + d + 1, h'⟩ by
        simp [Fin.lt_def])]
      rfl
    have hmove : toPerm n (gen n (t + d + 1)) ⟨t + d + 1, h'⟩ = ⟨t + (d + 1) + 1, h⟩ := by
      rw [toPerm_gen (by omega)]
      exact Equiv.swap_apply_left _ _
    have hsym : (toPerm n (gen n (t + d + 1))).symm ⟨t + (d + 1) + 1, h⟩ = ⟨t + d + 1, h'⟩ := by
      rw [Equiv.symm_apply_eq, hmove]
    rw [e, doubled_mul, doubled_mul, map_mul,
      PureBraidGroup.mem_iff.1 (A_mem t ⟨t + d + 1, h'⟩), mul_one, hsym, ih t h', doubled_inv, hmove,
      doubled_gen (by omega),
      show ((⟨t + (d + 1) + 1, h⟩ : Fin n) : ℕ) = t + d + 1 + 1 from rfl, doubledGen_right]
    have hbr := gen_braid (n + 1) (t + d + 1) (by omega)
    have hb := gen_mul_gen (n := n + 1) (t + d + 1 + 1) (by omega)
    have ha := gen_mul_gen (n := n + 1) (t + d + 1) (by omega)
    have e₁ : A (⟨t + (d + 1) + 1, by omega⟩ : Fin (n + 1)) ⟨t + (d + 1) + 2, by omega⟩ =
        gen (n + 1) (t + d + 1 + 1) * gen (n + 1) (t + d + 1 + 1) := hb.symm
    have e₂ : A (⟨t + d + 1, by omega⟩ : Fin (n + 1)) ⟨t + d + 2, by omega⟩ =
        gen (n + 1) (t + d + 1) * gen (n + 1) (t + d + 1) := ha.symm
    have hfar : gen (n + 1) (t + d + 1 + 1) * A t.castSucc ⟨t + d + 1, by omega⟩ *
        (gen (n + 1) (t + d + 1 + 1))⁻¹ = A t.castSucc ⟨t + d + 1, by omega⟩ := by
      rw [gen_conj_A_of_ne _ (by omega) (by simp; omega) (by simp), toPerm_gen (by omega)]
      congr 1 <;>
        exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff] <;> omega)
          (by simp [Fin.ext_iff] <;> omega)
    have hnear : gen (n + 1) (t + d + 1) * A t.castSucc ⟨t + d + 1, by omega⟩ *
        (gen (n + 1) (t + d + 1))⁻¹ = A t.castSucc ⟨t + (d + 1) + 1, by omega⟩ := by
      rw [gen_conj_A_of_ne _ (by omega) (by simp; omega) (by simp), toPerm_gen (by omega)]
      congr 1
      · exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)
      · exact Equiv.swap_apply_left _ _
    have hlast : gen (n + 1) (t + d + 1 + 1) * A t.castSucc ⟨t + d + 2, by omega⟩ *
        (gen (n + 1) (t + d + 1 + 1))⁻¹ = A t.castSucc ⟨t + (d + 1) + 2, by omega⟩ := by
      rw [gen_conj_A_of_ne _ (by omega) (by simp; omega) (by simp), toPerm_gen (by omega)]
      congr 1
      · exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)
      · exact Equiv.swap_apply_left _ _
    have hout : gen (n + 1) (t + d + 1) * A t.castSucc ⟨t + (d + 1) + 2, by omega⟩ *
        (gen (n + 1) (t + d + 1))⁻¹ = A t.castSucc ⟨t + (d + 1) + 2, by omega⟩ := by
      rw [gen_conj_A_of_ne _ (by omega) (by simp; omega) (by simp),
        toPerm_gen (by omega)]
      congr 1 <;>
        exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff] <;> omega)
    rw [e₁, e₂]
    generalize gen (n + 1) (t + d + 1) = a at *
    generalize gen (n + 1) (t + d + 1 + 1) = b at *
    generalize A t.castSucc (⟨t + d + 1, by omega⟩ : Fin (n + 1)) = u at *
    generalize A t.castSucc (⟨t + d + 2, by omega⟩ : Fin (n + 1)) = u' at *
    have e' : a * b * (a * a) * (a * b)⁻¹ = b * b := by
      calc a * b * (a * a) * (a * b)⁻¹ = (a * b * a) * a * (b⁻¹ * a⁻¹) := by group
        _ = b * (a * b * a) * (b⁻¹ * a⁻¹) := by
          conv_lhs => rw [hbr]
          group
        _ = _ := by rw [hbr]; group
    calc a * b * ((a * a)⁻¹ * u' * (a * a) * u) * (a * b)⁻¹
        = (a * b * (a * a) * (a * b)⁻¹)⁻¹ * (a * (b * u' * b⁻¹) * a⁻¹) *
            (a * b * (a * a) * (a * b)⁻¹) * (a * (b * u * b⁻¹) * a⁻¹) := by group
      _ = _ := by rw [e', hfar, hlast, hout, hnear]

/-- **A twist of a doubled strand** is a twist of the second strand times twists of the first. -/
theorem exists_doubleAt_pureA (p : Fin n) (s : Fin (n + 1)) :
    ∃ t : Fin n, ∃ ρ ∈ Subgroup.closure {x | ∃ b, x = pureA p.castSucc b},
      pureA p.succ s * ρ = doubleAt p (pureA p t) := by
  rcases eq_or_ne s p.succ with rfl | hs
  · exact ⟨p, 1, one_mem _, Subtype.ext (by simp [pureA, coe_doubleAt])⟩
  rcases eq_or_ne s p.castSucc with rfl | hs'
  · refine ⟨p, (pureA p.castSucc p.succ)⁻¹,
      inv_mem (Subgroup.subset_closure ⟨_, rfl⟩), Subtype.ext ?_⟩
    rw [show pureA p.succ p.castSucc = pureA p.castSucc p.succ from Subtype.ext (A_symm _ _)]
    simp [pureA, coe_doubleAt]
  obtain ⟨r, hr, hker⟩ := exists_forget_one (n := n + 1) p.castSucc
  have hne : p.succ ≠ p.castSucc := by simp [Fin.ext_iff]
  suffices h : ∃ t : Fin n, r (doubleAt p (pureA p t)) = pureA p.succ s by
    obtain ⟨t, ht⟩ := h
    refine ⟨t, (pureA p.succ s)⁻¹ * doubleAt p (pureA p t), ?_, by group⟩
    have hz : r ((pureA p.succ s)⁻¹ * doubleAt p (pureA p t)) = 1 := by
      rw [map_mul, map_inv, ht, hr _ _ (pureA p.succ s) rfl,
        if_neg (not_or.2 ⟨hne, hs'⟩), inv_mul_cancel]
    refine (Subgroup.mem_map_iff_mem
      (f := (PureBraidGroup (n + 1)).subtype) Subtype.val_injective).1 ?_
    rw [MonoidHom.map_closure]
    refine Subgroup.closure_mono ?_ (hker _ hz)
    rintro _ ⟨b, rfl⟩
    exact ⟨pureA p.castSucc b, ⟨b, rfl⟩, rfl⟩
  have hp := p.isLt
  rcases lt_or_gt_of_ne hs' with hlt | hlt
  · obtain ⟨d, hd⟩ : ∃ d, (p : ℕ) = s + d + 1 := ⟨p - s - 1, by
      simp [Fin.lt_def] at hlt; omega⟩
    refine ⟨⟨s, by omega⟩, ?_⟩
    have e : doubleAt p (pureA p ⟨s, by omega⟩) =
        (pureA p.castSucc p.succ)⁻¹ * pureA p.succ s * pureA p.castSucc p.succ *
          pureA p.castSucc s := by
      refine Subtype.ext ?_
      have k := doubled_A_of_gt d (⟨s, by omega⟩ : Fin n) (by simp only; omega)
      simp only [show (⟨(s : ℕ) + d + 1, by omega⟩ : Fin n) = p from Fin.ext hd.symm] at k
      simp only [show (⟨(s : ℕ) + d + 1, by omega⟩ : Fin (n + 1)) = p.castSucc from Fin.ext hd.symm,
        show (⟨(s : ℕ) + d + 2, by omega⟩ : Fin (n + 1)) = p.succ from
          Fin.ext (by simp only [Fin.val_succ]; omega)] at k
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_doubleAt, pureA]
      rw [A_symm p, k, A_symm p.castSucc s, A_symm p.succ s]
      rfl
    rw [e, map_mul, map_mul, map_mul, map_inv, hr _ _ (pureA p.castSucc p.succ) rfl,
      if_pos (.inl rfl), hr _ _ (pureA p.succ s) rfl, if_neg (not_or.2 ⟨hne, hs'⟩),
      hr _ _ (pureA p.castSucc s) rfl, if_pos (.inl rfl)]
    group
  · obtain ⟨d, hd⟩ : ∃ d, (s : ℕ) = p + d + 2 := ⟨s - p - 2, by
      simp [Fin.lt_def] at hlt; simp [Fin.ext_iff] at hs; omega⟩
    refine ⟨⟨p + d + 1, by omega⟩, ?_⟩
    have e : doubleAt p (pureA p ⟨p + d + 1, by omega⟩) =
        pureA p.castSucc s * pureA p.succ s := by
      refine Subtype.ext ?_
      simp only [Subgroup.coe_mul, coe_doubleAt, pureA]
      rw [doubled_A_of_lt p d (by omega)]
      congr 2 <;> exact Fin.ext (by simp [hd])
    rw [e, map_mul, hr _ _ (pureA p.castSucc s) rfl, if_pos (.inl rfl),
      hr _ _ (pureA p.succ s) rfl, if_neg (not_or.2 ⟨hne, hs'⟩), one_mul]

end FiniteTypeFoundations.PureBraid

end
