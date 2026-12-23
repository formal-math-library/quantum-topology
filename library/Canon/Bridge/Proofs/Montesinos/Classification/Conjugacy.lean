/-
The isomorphism of polygon groups below an isomorphism of row groups is a dihedral conjugation.
-/
import Canon.Bridge.Proofs.Montesinos.Classification.Excess
import Canon.Lemmas.Montesinos.Polygon.TurnRigidity
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The dihedral conjugation below an isomorphism of row groups

When an isomorphism of row groups sends twist to twist up to inversion, it induces one of the
polygon groups.  If the excesses are equal, the chain below it turns by plus or minus the excess,
so, after a conjugation by a side if need be, it is a conjugation after a dihedral symmetry of the
sides.

## Main results

* `Montesinos.exists_quotient_equiv`, `Montesinos.exists_conjugacy`
-/

noncomputable section

open Diagram (RowGroup)
open Diagram.RowGroup (top twist parity)
open FibredBoundary (infinity areaFactor realPoint IsReflectionChain turningSum Line)
open MirrorChamber (IsMirrorSystem chamber)
open PolygonPlane (form cycleCoxeter boundaryAction)

namespace Montesinos

variable {e e' : ℤ} {r r' : List ℚ} [NeZero r.length] [NeZero r'.length] {hr : 3 ≤ r.length}
  {hr' : 3 ≤ r'.length} {hden : ∀ i, 2 ≤ denominator r i} {hden' : ∀ i, 2 ≤ denominator r' i}
  {π : RowGroup (rowValues e r) →* (cycleCoxeter hr (denominator r) hden).Group}
  {π' : RowGroup (rowValues e' r') →* (cycleCoxeter hr' (denominator r') hden').Group}

/-- The projection carries the parity to that of the length. -/
theorem IsRowProjection.lengthParity_apply (hπ : IsRowProjection π) (x : RowGroup (rowValues e r)) :
    (cycleCoxeter hr (denominator r) hden).toCoxeterSystem.lengthParity (π x) =
      parity (rowValues e r) x := by
  refine DFunLike.congr_fun (Diagram.RowGroup.hom_ext
    (f := (cycleCoxeter hr (denominator r) hden).toCoxeterSystem.lengthParity.comp π)
    (fun j => ?_) ?_) x
  · rw [MonoidHom.comp_apply, hπ.top_eq, ← CoxeterMatrix.toCoxeterSystem_simple,
      CoxeterSystem.lengthParity_simple, Diagram.RowGroup.parity_top]
  · rw [MonoidHom.comp_apply, hπ.twist_eq, map_one, Diagram.RowGroup.parity_twist]

/-- **The isomorphism of the polygon groups.** -/
theorem exists_quotient_equiv (hπ : IsRowProjection π) (hπ' : IsRowProjection π')
    (f : RowGroup (rowValues e' r') ≃* RowGroup (rowValues e r)) {a : ℤ} (ha : a = 1 ∨ a = -1)
    (hf : f (twist _) = twist (rowValues e r) ^ a) :
    ∃ g : (cycleCoxeter hr' (denominator r') hden').Group ≃*
        (cycleCoxeter hr (denominator r) hden).Group, ∀ x, g (π' x) = π (f x) := by
  set φ := π.comp f.toMonoidHom with hφ
  have hsurj : Function.Surjective φ := hπ.surjective.comp f.surjective
  have hker : π'.ker = φ.ker := by
    refine le_antisymm (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨m, rfl⟩ := hπ'.ker_le hx
      show π (f (twist (rowValues e' r') ^ m)) = 1
      rw [map_zpow, hf, map_zpow, map_zpow, hπ.twist_eq, one_zpow, one_zpow]
    · obtain ⟨m, hm⟩ := hπ.ker_le (show f x ∈ π.ker from hx)
      have : x = twist (rowValues e' r') ^ (a * m) := f.injective (by
        rw [map_zpow, hf, ← zpow_mul, ← mul_assoc,
          show a * a = 1 by rcases ha with h | h <;> simp [h], one_mul]
        exact hm.symm)
      rw [this, MonoidHom.mem_ker, map_zpow, hπ'.twist_eq, one_zpow]
  refine ⟨(QuotientGroup.quotientKerEquivOfSurjective π' hπ'.surjective).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)), fun x => ?_⟩
  rw [MulEquiv.trans_apply, show (QuotientGroup.quotientKerEquivOfSurjective π'
    hπ'.surjective).symm (π' x) = QuotientGroup.mk x from (MulEquiv.symm_apply_eq _).2 rfl]
  rfl

/-- **The dihedral conjugation.** -/
theorem exists_conjugacy (hπ : IsRowProjection π) (hπ' : IsRowProjection π')
    (hA : 0 < hyperbolicExcess r) (hAA : hyperbolicExcess r' = hyperbolicExcess r)
    {n : ZMod r.length → Fin 3 → ℝ}
    (hn : IsMirrorSystem form (cycleCoxeter hr (denominator r) hden) n)
    (hq : ![0, 0, 1] ∈ chamber form n) (hcommon : ∀ z, (∀ i, form (n i) z = 0) → z = 0)
    (f : RowGroup (rowValues e' r') ≃* RowGroup (rowValues e r))
    (hparity : ∀ x, parity (rowValues e r) (f x) = parity (rowValues e' r') x)
    (g : (cycleCoxeter hr' (denominator r') hden').Group ≃*
        (cycleCoxeter hr (denominator r) hden).Group) (hg : ∀ x, g (π' x) = π (f x))
    {L : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {P : ℕ → Line × Line} {q : ℕ → ℕ}
    (h : IsReflectionChain (rowValues e' r').length L P q)
    (hq' : ∀ j : Fin (rowValues e' r').length, (q j : ℤ) = (rowValues e' r')[j].2)
    (hL : ∀ (j : Fin (rowValues e' r').length) x,
      boundaryAction hn ⟨_, hq⟩ (π (f (top j))) x = L j • x)
    (hT : |turningSum (rowValues e' r').length L P q infinity| = hyperbolicExcess r) :
    r'.length = r.length ∧
      ∃ (w : (cycleCoxeter hr (denominator r) hden).Group) (s : ZMod r.length),
        (∀ j : ℕ, g ((cycleCoxeter hr' (denominator r') hden').simple j) =
            w * (cycleCoxeter hr (denominator r) hden).simple (s + j) * w⁻¹ ∧
          denominator r (s + j) = denominator r' j) ∨
        ∀ j : ℕ, g ((cycleCoxeter hr' (denominator r') hden').simple j) =
            w * (cycleCoxeter hr (denominator r) hden).simple (s - j) * w⁻¹ ∧
          denominator r (s - j - 1) = denominator r' j := by
  have hcut : ∀ (i : ZMod r'.length),
      π' (top ⟨i.val, i.val_lt.trans (by simp)⟩) =
        (cycleCoxeter hr' (denominator r') hden').simple i := fun i => by
    rw [hπ'.top_eq]
    simp
  -- an element after which the chain turns by plus the excess
  obtain ⟨u, K, hKu, hKsum⟩ : ∃ (u : (cycleCoxeter hr (denominator r) hden).Group)
      (K : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ),
      (∀ x, boundaryAction hn ⟨_, hq⟩ u x = K • x) ∧
      turningSum (rowValues e' r').length (fun j => K * L j * K⁻¹)
        (fun j => FibredBoundary.mapPair K (P j)) q infinity = hyperbolicExcess r := by
    simp only [h.turningSum_conj]
    rcases abs_eq hA.le |>.1 hT with e₁ | e₁
    · exact ⟨1, 1, fun x => by simp, by
        rw [FibredBoundary.sgn_areaFactor_of_pos (by simp [FibredBoundary.areaFactor_one]), e₁,
          one_mul]⟩
    · refine ⟨π (f (top ⟨0, by simp⟩)), L 0, hL ⟨0, by simp⟩, ?_⟩
      rw [FibredBoundary.sgn, sign_neg (h.reflection 0).reversing, e₁, SignType.coe_neg_one,
        neg_one_mul, neg_neg]
  obtain ⟨F, c, hF, hc, hper, hstep, hsum⟩ :=
    (h.conj K).exists_chord_chain (n := (rowValues e' r').length) (by simp)
  rw [hsum] at hKsum
  have hqi : ∀ i : ZMod r'.length, q i.val = denominator r' i := fun i => by
    have e₁ := hq' ⟨i.val, i.val_lt.trans (by simp)⟩
    rw [Fin.getElem_fin, getElem_rowValues i.val_lt] at e₁
    change (q i.val : ℤ) = ((r'[i.val]'i.val_lt).den : ℤ) at e₁
    rw [denominator, List.getD_eq_getElem _ _ i.val_lt]
    exact_mod_cast e₁
  have hband : c r'.length = c 0 := by
    have e₁ := hq' ⟨r'.length, by simp⟩
    rw [Fin.getElem_fin, getElem_rowValues_last] at e₁
    change (q r'.length : ℤ) = 1 at e₁
    have hq1 : q r'.length = 1 := by exact_mod_cast e₁
    have hwrap : c (r'.length + 1) = c 0 := by
      have := hper 0
      rwa [zero_add, length_rowValues] at this
    rcases hstep r'.length with e₂ | ⟨-, h1, h2⟩
    · exact e₂.trans hwrap
    · rw [hq1, Nat.cast_one, div_one, sub_self] at *
      linarith
  have hnext : ∀ i : ZMod r'.length, c (i + 1).val = c (i.val + 1) := fun i => by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    rcases (Nat.succ_le_of_lt i.val_lt).lt_or_eq with h' | h'
    · rw [Nat.mod_eq_of_lt h']
    · change i.val + 1 = r'.length at h'
      rw [h', Nat.mod_self, hband]
  have hfix : ∀ (i : ZMod r'.length) (y : Line),
      boundaryAction hn ⟨_, hq⟩ (g.trans (MulAut.conj u)
        ((cycleCoxeter hr' (denominator r') hden').simple i)) y =
        (K * L i.val * K⁻¹) • y := fun i y => by
    rw [MulEquiv.trans_apply, MulAut.conj_apply, ← hcut, hg, map_mul, map_mul, map_inv,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, mul_smul, mul_smul, hKu, hL]
    congr 2
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hKu, smul_inv_smul]
  have hA' : ∑ i, (1 - 1 / (denominator r' i : ℝ)) - 2 = hyperbolicExcess r := by
    rw [excess_eq_hyperbolicExcess, hAA]
  have hq₀ : (![0, 0, 1] : Fin 3 → ℝ) ∈ PolygonPlane.future := ⟨by simp [PolygonPlane.form_apply],
    by simp⟩
  have hsum' : ∑ j ∈ Finset.range r'.length, Turning.turn (c j) (c (j + 1)) =
      hyperbolicExcess r := by
    rw [← hKsum, length_rowValues, Finset.sum_range_succ, left_eq_add,
      show c (r'.length + 1) = c r'.length by
        have := hper 0
        rw [zero_add, length_rowValues] at this
        rw [this, hband],
      Turning.turn_self]
  obtain ⟨hlen, w, s, hws⟩ := PolygonPlane.exists_conj_of_turn_eq_excess hr' hr hden' hden
    (by linarith) hn hq hq₀ hcommon (g.trans (MulAut.conj u)) (fun i => by
      rw [← hcut, MulEquiv.trans_apply, MulAut.conj_apply, hg, map_mul, map_mul, map_inv,
        hπ.lengthParity_apply, hparity, Diagram.RowGroup.parity_top, mul_comm _
          (Multiplicative.ofAdd
          (1 : ZMod 2)), mul_inv_cancel_right])
    hF (c := fun i => c i.val) (fun i => (hc _).1) (fun i => by
      constructor <;> rw [hfix] <;>
        refine (eq_inv_smul_iff.2 ?_).trans rfl <;> rw [← mul_smul, ← mul_smul]
      · have := (hc i.val).2.fst
        simp only [FibredBoundary.chordPair] at this
        rwa [mul_smul, mul_smul] at this ⊢
      · have := (hc i.val).2.snd
        simp only [FibredBoundary.chordPair] at this
        rwa [mul_smul, mul_smul] at this ⊢)
    (fun i => by rw [← hqi, hnext]; exact hstep _)
    (by
      rw [hA', ← hsum']
      refine Finset.sum_nbij' (fun i : ZMod r'.length => i.val) (fun j => (j : ZMod r'.length))
        (fun i _ => Finset.mem_range.2 i.val_lt) (fun _ _ => Finset.mem_univ _)
        (fun i _ => ZMod.natCast_zmod_val i)
        (fun j hj => ZMod.val_natCast_of_lt (Finset.mem_range.1 hj)) fun i _ => ?_
      rw [hnext])
  refine ⟨hlen, u⁻¹ * w, s, ?_⟩
  have key : ∀ x y, g.trans (MulAut.conj u) x = w * y * w⁻¹ →
      g x = u⁻¹ * w * y * (u⁻¹ * w)⁻¹ := fun x y e₁ => by
    rw [MulEquiv.trans_apply, MulAut.conj_apply] at e₁
    calc g x = u⁻¹ * (u * g x * u⁻¹) * u := by group
      _ = _ := by rw [e₁]; group
  exact hws.imp (fun H j => ⟨key _ _ (H j).1, (H j).2⟩) fun H j => ⟨key _ _ (H j).1, (H j).2⟩

end Montesinos

end
