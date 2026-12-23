/-
The de Rham differential of composite fields squares to zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.BoundaryDerivative
import Canon.Lemmas.FieldTheoryResults.BVBFV.DeRhamField

/-!
# The square of the de Rham differential

## Main results

* `FieldTheoryResults.BVBFV.derivation_deRhamField_derivation`: the derivation by the de Rham differential of
  the composite fields squares to zero.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {R : Type} [CommRing R] {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}

/-- Derivations commute with constants. -/
theorem derivation_const_smul {W : GradedSpace.{0}} {s : ℤ} (L : GradedLinearMap W W s) (c : R)
    (F : List W.Point → R) : L.derivation (c • F) = c • L.derivation F := by
  have h := L.derivation_smul_add (-1 : R) 0 0
  rw [smul_zero, add_zero, neg_one_smul, neg_add_cancel] at h
  have h' := L.derivation_smul_add c F 0
  rwa [h, add_zero, add_zero] at h'

/-- The differential of forms on a part of the boundary squares to zero. -/
theorem signedDeriv_signedDeriv {s : Set P.N} (hs : IsClosed s) (r r' : ℤ) {q : ℕ}
    (α : sideForms n P.N s q) : signedDeriv hs r (q + 1) (signedDeriv hs r' q α) = 0 := by
  simp only [signedDeriv, LinearMap.smul_apply, map_zsmul]
  refine Eq.trans (congrArg _ (congrArg _ (Subtype.ext (a2 := (0 : sideForms n P.N s (q + 2)))
    (Manifold.extDeriv_extDeriv α.2.1)))) ?_
  rw [smul_zero, smul_zero]

/-- **The derivation by the de Rham differential squares to zero** on functionals that vanish where
one of the fields does. -/
theorem derivation_deRhamField_derivation
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → R}
    (hF : ∀ l i l', F (l ++ ⟨i, 0⟩ :: l') = 0) :
    (deRhamField P ι ρ deg).derivation ((deRhamField P ι ρ deg).derivation F) = 0 := by
  set L := deRhamField P ι ρ deg
  have hz : L.derivation (0 : List (compositeSpace n P.N ι ρ P.aPart deg).Point → R) = 0 := by
    have h := derivation_const_smul L (0 : R) 0
    rwa [zero_smul, zero_smul] at h
  have hc : ∀ (G : List (compositeSpace n P.N ι ρ P.aPart deg).Point → R) x l,
      L.derivation G (x :: l) = L.sumImage x (fun y => G (y :: l)) +
        koszulSign R (-1) ((compositeSpace n P.N ι ρ P.aPart deg).degree x.1) *
          L.derivation (fun k => G (x :: k)) l := fun G x l => rfl
  funext l
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    have h₀ := ih (F := fun k => F (x :: k)) fun k => hF (x :: k)
    rcases x with ⟨z | ⟨inA, I, q⟩, α⟩
    · have hs : ∀ g : _ → R, L.sumImage ⟨Sum.inl z, α⟩ g = 0 := fun g => by
        classical exact DFinsupp.sum_zero_index
      have e : (fun k => L.derivation F (⟨Sum.inl z, α⟩ :: k)) =
          koszulSign R (-1) ((compositeSpace n P.N ι ρ P.aPart deg).degree (Sum.inl z)) •
            L.derivation (fun k => F (⟨Sum.inl z, α⟩ :: k)) := funext fun k => by
        rw [hc, hs, zero_add]
        rfl
      rw [hc, hs, e, derivation_const_smul, Pi.smul_apply, h₀]
      simp
    · set x : (compositeSpace n P.N ι ρ P.aPart deg).Point := ⟨Sum.inr (inA, I, q), α⟩
      set dα := signedDeriv (isClosed_side P inA) (compositeDegree n inA I.1.length - q) q α
      let y : (compositeSpace n P.N ι ρ P.aPart deg).Point := ⟨Sum.inr (inA, I, q + 1), dα⟩
      have hs : ∀ G : List (compositeSpace n P.N ι ρ P.aPart deg).Point → R,
          (∀ i k, G (⟨i, 0⟩ :: k) = 0) → ∀ k, L.sumImage x (fun y => G (y :: k)) = G (y :: k) :=
        fun G hG k => sumImage_single L (i := Sum.inr (inA, I, q)) rfl α (hG _ k)
      have e : (fun k => L.derivation F (x :: k)) =
          koszulSign R (-1) ((compositeSpace n P.N ι ρ P.aPart deg).degree x.1) •
            L.derivation (fun k => F (x :: k)) + fun k => F (y :: k) := funext fun k => by
        rw [hc, hs F fun i k => hF [] i k]
        exact add_comm _ _
      have h : ∀ i k, L.derivation F (⟨i, 0⟩ :: k) = 0 := fun i k => by
        have h₁ : L.sumImage ⟨i, 0⟩ (fun y => F (y :: k)) = 0 := by
          classical
          rw [GradedLinearMap.sumImage, map_zero]
          exact DFinsupp.sum_zero_index
        rw [hc, h₁, show (fun k => F (⟨i, 0⟩ :: k)) = 0 from funext fun k => hF [] i k, hz,
          Pi.zero_apply, mul_zero, add_zero]
      have hy : L.sumImage y (fun y => F (y :: l)) = 0 := by
        refine (sumImage_single L (i := Sum.inr (inA, I, q + 1)) rfl dα (hF [] _ l)).trans ?_
        exact (congrArg (fun β : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) (q + 2) =>
          F (⟨Sum.inr (inA, I, q + 2), β⟩ :: l)) (signedDeriv_signedDeriv _ _ _ α)).trans
            (hF [] _ l)
      have hd : koszulSign R (-1) ((compositeSpace n P.N ι ρ P.aPart deg).degree y.1) =
          -koszulSign R (-1) ((compositeSpace n P.N ι ρ P.aPart deg).degree x.1) := by
        have h : (compositeSpace n P.N ι ρ P.aPart deg).degree y.1 =
            (compositeSpace n P.N ι ρ P.aPart deg).degree x.1 + -1 := by
          simp only [x, y, compositeSpace]
          push_cast
          ring
        rw [h, koszulSign_add_right, show koszulSign R (-1) (-1) = -1 by simp [koszulSign],
          mul_neg_one]
      rw [hc, hs _ h, e, L.derivation_smul_add, Pi.add_apply, Pi.smul_apply, h₀, hc F y, hy, hd]
      simp

end FieldTheoryResults.BVBFV
