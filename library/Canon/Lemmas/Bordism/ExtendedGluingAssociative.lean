/-
Associativity of the gluing of extended bordisms.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.GluingAssoc

/-!
# Associativity of the gluing of extended bordisms

A gluing of a gluing of two extended bordisms with a third one is a gluing of the first with
every gluing of the last two: the two sums of Maslov indices in the weights agree by the exchange
identity across the middle bordism.

## Main results

* `BordismB.ExtendedBordismB.IsGluing.assoc`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology Set Manifold

noncomputable section

namespace BordismB.ExtendedBordismB

variable {R S T U : ExtendedSurface} {W : ExtendedBordismB R S} {M : ExtendedBordismB S T}
  {N : ExtendedBordismB T U} {WM : ExtendedBordismB R T} {MN : ExtendedBordismB S U}
  {Z : ExtendedBordismB R U}
  {i₁ : W.toBordismB.carrier → WM.toBordismB.carrier}
  {i₂ : M.toBordismB.carrier → WM.toBordismB.carrier}
  {l₂ : M.toBordismB.carrier → MN.toBordismB.carrier}
  {l₃ : N.toBordismB.carrier → MN.toBordismB.carrier}
  {k₁₂ : WM.toBordismB.carrier → Z.toBordismB.carrier}
  {k₃ : N.toBordismB.carrier → Z.toBordismB.carrier}

/-- **Associativity.**  A gluing of a gluing with a third bordism is a gluing of the first with
every gluing of the last two. -/
theorem IsGluing.assoc (h₁ : W.IsGluing M WM i₁ i₂) (h₂ : M.IsGluing N MN l₂ l₃)
    (h : WM.IsGluing N Z k₁₂ k₃) :
    W.IsGluing MN Z (k₁₂ ∘ i₁) (h₂.1.desc (k₁₂ ∘ i₂) k₃) := by
  obtain ⟨hi, βS, hβS, hwi⟩ := h₁
  obtain ⟨hl, βl, hβl, hwl⟩ := h₂
  obtain ⟨hk, βk, hβk, hwk⟩ := h
  refine ⟨hi.assoc hl hk, βS, hβS, ?_⟩
  obtain ⟨βR, hβR, hR⟩ := R.isLagrangian
  obtain ⟨βU, hβU, hU⟩ := U.isLagrangian
  rw [hwk, hwi, hwl, hi.pushLagrangian_eq, hl.pullLagrangian_eq, hβl.eq (k := 1) hβk]
  have hx := BordismB.maslovIndexB_exchange M.toBordismB hβS hβk
    (W.toBordismB.isLagrangianB_pushLagrangian hβR hβS hR)
    (S.isLagrangian.of_isCupPairing hβS) (T.isLagrangian.of_isCupPairing hβk)
    (N.toBordismB.isLagrangianB_pullLagrangian hβk hβU hU)
  linarith

end BordismB.ExtendedBordismB

end
