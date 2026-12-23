/-
The class of the integral of a gauge and the formula for the Rogers sum.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Conjugate
import Canon.Lemmas.FurtherTheory.ChernSimons.Independence

/-!
# The value of the Chern–Simons invariant

For a fixed group every gauge and every fundamental domain give the integral modulo `π²` that
equals one Rogers sum, and conjugate groups have triangulations with the same shapes and signs.
So the class of the integral is one for all structures with conjugate groups, and its imaginary
part is the volume.

## Main results

* `Hyperbolic.CompleteStructure.chernSimonsClass_eq_of_isConjugate`: one class for conjugates.
* `Hyperbolic.CompleteStructure.sum_extendedRogers_eq_mk`: the formula for the sum.
-/

noncomputable section

open FurtherTheory.ChernSimons FiniteTypeFoundations MeasureTheory
open scoped MatrixGroups Real

namespace Hyperbolic.CompleteStructure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : CompleteStructure X}
  {T : CompleteStructure Y} {f f' : UpperHalfSpace → SL(2, ℂ)} {F F' : Set UpperHalfSpace}
  {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The class of the integral is one for conjugate groups.** -/
theorem chernSimonsClass_eq_of_isConjugate (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume ≠ ⊤) (hT : T.IsOriented)
    (hvolT : T.volume ≠ ⊤) {k' : ℕ} {m' l' : Fin k' → T.Γ} {g' : Fin k' → SL(2, ℂ)}
    {a' b' : Fin k' → ℂ} (h' : T.IsCuspCoordinates m' l' g' a' b') (hconj : S.IsConjugate T)
    (hf : S.IsGauge f) (hF : IsFundamentalDomain S.Γ F) (hf' : T.IsGauge f')
    (hF' : IsFundamentalDomain T.Γ F') :
    chernSimonsClass f F = chernSimonsClass f' F' := by
  obtain ⟨D⟩ := exists_admissibleData hΓ h
  obtain ⟨A, hA⟩ := hconj
  obtain ⟨G, hG, hGs⟩ := D.exists_strongFlattening hΓ h
  have hsign : (D.conj hA).sign = D.sign := funext fun t => D.sign_conj hA t
  refine chernSimonsClass_eq_of_mk_eq ((sum_extendedRogers_eq_chernSimonsIntegral hΓ h hvol hf hF
    (D.hasDegreeOne hΓ h) D.idealization hG hGs).symm.trans (Eq.trans ?_
      (sum_extendedRogers_eq_chernSimonsIntegral hT h' hvolT hf' hF'
        ((D.conj hA).hasDegreeOne hT h') (D.conj hA).idealization (Fl := G)
        (fun t => (hG t).trans (D.shape_conj hA t).symm) (hsign.symm ▸ hGs))))
  rw [hsign]
  rfl

/-- **The Rogers sum in terms of a value of the class of the integral.** -/
theorem sum_extendedRogers_eq_mk (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hvol : S.volume ≠ ⊤) (hf : S.IsGauge f) (hF : IsFundamentalDomain S.Γ F) {c : ℝ}
    (hc : (c : AddCircle (π ^ 2)) = chernSimonsClass f F) {K : OrderedGluing}
    {ε : Fin K.numTet → ℤ} {φ : C(K.Space, CuspCompactification S.Γ)} (hφ : HasDegreeOne K ε φ)
    (I : IdealizationData S.Γ K φ) {Fl : Fin K.numTet → FlattenedBloch.Flattening}
    (hFl : ∀ t, (Fl t).z = I.shape t) (hs : FlattenedBloch.IsStrongFlattening K ε Fl) :
    ∑ t, ε t • extendedRogers (Fl t) =
      QuotientAddGroup.mk (Complex.I * ((S.volume.toReal : ℂ) + Complex.I * c)) := by
  rw [sum_extendedRogers_eq_chernSimonsIntegral hΓ h hvol hf hF hφ I hFl hs,
    ← im_chernSimonsIntegral_eq_volume hΓ h hf hvol hF]
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hc)
  refine mk_eq_mk_piSq (-n) ?_
  rw [zsmul_eq_mul] at hn
  have e : ((n : ℂ) * (π : ℂ) ^ 2) =
      ((-c + -(chernSimonsIntegral f F).re : ℝ) : ℂ) := by exact_mod_cast hn
  push_cast at e ⊢
  linear_combination e - Complex.re_add_im (chernSimonsIntegral f F) - (c : ℂ) * Complex.I_sq

end Hyperbolic.CompleteStructure

end
