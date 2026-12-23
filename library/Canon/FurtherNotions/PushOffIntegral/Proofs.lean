/-
The framed Kontsevich integral as a limit, and its value: proof.
-/
import Canon.Lemmas.Kontsevich.FramedLimit.LevelFraming
import Canon.Lemmas.Kontsevich.FramedLimit.Limit
import Canon.FurtherNotions.PushOffIntegral.Statements

/-!
# The framed Kontsevich integral as a limit: proof

For framings that are horizontal to first order at the critical points of the height the limit is
`Kontsevich.FramedLimit.tendsto_preliminaryFramedIntegral`.  Every framing can be deformed into one
that is horizontal near these points.
-/

noncomputable section

namespace FurtherNotions

/-- **The framed Kontsevich integral is `Z(K) · exp(w Θ / 2)`.**

Route: the source cites Goryunov for the existence of the limit and then applies the deframing
operator to the limit.  Here the operator is applied to `Z(K, K_ε)` for every small `ε > 0`
(`Kontsevich.FramedLimit.IsPushFamily.preliminaryFramedIntegral_eq`), so that only the unframed part
has to converge.  It does by the source's argument on the `2 ^ m` lifts of `m` chords
(`Kontsevich.FramedLimit.IsPushFamily.tendsto_toReduced`).  The deformation of the framing, which the
source does not need, is `Kontsevich.FramedLimit.exists_level_framing_isSelfLinkingNumber`. -/
theorem isFramedKontsevichIntegral_framedIntegral_proved
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.toLink.IsMorse)
    (w : ℤ) (hw : K.IsSelfLinkingNumber w) :
    ((∀ s, deriv (fun t => K.toFun 0 t 2) s = 0 →
        K.framing 0 s 2 = 0 ∧ deriv (fun t => K.framing 0 t 2) s = 0) →
      IsFramedKontsevichIntegral K (Kontsevich.framedIntegral K.toLink fun _ => w)) ∧
    ∃ K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K'.toLink = K.toLink ∧ K.IsotopicB K' ∧
      IsFramedKontsevichIntegral K' (Kontsevich.framedIntegral K.toLink fun _ => w) := by
  refine ⟨fun h => Kontsevich.FramedLimit.tendsto_preliminaryFramedIntegral K hK h hw, ?_⟩
  obtain ⟨K', h1, h2, h3, h4, -⟩ :=
    Kontsevich.FramedLimit.exists_level_framing_isSelfLinkingNumber K hK hw one_pos
  refine ⟨K', h1, h2, ?_⟩
  rw [← h1] at hK h4 ⊢
  exact Kontsevich.FramedLimit.tendsto_preliminaryFramedIntegral K' hK h4 h3

end FurtherNotions

end
