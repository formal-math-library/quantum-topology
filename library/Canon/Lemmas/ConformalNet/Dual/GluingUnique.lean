/-
Uniqueness of the space of a horizontal fusion.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.VonNeumann.ConnesFusion.MiddleTransport
import Canon.Lemmas.VonNeumann.ConnesFusion.Transport

/-!
# Uniqueness of gluings

Unitaries between the sectors that intertwine the gluing intervals identify the spaces of the
horizontal fusions, whatever standard forms these are taken along, and the operators `a ⊠ 1` and
`1 ⊠ b` go to those of the transported operators.

## Main results

* `ConformalNet.Sector.Gluing.exists_transport_both`: the unitary.
-/

open VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

namespace ConformalNet.Sector

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
    {D₁' E₁' : BicolouredNet A B}
  {D₂' E₂' : BicolouredNet B C} {H : Sector D₁ E₁} {K : Sector D₂ E₂} {H' : Sector D₁' E₁'}
  {K' : Sector D₂' E₂'}

/-- **Gluings only depend on the two gluing intervals.** -/
theorem Gluing.exists_transport_both (G : Gluing H K) (G' : Gluing H' K')
    (U : H.space ≃ₗᵢ[ℂ] H'.space)
    (hU : ∀ z v, U (H.black _ isBlack_gluingBlack z v) =
      H'.black _ isBlack_gluingBlack z (U v))
    (V : K.space ≃ₗᵢ[ℂ] K'.space)
    (hV : ∀ z v, V (K.white _ isWhite_gluingWhite z v) =
      K'.white _ isWhite_gluingWhite z (V v)) :
    ∃ e : G.space ≃ₗᵢ[ℂ] G'.space,
      (∀ a a' T, (∀ v, U (a v) = a' (U v)) → G.ActsOnFirst a T →
        G'.ActsOnFirst a' (e.conjStarAlgEquiv T)) ∧
      ∀ b b' T, (∀ v, V (b v) = b' (V v)) → G.ActsOnSecond b T →
        G'.ActsOnSecond b' (e.conjStarAlgEquiv T) := by
  -- first replace the first sector, then the second
  obtain ⟨R⟩ := G'.std.nonempty_relativeTensorProduct H'.firstBimodule K.secondBimodule
  obtain ⟨J₀, W, hW, hex⟩ := R.exists_transportFirst G.product U fun y v => hU _ v
  obtain ⟨e₂, he₂⟩ := G'.product.exists_unitary_of_middle R (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl) V fun y v => hV _ v
  have he : ∀ η ξ x, (∀ v, ξ.1 (J₀ v) = U (η.1 v)) →
      (W.trans e₂) (G.product.tmul η x) = G'.product.tmul ξ (V x) := fun η ξ x h =>
    (congrArg e₂ (hW η ξ x h)).trans (he₂ ξ ξ x fun _ => rfl)
  refine ⟨W.trans e₂, fun a a' T ha hT ξ ξ' η hξ => ?_, fun b b' T hb hT ξ η => ?_⟩
  · obtain ⟨ζ, hζ⟩ := hex ξ
    obtain ⟨ζ', hζ'⟩ := hex ξ'
    obtain ⟨x, rfl⟩ := V.surjective η
    show (W.trans e₂) (T ((W.trans e₂).symm (G'.product.tmul ξ (V x)))) = _
    rw [← he ζ ξ x hζ, LinearIsometryEquiv.symm_apply_apply, hT ζ ζ' x ?_, he ζ' ξ' x hζ']
    refine ContinuousLinearMap.ext fun v => U.injective ?_
    exact (hζ' v).symm.trans ((DFunLike.congr_fun hξ (J₀ v)).trans
      ((congrArg a' (hζ v)).trans (ha _).symm))
  · obtain ⟨ζ, hζ⟩ := hex ξ
    obtain ⟨x, rfl⟩ := V.surjective η
    show (W.trans e₂) (T ((W.trans e₂).symm (G'.product.tmul ξ (V x)))) = _
    rw [← he ζ ξ x hζ, LinearIsometryEquiv.symm_apply_apply, hT ζ x, he ζ ξ (b x) hζ, hb]

end ConformalNet.Sector
