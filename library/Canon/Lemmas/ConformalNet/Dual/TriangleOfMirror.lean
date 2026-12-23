/-
Triangle identities of adjunctions that are their own mirror.
-/
import Canon.Lemmas.ConformalNet.Dual.TriangleMirroredFirst
import Canon.Lemmas.ConformalNet.Dual.TurnedMirrored
import Canon.Lemmas.ConformalNet.TrivialNet

/-!
# Triangle identities of adjunctions that are their own mirror

Let `F` and `G` be each the other with the colours exchanged, with fusions that the exchange
fixes, and unit and counit equivalent to their mirrors. Then the triangle identity on one defect
gives the one on the other, also for the adjunction turned upside down.

## Main results

* `ConformalNet.BicolouredNet.satisfiesTriangle'_of_mirror`, `satisfiesTriangle_turned_of_mirror`.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

namespace BicolouredNet

namespace Fusion

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}

/-- Fusions with the same two families of maps are equal. -/
theorem eq_of_maps (φ φ' : Fusion D E F) (h₁ : ∀ I x, φ.left I x = φ'.left I x)
    (h₂ : ∀ I y, φ.right I y = φ'.right I y) : φ = φ' := by
  have e₁ : φ.left = φ'.left := funext fun I => NormalStarAlgHom.ext (h₁ I)
  have e₂ : φ.right = φ'.right := funext fun I => NormalStarAlgHom.ext (h₂ I)
  cases φ
  cases φ'
  cases e₁
  cases e₂
  rfl

/-- A fusion that an isomorphism carries to its exchanged one is that one, carried back. -/
theorem exchanged_congr_eq {E' : BicolouredNet B A} {F' : BicolouredNet A A}
    {D' : BicolouredNet A B}
    (φ : Fusion D' E' F') (β : DefectIso D' E'.exchanged) (γ : DefectIso E' D'.exchanged)
    (κ : DefectIso F' F'.exchanged)
    (hl : ∀ I x, κ.hom I (φ.left I x) = φ.exchanged.left I (β.hom I.leftPart x))
    (hr : ∀ I y, κ.hom I (φ.right I y) = φ.exchanged.right I (γ.hom I.rightPart y)) :
    φ.exchanged.congr β γ κ.symm = φ :=
  eq_of_maps _ _
    (fun I x => (congrArg (κ.symm.hom I) (hl I x)).symm.trans (κ.symm_hom_apply I _))
    fun I y => (congrArg (κ.symm.hom I) (hr I y)).symm.trans (κ.symm_hom_apply I _)

end Fusion

variable {A : Net} {F : BicolouredNet A Net.trivial} {G : BicolouredNet Net.trivial A}
    {FG : BicolouredNet A A}
  {GF : BicolouredNet Net.trivial Net.trivial} {φ : Fusion F G FG} {ψ : Fusion G F GF}
  {η : Sector (identity Net.trivial) GF} {ε : Sector FG (identity A)}
  (β : DefectIso F G.exchanged) (γ : DefectIso G F.exchanged) (κ₁ : DefectIso FG FG.exchanged)
  (κ₂ : DefectIso GF GF.exchanged)
  (hφl : ∀ I x, κ₁.hom I (φ.left I x) = φ.exchanged.left I (β.hom I.leftPart x))
  (hφr : ∀ I y, κ₁.hom I (φ.right I y) = φ.exchanged.right I (γ.hom I.rightPart y))
  (hψl : ∀ I x, κ₂.hom I (ψ.left I x) = ψ.exchanged.left I (γ.hom I.leftPart x))
  (hψr : ∀ I y, κ₂.hom I (ψ.right I y) = ψ.exchanged.right I (β.hom I.rightPart y))
  {i : η.space ≃ₗᵢ⋆[ℂ] η.space} (hi : ∀ v, i (i v) = v)
  {j : ε.space ≃ₗᵢ⋆[ℂ] ε.space} (hj : ∀ v, j (j v) = v)
  (U : η.space ≃ₗᵢ[ℂ]
    (((η.rotated.turned hi).congrUpper (identityExchanged Net.trivial).symm).congrLower κ₂).space)
  (hUu : ∀ x v, U (η.upper _ isUpper_standard x v) =
    (((η.rotated.turned hi).congrUpper (identityExchanged Net.trivial).symm).congrLower κ₂).upper _
      isUpper_standard x (U v))
  (hUl : ∀ x v, U (η.lower _ isLower_standard_reverse x v) =
    (((η.rotated.turned hi).congrUpper (identityExchanged Net.trivial).symm).congrLower κ₂).lower _
      isLower_standard_reverse x (U v))
  (V : ε.space ≃ₗᵢ[ℂ]
    (((ε.rotated.turned hj).congrLower (identityExchanged A).symm).congrUpper κ₁).space)
  (hVu : ∀ x v, V (ε.upper _ isUpper_standard x v) =
    (((ε.rotated.turned hj).congrLower (identityExchanged A).symm).congrUpper κ₁).upper _
      isUpper_standard x (V v))
  (hVl : ∀ x v, V (ε.lower _ isLower_standard_reverse x v) =
    (((ε.rotated.turned hj).congrLower (identityExchanged A).symm).congrUpper κ₁).lower _
      isLower_standard_reverse x (V v))

include hφl hφr hψl hψr hUu hUl hVu hVl in
/-- **The triangle identity on `G` is the mirror of the one on `F`.** -/
theorem satisfiesTriangle'_of_mirror (hA : A.IsConformal) (hFG : FG.IsDefect) (hGF : GF.IsDefect)
    (h : SatisfiesTriangle φ ψ η ε) : SatisfiesTriangle' φ ψ η ε := by
  have hm := satisfiesTriangle'_congr (satisfiesTriangle'_mirrored h hi hj) β γ κ₁.symm κ₂.symm
    (κ₁' := κ₁) (κ₂' := κ₂) (fun I x => κ₁.hom_symm_apply I x) fun I x => κ₂.hom_symm_apply I x
  rw [Fusion.exchanged_congr_eq φ β γ κ₁ hφl hφr,
    Fusion.exchanged_congr_eq ψ γ β κ₂ hψl hψr] at hm
  exact hm.of_intertwined hA Net.isConformal_trivial hFG hGF U hUu hUl V hVu hVl

include hφl hφr hψl hψr hUu hUl hVu hVl in
/-- **Turned upside down, the triangle identity on `G` is also the mirror of that on `F`.** -/
theorem satisfiesTriangle_turned_of_mirror (hA : A.IsConformal) (hFG : FG.IsDefect)
    (hGF : GF.IsDefect) {k : η.space ≃ₗᵢ⋆[ℂ] η.space} (hk : ∀ v, k (k v) = v)
    {k' : ε.space ≃ₗᵢ⋆[ℂ] ε.space} (hk' : ∀ v, k' (k' v) = v)
    (h : SatisfiesTriangle' ψ φ (ε.turned hk') (η.turned hk)) :
    SatisfiesTriangle ψ φ (ε.turned hk') (η.turned hk) := by
  obtain ⟨i', hi'⟩ := exists_conjugation η.space
  obtain ⟨j', hj'⟩ := exists_conjugation ε.space
  have hm := satisfiesTriangle_congr (satisfiesTriangle_mirrored h (i := j') hj' (j := i') hi')
    γ β κ₂.symm κ₁.symm (κ₁' := κ₂) (κ₂' := κ₁) (fun I x => κ₂.hom_symm_apply I x)
    fun I x => κ₁.hom_symm_apply I x
  rw [Fusion.exchanged_congr_eq φ β γ κ₁ hφl hφr,
    Fusion.exchanged_congr_eq ψ γ β κ₂ hψl hψr] at hm
  let U₀ : η.space ≃ₗᵢ[ℂ] η.space := U
  let V₀ : ε.space ≃ₗᵢ[ℂ] ε.space := V
  let W₂ : η.space ≃ₗᵢ[ℂ] η.space := Sector.turnedMirror i k i' U₀
  let W₁ : ε.space ≃ₗᵢ[ℂ] ε.space := Sector.turnedMirror j k' j' V₀
  exact hm.of_intertwined Net.isConformal_trivial hA hGF hFG W₁
    (Sector.turnedMirror_upper (H₀ := ε) κ₁ (identityExchanged A).symm hj V₀ hk' hj' hVl)
    (Sector.turnedMirror_lower (H₀ := ε) κ₁ (identityExchanged A).symm hj V₀ hk' hj' hVu)
    W₂
    (Sector.turnedMirror_upper (H₀ := η) (identityExchanged Net.trivial).symm κ₂ hi U₀ hk hi' hUl)
    (Sector.turnedMirror_lower (H₀ := η) (identityExchanged Net.trivial).symm κ₂ hi U₀ hk hi' hUu)

end BicolouredNet

end ConformalNet
