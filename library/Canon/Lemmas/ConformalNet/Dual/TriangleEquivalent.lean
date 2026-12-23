/-
Triangle identities for unitarily equivalent units and counits.
-/
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.ConformalNet.Coercions
import Canon.Lemmas.ConformalNet.Dual.IdentityDefect
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.VonNeumann.ConnesFusion.MiddleTransport
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm

/-!
# Triangle identities for unitarily equivalent units and counits

Between conformal nets and for defects a unitary that intertwines the two halves of the circle
intertwines all intervals. So horizontal fusion, and with it the second triangle identity, does not
change under such a unitary.

## Main results

* `ConformalNet.Sector.IsHorizontalFusion.congr_first`, `congr_second`: one sector replaced.
* `ConformalNet.BicolouredNet.SatisfiesTriangle'.of_intertwined`: the triangle identity.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A B C : Net}

namespace Sector

/-- A unitary that intertwines the two halves intertwines all intervals. -/
theorem exists_hom_of_unitary {D E : BicolouredNet A B} {H H' : Sector D E} (hA : A.IsConformal)
    (hB : B.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect) (W : H'.space ≃ₗᵢ[ℂ] H.space)
    (hu : ∀ x v, W (H'.upper _ BiInterval.isUpper_standard x v) =
      H.upper _ BiInterval.isUpper_standard x (W v))
    (hl : ∀ x v, W (H'.lower _ BiInterval.isLower_standard_reverse x v) =
      H.lower _ BiInterval.isLower_standard_reverse x (W v)) :
    ∃ f : Hom H' H, f.toCLM = W.toContinuousLinearEquiv.toContinuousLinearMap :=
  exists_hom_of_halves hA hB hD hE _ (fun x => ContinuousLinearMap.ext (hu x)) fun x =>
    ContinuousLinearMap.ext (hl x)

variable {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {F₁ F₂ : BicolouredNet A C}
  {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {L : Sector F₁ F₂}

/-- Horizontal fusion with the first sector replaced by an equivalent one. -/
theorem IsHorizontalFusion.congr_first {H H' : Sector D₁ E₁} {K : Sector D₂ E₂}
    (h : IsHorizontalFusion φ ψ H K L) (hA : A.IsConformal) (hB : B.IsConformal)
    (hD : D₁.IsDefect) (hE : E₁.IsDefect) (W : H'.space ≃ₗᵢ[ℂ] H.space)
    (hu : ∀ x v, W (H'.upper _ BiInterval.isUpper_standard x v) =
      H.upper _ BiInterval.isUpper_standard x (W v))
    (hl : ∀ x v, W (H'.lower _ BiInterval.isLower_standard_reverse x v) =
      H.lower _ BiInterval.isLower_standard_reverse x (W v)) :
    IsHorizontalFusion φ ψ H' K L := by
  obtain ⟨G, U, hw, hb, hu₁, hu₂, hl₁, hl₂⟩ := h
  obtain ⟨f, hf⟩ := exists_hom_of_unitary hA hB hD hE W hu hl
  have hc : ∀ {a : H.space →L[ℂ] H.space} {a' : H'.space →L[ℂ] H'.space},
      f.toCLM ∘L a' = a ∘L f.toCLM → ∀ v, W (a' v) = a (W v) := fun {a a'} h v => by
    rw [hf] at h
    exact DFunLike.congr_fun h v
  obtain ⟨R⟩ := G.std.nonempty_relativeTensorProduct H'.firstBimodule K.secondBimodule
  have hW : ∀ y v, W ((H'.firstBimodule.right y).unop v) = (H.firstBimodule.right y).unop (W v) :=
    fun y v => hc (f.comm_black _ isBlack_gluingBlack _) v
  obtain ⟨e, he⟩ := G.product.exists_unitary_of_middle R W hW (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl)
  let c : G.std.boundedVectors H'.firstBimodule → G.std.boundedVectors H.firstBimodule :=
    G.std.boundedVectorsComp (X := H'.firstBimodule) (X' := H.firstBimodule)
      W.toContinuousLinearEquiv.toContinuousLinearMap
      fun y => ContinuousLinearMap.ext fun v => hW y v
  have hfirst : ∀ a a' T, f.toCLM ∘L a' = a ∘L f.toCLM → G.ActsOnFirst a
      ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L T ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) →
      Gluing.ActsOnFirst ⟨G.std, R⟩ a'
        (((e.trans U).symm.toContinuousLinearEquiv :
            L.space →L[ℂ] (Gluing.mk G.std R).space) ∘L T ∘L
          ((e.trans U).toContinuousLinearEquiv :
            (Gluing.mk G.std R).space →L[ℂ] L.space)) := by
    intro a a' T ha h ξ ξ' η hξ
    refine e.injective ((e.apply_symm_apply _).trans ?_)
    show U.symm (T (U (e (R.tmul ξ η)))) = e (R.tmul ξ' η)
    rw [he ξ (c ξ) η fun _ => rfl, he ξ' (c ξ') η fun _ => rfl]
    exact h (c ξ) (c ξ') _ (ContinuousLinearMap.ext fun v =>
      (congrArg W (DFunLike.congr_fun hξ v)).trans (hc ha _))
  have hsecond : ∀ b T, G.ActsOnSecond b
      ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L T ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) →
      Gluing.ActsOnSecond ⟨G.std, R⟩ b
        (((e.trans U).symm.toContinuousLinearEquiv :
            L.space →L[ℂ] (Gluing.mk G.std R).space) ∘L T ∘L
          ((e.trans U).toContinuousLinearEquiv :
            (Gluing.mk G.std R).space →L[ℂ] L.space)) := by
    intro b T h ξ η
    refine e.injective ((e.apply_symm_apply _).trans ?_)
    show U.symm (T (U (e (R.tmul ξ η)))) = e (R.tmul ξ (b η))
    rw [he ξ (c ξ) η fun _ => rfl, he ξ (c ξ) (b η) fun _ => rfl]
    exact h (c ξ) η
  exact ⟨⟨G.std, R⟩, e.trans U, fun J hJ x => hfirst _ _ _ (f.comm_white J hJ x) (hw J hJ x),
    fun J hJ y => hsecond _ _ (hb J hJ y),
    fun I hI x => hfirst _ _ _ (f.comm_upper _ _ x) (hu₁ I hI x),
    fun I hI y => hsecond _ _ (hu₂ I hI y),
    fun I hI x => hfirst _ _ _ (f.comm_lower _ _ x) (hl₁ I hI x),
    fun I hI y => hsecond _ _ (hl₂ I hI y)⟩

/-- Horizontal fusion with the second sector replaced by an equivalent one. -/
theorem IsHorizontalFusion.congr_second {H : Sector D₁ E₁} {K K' : Sector D₂ E₂}
    (h : IsHorizontalFusion φ ψ H K L) (hB : B.IsConformal) (hC : C.IsConformal)
    (hD : D₂.IsDefect) (hE : E₂.IsDefect) (W : K'.space ≃ₗᵢ[ℂ] K.space)
    (hu : ∀ x v, W (K'.upper _ BiInterval.isUpper_standard x v) =
      K.upper _ BiInterval.isUpper_standard x (W v))
    (hl : ∀ x v, W (K'.lower _ BiInterval.isLower_standard_reverse x v) =
      K.lower _ BiInterval.isLower_standard_reverse x (W v)) :
    IsHorizontalFusion φ ψ H K' L := by
  obtain ⟨G, U, hw, hb, hu₁, hu₂, hl₁, hl₂⟩ := h
  obtain ⟨f, hf⟩ := exists_hom_of_unitary hB hC hD hE W hu hl
  have hc : ∀ {b : K.space →L[ℂ] K.space} {b' : K'.space →L[ℂ] K'.space},
      f.toCLM ∘L b' = b ∘L f.toCLM → ∀ v, W (b' v) = b (W v) := fun {b b'} h v => by
    rw [hf] at h
    exact DFunLike.congr_fun h v
  obtain ⟨R⟩ := G.std.nonempty_relativeTensorProduct H.firstBimodule K'.secondBimodule
  obtain ⟨e, he⟩ := G.product.exists_unitary_of_middle R (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl) W (fun y v => hc (f.comm_white _ isWhite_gluingWhite _) v)
  have he' : ∀ ξ η, e (R.tmul ξ η) = G.product.tmul ξ (W η) := fun ξ η => he ξ ξ η fun _ => rfl
  have hfirst : ∀ a T, G.ActsOnFirst a
      ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L T ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) →
      Gluing.ActsOnFirst ⟨G.std, R⟩ a
        (((e.trans U).symm.toContinuousLinearEquiv :
            L.space →L[ℂ] (Gluing.mk G.std R).space) ∘L T ∘L
          ((e.trans U).toContinuousLinearEquiv :
            (Gluing.mk G.std R).space →L[ℂ] L.space)) := by
    intro a T h ξ ξ' η hξ
    refine e.injective ((e.apply_symm_apply _).trans ?_)
    show U.symm (T (U (e (R.tmul ξ η)))) = e (R.tmul ξ' η)
    exact ((congrArg (fun u => U.symm (T (U u))) (he' ξ η)).trans (h ξ ξ' _ hξ)).trans
      (he' ξ' η).symm
  have hsecond : ∀ b b' T, f.toCLM ∘L b' = b ∘L f.toCLM → G.ActsOnSecond b
      ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L T ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) →
      Gluing.ActsOnSecond ⟨G.std, R⟩ b'
        (((e.trans U).symm.toContinuousLinearEquiv :
            L.space →L[ℂ] (Gluing.mk G.std R).space) ∘L T ∘L
          ((e.trans U).toContinuousLinearEquiv :
            (Gluing.mk G.std R).space →L[ℂ] L.space)) := by
    intro b b' T hb h ξ η
    refine e.injective ((e.apply_symm_apply _).trans ?_)
    show U.symm (T (U (e (R.tmul ξ η)))) = e (R.tmul ξ (b' η))
    exact ((congrArg (fun u => U.symm (T (U u))) (he' ξ η)).trans (h ξ _)).trans
      (((he' ξ (b' η)).trans (congrArg (G.product.tmul ξ) (hc hb η))).symm)
  exact ⟨⟨G.std, R⟩, e.trans U, fun J hJ x => hfirst _ _ (hw J hJ x),
    fun J hJ y => hsecond _ _ _ (f.comm_black J hJ y) (hb J hJ y),
    fun I hI x => hfirst _ _ (hu₁ I hI x),
    fun I hI y => hsecond _ _ _ (f.comm_upper _ _ y) (hu₂ I hI y),
    fun I hI x => hfirst _ _ (hl₁ I hI x),
    fun I hI y => hsecond _ _ _ (f.comm_lower _ _ y) (hl₂ I hI y)⟩

end Sector

namespace BicolouredNet

variable {F : BicolouredNet A B} {G : BicolouredNet B A} {FG : BicolouredNet A A}
    {GF : BicolouredNet B B}
  {φ : Fusion F G FG} {ψ : Fusion G F GF} {η η' : Sector (identity B) GF}
  {ε ε' : Sector FG (identity A)}

/-- **The second triangle identity only sees the unit and the counit up to equivalence.** -/
theorem SatisfiesTriangle'.of_intertwined (h : SatisfiesTriangle' φ ψ η ε) (hA : A.IsConformal)
    (hB : B.IsConformal) (hFG : FG.IsDefect) (hGF : GF.IsDefect) (U : η'.space ≃ₗᵢ[ℂ] η.space)
    (hU : ∀ x v, U (η'.upper _ BiInterval.isUpper_standard x v) =
      η.upper _ BiInterval.isUpper_standard x (U v))
    (hU' : ∀ x v, U (η'.lower _ BiInterval.isLower_standard_reverse x v) =
      η.lower _ BiInterval.isLower_standard_reverse x (U v))
    (V : ε'.space ≃ₗᵢ[ℂ] ε.space)
    (hV : ∀ x v, V (ε'.upper _ BiInterval.isUpper_standard x v) =
      ε.upper _ BiInterval.isUpper_standard x (V v))
    (hV' : ∀ x v, V (ε'.lower _ BiInterval.isLower_standard_reverse x v) =
      ε.lower _ BiInterval.isLower_standard_reverse x (V v)) :
    SatisfiesTriangle' φ ψ η' ε' := by
  obtain ⟨X, P, Q, Y, a, b, c, d, α, H, U₁, U₂, W, l, r, hass, hH, h₁, h₂, hW⟩ := h
  exact ⟨X, P, Q, Y, a, b, c, d, α, H, U₁, U₂, W, l, r, hass, hH,
    h₁.congr_first hB hB hB.isDefect_identity hGF U hU hU',
    h₂.congr_second hA hA hFG hA.isDefect_identity V hV hV', hW⟩

end BicolouredNet

end ConformalNet
