/-
The associator of horizontal fusion of sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConnesFusion.Associator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalRealisation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MiddleSector
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalExistence
import Canon.Lemmas.VonNeumann.ConnesFusion.MiddleTransport
import Canon.Lemmas.ConformalNet.Dual.DefectIso

/-!
# The associator of horizontal fusion

Three composable sectors are fused along two gluing intervals, whose algebras act on the middle
one from either side. The associator of Connes fusion identifies the two iterated fusions; an
interval around a defect point then acts through the three defects in the same way on both, so
the identification follows the associators of the fused defects.

## Main definitions

* `FieldTheoryResults.ConformalNets.middleBimodule`: the middle sector as a bimodule.

## Main results

* `FieldTheoryResults.ConformalNets.exists_horizontalAssociator`: the unitary, with its values on triples.
* `FieldTheoryResults.ConformalNets.exists_unitary_iterated_fusions`: any two iterated fusions correspond.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

variable {A B C N : Net}

section

variable {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {D₃ E₃ : BicolouredNet C N}
  {D₁₂ E₁₂ : BicolouredNet A C} {D₂₃ E₂₃ : BicolouredNet B N} {P P' Q Q' : BicolouredNet A N}
  {φ : BicolouredNet.Fusion D₁ D₂ D₁₂} {a : BicolouredNet.Fusion D₁₂ D₃ P}
  {ψ : BicolouredNet.Fusion D₂ D₃ D₂₃} {b : BicolouredNet.Fusion D₁ D₂₃ Q}
  {φ' : BicolouredNet.Fusion E₁ E₂ E₁₂} {a' : BicolouredNet.Fusion E₁₂ E₃ P'}
  {ψ' : BicolouredNet.Fusion E₂ E₃ E₂₃} {b' : BicolouredNet.Fusion E₁ E₂₃ Q'}
  {α : DefectIso P Q} {α' : DefectIso P' Q'}
  {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector D₃ E₃} {M₁ : Sector D₁₂ E₁₂}
  {M₂ : Sector D₂₃ E₂₃} {X : Sector P P'} {Y : Sector Q Q'}

/-- An operator that intertwines two normal representations of an iterated fusion on the images
of its three defects intertwines them. -/
theorem comp_eq_of_iterated (φ : BicolouredNet.Fusion D₁ D₂ D₁₂)
    (a : BicolouredNet.Fusion D₁₂ D₃ P) (I : BiInterval) {V V' : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [CompleteSpace V'] {π : (P.alg I).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)}
    {π' : (P.alg I).Elements →⋆ₐ[ℂ] (V' →L[ℂ] V')} (hπ : IsNormalMap fun x => π x)
    (hπ' : IsNormalMap fun x => π' x) (T : V →L[ℂ] V')
    (h₁ : ∀ x, T ∘L π (a.left I (φ.left I.leftPart x)) =
      π' (a.left I (φ.left I.leftPart x)) ∘L T)
    (h₂ : ∀ x, T ∘L π (a.left I (φ.right I.leftPart x)) =
      π' (a.left I (φ.right I.leftPart x)) ∘L T)
    (h₃ : ∀ x, T ∘L π (a.right I x) = π' (a.right I x) ∘L T) (z : (P.alg I).Elements) :
    T ∘L π z = π' z ∘L T :=
  Sector.comp_eq_of_generated (f₁ := a.left I)
    (f₂ := a.right I) hπ hπ'
    (fun z => map_star (a.left I).toStarAlgHom z) (fun z => map_star (a.right I).toStarAlgHom z)
    (a.generate I) T
    (fun y => Sector.comp_eq_of_generated
      (f₁ := φ.left I.leftPart)
      (f₂ := φ.right I.leftPart)
      (π := π.comp (a.left I).toStarAlgHom) (π' := π'.comp (a.left I).toStarAlgHom)
      (isNormalMap_comp (φ := fun x => (a.left I).toStarAlgHom x) (a.left I).isNormal hπ)
      (isNormalMap_comp (φ := fun x => (a.left I).toStarAlgHom x) (a.left I).isNormal hπ')
      (fun x => map_star (φ.left I.leftPart).toStarAlgHom x)
      (fun x => map_star (φ.right I.leftPart).toStarAlgHom x)
      (φ.generate I.leftPart) T h₁ h₂ y)
    h₃ z

/-- **The associator of horizontal fusion.** Realisations of the two iterated fusions are joined
by the unitary that sends `(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (η ⊠ ζ)`, and it carries the intervals around
either defect point by the associators of the fused defects. -/
theorem exists_horizontalAssociator (hB : B.IsConformal) (hC : C.IsConformal)
    (hα : BicolouredNet.IsAssociator φ a ψ b α) (hα' : BicolouredNet.IsAssociator φ' a' ψ' b' α')
    (G₁ : Sector.Gluing H K) (G₂ : Sector.Gluing K L)
    (R₃ : RelativeTensorProduct G₂.std M₁.firstBimodule L.secondBimodule)
    (R₄ : RelativeTensorProduct G₁.std H.firstBimodule M₂.secondBimodule)
    {U₁ : G₁.space ≃ₗᵢ[ℂ] M₁.space} (hU₁ : IsRealisedBy φ φ' G₁ M₁ U₁)
    {U₂ : G₂.space ≃ₗᵢ[ℂ] M₂.space} (hU₂ : IsRealisedBy ψ ψ' G₂ M₂ U₂)
    {U₃ : R₃.toBimodule.space ≃ₗᵢ[ℂ] X.space}
    (hU₃ : IsRealisedBy a a' ⟨G₂.std, R₃⟩ X U₃)
    {U₄ : R₄.toBimodule.space ≃ₗᵢ[ℂ] Y.space}
    (hU₄ : IsRealisedBy b b' ⟨G₁.std, R₄⟩ Y U₄) :
    ∃ W : X.space ≃ₗᵢ[ℂ] Y.space,
      (∀ x v, W (X.upper _ isUpper_standard x v) =
        Y.upper _ isUpper_standard (α.hom _ x) (W v)) ∧
      (∀ x v, W (X.lower _ isLower_standard_reverse x v) =
        Y.lower _ isLower_standard_reverse (α'.hom _ x) (W v)) ∧
      ∀ (ξ : G₁.std.boundedVectors H.firstBimodule) (η : G₂.std.boundedVectors K.firstBimodule)
        (θ : G₂.std.boundedVectors M₁.firstBimodule) (ζ : L.space),
        (∀ v, θ.1 v = U₁ (G₁.product.tmul ξ (η.1 v))) →
          W (U₃ (R₃.tmul θ ζ)) = U₄ (R₄.tmul ξ (U₂ (G₂.product.tmul η ζ))) := by
  obtain ⟨R₁⟩ := G₁.std.nonempty_relativeTensorProduct H.firstBimodule (middleBimodule K)
  obtain ⟨e₁, he₁⟩ := G₁.product.exists_unitary_of_middle R₁ (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl) (LinearIsometryEquiv.refl ℂ K.space) (fun _ _ => rfl)
  obtain ⟨R₂⟩ := G₂.std.nonempty_relativeTensorProduct (middleBimodule K) L.secondBimodule
  obtain ⟨e₂, he₂⟩ := G₂.product.exists_unitary_of_middle R₂ (LinearIsometryEquiv.refl ℂ K.space)
    (fun _ _ => rfl) (LinearIsometryEquiv.refl ℂ L.space) (fun _ _ => rfl)
  let W₁ : R₁.toBimodule.space ≃ₗᵢ[ℂ] M₁.space := e₁.trans U₁
  let W₂ : R₂.toBimodule.space ≃ₗᵢ[ℂ] M₂.space := e₂.trans U₂
  -- the gluing intervals act through the middle sector
  have hW₁ : ∀ n, (W₁.toContinuousLinearEquiv : R₁.toBimodule.space →L[ℂ] M₁.space) ∘L
      (R₁.toBimodule.right n).unop = (M₁.firstBimodule.right n).unop ∘L
        (W₁.toContinuousLinearEquiv : R₁.toBimodule.space →L[ℂ] M₁.space) := fun n => by
    refine R₁.ext_tmul fun ξ η => ?_
    show U₁ (e₁ ((R₁.toBimodule.right n).unop (R₁.tmul ξ η))) =
      M₁.black _ isBlack_gluingBlack (C.map toGluingBlack n) (U₁ (e₁ (R₁.tmul ξ η)))
    rw [R₁.tmul_right, he₁ ξ ξ _ fun _ => rfl, he₁ ξ ξ η fun _ => rfl]
    have h := congrArg U₁ (hU₁.black hC gluingBlack isBlack_gluingBlack (C.map toGluingBlack n) ξ η)
    exact h.symm.trans (U₁.apply_symm_apply _)
  have hW₂ : ∀ n v, W₂ (R₂.toBimodule.left n v) = M₂.secondBimodule.left n (W₂ v) := fun n => by
    refine DFunLike.congr_fun (f := (W₂.toContinuousLinearEquiv :
      R₂.toBimodule.space →L[ℂ] M₂.space) ∘L R₂.toBimodule.left n) (g := M₂.secondBimodule.left n ∘L
        (W₂.toContinuousLinearEquiv : R₂.toBimodule.space →L[ℂ] M₂.space)) ?_
    refine R₂.ext_tmul fun η ζ => ?_
    let η' : G₂.std.boundedVectors (middleBimodule K) :=
      G₂.std.boundedVectorsComp (X := middleBimodule K) (X' := middleBimodule K)
        ((middleBimodule K).left n) (fun y => (middleBimodule K).left_right_comm n y) η
    show U₂ (e₂ (R₂.toBimodule.left n (R₂.tmul η ζ))) =
      M₂.white _ isWhite_gluingWhite (B.map toGluingWhite n) (U₂ (e₂ (R₂.tmul η ζ)))
    rw [R₂.left_tmul n η η' ζ rfl, he₂ η' η' ζ fun _ => rfl, he₂ η η ζ fun _ => rfl]
    have h := congrArg U₂ (hU₂.white hB gluingWhite isWhite_gluingWhite (B.map toGluingWhite n)
      η η' ζ rfl)
    exact h.symm.trans (U₂.apply_symm_apply _)
  obtain ⟨R₁₂⟩ := G₂.std.nonempty_relativeTensorProduct R₁.toBimodule L.secondBimodule
  obtain ⟨e₃, he₃⟩ := R₃.exists_unitary_of_middle R₁₂ W₁
    (fun n v => DFunLike.congr_fun (hW₁ n) v) (LinearIsometryEquiv.refl ℂ L.space)
    (fun _ _ => rfl)
  obtain ⟨R₂₃⟩ := G₁.std.nonempty_relativeTensorProduct H.firstBimodule R₂.toBimodule
  obtain ⟨e₄, he₄⟩ := R₄.exists_unitary_of_middle R₂₃ (LinearIsometryEquiv.refl ℂ H.space)
    (fun _ _ => rfl) W₂ hW₂
  obtain ⟨i, hi, hif, -⟩ := ConnesFusion.exists_unique_associator R₁₂ R₂ R₂₃
  obtain ⟨u, hu⟩ := exists_unitary_of_iso i hi
  let W : X.space ≃ₗᵢ[ℂ] Y.space := U₃.symm.trans (e₃.symm.trans (u.trans (e₄.trans U₄)))
  -- the values on triples
  have hpair : ∀ (ξ : G₁.std.boundedVectors H.firstBimodule)
      (η : G₂.std.boundedVectors K.firstBimodule) v,
      W₁ ((ConnesFusion.pairVector R₁ ξ (η : G₂.std.boundedVectors (middleBimodule K))).1 v) =
        U₁ (G₁.product.tmul ξ (η.1 v)) :=
    fun ξ η v => congrArg U₁ (he₁ ξ ξ (η.1 v) fun _ => rfl)
  have htriple : ∀ (ξ : G₁.std.boundedVectors H.firstBimodule)
      (η : G₂.std.boundedVectors K.firstBimodule)
      (θ : G₂.std.boundedVectors M₁.firstBimodule) (ζ : L.space),
      (∀ v, θ.1 v = U₁ (G₁.product.tmul ξ (η.1 v))) →
        W (U₃ (R₃.tmul θ ζ)) = U₄ (R₄.tmul ξ (U₂ (G₂.product.tmul η ζ))) := by
    intro ξ η θ ζ hθ
    show U₄ (e₄ (u (e₃.symm (U₃.symm (U₃ (R₃.tmul θ ζ)))))) = _
    have h₃ : e₃ (R₁₂.tmul (ConnesFusion.pairVector R₁ ξ
        (η : G₂.std.boundedVectors (middleBimodule K))) ζ) = R₃.tmul θ ζ :=
      he₃ _ θ ζ fun v => (hθ v).trans (hpair ξ η v).symm
    rw [U₃.symm_apply_apply, ← h₃, e₃.symm_apply_apply, hu]
    refine (congrArg (fun z => U₄ (e₄ z))
      (hif ξ (η : G₂.std.boundedVectors (middleBimodule K)) ζ)).trans ?_
    refine (congrArg U₄ (he₄ ξ ξ _ fun _ => rfl)).trans ?_
    exact congrArg (fun z => U₄ (R₄.tmul ξ (U₂ z))) (he₂ η η ζ fun _ => rfl)
  let Wc : X.space →L[ℂ] Y.space := W.toContinuousLinearEquiv
  -- triples are total
  have hext : ∀ (S : X.space →L[ℂ] X.space) (S' : Y.space →L[ℂ] Y.space),
      (∀ (ξ : G₁.std.boundedVectors H.firstBimodule) (η : G₂.std.boundedVectors K.firstBimodule)
        (θ : G₂.std.boundedVectors M₁.firstBimodule) (ζ : L.space),
        (∀ v, θ.1 v = U₁ (G₁.product.tmul ξ (η.1 v))) →
          W (S (U₃ (R₃.tmul θ ζ))) = S' (W (U₃ (R₃.tmul θ ζ)))) →
      Wc ∘L S = S' ∘L Wc := by
    intro S S' h
    let V : R₁₂.toBimodule.space ≃ₗᵢ[ℂ] X.space := e₃.trans U₃
    let Vc : R₁₂.toBimodule.space →L[ℂ] X.space := V.toContinuousLinearEquiv
    have hV : (Wc ∘L S) ∘L Vc = (S' ∘L Wc) ∘L Vc := by
      refine ConnesFusion.ext_triple R₁₂ fun ξ η ζ => ?_
      let θ : G₂.std.boundedVectors M₁.firstBimodule :=
        G₂.std.boundedVectorsComp (X := R₁.toBimodule) (X' := M₁.firstBimodule)
          (W₁.toContinuousLinearEquiv : R₁.toBimodule.space →L[ℂ] M₁.space) hW₁
          (ConnesFusion.pairVector R₁ ξ η)
      have hθ : ∀ v, θ.1 v = U₁ (G₁.product.tmul ξ (η.1 v)) := fun v => hpair ξ η v
      show W (S (U₃ (e₃ (R₁₂.tmul _ ζ)))) = S' (W (U₃ (e₃ (R₁₂.tmul _ ζ))))
      rw [he₃ _ θ ζ fun v => rfl]
      exact h ξ η θ ζ hθ
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := V.surjective v
    exact DFunLike.congr_fun hV w
  -- the three kinds of operators
  have first : ∀ (c : H.space →L[ℂ] H.space) (c₁ : M₁.space →L[ℂ] M₁.space)
      (S : X.space →L[ℂ] X.space) (S' : Y.space →L[ℂ] Y.space),
      (∀ y, c ∘L (H.firstBimodule.right y).unop = (H.firstBimodule.right y).unop ∘L c) →
      (∀ y, c₁ ∘L (M₁.firstBimodule.right y).unop = (M₁.firstBimodule.right y).unop ∘L c₁) →
      G₁.ActsOnFirst c (U₁.symm.conjStarAlgEquiv c₁) →
      (⟨G₂.std, R₃⟩ : Sector.Gluing M₁ L).ActsOnFirst c₁ (U₃.symm.conjStarAlgEquiv S) →
      (⟨G₁.std, R₄⟩ : Sector.Gluing H M₂).ActsOnFirst c (U₄.symm.conjStarAlgEquiv S') →
        Wc ∘L S = S' ∘L Wc := by
    intro c c₁ S S' hc hc₁ h₁ hS hS'
    refine hext S S' fun ξ η θ ζ hθ => ?_
    let ξ' : G₁.std.boundedVectors H.firstBimodule := ⟨_, comp_mem_boundedVectors G₁ hc ξ⟩
    let θ' : G₂.std.boundedVectors M₁.firstBimodule :=
      ⟨_, comp_mem_boundedVectors ⟨G₂.std, R₃⟩ hc₁ θ⟩
    have hθ' : ∀ v, θ'.1 v = U₁ (G₁.product.tmul ξ' (η.1 v)) := fun v =>
      (congrArg c₁ (hθ v)).trans ((U₁.apply_symm_apply _).symm.trans
        (congrArg U₁ (h₁ ξ ξ' (η.1 v) rfl)))
    have h₃ : S (U₃ (R₃.tmul θ ζ)) = U₃ (R₃.tmul θ' ζ) :=
      (U₃.apply_symm_apply _).symm.trans (congrArg U₃ (hS θ θ' ζ rfl))
    rw [h₃, htriple ξ' η θ' ζ hθ', htriple ξ η θ ζ hθ]
    exact ((congrArg U₄ (hS' ξ ξ' _ rfl)).symm.trans (U₄.apply_symm_apply _))
  have middle : ∀ (c : K.space →L[ℂ] K.space) (c₁ : M₁.space →L[ℂ] M₁.space)
      (c₂ : M₂.space →L[ℂ] M₂.space) (S : X.space →L[ℂ] X.space) (S' : Y.space →L[ℂ] Y.space),
      (∀ y, c ∘L (K.firstBimodule.right y).unop = (K.firstBimodule.right y).unop ∘L c) →
      (∀ y, c₁ ∘L (M₁.firstBimodule.right y).unop = (M₁.firstBimodule.right y).unop ∘L c₁) →
      G₁.ActsOnSecond c (U₁.symm.conjStarAlgEquiv c₁) →
      G₂.ActsOnFirst c (U₂.symm.conjStarAlgEquiv c₂) →
      (⟨G₂.std, R₃⟩ : Sector.Gluing M₁ L).ActsOnFirst c₁ (U₃.symm.conjStarAlgEquiv S) →
      (⟨G₁.std, R₄⟩ : Sector.Gluing H M₂).ActsOnSecond c₂ (U₄.symm.conjStarAlgEquiv S') →
        Wc ∘L S = S' ∘L Wc := by
    intro c c₁ c₂ S S' hc hc₁ h₁ h₂ hS hS'
    refine hext S S' fun ξ η θ ζ hθ => ?_
    let η' : G₂.std.boundedVectors K.firstBimodule := ⟨_, comp_mem_boundedVectors G₂ hc η⟩
    let θ' : G₂.std.boundedVectors M₁.firstBimodule :=
      ⟨_, comp_mem_boundedVectors ⟨G₂.std, R₃⟩ hc₁ θ⟩
    have hθ' : ∀ v, θ'.1 v = U₁ (G₁.product.tmul ξ (η'.1 v)) := fun v =>
      (congrArg c₁ (hθ v)).trans ((U₁.apply_symm_apply _).symm.trans
        (congrArg U₁ (h₁ ξ (η.1 v))))
    have h₃ : S (U₃ (R₃.tmul θ ζ)) = U₃ (R₃.tmul θ' ζ) :=
      (U₃.apply_symm_apply _).symm.trans (congrArg U₃ (hS θ θ' ζ rfl))
    have h₂' : c₂ (U₂ (G₂.product.tmul η ζ)) = U₂ (G₂.product.tmul η' ζ) :=
      (U₂.apply_symm_apply _).symm.trans (congrArg U₂ (h₂ η η' ζ rfl))
    rw [h₃, htriple ξ η' θ' ζ hθ', htriple ξ η θ ζ hθ, ← h₂']
    exact ((congrArg U₄ (hS' ξ _)).symm.trans (U₄.apply_symm_apply _))
  have third : ∀ (c : L.space →L[ℂ] L.space) (c₂ : M₂.space →L[ℂ] M₂.space)
      (S : X.space →L[ℂ] X.space) (S' : Y.space →L[ℂ] Y.space),
      G₂.ActsOnSecond c (U₂.symm.conjStarAlgEquiv c₂) →
      (⟨G₂.std, R₃⟩ : Sector.Gluing M₁ L).ActsOnSecond c (U₃.symm.conjStarAlgEquiv S) →
      (⟨G₁.std, R₄⟩ : Sector.Gluing H M₂).ActsOnSecond c₂ (U₄.symm.conjStarAlgEquiv S') →
        Wc ∘L S = S' ∘L Wc := by
    intro c c₂ S S' h₂ hS hS'
    refine hext S S' fun ξ η θ ζ hθ => ?_
    have h₃ : S (U₃ (R₃.tmul θ ζ)) = U₃ (R₃.tmul θ (c ζ)) :=
      (U₃.apply_symm_apply _).symm.trans (congrArg U₃ (hS θ ζ))
    have h₂' : c₂ (U₂ (G₂.product.tmul η ζ)) = U₂ (G₂.product.tmul η (c ζ)) :=
      (U₂.apply_symm_apply _).symm.trans (congrArg U₂ (h₂ η ζ))
    rw [h₃, htriple ξ η θ (c ζ) hθ, htriple ξ η θ ζ hθ, ← h₂']
    exact ((congrArg U₄ (hS' ξ _)).symm.trans (U₄.apply_symm_apply _))
  -- the upper and the lower half
  have hup : ∀ x, Wc ∘L X.upper _ isUpper_standard x =
      Y.upper _ isUpper_standard (α.hom _ x) ∘L Wc := by
    have hle : (standard.leftPart).hi ≤ 1 := show (1 / 3 : ℝ) ≤ 1 by norm_num
    have hge : -1 ≤ (standard.rightPart).lo := show (-1 : ℝ) ≤ -(1 / 3) by norm_num
    intro x
    refine comp_eq_of_iterated φ a standard
      (π' := (Y.upper _ isUpper_standard).comp (α.hom standard).toStarAlgHom) (X.upper_normal _ _)
      (isNormalMap_comp (φ := fun x => (α.hom standard).toStarAlgHom x) (α.hom standard).isNormal
        (Y.upper_normal _ _)) Wc (fun y => ?_) (fun y => ?_) (fun z => ?_) x
    · refine (first _ _ _ (Y.upper _ isUpper_standard (b.left standard y))
          (upper_leftPart_comp_right H isUpper_standard y)
          (upper_leftPart_comp_right M₁ isUpper_standard (φ.left standard.leftPart y))
          (hU₁.upper_left BiInterval.isUpper_leftPart le_rfl hle y) (hU₃.1 _) (hU₄.1 y)).trans ?_
      exact congrArg (fun t => Y.upper _ isUpper_standard t ∘L Wc) ((hα standard).1 y).symm
    · refine (middle _ _ _ _ (Y.upper _ isUpper_standard
            (b.right standard (ψ.left standard.rightPart y)))
          (upper_leftPart_comp_right K BiInterval.isUpper_rightPart y)
          (upper_leftPart_comp_right M₁ isUpper_standard (φ.right standard.leftPart y))
          (hU₁.upper_right BiInterval.isUpper_leftPart le_rfl hle y)
          (hU₂.upper_left BiInterval.isUpper_rightPart hge le_rfl y) (hU₃.1 _) (hU₄.2.1 _)).trans ?_
      exact congrArg (fun t => Y.upper _ isUpper_standard t ∘L Wc) ((hα standard).2.1 y).symm
    · refine (third _ _ _ (Y.upper _ isUpper_standard
          (b.right standard (ψ.right standard.rightPart z)))
        (hU₂.upper_right BiInterval.isUpper_rightPart hge le_rfl z) (hU₃.2.1 z)
        (hU₄.2.1 _)).trans ?_
      exact congrArg (fun t => Y.upper _ isUpper_standard t ∘L Wc) ((hα standard).2.2 z).symm
  have hlow : ∀ x, Wc ∘L X.lower _ isLower_standard_reverse x =
      Y.lower _ isLower_standard_reverse (α'.hom _ x) ∘L Wc := by
    have hle : (standard.reverse.leftPart).hi ≤ 1 := show (1 / 3 : ℝ) ≤ 1 by norm_num
    have hge : -1 ≤ (standard.reverse.rightPart).lo := show (-1 : ℝ) ≤ -(1 / 3) by norm_num
    intro x
    refine comp_eq_of_iterated φ' a' standard.reverse
      (π' := (Y.lower _ isLower_standard_reverse).comp (α'.hom standard.reverse).toStarAlgHom)
      (X.lower_normal _ _)
      (isNormalMap_comp (φ := fun x => (α'.hom standard.reverse).toStarAlgHom x)
        (α'.hom standard.reverse).isNormal (Y.lower_normal _ _))
      Wc (fun y => ?_) (fun y => ?_) (fun z => ?_) x
    · refine (first _ _ _ (Y.lower _ isLower_standard_reverse (b'.left standard.reverse y))
          (lower_leftPart_comp_right H y)
          (lower_leftPart_comp_right M₁ (φ'.left standard.reverse.leftPart y))
          (hU₁.lower_left isLower_leftPart le_rfl hle y) (hU₃.2.2.1 _) (hU₄.2.2.1 y)).trans ?_
      exact congrArg (fun t => Y.lower _ isLower_standard_reverse t ∘L Wc)
        ((hα' standard.reverse).1 y).symm
    · refine (middle _ _ _ _ (Y.lower _ isLower_standard_reverse
            (b'.right standard.reverse (ψ'.left standard.reverse.rightPart y))) (fun n => ?_)
          (lower_leftPart_comp_right M₁ (φ'.right standard.reverse.leftPart y))
          (hU₁.lower_right isLower_leftPart le_rfl hle y)
          (hU₂.lower_left isLower_rightPart hge le_rfl y) (hU₃.2.2.1 _) (hU₄.2.2.2 _)).trans ?_
      · exact (K.black_lower_comm isBlack_gluingBlack (IsLower.rightPart isLower_leftPart)
            (show (1 / 3 : ℝ) ≤ 2 - 5 / 3 by norm_num) _ y).symm
      exact congrArg (fun t => Y.lower _ isLower_standard_reverse t ∘L Wc)
        ((hα' standard.reverse).2.1 y).symm
    · refine (third _ _ _ (Y.lower _ isLower_standard_reverse
          (b'.right standard.reverse (ψ'.right standard.reverse.rightPart z)))
        (hU₂.lower_right isLower_rightPart hge le_rfl z) (hU₃.2.2.2 z) (hU₄.2.2.2 _)).trans ?_
      exact congrArg (fun t => Y.lower _ isLower_standard_reverse t ∘L Wc)
        ((hα' standard.reverse).2.2 z).symm
  exact ⟨W, fun x v => DFunLike.congr_fun (hup x) v, fun x v => DFunLike.congr_fun (hlow x) v,
    htriple⟩

/-- **Any two iterated horizontal fusions of three sectors correspond** along the associators of
the fused defects. -/
theorem exists_unitary_iterated_fusions (hB : B.IsConformal) (hC : C.IsConformal)
    (hα : BicolouredNet.IsAssociator φ a ψ b α) (hα' : BicolouredNet.IsAssociator φ' a' ψ' b' α')
    (hM₁ : Sector.IsHorizontalFusion φ φ' H K M₁) (hX : Sector.IsHorizontalFusion a a' M₁ L X)
    (hM₂ : Sector.IsHorizontalFusion ψ ψ' K L M₂) (hY : Sector.IsHorizontalFusion b b' H M₂ Y) :
    ∃ W : X.space ≃ₗᵢ[ℂ] Y.space,
      (∀ x v, W (X.upper _ isUpper_standard x v) =
        Y.upper _ isUpper_standard (α.hom _ x) (W v)) ∧
      ∀ x v, W (X.lower _ isLower_standard_reverse x v) =
        Y.lower _ isLower_standard_reverse (α'.hom _ x) (W v) := by
  obtain ⟨G₁, U₁, hU₁⟩ := hM₁.hasFusedHalves
  obtain ⟨G₂, U₂, hU₂⟩ := hM₂.hasFusedHalves
  obtain ⟨R₃⟩ := G₂.std.nonempty_relativeTensorProduct M₁.firstBimodule L.secondBimodule
  obtain ⟨R₄⟩ := G₁.std.nonempty_relativeTensorProduct H.firstBimodule M₂.secondBimodule
  obtain ⟨U₃, hU₃⟩ := exists_isRealisedBy hX ⟨G₂.std, R₃⟩
  obtain ⟨U₄, hU₄⟩ := exists_isRealisedBy hY ⟨G₁.std, R₄⟩
  obtain ⟨W, hW, hW', -⟩ :=
    exists_horizontalAssociator hB hC hα hα' G₁ G₂ R₃ R₄ hU₁ hU₂ hU₃ hU₄
  exact ⟨W, hW, hW'⟩

end

end FieldTheoryResults.ConformalNets
