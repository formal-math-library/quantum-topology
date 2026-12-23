/-
Horizontal fusions and identity sectors through the laws of their actions.
-/
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.ConformalNet.ElementAlgebra
import Canon.Lemmas.VonNeumann.ElementFunctions

/-!
# Laws of horizontal fusions and of identity sectors

A horizontal fusion of two sectors is a gluing of their spaces on which the algebras of the
intervals act, each through the first or the second space; an identity sector is a vacuum sector
carried to another space, with three actions. Here each of these conditions is one statement, so
that a proof takes them apart and puts them together at no cost.

## Main definitions and results

* `ConformalNet.Sector.Gluing.IsFirstAction`, `ConformalNet.Sector.Gluing.IsSecondAction`: an
  algebra acts on a gluing through one of the two spaces.
* `ConformalNet.CarriesAction`: a unitary carries one action to another.
* `ConformalNet.BicolouredNet.Fusion.left_map`, `ConformalNet.BicolouredNet.Fusion.right_map`: the
  maps of the two fused defects are natural.
* `ConformalNet.Sector.isHorizontalFusion_iff`, `ConformalNet.Sector.isLeftIdentity_iff`,
  `ConformalNet.Sector.isRightIdentity_iff`: the definitions in these terms.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance 2000] homFunCoe normalFunCoe
attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instElementsSemiring instElementsAlgebra

variable {M N P : VonNeumannAlgCat.{0}} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The unitary `U` carries the action `π`, read through `f`, to the action `ρ`, read through
`g`. -/
def CarriesAction (U : V ≃ₗᵢ[ℂ] W) (π : M.Elements →⋆ₐ[ℂ] (V →L[ℂ] V)) (f : P.Elements → M.Elements)
    (ρ : N.Elements →⋆ₐ[ℂ] (W →L[ℂ] W)) (g : P.Elements → N.Elements) : Prop :=
  ∀ x v, U (π (f x) v) = ρ (g x) (U v)

namespace BicolouredNet.Fusion

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
  (φ : Fusion D E F) {I J : BiInterval} (f : BiInterval.Emb I J)

/-- The map of the first defect is natural. -/
theorem left_map (f' : BiInterval.Emb I.leftPart J.leftPart)
    (h : BiInterval.IsLeftContinuation f f') (x : (D.alg I.leftPart).Elements) :
    φ.left J (D.map f' x) = F.map f (φ.left I x) :=
  φ.left_natural f f' h x

/-- The map of the second defect is natural. -/
theorem right_map (f' : BiInterval.Emb I.rightPart J.rightPart)
    (h : BiInterval.IsRightContinuation f f') (x : (E.alg I.rightPart).Elements) :
    φ.right J (E.map f' x) = F.map f (φ.right I x) :=
  φ.right_natural f f' h x

end BicolouredNet.Fusion

namespace Sector

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
  {F₁ F₂ : BicolouredNet A C} {H : Sector D₁ E₁} {K : Sector D₂ E₂}

/-- On the gluing, read as the space `V`, the algebra `M` acts through its action on the first
sector. -/
def Gluing.IsFirstAction (G : Gluing H K) (U : G.space ≃ₗᵢ[ℂ] V)
    (ρ : M.Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space)) (π : N.Elements →⋆ₐ[ℂ] (V →L[ℂ] V))
    (φ : NormalStarAlgHom M.alg N.alg) : Prop :=
  ∀ x, G.ActsOnFirst (ρ x) ((U.symm.toContinuousLinearEquiv : V →L[ℂ] G.space) ∘L
    π (φ x) ∘L (U.toContinuousLinearEquiv : G.space →L[ℂ] V))

/-- On the gluing, read as the space `V`, the algebra `M` acts through its action on the second
sector. -/
def Gluing.IsSecondAction (G : Gluing H K) (U : G.space ≃ₗᵢ[ℂ] V)
    (ρ : M.Elements →⋆ₐ[ℂ] (K.space →L[ℂ] K.space)) (π : N.Elements →⋆ₐ[ℂ] (V →L[ℂ] V))
    (φ : NormalStarAlgHom M.alg N.alg) : Prop :=
  ∀ x, G.ActsOnSecond (ρ x) ((U.symm.toContinuousLinearEquiv : V →L[ℂ] G.space) ∘L
    π (φ x) ∘L (U.toContinuousLinearEquiv : G.space →L[ℂ] V))

open BiInterval

/-- A horizontal fusion is a gluing with the actions of the white, the black, the upper and the
lower intervals. -/
theorem isHorizontalFusion_iff {φ : BicolouredNet.Fusion D₁ D₂ F₁}
    {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {L : Sector F₁ F₂} :
    IsHorizontalFusion φ ψ H K L ↔ ∃ (G : Gluing H K) (U : G.space ≃ₗᵢ[ℂ] L.space),
      (∀ J hJ x, G.ActsOnFirst (H.white J hJ x) (U.symm.conjStarAlgEquiv (L.white J hJ x))) ∧
      (∀ J hJ y, G.ActsOnSecond (K.black J hJ y) (U.symm.conjStarAlgEquiv (L.black J hJ y))) ∧
      (∀ (I : BiInterval) (hI : I.IsUpper),
        G.IsFirstAction U (H.upper _ hI.leftPart) (L.upper I hI) (φ.left I)) ∧
      (∀ (I : BiInterval) (hI : I.IsUpper),
        G.IsSecondAction U (K.upper _ hI.rightPart) (L.upper I hI) (φ.right I)) ∧
      (∀ (I : BiInterval) (hI : I.IsLower),
        G.IsFirstAction U (H.lower _ hI.leftPart) (L.lower I hI) (ψ.left I)) ∧
      ∀ (I : BiInterval) (hI : I.IsLower),
        G.IsSecondAction U (K.lower _ hI.rightPart) (L.lower I hI) (ψ.right I) :=
  Iff.rfl

variable {D F : BicolouredNet A B} {L : Sector F D}

/-- A left identity sector is a vacuum sector with three actions. -/
theorem isLeftIdentity_iff {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F} :
    L.IsLeftIdentity φ ↔ ∃ Φ : ℝ → ℝ, IsLeftCollapse Φ ∧
      ∃ (H : Sector D D) (U : H.space ≃ₗᵢ[ℂ] L.space)
        (l : WhiteEmb standard.leftPart.oriented standard) (r : Emb standard.rightPart standard),
        H.IsVacuum ∧ (∀ u, (l.toFun u : ℝ) = Φ ((u : ℝ) - 1 / 3)) ∧
          (∀ u, (r.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3)) ∧
          CarriesAction U (H.upper _ isUpper_standard) (D.white l) (L.upper _ isUpper_standard)
            (fun x => φ.left _ x) ∧
          CarriesAction U (H.upper _ isUpper_standard) (D.map r) (L.upper _ isUpper_standard)
            (fun x => φ.right _ x) ∧
          CarriesAction U (H.lower _ isLower_standard_reverse) id
            (L.lower _ isLower_standard_reverse) id :=
  Iff.rfl

/-- A right identity sector is a vacuum sector with three actions. -/
theorem isRightIdentity_iff {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F} :
    L.IsRightIdentity φ ↔ ∃ Φ : ℝ → ℝ, IsRightCollapse Φ ∧
      ∃ (H : Sector D D) (U : H.space ≃ₗᵢ[ℂ] L.space) (l : Emb standard.leftPart standard)
        (r : BlackEmb standard.rightPart.oriented standard),
        H.IsVacuum ∧ (∀ u, (l.toFun u : ℝ) = Φ ((u : ℝ) - 1 / 3)) ∧
          (∀ u, (r.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3)) ∧
          CarriesAction U (H.upper _ isUpper_standard) (D.map l) (L.upper _ isUpper_standard)
            (fun x => φ.left _ x) ∧
          CarriesAction U (H.upper _ isUpper_standard) (D.black r) (L.upper _ isUpper_standard)
            (fun x => φ.right _ x) ∧
          CarriesAction U (H.lower _ isLower_standard_reverse) id
            (L.lower _ isLower_standard_reverse) id :=
  Iff.rfl

end Sector

end ConformalNet
