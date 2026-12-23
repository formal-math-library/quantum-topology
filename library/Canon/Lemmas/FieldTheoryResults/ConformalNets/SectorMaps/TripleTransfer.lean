/-
Transfers of iterated horizontal fusions.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusionTransfer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TripleAssociator

/-!
# Transfers of iterated fusions

A transfer of a fusion respects the outer gluing intervals, so it can be fused again with a third
unitary. The transfers of the two bracketings of three unitaries commute with the associators.

## Main results

* `FieldTheoryResults.ConformalNets.IsFusionTransfer.comp_gluingBlack`,
  `FieldTheoryResults.ConformalNets.IsFusionTransfer.comp_gluingWhite`: the outer gluing intervals.
* `FieldTheoryResults.ConformalNets.IsTripleAssociator.transfer`: transfers commute with the associators.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section

variable {A B C : Net} {D₁ E₁ D₁' E₁' : BicolouredNet A B}
  {D₂ E₂ D₂' E₂' : BicolouredNet B C} {F₁ F₂ F₁' F₂' : BicolouredNet A C}
  {S : StandardForm (B.alg gluingInterval).alg} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
  {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {φ' : BicolouredNet.Fusion D₁' D₂' F₁'}
  {ψ' : BicolouredNet.Fusion E₁' E₂' F₂'} {H : Sector D₁ E₁} {K : Sector D₂ E₂}
  {L : Sector F₁ F₂} {H' : Sector D₁' E₁'} {K' : Sector D₂' E₂'} {L' : Sector F₁' F₂'}
  {c : HorizontalFusion S φ ψ H K L} {p : HorizontalFusion S φ' ψ' H' K' L'}
  {a : H'.space ≃ₗᵢ[ℂ] H.space} {b : K'.space ≃ₗᵢ[ℂ] K.space} {T : L.space ≃ₗᵢ[ℂ] L'.space}

/-- **A transfer respects the black gluing interval.** -/
theorem IsFusionTransfer.comp_gluingBlack (hT : IsFusionTransfer c p a b T)
    (ha : ∀ n v, a ((H'.firstBimodule.right n).unop v) = (H.firstBimodule.right n).unop (a v))
    (hC : C.IsConformal)
    (hb : ∀ n v, b ((K'.firstBimodule.right n).unop v) = (K.firstBimodule.right n).unop (b v))
    (n : (C.alg gluingInterval).Elements) (v : L'.space) :
    T.symm ((L'.firstBimodule.right n).unop v) = (L.firstBimodule.right n).unop (T.symm v) := by
  have hc : IsRealisedBy φ ψ ⟨S, c.product⟩ L c.iso := c.isHorizontalFusionUnitary.halves
  have hp : IsRealisedBy φ' ψ' ⟨S, p.product⟩ L' p.iso := p.isHorizontalFusionUnitary.halves
  have h := hT.comp_second ha (hb n)
    (hc.black hC gluingBlack isBlack_gluingBlack (C.map toGluingBlack n))
    (hp.black hC gluingBlack isBlack_gluingBlack (C.map toGluingBlack n))
  refine T.injective ((T.apply_symm_apply _).trans (Eq.symm ?_))
  exact (DFunLike.congr_fun h (T.symm v)).trans
    (congrArg (L'.firstBimodule.right n).unop (T.apply_symm_apply v))

/-- **A transfer respects the white gluing interval.** -/
theorem IsFusionTransfer.comp_gluingWhite (hT : IsFusionTransfer c p a b T)
    (ha : ∀ n v, a ((H'.firstBimodule.right n).unop v) = (H.firstBimodule.right n).unop (a v))
    (hA : A.IsConformal)
    (ha' : ∀ n v, a (H'.secondBimodule.left n v) = H.secondBimodule.left n (a v))
    (n : (A.alg gluingInterval).Elements) (v : L'.space) :
    T.symm (L'.secondBimodule.left n v) = L.secondBimodule.left n (T.symm v) := by
  have hc : IsRealisedBy φ ψ ⟨S, c.product⟩ L c.iso := c.isHorizontalFusionUnitary.halves
  have hp : IsRealisedBy φ' ψ' ⟨S, p.product⟩ L' p.iso := p.isHorizontalFusionUnitary.halves
  have h := hT.comp_first ha
    (fun y => H'.white_black_comm isWhite_gluingWhite isBlack_gluingBlack
      (A.map toGluingWhite n) _) (ha' n)
    (hc.white hA gluingWhite isWhite_gluingWhite (A.map toGluingWhite n))
    (hp.white hA gluingWhite isWhite_gluingWhite (A.map toGluingWhite n))
  refine T.injective ((T.apply_symm_apply _).trans (Eq.symm ?_))
  exact (DFunLike.congr_fun h (T.symm v)).trans
    (congrArg (L'.secondBimodule.left n) (T.apply_symm_apply v))

end

variable {A B C N : FiniteNet}
  {D₁ E₁ D₁' E₁' : Defect A B} {D₂ E₂ D₂' E₂' : Defect B C} {D₃ E₃ D₃' E₃' : Defect C N}
  {D₁₂ E₁₂ D₁₂' E₁₂' : Defect A C} {D₂₃ E₂₃ D₂₃' E₂₃' : Defect B N}
  {P P₂ Q Q₂ P' P₂' Q' Q₂' : Defect A N}
  {φ : BicolouredNet.Fusion D₁.net D₂.net D₁₂.net}
  {φ₂ : BicolouredNet.Fusion E₁.net E₂.net E₁₂.net}
  {ψ : BicolouredNet.Fusion D₂.net D₃.net D₂₃.net}
  {ψ₂ : BicolouredNet.Fusion E₂.net E₃.net E₂₃.net}
  {f : BicolouredNet.Fusion D₁₂.net D₃.net P.net}
  {f₂ : BicolouredNet.Fusion E₁₂.net E₃.net P₂.net}
  {g : BicolouredNet.Fusion D₁.net D₂₃.net Q.net}
  {g₂ : BicolouredNet.Fusion E₁.net E₂₃.net Q₂.net}
  {φ' : BicolouredNet.Fusion D₁'.net D₂'.net D₁₂'.net}
  {φ₂' : BicolouredNet.Fusion E₁'.net E₂'.net E₁₂'.net}
  {ψ' : BicolouredNet.Fusion D₂'.net D₃'.net D₂₃'.net}
  {ψ₂' : BicolouredNet.Fusion E₂'.net E₃'.net E₂₃'.net}
  {f' : BicolouredNet.Fusion D₁₂'.net D₃'.net P'.net}
  {f₂' : BicolouredNet.Fusion E₁₂'.net E₃'.net P₂'.net}
  {g' : BicolouredNet.Fusion D₁'.net D₂₃'.net Q'.net}
  {g₂' : BicolouredNet.Fusion E₁'.net E₂₃'.net Q₂'.net}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {R : StandardForm (C.net.alg gluingInterval).alg}
  {H : DefectSector D₁ E₁} {K : DefectSector D₂ E₂} {L : DefectSector D₃ E₃}
  {M₁ : DefectSector D₁₂ E₁₂} {M₂ : DefectSector D₂₃ E₂₃} {X : DefectSector P P₂}
  {Y : DefectSector Q Q₂}
  {H' : DefectSector D₁' E₁'} {K' : DefectSector D₂' E₂'} {L' : DefectSector D₃' E₃'}
  {M₁' : DefectSector D₁₂' E₁₂'} {M₂' : DefectSector D₂₃' E₂₃'} {X' : DefectSector P' P₂'}
  {Y' : DefectSector Q' Q₂'}
  {c₁ : HorizontalFusion S φ φ₂ H.sector K.sector M₁.sector}
  {c₃ : HorizontalFusion R f f₂ M₁.sector L.sector X.sector}
  {c₂ : HorizontalFusion R ψ ψ₂ K.sector L.sector M₂.sector}
  {c₄ : HorizontalFusion S g g₂ H.sector M₂.sector Y.sector}
  {p₁ : HorizontalFusion S φ' φ₂' H'.sector K'.sector M₁'.sector}
  {p₃ : HorizontalFusion R f' f₂' M₁'.sector L'.sector X'.sector}
  {p₂ : HorizontalFusion R ψ' ψ₂' K'.sector L'.sector M₂'.sector}
  {p₄ : HorizontalFusion S g' g₂' H'.sector M₂'.sector Y'.sector}
  {a : H'.sector.space ≃ₗᵢ[ℂ] H.sector.space} {b : K'.sector.space ≃ₗᵢ[ℂ] K.sector.space}
  {d : L'.sector.space ≃ₗᵢ[ℂ] L.sector.space}
  {T₁ : M₁.sector.space ≃ₗᵢ[ℂ] M₁'.sector.space} {T₂ : M₂.sector.space ≃ₗᵢ[ℂ] M₂'.sector.space}
  {T₃ : X.sector.space ≃ₗᵢ[ℂ] X'.sector.space} {T₄ : Y.sector.space ≃ₗᵢ[ℂ] Y'.sector.space}

/-- **Transfers commute with the associators.** -/
theorem IsTripleAssociator.transfer {W : X.sector.space →L[ℂ] Y.sector.space}
    (hW : IsTripleAssociator c₁ c₃ c₂ c₄ W) {W₀ : X'.sector.space →L[ℂ] Y'.sector.space}
    (hW₀ : IsTripleAssociator p₁ p₃ p₂ p₄ W₀)
    (ha : ∀ n v, a ((H'.sector.firstBimodule.right n).unop v) =
      (H.sector.firstBimodule.right n).unop (a v))
    (hb : ∀ n v, b ((K'.sector.firstBimodule.right n).unop v) =
      (K.sector.firstBimodule.right n).unop (b v))
    (h₁ : IsFusionTransfer c₁ p₁ a b T₁) (h₂ : IsFusionTransfer c₂ p₂ b d T₂)
    (h₃ : IsFusionTransfer c₃ p₃ T₁.symm d T₃) (h₄ : IsFusionTransfer c₄ p₄ a T₂.symm T₄)
    (v : X.sector.space) : T₄ (W v) = W₀ (T₃ v) := by
  have hT₁ := h₁.comp_gluingBlack ha C.isConformal hb
  refine DFunLike.congr_fun (f := (T₄.toContinuousLinearEquiv :
      Y.sector.space →L[ℂ] Y'.sector.space) ∘L W)
    (g := W₀ ∘L (T₃.toContinuousLinearEquiv : X.sector.space →L[ℂ] X'.sector.space)) ?_ v
  refine ext_of_triples c₁ c₃ fun ξ η θ ζ hθ => ?_
  obtain ⟨ξ₀, hξ₀⟩ := exists_boundedVector_transfer (a := a.symm)
    (fun n w => a.injective ((a.apply_symm_apply _).trans
      ((congrArg (H.sector.firstBimodule.right n).unop (a.apply_symm_apply w)).symm.trans
        (ha n (a.symm w)).symm))) ξ
  obtain ⟨η₀, hη₀⟩ := exists_boundedVector_transfer (a := b.symm)
    (fun n w => b.injective ((b.apply_symm_apply _).trans
      ((congrArg (K.sector.firstBimodule.right n).unop (b.apply_symm_apply w)).symm.trans
        (hb n (b.symm w)).symm))) η
  have hξ : ∀ w, ξ.1 w = a (ξ₀.1 w) := fun w =>
    ((congrArg a (hξ₀ w)).trans (a.apply_symm_apply _)).symm
  have hη : ∀ w, η.1 w = b (η₀.1 w) := fun w =>
    ((congrArg b (hη₀ w)).trans (b.apply_symm_apply _)).symm
  obtain ⟨θ₀, hθ₀⟩ := exists_boundedVector_transfer (a := T₁)
    (fun n w => T₁.symm.injective ((T₁.symm_apply_apply _).trans
      ((congrArg (M₁.sector.firstBimodule.right n).unop (T₁.symm_apply_apply w)).symm.trans
        (hT₁ n (T₁ w)).symm))) θ
  have e₁ : ∀ w, θ₀.1 w = p₁.iso (p₁.product.tmul ξ₀ (η₀.1 w)) := fun w => by
    refine (hθ₀ w).trans ((congrArg T₁ (hθ w)).trans ?_)
    rw [hη w]
    exact h₁ ξ₀ ξ (η₀.1 w) hξ
  have e₃ : T₃ (c₃.iso (c₃.product.tmul θ ζ)) =
      p₃.iso (p₃.product.tmul θ₀ (d.symm ζ)) := by
    have h := h₃ θ₀ θ (d.symm ζ) fun w =>
      ((congrArg T₁.symm (hθ₀ w)).trans (T₁.symm_apply_apply _)).symm
    rwa [d.apply_symm_apply] at h
  have e₂ : c₂.iso (c₂.product.tmul η ζ) =
      T₂.symm (p₂.iso (p₂.product.tmul η₀ (d.symm ζ))) := by
    have h := h₂ η₀ η (d.symm ζ) hη
    rw [d.apply_symm_apply] at h
    exact T₂.injective (h.trans (T₂.apply_symm_apply _).symm)
  show T₄ (W _) = W₀ (T₃ _)
  rw [e₃, hW₀ ξ₀ η₀ θ₀ (d.symm ζ) e₁, hW ξ η θ ζ hθ, e₂]
  exact h₄ ξ₀ ξ _ hξ

end FieldTheoryResults.ConformalNets

end
