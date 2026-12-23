/-
Horizontal fusions along unitaries of the two factors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalFusion
import Canon.Lemmas.VonNeumann.ConnesFusion.MiddleTransport
import Canon.FieldTheoryResults.ConformalNets.Fused

/-!
# Transfer of horizontal fusions

Unitaries of the two factors that respect the gluing interval give a unitary between two
horizontal fusions, even when the sectors lie between different defects. It carries what acts on
either factor to what acts on it in the other fusion.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsFusionTransfer`: the defining property of the unitary.

## Main results

* `FieldTheoryResults.ConformalNets.exists_fusionTransfer`: the unitary.
* `FieldTheoryResults.ConformalNets.IsFusionTransfer.comp_first`,
  `FieldTheoryResults.ConformalNets.IsFusionTransfer.comp_second`: what it intertwines.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A B C : Net} {D₁ E₁ D₁' E₁' : BicolouredNet A B} {D₂ E₂ D₂' E₂' : BicolouredNet B C}
  {F₁ F₂ F₁' F₂' : BicolouredNet A C} {S : StandardForm (B.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂}
  {φ' : BicolouredNet.Fusion D₁' D₂' F₁'} {ψ' : BicolouredNet.Fusion E₁' E₂' F₂'}
  {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector F₁ F₂} {H' : Sector D₁' E₁'}
  {K' : Sector D₂' E₂'} {L' : Sector F₁' F₂'} {c : HorizontalFusion S φ ψ H K L}
  {p : HorizontalFusion S φ' ψ' H' K' L'} {a : H'.space ≃ₗᵢ[ℂ] H.space}
  {b : K'.space ≃ₗᵢ[ℂ] K.space} {T : L.space ≃ₗᵢ[ℂ] L'.space}

/-- `T` carries `a ξ ⊠ b η` in the fusion `c` to `ξ ⊠ η` in the fusion `p`. -/
def IsFusionTransfer (c : HorizontalFusion S φ ψ H K L) (p : HorizontalFusion S φ' ψ' H' K' L')
    (a : H'.space ≃ₗᵢ[ℂ] H.space) (b : K'.space ≃ₗᵢ[ℂ] K.space)
    (T : L.space ≃ₗᵢ[ℂ] L'.space) : Prop :=
  ∀ (η : S.boundedVectors H'.firstBimodule) (ξ : S.boundedVectors H.firstBimodule) x,
    (∀ v, ξ.1 v = a (η.1 v)) → T (c.iso (c.product.tmul ξ (b x))) = p.iso (p.product.tmul η x)

/-- **The unitary of two unitaries that respect the gluing interval.** -/
theorem exists_fusionTransfer (c : HorizontalFusion S φ ψ H K L)
    (p : HorizontalFusion S φ' ψ' H' K' L')
    (ha : ∀ n v, a ((H'.firstBimodule.right n).unop v) = (H.firstBimodule.right n).unop (a v))
    (hb : ∀ n v, b (K'.secondBimodule.left n v) = K.secondBimodule.left n (b v)) :
    ∃ T, IsFusionTransfer c p a b T := by
  obtain ⟨e, he⟩ := c.product.exists_unitary_of_middle p.product a ha b hb
  refine ⟨c.iso.symm.trans (e.symm.trans p.iso), fun η ξ x h => ?_⟩
  show p.iso (e.symm (c.iso.symm (c.iso (c.product.tmul ξ (b x))))) = _
  rw [c.iso.symm_apply_apply]
  exact congrArg p.iso ((congrArg e.symm (he η ξ x h).symm).trans (e.symm_apply_apply _))

/-- The image of a bounded vector under `a`. -/
theorem exists_boundedVector_transfer
    (ha : ∀ n v, a ((H'.firstBimodule.right n).unop v) = (H.firstBimodule.right n).unop (a v))
    (η : S.boundedVectors H'.firstBimodule) :
    ∃ ξ : S.boundedVectors H.firstBimodule, ∀ v, ξ.1 v = a (η.1 v) :=
  ⟨S.boundedVectorsComp (X := H'.firstBimodule) (X' := H.firstBimodule)
    (a.toContinuousLinearEquiv : H'.space →L[ℂ] H.space)
    (fun n => ContinuousLinearMap.ext fun v => ha n v) η, fun _ => rfl⟩

/-- A transfer is determined on the fusion `c` by its values. -/
theorem IsFusionTransfer.comp_eq (hT : IsFusionTransfer c p a b T)
    (ha : ∀ n v, a ((H'.firstBimodule.right n).unop v) = (H.firstBimodule.right n).unop (a v))
    {s : L.space →L[ℂ] L.space} {s' : L'.space →L[ℂ] L'.space}
    (h : ∀ η ξ x, (∀ v, ξ.1 v = a (η.1 v)) →
      T (s (c.iso (c.product.tmul ξ (b x)))) = s' (p.iso (p.product.tmul η x))) :
    (T.toContinuousLinearEquiv : L.space →L[ℂ] L'.space) ∘L s =
      s' ∘L (T.toContinuousLinearEquiv : L.space →L[ℂ] L'.space) := by
  let Q : p.product.toBimodule.space ≃ₗᵢ[ℂ] L.space := p.iso.trans T.symm
  have hQ : ((T.toContinuousLinearEquiv : L.space →L[ℂ] L'.space) ∘L s) ∘L
        (Q.toContinuousLinearEquiv : p.product.toBimodule.space →L[ℂ] L.space) =
      (s' ∘L (T.toContinuousLinearEquiv : L.space →L[ℂ] L'.space)) ∘L
        (Q.toContinuousLinearEquiv : p.product.toBimodule.space →L[ℂ] L.space) := by
    refine p.product.ext_tmul fun η x => ?_
    obtain ⟨ξ, hξ⟩ := exists_boundedVector_transfer ha η
    show T (s (T.symm (p.iso (p.product.tmul η x)))) =
      s' (T (T.symm (p.iso (p.product.tmul η x))))
    rw [T.apply_symm_apply, ← hT η ξ x hξ, T.symm_apply_apply, hT η ξ x hξ]
    exact h η ξ x hξ
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := Q.surjective v
  exact DFunLike.congr_fun hQ w

/-- **Operators on the first factors** that correspond along `a` correspond along a transfer. -/
theorem IsFusionTransfer.comp_first (hT : IsFusionTransfer c p a b T)
    (ha : ∀ n v, a ((H'.firstBimodule.right n).unop v) = (H.firstBimodule.right n).unop (a v))
    {h : H'.space →L[ℂ] H'.space} {k : H.space →L[ℂ] H.space}
    (hh : ∀ y, h ∘L (H'.firstBimodule.right y).unop = (H'.firstBimodule.right y).unop ∘L h)
    (hk : ∀ v, a (h v) = k (a v)) {s : L.space →L[ℂ] L.space} {s' : L'.space →L[ℂ] L'.space}
    (hs : (⟨S, c.product⟩ : Sector.Gluing H K).ActsOnFirst k
      ((c.iso.symm.toContinuousLinearEquiv : L.space →L[ℂ] c.product.toBimodule.space) ∘L s ∘L
        (c.iso.toContinuousLinearEquiv : c.product.toBimodule.space →L[ℂ] L.space)))
    (hs' : (⟨S, p.product⟩ : Sector.Gluing H' K').ActsOnFirst h
      ((p.iso.symm.toContinuousLinearEquiv : L'.space →L[ℂ] p.product.toBimodule.space) ∘L s' ∘L
        (p.iso.toContinuousLinearEquiv : p.product.toBimodule.space →L[ℂ] L'.space))) :
    (T.toContinuousLinearEquiv : L.space →L[ℂ] L'.space) ∘L s =
      s' ∘L (T.toContinuousLinearEquiv : L.space →L[ℂ] L'.space) :=
  hT.comp_eq ha fun η ξ x hξ => by
    let η' : S.boundedVectors H'.firstBimodule :=
      ⟨_, comp_mem_boundedVectors (⟨S, p.product⟩ : Sector.Gluing H' K') hh η⟩
    obtain ⟨ξ', hξ'⟩ := exists_boundedVector_transfer ha η'
    have e₁ : s (c.iso (c.product.tmul ξ (b x))) = c.iso (c.product.tmul ξ' (b x)) :=
      (c.iso.apply_symm_apply _).symm.trans (congrArg c.iso (hs ξ ξ' (b x)
        (ContinuousLinearMap.ext fun v =>
          (hξ' v).trans ((hk _).trans (congrArg k (hξ v)).symm))))
    rw [e₁, hT η' ξ' x hξ']
    exact ((congrArg p.iso (hs' η η' x rfl)).symm.trans (p.iso.apply_symm_apply _))

/-- **Operators on the second factors** that correspond along `b` correspond along a transfer. -/
theorem IsFusionTransfer.comp_second (hT : IsFusionTransfer c p a b T)
    (ha : ∀ n v, a ((H'.firstBimodule.right n).unop v) = (H.firstBimodule.right n).unop (a v))
    {h : K'.space →L[ℂ] K'.space} {k : K.space →L[ℂ] K.space}
    (hk : ∀ v, b (h v) = k (b v)) {s : L.space →L[ℂ] L.space} {s' : L'.space →L[ℂ] L'.space}
    (hs : (⟨S, c.product⟩ : Sector.Gluing H K).ActsOnSecond k
      ((c.iso.symm.toContinuousLinearEquiv : L.space →L[ℂ] c.product.toBimodule.space) ∘L s ∘L
        (c.iso.toContinuousLinearEquiv : c.product.toBimodule.space →L[ℂ] L.space)))
    (hs' : (⟨S, p.product⟩ : Sector.Gluing H' K').ActsOnSecond h
      ((p.iso.symm.toContinuousLinearEquiv : L'.space →L[ℂ] p.product.toBimodule.space) ∘L s' ∘L
        (p.iso.toContinuousLinearEquiv : p.product.toBimodule.space →L[ℂ] L'.space))) :
    (T.toContinuousLinearEquiv : L.space →L[ℂ] L'.space) ∘L s =
      s' ∘L (T.toContinuousLinearEquiv : L.space →L[ℂ] L'.space) :=
  hT.comp_eq ha fun η ξ x hξ => by
    have e₁ : s (c.iso (c.product.tmul ξ (b x))) = c.iso (c.product.tmul ξ (b (h x))) :=
      (c.iso.apply_symm_apply _).symm.trans ((congrArg c.iso (hs ξ (b x))).trans
        (congrArg (fun z => c.iso (c.product.tmul ξ z)) (hk x)).symm)
    rw [e₁, hT η ξ (h x) hξ]
    exact ((congrArg p.iso (hs' η x)).symm.trans (p.iso.apply_symm_apply _))

end FieldTheoryResults.ConformalNets

end
