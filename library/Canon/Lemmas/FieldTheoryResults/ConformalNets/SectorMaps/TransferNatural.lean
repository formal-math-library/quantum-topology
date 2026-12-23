/-
Transfers of horizontal fusions are unique and natural.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusedOperator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusionTransfer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vertical

/-!
# Transfers are unique and natural

A transfer of horizontal fusions is determined by its values, and it carries maps of Connes
fusions to maps of Connes fusions when the unitaries of the two factors intertwine the maps of
the factors.

## Main results

* `FieldTheoryResults.ConformalNets.IsFusionTransfer.unique`: uniqueness.
* `FieldTheoryResults.ConformalNets.IsFusionTransfer.natural`: naturality.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A B C A' B' C' : Net} {D₁ E₁ D₁' E₁' : BicolouredNet A B}
  {D₂ E₂ D₂' E₂' : BicolouredNet B C} {F₁ F₂ F₁' F₂' : BicolouredNet A C}
  {S : StandardForm (B.alg gluingInterval).alg} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
  {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {φ' : BicolouredNet.Fusion D₁' D₂' F₁'}
  {ψ' : BicolouredNet.Fusion E₁' E₂' F₂'} {H : Sector D₁ E₁} {K : Sector D₂ E₂}
  {L : Sector F₁ F₂} {H' : Sector D₁' E₁'} {K' : Sector D₂' E₂'} {L' : Sector F₁' F₂'}
  {c : HorizontalFusion S φ ψ H K L} {p : HorizontalFusion S φ' ψ' H' K' L'}
  {a : H'.space ≃ₗᵢ[ℂ] H.space} {b : K'.space ≃ₗᵢ[ℂ] K.space} {T : L.space ≃ₗᵢ[ℂ] L'.space}

/-- **A transfer is unique.** -/
theorem IsFusionTransfer.unique (hT : IsFusionTransfer c p a b T)
    (ha : ∀ n v, a ((H'.firstBimodule.right n).unop v) = (H.firstBimodule.right n).unop (a v))
    {T' : L.space ≃ₗᵢ[ℂ] L'.space} (hT' : IsFusionTransfer c p a b T') : T = T' := by
  let Q : p.product.toBimodule.space →L[ℂ] L'.space := p.iso.toContinuousLinearEquiv
  let R : p.product.toBimodule.space →L[ℂ] L.space :=
    (p.iso.trans T.symm).toContinuousLinearEquiv
  have key : (T'.toContinuousLinearEquiv : L.space →L[ℂ] L'.space) ∘L R = Q :=
    p.product.ext_tmul fun η x => by
      obtain ⟨ξ, hξ⟩ := exists_boundedVector_transfer ha η
      show T' (T.symm (p.iso (p.product.tmul η x))) = p.iso (p.product.tmul η x)
      rw [← hT η ξ x hξ, T.symm_apply_apply, hT' η ξ x hξ, hT η ξ x hξ]
  refine LinearIsometryEquiv.ext fun v => ?_
  obtain ⟨w, hw⟩ := (p.iso.trans T.symm).surjective v
  rw [← hw]
  exact ((T.apply_symm_apply (p.iso w)).trans (DFunLike.congr_fun key w).symm)

variable {G₁ K₁ G₁' K₁' : BicolouredNet A' B'} {G₂ K₂ G₂' K₂' : BicolouredNet B' C'}
  {P₁ P₂ P₁' P₂' : BicolouredNet A' C'} {S' : StandardForm (B'.alg gluingInterval).alg}
  {ρ : BicolouredNet.Fusion G₁ G₂ P₁} {χ : BicolouredNet.Fusion K₁ K₂ P₂}
  {ρ' : BicolouredNet.Fusion G₁' G₂' P₁'} {χ' : BicolouredNet.Fusion K₁' K₂' P₂'}
  {M : Sector G₁ K₁} {N : Sector G₂ K₂} {X : Sector P₁ P₂} {M' : Sector G₁' K₁'}
  {N' : Sector G₂' K₂'} {X' : Sector P₁' P₂'} {c' : HorizontalFusion S' ρ χ M N X}
  {p' : HorizontalFusion S' ρ' χ' M' N' X'} {a' : M'.space ≃ₗᵢ[ℂ] M.space}
  {b' : N'.space ≃ₗᵢ[ℂ] N.space} {T' : X.space ≃ₗᵢ[ℂ] X'.space}
  {σ : NormalStarAlgHom (B.alg gluingInterval).alg (B'.alg gluingInterval).alg}

/-- **Transfers are natural.** -/
theorem IsFusionTransfer.natural (hT : IsFusionTransfer c p a b T)
    (hT' : IsFusionTransfer c' p' a' b' T')
    (ha : ∀ n v, a ((H'.firstBimodule.right n).unop v) = (H.firstBimodule.right n).unop (a v))
    (ha' : ∀ n v, a' ((M'.firstBimodule.right n).unop v) = (M.firstBimodule.right n).unop (a' v))
    {f : H.space →L[ℂ] M.space} {g : K.space →L[ℂ] N.space} {f₀ : H'.space →L[ℂ] M'.space}
    {g₀ : K'.space →L[ℂ] N'.space}
    (hf : ∀ v, f (a v) = a' (f₀ v)) (hg : ∀ v, g (b v) = b' (g₀ v)) {s : L.space →L[ℂ] X.space}
    (hs : IsConnesFusionMap σ c.product c.iso c'.product c'.iso f g s)
    {k : L'.space →L[ℂ] X'.space}
    (hk : IsConnesFusionMap σ p.product p.iso p'.product p'.iso f₀ g₀ k) (v : L.space) :
    T' (s v) = k (T v) := by
  obtain ⟨W, vs⟩ := hs
  obtain ⟨W', vk⟩ := hk
  obtain rfl : W' = W := vk.isCanonicalUnitary.unique vk.bijective vs.isCanonicalUnitary
  let Q : p.product.toBimodule.space →L[ℂ] L.space :=
    (p.iso.trans T.symm).toContinuousLinearEquiv
  have key : ((T'.toContinuousLinearEquiv : X.space →L[ℂ] X'.space) ∘L s) ∘L Q =
      (k ∘L (T.toContinuousLinearEquiv : L.space →L[ℂ] L'.space)) ∘L Q :=
    p.product.ext_tmul fun η x => by
      obtain ⟨ξ, hξ⟩ := exists_boundedVector_transfer ha η
      obtain ⟨η', hη⟩ := vk.exists_boundedVector η
      obtain ⟨ξ', hξ'⟩ := exists_boundedVector_transfer ha' η'
      show T' (s (T.symm (p.iso (p.product.tmul η x)))) =
        k (T (T.symm (p.iso (p.product.tmul η x))))
      rw [T.apply_symm_apply, ← hT η ξ x hξ, T.symm_apply_apply]
      have e : s (c.iso (c.product.tmul ξ (b x))) = c'.iso (c'.product.tmul ξ' (b' (g₀ x))) :=
        ((c'.iso.apply_symm_apply _).symm.trans (congrArg c'.iso (vs.map_tmul ξ ξ' (b x) fun v =>
          (hξ' _).trans ((congrArg a' (hη v)).trans ((hf _).symm.trans
            (congrArg f (hξ v)).symm))))).trans
          (congrArg (fun z => c'.iso (c'.product.tmul ξ' z)) (hg x))
      rw [e, hT' η' ξ' _ hξ', hT η ξ x hξ]
      exact (congrArg p'.iso (vk.map_tmul η η' x hη)).symm.trans (p'.iso.apply_symm_apply _)
  obtain ⟨w, rfl⟩ := (p.iso.trans T.symm).surjective v
  exact DFunLike.congr_fun key w

end FieldTheoryResults.ConformalNets

end
