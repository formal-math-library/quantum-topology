/-
The pentagon of the associator of horizontal fusions.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TripleAssociator

/-!
# The pentagon of the associator of horizontal fusions

For four sectors the two associators through `(H ⊠ K) ⊠ (L ⊠ R)` and the three through
`(H ⊠ (K ⊠ L)) ⊠ R`, the outer two fused with identities, compose to the same map: both carry
`((ξ ⊠ η) ⊠ ζ) ⊠ w` to `ξ ⊠ (η ⊠ (ζ ⊠ w))`.

## Main results

* `FieldTheoryResults.ConformalNets.IsTripleAssociator.pentagon`: the equation of maps.
* `FieldTheoryResults.ConformalNets.IsTripleAssociator.pentagon_comm`: the equation of morphisms of sectors.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- The canonical unitary over the identity is the identity. -/
theorem IsCanonicalUnitary.eq_refl {N : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}
    {σ : NormalStarAlgHom N.alg N.alg} (hσ : σ = NormalStarAlgHom.id N.alg)
    {W : S.space ≃ₗᵢ[ℂ] S.space} (h : IsCanonicalUnitary S S σ W) :
    W = LinearIsometryEquiv.refl ℂ S.space := by
  subst hσ
  exact h.unique Function.bijective_id (isCanonicalUnitary_id S)

variable {A B C N M : FiniteNet} {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C} {D₃ E₃ : Defect C N}
  {D₄ E₄ : Defect N M} {D₁₂ E₁₂ : Defect A C} {D₂₃ E₂₃ : Defect B N} {D₃₄ E₃₄ : Defect C M}
  {DL EL DR ER : Defect A N} {DL' EL' DR' ER' : Defect B M}
  {P₁ Q₁ P₂ Q₂ P₃ Q₃ P₄ Q₄ P₅ Q₅ : Defect A M}
  {φ₁₂ : BicolouredNet.Fusion D₁.net D₂.net D₁₂.net}
  {ψ₁₂ : BicolouredNet.Fusion E₁.net E₂.net E₁₂.net}
  {φ₂₃ : BicolouredNet.Fusion D₂.net D₃.net D₂₃.net}
  {ψ₂₃ : BicolouredNet.Fusion E₂.net E₃.net E₂₃.net}
  {φ₃₄ : BicolouredNet.Fusion D₃.net D₄.net D₃₄.net}
  {ψ₃₄ : BicolouredNet.Fusion E₃.net E₄.net E₃₄.net}
  {φL : BicolouredNet.Fusion D₁₂.net D₃.net DL.net}
  {ψL : BicolouredNet.Fusion E₁₂.net E₃.net EL.net}
  {φR : BicolouredNet.Fusion D₁.net D₂₃.net DR.net}
  {ψR : BicolouredNet.Fusion E₁.net E₂₃.net ER.net}
  {φL' : BicolouredNet.Fusion D₂₃.net D₄.net DL'.net}
  {ψL' : BicolouredNet.Fusion E₂₃.net E₄.net EL'.net}
  {φR' : BicolouredNet.Fusion D₂.net D₃₄.net DR'.net}
  {ψR' : BicolouredNet.Fusion E₂.net E₃₄.net ER'.net}
  {φ₁ : BicolouredNet.Fusion DL.net D₄.net P₁.net}
  {ψ₁ : BicolouredNet.Fusion EL.net E₄.net Q₁.net}
  {φ₂ : BicolouredNet.Fusion DR.net D₄.net P₂.net}
  {ψ₂ : BicolouredNet.Fusion ER.net E₄.net Q₂.net}
  {φ₃ : BicolouredNet.Fusion D₁.net DL'.net P₃.net}
  {ψ₃ : BicolouredNet.Fusion E₁.net EL'.net Q₃.net}
  {φ₄ : BicolouredNet.Fusion D₁.net DR'.net P₄.net}
  {ψ₄ : BicolouredNet.Fusion E₁.net ER'.net Q₄.net}
  {φ₅ : BicolouredNet.Fusion D₁₂.net D₃₄.net P₅.net}
  {ψ₅ : BicolouredNet.Fusion E₁₂.net E₃₄.net Q₅.net}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {T : StandardForm (C.net.alg gluingInterval).alg}
  {U : StandardForm (N.net.alg gluingInterval).alg}
  {H : DefectSector D₁ E₁} {K : DefectSector D₂ E₂} {L : DefectSector D₃ E₃}
  {R : DefectSector D₄ E₄} {HK : DefectSector D₁₂ E₁₂} {KL : DefectSector D₂₃ E₂₃}
  {LR : DefectSector D₃₄ E₃₄} {ZL : DefectSector DL EL} {ZR : DefectSector DR ER}
  {ZL' : DefectSector DL' EL'} {ZR' : DefectSector DR' ER'}
  {X₁ : DefectSector P₁ Q₁} {X₂ : DefectSector P₂ Q₂} {X₃ : DefectSector P₃ Q₃}
  {X₄ : DefectSector P₄ Q₄} {X₅ : DefectSector P₅ Q₅}
  {cHK : HorizontalFusion S φ₁₂ ψ₁₂ H.sector K.sector HK.sector}
  {cKL : HorizontalFusion T φ₂₃ ψ₂₃ K.sector L.sector KL.sector}
  {cLR : HorizontalFusion U φ₃₄ ψ₃₄ L.sector R.sector LR.sector}
  {cL : HorizontalFusion T φL ψL HK.sector L.sector ZL.sector}
  {cR : HorizontalFusion S φR ψR H.sector KL.sector ZR.sector}
  {cL' : HorizontalFusion U φL' ψL' KL.sector R.sector ZL'.sector}
  {cR' : HorizontalFusion T φR' ψR' K.sector LR.sector ZR'.sector}
  {c₁ : HorizontalFusion U φ₁ ψ₁ ZL.sector R.sector X₁.sector}
  {c₂ : HorizontalFusion U φ₂ ψ₂ ZR.sector R.sector X₂.sector}
  {c₃ : HorizontalFusion S φ₃ ψ₃ H.sector ZL'.sector X₃.sector}
  {c₄ : HorizontalFusion S φ₄ ψ₄ H.sector ZR'.sector X₄.sector}
  {c₅ : HorizontalFusion T φ₅ ψ₅ HK.sector LR.sector X₅.sector}

/-- **The pentagon.** The associators through `(H ⊠ K) ⊠ (L ⊠ R)` compose to the three through
`(H ⊠ (K ⊠ L)) ⊠ R`, the first and the last fused with identities. -/
theorem IsTripleAssociator.pentagon {a : SectorHom ⟨A, N, DL, EL, ZL⟩ ⟨A, N, DR, ER, ZR⟩}
    (ha : IsTripleAssociator cHK cL cKL cR a.toCLM)
    {b : SectorHom ⟨B, M, DL', EL', ZL'⟩ ⟨B, M, DR', ER', ZR'⟩}
    (hb : IsTripleAssociator cKL cL' cLR cR' b.toCLM) (hb' : b.src = NetIso.id B.net)
    {W₁₅ : X₁.sector.space →L[ℂ] X₅.sector.space} (h₁₅ : IsTripleAssociator cL c₁ cLR c₅ W₁₅)
    (hs : Function.Surjective W₁₅)
    {W₅₄ : X₅.sector.space →L[ℂ] X₄.sector.space} (h₅₄ : IsTripleAssociator cHK c₅ cR' c₄ W₅₄)
    {T₁₂ : X₁.sector.space →L[ℂ] X₂.sector.space}
    (h₁₂ : IsHorizontalValue c₁ c₂ a (SectorHom.id ⟨N, M, D₄, E₄, R⟩) T₁₂)
    {W₂₃ : X₂.sector.space →L[ℂ] X₃.sector.space} (h₂₃ : IsTripleAssociator cR c₂ cL' c₃ W₂₃)
    {T₃₄ : X₃.sector.space →L[ℂ] X₄.sector.space}
    (h₃₄ : IsHorizontalValue c₃ c₄ (SectorHom.id ⟨A, B, D₁, E₁, H⟩) b T₃₄)
    (hinj : Function.Injective W₁₅) : W₅₄ ∘L W₁₅ = T₃₄ ∘L W₂₃ ∘L T₁₂ := by
  obtain ⟨WN, v₁₂⟩ := h₁₂
  obtain ⟨WB, v₃₄⟩ := h₃₄
  obtain rfl : WN = LinearIsometryEquiv.refl ℂ U.space := v₁₂.isCanonicalUnitary.eq_refl rfl
  obtain rfl : WB = LinearIsometryEquiv.refl ℂ S.space :=
    v₃₄.isCanonicalUnitary.eq_refl (by rw [hb']; rfl)
  let e : X₁.sector.space ≃L[ℂ] X₅.sector.space :=
    ContinuousLinearEquiv.ofBijective W₁₅ (LinearMap.ker_eq_bot.2 hinj)
      (LinearMap.range_eq_top.2 hs)
  have key : W₅₄ = (T₃₄ ∘L W₂₃ ∘L T₁₂) ∘L (e.symm : X₅.sector.space →L[ℂ] X₁.sector.space) := by
    refine ext_of_triples cHK c₅ fun ξ η θ w hθ => ?_
    rw [h₅₄ ξ η θ w hθ]
    -- the last slot is a pair
    let f : cLR.product.toBimodule.space →L[ℂ] LR.sector.space := cLR.iso.toContinuousLinearEquiv
    let lhs : LR.sector.space →L[ℂ] X₄.sector.space :=
      (c₄.iso.toContinuousLinearEquiv : c₄.product.toBimodule.space →L[ℂ] X₄.sector.space) ∘L
        RelativeTensorProduct.creation c₄.product ξ ∘L
          (cR'.iso.toContinuousLinearEquiv : cR'.product.toBimodule.space →L[ℂ] ZR'.sector.space) ∘L
            RelativeTensorProduct.creation cR'.product η
    let rhs : LR.sector.space →L[ℂ] X₄.sector.space :=
      (T₃₄ ∘L W₂₃ ∘L T₁₂) ∘L (e.symm : X₅.sector.space →L[ℂ] X₁.sector.space) ∘L
        (c₅.iso.toContinuousLinearEquiv : c₅.product.toBimodule.space →L[ℂ] X₅.sector.space) ∘L
          RelativeTensorProduct.creation c₅.product θ
    have h : lhs ∘L f = rhs ∘L f := cLR.product.ext_tmul fun η₃ ζ => by
      obtain ⟨ηKL, hKL⟩ := exists_pairVector cKL η η₃
      obtain ⟨θL, hL⟩ := exists_pairVector cL θ η₃
      obtain ⟨θR, hR⟩ := exists_pairVector cR ξ ηKL
      have e₁ : c₅.iso (c₅.product.tmul θ (cLR.iso (cLR.product.tmul η₃ ζ))) =
          W₁₅ (c₁.iso (c₁.product.tmul θL ζ)) := (h₁₅ θ η₃ θL ζ hL).symm
      have e₂ : T₁₂ (c₁.iso (c₁.product.tmul θL ζ)) = c₂.iso (c₂.product.tmul θR ζ) :=
        (c₂.iso.apply_symm_apply _).symm.trans (congrArg c₂.iso (v₁₂.map_tmul θL θR ζ fun v =>
          (hR v).trans (Eq.symm ((congrArg a.toCLM (hL v)).trans ((ha ξ η θ _ hθ).trans
            (congrArg (fun z => cR.iso (cR.product.tmul ξ z)) (hKL v)).symm)))))
      show c₄.iso (c₄.product.tmul ξ (cR'.iso (cR'.product.tmul η
          (cLR.iso (cLR.product.tmul η₃ ζ))))) =
        T₃₄ (W₂₃ (T₁₂ (e.symm (c₅.iso (c₅.product.tmul θ (cLR.iso (cLR.product.tmul η₃ ζ)))))))
      rw [e₁, show e.symm (W₁₅ (c₁.iso (c₁.product.tmul θL ζ))) = c₁.iso (c₁.product.tmul θL ζ)
        from e.symm_apply_apply _, e₂, h₂₃ ξ ηKL θR ζ hR]
      exact ((c₄.iso.apply_symm_apply _).symm.trans (congrArg c₄.iso
        (v₃₄.map_tmul ξ ξ (cL'.iso (cL'.product.tmul ηKL ζ)) fun _ => rfl))).trans
          (congrArg (fun z => c₄.iso (c₄.product.tmul ξ z)) (hb η η₃ ηKL ζ hKL)) |>.symm
    obtain ⟨p, rfl⟩ := cLR.iso.surjective w
    exact DFunLike.congr_fun h p
  refine ContinuousLinearMap.ext fun v => ?_
  exact (DFunLike.congr_fun key (W₁₅ v)).trans
    (congrArg (fun z => T₃₄ (W₂₃ (T₁₂ z))) (e.symm_apply_apply v))

/-- **The pentagon for morphisms of sectors**, as soon as it holds on the two defects. -/
theorem IsTripleAssociator.pentagon_comm {a : SectorHom ⟨A, N, DL, EL, ZL⟩ ⟨A, N, DR, ER, ZR⟩}
    (ha : IsTripleAssociator cHK cL cKL cR a.toCLM)
    {b : SectorHom ⟨B, M, DL', EL', ZL'⟩ ⟨B, M, DR', ER', ZR'⟩}
    (hb : IsTripleAssociator cKL cL' cLR cR' b.toCLM) (hb' : b.src = NetIso.id B.net)
    {i₁₅ : (⟨A, M, P₁, Q₁, X₁⟩ : SectorObj) ≅ ⟨A, M, P₅, Q₅, X₅⟩}
    (h₁₅ : IsTripleAssociator cL c₁ cLR c₅ (SectorHom.toCLM i₁₅.hom))
    {i₅₄ : (⟨A, M, P₅, Q₅, X₅⟩ : SectorObj) ⟶ ⟨A, M, P₄, Q₄, X₄⟩}
    (h₅₄ : IsTripleAssociator cHK c₅ cR' c₄ (SectorHom.toCLM i₅₄))
    {k₁₂ : (⟨A, M, P₁, Q₁, X₁⟩ : SectorObj) ⟶ ⟨A, M, P₂, Q₂, X₂⟩}
    (h₁₂ : IsHorizontalValue c₁ c₂ a (SectorHom.id ⟨N, M, D₄, E₄, R⟩) (SectorHom.toCLM k₁₂))
    {i₂₃ : (⟨A, M, P₂, Q₂, X₂⟩ : SectorObj) ⟶ ⟨A, M, P₃, Q₃, X₃⟩}
    (h₂₃ : IsTripleAssociator cR c₂ cL' c₃ (SectorHom.toCLM i₂₃))
    {k₃₄ : (⟨A, M, P₃, Q₃, X₃⟩ : SectorObj) ⟶ ⟨A, M, P₄, Q₄, X₄⟩}
    (h₃₄ : IsHorizontalValue c₃ c₄ (SectorHom.id ⟨A, B, D₁, E₁, H⟩) b (SectorHom.toCLM k₃₄))
    (hu : SectorObj.upperFunctor.map i₁₅.hom ≫ SectorObj.upperFunctor.map i₅₄ =
      SectorObj.upperFunctor.map k₁₂ ≫ SectorObj.upperFunctor.map i₂₃ ≫
        SectorObj.upperFunctor.map k₃₄)
    (hl : SectorObj.lowerFunctor.map i₁₅.hom ≫ SectorObj.lowerFunctor.map i₅₄ =
      SectorObj.lowerFunctor.map k₁₂ ≫ SectorObj.lowerFunctor.map i₂₃ ≫
        SectorObj.lowerFunctor.map k₃₄) :
    i₁₅.hom ≫ i₅₄ = k₁₂ ≫ i₂₃ ≫ k₃₄ := by
  have hinv : ∀ v, SectorHom.toCLM i₁₅.inv (SectorHom.toCLM i₁₅.hom v) = v := fun v =>
    DFunLike.congr_fun (congrArg SectorHom.toCLM i₁₅.hom_inv_id) v
  have hinv' : ∀ v, SectorHom.toCLM i₁₅.hom (SectorHom.toCLM i₁₅.inv v) = v := fun v =>
    DFunLike.congr_fun (congrArg SectorHom.toCLM i₁₅.inv_hom_id) v
  exact SectorHom.ext (congrArg DefectHom.src hu :) (congrArg DefectHom.tgt hu :)
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hu :))
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hl :))
    (ha.pentagon hb hb' h₁₅ (fun v => ⟨_, hinv' v⟩) h₅₄ h₁₂ h₂₃ h₃₄
      fun x y h => (hinv x).symm.trans ((congrArg _ h).trans (hinv y)))

end FieldTheoryResults.ConformalNets

end
