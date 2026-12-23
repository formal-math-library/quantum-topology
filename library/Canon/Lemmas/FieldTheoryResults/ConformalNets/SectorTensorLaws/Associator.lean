/-
The associator of the tensor products of nets, defects and sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Reassociation

/-!
# The associator of the tensor products of nets, defects and sectors

Threefold tensor products bracketed in the two ways are isomorphic: nets by exactly one
isomorphism keeping the three factors, defects by exactly one over it, and sectors by the unitary
moving the brackets. These are the components of the associators of the three monoidal
categories.

## Main results

* `FieldTheoryResults.ConformalNets.existsUnique_netIso_reassociation`: for nets.
* `FieldTheoryResults.ConformalNets.existsUnique_defectIso_reassociation`: for defects.
* `FieldTheoryResults.ConformalNets.exists_sectorHom_reassociation`: for sectors.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A A' A'' T U P P' B B' B'' S V Q Q' : Net}

/-- **Exactly one isomorphism of nets moves the brackets.** -/
theorem existsUnique_netIso_reassociation (τ : Net.TensorProduct A A' T)
    (π : Net.TensorProduct T A'' P) (κ : Net.TensorProduct A' A'' U)
    (π' : Net.TensorProduct A U P') :
    ∃! γ : NetIso P P',
      ∀ I, IsReassociationMap (τ.iso I) (π.iso I) (κ.iso I) (π'.iso I) (γ.hom I) := by
  choose γ hγ hγ' using fun I => exists_isReassociationMap (τ.bijective I) (π.bijective I)
    (κ.bijective I) (π'.bijective I)
  refine ⟨⟨γ, hγ, fun {I J} f z => IsReassociationMap.natural (τ.bijective I) (π.bijective I)
    (κ.bijective I) (π'.bijective J) (P.isOrientedHom f) (P'.isOrientedHom f)
    ⟨τ.map_left f, τ.map_right f⟩ ⟨κ.map_left f, κ.map_right f⟩ ⟨π.map_left f, π.map_right f⟩
    ⟨π'.map_left f, π'.map_right f⟩ (hγ' J) (hγ' I) z⟩, hγ',
    fun δ hδ => NetIso.ext fun I z => ?_⟩
  exact congrArg (fun Φ : NormalStarAlgHom (P.alg I).alg (P'.alg I).alg => Φ z)
    ((hδ I).hom_eq (τ.bijective I) (π.bijective I) (κ.bijective I) (π'.bijective I) (hγ' I))

variable {τ : Net.TensorProduct A A' T} {π : Net.TensorProduct T A'' P}
  {κ : Net.TensorProduct A' A'' U} {π' : Net.TensorProduct A U P'}
  {σ : Net.TensorProduct B B' S} {ρ : Net.TensorProduct S B'' Q}
  {lam : Net.TensorProduct B' B'' V} {ρ' : Net.TensorProduct B V Q'}
  {γ : NetIso P P'} {δ : NetIso Q Q'}
  {D : BicolouredNet A B} {D' : BicolouredNet A' B'} {D'' : BicolouredNet A'' B''}
  {E : BicolouredNet T S} {F : BicolouredNet P Q} {E' : BicolouredNet U V}
  {F' : BicolouredNet P' Q'}

/-- **Exactly one isomorphism of defects moves the brackets**, over those of their nets. -/
theorem existsUnique_defectIso_reassociation (φ : BicolouredNet.TensorProduct τ σ D D' E)
    (χ : BicolouredNet.TensorProduct π ρ E D'' F) (ψ : BicolouredNet.TensorProduct κ lam D' D'' E')
    (χ' : BicolouredNet.TensorProduct π' ρ' D E' F')
    (hγ : ∀ I, IsReassociationMap (τ.iso I) (π.iso I) (κ.iso I) (π'.iso I) (γ.hom I))
    (hδ : ∀ I, IsReassociationMap (σ.iso I) (ρ.iso I) (lam.iso I) (ρ'.iso I) (δ.hom I)) :
    ∃! η : DefectIsoOver γ δ F F',
      ∀ I, IsReassociationMap (φ.iso I) (χ.iso I) (ψ.iso I) (χ'.iso I) (η.hom I) := by
  choose η hη hη' using fun I => exists_isReassociationMap (φ.bijective I) (χ.bijective I)
    (ψ.bijective I) (χ'.bijective I)
  refine ⟨⟨η, hη, fun {I J} f z => IsReassociationMap.natural (φ.bijective I) (χ.bijective I)
      (ψ.bijective I) (χ'.bijective J) (F.map_oriented f) (F'.map_oriented f)
      ⟨φ.map_left f, φ.map_right f⟩ ⟨ψ.map_left f, ψ.map_right f⟩
      ⟨χ.map_left f, χ.map_right f⟩ ⟨χ'.map_left f, χ'.map_right f⟩ (hη' J) (hη' I) z,
    fun {K I} g z => IsReassociationMap.natural (τ.bijective K) (π.bijective K)
      (κ.bijective K) (χ'.bijective I) (F.white_oriented g) (F'.white_oriented g)
      ⟨φ.white_left g, φ.white_right g⟩ ⟨ψ.white_left g, ψ.white_right g⟩
      ⟨χ.white_left g, χ.white_right g⟩ ⟨χ'.white_left g, χ'.white_right g⟩ (hη' I) (hγ K) z,
    fun {K I} g z => IsReassociationMap.natural (σ.bijective K) (ρ.bijective K)
      (lam.bijective K) (χ'.bijective I) (F.black_oriented g) (F'.black_oriented g)
      ⟨φ.black_left g, φ.black_right g⟩ ⟨ψ.black_left g, ψ.black_right g⟩
      ⟨χ.black_left g, χ.black_right g⟩ ⟨χ'.black_left g, χ'.black_right g⟩ (hη' I) (hδ K) z⟩,
    hη', fun θ hθ => DefectIsoOver.ext fun I z => ?_⟩
  exact congrArg (fun Φ : NormalStarAlgHom (F.alg I).alg (F'.alg I).alg => Φ z)
    ((hθ I).hom_eq (φ.bijective I) (χ.bijective I) (ψ.bijective I) (χ'.bijective I) (hη' I))

/-- **The associator on sectors**: the unitary moving the brackets is a morphism of sectors over
the reassociations of nets and defects. -/
theorem exists_sectorHom_reassociation {X Y Z XY YZ W W' : SectorObj}
    {τ : Net.TensorProduct X.src.net Y.src.net XY.src.net}
    {σ : Net.TensorProduct X.tgt.net Y.tgt.net XY.tgt.net}
    {π : Net.TensorProduct XY.src.net Z.src.net W.src.net}
    {ρ : Net.TensorProduct XY.tgt.net Z.tgt.net W.tgt.net}
    {κ : Net.TensorProduct Y.src.net Z.src.net YZ.src.net}
    {lam : Net.TensorProduct Y.tgt.net Z.tgt.net YZ.tgt.net}
    {π' : Net.TensorProduct X.src.net YZ.src.net W'.src.net}
    {ρ' : Net.TensorProduct X.tgt.net YZ.tgt.net W'.tgt.net}
    {φ : BicolouredNet.TensorProduct τ σ X.upper.net Y.upper.net XY.upper.net}
    {φl : BicolouredNet.TensorProduct τ σ X.lower.net Y.lower.net XY.lower.net}
    {χ : BicolouredNet.TensorProduct π ρ XY.upper.net Z.upper.net W.upper.net}
    {χl : BicolouredNet.TensorProduct π ρ XY.lower.net Z.lower.net W.lower.net}
    {ψ : BicolouredNet.TensorProduct κ lam Y.upper.net Z.upper.net YZ.upper.net}
    {ψl : BicolouredNet.TensorProduct κ lam Y.lower.net Z.lower.net YZ.lower.net}
    {χ' : BicolouredNet.TensorProduct π' ρ' X.upper.net YZ.upper.net W'.upper.net}
    {χl' : BicolouredNet.TensorProduct π' ρ' X.lower.net YZ.lower.net W'.lower.net}
    {u : XY.sector.sector.space ≃ₗᵢ[ℂ]
      HilbertTensor X.sector.sector.space Y.sector.sector.space}
    {v : W.sector.sector.space ≃ₗᵢ[ℂ]
      HilbertTensor XY.sector.sector.space Z.sector.sector.space}
    {u' : YZ.sector.sector.space ≃ₗᵢ[ℂ]
      HilbertTensor Y.sector.sector.space Z.sector.sector.space}
    {v' : W'.sector.sector.space ≃ₗᵢ[ℂ]
      HilbertTensor X.sector.sector.space YZ.sector.sector.space}
    (hu : Sector.IsTensor φ φl X.sector.sector Y.sector.sector XY.sector.sector u)
    (hv : Sector.IsTensor χ χl XY.sector.sector Z.sector.sector W.sector.sector v)
    (hu' : Sector.IsTensor ψ ψl Y.sector.sector Z.sector.sector YZ.sector.sector u')
    (hv' : Sector.IsTensor χ' χl' X.sector.sector YZ.sector.sector W'.sector.sector v') :
    ∃ c : SectorHom W W',
      (∀ I, IsReassociationMap (τ.iso I) (π.iso I) (κ.iso I) (π'.iso I) (c.src.hom I)) ∧
      (∀ I, IsReassociationMap (σ.iso I) (ρ.iso I) (lam.iso I) (ρ'.iso I) (c.tgt.hom I)) ∧
      (∀ I, IsReassociationMap (φ.iso I) (χ.iso I) (ψ.iso I) (χ'.iso I) (c.upper.hom I)) ∧
      (∀ I, IsReassociationMap (φl.iso I) (χl.iso I) (ψl.iso I) (χl'.iso I) (c.lower.hom I)) ∧
      IsReassociationOperator u v u' v' c.toCLM := by
  obtain ⟨γ, hγ, -⟩ := existsUnique_netIso_reassociation τ π κ π'
  obtain ⟨δ, hδ, -⟩ := existsUnique_netIso_reassociation σ ρ lam ρ'
  obtain ⟨η, hη, -⟩ := existsUnique_defectIso_reassociation φ χ ψ χ' hγ hδ
  obtain ⟨θ, hθ, -⟩ := existsUnique_defectIso_reassociation φl χl ψl χl' hγ hδ
  obtain ⟨c, hc⟩ := exists_isReassociationOperator (u := u) (v := v) (u' := u') (v' := v')
  refine ⟨⟨γ, δ, η, θ, c.toLinearIsometry.toContinuousLinearMap, fun J h z => ?_,
    fun J h z => ?_, fun I h z => ?_, fun I h z => ?_⟩, hγ, hδ, hη, hθ, hc⟩
  · exact IsReassociationOperator.intertwines (τ.bijective J) (π.bijective J) (κ.bijective J)
      (hγ J) _ (W.sector.sector.white_normal J h) _ (W'.sector.sector.white_normal J h) hc
      (hu.1 J h) (hv.1 J h) (hu'.1 J h) (hv'.1 J h) z
  · exact IsReassociationOperator.intertwines (σ.bijective J) (ρ.bijective J) (lam.bijective J)
      (hδ J) _ (W.sector.sector.black_normal J h) _ (W'.sector.sector.black_normal J h) hc
      (hu.2.1 J h) (hv.2.1 J h) (hu'.2.1 J h) (hv'.2.1 J h) z
  · exact IsReassociationOperator.intertwines (φ.bijective I) (χ.bijective I) (ψ.bijective I)
      (hη I) _ (W.sector.sector.upper_normal I h) _ (W'.sector.sector.upper_normal I h) hc
      (hu.2.2.1 I h) (hv.2.2.1 I h) (hu'.2.2.1 I h) (hv'.2.2.1 I h) z
  · exact IsReassociationOperator.intertwines (φl.bijective I) (χl.bijective I) (ψl.bijective I)
      (hθ I) _ (W.sector.sector.lower_normal I h) _ (W'.sector.sector.lower_normal I h) hc
      (hu.2.2.2 I h) (hv.2.2.2 I h) (hu'.2.2.2 I h) (hv'.2.2.2 I h) z

end FieldTheoryResults.ConformalNets
