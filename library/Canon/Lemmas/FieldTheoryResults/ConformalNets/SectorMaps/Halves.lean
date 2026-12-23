/-
Morphisms of sectors over isomorphisms of defects, from the two halves.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CellFibrations
import Canon.Lemmas.ConformalNet.Intertwiners

/-!
# Morphisms of sectors over isomorphisms from the two halves

An operator that intertwines the two bimodule actions of two sectors along isomorphisms of their
defects is a morphism of sectors over these: read through the isomorphisms it is an intertwiner.

## Main results

* `FieldTheoryResults.ConformalNets.exists_sectorHom_of_bimodule`: the morphism.
* `FieldTheoryResults.ConformalNets.exists_sectorIso_of_halves`: a unitary over isomorphisms that are
  identities on the nets gives an isomorphism.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

/-- **An operator along isomorphisms of the defects that respects the two halves is a morphism of
sectors.** -/
theorem exists_sectorHom_of_bimodule {H K : SectorObj} {α : NetIso H.src.net K.src.net}
    {β : NetIso H.tgt.net K.tgt.net} (δ : DefectIsoOver α β H.upper.net K.upper.net)
    (ε : DefectIsoOver α β H.lower.net K.lower.net)
    (T : H.sector.sector.space →L[ℂ] K.sector.sector.space)
    (hl : ∀ x, T ∘L H.sector.sector.toBimodule.left x =
      K.sector.sector.toBimodule.left (δ.hom standard x) ∘L T)
    (hr : ∀ y, T ∘L (H.sector.sector.toBimodule.right y).unop =
      (K.sector.sector.toBimodule.right (ε.hom standard y)).unop ∘L T) :
    ∃ k : SectorHom H K, k.src = α ∧ k.tgt = β ∧ (∀ I x, k.upper.hom I x = δ.hom I x) ∧
      (∀ I x, k.lower.hom I x = ε.hom I x) ∧ k.toCLM = T := by
  have hlow : ∀ x, T ∘L H.sector.sector.lower _ isLower_standard_reverse x =
      (transportSector rfl rfl δ ε K.sector.sector).lower _ isLower_standard_reverse x ∘L T :=
    fun x => by
      let back : BiInterval.Emb standard.reverse standard :=
        ⟨Interval.Emb.id _, 1, one_pos, fun _ _ => rfl⟩
      have hx : H.lower.net.map standard.flip (H.lower.net.map back x) = x :=
        (H.lower.net.map_comp _ _ x).symm.trans (H.lower.net.map_id _ x)
      rw [← hx]
      refine (hr (H.lower.net.map back x)).trans (congrArg (fun A => A ∘L T) ?_)
      show K.sector.sector.lower _ _ (K.lower.net.map standard.flip (ε.hom _ _)) =
        K.sector.sector.lower _ _ (ε.hom _ _)
      exact congrArg _ (ε.natural _ _).symm
  obtain ⟨g, hg⟩ := Sector.exists_hom_of_halves (K := transportSector rfl rfl δ ε K.sector.sector)
    H.src.isConformal H.tgt.isConformal H.upper.isDefect H.lower.isDefect T hl hlow
  exact ⟨⟨α, β, δ, ε, g.toCLM, g.comm_white, g.comm_black, g.comm_upper, g.comm_lower⟩, rfl, rfl,
    fun _ _ => rfl, fun _ _ => rfl, hg⟩

/-- A morphism of sectors intertwines the actions of the upper half. -/
theorem SectorHom.comm_left {H K : SectorObj} (f : SectorHom H K)
    (x : (H.upper.net.alg standard).Elements) :
    f.toCLM ∘L H.sector.sector.toBimodule.left x =
      K.sector.sector.toBimodule.left (f.upper.hom standard x) ∘L f.toCLM :=
  f.comm_upper _ isUpper_standard x

/-- A morphism of sectors intertwines the actions of the lower half. -/
theorem SectorHom.comm_right {H K : SectorObj} (f : SectorHom H K)
    (y : (H.lower.net.alg standard).Elements) :
    f.toCLM ∘L (H.sector.sector.toBimodule.right y).unop =
      (K.sector.sector.toBimodule.right (f.lower.hom standard y)).unop ∘L f.toCLM := by
  refine (f.comm_lower _ isLower_standard_reverse (H.lower.net.map standard.flip y)).trans
    (congrArg (fun A => A ∘L f.toCLM) ?_)
  show K.sector.sector.lower _ _ (f.lower.hom _ _) =
    K.sector.sector.lower _ _ (K.lower.net.map standard.flip (f.lower.hom _ y))
  rw [f.lower.natural]

/-- **A unitary that respects the two halves over isomorphisms of defects of the same nets is an
isomorphism of sectors over these.** -/
theorem exists_sectorIso_of_halves {A B : FiniteNet} {D E D' E' : Defect A B}
    {H : DefectSector D E} {K : DefectSector D' E'}
    (δ : DefectIsoOver (NetIso.id A.net) (NetIso.id B.net) D.net D'.net)
    (ε : DefectIsoOver (NetIso.id A.net) (NetIso.id B.net) E.net E'.net)
    (W : H.sector.space ≃ₗᵢ[ℂ] K.sector.space)
    (hu : ∀ x v, W (H.sector.upper _ isUpper_standard x v) =
      K.sector.upper _ isUpper_standard (δ.hom _ x) (W v))
    (hl : ∀ x v, W (H.sector.lower _ isLower_standard_reverse x v) =
      K.sector.lower _ isLower_standard_reverse (ε.hom _ x) (W v)) :
    ∃ e : (⟨A, B, D, E, H⟩ : SectorObj) ≅ ⟨A, B, D', E', K⟩,
      SectorObj.upperFunctor.map e.hom =
        (⟨NetIso.id A.net, NetIso.id B.net, δ⟩ : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A, B, D'⟩) ∧
      SectorObj.lowerFunctor.map e.hom =
        (⟨NetIso.id A.net, NetIso.id B.net, ε⟩ : (⟨A, B, E⟩ : DefectObj) ⟶ ⟨A, B, E'⟩) ∧
      ∀ v, SectorHom.toCLM e.hom v = W v := by
  obtain ⟨k, hk⟩ := Sector.exists_hom_of_halves (K := transportSector rfl rfl δ ε K.sector)
    A.isConformal B.isConformal D.isDefect E.isDefect
    (W.toContinuousLinearEquiv : H.sector.space →L[ℂ] K.sector.space)
    (fun x => ContinuousLinearMap.ext fun v => hu x v)
    fun x => ContinuousLinearMap.ext fun v => hl x v
  obtain ⟨δ', hδ, hδ'⟩ :=
    δ.exists_inverse (α' := NetIso.id A.net) (β' := NetIso.id B.net) rfl rfl
  obtain ⟨ε', hε, hε'⟩ :=
    ε.exists_inverse (α' := NetIso.id A.net) (β' := NetIso.id B.net) rfl rfl
  obtain ⟨l, hl'⟩ := Sector.exists_hom_of_halves (K := transportSector rfl rfl δ' ε' H.sector)
    A.isConformal B.isConformal D'.isDefect E'.isDefect
    (W.symm.toContinuousLinearEquiv : K.sector.space →L[ℂ] H.sector.space)
    (fun y => ContinuousLinearMap.ext fun v => W.injective <| (W.apply_symm_apply _).trans
      ((hu (δ'.hom _ y) (W.symm v)).trans (by rw [hδ' _ y, W.apply_symm_apply]; rfl)).symm)
    fun y => ContinuousLinearMap.ext fun v => W.injective <| (W.apply_symm_apply _).trans
      ((hl (ε'.hom _ y) (W.symm v)).trans (by rw [hε' _ y, W.apply_symm_apply]; rfl)).symm
  let f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D', E', K⟩ :=
    ⟨NetIso.id A.net, NetIso.id B.net, δ, ε, k.toCLM, k.comm_white, k.comm_black, k.comm_upper,
      k.comm_lower⟩
  let f' : (⟨A, B, D', E', K⟩ : SectorObj) ⟶ ⟨A, B, D, E, H⟩ :=
    ⟨NetIso.id A.net, NetIso.id B.net, δ', ε', l.toCLM, l.comm_white, l.comm_black, l.comm_upper,
      l.comm_lower⟩
  refine ⟨⟨f, f', SectorHom.ext rfl rfl hδ hε ?_, SectorHom.ext rfl rfl hδ' hε' ?_⟩, rfl, rfl,
    fun v => DFunLike.congr_fun hk v⟩
  · show l.toCLM ∘L k.toCLM = _
    rw [hl', hk]
    exact ContinuousLinearMap.ext W.symm_apply_apply
  · show k.toCLM ∘L l.toCLM = _
    rw [hl', hk]
    exact ContinuousLinearMap.ext W.apply_symm_apply

end FieldTheoryResults.ConformalNets

end
