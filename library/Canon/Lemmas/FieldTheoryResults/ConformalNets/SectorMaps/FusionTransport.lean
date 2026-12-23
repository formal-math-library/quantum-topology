/-
Horizontal fusions along isomorphisms of their factors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Horizontal
import Canon.Lemmas.VonNeumann.AdjunctionTransport

/-!
# Replacing a factor of a horizontal fusion

A horizontal fusion of `H` and `K` is also one of `H` and of any sector isomorphic to `K` by a
unitary over the identities, and likewise for `H`. The identity of the fused space is then the
value of the two fusions on the isomorphism and on its inverse.

## Main results

* `FieldTheoryResults.ConformalNets.exists_fusion_congrFirst`,
  `FieldTheoryResults.ConformalNets.exists_fusion_congrSecond`: the fusion with a replaced factor.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B C : FiniteNet} {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C} {F₁ F₂ : Defect A C}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
  {H H' : DefectSector D₁ E₁} {K K' : DefectSector D₂ E₂} {L : DefectSector F₁ F₂}

/-- An identity map of the fused space is fused from two maps over the identity of the middle
net. -/
theorem isHorizontalValue_of_tmul {c : HorizontalFusion S φ ψ H.sector K.sector L.sector}
    {d : HorizontalFusion S φ ψ H'.sector K'.sector L.sector}
    {f : SectorHom ⟨A, B, D₁, E₁, H⟩ ⟨A, B, D₁, E₁, H'⟩}
    {g : SectorHom ⟨B, C, D₂, E₂, K⟩ ⟨B, C, D₂, E₂, K'⟩} (ht : f.tgt = g.src)
    (hs : g.src = NetIso.id B.net)
    (h : ∀ (ξ : S.boundedVectors H.sector.firstBimodule)
      (ξ' : S.boundedVectors H'.sector.firstBimodule) η, (∀ v, ξ'.1 v = f.toCLM (ξ.1 v)) →
      d.iso (d.product.tmul ξ' (g.toCLM η)) = c.iso (c.product.tmul ξ η)) :
    IsHorizontalValue c d f g (ContinuousLinearMap.id ℂ L.sector.space) := by
  refine ⟨LinearIsometryEquiv.refl ℂ _, g.src.bijective gluingInterval, ?_,
    f.comm_first g.src ht, g.comm_second, fun ξ ξ' η e => ?_⟩
  · rw [hs]
    exact isCanonicalUnitary_id S
  · exact (congrArg d.iso.symm (h ξ ξ' η e).symm).trans (d.iso.symm_apply_apply _)

/-- **The second factor of a horizontal fusion can be replaced by an isomorphic one.** -/
theorem exists_fusion_congrSecond (c : HorizontalFusion S φ ψ H.sector K.sector L.sector)
    (e : (⟨B, C, D₂, E₂, K⟩ : SectorObj) ≅ ⟨B, C, D₂, E₂, K'⟩)
    (hu : SectorObj.upperFunctor.map e.hom = 𝟙 (⟨B, C, D₂⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨B, C, E₂⟩ : DefectObj))
    (W : K.sector.space ≃ₗᵢ[ℂ] K'.sector.space) (hW : ∀ v, SectorHom.toCLM e.hom v = W v) :
    ∃ c' : HorizontalFusion S φ ψ H.sector K'.sector L.sector,
      IsHorizontalValue c c' (SectorHom.id ⟨A, B, D₁, E₁, H⟩) e.hom
          (ContinuousLinearMap.id ℂ L.sector.space) ∧
        IsHorizontalValue c' c (SectorHom.id ⟨A, B, D₁, E₁, H⟩) e.inv
          (ContinuousLinearMap.id ℂ L.sector.space) := by
  have hs : (SectorHom.src e.hom) = NetIso.id B.net := (congrArg DefectHom.src hu :)
  have hinv : ∀ v, SectorHom.toCLM e.inv v = W.symm v := fun v => W.injective <|
    (hW _).symm.trans <| (DFunLike.congr_fun (congrArg SectorHom.toCLM e.inv_hom_id) v).trans
      (W.apply_symm_apply v).symm
  have hs' : (SectorHom.src e.inv) = NetIso.id B.net := by
    have h : (SectorHom.src e.inv).comp (SectorHom.src e.hom) = NetIso.id B.net :=
      congrArg SectorHom.src e.inv_hom_id
    rw [hs] at h
    exact h
  have hcl : ∀ n v, W (K.sector.secondBimodule.left n v) =
      K'.sector.secondBimodule.left n (W v) := fun n v => by
    refine (hW _).symm.trans ((DFunLike.congr_fun
      (SectorHom.comm_second e.hom n) v).trans ?_)
    rw [hs]
    exact congrArg (K'.sector.secondBimodule.left n) (hW v)
  have hup : ∀ I h z v, W (K.sector.upper I h z v) = K'.sector.upper I h z (W v) :=
    fun I h z v => (hW _).symm.trans <| (DFunLike.congr_fun
      (SectorHom.comm_upper e.hom I h z) v).trans <| congr_arg₂ (fun y w => K'.sector.upper I h y w)
        (congrArg (fun q : DefectHom _ _ => q.iso.hom I z) hu :) (hW v)
  have hlo : ∀ I h z v, W (K.sector.lower I h z v) = K'.sector.lower I h z (W v) :=
    fun I h z v => (hW _).symm.trans <| (DFunLike.congr_fun
      (SectorHom.comm_lower e.hom I h z) v).trans <| congr_arg₂ (fun y w => K'.sector.lower I h y w)
        (congrArg (fun q : DefectHom _ _ => q.iso.hom I z) hl :) (hW v)
  have hsymm : ∀ {a : K.sector.space →L[ℂ] K.sector.space}
      {b : K'.sector.space →L[ℂ] K'.sector.space}, (∀ v, W (a v) = b (W v)) →
      ∀ η, a (W.symm η) = W.symm (b η) := fun {a b} hab η =>
    W.injective <| ((hab _).trans (congrArg b (W.apply_symm_apply η))).trans
      (W.apply_symm_apply _).symm
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c.isHorizontalFusionUnitary.halves
  let R := c.product.congrSecond (Y' := K'.sector.secondBimodule) W hcl (fun z v => hlo _ _ _ v)
  let c' : HorizontalFusion S φ ψ H.sector K'.sector L.sector :=
    ⟨R, c.iso, isHorizontalFusionUnitary_of_halves
      ⟨fun x ξ ξ' η he => h₁ x ξ ξ' (W.symm η) he,
        fun y ξ η => (h₂ y ξ (W.symm η)).trans
          (congrArg (c.product.tmul ξ) (hsymm (hup _ _ y) η)),
        fun x ξ ξ' η he => h₃ x ξ ξ' (W.symm η) he,
        fun y ξ η => (h₄ y ξ (W.symm η)).trans
          (congrArg (c.product.tmul ξ) (hsymm (hlo _ _ y) η))⟩
      A.isConformal C.isConformal D₁.isDefect D₂.isDefect E₁.isDefect E₂.isDefect⟩
  refine ⟨c', isHorizontalValue_of_tmul hs.symm hs fun ξ ξ' η hξ => ?_,
    isHorizontalValue_of_tmul hs'.symm hs' fun ξ ξ' η hξ => ?_⟩
  · rw [show ξ' = ξ from Subtype.ext (ContinuousLinearMap.ext hξ)]
    exact congrArg (fun w => c.iso (c.product.tmul ξ w))
      ((congrArg W.symm (hW η)).trans (W.symm_apply_apply η))
  · rw [show ξ' = ξ from Subtype.ext (ContinuousLinearMap.ext hξ)]
    exact congrArg (fun w => c.iso (c.product.tmul ξ w)) (hinv η)

/-- **The first factor of a horizontal fusion can be replaced by an isomorphic one.** -/
theorem exists_fusion_congrFirst (c : HorizontalFusion S φ ψ H.sector K.sector L.sector)
    (e : (⟨A, B, D₁, E₁, H⟩ : SectorObj) ≅ ⟨A, B, D₁, E₁, H'⟩)
    (hu : SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, B, D₁⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, B, E₁⟩ : DefectObj))
    (W : H.sector.space ≃ₗᵢ[ℂ] H'.sector.space) (hW : ∀ v, SectorHom.toCLM e.hom v = W v) :
    ∃ c' : HorizontalFusion S φ ψ H'.sector K.sector L.sector,
      IsHorizontalValue c c' e.hom (SectorHom.id ⟨B, C, D₂, E₂, K⟩)
          (ContinuousLinearMap.id ℂ L.sector.space) ∧
        IsHorizontalValue c' c e.inv (SectorHom.id ⟨B, C, D₂, E₂, K⟩)
          (ContinuousLinearMap.id ℂ L.sector.space) := by
  have ht : (SectorHom.tgt e.hom) = NetIso.id B.net := (congrArg DefectHom.tgt hu :)
  have ht' : (SectorHom.tgt e.inv) = NetIso.id B.net := by
    have h : (SectorHom.tgt e.inv).comp (SectorHom.tgt e.hom) = NetIso.id B.net :=
      congrArg SectorHom.tgt e.inv_hom_id
    rw [ht] at h
    exact h
  have hinv : ∀ v, SectorHom.toCLM e.inv v = W.symm v := fun v => W.injective <|
    (hW _).symm.trans <| (DFunLike.congr_fun (congrArg SectorHom.toCLM e.inv_hom_id) v).trans
      (W.apply_symm_apply v).symm
  have hup : ∀ I h z v, W (H.sector.upper I h z v) = H'.sector.upper I h z (W v) :=
    fun I h z v => (hW _).symm.trans <| (DFunLike.congr_fun
      (SectorHom.comm_upper e.hom I h z) v).trans <| congr_arg₂ (fun y w => H'.sector.upper I h y w)
        (congrArg (fun q : DefectHom _ _ => q.iso.hom I z) hu :) (hW v)
  have hlo : ∀ I h z v, W (H.sector.lower I h z v) = H'.sector.lower I h z (W v) :=
    fun I h z v => (hW _).symm.trans <| (DFunLike.congr_fun
      (SectorHom.comm_lower e.hom I h z) v).trans <| congr_arg₂ (fun y w => H'.sector.lower I h y w)
        (congrArg (fun q : DefectHom _ _ => q.iso.hom I z) hl :) (hW v)
  have hcr : ∀ n v, W ((H.sector.firstBimodule.right n).unop v) =
      (H'.sector.firstBimodule.right n).unop (W v) := fun n v =>
    (hW _).symm.trans <| (DFunLike.congr_fun
      (SectorHom.comm_first e.hom (NetIso.id B.net) ht n) v).trans <|
        congrArg (H'.sector.firstBimodule.right n).unop (hW v)
  let R := c.product.congrFirst (X' := H'.sector.firstBimodule) W (fun m v => hup _ _ m v) hcr
  let back (ξ : S.boundedVectors H'.sector.firstBimodule) :
      S.boundedVectors H.sector.firstBimodule :=
    ⟨(W.symm : H'.sector.space →L[ℂ] H.sector.space) ∘L ξ.1, mem_boundedVectors.2 fun y =>
      ContinuousLinearMap.ext fun v => W.injective <| (W.apply_symm_apply _).trans <|
        (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) v).trans <| Eq.symm <|
          (hcr _ _).trans (congrArg (H'.sector.firstBimodule.right y).unop (W.apply_symm_apply _))⟩
  have hback : ∀ {a : H.sector.space →L[ℂ] H.sector.space}
      {b : H'.sector.space →L[ℂ] H'.sector.space}, (∀ v, W (a v) = b (W v)) →
      ∀ ξ ξ' : S.boundedVectors H'.sector.firstBimodule,
        (ξ'.1 : S.space →L[ℂ] H'.sector.space) = b ∘L ξ.1 →
        ((back ξ').1 : S.space →L[ℂ] H.sector.space) = a ∘L (back ξ).1 := fun {a b} hab ξ ξ' he =>
    ContinuousLinearMap.ext fun v => W.injective <| (W.apply_symm_apply _).trans <|
      (DFunLike.congr_fun he v).trans <| Eq.symm <|
        (hab _).trans (congrArg b (W.apply_symm_apply _))
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c.isHorizontalFusionUnitary.halves
  let c' : HorizontalFusion S φ ψ H'.sector K.sector L.sector :=
    ⟨R, c.iso, isHorizontalFusionUnitary_of_halves
      ⟨fun x ξ ξ' η he => h₁ x (back ξ) (back ξ') η (hback (hup _ _ x) ξ ξ' he),
        fun y ξ η => h₂ y (back ξ) η,
        fun x ξ ξ' η he => h₃ x (back ξ) (back ξ') η (hback (hlo _ _ x) ξ ξ' he),
        fun y ξ η => h₄ y (back ξ) η⟩
      A.isConformal C.isConformal D₁.isDefect D₂.isDefect E₁.isDefect E₂.isDefect⟩
  refine ⟨c', isHorizontalValue_of_tmul ht rfl fun ξ ξ' η hξ => ?_,
    isHorizontalValue_of_tmul ht' rfl fun ξ ξ' η hξ => ?_⟩
  · exact congrArg (fun q => c.iso (c.product.tmul q η)) (Subtype.ext <|
      ContinuousLinearMap.ext fun v => ((congrArg W.symm ((hξ v).trans (hW _))).trans
        (W.symm_apply_apply _) :))
  · exact congrArg (fun q => c.iso (c.product.tmul q η)) (Subtype.ext <|
      ContinuousLinearMap.ext fun v => ((hξ v).trans (hinv _) :))

end FieldTheoryResults.ConformalNets

end
