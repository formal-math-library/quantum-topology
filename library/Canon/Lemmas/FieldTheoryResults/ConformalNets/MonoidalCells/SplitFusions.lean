/-
Split fusions from morphisms into tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.CompositeVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TransferTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalSplit

/-!
# Split fusions from morphisms into tensor products

A fusion that morphisms carry to one of which a comparison with tensor products is known is split,
by the identifications read through the morphisms.

## Main results

* `FieldTheoryResults.ConformalNets.interchange_of_values`: horizontal fusions.
* `FieldTheoryResults.ConformalNets.Operations.exists_slicesSplit_vertical`,
  `FieldTheoryResults.ConformalNets.Operations.slicesSplit_of_morphisms`: vertical fusions.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

/-- The identification of a tensor product of sectors turns the tensor product of two morphisms
into the tensor product of the two operators. -/
theorem space_tensorMap {H K H' K' : SectorObj} (f : H ⟶ H') (g : K ⟶ K')
    (v : (SectorObj.tensor H K).sector.sector.space) :
    SectorObj.space H' K' ((SectorObj.tensorMap f g).toCLM v) =
      map f.toCLM g.toCLM (SectorObj.space H K v) :=
  DFunLike.congr_fun (SectorObj.operator_ext (SectorObj.space H K)
    (S := (SectorObj.space H' K').toLinearIsometry.toContinuousLinearMap ∘L
      (SectorObj.tensorMap f g).toCLM)
    (T := map f.toCLM g.toCLM ∘L (SectorObj.space H K).toLinearIsometry.toContinuousLinearMap)
    fun ξ η => ((congrArg (SectorObj.space H' K') (SectorObj.tensorMap_apply f g ξ η)).trans
      (LinearIsometryEquiv.apply_symm_apply _ _)).trans (Eq.symm
        ((congrArg (map f.toCLM g.toCLM) (LinearIsometryEquiv.apply_symm_apply _ _)).trans
          (map_tensorVector _ _ _ _)))) v

/-- An identification through a morphism over the identity of the black net into a tensor product
of sectors intertwines the right actions of the gluing interval with those of the factors. -/
theorem firstBimodule_factor {A A' B B' : FiniteNet} {D E : Defect A B} {D' E' : Defect A' B'}
    {H : DefectSector D E} {H' : DefectSector D' E'}
    {Z : DefectSector (tensorDefect D D') (tensorDefect E E')}
    (f : (⟨_, _, _, _, Z⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (ht : f.tgt = NetIso.id (B.tensor B').net)
    {e : Z.sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.space H'.sector.space}
    (he : ∀ v, e v = tensorSpace H H' (f.toCLM v)) :
    (∀ z x, (B.tensorProduct B').iso gluingInterval z = leftFactor _ x → ∀ v,
        e ((Z.sector.firstBimodule.right z).unop v) =
          leftAmp (H.sector.firstBimodule.right x).unop (e v)) ∧
      ∀ z y, (B.tensorProduct B').iso gluingInterval z = rightFactor _ y → ∀ v,
        e ((Z.sector.firstBimodule.right z).unop v) =
          rightAmp (H'.sector.firstBimodule.right y).unop (e v) := by
  have key : ∀ J h z v, e (Z.sector.black J h z v) =
      tensorSpace H H' ((tensorSector H H').sector.black J h z (f.toCLM v)) := fun J h z v =>
    (he _).trans (congrArg (tensorSpace H H') ((DFunLike.congr_fun (f.comm_black J h z) v).trans
      (congrArg (fun q : NetIso _ _ => (tensorSector H H').sector.black J h (q.hom J z)
        (f.toCLM v)) ht)))
  have hU := SectorObj.isTensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩
  exact ⟨fun z x hz v => ((key _ _ _ v).trans ((hU.2.1 _ _ _ _).1 _
      ((B.tensorProduct B').map_left toGluingBlack z x hz))).trans (congrArg _ (he v).symm),
    fun z y hz v => ((key _ _ _ v).trans ((hU.2.1 _ _ _ _).2 _
      ((B.tensorProduct B').map_right toGluingBlack z y hz))).trans (congrArg _ (he v).symm)⟩

/-- A morphism over the identity of the black net carries vectors bounded for the gluing interval
to such vectors. -/
theorem exists_boundedVector_firstBimodule {A A' B : FiniteNet} {D E : Defect A B}
    {D' E' : Defect A' B} {H : DefectSector D E} {H' : DefectSector D' E'}
    {S : StandardForm (B.net.alg gluingInterval).alg}
    (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A', B, D', E', H'⟩) (ht : f.tgt = NetIso.id B.net)
    (ξ : S.boundedVectors H.sector.firstBimodule) :
    ∃ ξ' : S.boundedVectors H'.sector.firstBimodule, ∀ v, ξ'.1 v = f.toCLM (ξ.1 v) := by
  refine ⟨S.boundedVectorsComp (X := H.sector.firstBimodule) (X' := H'.sector.firstBimodule)
    f.toCLM (fun z => ?_) ξ, fun v => rfl⟩
  exact (f.comm_black _ _ _).trans (congrArg
    (fun q : NetIso _ _ => H'.sector.black _ isBlack_gluingBlack (q.hom _ _) ∘L f.toCLM) ht)

section FirstFactor

variable {A A' B B' : FiniteNet} {D E : Defect A B} {D' E' : Defect A' B'}
  {H H₁ : DefectSector D E} {H' H₁' : DefectSector D' E'}
  {Z Z₁ : DefectSector (tensorDefect D D') (tensorDefect E E')}
  {e : Z.sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.space H'.sector.space}
  {e₁ : Z₁.sector.space ≃ₗᵢ[ℂ] HilbertTensor H₁.sector.space H₁'.sector.space}

/-- Carried along morphisms over the identities of the black nets, an identification that
intertwines the right actions of the gluing interval with those of the factors is one. -/
theorem firstBimodule_factor_of_map
    (hl : ∀ z x, (B.tensorProduct B').iso gluingInterval z = leftFactor _ x → ∀ v,
      e₁ ((Z₁.sector.firstBimodule.right z).unop v) =
        leftAmp (H₁.sector.firstBimodule.right x).unop (e₁ v))
    (hr : ∀ z y, (B.tensorProduct B').iso gluingInterval z = rightFactor _ y → ∀ v,
      e₁ ((Z₁.sector.firstBimodule.right z).unop v) =
        rightAmp (H₁'.sector.firstBimodule.right y).unop (e₁ v))
    (f : (⟨_, _, _, _, Z⟩ : SectorObj) ⟶ ⟨_, _, _, _, Z₁⟩)
    (hf : f.tgt = NetIso.id (B.tensor B').net)
    (u : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, H₁⟩) (hu : u.tgt = NetIso.id B.net)
    (u' : (⟨A', B', D', E', H'⟩ : SectorObj) ⟶ ⟨A', B', D', E', H₁'⟩)
    (hu' : u'.tgt = NetIso.id B'.net)
    (hinj : Function.Injective (map u.toCLM u'.toCLM))
    (he : ∀ v, e₁ (f.toCLM v) = map u.toCLM u'.toCLM (e v)) :
    (∀ z x, (B.tensorProduct B').iso gluingInterval z = leftFactor _ x → ∀ v,
        e ((Z.sector.firstBimodule.right z).unop v) =
          leftAmp (H.sector.firstBimodule.right x).unop (e v)) ∧
      ∀ z y, (B.tensorProduct B').iso gluingInterval z = rightFactor _ y → ∀ v,
        e ((Z.sector.firstBimodule.right z).unop v) =
          rightAmp (H'.sector.firstBimodule.right y).unop (e v) := by
  have comm : ∀ {P Q : FiniteNet} {F G : Defect P Q} {K K₁ : DefectSector F G}
      (g : (⟨P, Q, F, G, K⟩ : SectorObj) ⟶ ⟨P, Q, F, G, K₁⟩), g.tgt = NetIso.id Q.net → ∀ z,
      g.toCLM ∘L (K.sector.firstBimodule.right z).unop =
        (K₁.sector.firstBimodule.right z).unop ∘L g.toCLM := fun {P Q F G K K₁} g hg z =>
    (g.comm_black _ _ _).trans (congrArg
      (fun q : NetIso _ _ => K₁.sector.black _ isBlack_gluingBlack (q.hom _ _) ∘L g.toCLM) hg)
  refine ⟨fun z x hz v => hinj ?_, fun z y hz v => hinj ?_⟩
  · refine (he _).symm.trans ((congrArg e₁ (DFunLike.congr_fun (comm f hf z) v)).trans
      ((hl z x hz _).trans ((congrArg _ (he v)).trans ?_)))
    exact (DFunLike.congr_fun (map_comp_leftAmp (comm u hu x)) (e v)).symm
  · refine (he _).symm.trans ((congrArg e₁ (DFunLike.congr_fun (comm f hf z) v)).trans
      ((hr z y hz _).trans ((congrArg _ (he v)).trans ?_)))
    exact (DFunLike.congr_fun (map_comp_rightAmp (comm u' hu' y)) (e v)).symm

end FirstFactor

section Values

variable {A B C A' B' C' : FiniteNet} {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C}
  {F₁ F₂ : Defect A C} {D₁' E₁' : Defect A' B'} {D₂' E₂' : Defect B' C'} {F₁' F₂' : Defect A' C'}
  {F₀ G₀ : Defect (A.tensor A') (C.tensor C')} {S : StandardForm (B.net.alg gluingInterval).alg}
  {S' : StandardForm (B'.net.alg gluingInterval).alg}
  {S₀ : StandardForm ((B.tensor B').net.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
  {φ' : BicolouredNet.Fusion D₁'.net D₂'.net F₁'.net}
  {ψ' : BicolouredNet.Fusion E₁'.net E₂'.net F₂'.net}
  {φ₀ : BicolouredNet.Fusion (tensorDefect D₁ D₁').net (tensorDefect D₂ D₂').net F₀.net}
  {ψ₀ : BicolouredNet.Fusion (tensorDefect E₁ E₁').net (tensorDefect E₂ E₂').net G₀.net}
  {H H₁ : DefectSector D₁ E₁} {K K₁ : DefectSector D₂ E₂} {L : DefectSector F₁ F₂}
  {H' H₁' : DefectSector D₁' E₁'} {K' K₁' : DefectSector D₂' E₂'} {L' : DefectSector F₁' F₂'}
  {H₀ H₂ : DefectSector (tensorDefect D₁ D₁') (tensorDefect E₁ E₁')}
  {K₀ K₂ : DefectSector (tensorDefect D₂ D₂') (tensorDefect E₂ E₂')}
  {L₀ L₁ : DefectSector F₀ G₀}
  {d : HorizontalFusion S φ ψ H.sector K.sector L.sector}
  {r : HorizontalFusion S φ ψ H₁.sector K₁.sector L.sector}
  {d' : HorizontalFusion S' φ' ψ' H'.sector K'.sector L'.sector}
  {r' : HorizontalFusion S' φ' ψ' H₁'.sector K₁'.sector L'.sector}
  {d₀ : HorizontalFusion S₀ φ₀ ψ₀ H₀.sector K₀.sector L₀.sector}
  {r₀ : HorizontalFusion S₀ φ₀ ψ₀ H₂.sector K₂.sector L₁.sector}
  {g : SectorHom ⟨A, B, D₁, E₁, H⟩ ⟨A, B, D₁, E₁, H₁⟩}
  {g' : SectorHom ⟨A', B', D₁', E₁', H'⟩ ⟨A', B', D₁', E₁', H₁'⟩}
  {g₀ : SectorHom ⟨_, _, _, _, H₀⟩ ⟨_, _, _, _, H₂⟩}
  {u : SectorHom ⟨B, C, D₂, E₂, K⟩ ⟨B, C, D₂, E₂, K₁⟩}
  {u' : SectorHom ⟨B', C', D₂', E₂', K'⟩ ⟨B', C', D₂', E₂', K₁'⟩}
  {u₀ : SectorHom ⟨_, _, _, _, K₀⟩ ⟨_, _, _, _, K₂⟩}
  {w : S₀.space ≃ₗᵢ[ℂ] HilbertTensor S.space S'.space}
  {eH : H₀.sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.space H'.sector.space}
  {eH₁ : H₂.sector.space ≃ₗᵢ[ℂ] HilbertTensor H₁.sector.space H₁'.sector.space}
  {eK : K₀.sector.space ≃ₗᵢ[ℂ] HilbertTensor K.sector.space K'.sector.space}
  {eK₁ : K₂.sector.space ≃ₗᵢ[ℂ] HilbertTensor K₁.sector.space K₁'.sector.space}
  {k : L₀.sector.space →L[ℂ] L₁.sector.space}
  {T : L₁.sector.space →L[ℂ] (tensorSector L L').sector.space}

/-- **A fusion carried to one of which a comparison with a tensor product is known is split**,
when the maps of both factors split. -/
theorem interchange_of_values (hg : g.tgt = NetIso.id B.net) (hg' : g'.tgt = NetIso.id B'.net)
    (hg₀ : g₀.tgt = NetIso.id (B.tensor B').net) (hu : u.src = NetIso.id B.net)
    (hu' : u'.src = NetIso.id B'.net) (hu₀ : u₀.src = NetIso.id (B.tensor B').net)
    (hd : IsHorizontalValue d r g u (ContinuousLinearMap.id ℂ _))
    (hd' : IsHorizontalValue d' r' g' u' (ContinuousLinearMap.id ℂ _))
    (hd₀ : IsHorizontalValue d₀ r₀ g₀ u₀ k)
    (hH : ∀ v, eH₁ (g₀.toCLM v) = map g.toCLM g'.toCLM (eH v))
    (hK : ∀ η₁ η₂, u₀.toCLM (eK.symm (tensorVector η₁ η₂)) =
      eK₁.symm (tensorVector (u.toCLM η₁) (u'.toCLM η₂)))
    (hT : ∀ (ξ₁ : S.boundedVectors H₁.sector.firstBimodule)
      (ξ₂ : S'.boundedVectors H₁'.sector.firstBimodule)
      (ξ : S₀.boundedVectors H₂.sector.firstBimodule) η₁ η₂,
      (∀ v, eH₁ (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v)) →
        tensorSpace L L' (T (r₀.iso (r₀.product.tmul ξ (eK₁.symm (tensorVector η₁ η₂))))) =
          tensorVector (r.iso (r.product.tmul ξ₁ η₁)) (r'.iso (r'.product.tmul ξ₂ η₂)))
    (ξ₁ : S.boundedVectors H.sector.firstBimodule)
    (ξ₂ : S'.boundedVectors H'.sector.firstBimodule)
    (ξ : S₀.boundedVectors H₀.sector.firstBimodule) (η₁ : K.sector.space) (η₂ : K'.sector.space)
    (hξ : ∀ v, eH (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v)) :
    tensorSpace L L' (T (k (d₀.iso (d₀.product.tmul ξ (eK.symm (tensorVector η₁ η₂)))))) =
      tensorVector (d.iso (d.product.tmul ξ₁ η₁)) (d'.iso (d'.product.tmul ξ₂ η₂)) := by
  obtain ⟨ζ₁, hζ₁⟩ := exists_boundedVector_firstBimodule g hg ξ₁
  obtain ⟨ζ₂, hζ₂⟩ := exists_boundedVector_firstBimodule g' hg' ξ₂
  obtain ⟨ζ, hζ⟩ := exists_boundedVector_firstBimodule g₀ hg₀ ξ
  have h₁ := hd.apply_of_src hu ξ₁ ζ₁ η₁ hζ₁
  have h₂ := hd'.apply_of_src hu' ξ₂ ζ₂ η₂ hζ₂
  have h₀ := (hd₀.apply_of_src hu₀ ξ ζ (eK.symm (tensorVector η₁ η₂)) hζ).trans
    (congrArg (fun z => r₀.iso (r₀.product.tmul ζ z)) (hK η₁ η₂))
  refine (congrArg (fun z => tensorSpace L L' (T z)) h₀).trans ?_
  refine (hT ζ₁ ζ₂ ζ _ _ fun x => ?_).trans (congrArg₂ tensorVector h₁ h₂).symm
  rw [show ζ₁.1 = g.toCLM ∘L ξ₁.1 from ContinuousLinearMap.ext hζ₁,
    show ζ₂.1 = g'.toCLM ∘L ξ₂.1 from ContinuousLinearMap.ext hζ₂]
  exact (congrArg eH₁ (hζ x)).trans ((hH _).trans ((congrArg (map g.toCLM g'.toCLM) (hξ x)).trans
    (DFunLike.congr_fun (HilbertTensor.map_comp g.toCLM ξ₁.1 g'.toCLM ξ₂.1) (w x)).symm))

end Values

namespace Operations

variable {O : Operations}

/-- A vertical fusion carried by two morphisms with one middle defect to one of tensor products is
split. -/
theorem slicesSplit_of_morphisms {P Q P' Q' : FiniteNet} {F G K : Defect P Q}
    {F' G' K' : Defect P' Q'} {F₀ G₀ K₀ : Defect (P.tensor P') (Q.tensor Q')}
    {L : DefectSector F₀ G₀} {N : DefectSector G₀ K₀} {L₁ : DefectSector F G}
    {L₂ : DefectSector F' G'} {N₁ : DefectSector G K} {N₂ : DefectSector G' K'}
    (c : (⟨_, _, G₀⟩ : DefectObj) ⟶ DefectObj.tensor ⟨P, Q, G⟩ ⟨P', Q', G'⟩)
    {s : (⟨_, _, F₀, G₀, L⟩ : SectorObj) ⟶ ⟨_, _, _, _, tensorSector L₁ L₂⟩}
    (hs : lowerFunctor.map s = c)
    {t : (⟨_, _, G₀, K₀, N⟩ : SectorObj) ⟶ ⟨_, _, _, _, tensorSector N₁ N₂⟩}
    (ht : upperFunctor.map t = c)
    {eL : L.sector.space ≃ₗᵢ[ℂ] HilbertTensor L₁.sector.space L₂.sector.space}
    (heL : ∀ x, eL x = tensorSpace L₁ L₂ (s.toCLM x))
    {eN : N.sector.space ≃ₗᵢ[ℂ] HilbertTensor N₁.sector.space N₂.sector.space}
    (heN : ∀ x, eN x = tensorSpace N₁ N₂ (t.toCLM x))
    {W : (O.standard G₀).space ≃ₗᵢ[ℂ] (O.standard (tensorDefect G G')).space}
    (hW : IsCanonicalUnitary (O.standard G₀) (O.standard (tensorDefect G G')) 
      (c.iso.hom BiInterval.standard)
      W)
    {eZ : (O.vacuum G₀).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vacuum G).sector.space (O.vacuum G').sector.space}
    (hu : ∀ v, eZ (O.vacuumIso G₀ v) =
      map (O.vacuumIso G : (O.standard G).space →L[ℂ] (O.vacuum G).sector.space)
        (O.vacuumIso G' : (O.standard G').space →L[ℂ] (O.vacuum G').sector.space)
        (O.tensorStandardIso ⟨P, Q, G⟩ ⟨P', Q', G'⟩ (W v)))
    {Θ : (O.vertical (tensorSector L₁ L₂) (tensorSector N₁ N₂)).sector.space →L[ℂ]
      (tensorSector (O.vertical L₁ N₁) (O.vertical L₂ N₂)).sector.space}
    (hΘ : O.IsVerticalSplit L₁ N₁ L₂ N₂ Θ)
    {k : (O.vertical L N).sector.space →L[ℂ]
      (O.vertical (tensorSector L₁ L₂) (tensorSector N₁ N₂)).sector.space}
    (hk : O.IsVerticalValue s t k) :
    SlicesSplit (O.verticalFusion L₁ N₁) (O.verticalFusion L₂ N₂) (O.verticalFusion L N)
      (O.vacuumIso G) (O.vacuumIso G') (O.vacuumIso G₀) eL eN
      ((tensorSpace (O.vertical L₁ N₁) (O.vertical L₂ N₂)).toLinearIsometry.toContinuousLinearMap
        ∘L Θ ∘L k) eZ := by
  have hs' : (SectorHom.lower s).hom BiInterval.standard = c.iso.hom BiInterval.standard :=
    congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard) hs
  obtain ⟨W', hF⟩ := hk
  obtain rfl := hW.unique (c.iso.bijective BiInterval.standard)
    ((congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard) ht) ▸
      hF.isCanonicalUnitary)
  obtain ⟨hl, hr⟩ := right_factor_of_morphism (Z := ⟨_, _, F₀, G₀, L⟩)
    (H := ⟨P, Q, F, G, L₁⟩) (H' := ⟨P', Q', F', G', L₂⟩) (eZ := eL)
    (σ := c.iso.hom BiInterval.standard) s
    heL fun z => congr_elements z hs'
  intro T₁ T₂ T W₁ W₂ W'' h₁ h₂ h₃ hT
  refine slicesSplit_of_interchange
    (eV := (tensorSpace (O.vertical L₁ N₁)
      (O.vertical L₂ N₂)).toLinearIsometry.toContinuousLinearMap ∘L Θ ∘L k)
    (e := ((DefectObj.tensorProduct ⟨P, Q, G⟩ ⟨P', Q', G'⟩).iso BiInterval.standard).comp
      (c.iso.hom BiInterval.standard))
    (((DefectObj.tensorProduct _ _).bijective BiInterval.standard).comp
      (c.iso.bijective BiInterval.standard))
    ((O.isTensorStandard_tensorStandardIso _ _).isTensorSplit.comp hW) hl hr hu
    (fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_) h₁ h₂ h₃ hT
  show tensorSpace (O.vertical L₁ N₁) (O.vertical L₂ N₂) (Θ (k _)) = _
  refine interchange_comp_fused
    (R₁ := (O.verticalFusion L₁ N₁).product) (R₂ := (O.verticalFusion L₂ N₂).product)
    (R := (O.verticalFusion L N).product)
    (R' := (O.verticalFusion (tensorSector L₁ L₂) (tensorSector N₁ N₂)).product)
    (i₁ := (O.verticalFusion L₁ N₁).iso) (i₂ := (O.verticalFusion L₂ N₂).iso)
    (i := (O.verticalFusion L N).iso)
    (i' := (O.verticalFusion (tensorSector L₁ L₂) (tensorSector N₁ N₂)).iso)
    (W := tensorSpace (O.vertical L₁ N₁) (O.vertical L₂ N₂)) (Θ := Θ) (F := k)
    (w' := O.tensorStandardIso ⟨P, Q, G⟩ ⟨P', Q', G'⟩) (U' := tensorSpace L₁ L₂)
    (V' := tensorSpace N₁ N₂) (U := eL) (V := eN) ?_ hF
    (fun _ => rfl) (fun x => (heL x).symm) (fun y => (heN y).symm) ξ₁ ξ₂ ξ η₁ η₂ hξ
  exact hΘ

/-- The vertical composite of tensor products is split as a tensor product of composites. -/
theorem exists_slicesSplit_vertical {A B A' B' : FiniteNet} {D E F : Defect A B}
    {D' E' F' : Defect A' B'} {H : DefectSector D E} {K : DefectSector E F}
    {H' : DefectSector D' E'} {K' : DefectSector E' F'}
    {Θ : (O.vertical (tensorSector H H') (tensorSector K K')).sector.space →L[ℂ]
      (tensorSector (O.vertical H K) (O.vertical H' K')).sector.space}
    (hΘ : O.IsVerticalSplit H K H' K' Θ) :
    ∃ eV : (O.vertical (tensorSector H H') (tensorSector K K')).sector.space ≃ₗᵢ[ℂ]
        HilbertTensor (O.vertical H K).sector.space (O.vertical H' K').sector.space,
      (∀ v, eV v = tensorSpace (O.vertical H K) (O.vertical H' K') (Θ v)) ∧
      SlicesSplit (O.verticalFusion H K) (O.verticalFusion H' K')
        (O.verticalFusion (tensorSector H H') (tensorSector K K')) (O.vacuumIso E)
        (O.vacuumIso E') (O.vacuumIso (tensorDefect E E')) (tensorSpace H H') (tensorSpace K K')
        (eV : (O.vertical (tensorSector H H') (tensorSector K K')).sector.space →L[ℂ] _)
        (O.vacuumTensorSpace ⟨A, B, E⟩ ⟨A', B', E'⟩) := by
  obtain ⟨eV, heV⟩ := O.exists_unitary_verticalSplit hΘ
  have hT := SectorObj.isTensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩
  refine ⟨eV, heV, ?_⟩
  intro T₁ T₂ T W₁ W₂ W
  exact slicesSplit_of_interchange
    ((DefectObj.tensorProduct ⟨A, B, E⟩ ⟨A', B', E'⟩).bijective BiInterval.standard)
    (O.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩).isTensorSplit
    (fun _ _ hz v => hT.right_leftFactor hz v) (fun _ _ hz v => hT.right_rightFactor hz v)
    (vacuumTensorSpace_vacuumIso ⟨A, B, E⟩ ⟨A', B', E'⟩)
    fun ξ₁ ξ₂ ξ η₁ η₂ hξ => (heV _).trans (hΘ ξ₁ ξ₂ ξ η₁ η₂ hξ)

end Operations

end FieldTheoryResults.ConformalNets

end
