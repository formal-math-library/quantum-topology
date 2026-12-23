/-
The switch at tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.SwitchHalves

/-!
# The switch at tensor products

The horizontal fusion of two tensor products of sectors is the tensor product of the horizontal
fusions, over the comparisons of composites. As each half of the switch respects this comparison
when the presentations split, the switch at tensor products is the tensor product of the switches.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.switchIso_tensor`: the statement.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable {O : Operations} (M : O.MiddleSplitting) {A B C A' B' C' : FiniteNet}
  {D D₂ : Defect A B} {E E₂ : Defect B C} {D' D₂' : Defect A' B'} {E' E₂' : Defect B' C'}
  {H : DefectSector D D₂} {K : DefectSector E E₂} {H' : DefectSector D' D₂'}
  {K' : DefectSector E' E₂'} {Z : DefectSector (O.comp D E) (O.comp D₂ E₂)}
  {Z' : DefectSector (O.comp D' E') (O.comp D₂' E₂')}
  {Z'' : DefectSector (O.comp (tensorDefect D D') (tensorDefect E E'))
    (O.comp (tensorDefect D₂ D₂') (tensorDefect E₂ E₂'))}

/-- **A horizontal fusion of tensor products of sectors is the tensor product of the fusions**,
by a morphism over the comparisons of composites. -/
theorem exists_splitFusion
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D₂ E₂) H.sector K.sector Z.sector)
    (c' : HorizontalFusion (O.middle B') (O.fusion D' E') (O.fusion D₂' E₂') H'.sector K'.sector
      Z'.sector)
    (c'' : HorizontalFusion (O.middle (B.tensor B'))
      (O.fusion (tensorDefect D D') (tensorDefect E E'))
      (O.fusion (tensorDefect D₂ D₂') (tensorDefect E₂ E₂')) (tensorSector H H').sector
      (tensorSector K K').sector Z''.sector) :
    ∃ k : (⟨_, _, _, _, Z''⟩ : SectorObj) ⟶ ⟨_, _, _, _, tensorSector Z Z'⟩,
      upperFunctor.map k = O.splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) (X' := ⟨A', B', D'⟩)
          (Y' := ⟨B', C', E'⟩) rfl rfl ∧
        lowerFunctor.map k = O.splitTensor (X := ⟨A, B, D₂⟩) (Y := ⟨B, C, E₂⟩)
          (X' := ⟨A', B', D₂'⟩) (Y' := ⟨B', C', E₂'⟩) rfl rfl ∧
        IsHorizontalInterchange c c' c'' (M.iso B B') (tensorSpace H H') (tensorSpace K K')
          (tensorSpace Z Z') k.toCLM := by
  have hU := SectorObj.isTensor ⟨A, B, D, D₂, H⟩ ⟨A', B', D', D₂', H'⟩
  have hV := SectorObj.isTensor ⟨B, C, E, E₂, K⟩ ⟨B', C', E', E₂', K'⟩
  have hW := SectorObj.isTensor ⟨A, C, _, _, Z⟩ ⟨A', C', _, _, Z'⟩
  have hw := M.isTensorSplit B B'
  obtain ⟨u, hu⟩ := exists_unitary_isHorizontalInterchange hU hV hw (tensorSpace Z Z') c c' c''
  let a := O.splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) (X' := ⟨A', B', D'⟩)
    (Y' := ⟨B', C', E'⟩) rfl rfl
  let b := O.splitTensor (X := ⟨A, B, D₂⟩) (Y := ⟨B, C, E₂⟩) (X' := ⟨A', B', D₂'⟩)
    (Y' := ⟨B', C', E₂'⟩) rfl rfl
  have hs : a.src = b.src :=
    (O.splitTensor_src (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) (X' := ⟨A', B', D'⟩)
      (Y' := ⟨B', C', E'⟩) rfl rfl).trans (O.splitTensor_src (X := ⟨A, B, D₂⟩)
        (Y := ⟨B, C, E₂⟩) (X' := ⟨A', B', D₂'⟩) (Y' := ⟨B', C', E₂'⟩) rfl rfl).symm
  have ht : a.tgt = b.tgt :=
    (O.splitTensor_tgt (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) (X' := ⟨A', B', D'⟩)
      (Y' := ⟨B', C', E'⟩) rfl rfl).trans (O.splitTensor_tgt (X := ⟨A, B, D₂⟩)
        (Y := ⟨B, C, E₂⟩) (X' := ⟨A', B', D₂'⟩) (Y' := ⟨B', C', E₂'⟩) rfl rfl).symm
  let ε : DefectIsoOver a.src a.tgt _ _ :=
    ⟨b.iso.hom, b.iso.bijective, b.iso.natural,
      fun q x => by rw [hs]; exact b.iso.natural_white q x,
      fun q x => by rw [ht]; exact b.iso.natural_black q x⟩
  obtain ⟨k, k₁, k₂, k₃, k₄, hk⟩ := exists_sectorHom_of_bimodule
    (H := ⟨_, _, _, _, Z''⟩) (K := ⟨_, _, _, _, tensorSector Z Z'⟩) a.iso ε
    u.toContinuousLinearEquiv.toContinuousLinearMap
    (hu.comp_upper hU hV hW hw (κ := a.iso.hom BiInterval.standard)
      (O.isTensorMap_splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) (X' := ⟨A', B', D'⟩)
        (Y' := ⟨B', C', E'⟩) rfl rfl BiInterval.standard).1
      (O.isTensorMap_splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) (X' := ⟨A', B', D'⟩)
        (Y' := ⟨B', C', E'⟩) rfl rfl BiInterval.standard).2)
    (fun y => (hu.comp_lower hU hV hW hw (κ := b.iso.hom BiInterval.standard.reverse)
      (O.isTensorMap_splitTensor (X := ⟨A, B, D₂⟩) (Y := ⟨B, C, E₂⟩) (X' := ⟨A', B', D₂'⟩)
        (Y' := ⟨B', C', E₂'⟩) rfl rfl BiInterval.standard.reverse).1
      (O.isTensorMap_splitTensor (X := ⟨A, B, D₂⟩) (Y := ⟨B, C, E₂⟩) (X' := ⟨A', B', D₂'⟩)
        (Y' := ⟨B', C', E₂'⟩) rfl rfl BiInterval.standard.reverse).2 _).trans
      (congrArg (fun T => T ∘L _) (congrArg _ (b.iso.natural BiInterval.standard.flip y))))
  exact ⟨k, DefectHom.ext k₁ k₂ k₃, DefectHom.ext (k₁.trans hs) (k₂.trans ht) k₄, hk ▸ hu⟩

variable {M} {p₀ : O.VacuumPresentation D₂ E} {p₀' : O.VacuumPresentation D₂' E'}
  {pT₀ : O.VacuumPresentation (tensorDefect D₂ D₂') (tensorDefect E E')}
  {p₁ : O.VacuumPresentation D E₂} {p₁' : O.VacuumPresentation D' E₂'}
  {pT₁ : O.VacuumPresentation (tensorDefect D D') (tensorDefect E₂ E₂')}

/-- Two equations through a common comparison give one for composites with inverses. -/
theorem comp_eq_of_halves {C : Type*} [Category* C] {X₀ X₁ X₂ T₀ T₁ T₂ P Q : C} (f : X₀ ≅ X₁)
    (g : X₀ ≅ X₂) {F : T₀ ⟶ T₁} {G : T₀ ⟶ T₂} (S : T₁ ⟶ T₂) (hFS : F ≫ S = G) (n : X₀ ⟶ T₀)
    {k : X₁ ⟶ P} {θ : P ⟶ T₁} {k' : X₂ ⟶ Q} {θ' : Q ⟶ T₂} (h : n ≫ F = f.hom ≫ k ≫ θ)
    (h' : n ≫ G = g.hom ≫ k' ≫ θ') : k ≫ θ ≫ S = (f.symm ≪≫ g).hom ≫ k' ≫ θ' := by
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.eq_inv_comp, ← reassoc_of% h, hFS, h']

/-- **The switch at tensor products**: when the presentations split, it is the tensor product of
the two, through morphisms with the values and defects of the comparisons. -/
theorem switchIso_tensor (hp₀ : O.IsTensorPresentation M p₀ p₀' pT₀)
    (hp₁ : O.IsTensorPresentation M p₁ p₁' pT₁)
    (k₁ : (⟨_, _, _, _, O.vertical (O.whiskerRight (tensorSector H H') (tensorDefect E E'))
        (O.whiskerLeft (tensorDefect D₂ D₂') (tensorSector K K'))⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.vertical (tensorSector (O.whiskerRight H E) (O.whiskerRight H' E'))
        (tensorSector (O.whiskerLeft D₂ K) (O.whiskerLeft D₂' K'))⟩)
    (u₁ : upperFunctor.map k₁ = upperFunctor.map (splitRight M E E' H H'))
    (l₁ : lowerFunctor.map k₁ = lowerFunctor.map (splitLeft M D₂ D₂' K K'))
    (hk₁ : O.IsVerticalValue (splitRight M E E' H H') (splitLeft M D₂ D₂' K K') k₁.toCLM)
    (Θ₁ : (⟨_, _, _, _, O.vertical (tensorSector (O.whiskerRight H E) (O.whiskerRight H' E'))
        (tensorSector (O.whiskerLeft D₂ K) (O.whiskerLeft D₂' K'))⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerLeft D₂ K)⟩
        ⟨A', C', _, _, O.vertical (O.whiskerRight H' E') (O.whiskerLeft D₂' K')⟩)
    (su₁ : upperFunctor.map Θ₁ = 𝟙 _) (sl₁ : lowerFunctor.map Θ₁ = 𝟙 _)
    (hΘ₁ : O.IsVerticalSplit (O.whiskerRight H E) (O.whiskerLeft D₂ K) (O.whiskerRight H' E')
      (O.whiskerLeft D₂' K') Θ₁.toCLM)
    (k₂ : (⟨_, _, _, _, O.vertical (O.whiskerLeft (tensorDefect D D') (tensorSector K K'))
        (O.whiskerRight (tensorSector H H') (tensorDefect E₂ E₂'))⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.vertical (tensorSector (O.whiskerLeft D K) (O.whiskerLeft D' K'))
        (tensorSector (O.whiskerRight H E₂) (O.whiskerRight H' E₂'))⟩)
    (u₂ : upperFunctor.map k₂ = upperFunctor.map (splitLeft M D D' K K'))
    (l₂ : lowerFunctor.map k₂ = lowerFunctor.map (splitRight M E₂ E₂' H H'))
    (hk₂ : O.IsVerticalValue (splitLeft M D D' K K') (splitRight M E₂ E₂' H H') k₂.toCLM)
    (Θ₂ : (⟨_, _, _, _, O.vertical (tensorSector (O.whiskerLeft D K) (O.whiskerLeft D' K'))
        (tensorSector (O.whiskerRight H E₂) (O.whiskerRight H' E₂'))⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, C, _, _, O.vertical (O.whiskerLeft D K) (O.whiskerRight H E₂)⟩
        ⟨A', C', _, _, O.vertical (O.whiskerLeft D' K') (O.whiskerRight H' E₂')⟩)
    (su₂ : upperFunctor.map Θ₂ = 𝟙 _) (sl₂ : lowerFunctor.map Θ₂ = 𝟙 _)
    (hΘ₂ : O.IsVerticalSplit (O.whiskerLeft D K) (O.whiskerRight H E₂) (O.whiskerLeft D' K')
      (O.whiskerRight H' E₂') Θ₂.toCLM) :
    k₁ ≫ Θ₁ ≫
        SectorObj.tensorMap (switchIso H K p₀ p₁).hom (switchIso H' K' p₀' p₁').hom =
      (switchIso (tensorSector H H') (tensorSector K K') pT₀ pT₁).hom ≫ k₂ ≫ Θ₂ := by
  let c := (exists_horizontalFusion_over (O.middle B) (O.fusion D E) (O.fusion D₂ E₂)
    H K).choose_spec.some
  let c' := (exists_horizontalFusion_over (O.middle B') (O.fusion D' E') (O.fusion D₂' E₂')
    H' K').choose_spec.some
  let c'' := (exists_horizontalFusion_over (O.middle (B.tensor B'))
    (O.fusion (tensorDefect D D') (tensorDefect E E'))
    (O.fusion (tensorDefect D₂ D₂') (tensorDefect E₂ E₂')) (tensorSector H H')
    (tensorSector K K')).choose_spec.some
  obtain ⟨n, nu, nl, hn⟩ := exists_splitFusion M c c' c''
  refine comp_eq_of_halves (switchFirst c'' pT₀) (switchSecond c'' pT₁)
    (F := SectorObj.tensorMap (switchFirst c p₀).hom (switchFirst c' p₀').hom)
    (G := SectorObj.tensorMap (switchSecond c p₁).hom (switchSecond c' p₁').hom)
    (SectorObj.tensorMap (switchIso H K p₀ p₁).hom (switchIso H' K' p₀' p₁').hom) ?_ n ?_ ?_
  · exact (SectorObj.tensorMap_comp _ _ _ _).trans (congrArg₂ SectorObj.tensorMap
      ((switchFirst c p₀).hom_inv_id_assoc (switchSecond c p₁).hom)
      ((switchFirst c' p₀').hom_inv_id_assoc (switchSecond c' p₁').hom))
  · obtain ⟨eu, el⟩ := switchFirst_boundary c p₀
    obtain ⟨eu', el'⟩ := switchFirst_boundary c' p₀'
    obtain ⟨eu'', el''⟩ := switchFirst_boundary c'' pT₀
    refine SectorObj.hom_ext ?_ ?_ (ContinuousLinearMap.ext fun v =>
      switchFirst_tensor_apply hn hp₀ k₁ hk₁ Θ₁ hΘ₁ v)
    · refine ((upperFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) nu
        ((SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap eu eu').trans
          (DefectObj.tensorMap_id _ _))))).trans
        (Eq.trans ?_ (map_comp₃_eq upperFunctor eu'' (u₁.trans (upper_splitRight H H')) su₁).symm)
      exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine ((lowerFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) nl
        ((SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap el el').trans
          (DefectObj.tensorMap_id _ _))))).trans
        (Eq.trans ?_ (map_comp₃_eq lowerFunctor el'' (l₁.trans (lower_splitLeft K K')) sl₁).symm)
      exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  · obtain ⟨eu, el⟩ := switchSecond_boundary c p₁
    obtain ⟨eu', el'⟩ := switchSecond_boundary c' p₁'
    obtain ⟨eu'', el''⟩ := switchSecond_boundary c'' pT₁
    refine SectorObj.hom_ext ?_ ?_ (ContinuousLinearMap.ext fun v =>
      switchSecond_tensor_apply hn hp₁ k₂ hk₂ Θ₂ hΘ₂ v)
    · refine ((upperFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) nu
        ((SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap eu eu').trans
          (DefectObj.tensorMap_id _ _))))).trans
        (Eq.trans ?_ (map_comp₃_eq upperFunctor eu'' (u₂.trans (upper_splitLeft K K')) su₂).symm)
      exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine ((lowerFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) nl
        ((SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap el el').trans
          (DefectObj.tensorMap_id _ _))))).trans
        (Eq.trans ?_ (map_comp₃_eq lowerFunctor el'' (l₂.trans (lower_splitRight H H')) sl₂).symm)
      exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end Operations

end FieldTheoryResults.ConformalNets

end
