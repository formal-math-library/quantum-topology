/-
The canonical interchange of tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.Resolution
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Operations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.TensorStandard

/-!
# The interchange of tensor products

When a vertical fusion is split as a tensor product of two vertical fusions, a slice by a tensor
product of maps is the tensor product of the slices; the same holds for fused maps of split
horizontal fusions. As the maps of the slices resolve the tensor product of the two sides, the
canonical interchange of split fusions is the tensor product of the canonical interchanges of the
factors.

## Main definitions

* `FieldTheoryResults.ConformalNets.SlicesSplit`, `FieldTheoryResults.ConformalNets.PairMapsSplit`: slices and fused
  maps of tensor products are tensor products.

## Main results

* `FieldTheoryResults.ConformalNets.slicesSplit_of_interchange`,
  `FieldTheoryResults.ConformalNets.pairMapsSplit_of_interchange`: split fusions have these.
* `FieldTheoryResults.ConformalNets.Operations.IsInterchangeIso.map_tensor`: the interchange of split
  fusions is the tensor product of the two.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

section Slices

variable {A A' P B B' Q : Net} {D E G : BicolouredNet A B} {D' E' G' : BicolouredNet A' B'}
  {F₁ F₂ F₃ : BicolouredNet P Q}
  {S₁ : StandardForm (E.alg standard).alg} {S₂ : StandardForm (E'.alg standard).alg}
  {S : StandardForm (F₂.alg standard).alg}
  {H₁ : ConformalNet.Sector D E} {K₁ : ConformalNet.Sector E G} {V₁ : ConformalNet.Sector D G}
  {H₂ : ConformalNet.Sector D' E'} {K₂ : ConformalNet.Sector E' G'}
  {V₂ : ConformalNet.Sector D' G'} {H : ConformalNet.Sector F₁ F₂} {K : ConformalNet.Sector F₂ F₃}
  {V : ConformalNet.Sector F₁ F₃} {Z₁ : ConformalNet.Sector E E}
  {Z₂ : ConformalNet.Sector E' E'} {Z : ConformalNet.Sector F₂ F₂}

/-- Slices of the third fusion by tensor products of maps are tensor products of slices of the
other two. -/
def SlicesSplit (c₁ : VerticalFusion S₁ H₁ K₁ V₁) (c₂ : VerticalFusion S₂ H₂ K₂ V₂)
    (c : VerticalFusion S H K V) (u₁ : S₁.space ≃ₗᵢ[ℂ] Z₁.space)
    (u₂ : S₂.space ≃ₗᵢ[ℂ] Z₂.space) (u : S.space ≃ₗᵢ[ℂ] Z.space)
    (eH : H.space ≃ₗᵢ[ℂ] HilbertTensor H₁.space H₂.space)
    (eK : K.space ≃ₗᵢ[ℂ] HilbertTensor K₁.space K₂.space)
    (eV : V.space →L[ℂ] HilbertTensor V₁.space V₂.space)
    (eZ : Z.space ≃ₗᵢ[ℂ] HilbertTensor Z₁.space Z₂.space) : Prop :=
  ∀ {T₁ T₂ T W₁ W₂ W}, IsSlice c₁ u₁ T₁ W₁ → IsSlice c₂ u₂ T₂ W₂ → IsSlice c u T W →
    (∀ η, eZ (T η) = map T₁ T₂ (eK η)) → ∀ v, eH (W v) = map W₁ W₂ (eV v)

/-- **A split vertical fusion has slices that split**, when the vacuum sector of the middle defect
is split as its standard form. -/
theorem slicesSplit_of_interchange {c₁ : VerticalFusion S₁ H₁ K₁ V₁}
    {c₂ : VerticalFusion S₂ H₂ K₂ V₂} {c : VerticalFusion S H K V}
    {u₁ : S₁.space ≃ₗᵢ[ℂ] Z₁.space} {u₂ : S₂.space ≃ₗᵢ[ℂ] Z₂.space}
    {u : S.space ≃ₗᵢ[ℂ] Z.space} {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}
    {eH : H.space ≃ₗᵢ[ℂ] HilbertTensor H₁.space H₂.space}
    {eK : K.space ≃ₗᵢ[ℂ] HilbertTensor K₁.space K₂.space}
    {eV : V.space →L[ℂ] HilbertTensor V₁.space V₂.space}
    {eZ : Z.space ≃ₗᵢ[ℂ] HilbertTensor Z₁.space Z₂.space}
    {e : NormalStarAlgHom (F₂.alg standard).alg
      (spatialTensor (E.alg standard).alg (E'.alg standard).alg)}
    (he : Function.Bijective e.toStarAlgHom) (hw : IsTensorSplit e w)
    (hl : ∀ z x, e z = leftFactor _ x → ∀ v,
      eH ((H.toBimodule.right z).unop v) = leftAmp (H₁.toBimodule.right x).unop (eH v))
    (hr : ∀ z y, e z = rightFactor _ y → ∀ v,
      eH ((H.toBimodule.right z).unop v) = rightAmp (H₂.toBimodule.right y).unop (eH v))
    (hu : ∀ v, eZ (u v) = map (u₁ : S₁.space →L[ℂ] Z₁.space) (u₂ : S₂.space →L[ℂ] Z₂.space) (w v))
    (h : ∀ (ξ₁ : S₁.boundedVectors H₁.toBimodule) (ξ₂ : S₂.boundedVectors H₂.toBimodule)
      (ξ : S.boundedVectors H.toBimodule) η₁ η₂, (∀ v, eH (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v)) →
      eV (c.iso (c.product.tmul ξ (eK.symm (tensorVector η₁ η₂)))) =
        tensorVector (c₁.iso (c₁.product.tmul ξ₁ η₁)) (c₂.iso (c₂.product.tmul ξ₂ η₂))) :
    SlicesSplit c₁ c₂ c u₁ u₂ u eH eK eV eZ := by
  intro T₁ T₂ T W₁ W₂ W h₁ h₂ h₃ hT v
  obtain ⟨t, rfl⟩ := c.iso.surjective v
  refine DFunLike.congr_fun (ext_tmul_tensor (X₁ := H₁.toBimodule) (X₂ := H₂.toBimodule)
    (X := H.toBimodule) (U := eH) (Y₁ := K₁.toBimodule) (Y₂ := K₂.toBimodule)
    (Y := K.toBimodule) (V := eK) he hw hl hr c.product
    (T := (eH : H.space →L[ℂ] HilbertTensor H₁.space H₂.space) ∘L W ∘L
      (c.iso : c.product.toBimodule.space →L[ℂ] V.space))
    (T' := map W₁ W₂ ∘L eV ∘L
      (c.iso : c.product.toBimodule.space →L[ℂ] V.space))
    fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_) t
  show eH (W (c.iso (c.product.tmul ξ (eK.symm (tensorVector η₁ η₂))))) =
    map W₁ W₂ (eV (c.iso (c.product.tmul ξ (eK.symm (tensorVector η₁ η₂)))))
  obtain ⟨m, hm⟩ := exists_unitary_eq_map u₁ u₂
  have hs : w (u.symm (T (eK.symm (tensorVector η₁ η₂)))) =
      tensorVector (u₁.symm (T₁ η₁)) (u₂.symm (T₂ η₂)) := m.injective <| by
    rw [hm, hm, map_tensorVector]
    refine (hu _).symm.trans ((congrArg eZ (u.apply_symm_apply _)).trans ((hT _).trans ?_))
    exact ((congrArg (map T₁ T₂) (eK.apply_symm_apply _)).trans (map_tensorVector _ _ _ _)).trans
      (congrArg₂ tensorVector (u₁.apply_symm_apply _).symm (u₂.apply_symm_apply _).symm)
  refine ((congrArg eH (h₃ ξ _)).trans ((hξ _).trans
    ((congrArg (map ξ₁.1 ξ₂.1) hs).trans (map_tensorVector _ _ _ _)))).trans ?_
  refine Eq.trans ?_ (congrArg (map W₁ W₂) (h ξ₁ ξ₂ ξ η₁ η₂ hξ)).symm
  exact ((map_tensorVector W₁ W₂ _ _).trans
    (congrArg₂ tensorVector (h₁ ξ₁ η₁) (h₂ ξ₂ η₂))).symm

end Slices

section Pairs

variable {A₁ A₂ A B₁ B₂ B C₁ C₂ C : Net} {σ : Net.TensorProduct B₁ B₂ B}
  {D₁ E₁ G₁ : BicolouredNet A₁ B₁} {D₁' E₁' G₁' : BicolouredNet B₁ C₁}
  {P₁ Q₁ R₁ : BicolouredNet A₁ C₁}
  {D₂ E₂ G₂ : BicolouredNet A₂ B₂} {D₂' E₂' G₂' : BicolouredNet B₂ C₂}
  {P₂ Q₂ R₂ : BicolouredNet A₂ C₂}
  {D E G : BicolouredNet A B} {D' E' G' : BicolouredNet B C} {P Q R : BicolouredNet A C}
  {S₁ : StandardForm (B₁.alg gluingInterval).alg} {S₂ : StandardForm (B₂.alg gluingInterval).alg}
  {S : StandardForm (B.alg gluingInterval).alg}
  {φ₁ : BicolouredNet.Fusion D₁ D₁' P₁} {ψ₁ : BicolouredNet.Fusion E₁ E₁' Q₁}
  {χ₁ : BicolouredNet.Fusion G₁ G₁' R₁}
  {φ₂ : BicolouredNet.Fusion D₂ D₂' P₂} {ψ₂ : BicolouredNet.Fusion E₂ E₂' Q₂}
  {χ₂ : BicolouredNet.Fusion G₂ G₂' R₂}
  {φ : BicolouredNet.Fusion D D' P} {ψ : BicolouredNet.Fusion E E' Q}
  {χ : BicolouredNet.Fusion G G' R}
  {H₁ : ConformalNet.Sector D₁ E₁} {K₁ : ConformalNet.Sector D₁' E₁'}
  {L₁ : ConformalNet.Sector P₁ Q₁} {X₁ : ConformalNet.Sector D₁ G₁}
  {Y₁ : ConformalNet.Sector D₁' G₁'} {M₁ : ConformalNet.Sector P₁ R₁}
  {H₂ : ConformalNet.Sector D₂ E₂} {K₂ : ConformalNet.Sector D₂' E₂'}
  {L₂ : ConformalNet.Sector P₂ Q₂} {X₂ : ConformalNet.Sector D₂ G₂}
  {Y₂ : ConformalNet.Sector D₂' G₂'} {M₂ : ConformalNet.Sector P₂ R₂}
  {H : ConformalNet.Sector D E} {K : ConformalNet.Sector D' E'} {L : ConformalNet.Sector P Q}
  {X : ConformalNet.Sector D G} {Y : ConformalNet.Sector D' G'} {M : ConformalNet.Sector P R}

/-- Fused maps from the third source fusion to the third target fusion of tensor products of maps
are tensor products of fused maps of the other two. -/
def PairMapsSplit (d₁ : HorizontalFusion S₁ φ₁ χ₁ X₁ Y₁ M₁)
    (d₂ : HorizontalFusion S₂ φ₂ χ₂ X₂ Y₂ M₂) (d : HorizontalFusion S φ χ X Y M)
    (c₁ : HorizontalFusion S₁ φ₁ ψ₁ H₁ K₁ L₁) (c₂ : HorizontalFusion S₂ φ₂ ψ₂ H₂ K₂ L₂)
    (c : HorizontalFusion S φ ψ H K L)
    (eX : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space)
    (eY : Y.space ≃ₗᵢ[ℂ] HilbertTensor Y₁.space Y₂.space)
    (eM : M.space →L[ℂ] HilbertTensor M₁.space M₂.space)
    (eH : H.space ≃ₗᵢ[ℂ] HilbertTensor H₁.space H₂.space)
    (eK : K.space ≃ₗᵢ[ℂ] HilbertTensor K₁.space K₂.space)
    (eL : L.space ≃ₗᵢ[ℂ] HilbertTensor L₁.space L₂.space) : Prop :=
  ∀ {a₁ a₂ a b₁ b₂ b T₁ T₂ T}, CommutesFirst X₁ H₁ a₁ → CommutesFirst X₂ H₂ a₂ →
    CommutesFirst X H a → IsPairMap d₁ c₁ a₁ b₁ T₁ → IsPairMap d₂ c₂ a₂ b₂ T₂ →
    IsPairMap d c a b T → (∀ v, eH (a v) = map a₁ a₂ (eX v)) →
    (∀ v, eK (b v) = map b₁ b₂ (eY v)) → ∀ v, eL (T v) = map T₁ T₂ (eM v)

variable {d₁ : HorizontalFusion S₁ φ₁ χ₁ X₁ Y₁ M₁}
  {d₂ : HorizontalFusion S₂ φ₂ χ₂ X₂ Y₂ M₂} {d : HorizontalFusion S φ χ X Y M}
  {c₁ : HorizontalFusion S₁ φ₁ ψ₁ H₁ K₁ L₁} {c₂ : HorizontalFusion S₂ φ₂ ψ₂ H₂ K₂ L₂}
  {c : HorizontalFusion S φ ψ H K L}
  {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}
  {eX : X.space ≃ₗᵢ[ℂ] HilbertTensor X₁.space X₂.space}
  {eY : Y.space ≃ₗᵢ[ℂ] HilbertTensor Y₁.space Y₂.space}
  {eM : M.space →L[ℂ] HilbertTensor M₁.space M₂.space}
  {eH : H.space ≃ₗᵢ[ℂ] HilbertTensor H₁.space H₂.space}
  {eK : K.space ≃ₗᵢ[ℂ] HilbertTensor K₁.space K₂.space}
  {eL : L.space ≃ₗᵢ[ℂ] HilbertTensor L₁.space L₂.space}

/-- **Split horizontal fusions have fused maps that split.** -/
theorem pairMapsSplit_of_interchange (hw : IsTensorSplit (σ.iso gluingInterval) w)
    (hl : ∀ z x, σ.iso gluingInterval z = leftFactor _ x → ∀ v,
      eX ((X.firstBimodule.right z).unop v) = leftAmp (X₁.firstBimodule.right x).unop (eX v))
    (hr : ∀ z y, σ.iso gluingInterval z = rightFactor _ y → ∀ v,
      eX ((X.firstBimodule.right z).unop v) = rightAmp (X₂.firstBimodule.right y).unop (eX v))
    (hd : ∀ (ξ₁ : S₁.boundedVectors X₁.firstBimodule) (ξ₂ : S₂.boundedVectors X₂.firstBimodule)
      (ξ : S.boundedVectors X.firstBimodule) η₁ η₂, (∀ v, eX (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v)) →
      eM (d.iso (d.product.tmul ξ (eY.symm (tensorVector η₁ η₂)))) =
        tensorVector (d₁.iso (d₁.product.tmul ξ₁ η₁)) (d₂.iso (d₂.product.tmul ξ₂ η₂)))
    (hc : ∀ (ξ₁ : S₁.boundedVectors H₁.firstBimodule) (ξ₂ : S₂.boundedVectors H₂.firstBimodule)
      (ξ : S.boundedVectors H.firstBimodule) η₁ η₂, (∀ v, eH (ξ.1 v) = map ξ₁.1 ξ₂.1 (w v)) →
      eL (c.iso (c.product.tmul ξ (eK.symm (tensorVector η₁ η₂)))) =
        tensorVector (c₁.iso (c₁.product.tmul ξ₁ η₁)) (c₂.iso (c₂.product.tmul ξ₂ η₂))) :
    PairMapsSplit d₁ d₂ d c₁ c₂ c eX eY eM eH eK eL := by
  intro a₁ a₂ a b₁ b₂ b T₁ T₂ T ha₁ ha₂ ha h₁ h₂ h haE hbE v
  obtain ⟨t, rfl⟩ := d.iso.surjective v
  refine DFunLike.congr_fun (ext_tmul_tensor (X₁ := X₁.firstBimodule) (X₂ := X₂.firstBimodule)
    (X := X.firstBimodule) (U := eX) (Y₁ := Y₁.secondBimodule) (Y₂ := Y₂.secondBimodule)
    (Y := Y.secondBimodule) (V := eY) (σ.bijective gluingInterval) hw hl hr d.product
    (T := (eL : L.space →L[ℂ] HilbertTensor L₁.space L₂.space) ∘L T ∘L
      (d.iso : d.product.toBimodule.space →L[ℂ] M.space))
    (T' := map T₁ T₂ ∘L eM ∘L
      (d.iso : d.product.toBimodule.space →L[ℂ] M.space))
    fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_) t
  show eL (T (d.iso (d.product.tmul ξ (eY.symm (tensorVector η₁ η₂))))) =
    map T₁ T₂ (eM (d.iso (d.product.tmul ξ (eY.symm (tensorVector η₁ η₂)))))
  let ζ₁ := S₁.boundedVectorsComp (X := X₁.firstBimodule) (X' := H₁.firstBimodule) a₁ ha₁ ξ₁
  let ζ₂ := S₂.boundedVectorsComp (X := X₂.firstBimodule) (X' := H₂.firstBimodule) a₂ ha₂ ξ₂
  let ζ := S.boundedVectorsComp (X := X.firstBimodule) (X' := H.firstBimodule) a ha ξ
  have hb : b (eY.symm (tensorVector η₁ η₂)) = eK.symm (tensorVector (b₁ η₁) (b₂ η₂)) :=
    eK.injective (((hbE _).trans ((congrArg (map b₁ b₂) (eY.apply_symm_apply _)).trans
      (map_tensorVector _ _ _ _))).trans
      (eK.apply_symm_apply _).symm)
  have hζ : ∀ x, eH (ζ.1 x) = map ζ₁.1 ζ₂.1 (w x) := fun x =>
    (haE _).trans ((congrArg (map a₁ a₂) (hξ x)).trans
      (DFunLike.congr_fun (HilbertTensor.map_comp a₁ ξ₁.1 a₂ ξ₂.1) (w x)).symm)
  refine ((congrArg eL (h.apply ξ ζ _ rfl)).trans
    ((congrArg (fun z => eL (c.iso (c.product.tmul ζ z))) hb).trans (hc ζ₁ ζ₂ ζ _ _ hζ))).trans ?_
  refine Eq.trans ?_ (congrArg (map T₁ T₂) (hd ξ₁ ξ₂ ξ η₁ η₂ hξ)).symm
  exact ((map_tensorVector T₁ T₂ _ _).trans
    (congrArg₂ tensorVector (h₁.apply ξ₁ ζ₁ η₁ rfl) (h₂.apply ξ₂ ζ₂ η₂ rfl))).symm

end Pairs

namespace Operations

variable {op : Operations}
  {A₁ B₁ C₁ : FiniteNet} {D₁ E₁ G₁ : Defect A₁ B₁} {D₁' E₁' G₁' : Defect B₁ C₁}
  {H₁ : DefectSector D₁ E₁} {I₁ : DefectSector E₁ G₁} {K₁ : DefectSector D₁' E₁'}
  {J₁ : DefectSector E₁' G₁'} {L₁ : DefectSector (op.comp D₁ D₁') (op.comp E₁ E₁')}
  {N₁ : DefectSector (op.comp E₁ E₁') (op.comp G₁ G₁')}
  {Y₁ : DefectSector (op.comp D₁ D₁') (op.comp G₁ G₁')}
  {cL₁ : HorizontalFusion (op.middle B₁) (op.fusion D₁ D₁') (op.fusion E₁ E₁') H₁.sector
    K₁.sector L₁.sector}
  {cN₁ : HorizontalFusion (op.middle B₁) (op.fusion E₁ E₁') (op.fusion G₁ G₁') I₁.sector
    J₁.sector N₁.sector}
  {cY₁ : HorizontalFusion (op.middle B₁) (op.fusion D₁ D₁') (op.fusion G₁ G₁')
    (op.vertical H₁ I₁).sector (op.vertical K₁ J₁).sector Y₁.sector}
  {p₁ : op.VacuumPresentation E₁ E₁'}
  {A₂ B₂ C₂ : FiniteNet} {D₂ E₂ G₂ : Defect A₂ B₂} {D₂' E₂' G₂' : Defect B₂ C₂}
  {H₂ : DefectSector D₂ E₂} {I₂ : DefectSector E₂ G₂} {K₂ : DefectSector D₂' E₂'}
  {J₂ : DefectSector E₂' G₂'} {L₂ : DefectSector (op.comp D₂ D₂') (op.comp E₂ E₂')}
  {N₂ : DefectSector (op.comp E₂ E₂') (op.comp G₂ G₂')}
  {Y₂ : DefectSector (op.comp D₂ D₂') (op.comp G₂ G₂')}
  {cL₂ : HorizontalFusion (op.middle B₂) (op.fusion D₂ D₂') (op.fusion E₂ E₂') H₂.sector
    K₂.sector L₂.sector}
  {cN₂ : HorizontalFusion (op.middle B₂) (op.fusion E₂ E₂') (op.fusion G₂ G₂') I₂.sector
    J₂.sector N₂.sector}
  {cY₂ : HorizontalFusion (op.middle B₂) (op.fusion D₂ D₂') (op.fusion G₂ G₂')
    (op.vertical H₂ I₂).sector (op.vertical K₂ J₂).sector Y₂.sector}
  {p₂ : op.VacuumPresentation E₂ E₂'}
  {A B C : FiniteNet} {D E G : Defect A B} {D' E' G' : Defect B C}
  {H : DefectSector D E} {I : DefectSector E G} {K : DefectSector D' E'}
  {J : DefectSector E' G'} {L : DefectSector (op.comp D D') (op.comp E E')}
  {N : DefectSector (op.comp E E') (op.comp G G')}
  {Y : DefectSector (op.comp D D') (op.comp G G')}
  {cL : HorizontalFusion (op.middle B) (op.fusion D D') (op.fusion E E') H.sector
    K.sector L.sector}
  {cN : HorizontalFusion (op.middle B) (op.fusion E E') (op.fusion G G') I.sector
    J.sector N.sector}
  {cY : HorizontalFusion (op.middle B) (op.fusion D D') (op.fusion G G')
    (op.vertical H I).sector (op.vertical K J).sector Y.sector}
  {p : op.VacuumPresentation E E'}
  {eH : H.sector.space ≃ₗᵢ[ℂ] HilbertTensor H₁.sector.space H₂.sector.space}
  {eI : I.sector.space ≃ₗᵢ[ℂ] HilbertTensor I₁.sector.space I₂.sector.space}
  {eK : K.sector.space ≃ₗᵢ[ℂ] HilbertTensor K₁.sector.space K₂.sector.space}
  {eJ : J.sector.space ≃ₗᵢ[ℂ] HilbertTensor J₁.sector.space J₂.sector.space}
  {eL : L.sector.space ≃ₗᵢ[ℂ] HilbertTensor L₁.sector.space L₂.sector.space}
  {eN : N.sector.space ≃ₗᵢ[ℂ] HilbertTensor N₁.sector.space N₂.sector.space}
  {eY : Y.sector.space →L[ℂ] HilbertTensor Y₁.sector.space Y₂.sector.space}
  {eV : (op.vertical H I).sector.space ≃ₗᵢ[ℂ]
    HilbertTensor (op.vertical H₁ I₁).sector.space (op.vertical H₂ I₂).sector.space}
  {eW : (op.vertical K J).sector.space ≃ₗᵢ[ℂ]
    HilbertTensor (op.vertical K₁ J₁).sector.space (op.vertical K₂ J₂).sector.space}
  {eX : (op.vertical L N).sector.space →L[ℂ]
    HilbertTensor (op.vertical L₁ N₁).sector.space (op.vertical L₂ N₂).sector.space}
  {eE : (op.vacuum E).sector.space ≃ₗᵢ[ℂ]
    HilbertTensor (op.vacuum E₁).sector.space (op.vacuum E₂).sector.space}
  {eE' : (op.vacuum E').sector.space ≃ₗᵢ[ℂ]
    HilbertTensor (op.vacuum E₁').sector.space (op.vacuum E₂').sector.space}
  {eZ : (op.vacuum (op.comp E E')).sector.space ≃ₗᵢ[ℂ]
    HilbertTensor (op.vacuum (op.comp E₁ E₁')).sector.space
      (op.vacuum (op.comp E₂ E₂')).sector.space}

/-- **The interchange of split fusions is the tensor product of the interchanges.** -/
theorem IsInterchangeIso.map_tensor {e₁ e₂ e} (h₁ : IsInterchangeIso cL₁ cN₁ cY₁ p₁ e₁)
    (h₂ : IsInterchangeIso cL₂ cN₂ cY₂ p₂ e₂) (h : IsInterchangeIso cL cN cY p e)
    (hb : ∀ {a₁ a₂}, IsBlackEndMap I₁.sector (op.vacuum E₁).sector a₁ →
      IsBlackEndMap I₂.sector (op.vacuum E₂).sector a₂ →
      IsBlackEndMap I.sector (op.vacuum E).sector (tensorConj eI eE a₁ a₂))
    (hw : ∀ {b₁ b₂}, IsWhiteEndMap J₁.sector (op.vacuum E₁').sector b₁ →
      IsWhiteEndMap J₂.sector (op.vacuum E₂').sector b₂ →
      IsWhiteEndMap J.sector (op.vacuum E').sector (tensorConj eJ eE' b₁ b₂))
    (sV : SlicesSplit (op.verticalFusion H₁ I₁) (op.verticalFusion H₂ I₂)
      (op.verticalFusion H I) (op.vacuumIso E₁) (op.vacuumIso E₂) (op.vacuumIso E) eH eI
      (eV : (op.vertical H I).sector.space →L[ℂ] _) eE)
    (sW : SlicesSplit (op.verticalFusion K₁ J₁) (op.verticalFusion K₂ J₂)
      (op.verticalFusion K J) (op.vacuumIso E₁') (op.vacuumIso E₂') (op.vacuumIso E') eK eJ
      (eW : (op.vertical K J).sector.space →L[ℂ] _) eE')
    (sX : SlicesSplit (op.verticalFusion L₁ N₁) (op.verticalFusion L₂ N₂)
      (op.verticalFusion L N) (op.vacuumIso (op.comp E₁ E₁')) (op.vacuumIso (op.comp E₂ E₂'))
      (op.vacuumIso (op.comp E E')) eL eN eX eZ)
    (sN : PairMapsSplit cN₁ cN₂ cN p₁ p₂ p eI eJ (eN : N.sector.space →L[ℂ] _) eE eE' eZ)
    (sY : PairMapsSplit cY₁ cY₂ cY cL₁ cL₂ cL eV eW eY eH eK eL) (v : Y.sector.space) :
    eX (SectorHom.toCLM e.hom v) =
      map (SectorHom.toCLM e₁.hom) (SectorHom.toCLM e₂.hom) (eY v) := by
  obtain ⟨-, -, U₁, hU₁, hv₁⟩ := h₁
  obtain ⟨-, -, U₂, hU₂, hv₂⟩ := h₂
  obtain ⟨-, -, U, hU, hv⟩ := h
  obtain ⟨ι₁, s₁, -, hQ₁⟩ := exists_resolving_tests (cV := op.verticalFusion H₁ I₁)
    (cW := op.verticalFusion K₁ J₁) (cL := cL₁) (cL' := cN₁) (cX := op.verticalFusion L₁ N₁)
    (cY := cY₁) (c₀ := p₁) B₁.isConformal E₁.isDefect E₁'.isDefect (op.isVacuum_vacuum E₁)
    (op.isVacuum_vacuum E₁') (op.isBimoduleUnitary_vacuumIso E₁)
    (op.isBimoduleUnitary_vacuumIso E₁') (op.isBimoduleUnitary_vacuumIso _)
  obtain ⟨ι₂, s₂, -, hQ₂⟩ := exists_resolving_tests (cV := op.verticalFusion H₂ I₂)
    (cW := op.verticalFusion K₂ J₂) (cL := cL₂) (cL' := cN₂) (cX := op.verticalFusion L₂ N₂)
    (cY := cY₂) (c₀ := p₂) B₂.isConformal E₂.isDefect E₂'.isDefect (op.isVacuum_vacuum E₂)
    (op.isVacuum_vacuum E₂') (op.isBimoduleUnitary_vacuumIso E₂)
    (op.isBimoduleUnitary_vacuumIso E₂') (op.isBimoduleUnitary_vacuumIso _)
  have hm₁ : (SectorHom.toCLM e₁.hom : Y₁.sector.space →L[ℂ] (op.vertical L₁ N₁).sector.space) =
      (U₁ : Y₁.sector.space →L[ℂ] (op.vertical L₁ N₁).sector.space) :=
    ContinuousLinearMap.ext hv₁
  have hm₂ : (SectorHom.toCLM e₂.hom : Y₂.sector.space →L[ℂ] (op.vertical L₂ N₂).sector.space) =
      (U₂ : Y₂.sector.space →L[ℂ] (op.vertical L₂ N₂).sector.space) :=
    ContinuousLinearMap.ext hv₂
  refine (congrArg eX (hv v)).trans ((hQ₁.tensor hQ₂).ext fun q => ?_)
  let x := s₁ q.1
  let y := s₂ q.2
  obtain ⟨t, ht, -⟩ := exists_test_resolution (cV := op.verticalFusion H I)
    (cW := op.verticalFusion K J) (cL := cL) (cL' := cN) (cX := op.verticalFusion L N)
    (cY := cY) (c₀ := p) B.isConformal (op.isBimoduleUnitary_vacuumIso E)
    (op.isBimoduleUnitary_vacuumIso E') (op.isBimoduleUnitary_vacuumIso _)
    (T := fun _ : Unit => tensorConj eI eE x.a y.a)
    (T' := fun _ : Unit => tensorConj eJ eE' x.b y.b)
    (fun _ => hb x.isBlackEndMap y.isBlackEndMap) (fun _ => hw x.isWhiteEndMap y.isWhiteEndMap)
  obtain ⟨ha, hb'⟩ := ht ((), ())
  let z := t ((), ())
  have eA : ∀ w, eE (z.a w) = map x.a y.a (eI w) := fun w =>
    (congrArg (fun T => eE (T w)) ha).trans (apply_tensorConj eI eE x.a y.a w)
  have eB : ∀ w, eE' (z.b w) = map x.b y.b (eJ w) := fun w =>
    (congrArg (fun T => eE' (T w)) hb').trans (apply_tensorConj eJ eE' x.b y.b w)
  have eVa := sV x.isSlice_first y.isSlice_first z.isSlice_first eA
  have eWb := sW x.isSlice_second y.isSlice_second z.isSlice_second eB
  have eM := sN x.commutesFirst y.commutesFirst z.commutesFirst x.isPairMap y.isPairMap
    z.isPairMap eA eB
  have eQ := sX x.isSlice y.isSlice z.isSlice eM
  have eP := sY (x.commutesFirst_slice B₁.isConformal (op.isBimoduleUnitary_vacuumIso E₁))
    (y.commutesFirst_slice B₂.isConformal (op.isBimoduleUnitary_vacuumIso E₂))
    (z.commutesFirst_slice B.isConformal (op.isBimoduleUnitary_vacuumIso E))
    x.isPairMap_slices y.isPairMap_slices z.isPairMap_slices eVa eWb
  show map x.Q y.Q (eX (U v)) =
    map x.Q y.Q (map (SectorHom.toCLM e₁.hom) (SectorHom.toCLM e₂.hom) (eY v))
  rw [← eQ, hU z v, eP, hm₁, hm₂]
  refine Eq.trans ?_ (DFunLike.congr_fun (HilbertTensor.map_comp x.Q
    (U₁ : Y₁.sector.space →L[ℂ] (op.vertical L₁ N₁).sector.space) y.Q
    (U₂ : Y₂.sector.space →L[ℂ] (op.vertical L₂ N₂).sector.space)) (eY v))
  exact congrArg (fun T : HilbertTensor Y₁.sector.space Y₂.sector.space →L[ℂ] _ => T (eY v))
    (congrArg₂ map (ContinuousLinearMap.ext (hU₁ x)).symm (ContinuousLinearMap.ext (hU₂ y)).symm)

end Operations

end FieldTheoryResults.ConformalNets

end
