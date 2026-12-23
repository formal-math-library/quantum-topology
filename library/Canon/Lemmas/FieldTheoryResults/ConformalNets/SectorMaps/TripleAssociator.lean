/-
The associator of horizontal fusions of three sectors as a natural isomorphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalAssociator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Horizontal

/-!
# The associator of horizontal fusions with chosen identifications

Two iterated horizontal fusions of three sectors with chosen identifications have one map that
carries `(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (η ⊠ ζ)`. It is an isomorphism of sectors over the associators of
the fused defects and commutes with the values of horizontal fusion on morphisms.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsTripleAssociator`: the defining property of the associator.

## Main results

* `FieldTheoryResults.ConformalNets.exists_pairVector`: bounded vectors of pairs.
* `FieldTheoryResults.ConformalNets.exists_tripleAssociatorIso`: the isomorphism.
* `FieldTheoryResults.ConformalNets.IsTripleAssociator.unique`,
  `FieldTheoryResults.ConformalNets.IsTripleAssociator.natural`: it is unique and natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

variable {A B C N A' B' C' N' : FiniteNet}
  {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C} {D₃ E₃ : Defect C N}
  {D₁₂ E₁₂ : Defect A C} {D₂₃ E₂₃ : Defect B N} {P P₂ Q Q₂ : Defect A N}
  {D₁' E₁' : Defect A' B'} {D₂' E₂' : Defect B' C'} {D₃' E₃' : Defect C' N'}
  {D₁₂' E₁₂' : Defect A' C'} {D₂₃' E₂₃' : Defect B' N'} {P' P₂' Q' Q₂' : Defect A' N'}
  {φ : BicolouredNet.Fusion D₁.net D₂.net D₁₂.net}
  {φ₂ : BicolouredNet.Fusion E₁.net E₂.net E₁₂.net}
  {ψ : BicolouredNet.Fusion D₂.net D₃.net D₂₃.net}
  {ψ₂ : BicolouredNet.Fusion E₂.net E₃.net E₂₃.net}
  {a : BicolouredNet.Fusion D₁₂.net D₃.net P.net}
  {a₂ : BicolouredNet.Fusion E₁₂.net E₃.net P₂.net}
  {b : BicolouredNet.Fusion D₁.net D₂₃.net Q.net}
  {b₂ : BicolouredNet.Fusion E₁.net E₂₃.net Q₂.net}
  {φ' : BicolouredNet.Fusion D₁'.net D₂'.net D₁₂'.net}
  {φ₂' : BicolouredNet.Fusion E₁'.net E₂'.net E₁₂'.net}
  {ψ' : BicolouredNet.Fusion D₂'.net D₃'.net D₂₃'.net}
  {ψ₂' : BicolouredNet.Fusion E₂'.net E₃'.net E₂₃'.net}
  {a' : BicolouredNet.Fusion D₁₂'.net D₃'.net P'.net}
  {a₂' : BicolouredNet.Fusion E₁₂'.net E₃'.net P₂'.net}
  {b' : BicolouredNet.Fusion D₁'.net D₂₃'.net Q'.net}
  {b₂' : BicolouredNet.Fusion E₁'.net E₂₃'.net Q₂'.net}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {T : StandardForm (C.net.alg gluingInterval).alg}
  {S' : StandardForm (B'.net.alg gluingInterval).alg}
  {T' : StandardForm (C'.net.alg gluingInterval).alg}
  {H : DefectSector D₁ E₁} {K : DefectSector D₂ E₂} {L : DefectSector D₃ E₃}
  {M₁ : DefectSector D₁₂ E₁₂} {M₂ : DefectSector D₂₃ E₂₃} {X : DefectSector P P₂}
  {Y : DefectSector Q Q₂}
  {H' : DefectSector D₁' E₁'} {K' : DefectSector D₂' E₂'} {L' : DefectSector D₃' E₃'}
  {M₁' : DefectSector D₁₂' E₁₂'} {M₂' : DefectSector D₂₃' E₂₃'} {X' : DefectSector P' P₂'}
  {Y' : DefectSector Q' Q₂'}
  {c₁ : HorizontalFusion S φ φ₂ H.sector K.sector M₁.sector}
  {c₃ : HorizontalFusion T a a₂ M₁.sector L.sector X.sector}
  {c₂ : HorizontalFusion T ψ ψ₂ K.sector L.sector M₂.sector}
  {c₄ : HorizontalFusion S b b₂ H.sector M₂.sector Y.sector}
  {c₁' : HorizontalFusion S' φ' φ₂' H'.sector K'.sector M₁'.sector}
  {c₃' : HorizontalFusion T' a' a₂' M₁'.sector L'.sector X'.sector}
  {c₂' : HorizontalFusion T' ψ' ψ₂' K'.sector L'.sector M₂'.sector}
  {c₄' : HorizontalFusion S' b' b₂' H'.sector M₂'.sector Y'.sector}

/-- `W` carries `(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (η ⊠ ζ)`, read through the four identifications. -/
def IsTripleAssociator (c₁ : HorizontalFusion S φ φ₂ H.sector K.sector M₁.sector)
    (c₃ : HorizontalFusion T a a₂ M₁.sector L.sector X.sector)
    (c₂ : HorizontalFusion T ψ ψ₂ K.sector L.sector M₂.sector)
    (c₄ : HorizontalFusion S b b₂ H.sector M₂.sector Y.sector)
    (W : X.sector.space →L[ℂ] Y.sector.space) : Prop :=
  ∀ (ξ : S.boundedVectors H.sector.firstBimodule) (η : T.boundedVectors K.sector.firstBimodule)
    (θ : T.boundedVectors M₁.sector.firstBimodule) (ζ : L.sector.space),
    (∀ v, θ.1 v = c₁.iso (c₁.product.tmul ξ (η.1 v))) →
      W (c₃.iso (c₃.product.tmul θ ζ)) = c₄.iso (c₄.product.tmul ξ (c₂.iso (c₂.product.tmul η ζ)))

/-- The middle sector of a horizontal fusion is acted on from both sides: the fusion is that of
the first sector with it, and the black gluing interval acts through it. -/
theorem exists_middleUnitary (c₁ : HorizontalFusion S φ φ₂ H.sector K.sector M₁.sector)
    (R₁ : RelativeTensorProduct S H.sector.firstBimodule (middleBimodule K.sector)) :
    ∃ W₁ : R₁.toBimodule.space ≃ₗᵢ[ℂ] M₁.sector.space,
      (∀ n v, W₁ ((R₁.toBimodule.right n).unop v) =
        (M₁.sector.firstBimodule.right n).unop (W₁ v)) ∧
      ∀ ξ η, W₁ (R₁.tmul ξ η) = c₁.iso (c₁.product.tmul ξ η) := by
  let G : Sector.Gluing H.sector K.sector := ⟨S, c₁.product⟩
  obtain ⟨e₁, he₁⟩ := c₁.product.exists_unitary_of_middle R₁ (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl) (LinearIsometryEquiv.refl ℂ K.sector.space) (fun _ _ => rfl)
  have hr : IsRealisedBy φ φ₂ G M₁.sector c₁.iso := c₁.isHorizontalFusionUnitary.halves
  refine ⟨e₁.trans c₁.iso, fun n v => ?_, fun ξ η => congrArg c₁.iso (he₁ ξ ξ η fun _ => rfl)⟩
  -- the black gluing interval acts through the middle sector
  let W₁ : R₁.toBimodule.space ≃ₗᵢ[ℂ] M₁.sector.space := e₁.trans c₁.iso
  refine DFunLike.congr_fun (f := (W₁.toContinuousLinearEquiv :
    R₁.toBimodule.space →L[ℂ] M₁.sector.space) ∘L (R₁.toBimodule.right n).unop)
    (g := (M₁.sector.firstBimodule.right n).unop ∘L
      (W₁.toContinuousLinearEquiv : R₁.toBimodule.space →L[ℂ] M₁.sector.space)) ?_ v
  refine R₁.ext_tmul fun ξ η => ?_
  show c₁.iso (e₁ ((R₁.toBimodule.right n).unop (R₁.tmul ξ η))) =
    M₁.sector.black _ isBlack_gluingBlack (C.net.map toGluingBlack n)
      (c₁.iso (e₁ (R₁.tmul ξ η)))
  rw [R₁.tmul_right, he₁ ξ ξ _ fun _ => rfl, he₁ ξ ξ η fun _ => rfl]
  exact (congrArg c₁.iso (hr.black C.isConformal gluingBlack isBlack_gluingBlack
    (C.net.map toGluingBlack n) ξ η)).symm.trans (c₁.iso.apply_symm_apply _)

/-- **The vector `ξ ⊠ η` of a pair** of bounded vectors is bounded in the fused sector. -/
theorem exists_pairVector (c₁ : HorizontalFusion S φ φ₂ H.sector K.sector M₁.sector)
    (ξ : S.boundedVectors H.sector.firstBimodule) (η : T.boundedVectors K.sector.firstBimodule) :
    ∃ θ : T.boundedVectors M₁.sector.firstBimodule,
      ∀ v, θ.1 v = c₁.iso (c₁.product.tmul ξ (η.1 v)) := by
  obtain ⟨R₁⟩ := S.nonempty_relativeTensorProduct H.sector.firstBimodule (middleBimodule K.sector)
  obtain ⟨W₁, hW₁, hv⟩ := exists_middleUnitary c₁ R₁
  exact ⟨T.boundedVectorsComp (X := R₁.toBimodule) (X' := M₁.sector.firstBimodule)
    (W₁.toContinuousLinearEquiv : R₁.toBimodule.space →L[ℂ] M₁.sector.space)
    (fun n => ContinuousLinearMap.ext (hW₁ n)) (ConnesFusion.pairVector R₁ ξ η),
    fun v => hv ξ (η.1 v)⟩

/-- **Triples are total** in an iterated horizontal fusion. -/
theorem ext_of_triples (c₁ : HorizontalFusion S φ φ₂ H.sector K.sector M₁.sector)
    (c₃ : HorizontalFusion T a a₂ M₁.sector L.sector X.sector) {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {U U' : X.sector.space →L[ℂ] V}
    (h : ∀ (ξ : S.boundedVectors H.sector.firstBimodule)
      (η : T.boundedVectors K.sector.firstBimodule)
      (θ : T.boundedVectors M₁.sector.firstBimodule) (ζ : L.sector.space),
      (∀ v, θ.1 v = c₁.iso (c₁.product.tmul ξ (η.1 v))) →
        U (c₃.iso (c₃.product.tmul θ ζ)) = U' (c₃.iso (c₃.product.tmul θ ζ))) : U = U' := by
  obtain ⟨R₁⟩ := S.nonempty_relativeTensorProduct H.sector.firstBimodule (middleBimodule K.sector)
  obtain ⟨W₁, hW₁, hv⟩ := exists_middleUnitary c₁ R₁
  obtain ⟨R₁₂⟩ := T.nonempty_relativeTensorProduct R₁.toBimodule L.sector.secondBimodule
  obtain ⟨e₃, he₃⟩ := c₃.product.exists_unitary_of_middle R₁₂ W₁ hW₁
    (LinearIsometryEquiv.refl ℂ L.sector.space) (fun _ _ => rfl)
  let Z : R₁₂.toBimodule.space ≃ₗᵢ[ℂ] X.sector.space := e₃.trans c₃.iso
  have hZ : U ∘L (Z.toContinuousLinearEquiv : R₁₂.toBimodule.space →L[ℂ] X.sector.space) =
      U' ∘L (Z.toContinuousLinearEquiv : R₁₂.toBimodule.space →L[ℂ] X.sector.space) := by
    refine ConnesFusion.ext_triple R₁₂ fun ξ η ζ => ?_
    let θ : T.boundedVectors M₁.sector.firstBimodule :=
      T.boundedVectorsComp (X := R₁.toBimodule) (X' := M₁.sector.firstBimodule)
        (W₁.toContinuousLinearEquiv : R₁.toBimodule.space →L[ℂ] M₁.sector.space)
        (fun n => ContinuousLinearMap.ext (hW₁ n)) (ConnesFusion.pairVector R₁ ξ η)
    show U (c₃.iso (e₃ (R₁₂.tmul _ ζ))) = U' (c₃.iso (e₃ (R₁₂.tmul _ ζ)))
    rw [he₃ _ θ ζ fun _ => rfl]
    exact h ξ η θ ζ fun v => hv ξ (η.1 v)
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := Z.surjective v
  exact DFunLike.congr_fun hZ w

/-- The associator is the only map with its property. -/
theorem IsTripleAssociator.unique {W W' : X.sector.space →L[ℂ] Y.sector.space}
    (h : IsTripleAssociator c₁ c₃ c₂ c₄ W) (h' : IsTripleAssociator c₁ c₃ c₂ c₄ W') : W = W' :=
  ext_of_triples c₁ c₃ fun ξ η θ ζ hθ => (h ξ η θ ζ hθ).trans (h' ξ η θ ζ hθ).symm

/-- **The associator is an isomorphism of sectors** over associators of the fused defects. -/
theorem exists_tripleAssociatorIso (c₁ : HorizontalFusion S φ φ₂ H.sector K.sector M₁.sector)
    (c₃ : HorizontalFusion T a a₂ M₁.sector L.sector X.sector)
    (c₂ : HorizontalFusion T ψ ψ₂ K.sector L.sector M₂.sector)
    (c₄ : HorizontalFusion S b b₂ H.sector M₂.sector Y.sector)
    {α : DefectIso P.net Q.net} (hα : BicolouredNet.IsAssociator φ a ψ b α)
    {α₂ : DefectIso P₂.net Q₂.net} (hα₂ : BicolouredNet.IsAssociator φ₂ a₂ ψ₂ b₂ α₂) :
    ∃ e : (⟨A, N, P, P₂, X⟩ : SectorObj) ≅ ⟨A, N, Q, Q₂, Y⟩,
      SectorObj.upperFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id N.net, α.hom, α.bijective,
        α.natural, α.natural_white, α.natural_black⟩ :
          (⟨A, N, P⟩ : DefectObj) ⟶ ⟨A, N, Q⟩) ∧
      SectorObj.lowerFunctor.map e.hom = (⟨NetIso.id A.net, NetIso.id N.net, α₂.hom, α₂.bijective,
        α₂.natural, α₂.natural_white, α₂.natural_black⟩ :
          (⟨A, N, P₂⟩ : DefectObj) ⟶ ⟨A, N, Q₂⟩) ∧
      IsTripleAssociator c₁ c₃ c₂ c₄ (SectorHom.toCLM e.hom) := by
  obtain ⟨W, hup, hlow, htriple⟩ := exists_horizontalAssociator B.isConformal C.isConformal hα hα₂
    (H := H.sector) (K := K.sector) (L := L.sector) ⟨S, c₁.product⟩ ⟨T, c₂.product⟩ c₃.product
    c₄.product (U₁ := c₁.iso) c₁.isHorizontalFusionUnitary.halves (U₂ := c₂.iso)
    c₂.isHorizontalFusionUnitary.halves (U₃ := c₃.iso) c₃.isHorizontalFusionUnitary.halves
    (U₄ := c₄.iso) c₄.isHorizontalFusionUnitary.halves
  obtain ⟨e, hu, hl, he⟩ := exists_sectorIso_of_halves (H := X) (K := Y)
    ⟨α.hom, α.bijective, α.natural, α.natural_white, α.natural_black⟩
    ⟨α₂.hom, α₂.bijective, α₂.natural, α₂.natural_white, α₂.natural_black⟩ W hup hlow
  exact ⟨e, hu, hl, fun ξ η θ ζ hθ => (he _).trans (htriple ξ η θ ζ hθ)⟩

/-- **The associator is natural** for the values of horizontal fusion on morphisms. -/
theorem IsTripleAssociator.natural {W : X.sector.space →L[ℂ] Y.sector.space}
    (hW : IsTripleAssociator c₁ c₃ c₂ c₄ W) {W' : X'.sector.space →L[ℂ] Y'.sector.space}
    (hW' : IsTripleAssociator c₁' c₃' c₂' c₄' W')
    {f : SectorHom ⟨A, B, D₁, E₁, H⟩ ⟨A', B', D₁', E₁', H'⟩}
    {g : SectorHom ⟨B, C, D₂, E₂, K⟩ ⟨B', C', D₂', E₂', K'⟩}
    {h : SectorHom ⟨C, N, D₃, E₃, L⟩ ⟨C', N', D₃', E₃', L'⟩}
    {m₁ : SectorHom ⟨A, C, D₁₂, E₁₂, M₁⟩ ⟨A', C', D₁₂', E₁₂', M₁'⟩}
    {m₂ : SectorHom ⟨B, N, D₂₃, E₂₃, M₂⟩ ⟨B', N', D₂₃', E₂₃', M₂'⟩}
    (hm₂ : m₂.src = g.src)
    {T₁ : X.sector.space →L[ℂ] X'.sector.space} {T₂ : Y.sector.space →L[ℂ] Y'.sector.space}
    (v₁ : IsHorizontalValue c₁ c₁' f g m₁.toCLM) (v₂ : IsHorizontalValue c₂ c₂' g h m₂.toCLM)
    (v₃ : IsHorizontalValue c₃ c₃' m₁ h T₁) (v₄ : IsHorizontalValue c₄ c₄' f m₂ T₂) :
    W' ∘L T₁ = T₂ ∘L W := by
  obtain ⟨WB, v₁⟩ := v₁
  obtain ⟨WC, v₂⟩ := v₂
  obtain ⟨WC', v₃⟩ := v₃
  obtain ⟨WB', v₄⟩ := v₄
  obtain rfl : WB' = WB := by
    have hW := v₄.isCanonicalUnitary
    rw [hm₂] at hW
    exact hW.unique (g.src.bijective gluingInterval) v₁.isCanonicalUnitary
  obtain rfl : WC' = WC :=
    v₃.isCanonicalUnitary.unique (h.src.bijective gluingInterval) v₂.isCanonicalUnitary
  refine ext_of_triples c₁ c₃ fun ξ η θ ζ hθ => ?_
  obtain ⟨ξ', hξ⟩ := v₁.exists_boundedVector ξ
  obtain ⟨η', hη⟩ := v₂.exists_boundedVector η
  obtain ⟨θ', hθ'⟩ := v₃.exists_boundedVector θ
  have e₁ : ∀ w, θ'.1 w = c₁'.iso (c₁'.product.tmul ξ' (η'.1 w)) := fun w => by
    obtain ⟨v, rfl⟩ := WC'.surjective w
    refine (hθ' v).trans ((congrArg m₁.toCLM (hθ v)).trans ?_)
    rw [hη v]
    exact (c₁'.iso.apply_symm_apply _).symm.trans (congrArg c₁'.iso (v₁.map_tmul ξ ξ' (η.1 v) hξ))
  have e₂ : T₁ (c₃.iso (c₃.product.tmul θ ζ)) = c₃'.iso (c₃'.product.tmul θ' (h.toCLM ζ)) :=
    (c₃'.iso.apply_symm_apply _).symm.trans (congrArg c₃'.iso (v₃.map_tmul θ θ' ζ hθ'))
  have e₃ : m₂.toCLM (c₂.iso (c₂.product.tmul η ζ)) =
      c₂'.iso (c₂'.product.tmul η' (h.toCLM ζ)) :=
    (c₂'.iso.apply_symm_apply _).symm.trans (congrArg c₂'.iso (v₂.map_tmul η η' ζ hη))
  show W' (T₁ _) = T₂ (W _)
  rw [e₂, hW' ξ' η' θ' _ e₁, hW ξ η θ ζ hθ, ← e₃]
  exact (congrArg c₄'.iso (v₄.map_tmul ξ ξ' (c₂.iso (c₂.product.tmul η ζ)) hξ)).symm.trans
    (c₄'.iso.apply_symm_apply _)

/-- **A square of the associator commutes** as soon as its values on the two defects do and its
sides are the values of horizontal fusion on morphisms. -/
theorem IsTripleAssociator.comm {e : (⟨A, N, P, P₂, X⟩ : SectorObj) ⟶ ⟨A, N, Q, Q₂, Y⟩}
    (hW : IsTripleAssociator c₁ c₃ c₂ c₄ (SectorHom.toCLM e))
    {e' : (⟨A', N', P', P₂', X'⟩ : SectorObj) ⟶ ⟨A', N', Q', Q₂', Y'⟩}
    (hW' : IsTripleAssociator c₁' c₃' c₂' c₄' (SectorHom.toCLM e'))
    {f : SectorHom ⟨A, B, D₁, E₁, H⟩ ⟨A', B', D₁', E₁', H'⟩}
    {g : SectorHom ⟨B, C, D₂, E₂, K⟩ ⟨B', C', D₂', E₂', K'⟩}
    {h : SectorHom ⟨C, N, D₃, E₃, L⟩ ⟨C', N', D₃', E₃', L'⟩}
    {m₁ : SectorHom ⟨A, C, D₁₂, E₁₂, M₁⟩ ⟨A', C', D₁₂', E₁₂', M₁'⟩}
    {m₂ : SectorHom ⟨B, N, D₂₃, E₂₃, M₂⟩ ⟨B', N', D₂₃', E₂₃', M₂'⟩}
    {k : (⟨A, N, P, P₂, X⟩ : SectorObj) ⟶ ⟨A', N', P', P₂', X'⟩}
    {l : (⟨A, N, Q, Q₂, Y⟩ : SectorObj) ⟶ ⟨A', N', Q', Q₂', Y'⟩}
    (hm₂ : m₂.src = g.src)
    (v₁ : IsHorizontalValue c₁ c₁' f g m₁.toCLM) (v₂ : IsHorizontalValue c₂ c₂' g h m₂.toCLM)
    (v₃ : IsHorizontalValue c₃ c₃' m₁ h (SectorHom.toCLM k))
    (v₄ : IsHorizontalValue c₄ c₄' f m₂ (SectorHom.toCLM l))
    (hu : SectorObj.upperFunctor.map k ≫ SectorObj.upperFunctor.map e' =
      SectorObj.upperFunctor.map e ≫ SectorObj.upperFunctor.map l)
    (hl : SectorObj.lowerFunctor.map k ≫ SectorObj.lowerFunctor.map e' =
      SectorObj.lowerFunctor.map e ≫ SectorObj.lowerFunctor.map l) : k ≫ e' = e ≫ l :=
  SectorHom.ext (congrArg DefectHom.src hu :) (congrArg DefectHom.tgt hu :)
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hu :))
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hl :))
    (hW.natural hW' hm₂ v₁ v₂ v₃ v₄)

end FieldTheoryResults.ConformalNets

end
