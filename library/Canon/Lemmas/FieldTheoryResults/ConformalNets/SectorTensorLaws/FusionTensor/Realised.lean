/-
A tensor product of fusions is realised on a fusion of tensor products of vacuum sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Over
import Canon.Lemmas.ConformalNet.TensorConformal
import Canon.ConformalNet.Fusion

/-!
# The realisation of a tensor product of two fusions of defects

Let two fusions be realised on horizontal fusions of vacuum sectors. The horizontal fusion of the
tensor products of these sectors is the tensor product of the two horizontal fusions, so the
tensor product of the two realisations acts faithfully on it, the first defects on the first and
the second defects on the second space.

## Main results

* `FieldTheoryResults.ConformalNets.injective_of_isTensorRep`: tensor products of faithful representations
  are faithful.
* `FieldTheoryResults.ConformalNets.exists_realised_tensor`: the realisation.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

/-- A tensor product of two faithful normal representations is faithful. -/
theorem injective_of_isTensorRep {M N R H K : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [CompleteSpace M] [NormedAddCommGroup N] [InnerProductSpace ℂ N] [CompleteSpace N]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : VonNeumannAlgebra M} {B : VonNeumannAlgebra N} {C : VonNeumannAlgebra R}
    {e : NormalStarAlgHom C (spatialTensor A B)} (he : Function.Bijective e.toStarAlgHom)
    {π : A.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : IsNormalMap fun x => π x)
    (hπi : Function.Injective π) {θ : B.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hθ : IsNormalMap fun y => θ y) (hθi : Function.Injective θ)
    {f : C.toStarSubalgebra →⋆ₐ[ℂ] (HilbertTensor H K →L[ℂ] HilbertTensor H K)}
    (hf : IsTensorRep e π θ f) : Function.Injective f := by
  let ρ := IsNormalMap.toRange π hπ
  let ς := IsNormalMap.toRange θ hθ
  obtain ⟨Φ, hl, hr⟩ := NormalStarAlgHom.exists_tensor ρ ς
  have hΦ : Function.Injective Φ := NormalStarAlgHom.injective_of_factors ρ ς
    (fun x y h => hπi (congrArg Subtype.val h)) (fun x y h => hθi (congrArg Subtype.val h)) Φ hl hr
  have h : f = (Φ.comp e).rep := hom_ext_of_factors e he f (Φ.comp e).rep hf.1 (Φ.comp e).isNormal
    (fun z x hz => (hf.2.1 z x hz).trans
      (congrArg Subtype.val ((congrArg Φ hz).trans (hl x))).symm)
    fun z y hz => (hf.2.2 z y hz).trans
      (congrArg Subtype.val ((congrArg Φ hz).trans (hr y))).symm
  subst h
  exact fun x y hxy => he.1 (hΦ (Subtype.ext hxy))

/-- A normal representation read through a unitary. -/
theorem exists_rep_through_unitary {M X Y : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [CompleteSpace M] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {A : VonNeumannAlgebra M}
    (f : A.toStarSubalgebra →⋆ₐ[ℂ] (Y →L[ℂ] Y)) (hf : IsNormalMap fun z => f z)
    (e : X ≃ₗᵢ[ℂ] Y) :
    ∃ π : A.toStarSubalgebra →⋆ₐ[ℂ] (X →L[ℂ] X), IsNormalMap (fun z => π z) ∧
      (∀ z u, e (π z u) = f z (e u)) ∧ ∀ z z', π z = π z' → f z = f z' := by
  refine ⟨e.symm.conjStarAlgEquiv.toStarAlgHom.comp f, ?_, fun z u => e.apply_symm_apply _,
    fun z z' h => EquivLike.injective e.symm.conjStarAlgEquiv h⟩
  have h := hf.compress (e.toContinuousLinearEquiv : X →L[ℂ] Y)
    e.toLinearIsometry.norm_toContinuousLinearMap_le
  rwa [e.adjoint_eq_symm] at h

variable {A A' B B' C C' P Q R : Net} {τ : Net.TensorProduct A A' P}
  {σ : Net.TensorProduct B B' Q} {ρ : Net.TensorProduct C C' R}
  {D : BicolouredNet A B} {D' : BicolouredNet A' B'} {E : BicolouredNet B C}
  {E' : BicolouredNet B' C'} {DD : BicolouredNet P Q} {EE : BicolouredNet Q R}
  {F : BicolouredNet A C} {F' : BicolouredNet A' C'} {FF : BicolouredNet P R}

/-- **A tensor product of two fusions is realised** on the horizontal fusion of tensor products
of vacuum sectors. -/
theorem exists_realised_tensor (hB : B.IsConformal) (hB' : B'.IsConformal)
    [TopologicalSpace.SeparableSpace (D.alg standard).space]
    [TopologicalSpace.SeparableSpace (D'.alg standard).space]
    [TopologicalSpace.SeparableSpace (E.alg standard).space]
    [TopologicalSpace.SeparableSpace (E'.alg standard).space]
    (χD : BicolouredNet.TensorProduct τ σ D D' DD) (χE : BicolouredNet.TensorProduct σ ρ E E' EE)
    (χ : BicolouredNet.TensorProduct τ ρ F F' FF) (φ : BicolouredNet.Fusion D E F)
    (φ' : BicolouredNet.Fusion D' E' F')
    {l : NormalStarAlgHom (DD.alg standard.leftPart).alg (FF.alg standard).alg}
    {r : NormalStarAlgHom (EE.alg standard.rightPart).alg (FF.alg standard).alg}
    (hl : IsTensorMap (χD.iso standard.leftPart) (χ.iso standard) (φ.left standard)
      (φ'.left standard) l)
    (hr : IsTensorMap (χE.iso standard.rightPart) (χ.iso standard) (φ.right standard)
      (φ'.right standard) r) :
    ∃ (H : ConformalNet.Sector DD DD) (K : ConformalNet.Sector EE EE), H.IsVacuum ∧ K.IsVacuum ∧
      ∃ (G : Sector.Gluing H K)
        (π : (FF.alg standard).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)),
        Function.Injective π ∧ IsNormalMap (fun z => π z) ∧
          (∀ x, G.ActsOnFirst (H.upper _ BiInterval.isUpper_leftPart x) (π (l x))) ∧
          ∀ y, G.ActsOnSecond (K.upper _ BiInterval.isUpper_rightPart y) (π (r y)) := by
  obtain ⟨H₁, K₁, hH₁, hK₁, G₁, π₁, hπ₁, hn₁, hf₁, hs₁⟩ := φ.realised
  obtain ⟨H₂, K₂, hH₂, hK₂, G₂, π₂, hπ₂, hn₂, hf₂, hs₂⟩ := φ'.realised
  obtain ⟨HH, U, hU⟩ := Sector.exists_tensorProduct χD χD H₁ H₂
  obtain ⟨KK, V, hV⟩ := Sector.exists_tensorProduct χE χE K₁ K₂
  have := hB.separable gluingInterval
  have := hB'.separable gluingInterval
  have hHH : HH.IsVacuum := hU.isVacuum hH₁ hH₂ (.id _) Function.bijective_id (.id _)
    Function.bijective_id
  have hKK : KK.IsVacuum := hV.isVacuum hK₁ hK₂ (.id _) Function.bijective_id (.id _)
    Function.bijective_id
  let eB := σ.iso gluingInterval
  have heB : Function.Bijective eB.toStarAlgHom := σ.bijective _
  obtain ⟨ιB, -, hιB'⟩ := eB.exists_inverse heB
  have hB₀ : ∀ y, eB (ιB y) = y := fun y => congrArg (fun f => f y) hιB'
  obtain ⟨T, q, hq₁, hq₂, hq₁', hq₂', -⟩ := G₁.std.exists_tensor G₂.std
  obtain ⟨F₀⟩ := T.nonempty_relativeTensorProduct (HH.firstBimodule.restrict (.id _) ιB)
    (KK.secondBimodule.restrict ιB (.id _))
  obtain ⟨e, he, hel, -⟩ := F₀.exists_tensorEquiv G₁.product G₂.product q hq₁ hq₂ hq₁' hq₂'
    U (fun y v => (hU.2.1 _ _ _ v).1 _ (σ.map_left toGluingBlack _ y (hB₀ _)))
    (fun y v => (hU.2.1 _ _ _ v).2 _ (σ.map_right toGluingBlack _ y (hB₀ _)))
    V (fun x v => (hV.1 _ _ _ v).1 _ (σ.map_left toGluingWhite _ x (hB₀ _)))
    (fun x v => (hV.1 _ _ _ v).2 _ (σ.map_right toGluingWhite _ x (hB₀ _)))
  let R₀ := F₀.pullbackMiddle eB heB ιB hB₀
  let G : Sector.Gluing HH KK := ⟨T.pullback eB heB, R₀⟩
  let e' : G.space ≃ₗᵢ[ℂ] HilbertTensor G₁.space G₂.space := e
  obtain ⟨f, hf⟩ := exists_isTensorRep (χ.iso standard) π₁ hn₁ π₂ hn₂
  obtain ⟨π₀, hπn₀, hval₀, hπi₀⟩ := exists_rep_through_unitary f hf.1 e'
  let π : (FF.alg standard).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) := π₀
  have hπn : IsNormalMap fun z => π z := hπn₀
  have hval : ∀ z u, e' (π z u) = f z (e' u) := hval₀
  have hπi : Function.Injective π := fun z z' h =>
    injective_of_isTensorRep (χ.bijective standard) hn₁ hπ₁ hn₂ hπ₂ hf (hπi₀ z z' h)
  have hlone : ∀ {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
      [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (a : E₁ →L[ℂ] E₁) (b : E₂ →L[ℂ] E₂),
      b = 1 → map a b = leftAmp a := fun a b hb => by rw [hb, leftAmp_eq_map]
  have hrone : ∀ {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
      [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (a : E₁ →L[ℂ] E₁) (b : E₂ →L[ℂ] E₂),
      a = 1 → map a b = rightAmp b := fun a b ha => by rw [ha, rightAmp_eq_map]
  have hfirst : ∀ {G' : Type} [NormedAddCommGroup G'] [InnerProductSpace ℂ G']
      {a b : G' →L[ℂ] G'}, a = b → ∀ u, a u = b u := fun h u => DFunLike.congr_fun h u
  -- on the first space the realisation is the left action of the fusion
  have hG₁ : ∀ x, π₁ (φ.left standard x) = G₁.product.toBimodule.left x := fun x =>
    G₁.product.ext_tmul fun ξ η => by
      rw [G₁.product.left_tmul_comp]
      exact hf₁ x ξ (G₁.std.boundedVectorsComp (H₁.firstBimodule.left x)
        (ConnesFusion.left_comp_right H₁.firstBimodule x) ξ) η rfl
  have hG₂ : ∀ x, π₂ (φ'.left standard x) = G₂.product.toBimodule.left x := fun x =>
    G₂.product.ext_tmul fun ξ η => by
      rw [G₂.product.left_tmul_comp]
      exact hf₂ x ξ (G₂.std.boundedVectorsComp (H₂.firstBimodule.left x)
        (ConnesFusion.left_comp_right H₂.firstBimodule x) ξ) η rfl
  have hleft : π.comp l.toStarAlgHom = R₀.toBimodule.left := by
    refine hom_ext_of_factors (χD.iso standard.leftPart) (χD.bijective _) _ _ (hπn.comp l)
      R₀.toBimodule.left_normal (fun z x hz => ?_) (fun z y hz => ?_)
    · refine ContinuousLinearMap.ext fun u => e'.injective ((hval (l z) u).trans ?_)
      refine ((DFunLike.congr_fun (hf.2.1 _ _ (hl.1 z x hz)) (e' u)).trans ?_).trans
        ((hel z x 1 (fun v => ((hU.2.2.1 _ _ z v).1 x hz).trans
          (hfirst (hlone _ _ (map_one H₂.firstBimodule.left)).symm _)) u).trans
          (hfirst (hlone _ _ (map_one G₂.product.toBimodule.left)) _)).symm
      exact hfirst (congrArg leftAmp (hG₁ x)) _
    · refine ContinuousLinearMap.ext fun u => e'.injective ((hval (l z) u).trans ?_)
      refine ((DFunLike.congr_fun (hf.2.2 _ _ (hl.2 z y hz)) (e' u)).trans ?_).trans
        ((hel z 1 y (fun v => ((hU.2.2.1 _ _ z v).2 y hz).trans
          (hfirst (hrone _ _ (map_one H₁.firstBimodule.left)).symm _)) u).trans
          (hfirst (hrone _ _ (map_one G₁.product.toBimodule.left)) _)).symm
      exact hfirst (congrArg rightAmp (hG₂ y)) _
  refine ⟨HH, KK, hHH, hKK, G, π, hπi, hπn, fun x ξ ξ' η hξ => ?_, fun y ξ η => ?_⟩
  · refine (hfirst (DFunLike.congr_fun hleft x) _).trans ?_
    exact R₀.left_tmul x ξ ξ' η hξ
  -- on the second space it is the action of the second factor
  · have hcomm : ∀ (z : (EE.alg standard.rightPart).Elements) (n : (Q.alg gluingInterval).Elements),
        KK.upper _ BiInterval.isUpper_rightPart z ∘L KK.secondBimodule.left n =
          KK.secondBimodule.left n ∘L KK.upper _ BiInterval.isUpper_rightPart z := fun z n =>
      (KK.white_upper_comm isWhite_gluingWhite BiInterval.isUpper_rightPart
        (by norm_num [BiInterval.standard, BiInterval.rightPart, gluingWhite]) _ z).symm
    let tb : G₁.std.boundedVectors H₁.firstBimodule → G₂.std.boundedVectors H₂.firstBimodule →
        T.boundedVectors (HH.firstBimodule.restrict (.id _) ιB) := fun ξ₁ ξ₂ =>
      ⟨_, RelativeTensorProduct.tensor_mem_boundedVectors q hq₁' hq₂' U
        (fun y v => (hU.2.1 _ _ _ v).1 _ (σ.map_left toGluingBlack _ y (hB₀ _)))
        (fun y v => (hU.2.1 _ _ _ v).2 _ (σ.map_right toGluingBlack _ y (hB₀ _))) ξ₁ ξ₂⟩
    have htb : ∀ ξ₁ ξ₂ v, U ((tb ξ₁ ξ₂).1 v) = map ξ₁.1 ξ₂.1 (q v) :=
      fun ξ₁ ξ₂ v => U.apply_symm_apply _
    let tb' : G₁.std.boundedVectors H₁.firstBimodule → G₂.std.boundedVectors H₂.firstBimodule →
        G.std.boundedVectors HH.firstBimodule := fun ξ₁ ξ₂ =>
      ⟨(tb ξ₁ ξ₂).1, mem_boundedVectors.2 fun n => by
        have h := mem_boundedVectors.1 (tb ξ₁ ξ₂).2 (eB n)
        change _ ∘L (T.right (eB n)).unop =
          (HH.firstBimodule.right (ιB (eB n))).unop ∘L _ at h
        rwa [show ιB (eB n) = n from heB.1 (hB₀ _)] at h⟩
    have hd := RelativeTensorProduct.dense_span_tensor (X₁ := H₁.firstBimodule)
      (X₂ := H₂.firstBimodule) (Y₁ := K₁.secondBimodule) (Y₂ := K₂.secondBimodule) F₀ q U V tb htb
    have hpair : ∀ z ξ₁ ξ₂ η₁ η₂ (p : K₁.space) (p' : K₂.space),
        V (KK.upper _ BiInterval.isUpper_rightPart z (V.symm (tensorVector η₁ η₂))) =
          tensorVector p p' →
        f (r z) (tensorVector (G₁.product.tmul ξ₁ η₁) (G₂.product.tmul ξ₂ η₂)) =
          tensorVector (G₁.product.tmul ξ₁ p) (G₂.product.tmul ξ₂ p') →
        π (r z) (G.product.tmul (tb' ξ₁ ξ₂) (V.symm (tensorVector η₁ η₂))) =
          G.product.tmul (tb' ξ₁ ξ₂)
            (KK.upper _ BiInterval.isUpper_rightPart z (V.symm (tensorVector η₁ η₂))) :=
      fun z ξ₁ ξ₂ η₁ η₂ p p' hb hfz => e'.injective <| by
        refine (hval _ _).trans ?_
        refine ((congrArg (f (r z)) (he ξ₁ ξ₂ (tb ξ₁ ξ₂) η₁ η₂ (htb ξ₁ ξ₂))).trans hfz).trans ?_
        refine (he ξ₁ ξ₂ (tb ξ₁ ξ₂) p p' (htb ξ₁ ξ₂)).symm.trans ?_
        exact congrArg (fun η => e (F₀.tmul (tb ξ₁ ξ₂) η))
          ((congrArg V.symm hb.symm).trans (V.symm_apply_apply _))
    have hgen : ∀ z, (∀ η₁ η₂, ∃ p p',
          V (KK.upper _ BiInterval.isUpper_rightPart z (V.symm (tensorVector η₁ η₂))) =
            tensorVector p p' ∧ ∀ ξ₁ ξ₂,
          f (r z) (tensorVector (G₁.product.tmul ξ₁ η₁) (G₂.product.tmul ξ₂ η₂)) =
            tensorVector (G₁.product.tmul ξ₁ p) (G₂.product.tmul ξ₂ p')) →
        G.product.creation ξ ∘L KK.upper _ BiInterval.isUpper_rightPart z =
          π (r z) ∘L G.product.creation ξ := fun z hz => by
      let M := G.product.mapSecond G.product (KK.upper _ BiInterval.isUpper_rightPart z) (hcomm z)
      have hM : π (r z) = M := by
        refine ContinuousLinearMap.ext_on hd ?_
        rintro _ ⟨⟨⟨ξ₁, η₁⟩, ⟨ξ₂, η₂⟩⟩, rfl⟩
        obtain ⟨p, p', hb, hfz⟩ := hz η₁ η₂
        exact (hpair z ξ₁ ξ₂ η₁ η₂ p p' hb (hfz ξ₁ ξ₂)).trans
          (G.product.mapSecond_tmul _ _ _ _ _).symm
      refine ContinuousLinearMap.ext fun η => ?_
      show G.product.tmul ξ _ = π (r z) (G.product.tmul ξ η)
      rw [hM]
      exact (G.product.mapSecond_tmul _ _ _ _ _).symm
    refine (DFunLike.congr_fun (comp_eq_comp_of_factors (χE.iso standard.rightPart)
      (χE.bijective _) (KK.upper _ BiInterval.isUpper_rightPart) (KK.upper_normal _ _)
      (π.comp r.toStarAlgHom) (hπn.comp r) (G.product.creation ξ)
      (fun z x hz => hgen z fun η₁ η₂ => ⟨_, η₂, ((hV.2.2.1 _ _ z _).1 x hz).trans
        ((congrArg (leftAmp _) (V.apply_symm_apply _)).trans (leftAmp_tensorVector _ _ _)),
        fun ξ₁ ξ₂ => (DFunLike.congr_fun (hf.2.1 _ _ (hr.1 z x hz)) _).trans
          ((leftAmp_tensorVector _ _ _).trans
            (congrArg (tensorVector · (G₂.product.tmul ξ₂ η₂)) (hs₁ x ξ₁ η₁)))⟩)
      (fun z w hz => hgen z fun η₁ η₂ => ⟨η₁, _, ((hV.2.2.1 _ _ z _).2 w hz).trans
        ((congrArg (rightAmp _) (V.apply_symm_apply _)).trans (rightAmp_tensorVector _ _ _)),
        fun ξ₁ ξ₂ => (DFunLike.congr_fun (hf.2.2 _ _ (hr.2 z w hz)) _).trans
          ((rightAmp_tensorVector _ _ _).trans
            (congrArg (tensorVector (G₁.product.tmul ξ₁ η₁)) (hs₂ w ξ₂ η₂)))⟩) y) η).symm

end FieldTheoryResults.ConformalNets
