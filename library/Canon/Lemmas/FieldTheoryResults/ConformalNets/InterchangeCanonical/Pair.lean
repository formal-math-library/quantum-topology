/-
Fused maps between horizontal fusions, read on the sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Interchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusedOperator
import Canon.FieldTheoryResults.ConformalNets.Fused

/-!
# Fused maps between horizontal fusions

Maps of the two factors of a horizontal fusion that commute with the gluing interval have one
fused map between the fusions. It commutes with the upper halves when they do, its entries are
fused from theirs, and it is natural in fused operators.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsPairMap`: the fused map.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isPairMap_resolution`: fused maps exist, and resolutions give
  resolutions.
* `FieldTheoryResults.ConformalNets.IsPairMap.entry`: their entries.
* `FieldTheoryResults.ConformalNets.IsPairMap.natural`: their naturality.
-/

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

section General

variable {A B C : Net} {D₁ D₁' E₁ E₁' : BicolouredNet A B} {D₂ D₂' E₂ E₂' : BicolouredNet B C}
  {F₁ F₁' F₂ F₂' : BicolouredNet A C} {S : StandardForm (B.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂}
  {φ' : BicolouredNet.Fusion D₁' D₂' F₁'} {ψ' : BicolouredNet.Fusion E₁' E₂' F₂'}
  {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector F₁ F₂}
  {H' : Sector D₁' E₁'} {K' : Sector D₂' E₂'} {L' : Sector F₁' F₂'}
  {c : HorizontalFusion S φ ψ H K L} {c' : HorizontalFusion S φ' ψ' H' K' L'}
  {a : H'.space →L[ℂ] H.space} {b : K'.space →L[ℂ] K.space} {M M' : L'.space →L[ℂ] L.space}

/-- `M` is the fused map of `a` and `b` between the horizontal fusions. -/
def IsPairMap (c' : HorizontalFusion S φ' ψ' H' K' L') (c : HorizontalFusion S φ ψ H K L)
    (a : H'.space →L[ℂ] H.space) (b : K'.space →L[ℂ] K.space) (M : L'.space →L[ℂ] L.space) :
    Prop :=
  IsFusedPair c'.product c.product a b
    ((c.iso.symm : L.space →L[ℂ] c.product.toBimodule.space) ∘L M ∘L
      (c'.iso : c'.product.toBimodule.space →L[ℂ] L'.space))

/-- Maps out of a horizontal fusion that agree on elementary tensors are equal. -/
theorem HorizontalFusion.ext_tmul {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (c : HorizontalFusion S φ ψ H K L) {P Q : L.space →L[ℂ] X}
    (h : ∀ ξ η, P (c.iso (c.product.tmul ξ η)) = Q (c.iso (c.product.tmul ξ η))) : P = Q := by
  have key : P ∘L (c.iso : c.product.toBimodule.space →L[ℂ] L.space) =
      Q ∘L (c.iso : c.product.toBimodule.space →L[ℂ] L.space) := c.product.ext_tmul h
  ext v
  obtain ⟨w, rfl⟩ := c.iso.surjective v
  exact DFunLike.congr_fun key w

/-- The value of a fused map on elementary tensors. -/
theorem IsPairMap.apply (h : IsPairMap c' c a b M) (ξ : S.boundedVectors H'.firstBimodule)
    (ξ' : S.boundedVectors H.firstBimodule) (η : K'.space)
    (e : (ξ'.1 : S.space →L[ℂ] H.space) = a ∘L (ξ.1 : S.space →L[ℂ] H'.space)) :
    M (c'.iso (c'.product.tmul ξ η)) = c.iso (c.product.tmul ξ' (b η)) :=
  c.iso.symm_apply_eq.1 (h ξ ξ' η e)

/-- **Fused maps of resolutions exist and resolve the fusion.** -/
theorem exists_isPairMap_resolution (c' : HorizontalFusion S φ' ψ' H' K' L')
    (c : HorizontalFusion S φ ψ H K L) {ι ι' : Type}
    {T : ι → (H'.space →L[ℂ] H.space)} {T' : ι' → (K'.space →L[ℂ] K.space)}
    (ha : ∀ i, CommutesFirst H' H (T i)) (hb : ∀ j, CommutesSecond K' K (T' j)) :
    ∃ M : ι × ι' → (L'.space →L[ℂ] L.space),
      (∀ p, IsPairMap c' c (T p.1) (T' p.2) (M p)) ∧
        (IsResolution T → IsResolution T' → IsResolution M) := by
  let R₁ := VonNeumannAlgebra.ConnesFusion.fusion S H.firstBimodule K'.secondBimodule
  let m : ι × ι' → (c'.product.toBimodule.space →L[ℂ] c.product.toBimodule.space) := fun p =>
    R₁.mapSecond c.product (T' p.2) (hb p.2) ∘L c'.product.mapFirst R₁ (T p.1) (ha p.1)
  refine ⟨fun p => (c.iso : c.product.toBimodule.space →L[ℂ] L.space) ∘L m p ∘L
    (c'.iso.symm : L'.space →L[ℂ] c'.product.toBimodule.space), fun p ξ ξ' η e => ?_,
    fun hT hT' => IsResolution.conj ?_ c'.iso.symm c.iso⟩
  · show c.iso.symm (c.iso (m p (c'.iso.symm (c'.iso (c'.product.tmul ξ η))))) = _
    rw [c.iso.symm_apply_apply, c'.iso.symm_apply_apply]
    exact ((congrArg (R₁.mapSecond c.product _ (hb p.2))
      (c'.product.mapFirst_tmul R₁ _ (ha p.1) ξ η)).trans
        (R₁.mapSecond_tmul c.product _ (hb p.2) _ η)).trans (tmul_congr c.product e.symm rfl)
  · exact (IsResolution.mapFirst (X := H'.firstBimodule) (X₀ := H.firstBimodule) hT ha
      c'.product R₁).comp (IsResolution.mapSecond (Y := K'.secondBimodule)
        (Y₀ := K.secondBimodule) hT' hb R₁ c.product)

/-- **A fused map exists.** -/
theorem exists_isPairMap (c' : HorizontalFusion S φ' ψ' H' K' L')
    (c : HorizontalFusion S φ ψ H K L) (ha : CommutesFirst H' H a) (hb : CommutesSecond K' K b) :
    ∃ M, IsPairMap c' c a b M :=
  let ⟨M, hM, _⟩ := exists_isPairMap_resolution c' c (T := fun _ : Unit => a)
    (T' := fun _ : Unit => b) (fun _ => ha) fun _ => hb
  ⟨M ((), ()), hM ((), ())⟩

/-- A fused map is unique. -/
theorem IsPairMap.unique (ha : CommutesFirst H' H a) (h : IsPairMap c' c a b M)
    (h' : IsPairMap c' c a b M') : M = M' :=
  c'.ext_tmul fun ξ η => by
    let ξ' := S.boundedVectorsComp (X := H'.firstBimodule) (X' := H.firstBimodule) a ha ξ
    exact (h.apply ξ ξ' η rfl).trans (h'.apply ξ ξ' η rfl).symm

/-- An operator read on both sides of a fused map. -/
theorem IsPairMap.read (ha : CommutesFirst H' H a) (h : IsPairMap c' c a b M)
    {o' : L'.space →L[ℂ] L'.space} {o : L.space →L[ℂ] L.space}
    {x' : H'.space →L[ℂ] H'.space} {x : H.space →L[ℂ] H.space}
    {y' : K'.space →L[ℂ] K'.space} {y : K.space →L[ℂ] K.space}
    (hx' : CommutesFirst H' H' x') (hx : CommutesFirst H H x)
    (ho' : IsFusedPair c'.product c'.product x' y'
      ((c'.iso.symm : L'.space →L[ℂ] c'.product.toBimodule.space) ∘L o' ∘L
        (c'.iso : c'.product.toBimodule.space →L[ℂ] L'.space)))
    (ho : IsFusedPair c.product c.product x y
      ((c.iso.symm : L.space →L[ℂ] c.product.toBimodule.space) ∘L o ∘L
        (c.iso : c.product.toBimodule.space →L[ℂ] L.space)))
    (e₁ : a ∘L x' = x ∘L a) (e₂ : b ∘L y' = y ∘L b) : M ∘L o' = o ∘L M := by
  refine c'.ext_tmul fun ξ η => ?_
  let ξa := S.boundedVectorsComp (X := H'.firstBimodule) (X' := H.firstBimodule) a ha ξ
  let ξx := S.boundedVectorsComp (X := H'.firstBimodule) (X' := H'.firstBimodule) x' hx' ξ
  let ξax := S.boundedVectorsComp (X := H.firstBimodule) (X' := H.firstBimodule) x hx ξa
  show M (o' (c'.iso (c'.product.tmul ξ η))) = o (M (c'.iso (c'.product.tmul ξ η)))
  refine (congrArg M (c'.iso.symm_apply_eq.1 (ho' ξ ξx η rfl))).trans
    (Eq.trans ?_ ((congrArg o (h.apply ξ ξa η rfl)).trans
      (c.iso.symm_apply_eq.1 (ho ξa ξax (b η) rfl))).symm)
  have hax : (ξax.1 : S.space →L[ℂ] H.space) = a ∘L (ξx.1 : S.space →L[ℂ] H'.space) :=
    ContinuousLinearMap.ext fun v => (DFunLike.congr_fun e₁ (ξ.1 v)).symm
  exact (h.apply ξx ξax (y' η) hax).trans
    (congrArg (fun z => c.iso (c.product.tmul ξax z)) (DFunLike.congr_fun e₂ η))

end General

variable {A B C : Net} {D₁ E₁ E₁' : BicolouredNet A B} {D₂ E₂ E₂' : BicolouredNet B C}
  {F₁ F₂ F₂' : BicolouredNet A C} {S : StandardForm (B.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂}
  {ψ' : BicolouredNet.Fusion E₁' E₂' F₂'}
  {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector F₁ F₂}
  {H' : Sector D₁ E₁'} {K' : Sector D₂ E₂'} {L' : Sector F₁ F₂'}
  {c : HorizontalFusion S φ ψ H K L} {c' : HorizontalFusion S φ ψ' H' K' L'}
  {a a' : H'.space →L[ℂ] H.space} {b b' : K'.space →L[ℂ] K.space} {M M' : L'.space →L[ℂ] L.space}

/-- A fused map of maps that commute with the upper halves commutes with the upper half. -/
theorem IsPairMap.comp_upper (ha : CommutesFirst H' H a) (h : IsPairMap c' c a b M)
    (hau : ∀ x, a ∘L H'.upper _ isUpper_leftPart x = H.upper _ isUpper_leftPart x ∘L a)
    (hbu : ∀ y, b ∘L K'.upper _ isUpper_rightPart y = K.upper _ isUpper_rightPart y ∘L b)
    (z : (F₁.alg standard).Elements) :
    M ∘L L'.upper _ isUpper_standard z = L.upper _ isUpper_standard z ∘L M := by
  refine Sector.comp_eq_of_generated (M := F₁.alg standard)
    (f₁ := φ.left standard)
    (f₂ := φ.right standard)
    (L'.upper_normal _ isUpper_standard) (L.upper_normal _ isUpper_standard)
    (fun x => map_star (φ.left standard).toStarAlgHom x)
    (fun y => map_star (φ.right standard).toStarAlgHom y)
    (φ.generate standard) M (fun x => ?_) (fun y => ?_) z
  · exact h.read ha (fun y => H'.firstBimodule.left_right_comm x y)
      (fun y => H.firstBimodule.left_right_comm x y)
      (isFusedPair_of_actsOnFirst (c'.isHorizontalFusionUnitary.halves.1 x))
      (isFusedPair_of_actsOnFirst (c.isHorizontalFusionUnitary.halves.1 x)) (hau x)
      ((comp_one_eq b).trans (one_comp_eq b).symm)
  · exact h.read ha (fun _ => (one_comp_eq _).trans (comp_one_eq _).symm)
      (fun _ => (one_comp_eq _).trans (comp_one_eq _).symm)
      (isFusedPair_of_actsOnSecond (c'.isHorizontalFusionUnitary.halves.2.1 y))
      (isFusedPair_of_actsOnSecond (c.isHorizontalFusionUnitary.halves.2.1 y))
      ((comp_one_eq a).trans (one_comp_eq a).symm) (hbu y)

/-- **Fused maps have fused entries.** -/
theorem IsPairMap.entry (ha' : CommutesFirst H' H a')
    (hb' : CommutesSecond K' K b') (h : IsPairMap c' c a b M) (h' : IsPairMap c' c a' b' M')
    {o' : L'.space →L[ℂ] L'.space} {x' : H'.space →L[ℂ] H'.space} {y' : K'.space →L[ℂ] K'.space}
    (hx' : CommutesFirst H' H' x')
    (ho' : IsFusedPair c'.product c'.product x' y'
      ((c'.iso.symm : L'.space →L[ℂ] c'.product.toBimodule.space) ∘L o' ∘L
        (c'.iso : c'.product.toBimodule.space →L[ℂ] L'.space)))
    {x : (E₁.alg standard.reverse.leftPart).Elements}
    {y : (E₂.alg standard.reverse.rightPart).Elements}
    (e₁ : a ∘L x' ∘L a'.adjoint = H.lower _ isLower_leftPart x)
    (e₂ : b ∘L y' ∘L b'.adjoint = K.lower _ isLower_rightPart y) :
    M ∘L o' ∘L M'.adjoint =
      L.lower _ isLower_standard_reverse (ψ.left _ x * ψ.right _ y) := by
  let m' : c'.product.toBimodule.space →L[ℂ] c.product.toBimodule.space :=
    (c.iso.symm : L.space →L[ℂ] c.product.toBimodule.space) ∘L M' ∘L
      (c'.iso : c'.product.toBimodule.space →L[ℂ] L'.space)
  have hM' : M' = (c.iso.toContinuousLinearEquiv : c.product.toBimodule.space →L[ℂ] L.space) ∘L
      m' ∘L (c'.iso.symm.toContinuousLinearEquiv : L'.space →L[ℂ] c'.product.toBimodule.space) :=
    ContinuousLinearMap.ext fun v => by
      show M' v = c.iso (c.iso.symm (M' (c'.iso (c'.iso.symm v))))
      rw [c.iso.apply_symm_apply, c'.iso.apply_symm_apply]
  have hh := h.comp (hx'.comp ha'.adjoint) (ho'.comp ha'.adjoint (IsFusedPair.adjoint h' ha' hb'))
  rw [e₁, e₂] at hh
  obtain ⟨-, -, h₃, h₄⟩ := c.isHorizontalFusionUnitary.halves
  have hprod := (isFusedPair_of_actsOnFirst (h₃ x)).comp
    (a := (1 : H.space →L[ℂ] H.space))
    (fun _ => (one_comp_eq _).trans (comp_one_eq _).symm) (isFusedPair_of_actsOnSecond (h₄ y))
  rw [comp_one_eq, one_comp_eq] at hprod
  have e := hh.unique (lower_leftPart_comp_right H x) hprod
  refine ContinuousLinearMap.ext fun v => c.iso.symm.injective ?_
  obtain ⟨w, rfl⟩ := c.iso.surjective v
  have hw : M'.adjoint (c.iso w) = c'.iso (m'.adjoint w) := by
    rw [hM', adjoint_conj, c.iso.symm_apply_apply]
    rfl
  show c.iso.symm (M (o' (M'.adjoint (c.iso w)))) = _
  rw [hw, map_mul]
  refine Eq.trans ?_ ((DFunLike.congr_fun e w).trans ?_)
  · show _ = c.iso.symm (M (c'.iso (c'.iso.symm (o' (c'.iso (m'.adjoint w))))))
    rw [c'.iso.apply_symm_apply]
  · show c.iso.symm (L.lower _ _ (ψ.left _ x) (c.iso (c.iso.symm
      (L.lower _ _ (ψ.right _ y) (c.iso w))))) = _
    rw [c.iso.apply_symm_apply]
    rfl

variable {A₂ B₂ C₂ : Net} {D₁₂ E₁₂ E₁₂' : BicolouredNet A₂ B₂} {D₂₂ E₂₂ E₂₂' : BicolouredNet B₂ C₂}
  {F₁₂ F₂₂ F₂₂' : BicolouredNet A₂ C₂} {S₂ : StandardForm (B₂.alg gluingInterval).alg}
  {φ₂ : BicolouredNet.Fusion D₁₂ D₂₂ F₁₂} {ψ₂ : BicolouredNet.Fusion E₁₂ E₂₂ F₂₂}
  {ψ₂' : BicolouredNet.Fusion E₁₂' E₂₂' F₂₂'}
  {H₂ : Sector D₁₂ E₁₂} {K₂ : Sector D₂₂ E₂₂} {L₂ : Sector F₁₂ F₂₂}
  {H₂' : Sector D₁₂ E₁₂'} {K₂' : Sector D₂₂ E₂₂'} {L₂' : Sector F₁₂ F₂₂'}
  {c₂ : HorizontalFusion S₂ φ₂ ψ₂ H₂ K₂ L₂} {c₂' : HorizontalFusion S₂ φ₂ ψ₂' H₂' K₂' L₂'}
  {a₂ : H₂'.space →L[ℂ] H₂.space} {b₂ : K₂'.space →L[ℂ] K₂.space}
  {M₂ : L₂'.space →L[ℂ] L₂.space}

/-- **Fused maps are natural**: fused operators that carry the two pairs of maps to each other
carry the one fused map to the other. -/
theorem IsPairMap.natural (ha : CommutesFirst H' H a) (ha₂ : CommutesFirst H₂' H₂ a₂)
    (h : IsPairMap c' c a b M) (h₂ : IsPairMap c₂' c₂ a₂ b₂ M₂)
    {σ : NormalStarAlgHom (B.alg gluingInterval).alg (B₂.alg gluingInterval).alg}
    {U : S.space ≃ₗᵢ[ℂ] S₂.space} {f : H.space →L[ℂ] H₂.space} {g : K.space →L[ℂ] K₂.space}
    {f' : H'.space →L[ℂ] H₂'.space} {g' : K'.space →L[ℂ] K₂'.space}
    {P : L.space →L[ℂ] L₂.space} {P' : L'.space →L[ℂ] L₂'.space}
    (hP : IsFusedOperator σ c.product c₂.product U f g
      ((c₂.iso.symm : L₂.space →L[ℂ] c₂.product.toBimodule.space) ∘L P ∘L
        (c.iso : c.product.toBimodule.space →L[ℂ] L.space)))
    (hP' : IsFusedOperator σ c'.product c₂'.product U f' g'
      ((c₂'.iso.symm : L₂'.space →L[ℂ] c₂'.product.toBimodule.space) ∘L P' ∘L
        (c'.iso : c'.product.toBimodule.space →L[ℂ] L'.space)))
    (e₁ : a₂ ∘L f' = f ∘L a) (e₂ : b₂ ∘L g' = g ∘L b) : M₂ ∘L P' = P ∘L M := by
  refine c'.ext_tmul fun ξ η => ?_
  obtain ⟨ξ', hξ⟩ := hP'.exists_boundedVector ξ
  let ξa := S.boundedVectorsComp (X := H'.firstBimodule) (X' := H.firstBimodule) a ha ξ
  let ξa₂ := S₂.boundedVectorsComp (X := H₂'.firstBimodule) (X' := H₂.firstBimodule) a₂ ha₂ ξ'
  show M₂ (P' (c'.iso (c'.product.tmul ξ η))) = P (M (c'.iso (c'.product.tmul ξ η)))
  refine ((congrArg M₂ (c₂'.iso.symm_apply_eq.1 (hP'.map_tmul ξ ξ' η hξ))).trans
    (h₂.apply ξ' ξa₂ (g' η) rfl)).trans (Eq.trans ?_ (congrArg P (h.apply ξ ξa η rfl)).symm)
  refine Eq.trans ?_ (c₂.iso.symm_apply_eq.1 (hP.map_tmul ξa ξa₂ (b η) fun v =>
    (congrArg a₂ (hξ v)).trans (DFunLike.congr_fun e₁ (ξ.1 v)))).symm
  exact congrArg (fun z => c₂.iso (c₂.product.tmul ξa₂ z)) (DFunLike.congr_fun e₂ η)

end FieldTheoryResults.ConformalNets

end
