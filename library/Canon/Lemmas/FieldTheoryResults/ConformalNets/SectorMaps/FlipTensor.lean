/-
Flip operators on tensor products of fused vacuum sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CommutatorImplementer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionFlip
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftComparison
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FlipParts
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TransferTensor

/-!
# Flip operators and tensor products

On the vacuum sector of a composite of tensor products of defects, read through the comparison
with the tensor product of the two composites, the parts act factorwise. So does the middle
interval, and the flip operator is the tensor product of the two flip operators.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.vacuumSplit_firstPartRep`,
  `FieldTheoryResults.ConformalNets.Operations.vacuumSplit_secondPartRep`: the parts.
* `FieldTheoryResults.ConformalNets.IsFlipOperator.vacuumSplit`: the flip operator.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (isUpper_standard)

variable {O : Operations} {A B N A' B' N' : FiniteNet}
  {D : Defect A B} {E : Defect B N} {D' : Defect A' B'} {E' : Defect B' N'}

namespace Operations

/-- An element of the upper half whose image under the comparison of composites lies in one factor
acts on that factor. -/
theorem vacuumSplit_upper (z : ((O.comp (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
      (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect).net.alg BiInterval.standard).Elements) :
    letI X := O.compObj ⟨A, B, D⟩ ⟨B, N, E⟩ rfl
    letI X' := O.compObj ⟨A', B', D'⟩ ⟨B', N', E'⟩ rfl
    letI s : _ ⟶ DefectObj.tensor X X' :=
      O.splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, N, E⟩) (X' := ⟨A', B', D'⟩)
        (Y' := ⟨B', N', E'⟩) rfl rfl
    (∀ x, (DefectObj.tensorProduct X X').iso BiInterval.standard
        (s.iso.hom BiInterval.standard z) = leftFactor _ x →
      O.vacuumSplit D E D' E' ∘L (O.vacuum _).sector.upper _ isUpper_standard z =
        leftAmp ((O.vacuum (O.comp D E)).sector.upper _ isUpper_standard x) ∘L
          O.vacuumSplit D E D' E') ∧
    ∀ y, (DefectObj.tensorProduct X X').iso BiInterval.standard
        (s.iso.hom BiInterval.standard z) = rightFactor _ y →
      O.vacuumSplit D E D' E' ∘L (O.vacuum _).sector.upper _ isUpper_standard z =
        rightAmp ((O.vacuum (O.comp D' E')).sector.upper _ isUpper_standard y) ∘L
          O.vacuumSplit D E D' E' := by
  let X := O.compObj ⟨A, B, D⟩ ⟨B, N, E⟩ rfl
  let X' := O.compObj ⟨A', B', D'⟩ ⟨B', N', E'⟩ rfl
  let s : _ ⟶ DefectObj.tensor X X' :=
    O.splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, N, E⟩) (X' := ⟨A', B', D'⟩) (Y' := ⟨B', N', E'⟩)
      rfl rfl
  let S := O.vacuumFunctor.map s
  let P := (O.vacuumFunctor.obj (DefectObj.tensor X X')).sector.sector
  have e : (SectorHom.upper S).hom BiInterval.standard z = s.iso.hom BiInterval.standard z :=
    (congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard z)
      (O.vacuumFunctor_map_boundary s).1 :)
  have hV := (O.isTensor_vacuumTensorSpace X X').2.2.1 BiInterval.standard isUpper_standard
    (s.iso.hom BiInterval.standard z)
  have hc : ∀ v, S.toCLM ((O.vacuum _).sector.upper _ isUpper_standard z v) =
      P.upper _ isUpper_standard (s.iso.hom BiInterval.standard z) (S.toCLM v) := fun v =>
    (DFunLike.congr_fun (SectorHom.comm_upper S BiInterval.standard isUpper_standard z) v).trans
      (congrArg (fun t => P.upper _ isUpper_standard t (S.toCLM v)) e)
  exact ⟨fun x hx => ContinuousLinearMap.ext fun v =>
      (congrArg (O.vacuumTensorSpace X X') (hc v)).trans ((hV _).1 x hx),
    fun y hy => ContinuousLinearMap.ext fun v =>
      (congrArg (O.vacuumTensorSpace X X') (hc v)).trans ((hV _).2 y hy)⟩

/-- The first part of a tensor product acts factorwise. -/
theorem vacuumSplit_firstPartRep
    (z : ((DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect.net.alg
      BiInterval.standard.leftPart).Elements) :
    (∀ x, (DefectObj.tensorProduct ⟨A, B, D⟩ ⟨A', B', D'⟩).iso BiInterval.standard.leftPart z =
        leftFactor _ x →
      O.vacuumSplit D E D' E' ∘L O.firstPartRep (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
          (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect z =
        leftAmp (O.firstPartRep D E x) ∘L O.vacuumSplit D E D' E') ∧
    ∀ y, (DefectObj.tensorProduct ⟨A, B, D⟩ ⟨A', B', D'⟩).iso BiInterval.standard.leftPart z =
        rightFactor _ y →
      O.vacuumSplit D E D' E' ∘L O.firstPartRep (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
          (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect z =
        rightAmp (O.firstPartRep D' E' y) ∘L O.vacuumSplit D E D' E' := by
  have hs := (O.isTensorMap_splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, N, E⟩) (X' := ⟨A', B', D'⟩)
    (Y' := ⟨B', N', E'⟩) rfl rfl BiInterval.standard).1
  have hw := O.vacuumSplit_upper (D := D) (E := E) (D' := D') (E' := E')
    ((O.fusion (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
      (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect).left BiInterval.standard z)
  exact ⟨fun x hz => hw.1 ((O.fusion D E).left BiInterval.standard x) (hs.1 z x hz),
    fun y hz => hw.2 ((O.fusion D' E').left BiInterval.standard y) (hs.2 z y hz)⟩

/-- The second part of a tensor product acts factorwise. -/
theorem vacuumSplit_secondPartRep
    (z : ((DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect.net.alg
      BiInterval.standard.rightPart).Elements) :
    (∀ x, (DefectObj.tensorProduct ⟨B, N, E⟩ ⟨B', N', E'⟩).iso BiInterval.standard.rightPart z =
        leftFactor _ x →
      O.vacuumSplit D E D' E' ∘L O.secondPartRep (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
          (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect z =
        leftAmp (O.secondPartRep D E x) ∘L O.vacuumSplit D E D' E') ∧
    ∀ y, (DefectObj.tensorProduct ⟨B, N, E⟩ ⟨B', N', E'⟩).iso BiInterval.standard.rightPart z =
        rightFactor _ y →
      O.vacuumSplit D E D' E' ∘L O.secondPartRep (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
          (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect z =
        rightAmp (O.secondPartRep D' E' y) ∘L O.vacuumSplit D E D' E' := by
  let Xo : DefectObj := ⟨A, B, D⟩
  let Xo' : DefectObj := ⟨A', B', D'⟩
  let Yo : DefectObj := ⟨B, N, E⟩
  let Yo' : DefectObj := ⟨B', N', E'⟩
  have hs : IsTensorMap ((DefectObj.tensorProduct Yo Yo').iso BiInterval.standard.rightPart)
      ((DefectObj.tensorProduct (O.compObj Xo Yo rfl) (O.compObj Xo' Yo' rfl)).iso
        BiInterval.standard)
      ((O.compFusion Xo Yo rfl).right BiInterval.standard)
      ((O.compFusion Xo' Yo' rfl).right BiInterval.standard)
      (((O.splitTensor (X := Xo) (Y := Yo) (X' := Xo') (Y' := Yo') rfl rfl).iso.hom
          BiInterval.standard).comp
        ((O.compFusion (DefectObj.tensor Xo Xo') (DefectObj.tensor Yo Yo') rfl).right
          BiInterval.standard)) :=
    (O.isTensorMap_splitTensor (X := Xo) (Y := Yo) (X' := Xo') (Y' := Yo') rfl rfl
      BiInterval.standard).2
  have hw := O.vacuumSplit_upper (D := D) (E := E) (D' := D') (E' := E')
    ((O.fusion (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
      (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect).right BiInterval.standard z)
  exact ⟨fun x hz => hw.1 ((O.fusion D E).right BiInterval.standard x) (hs.1 z x hz),
    fun y hz => hw.2 ((O.fusion D' E').right BiInterval.standard y) (hs.2 z y hz)⟩

end Operations

/-- **The flip operator of a tensor product is the tensor product of the flip operators.** -/
theorem IsFlipOperator.vacuumSplit {G : GapShift}
    {F : (O.vacuum (O.comp D E)).sector.space →L[ℂ] (O.vacuum (O.comp D E)).sector.space}
    {F' : (O.vacuum (O.comp D' E')).sector.space →L[ℂ] (O.vacuum (O.comp D' E')).sector.space}
    {FT : (O.vacuum (O.comp (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
        (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect)).sector.space →L[ℂ]
      (O.vacuum (O.comp (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
        (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect)).sector.space}
    (h : IsFlipOperator G (O.firstPartRep D E) (O.secondPartRep D E) F)
    (h' : IsFlipOperator G (O.firstPartRep D' E') (O.secondPartRep D' E') F')
    (hT : IsFlipOperator G (O.firstPartRep (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
        (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect)
      (O.secondPartRep (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
        (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect) FT) :
    O.vacuumSplit D E D' E' ∘L FT = map F F' ∘L O.vacuumSplit D E D' E' := by
  obtain ⟨γ, u, hγ, hu, rfl⟩ := h
  obtain ⟨γ', u', hγ', hu', rfl⟩ := h'
  obtain ⟨γT, uT, hγT, huT, rfl⟩ := hT
  obtain ⟨hKlo, hlo, hhi, hKhi⟩ := IsFlipOperator.gap_bounds G
  let K := G.gap
  let τ := B.tensorProduct B'
  let W := O.vacuumSplit D E D' E'
  let I : Interval := ⟨K.lo, 0, hlo⟩
  let J : Interval := ⟨0, K.hi, hhi⟩
  let g : BiInterval.BlackEmb I BiInterval.standard.leftPart :=
    ⟨Interval.Emb.shift (J := BiInterval.standard.leftPart.toInterval) (1 / 3)
      (show (-1 : ℝ) ≤ K.lo + 1 / 3 by linarith) (show (0 : ℝ) + 1 / 3 ≤ 1 / 3 by norm_num),
      fun t => show (0 : ℝ) < (t : ℝ) + 1 / 3 by linarith [show K.lo ≤ (t : ℝ) from t.2.1]⟩
  let g' : BiInterval.WhiteEmb J BiInterval.standard.rightPart :=
    ⟨Interval.Emb.shift (J := BiInterval.standard.rightPart.toInterval) (-(1 / 3))
      (show -(1 / 3 : ℝ) ≤ 0 + -(1 / 3) by norm_num)
      (show K.hi + -(1 / 3) ≤ (1 : ℝ) by linarith),
      fun t => show (t : ℝ) + -(1 / 3) < 0 by linarith [show (t : ℝ) ≤ K.hi from t.2.2]⟩
  let i : Interval.Emb I K := Interval.Emb.incl (I := I) (J := K) le_rfl hhi.le
  let j : Interval.Emb J K := Interval.Emb.incl (I := J) (J := K) hlo.le le_rfl
  have hg : ∀ t, (g.toFun t : ℝ) = (i t : ℝ) + 1 / 3 := fun _ => rfl
  have hg' : ∀ t, (g'.toFun t : ℝ) = (j t : ℝ) - 1 / 3 := fun _ => (sub_eq_add_neg _ _).symm
  have hcov : i.range ∪ j.range = K.carrier := by
    rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
    exact Set.Icc_union_Icc_eq_Icc hlo.le hhi.le
  have hmid : (∀ y, W ∘L γT (τ.first K y) = leftAmp (γ y) ∘L W) ∧
      ∀ y, W ∘L γT (τ.second K y) = rightAmp (γ' y) ∘L W := by
    refine ⟨fun y => ?_, fun y => ?_⟩
    · refine Sector.comp_eq_of_generated (f₁ := B.net.map i) (f₂ := B.net.map j)
        (π := γT.comp (τ.first K).toStarAlgHom)
        (π' := (leftAmpHom (IsNormalMap.range γ hγ.1) _).comp
          (IsNormalMap.toRange γ hγ.1).toStarAlgHom)
        (hγT.1.comp (τ.first K)) ((isNormalMap_leftAmp _).comp (IsNormalMap.toRange γ hγ.1))
        (B.net.map_star i) (B.net.map_star j) (B.isConformal.strongAdditivity i j hcov) W
        (fun x => ?_) (fun x => ?_) y
      · show W ∘L γT (τ.first K (B.net.map i x)) = leftAmp (γ (B.net.map i x)) ∘L W
        refine (congrArg (W ∘L ·) ((congrArg γT (τ.map_first i x).symm).trans
          (hγT.2.1 I i g hg _))).trans (Eq.trans ?_
            (congrArg (fun t => leftAmp t ∘L W) (hγ.2.1 I i g hg x)).symm)
        exact (O.vacuumSplit_firstPartRep
          ((DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect.net.black g (τ.first I x))).1
          (D.net.black g x) ((DefectObj.tensorProduct ⟨A, B, D⟩ ⟨A', B', D'⟩).black_left g
            (τ.first I x) x (τ.iso_first I x))
      · show W ∘L γT (τ.first K (B.net.map j x)) = leftAmp (γ (B.net.map j x)) ∘L W
        refine (congrArg (W ∘L ·) ((congrArg γT (τ.map_first j x).symm).trans
          (hγT.2.2 J j g' hg' _))).trans (Eq.trans ?_
            (congrArg (fun t => leftAmp t ∘L W) (hγ.2.2 J j g' hg' x)).symm)
        exact (O.vacuumSplit_secondPartRep
          ((DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect.net.white g' (τ.first J x))).1
          (E.net.white g' x) ((DefectObj.tensorProduct ⟨B, N, E⟩ ⟨B', N', E'⟩).white_left g'
            (τ.first J x) x (τ.iso_first J x))
    · refine Sector.comp_eq_of_generated (f₁ := B'.net.map i) (f₂ := B'.net.map j)
        (π := γT.comp (τ.second K).toStarAlgHom)
        (π' := (rightAmpHom _ (IsNormalMap.range γ' hγ'.1)).comp
          (IsNormalMap.toRange γ' hγ'.1).toStarAlgHom)
        (hγT.1.comp (τ.second K)) ((isNormalMap_rightAmp _).comp (IsNormalMap.toRange γ' hγ'.1))
        (B'.net.map_star i) (B'.net.map_star j) (B'.isConformal.strongAdditivity i j hcov) W
        (fun x => ?_) (fun x => ?_) y
      · show W ∘L γT (τ.second K (B'.net.map i x)) = rightAmp (γ' (B'.net.map i x)) ∘L W
        refine (congrArg (W ∘L ·) ((congrArg γT (τ.map_second i x).symm).trans
          (hγT.2.1 I i g hg _))).trans (Eq.trans ?_
            (congrArg (fun t => rightAmp t ∘L W) (hγ'.2.1 I i g hg x)).symm)
        exact (O.vacuumSplit_firstPartRep
          ((DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect.net.black g (τ.second I x))).2
          (D'.net.black g x) ((DefectObj.tensorProduct ⟨A, B, D⟩ ⟨A', B', D'⟩).black_right g
            (τ.second I x) x (τ.iso_second I x))
      · show W ∘L γT (τ.second K (B'.net.map j x)) = rightAmp (γ' (B'.net.map j x)) ∘L W
        refine (congrArg (W ∘L ·) ((congrArg γT (τ.map_second j x).symm).trans
          (hγT.2.2 J j g' hg' _))).trans (Eq.trans ?_
            (congrArg (fun t => rightAmp t ∘L W) (hγ'.2.2 J j g' hg' x)).symm)
        exact (O.vacuumSplit_secondPartRep
          ((DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect.net.white g' (τ.second J x))).2
          (E'.net.white g' x) ((DefectObj.tensorProduct ⟨B, N, E⟩ ⟨B', N', E'⟩).white_right g'
            (τ.second J x) x (τ.iso_second J x))
  obtain rfl := huT.eq (hu.tensor τ G.isPreserving_first G.isPreserving_second hu')
  refine ContinuousLinearMap.ext fun v => ?_
  show W (γT (τ.first K u * τ.second K u') v) = map (γ u) (γ' u') (W v)
  refine (congrArg (fun t : _ →L[ℂ] _ => W (t v)) (_root_.map_mul γT _ _)).trans ?_
  rw [map_eq_mul]
  exact (DFunLike.congr_fun (hmid.1 u) _).trans
    (congrArg (leftAmp (γ u)) (DFunLike.congr_fun (hmid.2 u') v))

end FieldTheoryResults.ConformalNets
