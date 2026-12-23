/-
Splittings of middle standard forms through gap units.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Choices
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Realisation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalIdentity
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.Splitting
import Canon.Lemmas.VonNeumann.SpatialTensor.Unit
import Canon.Lemmas.ConformalNet.IntervalRange
import Canon.Lemmas.ConformalNet.IsTensor

/-!
# Splittings through gap units

Natural gap units identify the middle standard form of a net with the vacuum sector of its identity
defect. For a tensor product of nets the comparisons of the vertical and of the horizontal
identities then split the middle standard form: the gap unit of the tensor product becomes the
tensor product of the gap units.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.identityVacuumComparison`: the comparison of vacuum sectors
  of identity defects.
* `FieldTheoryResults.ConformalNets.Operations.gapSplitting`: the splitting of two nets.
* `FieldTheoryResults.ConformalNets.Operations.gapMiddleSplitting`,
  `FieldTheoryResults.ConformalNets.Choices.middleSplitting`: the family of splittings.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.gapSplitting_spec`,
  `FieldTheoryResults.ConformalNets.Choices.leftGapUnit_tensor`: gap units of tensor products are tensor
  products of gap units.
* `FieldTheoryResults.ConformalNets.Operations.isTensorSplit_gapSplitting`: both actions are respected.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations)

/-- The comparison of the vacuum sectors of the identity defects of two nets with that of their
tensor product. -/
def identityVacuumComparison (N N' : FiniteNet) :
    SectorObj.tensor (O.vacuumFunctor.obj (identityFunctor.obj N))
        (O.vacuumFunctor.obj (identityFunctor.obj N')) ⟶
      O.vacuumFunctor.obj (identityFunctor.obj (N.tensor N')) :=
  O.vacuumComparison (identityFunctor.obj N) (identityFunctor.obj N') ≫
    O.vacuumFunctor.map (identityComparison N N')

variable (U : ∀ N : FiniteNet,
  (O.middle N).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity N)).sector.space)

/-- Some splitting makes the gap unit of a tensor product the tensor product of the gap units. -/
theorem exists_gapSplitting (N N' : FiniteNet) :
    ∃ w : (O.middle (N.tensor N')).space ≃ₗᵢ[ℂ]
        HilbertTensor (O.middle N).space (O.middle N').space,
      ∀ a b, U (N.tensor N') (w.symm (tensorVector a b)) =
        (O.identityVacuumComparison N N').toCLM
          ((SectorObj.space (O.vacuumFunctor.obj (identityFunctor.obj N))
            (O.vacuumFunctor.obj (identityFunctor.obj N'))).symm
            (tensorVector (U N a) (U N' b))) := by
  let X := identityFunctor.obj N
  let Y := identityFunctor.obj N'
  let Z := identityFunctor.obj (N.tensor N')
  obtain ⟨K, -, hK⟩ :=
    (O.isVacuumMap_vacuumFunctor (identityComparison N N')).exists_isCanonicalUnitary
  obtain ⟨m, hm⟩ := exists_tensorUnitary ((U N).trans (O.vacuumIso X.defect).symm)
    ((U N').trans (O.vacuumIso Y.defect).symm)
  let u : HilbertTensor (O.middle N).space (O.middle N').space ≃ₗᵢ[ℂ]
      (O.vacuum Z.defect).sector.space :=
    ((m.trans (O.tensorStandardIso X Y).symm).trans K).trans (O.vacuumIso Z.defect)
  refine ⟨(U (N.tensor N')).trans u.symm, fun a b => ?_⟩
  refine ((U (N.tensor N')).apply_symm_apply (u (tensorVector a b))).trans ?_
  have h := (congrArg (fun t => (O.vacuumComparison X Y).toCLM ((SectorObj.space
      (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y)).symm t))
      (congrArg₂ tensorVector ((O.vacuumIso X.defect).apply_symm_apply (U N a))
        ((O.vacuumIso Y.defect).apply_symm_apply (U N' b)))).symm.trans
    (O.vacuumComparison_apply _ _)
  refine Eq.trans ?_ ((congrArg (O.vacuumFunctor.map (identityComparison N N')).toCLM h).trans
    (hK _)).symm
  exact congrArg (fun t => O.vacuumIso Z.defect (K ((O.tensorStandardIso X Y).symm t))) (hm a b)

/-- The splitting through gap units. -/
def gapSplitting (N N' : FiniteNet) : (O.middle (N.tensor N')).space ≃ₗᵢ[ℂ]
    HilbertTensor (O.middle N).space (O.middle N').space :=
  (O.exists_gapSplitting U N N').choose

/-- The gap unit of a tensor product is the tensor product of the gap units. -/
theorem gapSplitting_spec (N N' : FiniteNet) (a : (O.middle N).space) (b : (O.middle N').space) :
    U (N.tensor N') ((O.gapSplitting U N N').symm (tensorVector a b)) =
      (O.identityVacuumComparison N N').toCLM
        ((SectorObj.space (O.vacuumFunctor.obj (identityFunctor.obj N))
          (O.vacuumFunctor.obj (identityFunctor.obj N'))).symm (tensorVector (U N a) (U N' b))) :=
  (O.exists_gapSplitting U N N').choose_spec a b

/-- The comparison lies above over the comparison of identity defects. -/
theorem upper_identityVacuumComparison (N N' : FiniteNet) :
    upperFunctor.map (O.identityVacuumComparison N N') = identityComparison N N' := by
  rw [identityVacuumComparison, Functor.map_comp, upper_vacuumComparison, upper_vacuumFunctor_map]
  exact Category.id_comp _

/-- So it does below. -/
theorem lower_identityVacuumComparison (N N' : FiniteNet) :
    lowerFunctor.map (O.identityVacuumComparison N N') = identityComparison N N' := by
  rw [identityVacuumComparison, Functor.map_comp, lower_vacuumComparison, lower_vacuumFunctor_map]
  exact Category.id_comp _

/-- An element of the identity defect of the tensor product of two nets in the first factor comes
from one of the product of the identity defects. -/
theorem exists_identityComparison_left (N N' : FiniteNet) (I : BiInterval)
    (u : ((N.tensor N').net.alg I.oriented).Elements) (x : (N.net.alg I.oriented).Elements)
    (hu : (N.tensorProduct N').iso I.oriented u = leftFactor _ x) :
    ∃ u', (DefectObj.tensorProduct (identityFunctor.obj N) (identityFunctor.obj N')).iso I u' =
        leftFactor _ x ∧ (identityComparison N N').iso.hom I u' = u := by
  obtain ⟨u', hu'⟩ := ((DefectObj.tensorProduct (identityFunctor.obj N)
    (identityFunctor.obj N')).bijective I).2 (leftFactor _ x)
  exact ⟨u', hu', ((N.tensorProduct N').bijective I.oriented).1
    (((isTensorMap_identityComparison N N' I).1 u' x hu').trans hu.symm)⟩

/-- So does one in the second factor. -/
theorem exists_identityComparison_right (N N' : FiniteNet) (I : BiInterval)
    (u : ((N.tensor N').net.alg I.oriented).Elements) (y : (N'.net.alg I.oriented).Elements)
    (hu : (N.tensorProduct N').iso I.oriented u = rightFactor _ y) :
    ∃ u', (DefectObj.tensorProduct (identityFunctor.obj N) (identityFunctor.obj N')).iso I u' =
        rightFactor _ y ∧ (identityComparison N N').iso.hom I u' = u := by
  obtain ⟨u', hu'⟩ := ((DefectObj.tensorProduct (identityFunctor.obj N)
    (identityFunctor.obj N')).bijective I).2 (rightFactor _ y)
  exact ⟨u', hu', ((N.tensorProduct N').bijective I.oriented).1
    (((isTensorMap_identityComparison N N' I).2 u' y hu').trans hu.symm)⟩

/-- Operators that the gap units and the comparison carry to amplifications are amplifications
under the splitting, in the first factor. -/
theorem gapSplitting_leftAmp {N N' : FiniteNet}
    {a : (O.middle N).space →L[ℂ] (O.middle N).space}
    {A : (O.middle (N.tensor N')).space →L[ℂ] (O.middle (N.tensor N')).space}
    {b : (O.vacuum (Defect.identity N)).sector.space →L[ℂ]
      (O.vacuum (Defect.identity N)).sector.space}
    {B : (O.vacuum (Defect.identity (N.tensor N'))).sector.space →L[ℂ]
      (O.vacuum (Defect.identity (N.tensor N'))).sector.space}
    {B' : (SectorObj.tensor (O.vacuumFunctor.obj (identityFunctor.obj N))
        (O.vacuumFunctor.obj (identityFunctor.obj N'))).sector.sector.space →L[ℂ]
      (SectorObj.tensor (O.vacuumFunctor.obj (identityFunctor.obj N))
        (O.vacuumFunctor.obj (identityFunctor.obj N'))).sector.sector.space}
    (hA : ∀ v, U (N.tensor N') (A v) = B (U (N.tensor N') v))
    (hq : (O.identityVacuumComparison N N').toCLM ∘L B' =
      B ∘L (O.identityVacuumComparison N N').toCLM)
    (hS : ∀ v, SectorObj.space (O.vacuumFunctor.obj (identityFunctor.obj N))
        (O.vacuumFunctor.obj (identityFunctor.obj N')) (B' v) =
      leftAmp b (SectorObj.space (O.vacuumFunctor.obj (identityFunctor.obj N))
        (O.vacuumFunctor.obj (identityFunctor.obj N')) v))
    (ha : ∀ v, U N (a v) = b (U N v)) (v : (O.middle (N.tensor N')).space) :
    O.gapSplitting U N N' (A v) = leftAmp a (O.gapSplitting U N N' v) := by
  let w := O.gapSplitting U N N'
  refine DFunLike.congr_fun (SectorObj.operator_ext w
    (S := w.toLinearIsometry.toContinuousLinearMap ∘L A)
    (T := leftAmp a ∘L w.toLinearIsometry.toContinuousLinearMap) fun ξ η => ?_) v
  show w (A (w.symm (tensorVector ξ η))) = leftAmp a (w (w.symm (tensorVector ξ η)))
  rw [w.apply_symm_apply, leftAmp_tensorVector, ← LinearIsometryEquiv.eq_symm_apply]
  refine (U (N.tensor N')).injective ?_
  refine (hA _).trans ((congrArg B (O.gapSplitting_spec U N N' ξ η)).trans
    ((DFunLike.congr_fun hq _).symm.trans ((congrArg
      (O.identityVacuumComparison N N').toCLM ?_).trans
      (O.gapSplitting_spec U N N' (a ξ) η).symm)))
  exact (LinearIsometryEquiv.eq_symm_apply _).2 ((hS _).trans ((congrArg (leftAmp b)
    (LinearIsometryEquiv.apply_symm_apply _ _)).trans ((leftAmp_tensorVector b _ _).trans
      (congrArg (fun t => tensorVector t (U N' η)) (ha ξ).symm))))

/-- So they are in the second factor. -/
theorem gapSplitting_rightAmp {N N' : FiniteNet}
    {a : (O.middle N').space →L[ℂ] (O.middle N').space}
    {A : (O.middle (N.tensor N')).space →L[ℂ] (O.middle (N.tensor N')).space}
    {b : (O.vacuum (Defect.identity N')).sector.space →L[ℂ]
      (O.vacuum (Defect.identity N')).sector.space}
    {B : (O.vacuum (Defect.identity (N.tensor N'))).sector.space →L[ℂ]
      (O.vacuum (Defect.identity (N.tensor N'))).sector.space}
    {B' : (SectorObj.tensor (O.vacuumFunctor.obj (identityFunctor.obj N))
        (O.vacuumFunctor.obj (identityFunctor.obj N'))).sector.sector.space →L[ℂ]
      (SectorObj.tensor (O.vacuumFunctor.obj (identityFunctor.obj N))
        (O.vacuumFunctor.obj (identityFunctor.obj N'))).sector.sector.space}
    (hA : ∀ v, U (N.tensor N') (A v) = B (U (N.tensor N') v))
    (hq : (O.identityVacuumComparison N N').toCLM ∘L B' =
      B ∘L (O.identityVacuumComparison N N').toCLM)
    (hS : ∀ v, SectorObj.space (O.vacuumFunctor.obj (identityFunctor.obj N))
        (O.vacuumFunctor.obj (identityFunctor.obj N')) (B' v) =
      rightAmp b (SectorObj.space (O.vacuumFunctor.obj (identityFunctor.obj N))
        (O.vacuumFunctor.obj (identityFunctor.obj N')) v))
    (ha : ∀ v, U N' (a v) = b (U N' v)) (v : (O.middle (N.tensor N')).space) :
    O.gapSplitting U N N' (A v) = rightAmp a (O.gapSplitting U N N' v) := by
  let w := O.gapSplitting U N N'
  refine DFunLike.congr_fun (SectorObj.operator_ext w
    (S := w.toLinearIsometry.toContinuousLinearMap ∘L A)
    (T := rightAmp a ∘L w.toLinearIsometry.toContinuousLinearMap) fun ξ η => ?_) v
  show w (A (w.symm (tensorVector ξ η))) = rightAmp a (w (w.symm (tensorVector ξ η)))
  rw [w.apply_symm_apply, rightAmp_tensorVector, ← LinearIsometryEquiv.eq_symm_apply]
  refine (U (N.tensor N')).injective ?_
  refine (hA _).trans ((congrArg B (O.gapSplitting_spec U N N' ξ η)).trans
    ((DFunLike.congr_fun hq _).symm.trans ((congrArg
      (O.identityVacuumComparison N N').toCLM ?_).trans
      (O.gapSplitting_spec U N N' ξ (a η)).symm)))
  exact (LinearIsometryEquiv.eq_symm_apply _).2 ((hS _).trans ((congrArg (rightAmp b)
    (LinearIsometryEquiv.apply_symm_apply _ _)).trans ((rightAmp_tensorVector b _ _).trans
      (congrArg (fun t => tensorVector (U N ξ) t) (ha η).symm))))

open BiInterval (isUpper_leftPart isLower_leftPart)

/-- The collapse embeddings of a gap unit cover the gluing interval. -/
theorem union_range_gapEmb {c d : ℝ → ℝ} (hc : IsGapCollapse c) (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    {k : Interval.Emb BiInterval.standard.leftPart.oriented gluingInterval}
    (hk : ∀ t, (k t : ℝ) = c ((t : ℝ) - 2 / 3) + 1)
    {k' : Interval.Emb BiInterval.standard.reverse.leftPart.oriented gluingInterval}
    (hk' : ∀ t, (k' t : ℝ) = -1 - d (-(t : ℝ) - 2 / 3)) :
    k.range ∪ k'.range = gluingInterval.carrier := by
  refine Set.Subset.antisymm (Set.union_subset ?_ ?_) fun y hy => ?_
  · rintro _ ⟨x, rfl⟩
    exact (k x).2
  · rintro _ ⟨x, rfl⟩
    exact (k' x).2
  obtain ⟨η, hη, hlo, -⟩ := hc.2
  obtain ⟨η', hη', hlo', -⟩ := hd.2
  obtain ⟨hy₁, hy₂⟩ : (-2 / 3 : ℝ) ≤ y ∧ y ≤ 2 / 3 := hy
  rcases le_total 0 y with h | h
  · have : PreconnectedSpace BiInterval.standard.leftPart.oriented.carrier :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    refine Or.inl (intermediate_value_univ ⟨_, BiInterval.standard.leftPart.oriented.lo_mem⟩
      ⟨_, BiInterval.standard.leftPart.oriented.hi_mem⟩ k.continuous ⟨?_, ?_⟩)
    · show (k ⟨(-1 : ℝ), _⟩ : ℝ) ≤ y
      rw [hk, show c (-1 - 2 / 3) = -1 by rw [hlo _ (by linarith)]; norm_num]
      linarith
    · show y ≤ (k ⟨(1 / 3 : ℝ), _⟩ : ℝ)
      rw [hk, show c (1 / 3 - 2 / 3) = -(1 / 3) by rw [hid _ (by norm_num)]; norm_num]
      linarith
  · have : PreconnectedSpace BiInterval.standard.reverse.leftPart.oriented.carrier :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    refine Or.inr (intermediate_value_univ ⟨_, BiInterval.standard.reverse.leftPart.oriented.lo_mem⟩
      ⟨_, BiInterval.standard.reverse.leftPart.oriented.hi_mem⟩ k'.continuous ⟨?_, ?_⟩)
    · show (k' ⟨(-(1 / 3) : ℝ), _⟩ : ℝ) ≤ y
      rw [hk', show d (-(-(1 / 3) : ℝ) - 2 / 3) = -(1 / 3) by rw [hid' _ (by norm_num)]; norm_num]
      linarith
    · show y ≤ (k' ⟨(- -1 : ℝ), _⟩ : ℝ)
      rw [hk', show d (-(- -1 : ℝ) - 2 / 3) = -1 by rw [hlo' _ (by linarith)]; norm_num]
      linarith

variable {U} {c d : ℝ → ℝ} (hc : IsGapCollapse c) (hd : IsGapCollapse d)
  (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
  (hU : ∀ N, IsGapUnit c d (O.middle N) (U N))

include hU in
/-- The splitting respects the right action. -/
theorem gapSplitting_right (N N' : FiniteNet)
    (z : ((N.tensor N').net.alg gluingInterval).Elements) :
    (∀ x, (N.tensorProduct N').iso gluingInterval z = leftFactor _ x → ∀ v,
      O.gapSplitting U N N' (((O.middle (N.tensor N')).right z).unop v) =
        leftAmp ((O.middle N).right x).unop (O.gapSplitting U N N' v)) ∧
    ∀ y, (N.tensorProduct N').iso gluingInterval z = rightFactor _ y → ∀ v,
      O.gapSplitting U N N' (((O.middle (N.tensor N')).right z).unop v) =
        rightAmp ((O.middle N').right y).unop (O.gapSplitting U N N' v) := by
  have hq : ∀ u, (O.identityVacuumComparison N N').toCLM ∘L
      (SectorObj.tensor (O.vacuumFunctor.obj (identityFunctor.obj N))
        (O.vacuumFunctor.obj (identityFunctor.obj N'))).sector.sector.black gluingBlack
          isBlack_gluingBlack u =
      (O.vacuum (Defect.identity (N.tensor N'))).sector.black gluingBlack isBlack_gluingBlack u ∘L
        (O.identityVacuumComparison N N').toCLM := fun u => by
    have ht : (O.identityVacuumComparison N N').tgt.hom gluingBlack u = u :=
      (congrArg (fun δ : DefectHom _ _ => δ.tgt.hom gluingBlack u)
        (O.upper_identityVacuumComparison N N')).trans
          (congrArg (fun α : NetIso _ _ => α.hom gluingBlack u) (tgt_identityComparison N N'))
    exact ((O.identityVacuumComparison N N').comm_black _ isBlack_gluingBlack u).trans
      (congrArg (fun t => (O.vacuum (Defect.identity (N.tensor N'))).sector.black gluingBlack
        isBlack_gluingBlack t ∘L (O.identityVacuumComparison N N').toCLM) ht)
  exact ⟨fun x hx => O.gapSplitting_leftAmp U ((hU _).1 z) (hq _)
      (fun v => ((SectorObj.isTensor _ _).black _ isBlack_gluingBlack _ v).1 _
        ((N.tensorProduct N').map_left toGluingBlack z x hx))
      ((hU N).1 x),
    fun y hy => O.gapSplitting_rightAmp U ((hU _).1 z) (hq _)
      (fun v => ((SectorObj.isTensor _ _).black _ isBlack_gluingBlack _ v).2 _
        ((N.tensorProduct N').map_right toGluingBlack z y hy))
      ((hU N').1 y)⟩

include hU in
/-- The splitting respects the left action on the image of the upper collapse embedding. -/
theorem gapSplitting_rep_upper (N N' : FiniteNet)
    {k : Interval.Emb BiInterval.standard.leftPart.oriented gluingInterval}
    (hk : ∀ t, (k t : ℝ) = c ((t : ℝ) - 2 / 3) + 1)
    (u : ((N.tensor N').net.alg BiInterval.standard.leftPart.oriented).Elements) :
    (∀ x, (N.tensorProduct N').iso BiInterval.standard.leftPart.oriented u = leftFactor _ x → ∀ v,
      O.gapSplitting U N N' ((O.middle (N.tensor N')).rep ((N.tensor N').net.map k u) v) =
        leftAmp ((O.middle N).rep (N.net.map k x)) (O.gapSplitting U N N' v)) ∧
    ∀ y, (N.tensorProduct N').iso BiInterval.standard.leftPart.oriented u = rightFactor _ y → ∀ v,
      O.gapSplitting U N N' ((O.middle (N.tensor N')).rep ((N.tensor N').net.map k u) v) =
        rightAmp ((O.middle N').rep (N'.net.map k y)) (O.gapSplitting U N N' v) := by
  have hq : ∀ u' u, (identityComparison N N').iso.hom BiInterval.standard.leftPart u' = u →
      (O.identityVacuumComparison N N').toCLM ∘L
        (SectorObj.tensor (O.vacuumFunctor.obj (identityFunctor.obj N))
          (O.vacuumFunctor.obj (identityFunctor.obj N'))).sector.sector.upper _ isUpper_leftPart
            u' =
      (O.vacuum (Defect.identity (N.tensor N'))).sector.upper _ isUpper_leftPart u ∘L
        (O.identityVacuumComparison N N').toCLM := fun u' u h => by
    have e : (O.identityVacuumComparison N N').upper.hom BiInterval.standard.leftPart u' = u :=
      (congrArg (fun δ : DefectHom _ _ => δ.iso.hom BiInterval.standard.leftPart u')
        (O.upper_identityVacuumComparison N N')).trans h
    exact ((O.identityVacuumComparison N N').comm_upper _ isUpper_leftPart u').trans
      (congrArg (fun t => (O.vacuum (Defect.identity (N.tensor N'))).sector.upper _
        isUpper_leftPart t ∘L (O.identityVacuumComparison N N').toCLM) e)
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨u', hu', h⟩ := exists_identityComparison_left N N' BiInterval.standard.leftPart u x hx
    exact O.gapSplitting_leftAmp U ((hU _).2.1 k hk u) (hq u' u h)
      (fun v => ((SectorObj.isTensor _ _).upper _ isUpper_leftPart _ v).1 _ hu')
      ((hU N).2.1 k hk x)
  · obtain ⟨u', hu', h⟩ := exists_identityComparison_right N N' BiInterval.standard.leftPart u y hy
    exact O.gapSplitting_rightAmp U ((hU _).2.1 k hk u) (hq u' u h)
      (fun v => ((SectorObj.isTensor _ _).upper _ isUpper_leftPart _ v).2 _ hu')
      ((hU N').2.1 k hk y)

include hU in
/-- So it does on the image of the lower one. -/
theorem gapSplitting_rep_lower (N N' : FiniteNet)
    {k : Interval.Emb BiInterval.standard.reverse.leftPart.oriented gluingInterval}
    (hk : ∀ t, (k t : ℝ) = -1 - d (-(t : ℝ) - 2 / 3))
    (u : ((N.tensor N').net.alg BiInterval.standard.reverse.leftPart.oriented).Elements) :
    (∀ x, (N.tensorProduct N').iso BiInterval.standard.reverse.leftPart.oriented u =
        leftFactor _ x → ∀ v,
      O.gapSplitting U N N' ((O.middle (N.tensor N')).rep ((N.tensor N').net.map k u) v) =
        leftAmp ((O.middle N).rep (N.net.map k x)) (O.gapSplitting U N N' v)) ∧
    ∀ y, (N.tensorProduct N').iso BiInterval.standard.reverse.leftPart.oriented u =
        rightFactor _ y → ∀ v,
      O.gapSplitting U N N' ((O.middle (N.tensor N')).rep ((N.tensor N').net.map k u) v) =
        rightAmp ((O.middle N').rep (N'.net.map k y)) (O.gapSplitting U N N' v) := by
  have hq : ∀ u' u, (identityComparison N N').iso.hom BiInterval.standard.reverse.leftPart u' = u →
      (O.identityVacuumComparison N N').toCLM ∘L
        (SectorObj.tensor (O.vacuumFunctor.obj (identityFunctor.obj N))
          (O.vacuumFunctor.obj (identityFunctor.obj N'))).sector.sector.lower _ isLower_leftPart
            u' =
      (O.vacuum (Defect.identity (N.tensor N'))).sector.lower _ isLower_leftPart u ∘L
        (O.identityVacuumComparison N N').toCLM := fun u' u h => by
    have e : (O.identityVacuumComparison N N').lower.hom BiInterval.standard.reverse.leftPart u' =
        u :=
      (congrArg (fun δ : DefectHom _ _ => δ.iso.hom BiInterval.standard.reverse.leftPart u')
        (O.lower_identityVacuumComparison N N')).trans h
    exact ((O.identityVacuumComparison N N').comm_lower _ isLower_leftPart u').trans
      (congrArg (fun t => (O.vacuum (Defect.identity (N.tensor N'))).sector.lower _
        isLower_leftPart t ∘L (O.identityVacuumComparison N N').toCLM) e)
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨u', hu', h⟩ := exists_identityComparison_left N N' BiInterval.standard.reverse.leftPart
      u x hx
    exact O.gapSplitting_leftAmp U ((hU _).2.2 k hk u) (hq u' u h)
      (fun v => ((SectorObj.isTensor _ _).lower _ isLower_leftPart _ v).1 _ hu')
      ((hU N).2.2 k hk x)
  · obtain ⟨u', hu', h⟩ := exists_identityComparison_right N N' BiInterval.standard.reverse.leftPart
      u y hy
    exact O.gapSplitting_rightAmp U ((hU _).2.2 k hk u) (hq u' u h)
      (fun v => ((SectorObj.isTensor _ _).lower _ isLower_leftPart _ v).2 _ hu')
      ((hU N').2.2 k hk y)

include hc hd hid hid' hU in
/-- **The splitting respects both actions.** -/
theorem isTensorSplit_gapSplitting (N N' : FiniteNet) :
    IsTensorSplit ((N.tensorProduct N').iso gluingInterval) (O.gapSplitting U N N') := by
  obtain ⟨k, hk⟩ := exists_upperGapEmb hc hid
  obtain ⟨k', hk'⟩ := exists_lowerGapEmb hd hid'
  obtain ⟨ι, hι, hι'⟩ := ((N.tensorProduct N').iso gluingInterval).exists_inverse
    ((N.tensorProduct N').bijective gluingInterval)
  have hback : ∀ z, ι ((N.tensorProduct N').iso gluingInterval z) = z :=
    fun z => congrArg (fun f => f z) hι
  let S := O.middle (N.tensor N')
  have := N.isConformal.separable gluingInterval
  have := N'.isConformal.separable gluingInterval
  obtain ⟨w₀, hw₀⟩ := exists_isTensorStandard_on ((N.tensorProduct N').bijective gluingInterval)
    (O.middle N) (O.middle N') S
  let T : S.space →L[ℂ] S.space := w₀.symm.toLinearIsometry.toContinuousLinearMap ∘L
    (O.gapSplitting U N N').toLinearIsometry.toContinuousLinearMap
  have hT : ∀ v, w₀ (T v) = O.gapSplitting U N N' v := fun v => w₀.apply_symm_apply _
  -- the left action of the first factor
  have hl : ∀ z x, (N.tensorProduct N').iso gluingInterval z = leftFactor _ x → ∀ v,
      T (S.rep z v) = S.rep z (T v) := by
    intro z x hz v
    let g := ι.comp (leftFactorHom (N.net.alg gluingInterval).alg (N'.net.alg gluingInterval).alg)
    have key : ∀ {I : Interval} (j : Interval.Emb I gluingInterval),
        (∀ u x, (N.tensorProduct N').iso I u = leftFactor _ x → ∀ v,
          O.gapSplitting U N N' (S.rep ((N.tensor N').net.map j u) v) =
            leftAmp ((O.middle N).rep (N.net.map j x)) (O.gapSplitting U N N' v)) →
        ∀ x, T ∘L (S.toBimodule.restrict g g).left (N.net.map j x) =
          (S.toBimodule.restrict g g).left (N.net.map j x) ∘L T := fun j h x => by
      obtain ⟨u, hu⟩ := ((N.tensorProduct N').bijective _).2 (leftFactor _ x)
      have hm := (N.tensorProduct N').map_left j u x hu
      have hg : g (N.net.map j x) = (N.tensor N').net.map j u :=
        (congrArg ι hm.symm).trans (hback _)
      refine ContinuousLinearMap.ext fun v => w₀.injective ?_
      show w₀ (T (S.rep (g (N.net.map j x)) v)) = w₀ (S.rep (g (N.net.map j x)) (T v))
      rw [hg]
      exact (hT _).trans ((h u x hu v).trans ((congrArg (leftAmp _) (hT v)).symm.trans
        ((hw₀.1 _ _ hm).1 _).symm))
    have h := Sector.comp_eq_of_generated (f₁ := N.net.map k) (f₂ := N.net.map k')
      (S.toBimodule.restrict g g).left_normal (S.toBimodule.restrict g g).left_normal
      (N.net.map_star k) (N.net.map_star k')
      (N.isConformal.strongAdditivity k k' (union_range_gapEmb hc hd hid hid' hk hk')) T
      (key k fun u => (O.gapSplitting_rep_upper hU N N' hk u).1)
      (key k' fun u => (O.gapSplitting_rep_lower hU N N' hk' u).1) x
    rw [show z = g x from (hback z).symm.trans (congrArg ι hz)]
    exact DFunLike.congr_fun h v
  -- the left action of the second
  have hr : ∀ z y, (N.tensorProduct N').iso gluingInterval z = rightFactor _ y → ∀ v,
      T (S.rep z v) = S.rep z (T v) := by
    intro z y hz v
    let g := ι.comp (rightFactorHom (N.net.alg gluingInterval).alg (N'.net.alg gluingInterval).alg)
    have key : ∀ {I : Interval} (j : Interval.Emb I gluingInterval),
        (∀ u y, (N.tensorProduct N').iso I u = rightFactor _ y → ∀ v,
          O.gapSplitting U N N' (S.rep ((N.tensor N').net.map j u) v) =
            rightAmp ((O.middle N').rep (N'.net.map j y)) (O.gapSplitting U N N' v)) →
        ∀ y, T ∘L (S.toBimodule.restrict g g).left (N'.net.map j y) =
          (S.toBimodule.restrict g g).left (N'.net.map j y) ∘L T := fun j h y => by
      obtain ⟨u, hu⟩ := ((N.tensorProduct N').bijective _).2 (rightFactor _ y)
      have hm := (N.tensorProduct N').map_right j u y hu
      have hg : g (N'.net.map j y) = (N.tensor N').net.map j u :=
        (congrArg ι hm.symm).trans (hback _)
      refine ContinuousLinearMap.ext fun v => w₀.injective ?_
      show w₀ (T (S.rep (g (N'.net.map j y)) v)) = w₀ (S.rep (g (N'.net.map j y)) (T v))
      rw [hg]
      exact (hT _).trans ((h u y hu v).trans ((congrArg (rightAmp _) (hT v)).symm.trans
        ((hw₀.2.1 _ _ hm).1 _).symm))
    have h := Sector.comp_eq_of_generated (f₁ := N'.net.map k) (f₂ := N'.net.map k')
      (S.toBimodule.restrict g g).left_normal (S.toBimodule.restrict g g).left_normal
      (N'.net.map_star k) (N'.net.map_star k')
      (N'.isConformal.strongAdditivity k k' (union_range_gapEmb hc hd hid hid' hk hk')) T
      (key k fun u => (O.gapSplitting_rep_upper hU N N' hk u).2)
      (key k' fun u => (O.gapSplitting_rep_lower hU N N' hk' u).2) y
    rw [show z = g y from (hback z).symm.trans (congrArg ι hz)]
    exact DFunLike.congr_fun h v
  refine ⟨fun z x hz => ⟨fun v => ?_, (O.gapSplitting_right hU N N' z).1 x hz⟩,
    fun z y hz => ⟨fun v => ?_, (O.gapSplitting_right hU N N' z).2 y hz⟩⟩
  · rw [← hT, hl z x hz, (hw₀.1 z x hz).1, hT]
  · rw [← hT, hr z y hz, (hw₀.2.1 z y hz).1, hT]

/-- The comparison is natural. -/
theorem identityVacuumComparison_natural {N N' P P' : FiniteNet} (α : N ⟶ P) (β : N' ⟶ P') :
    O.identityVacuumComparison N N' ≫
        O.vacuumFunctor.map (identityFunctor.map (FiniteNet.tensorMap α β)) =
      SectorObj.tensorMap (O.vacuumFunctor.map (identityFunctor.map α))
          (O.vacuumFunctor.map (identityFunctor.map β)) ≫ O.identityVacuumComparison P P' := by
  simp only [identityVacuumComparison]
  rw [Category.assoc, ← Functor.map_comp, ← identityComparison_natural, Functor.map_comp,
    ← Category.assoc, ← O.vacuumComparison_natural, Category.assoc]

/-- The comparison respects the exchange. -/
theorem identityVacuumComparison_exchange (N N' : FiniteNet) :
    O.identityVacuumComparison N N' ≫
        O.vacuumFunctor.map (identityFunctor.map (FiniteNet.exchange N N')) =
      SectorObj.exchange (O.vacuumFunctor.obj (identityFunctor.obj N))
          (O.vacuumFunctor.obj (identityFunctor.obj N')) ≫ O.identityVacuumComparison N' N := by
  simp only [identityVacuumComparison]
  rw [Category.assoc, ← Functor.map_comp, identityComparison_exchange, Functor.map_comp,
    ← Category.assoc, O.vacuumComparison_exchange, Category.assoc]

/-- The comparison respects the reassociation. -/
theorem identityVacuumComparison_reassociation (N N' N'' : FiniteNet) :
    SectorObj.tensorMap (O.identityVacuumComparison N N')
          (𝟙 (O.vacuumFunctor.obj (identityFunctor.obj N''))) ≫
        O.identityVacuumComparison (N.tensor N') N'' ≫
          O.vacuumFunctor.map (identityFunctor.map (FiniteNet.reassociation N N' N'')) =
      SectorObj.reassociation (O.vacuumFunctor.obj (identityFunctor.obj N))
          (O.vacuumFunctor.obj (identityFunctor.obj N'))
          (O.vacuumFunctor.obj (identityFunctor.obj N'')) ≫
        SectorObj.tensorMap (𝟙 (O.vacuumFunctor.obj (identityFunctor.obj N)))
            (O.identityVacuumComparison N' N'') ≫
          O.identityVacuumComparison N (N'.tensor N'') := by
  let X := identityFunctor.obj N
  let Y := identityFunctor.obj N'
  let Z := identityFunctor.obj N''
  let V := O.vacuumFunctor
  have h₁ : SectorObj.tensorMap (O.identityVacuumComparison N N') (𝟙 (V.obj Z)) ≫
      O.vacuumComparison (identityFunctor.obj (N.tensor N')) Z =
      (SectorObj.tensorMap (O.vacuumComparison X Y) (𝟙 (V.obj Z)) ≫
        O.vacuumComparison (DefectObj.tensor X Y) Z) ≫
          V.map (DefectObj.tensorMap (identityComparison N N') (𝟙 Z)) := by
    rw [Category.assoc, ← O.vacuumComparison_natural, ← Category.assoc,
      SectorObj.tensorMap_comp, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have h₂ : SectorObj.tensorMap (𝟙 (V.obj X)) (O.identityVacuumComparison N' N'') ≫
      O.vacuumComparison X (identityFunctor.obj (N'.tensor N'')) =
      (SectorObj.tensorMap (𝟙 (V.obj X)) (O.vacuumComparison Y Z) ≫
        O.vacuumComparison X (DefectObj.tensor Y Z)) ≫
          V.map (DefectObj.tensorMap (𝟙 X) (identityComparison N' N'')) := by
    rw [Category.assoc, ← O.vacuumComparison_natural, ← Category.assoc,
      SectorObj.tensorMap_comp, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  simp only [identityVacuumComparison] at h₁ h₂ ⊢
  rw [Category.assoc, ← Functor.map_comp, ← Category.assoc, h₁, Category.assoc,
    ← Functor.map_comp, identityComparison_reassociation,
    ← Category.assoc (SectorObj.tensorMap (𝟙 _) _), h₂]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (O.vacuumComparison (DefectObj.tensor X Y) Z), ← Category.assoc,
    O.vacuumComparison_reassociation]
  simp only [Category.assoc]
  rfl

/-- The comparison respects the removal of the trivial net. -/
theorem identityVacuumComparison_removal (N : FiniteNet) :
    SectorObj.tensorMap (𝟙 (O.vacuumFunctor.obj (identityFunctor.obj N))) O.vacuumUnit ≫
        O.identityVacuumComparison N FiniteNet.trivial ≫
          O.vacuumFunctor.map (identityFunctor.map (FiniteNet.removal N)) =
      SectorObj.removal (O.vacuumFunctor.obj (identityFunctor.obj N)) := by
  exact (congrArg (SectorObj.tensorMap _ O.vacuumUnit ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (O.vacuumComparison _ _ ≫ ·) ((O.vacuumFunctor.map_comp _ _).symm.trans
      (congrArg O.vacuumFunctor.map (identityComparison_removal N)))))).trans
    (O.vacuumComparison_removal (identityFunctor.obj N))

variable (hnat : ∀ {N P : FiniteNet} (α : NetIso N.net P.net)
  {W : (O.middle N).space ≃ₗᵢ[ℂ] (O.middle P).space}
  {e : (O.vacuum (Defect.identity N)).sector.space →L[ℂ]
    (O.vacuum (Defect.identity P)).sector.space},
  IsCanonicalUnitary (O.middle N) (O.middle P) (α.hom gluingInterval) W →
    IsVacuumMap (X := (O.vacuum (Defect.identity N)).sector.toBimodule)
      (X' := (O.vacuum (Defect.identity P)).sector.toBimodule)
      (α.hom BiInterval.standard.oriented) (O.vacuumIso (Defect.identity N))
      (O.vacuumIso (Defect.identity P)) e → ∀ v, e (U N v) = U P (W v))

include hnat in
/-- Gap units carry canonical unitaries to maps of vacuum sectors. -/
theorem gapUnit_canonicalUnitary {N P : FiniteNet} (α : N ⟶ P)
    {W : (O.middle N).space ≃ₗᵢ[ℂ] (O.middle P).space}
    (hW : IsCanonicalUnitary (O.middle N) (O.middle P) (α.hom gluingInterval) W)
    (v : (O.middle N).space) :
    (O.vacuumFunctor.map (identityFunctor.map α)).toCLM (U N v) = U P (W v) :=
  hnat α hW (O.isVacuumMap_vacuumFunctor (identityFunctor.map α)) v

include hnat in
/-- The splitting is natural in isomorphisms of nets. -/
theorem gapSplitting_natural {N N' P P' : FiniteNet} (α : N ⟶ P) (β : N' ⟶ P')
    {W₁ : (O.middle N).space ≃ₗᵢ[ℂ] (O.middle P).space}
    {W₂ : (O.middle N').space ≃ₗᵢ[ℂ] (O.middle P').space}
    {W : (O.middle (N.tensor N')).space ≃ₗᵢ[ℂ] (O.middle (P.tensor P')).space}
    (h₁ : IsCanonicalUnitary (O.middle N) (O.middle P) (α.hom gluingInterval) W₁)
    (h₂ : IsCanonicalUnitary (O.middle N') (O.middle P') (β.hom gluingInterval) W₂)
    (h : IsCanonicalUnitary (O.middle (N.tensor N')) (O.middle (P.tensor P'))
      ((FiniteNet.tensorMap α β).hom gluingInterval) W) (v : (O.middle (N.tensor N')).space) :
    O.gapSplitting U P P' (W v) = map (W₁.toContinuousLinearEquiv : _ →L[ℂ] (O.middle P).space)
      (W₂.toContinuousLinearEquiv : _ →L[ℂ] (O.middle P').space) (O.gapSplitting U N N' v) := by
  let w := O.gapSplitting U N N'
  let w' := O.gapSplitting U P P'
  have key : ∀ a b, W (w.symm (tensorVector a b)) = w'.symm (tensorVector (W₁ a) (W₂ b)) := by
    intro a b
    refine (U (P.tensor P')).injective
      ((O.gapUnit_canonicalUnitary hnat (FiniteNet.tensorMap α β) h _).symm.trans
        ((congrArg _ (O.gapSplitting_spec U N N' a b)).trans ?_))
    refine (congrArg (fun f : SectorObj.tensor _ _ ⟶ _ => f.toCLM ((SectorObj.space
      (O.vacuumFunctor.obj (identityFunctor.obj N))
      (O.vacuumFunctor.obj (identityFunctor.obj N'))).symm (tensorVector (U N a) (U N' b))))
      (O.identityVacuumComparison_natural α β)).trans ?_
    refine ((congrArg (O.identityVacuumComparison P P').toCLM
      (SectorObj.tensorMap_apply _ _ _ _)).trans ?_).trans
        (O.gapSplitting_spec U P P' (W₁ a) (W₂ b)).symm
    exact congrArg₂ (fun s t => (O.identityVacuumComparison P P').toCLM ((SectorObj.space
      (O.vacuumFunctor.obj (identityFunctor.obj P))
      (O.vacuumFunctor.obj (identityFunctor.obj P'))).symm (tensorVector s t)))
      (O.gapUnit_canonicalUnitary hnat α h₁ a) (O.gapUnit_canonicalUnitary hnat β h₂ b)
  obtain ⟨m, hm⟩ := exists_unitary_eq_map W₁ W₂
  refine Eq.trans ?_ (hm (w v))
  refine DFunLike.congr_fun (SectorObj.operator_ext w
    (S := (W.trans w').toLinearIsometry.toContinuousLinearMap)
    (T := (w.trans m).toLinearIsometry.toContinuousLinearMap) fun a b => ?_) v
  show w' (W (w.symm (tensorVector a b))) = m (w (w.symm (tensorVector a b)))
  rw [key, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, hm,
    map_tensorVector]
  rfl

include hnat in
/-- The canonical unitary over an exchange exchanges the factors of the splitting. -/
theorem gapSplitting_exchange {N N' : FiniteNet} {χ : N.tensor N' ⟶ N'.tensor N}
    (hχ : χ = FiniteNet.exchange N N')
    {W : (O.middle (N.tensor N')).space ≃ₗᵢ[ℂ] (O.middle (N'.tensor N)).space}
    (hW : IsCanonicalUnitary (O.middle (N.tensor N')) (O.middle (N'.tensor N))
      (χ.hom gluingInterval) W) (a : (O.middle N).space) (b : (O.middle N').space) :
    W ((O.gapSplitting U N N').symm (tensorVector a b)) =
      (O.gapSplitting U N' N).symm (tensorVector b a) := by
  subst hχ
  refine (U (N'.tensor N)).injective
    ((O.gapUnit_canonicalUnitary hnat _ hW _).symm.trans
      ((congrArg _ (O.gapSplitting_spec U N N' a b)).trans ?_))
  refine (congrArg (fun f : SectorObj.tensor _ _ ⟶ _ => f.toCLM ((SectorObj.space
    (O.vacuumFunctor.obj (identityFunctor.obj N))
    (O.vacuumFunctor.obj (identityFunctor.obj N'))).symm (tensorVector (U N a) (U N' b))))
    (O.identityVacuumComparison_exchange N N')).trans ?_
  exact (congrArg (O.identityVacuumComparison N' N).toCLM (SectorObj.exchange_apply _ _)).trans
    (O.gapSplitting_spec U N' N b a).symm

include hnat in
/-- The canonical unitary over a reassociation moves the brackets of the splittings. -/
theorem gapSplitting_reassociation {N N' N'' : FiniteNet}
    {χ : (N.tensor N').tensor N'' ⟶ N.tensor (N'.tensor N'')}
    (hχ : χ = FiniteNet.reassociation N N' N'')
    {W : (O.middle ((N.tensor N').tensor N'')).space ≃ₗᵢ[ℂ]
      (O.middle (N.tensor (N'.tensor N''))).space}
    (hW : IsCanonicalUnitary (O.middle ((N.tensor N').tensor N''))
      (O.middle (N.tensor (N'.tensor N''))) (χ.hom gluingInterval) W)
    (a : (O.middle N).space) (b : (O.middle N').space) (e : (O.middle N'').space) :
    W ((O.gapSplitting U (N.tensor N') N'').symm
        (tensorVector ((O.gapSplitting U N N').symm (tensorVector a b)) e)) =
      (O.gapSplitting U N (N'.tensor N'')).symm
        (tensorVector a ((O.gapSplitting U N' N'').symm (tensorVector b e))) := by
  subst hχ
  let V (N : FiniteNet) := O.vacuumFunctor.obj (identityFunctor.obj N)
  refine (U (N.tensor (N'.tensor N''))).injective
    ((O.gapUnit_canonicalUnitary hnat _ hW _).symm.trans
      ((congrArg _ (O.gapSplitting_spec U (N.tensor N') N'' _ e)).trans ?_))
  refine (congrArg (fun t => (O.vacuumFunctor.map (identityFunctor.map
      (FiniteNet.reassociation N N' N''))).toCLM
      ((O.identityVacuumComparison (N.tensor N') N'').toCLM t))
    ((congrArg (fun s => (SectorObj.space (V (N.tensor N')) (V N'')).symm
      (tensorVector s (U N'' e))) (O.gapSplitting_spec U N N' a b)).trans
      (SectorObj.tensorMap_apply (O.identityVacuumComparison N N') (𝟙 (V N'')) _ _).symm)).trans ?_
  refine (congrArg (fun f : SectorObj.tensor _ _ ⟶ _ => f.toCLM
    ((SectorObj.space (SectorObj.tensor (V N) (V N')) (V N'')).symm (tensorVector
      ((SectorObj.space (V N) (V N')).symm (tensorVector (U N a) (U N' b))) (U N'' e))))
    (O.identityVacuumComparison_reassociation N N' N'')).trans ?_
  refine (congrArg (fun t => (O.identityVacuumComparison N (N'.tensor N'')).toCLM
    ((SectorObj.tensorMap (𝟙 (V N)) (O.identityVacuumComparison N' N'')).toCLM t))
    (SectorObj.reassociation_apply _ _ _)).trans ?_
  exact ((congrArg (O.identityVacuumComparison N (N'.tensor N'')).toCLM
    (SectorObj.tensorMap_apply (𝟙 (V N)) (O.identityVacuumComparison N' N'') _ _)).trans
      (congrArg (fun t => (O.identityVacuumComparison N (N'.tensor N'')).toCLM
        ((SectorObj.space (V N) (V (N'.tensor N''))).symm (tensorVector (U N a) t)))
        (O.gapSplitting_spec U N' N'' b e).symm)).trans
    (O.gapSplitting_spec U N (N'.tensor N'') a _).symm

variable (U) in
/-- The unit vector of the splitting: the gap unit carries it to the unit of the vacuum. -/
def gapSplittingUnit : (O.middle FiniteNet.trivial).space :=
  (U FiniteNet.trivial).symm (O.vacuumUnit.toCLM (SectorObj.unitSpace.symm 1))

/-- It has norm one and spans the line. -/
theorem gapSplittingUnit_spec : ‖O.gapSplittingUnit U‖ = 1 ∧
    ∀ v : (O.middle FiniteNet.trivial).space, ∃ r : ℂ, v = r • O.gapSplittingUnit U := by
  obtain ⟨o, -, ho, hspan, hc⟩ := O.exists_vacuumUnit.choose_spec.2.2.2
  have h : U FiniteNet.trivial (O.gapSplittingUnit U) =
      O.vacuumIso DefectObj.unit.defect o :=
    ((U FiniteNet.trivial).apply_symm_apply _).trans ((hc _).trans
      ((congrArg (fun r : ℂ => r • O.vacuumIso DefectObj.unit.defect o)
        (SectorObj.unitSpace.apply_symm_apply 1)).trans (one_smul _ _)))
  refine ⟨((U FiniteNet.trivial).norm_map _).symm.trans ((congrArg norm h).trans
    (((O.vacuumIso DefectObj.unit.defect).norm_map o).trans ho)), fun v => ?_⟩
  obtain ⟨r, hr⟩ := hspan ((O.vacuumIso DefectObj.unit.defect).symm (U FiniteNet.trivial v))
  exact ⟨r, (U FiniteNet.trivial).injective (((O.vacuumIso DefectObj.unit.defect).apply_symm_apply
    (U FiniteNet.trivial v)).symm.trans ((congrArg _ hr).trans
      ((map_smul (O.vacuumIso DefectObj.unit.defect) r o).trans
        ((congrArg (r • ·) h.symm).trans (map_smul (U FiniteNet.trivial) r _).symm))))⟩

include hnat in
/-- The canonical unitary over the removal of the trivial net removes the unit vector. -/
theorem gapSplitting_removal {N : FiniteNet} {χ : N.tensor FiniteNet.trivial ⟶ N}
    (hχ : χ = FiniteNet.removal N)
    {W : (O.middle (N.tensor FiniteNet.trivial)).space ≃ₗᵢ[ℂ] (O.middle N).space}
    (hW : IsCanonicalUnitary (O.middle (N.tensor FiniteNet.trivial)) (O.middle N)
      (χ.hom gluingInterval) W) (a : (O.middle N).space) :
    W ((O.gapSplitting U N FiniteNet.trivial).symm (tensorVector a (O.gapSplittingUnit U))) =
      a := by
  subst hχ
  let X := O.vacuumFunctor.obj (identityFunctor.obj N)
  refine (U N).injective ((O.gapUnit_canonicalUnitary hnat _ hW _).symm.trans
    ((congrArg _ (O.gapSplitting_spec U N FiniteNet.trivial a _)).trans ?_))
  refine (congrArg (fun t => (O.vacuumFunctor.map (identityFunctor.map
      (FiniteNet.removal N))).toCLM ((O.identityVacuumComparison N FiniteNet.trivial).toCLM t))
    ((congrArg (fun s => (SectorObj.space X (O.vacuumFunctor.obj DefectObj.unit)).symm
      (tensorVector (U N a) s)) ((U FiniteNet.trivial).apply_symm_apply _)).trans
      (O.tensorMap_vacuumUnit_apply (X := identityFunctor.obj N) (U N a)
        (SectorObj.unitSpace.symm 1)).symm)).trans ?_
  refine (congrArg (fun f : SectorObj.tensor _ _ ⟶ _ => f.toCLM
    ((SectorObj.space X SectorObj.unit).symm
      (tensorVector (U N a) (SectorObj.unitSpace.symm 1))))
    (O.identityVacuumComparison_removal N)).trans ?_
  exact (SectorObj.removal_apply _ _).trans ((congrArg (· • U N a)
    (SectorObj.unitSpace.apply_symm_apply 1)).trans (one_smul _ _))

variable (U) in
/-- **The splittings through natural gap units.** -/
def gapMiddleSplitting : O.MiddleSplitting where
  iso := O.gapSplitting U
  isTensorSplit := O.isTensorSplit_gapSplitting hc hd hid hid' hU
  natural α β _ _ _ h₁ h₂ h v := O.gapSplitting_natural hnat α β h₁ h₂ h v
  exchange hχ _ hW a b := O.gapSplitting_exchange hnat hχ hW a b
  reassociation hχ _ hW a b e := O.gapSplitting_reassociation hnat hχ hW a b e
  unit := O.gapSplittingUnit U
  norm_unit := O.gapSplittingUnit_spec.1
  span_unit := O.gapSplittingUnit_spec.2
  removal hχ _ hW a := O.gapSplitting_removal hnat hχ hW a

end Operations

namespace Choices

variable (C : Choices)

/-- The splittings through the left gap units. -/
def middleSplitting : C.op.MiddleSplitting :=
  C.op.gapMiddleSplitting C.leftGapUnit C.leftConversion.isGapCollapse_collapse
    C.leftConversion.isGapCollapse_collapse C.leftConversion.collapse_id
    C.leftConversion.collapse_id C.isGapUnit fun α _ _ hW he v => (C.gapUnit_natural α hW he).1 v

/-- The left gap unit of a tensor product is the tensor product of the left gap units. -/
theorem leftGapUnit_tensor (N N' : FiniteNet) (a : (C.op.middle N).space)
    (b : (C.op.middle N').space) :
    C.leftGapUnit (N.tensor N') ((C.middleSplitting.iso N N').symm (tensorVector a b)) =
      (C.op.identityVacuumComparison N N').toCLM
        ((SectorObj.space (C.op.vacuumFunctor.obj (identityFunctor.obj N))
          (C.op.vacuumFunctor.obj (identityFunctor.obj N'))).symm
          (tensorVector (C.leftGapUnit N a) (C.leftGapUnit N' b))) :=
  C.op.gapSplitting_spec C.leftGapUnit N N' a b

end Choices

end FieldTheoryResults.ConformalNets
