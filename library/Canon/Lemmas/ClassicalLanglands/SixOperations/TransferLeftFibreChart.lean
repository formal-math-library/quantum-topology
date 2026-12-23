import Canon.Lemmas.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.CyclicRightIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.FibreChart
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferProjection
import Canon.Lemmas.ClassicalLanglands.TopForm.FrameRestriction

/-!
# The left transfer bimodule in a chart adapted to a smooth morphism

In a fibre chart of `f` the pullback of functions, read in the frames of top forms, is a section
of `D_{Y←X}`. It generates from the right over `D_X`, its annihilator is the right ideal of the
derivations along the fibres, and the operators of `Y` pass through it to operators of `X` that
commute with those derivations, the same ones as through the pullback in `D_{X→Y}`.

## Main results

* `ClassicalLanglands.SixOperations.FibreChart.leftGenerator`: the section.
* `ClassicalLanglands.SixOperations.FibreChart.exists_rightMul_leftGenerator_eq`: generation.
* `ClassicalLanglands.SixOperations.FibreChart.rightMul_leftGenerator_eq_zero_iff`: annihilator.
* `ClassicalLanglands.SixOperations.FibreChart.exists_passes`: passing operators through.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

section Actions

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} {f : X ⟶ Y}

omit [CharZero k] in
/-- An operator of `X` commutes with one of `Y`. -/
theorem transferPrecompose_transferLeftAction {U : X.left.Opens} {V : Y.left.Opens}
    (h : U ≤ f.left ⁻¹ᵁ V) (P : differentialOperatorsOn Y V) (Q : differentialOperatorsOn X U)
    (φ : (functionSetting f).operators U) :
    transferPrecompose f h P (transferLeftAction f U Q φ) =
      transferLeftAction f U Q (transferPrecompose f h P φ) :=
  OperatorSetting.operators_ext fun _ _ => rfl

omit [CharZero k] in
/-- Composites of operators of `X` act by composing. -/
theorem transferLeftAction_mul {U : X.left.Opens} (b b' : differentialOperatorsOn X U)
    (φ : (functionSetting f).operators U) :
    transferLeftAction f U (b * b') φ = transferLeftAction f U b (transferLeftAction f U b' φ) :=
  OperatorSetting.operators_ext fun _ _ => rfl

omit [CharZero k] in
/-- Sums of operators of `Y` act by adding. -/
theorem transferPrecompose_add {U : X.left.Opens} {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (P P' : differentialOperatorsOn Y V) (φ : (functionSetting f).operators U) :
    transferPrecompose f h (P + P') φ = transferPrecompose f h P φ + transferPrecompose f h P' φ :=
  LinearMap.congr_fun (map_add ((transferBimodule f).act (V := V) h) (MulOpposite.op P)
    (MulOpposite.op P')) φ

omit [CharZero k] in
/-- Negatives of operators of `Y` act by negating. -/
theorem transferPrecompose_neg {U : X.left.Opens} {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (P : differentialOperatorsOn Y V) (φ : (functionSetting f).operators U) :
    transferPrecompose f h (-P) φ = -transferPrecompose f h P φ :=
  OperatorSetting.operators_ext fun p _ => map_neg (φ.1 (OperatorSetting.shrink h p)) _

omit [CharZero k] in
/-- Operators which pass through the pullback compose. -/
theorem transferPrecompose_mul_eq {U : X.left.Opens} {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    {P P' : differentialOperatorsOn Y V} {b b' : differentialOperatorsOn X U}
    (hP : transferPrecompose f h P (pullbackOperator f U) =
      transferLeftAction f U b (pullbackOperator f U))
    (hP' : transferPrecompose f h P' (pullbackOperator f U) =
      transferLeftAction f U b' (pullbackOperator f U)) :
    transferPrecompose f h (P * P') (pullbackOperator f U) =
      transferLeftAction f U (b * b') (pullbackOperator f U) :=
  (transferPrecompose_mul f h P P' _).trans ((congrArg (transferPrecompose f h P') hP).trans
    ((transferPrecompose_transferLeftAction h P' b _).trans
      ((congrArg (transferLeftAction f U b) hP').trans (transferLeftAction_mul b b' _).symm)))

omit [CharZero k] in
/-- Operators which pass through the pullback add. -/
theorem transferPrecompose_add_eq {U : X.left.Opens} {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    {P P' : differentialOperatorsOn Y V} {b b' : differentialOperatorsOn X U}
    (hP : transferPrecompose f h P (pullbackOperator f U) =
      transferLeftAction f U b (pullbackOperator f U))
    (hP' : transferPrecompose f h P' (pullbackOperator f U) =
      transferLeftAction f U b' (pullbackOperator f U)) :
    transferPrecompose f h (P + P') (pullbackOperator f U) =
      transferLeftAction f U (b + b') (pullbackOperator f U) :=
  (transferPrecompose_add h P P' _).trans ((congrArg₂ (· + ·) hP hP').trans
    (DFunLike.congr_fun (map_add (transferLeftAction f U) b b') (pullbackOperator f U)).symm)

omit [CharZero k] in
/-- Restricting an operator to its own open does nothing. -/
theorem restrictOperators_refl {U : X.left.Opens} (Q : differentialOperatorsOn X U) :
    restrictOperators X (le_refl U) Q = Q :=
  Subtype.ext (funext fun V => restrictOperators_apply X (le_refl U) Q V)

variable [Smooth X.hom] [Smooth Y.hom]

/-- The transpose does not see that the identity pulls opens back to themselves. -/
theorem transposeOn_mapId {U V : TopologicalSpace.Opens X.left.toTopCat}
    (h : U ≤ (Opens.map (𝟙 X.left.toTopCat)).obj V) (h' : U ≤ V)
    (R : differentialOperatorsOn X V) :
    (transposeOn (V := (Opens.map (𝟙 X.left.toTopCat)).obj V) h R :
      BoundedFormOperator (Y := X) U) = transposeOn (V := V) h' R :=
  rfl

/-- The right action on `D_{Y←X}` is composition with the transpose. -/
theorem transferBimoduleLeft_act_eq_formPostcompose {U V : TopologicalSpace.Opens X.left.toTopCat}
    (h : U ≤ (Opens.map (𝟙 X.left.toTopCat)).obj V) (h' : U ≤ V)
    (Q : ((differentialOperatorSheaf X).obj.obj (op V))ᵐᵒᵖ)
    (t : (transferBimoduleLeft f).carrier.obj (op U)) :
    (transferBimoduleLeft f).act h Q t = formPostcompose f (transposeOn (V := V) h' Q.unop) t := by
  have e := transposeOn_mapId h h' Q.unop
  generalize transposeOn (V := V) h' Q.unop = ψ at e ⊢
  subst e
  unfold transferBimoduleLeft RelativeAction.toRelativeBimodule
  rfl

end Actions

end ClassicalLanglands

namespace ClassicalLanglands.SixOperations

attribute [local instance] sectionsAlgebra

namespace FibreChart

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- A chart over a smaller affine chart of the target, on a basic open. -/
def basicOpen {f : X ⟶ Y} {d : ℕ} (c : FibreChart f d) (g : Γ(X.left, c.source))
    (h : Γ(Y.left, c.target))
    (hle : X.left.basicOpen g ≤ f.left ⁻¹ᵁ Y.left.basicOpen h) : FibreChart f d where
  source := X.left.basicOpen g
  target := Y.left.basicOpen h
  isAffineOpen_source := c.isAffineOpen_source.basicOpen g
  isAffineOpen_target := c.isAffineOpen_target.basicOpen h
  source_le := hle
  dim := c.dim
  targetCoord := basicOpenCoordinates Y c.isAffineOpen_target h c.targetCoord
  sourceCoord := basicOpenCoordinates X c.isAffineOpen_source g c.sourceCoord
  coord_castAdd i :=
    (congrArg (restrictSections X (X.left.basicOpen_le g)) (c.coord_castAdd i)).trans
      ((restrict_pullbackSections f c.source_le (X.left.basicOpen_le g) _).trans
        (pullbackSections_restrict f hle (Y.left.basicOpen_le h) (c.targetCoord.coord i)))

/-- The derivations along the fibres of a smaller chart are the restricted ones. -/
theorem ops_basicOpen {f : X ⟶ Y} {d : ℕ} (c : FibreChart f d) (g : Γ(X.left, c.source))
    (h : Γ(Y.left, c.target)) (hle : X.left.basicOpen g ≤ f.left ⁻¹ᵁ Y.left.basicOpen h)
    (l : Fin d) :
    (c.basicOpen g h hle).ops l = restrictOperators X (X.left.basicOpen_le g) (c.ops l) :=
  (restrictOperators_op X c.isAffineOpen_source g c.sourceCoord (Fin.natAdd c.dim l)).symm

variable {f : X ⟶ Y} {d : ℕ} (c : FibreChart f d)

omit [CharZero k] in
/-- The chart as coordinates split by an equivalence of index sets. -/
theorem coord_finSumFinEquiv (i : Fin c.dim) :
    c.sourceCoord.coord (finSumFinEquiv (.inl i)) =
      pullbackSections f c.source_le (c.targetCoord.coord i) :=
  c.coord_castAdd i

/-- The frame of the source. -/
abbrev sourceFrame : DifferentialFrame Γ(X.left, c.source)
    (differentialOperatorsOn X c.source) (c.dim + d) :=
  differentialFrameOn X c.isAffineOpen_source c.sourceCoord

/-- The frame of the target. -/
abbrev targetFrame : DifferentialFrame Γ(Y.left, c.target)
    (differentialOperatorsOn Y c.target) c.dim :=
  differentialFrameOn Y c.isAffineOpen_target c.targetCoord

/-- The transposition of the operators of the source in the chart. -/
def adjointOperator : differentialOperatorsOn X c.source →+ differentialOperatorsOn X c.source :=
  (MulOpposite.opAddEquiv.symm : (differentialOperatorsOn X c.source)ᵐᵒᵖ ≃+ _).toAddMonoidHom.comp
    c.sourceFrame.transposeEquiv.toRingHom.toAddMonoidHom

theorem adjointOperator_mul (Q R : differentialOperatorsOn X c.source) :
    c.adjointOperator (Q * R) = c.adjointOperator R * c.adjointOperator Q :=
  congrArg MulOpposite.unop (map_mul c.sourceFrame.transposeEquiv Q R)

theorem adjointOperator_adjointOperator (Q : differentialOperatorsOn X c.source) :
    c.adjointOperator (c.adjointOperator Q) = Q :=
  c.sourceFrame.transposeEquiv_unop_transposeEquiv Q

theorem adjointOperator_coeff (a : Γ(X.left, c.source)) :
    c.adjointOperator (c.sourceFrame.coeff a) = c.sourceFrame.coeff a :=
  congrArg MulOpposite.unop (c.sourceFrame.transposeEquiv_coeff a)

theorem unop_transposeEquiv_targetCoeff (a : Γ(Y.left, c.target)) :
    (c.targetFrame.transposeEquiv (c.targetFrame.coeff a)).unop = c.targetFrame.coeff a := by
  rw [c.targetFrame.transposeEquiv_coeff, MulOpposite.unop_op]

theorem adjointOperator_op (i : Fin (c.dim + d)) :
    c.adjointOperator (c.sourceFrame.op i) = -c.sourceFrame.op i :=
  congrArg MulOpposite.unop (c.sourceFrame.transposeEquiv_op i)

/-- The fibre derivations kill the pullback of functions. -/
theorem transferLeftAction_ops (l : Fin d) :
    transferLeftAction f c.source (c.ops l) (pullbackOperator f c.source) = 0 :=
  transferLeftAction_op_pullbackOperator f c.isAffineOpen_source c.isAffineOpen_target c.source_le
    c.targetCoord c.sourceCoord finSumFinEquiv c.coord_finSumFinEquiv l

/-- An operator of `Y` that passes through the pullback of functions to an operator of `X`
commuting with the fibre derivations, and whose transposition passes to the transposition. -/
def Passes (P : differentialOperatorsOn Y c.target) (b : differentialOperatorsOn X c.source) :
    Prop :=
  (∀ l, Commute b (c.ops l)) ∧
    transferPrecompose f c.source_le P (pullbackOperator f c.source) =
      transferLeftAction f c.source b (pullbackOperator f c.source) ∧
    transferPrecompose f c.source_le (c.targetFrame.transposeEquiv P).unop
        (pullbackOperator f c.source) =
      transferLeftAction f c.source (c.adjointOperator b) (pullbackOperator f c.source)

/-- Passing is multiplicative. -/
theorem Passes.mul {P P' : differentialOperatorsOn Y c.target}
    {b b' : differentialOperatorsOn X c.source} (h : c.Passes P b) (h' : c.Passes P' b') :
    c.Passes (P * P') (b * b') := by
  refine ⟨fun l => (h.1 l).mul_left (h'.1 l), transferPrecompose_mul_eq c.source_le h.2.1 h'.2.1,
    ?_⟩
  rw [adjointOperator_mul, show (c.targetFrame.transposeEquiv (P * P')).unop =
    (c.targetFrame.transposeEquiv P').unop * (c.targetFrame.transposeEquiv P).unop from
      congrArg MulOpposite.unop (map_mul c.targetFrame.transposeEquiv P P')]
  exact transferPrecompose_mul_eq c.source_le h'.2.2 h.2.2

/-- Passing is additive. -/
theorem Passes.add {P P' : differentialOperatorsOn Y c.target}
    {b b' : differentialOperatorsOn X c.source} (h : c.Passes P b) (h' : c.Passes P' b') :
    c.Passes (P + P') (b + b') := by
  refine ⟨fun l => (h.1 l).add_left (h'.1 l), transferPrecompose_add_eq c.source_le h.2.1 h'.2.1,
    ?_⟩
  rw [map_add c.adjointOperator, show (c.targetFrame.transposeEquiv (P + P')).unop =
    (c.targetFrame.transposeEquiv P).unop + (c.targetFrame.transposeEquiv P').unop from
      congrArg MulOpposite.unop (map_add c.targetFrame.transposeEquiv P P')]
  exact transferPrecompose_add_eq c.source_le h.2.2 h'.2.2

/-- A function of the target passes to its pullback. -/
theorem passes_coeff (a : Γ(Y.left, c.target)) :
    c.Passes (c.targetFrame.coeff a)
      (c.sourceFrame.coeff (pullbackSections f c.source_le a)) := by
  have key : transferPrecompose f c.source_le (c.targetFrame.coeff a)
      (pullbackOperator f c.source) = transferLeftAction f c.source
        (c.sourceFrame.coeff (pullbackSections f c.source_le a)) (pullbackOperator f c.source) := by
    refine functionSetting_ext_affine f c.isAffineOpen_target c.source_le
      (LinearMap.ext fun (s : Γ(Y.left, c.target)) => ?_)
    refine Eq.trans ?_ (transferLeftAction_pullbackOperator_apply f c.source_le _ s).symm
    rw [coe_differentialFrameOn_coeff, coe_differentialFrameOn_coeff]
    change pullbackSections f _ (restrictSections Y (inf_le_right : c.target ⊓ c.target ≤ _) a *
        restrictSections Y (inf_le_left : c.target ⊓ c.target ≤ _) s) =
      restrictSections X le_rfl (pullbackSections f c.source_le a) *
        pullbackSections f c.source_le s
    rw [← map_mul, ← pullbackSections_restrict f _ inf_le_left, restrictSections_self, map_mul]
  refine ⟨fun l => ?_, key, ?_⟩
  · have hd : c.sourceFrame.der (Fin.natAdd c.dim l) (pullbackSections f c.source_le a) = 0 := by
      let := pullAlgebra f c.source_le
      have := pullAlgebra_isScalarTower f c.source_le
      refine Eq.trans ?_ (LinearMap.congr_fun (c.targetCoord.deriv_inr_comp_algebraMap
        Γ(X.left, c.source) (c.sourceCoord.reindex finSumFinEquiv.symm) c.coord_castAdd l) a)
      exact (Derivation.congr_fun (c.sourceCoord.deriv_reindex finSumFinEquiv.symm (.inr l)) _).symm
    refine ((c.sourceFrame.op_coeff (Fin.natAdd c.dim l) _).trans ?_).symm
    rw [hd, map_zero, add_zero]
  · exact (congrArg (fun P => transferPrecompose f c.source_le P (pullbackOperator f c.source))
      (c.unop_transposeEquiv_targetCoeff a)).trans (key.trans
        (congrArg (fun b => transferLeftAction f c.source b (pullbackOperator f c.source))
          (c.adjointOperator_coeff _).symm))

/-- A derivation of the target passes to the one of the source extending it. -/
theorem passes_op (i : Fin c.dim) :
    c.Passes (c.targetFrame.op i) (c.sourceFrame.op (Fin.castAdd d i)) := by
  have key : transferPrecompose f c.source_le (c.targetFrame.op i) (pullbackOperator f c.source) =
      transferLeftAction f c.source (c.sourceFrame.op (Fin.castAdd d i))
        (pullbackOperator f c.source) := by
    let := pullAlgebra f c.source_le
    have := pullAlgebra_isScalarTower f c.source_le
    refine functionSetting_ext_affine f c.isAffineOpen_target c.source_le
      (LinearMap.ext fun (s : Γ(Y.left, c.target)) => ?_)
    refine Eq.trans ?_ (transferLeftAction_pullbackOperator_apply f c.source_le _ s).symm
    refine Eq.trans ?_ (differentialFrameOn_op_apply X c.isAffineOpen_source c.sourceCoord _ _).symm
    refine Eq.trans ?_ ((Derivation.congr_fun
      (c.sourceCoord.deriv_reindex finSumFinEquiv.symm (.inl i)) _).symm.trans rfl)
    refine Eq.trans ?_ (LinearMap.congr_fun (c.targetCoord.deriv_inl_comp_algebraMap
      Γ(X.left, c.source) (c.sourceCoord.reindex finSumFinEquiv.symm) c.coord_castAdd i) s).symm
    change pullbackSections f _ ((c.targetFrame.op i).1 ⟨c.target ⊓ c.target, inf_le_right⟩
      (restrictSections Y inf_le_left s)) = pullbackSections f c.source_le (c.targetCoord.deriv i s)
    rw [← (c.targetFrame.op i).2.1 ⟨c.target, le_rfl⟩ ⟨_, inf_le_right⟩ inf_le_left,
      differentialFrameOn_op_apply]
    exact (pullbackSections_restrict f _ inf_le_left _).symm
  refine ⟨fun l => c.sourceFrame.op_commute _ _, key, ?_⟩
  rw [adjointOperator_op, show (c.targetFrame.transposeEquiv (c.targetFrame.op i)).unop =
    -c.targetFrame.op i from congrArg MulOpposite.unop (c.targetFrame.transposeEquiv_op i)]
  exact (transferPrecompose_neg c.source_le _ _).trans ((congrArg Neg.neg key).trans
    (DFunLike.congr_fun (map_neg (transferLeftAction f c.source) _) _).symm)

/-- **Every operator of the target passes through the pullback of functions.** -/
theorem exists_passes (P : differentialOperatorsOn Y c.target) : ∃ b, c.Passes P b := by
  obtain ⟨s, rfl⟩ := c.targetFrame.nf.surjective P
  induction s using MvPolynomial.induction_on with
  | C a => exact ⟨_, by rw [DifferentialFrame.nf_C]; exact c.passes_coeff a⟩
  | add p q hp hq =>
    obtain ⟨b, hb⟩ := hp
    obtain ⟨b', hb'⟩ := hq
    exact ⟨b + b', by rw [map_add]; exact hb.add c hb'⟩
  | mul_X p i hp =>
    obtain ⟨b, hb⟩ := hp
    exact ⟨b * _, by rw [DifferentialFrame.nf_mul_X]; exact hb.mul c (c.passes_op i)⟩

section Generator

variable [Smooth X.hom] [Smooth Y.hom]

omit [CharZero k] [Smooth Y.hom] in
theorem source_le_dimensionLocus : c.source ≤ dimensionLocus X (c.dim + d) :=
  have : Algebra.Smooth k Γ(X.left, c.source) := smooth_sections (k := k) c.isAffineOpen_source
  le_dimensionLocus_of_coordinateSystem c.isAffineOpen_source c.sourceCoord

omit [CharZero k] [Smooth X.hom] in
theorem target_le_dimensionLocus : c.target ≤ dimensionLocus Y c.dim :=
  have : Algebra.Smooth k Γ(Y.left, c.target) := smooth_sections (k := k) c.isAffineOpen_target
  le_dimensionLocus_of_coordinateSystem c.isAffineOpen_target c.targetCoord

/-- The left transfer bimodule in the frames of the chart. -/
def leftFrame {W : X.left.Opens} (hW : W ≤ c.source) :
    (transferBimoduleLeft f).carrier.obj (op W) ≃+ (functionSetting f).operators W :=
  transferFormEquiv f c.isAffineOpen_source c.sourceCoord c.source_le_dimensionLocus
    c.isAffineOpen_target c.targetCoord c.target_le_dimensionLocus hW (hW.trans c.source_le)

/-- **The pullback of functions in the frames, a section of `D_{Y←X}`.** -/
def leftGenerator : (transferBimoduleLeft f).carrier.obj (op c.source) :=
  (c.leftFrame le_rfl).symm (pullbackOperator f c.source)

theorem leftFrame_leftGenerator :
    c.leftFrame le_rfl c.leftGenerator = pullbackOperator f c.source :=
  AddEquiv.apply_symm_apply _ _

/-- The generator of a smaller chart is the restricted one. -/
theorem leftGenerator_basicOpen (g : Γ(X.left, c.source)) (h : Γ(Y.left, c.target))
    (hle : X.left.basicOpen g ≤ f.left ⁻¹ᵁ Y.left.basicOpen h) :
    (transferBimoduleLeft f).res (homOfLE (X.left.basicOpen_le g)) c.leftGenerator =
      (c.basicOpen g h hle).leftGenerator := by
  apply ((c.basicOpen g h hle).leftFrame le_rfl).injective
  rw [leftFrame_leftGenerator]
  refine (transferFormEquiv_basicOpen c.isAffineOpen_source c.sourceCoord g
    c.source_le_dimensionLocus _ f c.isAffineOpen_target c.targetCoord c.target_le_dimensionLocus h
    _ le_rfl hle (X.left.basicOpen_le g) ((X.left.basicOpen_le g).trans c.source_le) _).trans ?_
  refine (transferFormEquiv_restrict f _ _ _ _ _ _ le_rfl c.source_le (X.left.basicOpen_le g)
    c.leftGenerator).symm.trans ?_
  exact congrArg ((functionSetting f).restrict (X.left.basicOpen_le g)) c.leftFrame_leftGenerator

/-- Composition with a transpose, in the frames. -/
theorem leftFrame_formPostcompose (Q : differentialOperatorsOn X c.source)
    (t : (formSetting f).operators c.source) :
    c.leftFrame le_rfl (formPostcompose f (transposeOn le_rfl Q) t) =
      transferLeftAction f c.source (c.adjointOperator Q) (c.leftFrame le_rfl t) :=
  (transferFormEquiv_formPostcompose f c.isAffineOpen_source c.sourceCoord
    c.source_le_dimensionLocus c.isAffineOpen_target c.targetCoord c.target_le_dimensionLocus
    le_rfl c.source_le Q t).trans
      (congrArg (fun R => transferLeftAction f c.source R _)
        (restrictOperators_refl (c.adjointOperator Q)))

/-- The right action, in the frames. -/
theorem leftFrame_act (Q : ((differentialOperatorSheaf X).obj.obj (op c.source))ᵐᵒᵖ)
    (h : c.source ≤ (Opens.map (𝟙 X.left.toTopCat)).obj c.source)
    (t : (transferBimoduleLeft f).carrier.obj (op c.source)) :
    c.leftFrame le_rfl ((transferBimoduleLeft f).act h Q t) =
      transferLeftAction f c.source (c.adjointOperator Q.unop) (c.leftFrame le_rfl t) :=
  (congrArg (c.leftFrame le_rfl)
    (transferBimoduleLeft_act_eq_formPostcompose h le_rfl Q t)).trans
      (c.leftFrame_formPostcompose Q.unop t)

omit [Smooth X.hom] [Smooth Y.hom] in
theorem adjointOperator_unop_op (Q : differentialOperatorsOn X c.source) :
    c.adjointOperator (MulOpposite.op Q).unop = c.adjointOperator Q :=
  congrArg c.adjointOperator (MulOpposite.unop_op Q)

/-- Operators of `X` act from the right through their transpositions. -/
theorem leftFrame_rightMul (Q : differentialOperatorsOn X c.source)
    (t : (transferBimoduleLeft f).carrier.obj (op c.source)) :
    c.leftFrame le_rfl ((transferBimoduleLeft f).rightMul Q t) =
      transferLeftAction f c.source (c.adjointOperator Q) (c.leftFrame le_rfl t) :=
  (c.leftFrame_act (MulOpposite.op Q) (fun _ hx => hx) t).trans
    (congrArg (fun R => transferLeftAction f c.source R (c.leftFrame le_rfl t))
      (c.adjointOperator_unop_op Q))

/-- **The generator generates from the right.** -/
theorem exists_rightMul_leftGenerator_eq
    (t : (transferBimoduleLeft f).carrier.obj (op c.source)) :
    ∃ Q, (transferBimoduleLeft f).rightMul Q c.leftGenerator = t := by
  obtain ⟨R, hR⟩ := exists_transferLeftAction_pullbackOperator_eq_of_chart f c.isAffineOpen_source
    c.isAffineOpen_target c.source_le c.targetCoord c.sourceCoord finSumFinEquiv
    c.coord_finSumFinEquiv (c.leftFrame le_rfl t)
  refine ⟨c.adjointOperator R, (c.leftFrame le_rfl).injective ?_⟩
  rw [leftFrame_rightMul, leftFrame_leftGenerator, adjointOperator_adjointOperator, hR]

set_option maxHeartbeats 400000 in
-- the zero of the sections is found by unfolding the transfer module
/-- The annihilator of the generator, through the transposition. -/
theorem rightMul_leftGenerator_eq_zero_iff_adjointOperator
    (Q : differentialOperatorsOn X c.source) :
    (transferBimoduleLeft f).rightMul Q c.leftGenerator = 0 ↔
      transferLeftAction f c.source (c.adjointOperator Q) (pullbackOperator f c.source) = 0 := by
  rw [← (c.leftFrame le_rfl).map_eq_zero_iff, leftFrame_rightMul, leftFrame_leftGenerator]

omit [Smooth X.hom] [Smooth Y.hom] in
/-- The operators killing the pullback after transposition form the right ideal of the fibre
derivations. -/
theorem transferLeftAction_adjointOperator_eq_zero_iff (Q : differentialOperatorsOn X c.source) :
    transferLeftAction f c.source (c.adjointOperator Q) (pullbackOperator f c.source) = 0 ↔
      ∃ s : Fin d → differentialOperatorsOn X c.source,
        Q = ∑ l, c.sourceFrame.op (Fin.natAdd c.dim l) * s l := by
  refine ⟨fun hQ => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (mem_span_op_of_transferLeftAction_pullbackOperator_eq_zero f c.isAffineOpen_source
        c.source_le c.targetCoord c.sourceCoord finSumFinEquiv c.coord_finSumFinEquiv
        (c.adjointOperator Q) hQ)
    refine ⟨fun l => -c.adjointOperator (r l), ?_⟩
    refine (c.adjointOperator_adjointOperator Q).symm.trans ?_
    rw [← hr, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change c.adjointOperator (r l * c.sourceFrame.op (Fin.natAdd c.dim l)) =
      c.sourceFrame.op (Fin.natAdd c.dim l) * -c.adjointOperator (r l)
    rw [adjointOperator_mul, adjointOperator_op]
    exact Subtype.ext (funext fun V => neg_mul_comm
      ((c.sourceFrame.op (Fin.natAdd c.dim l)).1 V) ((c.adjointOperator (r l)).1 V))
  · rintro ⟨s, rfl⟩
    let φ : differentialOperatorsOn X c.source →+ (functionSetting f).operators c.source :=
      AddMonoidHom.mk'
        (fun R => transferLeftAction f c.source (c.adjointOperator R) (pullbackOperator f c.source))
        fun R R' => (congrArg (fun b => transferLeftAction f c.source b (pullbackOperator f _))
          (map_add c.adjointOperator R R')).trans
            (DFunLike.congr_fun (map_add (transferLeftAction f c.source) _ _) _)
    refine (map_sum φ _ _).trans (Finset.sum_eq_zero fun l _ => ?_)
    change transferLeftAction f c.source
      (c.adjointOperator (c.sourceFrame.op (Fin.natAdd c.dim l) * s l))
        (pullbackOperator f c.source) = 0
    refine (congrArg (fun b => transferLeftAction f c.source b (pullbackOperator f c.source))
      ((c.adjointOperator_mul _ _).trans (congrArg (c.adjointOperator (s l) * ·)
        (c.adjointOperator_op _)))).trans ?_
    refine (transferLeftAction_mul _ _ _).trans
      ((congrArg (transferLeftAction f c.source _) ?_).trans (map_zero _))
    exact (DFunLike.congr_fun (map_neg (transferLeftAction f c.source) _) _).trans
      ((congrArg Neg.neg (c.transferLeftAction_ops l)).trans neg_zero)

/-- **The annihilator of the generator is the right ideal of the fibre derivations.** -/
theorem rightMul_leftGenerator_eq_zero_iff (Q : differentialOperatorsOn X c.source) :
    (transferBimoduleLeft f).rightMul Q c.leftGenerator = 0 ↔
      ∃ s : Fin d → differentialOperatorsOn X c.source,
        Q = ∑ l, c.sourceFrame.op (Fin.natAdd c.dim l) * s l :=
  (c.rightMul_leftGenerator_eq_zero_iff_adjointOperator Q).trans
    (c.transferLeftAction_adjointOperator_eq_zero_iff Q)

/-- **An operator of the target acts on the generator as the operator it passes to.** -/
theorem act_leftGenerator_eq_rightMul {P : differentialOperatorsOn Y c.target}
    {b : differentialOperatorsOn X c.source} (h : c.Passes P b) :
    (formRelativeAction f).act c.source_le P c.leftGenerator =
      (transferBimoduleLeft f).rightMul b c.leftGenerator := by
  apply (c.leftFrame le_rfl).injective
  rw [leftFrame_rightMul, leftFrame_leftGenerator, ← h.2.2, ← leftFrame_leftGenerator]
  exact transferFormEquiv_formPrecompose f c.isAffineOpen_source c.sourceCoord
    c.source_le_dimensionLocus c.isAffineOpen_target c.targetCoord c.target_le_dimensionLocus
    le_rfl c.source_le P c.leftGenerator

end Generator

end FibreChart

end ClassicalLanglands.SixOperations
