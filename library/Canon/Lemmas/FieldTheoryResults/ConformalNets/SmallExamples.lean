/-
Small nets and a bicoloured net without locality, for tests of the categories of finite nets.
-/
import Canon.ConformalNet.Sector
import Canon.Lemmas.ConformalNet.ExchangeNet
import Canon.Lemmas.ConformalNet.SmallNets
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TrivialFinite
import Canon.Lemmas.VonNeumann.DiagonalTensor

/-!
# Small finite nets and a bicoloured net that is no defect

* The diagonal operators on `ℂ²` form a finite conformal net.
* The scalars on a space which is not separable form a finite net, although they are no conformal
  net.
* All operators on `ℂ²` between two copies of the diagonal operators form a bicoloured net in
  which white intervals do not commute with bicoloured ones.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.SmallExamples

open Filter VonNeumannAlgebra VonNeumannAlgebra.Plane ConformalNet ConformalNet.SmallNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The diagonal operators form a conformal net. -/
theorem isConformal_twoPointNet : twoPointNet.IsConformal where
  separable _ := inferInstanceAs (TopologicalSpace.SeparableSpace Space)
  continuous _ _ _ _ _ _ hε := Eventually.of_forall fun _ _ _ =>
    (norm_eq_zero.2 (sub_eq_zero.2 rfl)).le.trans hε.le
  locality _ _ _ x y := diag_mul_comm _ _
  strongAdditivity f g _ := isGeneratedBy_of_surjective (fun x => twoPointNet.map f x)
    (diagPower_surjective false)
    (Set.union_subset (Set.range_subset_iff.2 fun x => (twoPointNet.map f x).2)
      (Set.range_subset_iff.2 fun x => (twoPointNet.map g x).2))
    Set.subset_union_left
  split _ _ _ _ _ := exists_productHom_diag
  innerCovariance _ _ _ := ⟨1, one_mem _, fun x => by
    show x = 1 * x * star 1
    rw [star_one, one_mul, mul_one]⟩
  vacuumSectorLo _ _ _ _ := ⟨diagStandard, diag.toStarSubalgebra.subtype,
    isNormalMap_subtype, fun _ => rfl, fun _ => rfl⟩
  vacuumSectorHi _ _ _ _ := ⟨diagStandard, diag.toStarSubalgebra.subtype,
    isNormalMap_subtype, fun _ => rfl, fun _ => rfl⟩

/-- The numbers as scalar operators on the line. -/
def ofNumber : ℂ →⋆ₐ[ℂ] scalarAlgebra.Elements := StarAlgHom.ofId ℂ _

/-- Scalar operators on the line are numbers. -/
theorem bijective_ofNumber : Function.Bijective ofNumber := by
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · have h' : (a • (1 : ℂ →L[ℂ] ℂ)) = b • 1 := congrArg Subtype.val h
    simpa using congrArg (fun k : ℂ →L[ℂ] ℂ => k 1) h'
  · let k : ℂ →L[ℂ] ℂ := x.1
    exact ⟨k 1, Subtype.ext (show (k 1 • (1 : ℂ →L[ℂ] ℂ)) = k from
      ContinuousLinearMap.ext_ring (by simp))⟩

/-- The trivial net can be a summand of a finite net. -/
theorem trivial_summand : Net.trivial.IsConformal ∧ Net.trivial.IsIrreducible ∧
    Net.trivial.muIndex ≠ ⊤ := by
  refine ⟨Net.isConformal_trivial, fun I => ?_, ?_⟩
  · refine isFactor_iff_isFactorB.mpr ?_
    have h : (Net.trivial.alg I).alg = allOperators ℂ := algebra_line_eq _
    rw [h]
    exact isFactor_allOperators
  · rw [show Net.trivial.muIndex = 1 from ?_]
    · exact ENNReal.one_ne_top
    · refine (Net.trivial.muIndex_eq ScalarBimodule.standard).trans ?_
      exact (congrArg₂ minimalIndex (algebra_line_eq _) (algebra_line_eq _)).trans
        (minimalIndex_self (H := ℂ) isFactor_allOperators)

/-- The diagonal operators form a finite net. -/
theorem isFinite_twoPointNet : twoPointNet.IsFinite :=
  ⟨2, fun _ => Net.trivial, fun _ => trivial_summand,
    fun i _ => ofNumber.comp (entry i), fun _ _ _ _ _ => rfl, fun _ =>
      (Function.Bijective.piMap (f := fun _ : Fin 2 => ⇑ofNumber)
        fun _ => bijective_ofNumber).comp bijective_entry⟩

/-- The scalars on a space which is not separable form a finite net: algebraically it is the
trivial net. -/
theorem isFinite_wideNet : wideNet.IsFinite := by
  let H := lp (fun _ : ℝ => ℂ) 2
  let φ : ℂ →⋆ₐ[ℂ] (scalarOperators H).toStarSubalgebra :=
    StarAlgHom.ofId ℂ (scalarOperators H).toStarSubalgebra
  have hnt : Nontrivial H := ⟨⟨lp.single 2 (0 : ℝ) (1 : ℂ), 0, fun h => by
    have := congrArg (fun v : H => (v : ℝ → ℂ) 0) h
    simp at this⟩⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b h => ?_, fun x => ?_⟩
    · obtain ⟨v, hv⟩ := exists_ne (0 : H)
      have h' : a • v = b • v :=
        congrArg (fun z : (scalarOperators H).toStarSubalgebra => (z.1 : H →L[ℂ] H) v) h
      exact smul_left_injective ℂ hv h'
    · obtain ⟨c, hc⟩ := mem_scalarOperators.1 x.2
      exact ⟨c, Subtype.ext hc.symm⟩
  refine ⟨1, fun _ => Net.trivial, fun _ => trivial_summand,
    fun _ _ => ofNumber.comp (StarAlgEquiv.ofBijective φ hφ).symm.toStarAlgHom,
    fun _ _ _ _ _ => rfl, fun _ => ⟨fun x y h => ?_, fun c => ?_⟩⟩
  · exact (StarAlgEquiv.ofBijective φ hφ).symm.injective
      (bijective_ofNumber.1 (congrFun h 0))
  · obtain ⟨a, ha⟩ := bijective_ofNumber.2 (c 0)
    exact ⟨StarAlgEquiv.ofBijective φ hφ a, funext fun i => by
      rw [Subsingleton.elim i 0, ← ha]
      exact congrArg ofNumber ((StarAlgEquiv.ofBijective φ hφ).symm_apply_apply a)⟩

/-- Transposition fixes diagonal operators. -/
theorem transpose_of_mem_diag {x : Space →L[ℂ] Space} (hx : x ∈ diag) : Plane.transpose x = x := by
  refine mat_injective ?_
  obtain ⟨h01, h10⟩ := mem_diag_iff.1 hx
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Plane.transpose, transposeOp, mat] <;> simp_all [mat]

/-- A diagonal operator among all operators. -/
def inclDiag (K : Interval) : (twoPointNet.alg K).Elements →ₗ[ℂ] planeAlg.Elements where
  toFun x := ⟨x.1, mem_allOperators (H := Space) _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Transposition fixes their inclusion. -/
theorem transposeMap_inclDiag (b : Bool) (K : Interval) (x : (twoPointNet.alg K).Elements) :
    transposeMap b (inclDiag K x) = inclDiag K x :=
  Subtype.ext <| by
    cases b
    · rfl
    · exact transpose_of_mem_diag x.2

/-- All operators on `ℂ²` between two copies of the diagonal operators, transposed by reversing
embeddings: a bicoloured net which is not local. -/
def planeNet : BicolouredNet twoPointNet twoPointNet where
  alg _ := planeAlg
  map f := transposeMap (Exchange.bit f.IsPreserving)
  white {K _} _ := inclDiag K
  black {K _} _ := inclDiag K
  map_oriented f := ⟨Subtype.ext (transposePower_one _), fun x => Subtype.ext
      (transposePower_star _ x.1), fun h x y => by rw [Exchange.bit_of h]; rfl,
    fun h x y => by rw [Exchange.bit_of_not h]; exact Subtype.ext (Plane.transpose_mul x.1 y.1),
    isNormalMap_of_finiteDimensional (H := Space) (K := Space)
      ((transposePower (Exchange.bit f.IsPreserving)).comp
        (allOperators Space).toStarSubalgebra.subtype.toAlgHom.toLinearMap)
      fun x => norm_transposePower_le _ x.1⟩
  white_oriented {K _} _ := ⟨rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun _ x y => congrArg (inclDiag K) (diag_mul_comm x y),
    isNormalMap_subtype⟩
  black_oriented {K _} _ := ⟨rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun _ x y => congrArg (inclDiag K) (diag_mul_comm x y),
    isNormalMap_subtype⟩
  map_injective f _ _ h := Subtype.ext (transposePower_injective _ (congrArg Subtype.val h))
  map_id I x := by
    rw [Exchange.bit_of (show (BiInterval.Emb.id I).IsPreserving from rfl)]
    rfl
  map_comp g f x := by
    rw [Exchange.bit_iff (Exchange.isPreserving_comp_bi g f)]
    exact Subtype.ext (transposePower_transposePower _ _ x.1).symm
  white_comp _ _ _ := rfl
  black_comp _ _ _ := rfl
  map_white _ _ x := (transposeMap_inclDiag _ _ x).symm
  map_black _ _ x := (transposeMap_inclDiag _ _ x).symm

/-- It is not a defect. -/
theorem not_isDefect_planeNet : ¬ planeNet.IsDefect := fun h => by
  let J : BiInterval := BiInterval.standard
  let I : BiInterval := ⟨⟨-1 / 4, 1, by norm_num⟩, by norm_num, one_pos, true⟩
  let K : Interval := ⟨-1, -1 / 2, by norm_num⟩
  let f : BiInterval.Emb I J := BiInterval.Emb.incl (by norm_num [I, J, BiInterval.standard])
    (by norm_num [I, J, BiInterval.standard])
  let g : BiInterval.WhiteEmb K J :=
    BiInterval.WhiteEmb.incl (by norm_num [J, K, BiInterval.standard]) (by norm_num [K])
  have hd : Disjoint (interior f.toEmb.range) (interior g.toEmb.range) := by
    rw [show f.toEmb.range = Set.Icc (-1 / 4 : ℝ) 1 from Subtype.range_coe,
      show g.toEmb.range = Set.Icc (-1 : ℝ) (-1 / 2) from Subtype.range_coe, interior_Icc,
      interior_Icc]
    exact Set.Ioo_disjoint_Ioo.2 (by norm_num)
  have h' := congrArg Subtype.val
    (h.locality_white f g hd ⟨lift, mem_allOperators _⟩ ⟨first, first_mem_diag⟩)
  change transposePower (Exchange.bit f.IsPreserving) lift * first =
    first * transposePower (Exchange.bit f.IsPreserving) lift at h'
  rw [Exchange.bit_of (show f.IsPreserving from rfl)] at h'
  exact first_mul_lift_ne h'.symm

end FieldTheoryResults.ConformalNets.SmallExamples

end
