import Canon.Geometry.Manifold.Bordism.Halation.Germ
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The origin of the real line, a cooriented embedding of the point

The embedding of the point into the real line at `0` has codimension `1`. Its normal space is the
tangent line at `0`, and each nonzero real number `s` coorients it. The coorientations by `1` and
by `-1` differ, and the reflection `x ↦ -x` of the line carries the first to the second.
-/

open CategoryTheory Manifold Module TopologicalSpace Topology SmoothManifoldCat
open scoped ContDiff

noncomputable section

namespace HalationModels

/-- The point `ℝ⁰`. -/
abbrev point : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 0)
  H := EuclideanSpace ℝ (Fin 0)
  I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
  M := EuclideanSpace ℝ (Fin 0)

/-- The real line. -/
abbrev line : SmoothManifoldCat where
  E := ℝ
  H := ℝ
  I := 𝓘(ℝ, ℝ)
  M := ℝ

/-- The origin of the real line, as an embedding of the point. -/
def origin : point.InteriorEmbedding line where
  toFun _ := 0
  isSmoothEmbedding := by
    refine ⟨⟨ℝ, inferInstance, inferInstance, fun x => ?_⟩, IsEmbedding.of_subsingleton _⟩
    refine IsImmersionAtOfComplement.mk_of_charts
      (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin 0) × ℝ) ℝ (by simp)).toContinuousLinearEquiv
      (chartAt _ x) (chartAt ℝ (0 : ℝ)) (mem_chart_source _ x) (mem_chart_source ℝ (0 : ℝ))
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (0 : ℝ))
      (by simp) ?_
    intro u _
    obtain rfl : u = 0 := Subsingleton.elim _ _
    simp [chartAt_self_eq, Prod.mk_zero_zero]
  range_subset_interior := by simp [ModelWithCorners.interior_eq_univ]

/-- The embedding of the point at the origin of the line has dimension `1`, the dimension of the
line. -/
theorem dim_origin : origin.dim = 1 := by
  simp [InteriorEmbedding.dim]

/-- The origin of the line has codimension `1`. -/
theorem codim_origin : origin.codim = 1 := by
  simp [InteriorEmbedding.codim, InteriorEmbedding.dim]

/-- The derivative of the embedding of the point has no image but `0`. -/
theorem range_mfderiv_origin (x : point.M) :
    LinearMap.range (mfderiv point.I line.I origin.toFun x :
      TangentSpace point.I x →ₗ[ℝ] TangentSpace line.I (origin.toFun x)) = ⊥ := by
  have : Subsingleton (TangentSpace point.I x) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  refine LinearMap.range_eq_bot.2 (LinearMap.ext fun v => ?_)
  rw [Subsingleton.elim v 0, map_zero]
  rfl

/-- The tangent vector `s` of the line at the origin. -/
def originNormal (s : ℝ) (x : point.M) : TangentSpace line.I (origin.toFun x) :=
  s

/-- For `s ≠ 0` the class of the tangent vector `s` in the normal space of the origin of the line is
not zero. -/
theorem mk_originNormal_ne_zero {s : ℝ} (hs : s ≠ 0) (x : point.M) :
    (Submodule.Quotient.mk (originNormal s x) : origin.normalSpace x) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, range_mfderiv_origin, Submodule.mem_bot]
  exact hs

/-- The normal space of the origin of the line has rank `1`. -/
theorem finrank_normalSpace_origin (x : point.M) : finrank ℝ (origin.normalSpace x) = 1 := by
  have : FiniteDimensional ℝ (TangentSpace line.I (origin.toFun x)) :=
    inferInstanceAs (FiniteDimensional ℝ ℝ)
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.range
    (mfderiv point.I line.I origin.toFun x :
      TangentSpace point.I x →ₗ[ℝ] TangentSpace line.I (origin.toFun x)))
  have hr : finrank ℝ (LinearMap.range (mfderiv point.I line.I origin.toFun x :
      TangentSpace point.I x →ₗ[ℝ] TangentSpace line.I (origin.toFun x))) = 0 := by
    rw [range_mfderiv_origin]
    exact finrank_bot ℝ _
  rw [hr, add_zero] at h
  exact h.trans (finrank_self ℝ)

/-- The frame of the normal line of the origin given by the vector `s ≠ 0`. -/
def originBasis (s : ℝ) (hs : s ≠ 0) (x : point.M) :
    Basis (Fin origin.codim) ℝ (origin.normalSpace x) :=
  haveI : Unique (Fin origin.codim) := by rw [codim_origin]; infer_instance
  haveI : FiniteDimensional ℝ (TangentSpace line.I (origin.toFun x)) :=
    inferInstanceAs (FiniteDimensional ℝ ℝ)
  basisOfLinearIndependentOfCardEqFinrank
    (b := fun _ => (Submodule.Quotient.mk (originNormal s x) : origin.normalSpace x))
    (linearIndependent_unique_iff.2 (mk_originNormal_ne_zero hs x))
    (by rw [Fintype.card_fin, finrank_normalSpace_origin, codim_origin])

/-- Every vector of the frame `originBasis s hs x` is the class of the tangent vector `s`. -/
theorem originBasis_apply (s : ℝ) (hs : s ≠ 0) (x : point.M) (k : Fin origin.codim) :
    originBasis s hs x k = Submodule.Quotient.mk (originNormal s x) := by
  simp [originBasis]

/-- The coorientation of the origin in the line by the vector `s ≠ 0`. -/
def originCoorientation (s : ℝ) (hs : s ≠ 0) : origin.Coorientation where
  orientation x := (originBasis s hs x).orientation
  exists_frame _ := ⟨Set.univ, Filter.univ_mem, fun _ x => ⟨origin.toFun x, originNormal s x⟩,
    fun _ => continuous_of_discreteTopology, fun _ _ => rfl,
    fun x _ => ⟨originBasis s hs x, originBasis_apply s hs x, rfl⟩⟩

/-- The two directions of the line coorient the origin differently. -/
theorem originCoorientation_one_ne_neg_one :
    originCoorientation 1 one_ne_zero ≠ originCoorientation (-1) (by norm_num) := by
  intro h
  have h0 : (originBasis 1 one_ne_zero 0).orientation =
      (originBasis (-1) (by norm_num) 0).orientation :=
    congrFun (congrArg InteriorEmbedding.Coorientation.orientation h) (0 : point.M)
  rw [Basis.orientation_eq_iff_det_pos] at h0
  have hneg : (originBasis (-1) (by norm_num) 0 : Fin origin.codim → origin.normalSpace 0) =
      fun k => (-1 : ℝ) • originBasis 1 one_ne_zero 0 k := by
    funext k
    rw [originBasis_apply, originBasis_apply, ← Submodule.Quotient.mk_smul]
    congr 1
    change (-1 : ℝ) = (-1 : ℝ) • (1 : ℝ)
    simp
  rw [hneg, AlternatingMap.map_smul_univ, Basis.det_self, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, codim_origin] at h0
  norm_num at h0

/-- Reversing the only vector of a frame of a line reverses its orientation. -/
theorem orientation_eq_neg_of_apply_eq_neg {ι N : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup N] [Module ℝ N] (hι : Fintype.card ι = 1) (b b' : Basis ι ℝ N)
    (h : ∀ i, b' i = -b i) : b'.orientation = -b.orientation := by
  have hb : b' = b.unitsSMul fun _ => -1 := Basis.eq_of_apply_eq fun i => by
    rw [h i, Basis.unitsSMul_apply, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
  rw [hb, Basis.orientation_unitsSMul, Finset.prod_const, Finset.card_univ, hι, pow_one, inv_neg,
    inv_one, Module.Ray.neg_units_smul, one_smul]

/-- The reflection `x ↦ -x` of the real line, on an open subset. -/
def negLine (U : Opens line.M) : line.ofOpens U ⟶ line :=
  ⟨fun q => -q.1, contDiff_neg.contMDiff.comp
    (contMDiff_subtype_val (I := line.I) : ContMDiff line.I line.I ∞ (Subtype.val : U → ℝ))⟩

/-- The derivative of the reflection of the line is `-1`. -/
theorem mfderiv_negLine (U : Opens line.M) (q : U) (v : ℝ) :
    (mfderiv line.I line.I (negLine U).1 q : ℝ →L[ℝ] ℝ) v = -v := by
  have hc := mfderiv_comp (I := line.I) (I' := line.I) (I'' := line.I) q
    (g := fun y : ℝ => -y) (f := (Subtype.val : U → ℝ))
    ((contDiff_neg.contMDiff (n := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_subtype_val (I := line.I) (U := U) (n := 1) q).mdifferentiableAt one_ne_zero)
  rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at hc
  have hf : fderiv ℝ (fun y : ℝ => -y) (q : ℝ) = -ContinuousLinearMap.id ℝ ℝ :=
    (hasFDerivAt_id (q : ℝ)).neg.fderiv
  rw [hf] at hc
  exact DFunLike.congr_fun hc v

/-- The reflection of the line carries the coorientation of the origin by `1` to the one by
`-1`. -/
theorem carriesCoorientation_negLine :
    origin.CarriesCoorientation origin origin.interiorNbhd (negLine origin.interiorNbhd.1)
      (originCoorientation 1 one_ne_zero) (originCoorientation (-1) (by norm_num)) := by
  intro x b b' hb
  have hcard : Fintype.card (Fin origin.codim) = 1 := by rw [Fintype.card_fin, codim_origin]
  have h1 : b'.orientation = -b.orientation :=
    orientation_eq_neg_of_apply_eq_neg hcard b b' fun i => by
      obtain ⟨v, hv, hv'⟩ := hb i i rfl
      rw [hv, hv', ← Submodule.Quotient.mk_neg]
      exact congrArg Submodule.Quotient.mk (mfderiv_negLine _ _ v)
  have h2 : (originBasis (-1) (by norm_num) x).orientation =
      -(originBasis 1 one_ne_zero x).orientation :=
    orientation_eq_neg_of_apply_eq_neg hcard _ _ fun i => by
      rw [originBasis_apply, originBasis_apply, ← Submodule.Quotient.mk_neg]
      rfl
  change b.orientation = (originBasis 1 one_ne_zero x).orientation ↔
    b'.orientation = (originBasis (-1) (by norm_num) x).orientation
  rw [h1, h2]
  exact (neg_inj (a := b.orientation) (b := (originBasis 1 one_ne_zero x).orientation)).symm

end HalationModels

end
