import Canon.AlgebraicTopology.Bordism.FramedSpace
import Canon.AlgebraicTopology.Bordism.FramedSpace.Sanity
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

open Bundle Manifold Set
open scoped ContDiff

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Bordism.FramedSpace

local notation "𝔼" k:max =>
  EuclideanSpace ℝ (Fin k)

instance : Fact ((0:ℝ) < 1) where
  out := one_pos

lemma fderivWithin_Icc_affine (r : Icc (0:ℝ) 1) (b m : ℝ) (g : ℝ → 𝔼 1)
    (hg : EqOn g (fun y => (b + m * y) • EuclideanSpace.single 0 1) (Icc 0 1)) :
    WithLp.ofLp (fderivWithin ℝ g (Icc 0 1) r 1) 0 = m := by
  have hline : HasFDerivWithinAt
      (fun y : ℝ => (b + m * y) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      ((m • (1 : ℝ →L[ℝ] ℝ)).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (Icc 0 1) r := by
    have hscale := (hasFDerivAt_id (𝕜 := ℝ) (r : ℝ)).const_smul m
    exact ((hscale.const_add b).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasFDerivWithinAt
  have hg' := hline.congr hg (hg r.2)
  rw [hg'.fderivWithin ((uniqueDiffOn_Icc zero_lt_one) r r.2)]
  simp only [PiLp.smul_apply, PiLp.single_eq_same, smul_apply, one_apply_eq_self,
    ContinuousLinearMap.smulRight_apply, Fin.isValue, smul_eq_mul, mul_one]

lemma one_Icc_coord (r : Icc (0:ℝ) 1) :
    WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) r) 0 = if (r : ℝ) < 1 then 1 else -1 := by
  change WithLp.ofLp (oneTangentSpaceIcc r) 0 = _
  have hdiff := (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1) r.1
    r.2).mdifferentiableWithinAt one_ne_zero
  rw [oneTangentSpaceIcc_def, hdiff.mfderivWithin]
  simp only [projIcc_val, mfld_simps]
  by_cases hr : (r : ℝ) < 1
  · rw [if_pos hr, Icc_chartedSpaceChartAt_of_le_top hr]
    refine fderivWithin_Icc_affine r 0 1 _ fun y hy => ?_
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [projIcc_of_mem _ hy, IccLeftChart_apply, modelWithCornersEuclideanHalfSpace,
      ModelWithCorners.mk_coe, Function.comp_apply, chartAt_self_eq, id_eq,
      OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, Fin.isValue,
      PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, sub_zero, zero_add, one_mul, mul_one]
  · rw [if_neg hr, Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hr)]
    refine fderivWithin_Icc_affine r 1 (-1) _ fun y hy => ?_
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [projIcc_of_mem _ hy, IccRightChart_apply, modelWithCornersEuclideanHalfSpace,
      ModelWithCorners.mk_coe, Function.comp_apply, chartAt_self_eq, id_eq,
      OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, Fin.isValue,
      PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, sub_eq_add_neg, neg_mul, one_mul,
      mul_one]

/-- The coordinate, in the preferred chart at `r ∈ [0, 1]`, of the unit tangent vector `1` that
Mathlib puts on the interval; it is a sign. -/
def sgnIcc (r : Icc (0:ℝ) 1) : ℝ :=
  WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) r) 0

lemma sgnIcc_sq (r : Icc (0:ℝ) 1) : sgnIcc r * sgnIcc r = 1 := by
  by_cases hr : (r : ℝ) < 1
  · rw [sgnIcc, one_Icc_coord, if_pos hr, one_mul]
  · rw [sgnIcc, one_Icc_coord, if_neg hr, neg_mul_neg, one_mul]

lemma sgnIcc_bot : sgnIcc (⊥ : Icc (0:ℝ) 1) = 1 :=
  (one_Icc_coord ⊥).trans (if_pos (show ((⊥ : Icc (0:ℝ) 1) : ℝ) < 1 from zero_lt_one))

lemma sgnIcc_top : sgnIcc (⊤ : Icc (0:ℝ) 1) = -1 :=
  (one_Icc_coord ⊤).trans (if_neg (show ¬((⊤ : Icc (0:ℝ) 1) : ℝ) < 1 from lt_irrefl 1))

lemma one_Icc_eq (r : Icc (0:ℝ) 1) :
    (1 : TangentSpace (𝓡∂ 1) r) = sgnIcc r • EuclideanSpace.single 0 1 := by
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  change sgnIcc r = sgnIcc r * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  rw [PiLp.single_eq_same, mul_one]

lemma eq_smul_one_Icc (r : Icc (0:ℝ) 1) (u : 𝔼 1) :
    u = (sgnIcc r * WithLp.ofLp u 0) • (1 : TangentSpace (𝓡∂ 1) r) := by
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  change WithLp.ofLp u 0 = (sgnIcc r * WithLp.ofLp u 0) * sgnIcc r
  rw [mul_right_comm, sgnIcc_sq, one_mul]

/-- The value on `u ∈ T_r` of the differential of the inclusion `[0, 1] → ℝ`. -/
def dval (r : Icc (0:ℝ) 1) (u : 𝔼 1) : ℝ :=
  mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0:ℝ) 1 → ℝ) r u

lemma dval_eq (r : Icc (0:ℝ) 1) (u : 𝔼 1) : dval r u = sgnIcc r * WithLp.ofLp u 0 := by
  unfold dval
  conv_lhs =>
    rw [eq_smul_one_Icc r u, map_smul, mfderiv_subtypeVal_Icc_one]
  exact mul_one _

lemma sgnIcc_smul_eq (r : Icc (0:ℝ) 1) (u : 𝔼 1) :
    sgnIcc r • u = dval r u • EuclideanSpace.single (0 : Fin 1) 1 := by
  refine PiLp.ext fun i => ?_
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [dval_eq, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]

lemma tangentMapWithin_projIcc_eq (r : Icc (0:ℝ) 1) (u : 𝔼 1) :
    tangentMapWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one)
      (Icc 0 1) ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm
        ((r : ℝ), WithLp.ofLp u 0)) =
      (⟨r, sgnIcc r • u⟩ : TangentBundle (𝓡∂ 1) (Icc (0:ℝ) 1)) := by
  have hu : (WithLp.ofLp u 0 : TangentSpace 𝓘(ℝ) (r : ℝ)) =
      WithLp.ofLp u 0 • (1 : TangentSpace 𝓘(ℝ) (r : ℝ)) := (mul_one _).symm
  refine Bundle.TotalSpace.ext (projIcc_val zero_le_one r) (heq_of_eq ?_)
  change mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1) (r : ℝ)
    (WithLp.ofLp u 0 : TangentSpace 𝓘(ℝ) (r : ℝ)) = _
  rw [hu, map_smul]
  erw [mfderivWithin_projIcc_one r.2, one_Icc_eq, projIcc_val]
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  change WithLp.ofLp u 0 * (sgnIcc r * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) =
    sgnIcc r * WithLp.ofLp u 0
  rw [PiLp.single_eq_same, mul_one, mul_comm]

/-- The product `ℝ⁰ × [0, 1]`, that is, the cylinder over a point. -/
abbrev Cyl : Type :=
  𝔼 0 × Icc (0:ℝ) 1

/-- The model fibre of `T(pt × [0,1]) ⊕ ε⁰`, namely `(ℝ⁰ × ℝ¹) × ℝ⁰`. -/
abbrev Fib : Type :=
  (𝔼 0 × 𝔼 1) × (Fin 0 → ℝ)

/-- The bundle `T(pt × [0,1]) ⊕ ε⁰`, as a total space. -/
abbrev Tot : Type :=
  Bundle.TotalSpace Fib ((TangentSpace ((𝓡 0).prod (𝓡∂ 1)) : Cyl → Type _) ×ᵇ
    Trivial Cyl (Fin 0 → ℝ))

/-- The product framing in chart coordinates: it sends `⟨z, ((u, v), w)⟩` to
`(z, ((u, sgn r • v), w))`, where `r` is the interval coordinate of `z`. -/
def cylFwd (z : Tot) : Cyl × Fib :=
  (z.proj, ((z.2.1.1, sgnIcc z.proj.2 • (show 𝔼 1 from z.2.1.2)), z.2.2))

/-- The map back from `Cyl × Fib`, inverse to `cylFwd`; it multiplies by the same sign. -/
def cylBwd (y : Cyl × Fib) : Tot :=
  ⟨y.1, ((y.2.1.1, sgnIcc y.1.2 • y.2.1.2), y.2.2)⟩

lemma continuous_cylFwd :
    Continuous cylFwd := by
  -- the differential of the inclusion `[0, 1] → ℝ` is continuous on the tangent bundle
  have hdval : Continuous fun a : TangentBundle (𝓡∂ 1) (Icc (0:ℝ) 1) => dval a.1 a.2 :=
    continuous_snd.comp <|
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp <|
        contMDiff_subtypeVal_Icc.continuous_tangentMap
          (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  have hsplit : Continuous (equivTangentBundleProd (𝓡 0) (𝔼 0)
      (𝓡∂ 1) (Icc (0:ℝ) 1)) := (contMDiff_equivTangentBundleProd (n := 0)).continuous
  have hdiag := (FiberBundle.Prod.isInducing_diag
    (𝔼 0 × 𝔼 1) (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) : Cyl → Type _)
    (Fin 0 → ℝ) (Trivial Cyl (Fin 0 → ℝ))).continuous
  have htan : Continuous fun z : Tot =>
      (⟨z.1, z.2.1⟩ : TangentBundle ((𝓡 0).prod (𝓡∂ 1)) Cyl) := continuous_fst.comp hdiag
  have hbase : Continuous fun z : Tot => z.proj :=
    (FiberBundle.continuous_proj
      (𝔼 0 × 𝔼 1) (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) : Cyl → Type _)).comp htan
  -- the two zero-dimensional components are constant
  have hpt : Continuous fun z : Tot => (show 𝔼 0 from z.2.1.1) :=
    continuous_of_const fun _ _ => Subsingleton.elim _ _
  have htriv : Continuous fun z : Tot => z.2.2 :=
    (continuous_const (y := (0 : Fin 0 → ℝ))).congr
      (fun _ => Subsingleton.elim _ _)
  have hline : Continuous fun z : Tot => sgnIcc z.proj.2 • (show 𝔼 1 from z.2.1.2) :=
    ((hdval.comp (continuous_snd.comp (hsplit.comp htan))).smul continuous_const).congr fun z =>
      (sgnIcc_smul_eq z.proj.2 z.2.1.2).symm
  exact hbase.prodMk ((hpt.prodMk hline).prodMk htriv)

lemma continuous_cylBwd :
    Continuous cylBwd := by
  have hjoin : Continuous (equivTangentBundleProd (𝓡 0) (𝔼 0)
      (𝓡∂ 1) (Icc (0:ℝ) 1)).symm := (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
  have hpt : Continuous fun y : Cyl × Fib =>
      (tangentBundleModelSpaceHomeomorph (𝓡 0)).symm (y.1.1, y.2.1.1) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 0)).symm.continuous.comp <|
      (continuous_fst.comp continuous_fst).prodMk <|
        continuous_fst.comp <| continuous_fst.comp continuous_snd
  -- the interval component is the tangent map of the projection `ℝ → [0, 1]`
  have hproj :=
    (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1)).continuousOn_tangentMapWithin le_rfl
      (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  have hreal : Continuous fun y : Cyl × Fib =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm ((y.1.2 : ℝ), WithLp.ofLp y.2.1.2 0) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp <|
      (continuous_subtype_val.comp <| continuous_snd.comp continuous_fst).prodMk <|
        (PiLp.continuous_apply 2 _ 0).comp <|
          continuous_snd.comp <| continuous_fst.comp continuous_snd
  have hline : Continuous fun y : Cyl × Fib =>
      (⟨y.1.2, sgnIcc y.1.2 • y.2.1.2⟩ : TangentBundle (𝓡∂ 1) (Icc (0:ℝ) 1)) :=
    (hproj.comp_continuous hreal fun y => y.1.2.2).congr fun y => tangentMapWithin_projIcc_eq _ _
  refine (FiberBundle.Prod.isInducing_diag
    (𝔼 0 × 𝔼 1) (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) : Cyl → Type _)
    (Fin 0 → ℝ) (Trivial Cyl (Fin 0 → ℝ))).continuous_iff.2 (Continuous.prodMk ?_ ?_)
  · exact (hjoin.comp (hpt.prodMk hline)).congr fun y => rfl
  · exact (Trivial.homeomorphProd _ _).symm.continuous.comp <|
      continuous_fst.prodMk <| continuous_snd.comp continuous_snd

lemma cylBwd_cylFwd (z : Tot) : cylBwd (cylFwd z) = z := by
  have htwice (r : Icc (0:ℝ) 1) (u : 𝔼 1) : sgnIcc r • sgnIcc r • u = u := by
    rw [← mul_smul, sgnIcc_sq, one_smul]
  refine Bundle.TotalSpace.ext rfl <| heq_of_eq <| Prod.ext (Prod.ext rfl ?_) rfl
  exact htwice z.proj.2 (show 𝔼 1 from z.2.1.2)

lemma cylFwd_cylBwd (y : Cyl × Fib) : cylFwd (cylBwd y) = y := by
  have htwice (r : Icc (0:ℝ) 1) (u : 𝔼 1) : sgnIcc r • sgnIcc r • u = u :=
    calc
      sgnIcc r • sgnIcc r • u = (sgnIcc r * sgnIcc r) • u := smul_smul _ _ _
      _ = u := by rw [sgnIcc_sq, one_smul]
  refine Prod.ext rfl <| Prod.ext (Prod.ext rfl ?_) rfl
  exact htwice y.1.2 y.2.1.2

/-- `cylFwd` and `cylBwd` assembled into a global trivialization of `T(pt × [0,1]) ⊕ ε⁰`, given by
`⟨z, ((u, v), w)⟩ ↦ (z, ((u, sgn r • v), w))`. -/
def cylHomeomorph : Tot ≃ₜ Cyl × Fib :=
  { toFun := cylFwd, invFun := cylBwd
    left_inv := cylBwd_cylFwd, right_inv := cylFwd_cylBwd
    continuous_toFun := continuous_cylFwd, continuous_invFun := continuous_cylBwd }

/-- The level `0` product framing `T(pt × [0,1]) ⊕ ε⁰ ≅ ε¹`, under which `d/dt` corresponds
to `e₀`. -/
def cylFraming :
    Bundle.Framing ℝ Fib ((TangentSpace ((𝓡 0).prod (𝓡∂ 1)) : Cyl → Type _) ×ᵇ
      Trivial Cyl (Fin 0 → ℝ)) :=
  Bundle.Framing.ofHomeomorph cylHomeomorph (fun _ => rfl) fun b =>
    { map_add := fun v w => Prod.ext (Prod.ext rfl (smul_add (sgnIcc b.2) v.1.2 w.1.2)) rfl
      map_smul := fun k v => Prod.ext (Prod.ext rfl (smul_comm (sgnIcc b.2) k v.1.2)) rfl }

instance : DiscreteTopology (𝔼 0) :=
  Subsingleton.discreteTopology

/-- The underlying manifold of the framed point, which is `ℝ⁰`. -/
abbrev Pt : Type :=
  (StablyFramedSingularManifold.framedPoint).M

instance : Subsingleton Pt :=
  inferInstanceAs (Subsingleton (𝔼 0))

instance : DiscreteTopology (Pt ⊕ Pt) :=
  inferInstanceAs (DiscreteTopology (𝔼 0 ⊕ 𝔼 0))

lemma apply_pt_eq_zero (A : 𝔼 0 →L[ℝ] 𝔼 0 × 𝔼 1) (u : 𝔼 0) : A u = 0 := by
  obtain rfl : u = 0 := Subsingleton.elim u 0
  exact map_zero A

lemma extChartAt_bot :
    extChartAt ((𝓡 0).prod (𝓡∂ 1))
      ((0 : 𝔼 0), (⊥ : Icc (0 : ℝ) 1)) (0, ⊥) = 0 := by
  rw [extChartAt_prod]
  refine Prod.ext ?_ ?_
  · exact Subsingleton.elim _ _
  · ext i
    simp [modelWithCornersEuclideanHalfSpace, IccLeftChart, extChartAt]

lemma extChartAt_top :
    extChartAt ((𝓡 0).prod (𝓡∂ 1))
      ((0 : 𝔼 0), (⊤ : Icc (0 : ℝ) 1)) (0, ⊤) = 0 := by
  rw [extChartAt_prod]
  refine Prod.ext ?_ ?_
  · exact Subsingleton.elim _ _
  · ext i
    simp [modelWithCornersEuclideanHalfSpace, IccRightChart, extChartAt]

/-- Let `q` be a point of `ℝ⁰ × [0,1]` sent to `0` by its own chart. Then the constant map with
value `q` on any `0`-manifold is an immersion. -/
lemma isImmersionAt_const {M : Type} [TopologicalSpace M]
    [ChartedSpace (𝔼 0) M] [IsManifold (𝓡 0) ∞ M] (q : Cyl)
    (hq : extChartAt ((𝓡 0).prod (𝓡∂ 1)) q q = 0) (z : M) :
    IsImmersionAtOfComplement (𝔼 1) (𝓡 0) ((𝓡 0).prod (𝓡∂ 1)) ∞ (fun _ : M ↦ q) z := by
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    continuousAt_const (ContinuousLinearEquiv.refl ℝ _)
    (chartAt _ z) (chartAt _ q) (mem_chart_source _ z) (mem_chart_source _ q)
    (IsManifold.chart_mem_maximalAtlas z) (IsManifold.chart_mem_maximalAtlas q) ?_
  intro v _
  have hv : v = 0 := Subsingleton.elim _ _
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_refl', id_eq, hv]
  exact hq.trans (by ext <;> simp)

/-- The inclusion `pt ⊔ pt → pt × [0,1]` of the two ends: the first point goes to `(pt, 0)` and the
second to `(pt, 1)`. -/
def endIncl : Pt ⊕ Pt → Cyl :=
  Sum.elim (fun _ ↦ (0, ⊥)) (fun _ ↦ (0, ⊤))

lemma bot_ne_top_Icc : (⊥ : Icc (0:ℝ) 1) ≠ ⊤ := by
  intro heq
  have hval := congrArg Subtype.val heq
  exact (zero_ne_one : (0:ℝ) ≠ 1) hval

lemma endIncl_injective :
    Function.Injective endIncl := by
  rintro (x | x) (y | y) hxy
  · exact congrArg Sum.inl (Subsingleton.elim x y)
  · exact absurd (congrArg Prod.snd hxy) bot_ne_top_Icc
  · exact absurd (congrArg Prod.snd hxy).symm bot_ne_top_Icc
  · exact congrArg Sum.inr (Subsingleton.elim x y)

/-- The interval cylinder `pt × [0,1]`, regarded as an unoriented bordism over `PUnit` whose two
ends are both the point. -/
def cylBordism :
    SingularManifold.Bordism
      StablyFramedSingularManifold.framedPoint.toSingularManifold
      StablyFramedSingularManifold.framedPoint.toSingularManifold where
  W := Cyl
  F := fun _ ↦ PUnit.unit
  continuous_F := continuous_const
  incl := endIncl
  isSmoothEmbedding_incl := by
    -- each end point is the origin of its own chart
    have hzero : ∀ e : Pt ⊕ Pt,
        extChartAt ((𝓡 0).prod (𝓡∂ 1)) (endIncl e) (endIncl e) = 0 := by
      rintro (a | a)
      · exact extChartAt_bot
      · exact extChartAt_top
    have hemb := (continuous_of_discreteTopology.isClosedEmbedding endIncl_injective).isEmbedding
    refine ⟨IsImmersionOfComplement.isImmersion (F := 𝔼 1) ?_, hemb⟩
    intro e
    -- near `e` the inclusion is constant, since its source is discrete
    refine (isImmersionAt_const (endIncl e) (hzero e) e).congr_of_eventuallyEq ?_
    rw [nhds_discrete]
    exact Filter.eventually_pure.2 rfl
  range_incl := by
    rw [boundary_product]
    ext ⟨a, s⟩
    simp only [Set.prod, mem_ofPred_eq, mem_univ, true_and, mem_range,
      mem_singleton_iff, mem_insert_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨e | e, he⟩
      · exact Or.inl (congrArg Prod.snd he).symm
      · exact Or.inr (congrArg Prod.snd he).symm
    · rintro (hs | hs)
      · exact ⟨Sum.inl (show Pt from (0 : 𝔼 0)), Prod.ext (Subsingleton.elim _ _) hs.symm⟩
      · exact ⟨Sum.inr (show Pt from (0 : 𝔼 0)), Prod.ext (Subsingleton.elim _ _) hs.symm⟩
  F_comp_incl := funext fun _ ↦ rfl

/-- The framed point `(ℝ⁰, level-0 framing)` is stably framed bordant to itself over `PUnit`: the
bordism is the cylinder `pt × [0, 1]` carrying the product framing, which sends `d/dt` to `e₀`
(Davis–Kirk, Definition 8.16; the cylinder `V × [0, 1]` with the product framing).
Catalogue: ht-def-framed-bordism-over-a-space. -/
def cylinderBordism :
    StablyFramedSingularManifold.Bordism StablyFramedSingularManifold.framedPoint
      StablyFramedSingularManifold.framedPoint where
  toBordism := cylBordism
  framing :=
    Quot.mk _ <| ⟨0, Quotient.mk _ cylFraming⟩
  restrict_inl := by
    refine ⟨0, cylFraming, StablyFramedSingularManifold.pointFraming, rfl, rfl, ?_⟩
    intro x u r z
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    refine Prod.ext (Subsingleton.elim _ _) ?_
    -- at the bottom end the inward normal is `d/dt`, read with sign `1`
    let D : 𝔼 0 →L[ℝ] 𝔼 0 × 𝔼 1 :=
      mfderiv (𝓡 0) ((𝓡 0).prod (𝓡∂ 1)) (endIncl ∘ Sum.inl) x
    change sgnIcc ⊥ • (D (show 𝔼 0 from u) +
        ((0 : 𝔼 0), r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).2 =
      r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    rw [sgnIcc_bot, apply_pt_eq_zero, zero_add, one_smul]
  restrict_inr := by
    refine ⟨0, cylFraming, StablyFramedSingularManifold.pointFraming, rfl, rfl, ?_⟩
    intro x u r z
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    refine Prod.ext (Subsingleton.elim _ _) ?_
    -- at the top end the two signs `-1` cancel
    let D : 𝔼 0 →L[ℝ] 𝔼 0 × 𝔼 1 :=
      mfderiv (𝓡 0) ((𝓡 0).prod (𝓡∂ 1)) (endIncl ∘ Sum.inr) x
    change sgnIcc ⊤ • (D (show 𝔼 0 from u) +
        ((0 : 𝔼 0), (-r) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).2 =
      r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    rw [sgnIcc_top, apply_pt_eq_zero, zero_add, smul_smul]
    change ((-1) * (-r)) • _ = _
    rw [neg_mul_neg, one_mul]

end HT.Witnesses.AlgebraicTopology.Bordism.FramedSpace
