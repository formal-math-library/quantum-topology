import Canon.Geometry.Manifold.Corners
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

open Set

noncomputable section

namespace CornerSanity

/-- The point `(1, …, 1)` of `ℝ^m_+`, all of whose coordinates are nonzero. -/
def onesPt (m : ℕ) : EuclideanQuadrant m :=
  ⟨WithLp.toLp 2 fun _ => 1, fun _ => zero_le_one⟩

/-- The identity chart of `ℝ^m_+` has index `m` at the origin (every coordinate is zero). -/
theorem cornerIndex_refl_zero (m : ℕ) :
    (OpenPartialHomeomorph.refl (EuclideanQuadrant m)).cornerIndex 0 = m := by
  show (Finset.univ.filter fun i : Fin m => (0 : EuclideanSpace ℝ (Fin m)) i = 0).card = m
  simp only [PiLp.zero_apply, Finset.filter_true, Finset.card_univ, Fintype.card_fin]

/-- The identity chart of `ℝ^m_+` has index `0` at `(1, …, 1)` (an interior point). -/
theorem cornerIndex_refl_onesPt (m : ℕ) :
    (OpenPartialHomeomorph.refl (EuclideanQuadrant m)).cornerIndex (onesPt m) = 0 := by
  show (Finset.univ.filter fun i : Fin m => (1 : ℝ) = 0).card = 0
  simp only [one_ne_zero, Finset.filter_false, Finset.card_empty]

/-- There is no chart of `ℝ^m_+` (`m ≥ 1`) defined everywhere and given by the translation
`x ↦ x + (1, …, 1)`: its image `[1, ∞)^m` is not open in `ℝ^m_+`. -/
theorem not_exists_chart_translate (m : ℕ) [NeZero m] :
    ¬ ∃ e : OpenPartialHomeomorph (EuclideanQuadrant m) (EuclideanQuadrant m),
      e.source = univ ∧ ∀ x, (e x).1 = x.1 + (onesPt m).1 := by
  rintro ⟨e, hs, he⟩
  let f : ℝ → EuclideanQuadrant m := fun t =>
    ⟨(max t 0) • (onesPt m).1, fun i => by
      simp only [onesPt, PiLp.smul_apply, smul_eq_mul, mul_one]
      exact le_max_right _ _⟩
  have hf : Continuous f :=
    (((continuous_id.max continuous_const).smul continuous_const)).subtype_mk _
  have h1 : f 1 ∈ e.target := by
    have hf1 : f 1 = e 0 := by
      apply EuclideanQuadrant.ext
      rw [he]
      show (max 1 0 : ℝ) • (onesPt m).1 = 0 + (onesPt m).1
      simp only [zero_le_one, sup_of_le_left, one_smul, zero_add]
    rw [hf1]
    exact e.map_source (hs ▸ mem_univ _)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (e.open_target.preimage hf) 1 h1
  set t : ℝ := 1 - min ε 1 / 2 with ht_def
  have hmin : 0 < min ε 1 := lt_min hε one_pos
  have hmin1 : min ε 1 ≤ 1 := min_le_right _ _
  have hminε : min ε 1 ≤ ε := min_le_left _ _
  have ht : f t ∈ e.target := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, ht_def, abs_lt]
    constructor <;> linarith
  have hx := e.right_inv ht
  have hi := congrArg (fun y : EuclideanQuadrant m => y.1 (0 : Fin m)) hx
  simp only [he] at hi
  have hpos := (e.symm (f t)).2 (0 : Fin m)
  have htpos : 0 ≤ t := by rw [ht_def]; linarith
  have hft : (f t).1 (0 : Fin m) = t := by
    show (max t 0 • (onesPt m).1) (0 : Fin m) = t
    simp only [max_eq_left htpos, onesPt, PiLp.smul_apply, smul_eq_mul, mul_one]
  simp only [PiLp.add_apply, onesPt, hft] at hi
  have : t < 1 := by rw [ht_def]; linarith
  linarith

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- Every chart is compatible with itself; in particular the identity chart of `ℝ^m_+`, whose
transition map is defined on the non-open subset `ℝ^m_+` of `ℝ^m`, is self-compatible. -/
theorem cornerCompatible_self (e : OpenPartialHomeomorph X (EuclideanQuadrant m)) :
    e.CornerCompatible e := by
  have key : EuclideanQuadrant.SmoothOnSubset (e.symm.trans e).source (e.symm.trans e) := by
    refine ⟨univ, id, isOpen_univ, subset_univ _, contDiffOn_id, fun y hy => ?_⟩
    rw [OpenPartialHomeomorph.trans_source] at hy
    show y.1 = (e (e.symm y)).1
    rw [e.right_inv hy.1]
  exact ⟨key, key⟩

/-- The atlas of `ℝ^m_+` consisting of the identity chart alone. -/
def reflAtlas (m : ℕ) : CornerAtlas (EuclideanQuadrant m) m where
  charts := {OpenPartialHomeomorph.refl _}
  compatible := by
    rintro φ rfl φ' rfl
    exact cornerCompatible_self _
  exists_mem_source x := ⟨_, rfl, by simp only [OpenPartialHomeomorph.refl_partialEquiv,
      PartialEquiv.refl_source, mem_univ]⟩

/-- With respect to the identity atlas of `ℝ^m_+`, the origin has index `m` and `(1, …, 1)` has
index `0`. -/
theorem index_reflAtlas (m : ℕ) :
    (reflAtlas m).index 0 = m ∧ (reflAtlas m).index (onesPt m) = 0 := by
  have hc : ∀ x, (reflAtlas m).chartAt x = OpenPartialHomeomorph.refl _ := fun x =>
    Set.mem_singleton_iff.1 ((reflAtlas m).exists_mem_source x).choose_spec.1
  refine ⟨?_, ?_⟩
  · rw [CornerAtlas.index, hc]; exact cornerIndex_refl_zero m
  · rw [CornerAtlas.index, hc]; exact cornerIndex_refl_onesPt m

/-- A space has an atlas with no charts if and only if it is empty. -/
theorem exists_atlas_charts_empty_iff : (∃ A : CornerAtlas X m, A.charts = ∅) ↔ IsEmpty X := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun x => ?_⟩
    obtain ⟨φ, hφ, -⟩ := A.exists_mem_source x
    rw [hA] at hφ
    exact hφ
  · intro h
    exact ⟨⟨∅, by simp, fun x => isEmptyElim x⟩, rfl⟩

/-- Compatibility is what enlarging an atlas needs: a chart that is compatible with every chart
of an atlas can be added to it.  The hypothesis names the charts of the atlas first and the new
chart second; the other order follows, since compatibility asks for the smoothness of the
transition maps in both directions. -/
theorem exists_atlas_insert (A : CornerAtlas X m)
    (e : OpenPartialHomeomorph X (EuclideanQuadrant m))
    (he : ∀ φ ∈ A.charts, φ.CornerCompatible e) :
    ∃ B : CornerAtlas X m, B.charts = insert e A.charts := by
  refine ⟨⟨insert e A.charts, ?_, fun x => ?_⟩, rfl⟩
  · rintro φ (rfl | hφ) φ' (rfl | hφ')
    · exact cornerCompatible_self _
    · exact ⟨(he φ' hφ').2, (he φ' hφ').1⟩
    · exact he φ hφ
    · exact A.compatible φ hφ φ' hφ'
  · obtain ⟨φ, hφ, hx⟩ := A.exists_mem_source x
    exact ⟨φ, mem_insert_of_mem _ hφ, hx⟩

/-- The homeomorphism `x ↦ x³` (coordinatewise) of `ℝ^m_+`, with inverse `x ↦ x^(1/3)`. -/
def cubeHomeomorph (m : ℕ) : EuclideanQuadrant m ≃ₜ EuclideanQuadrant m where
  toFun x := ⟨WithLp.toLp 2 fun i => x.1 i ^ 3, fun i => pow_nonneg (x.2 i) 3⟩
  invFun x := ⟨WithLp.toLp 2 fun i => x.1 i ^ ((3 : ℕ)⁻¹ : ℝ),
    fun i => Real.rpow_nonneg (x.2 i) _⟩
  left_inv x := EuclideanQuadrant.ext _ _ <| by
    ext i
    exact Real.pow_rpow_inv_natCast (x.2 i) (by norm_num)
  right_inv x := EuclideanQuadrant.ext _ _ <| by
    ext i
    exact Real.rpow_inv_natCast_pow (x.2 i) (by norm_num)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).pow 3
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).rpow_const
      fun _ => Or.inr (by positivity)

/-- The chart `x ↦ x³` of `ℝ^1_+` is not compatible with the identity chart: the inverse
transition `x ↦ x^(1/3)` has no `C^∞` extension to a neighbourhood of `0` in `ℝ`. So
`OpenPartialHomeomorph.CornerCompatible` (and `EuclideanQuadrant.SmoothOnSubset`) is not
trivial. -/
theorem exists_not_cornerCompatible_refl_cube :
    ∃ e : OpenPartialHomeomorph (EuclideanQuadrant 1) (EuclideanQuadrant 1),
      (∀ x, (e x).1 0 = (x.1 0) ^ 3) ∧
        ¬ (OpenPartialHomeomorph.refl _).CornerCompatible e := by
  refine ⟨(cubeHomeomorph 1).toOpenPartialHomeomorph, fun x => rfl, ?_⟩
  rintro ⟨-, W, g, hW, hsub, hg, hgf⟩
  set w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => 1
  set φ : ℝ → ℝ := fun s => EuclideanSpace.proj (0 : Fin 1) (g (s • w))
  have h0W : (0 : EuclideanSpace ℝ (Fin 1)) ∈ W :=
    hsub ⟨(0 : EuclideanQuadrant 1), by simp only [OpenPartialHomeomorph.trans_refl,
        OpenPartialHomeomorph.symm_toPartialEquiv, PartialEquiv.symm_source,
        Homeomorph.toOpenPartialHomeomorph_target, mem_univ], rfl⟩
  have hφd : DifferentiableAt ℝ φ ((0 : ℝ) ^ 3) := by
    have hgd : DifferentiableAt ℝ g ((0 ^ 3 : ℝ) • w) := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul]
      exact (hg.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp only [ne_eq,
          WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
    have hL : DifferentiableAt ℝ (fun s : ℝ => s • w) ((0 : ℝ) ^ 3) :=
      differentiableAt_id.smul_const w
    exact (EuclideanSpace.proj (0 : Fin 1)).differentiableAt.comp _
      (hgd.comp ((0 : ℝ) ^ 3) hL)
  have h1 : HasDerivWithinAt (φ ∘ fun t : ℝ => t ^ 3)
      (deriv φ ((0 : ℝ) ^ 3) * ((3 : ℕ) * (0 : ℝ) ^ (3 - 1))) (Ici 0) 0 :=
    (HasDerivAt.comp (h := fun t : ℝ => t ^ 3) 0 hφd.hasDerivAt
      (hasDerivAt_pow 3 (0 : ℝ))).hasDerivWithinAt
  have heq : EqOn (φ ∘ fun t : ℝ => t ^ 3) id (Ici 0) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    let y : EuclideanQuadrant 1 := ⟨(t ^ 3) • w, fun i => by
      simp only [w, PiLp.smul_apply, smul_eq_mul, mul_one]
      positivity⟩
    have hy := hgf y (by simp only [OpenPartialHomeomorph.trans_refl,
        OpenPartialHomeomorph.symm_toPartialEquiv, PartialEquiv.symm_source,
        Homeomorph.toOpenPartialHomeomorph_target, mem_univ])
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hy
    simp only [Function.comp_apply, φ, id]
    refine hi.trans ?_
    show (y.1 0 ^ ((3 : ℕ)⁻¹ : ℝ)) = t
    simp only [y, w, PiLp.smul_apply, smul_eq_mul, mul_one]
    exact Real.pow_rpow_inv_natCast ht0 (by norm_num)
  have h2 : HasDerivWithinAt (φ ∘ fun t : ℝ => t ^ 3) 1 (Ici 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr heq (heq (mem_Ici.2 le_rfl))
  have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h2
  norm_num at this

/-- Any map agreeing on `S` with the scaling `y ↦ c • y` is smooth on `S` in the sense of
`EuclideanQuadrant.SmoothOnSubset` (the scaling extends to all of `ℝ^m`). -/
theorem smoothOnSubset_of_eq_const_smul (c : ℝ) (S : Set (EuclideanQuadrant m))
    (f : EuclideanQuadrant m → EuclideanQuadrant m) (hf : ∀ y ∈ S, (f y).1 = c • y.1) :
    EuclideanQuadrant.SmoothOnSubset S f :=
  ⟨univ, fun v => c • v, isOpen_univ, subset_univ _,
    (contDiff_id.const_smul c).contDiffOn,
    fun y hy => (hf y hy).symm⟩

/-- The homeomorphism `x ↦ 2x` of `ℝ^m_+`, with inverse `x ↦ x/2`. -/
def scaleHomeomorph (m : ℕ) : EuclideanQuadrant m ≃ₜ EuclideanQuadrant m where
  toFun x := ⟨(2 : ℝ) • x.1, fun i => by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (by norm_num) (x.2 i)⟩
  invFun x := ⟨(2 : ℝ)⁻¹ • x.1, fun i => by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (by norm_num) (x.2 i)⟩
  left_inv x := EuclideanQuadrant.ext _ _ <| by
    show (2 : ℝ)⁻¹ • ((2 : ℝ) • x.1) = x.1
    rw [smul_smul]; norm_num
  right_inv x := EuclideanQuadrant.ext _ _ <| by
    show (2 : ℝ) • ((2 : ℝ)⁻¹ • x.1) = x.1
    rw [smul_smul]; norm_num
  continuous_toFun := (continuous_subtype_val.const_smul (2 : ℝ)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.const_smul (2 : ℝ)⁻¹).subtype_mk _

/-- The chart `x ↦ 2x` of `ℝ^m_+`, defined everywhere. -/
def scaleChart (m : ℕ) : OpenPartialHomeomorph (EuclideanQuadrant m) (EuclideanQuadrant m) :=
  (scaleHomeomorph m).toOpenPartialHomeomorph

theorem scaleChart_apply_coe (m : ℕ) (x : EuclideanQuadrant m) :
    (scaleChart m x).1 = (2 : ℝ) • x.1 :=
  rfl

theorem scaleChart_symm_apply_coe (m : ℕ) (x : EuclideanQuadrant m) :
    ((scaleChart m).symm x).1 = (2 : ℝ)⁻¹ • x.1 :=
  rfl

/-- The identity chart and the chart `x ↦ 2x` of `ℝ^m_+` are compatible: the transition maps
`y ↦ 2y` and `y ↦ y/2` extend to linear maps of `ℝ^m`. -/
theorem cornerCompatible_refl_scaleChart (m : ℕ) :
    (OpenPartialHomeomorph.refl (EuclideanQuadrant m)).CornerCompatible (scaleChart m) :=
  ⟨smoothOnSubset_of_eq_const_smul 2 _ _ fun y _ => scaleChart_apply_coe m y,
   smoothOnSubset_of_eq_const_smul 2⁻¹ _ _ fun y _ => scaleChart_symm_apply_coe m y⟩

/-- For `m ≥ 1` the chart `x ↦ 2x` differs from the identity chart (at `(1, …, 1)`). -/
theorem scaleChart_ne_refl (m : ℕ) [NeZero m] :
    scaleChart m ≠ OpenPartialHomeomorph.refl (EuclideanQuadrant m) := by
  intro h
  have h1 := congrArg (fun e : OpenPartialHomeomorph (EuclideanQuadrant m) (EuclideanQuadrant m) =>
    (e (onesPt m)).1 (0 : Fin m)) h
  have h2 : (2 : ℝ) * 1 = 1 := h1
  norm_num at h2

/-- The atlas `{x ↦ x, x ↦ 2x}` of `ℝ^m_+`: two everywhere-defined compatible charts. A genuine
`CornerAtlas` on the model space of the source (Schommer-Pries, §3.1.1, pdf p. 204); for `m ≥ 1`
its two charts are distinct (`scaleChart_ne_refl`) and it strictly contains `reflAtlas m`.
Catalogue: qt-def-atlas-manifold-with-corners. -/
def twoChartAtlas (m : ℕ) : CornerAtlas (EuclideanQuadrant m) m where
  charts := {OpenPartialHomeomorph.refl _, scaleChart m}
  compatible := by
    rintro φ (rfl | rfl) φ' (rfl | rfl)
    · exact cornerCompatible_self _
    · exact cornerCompatible_refl_scaleChart m
    · exact ⟨(cornerCompatible_refl_scaleChart m).2, (cornerCompatible_refl_scaleChart m).1⟩
    · exact cornerCompatible_self _
  exists_mem_source x := ⟨OpenPartialHomeomorph.refl _, Or.inl rfl, by simp only
      [OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source, mem_univ]⟩

/-- The atlas `{x ↦ x, x ↦ 2x}` of the quadrant `ℝ^2_+` (the plane with a corner): the
two-chart atlas at a concrete dimension.
Catalogue: qt-def-atlas-manifold-with-corners. -/
def planeQuadrantAtlas : CornerAtlas (EuclideanQuadrant 2) 2 :=
  twoChartAtlas 2

/-- The source's first remark about charts, in the model: the chart `x ↦ 2x` has the same index
as the identity chart at every point (`2 t = 0 ↔ t = 0`). -/
theorem cornerIndex_scaleChart (m : ℕ) (x : EuclideanQuadrant m) :
    (scaleChart m).cornerIndex x = (OpenPartialHomeomorph.refl _).cornerIndex x := by
  have h : ∀ i : Fin m, (scaleChart m x).1 i = 2 * x.1 i := fun i => by
    rw [scaleChart_apply_coe]; simp only [PiLp.smul_apply, smul_eq_mul]
  unfold OpenPartialHomeomorph.cornerIndex
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, mul_eq_zero, OfNat.ofNat_ne_zero,
    false_or]
  all_goals rfl

/-- The index of a point with respect to the two-chart atlas is its index for the identity chart,
whichever chart `chartAt` chose. -/
theorem index_twoChartAtlas_eq (m : ℕ) (x : EuclideanQuadrant m) :
    (twoChartAtlas m).index x = (OpenPartialHomeomorph.refl _).cornerIndex x := by
  have hc : (twoChartAtlas m).chartAt x = OpenPartialHomeomorph.refl _ ∨
      (twoChartAtlas m).chartAt x = scaleChart m :=
    ((twoChartAtlas m).exists_mem_source x).choose_spec.1
  rcases hc with h | h
  · rw [CornerAtlas.index, h]
  · rw [CornerAtlas.index, h, cornerIndex_scaleChart]

/-- In the two-chart atlas of `ℝ^m_+` the origin has index `m` and `(1, …, 1)` has index `0`. -/
theorem index_twoChartAtlas (m : ℕ) :
    (twoChartAtlas m).index 0 = m ∧ (twoChartAtlas m).index (onesPt m) = 0 :=
  ⟨by rw [index_twoChartAtlas_eq]; exact cornerIndex_refl_zero m,
   by rw [index_twoChartAtlas_eq]; exact cornerIndex_refl_onesPt m⟩

/-- Atlases are ordered by inclusion: for `m ≥ 1` the one-chart atlas is strictly below the
two-chart atlas. -/
theorem reflAtlas_lt_twoChartAtlas (m : ℕ) [NeZero m] : reflAtlas m < twoChartAtlas m := by
  refine lt_of_le_of_ne ?_ ?_
  · exact (CornerAtlas.le_iff_charts_subset _ _).2 (Set.singleton_subset_iff.2 (Or.inl rfl))
  · intro h
    have hmem : scaleChart m ∈ (reflAtlas m).charts := by
      rw [h]
      exact Or.inr rfl
    exact scaleChart_ne_refl m hmem

end CornerSanity

namespace CornerSanity

/-- The identity chart of the quadrant `ℝ^2_+` has index `2` at its corner `0`: both coordinates
vanish. Catches an index that counts the nonzero coordinates of `φ x` (value `0` here).
Catalogue: qt-def-chart-manifold-with-corners. -/
theorem cornerIndex_refl_origin_quadrant :
    OpenPartialHomeomorph.cornerIndex (OpenPartialHomeomorph.refl (EuclideanQuadrant 2))
      ⟨0, fun _ => le_rfl⟩ = 2 := by
  simp only [OpenPartialHomeomorph.cornerIndex, OpenPartialHomeomorph.refl_apply, id_eq,
      PiLp.zero_apply, Finset.filter_true, Finset.card_univ, Fintype.card_fin]

end CornerSanity

namespace CornerSanity

open Filter Topology

variable {m : ℕ}

/-- From a point `y` of the quadrant, a step `t • v` with `t ≥ 0` small stays in any given open
subset `S` of the quadrant containing `y`, when `v` points inwards: `0 ≤ v i` wherever
`y i = 0`. -/
theorem eventually_exists_mem_of_inward {S : Set (EuclideanQuadrant m)} (hS : IsOpen S)
    {y : EuclideanQuadrant m} (hy : y ∈ S) (v : EuclideanSpace ℝ (Fin m))
    (hv : ∀ i, y.1 i = 0 → 0 ≤ v i) :
    ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, ∃ z ∈ S, z.1 = y.1 + t • v := by
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hS
  have hc : Continuous fun t : ℝ => y.1 + t • v := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, y.1 + t • v ∈ O := by
    have : ∀ᶠ t : ℝ in 𝓝 0, y.1 + t • v ∈ O :=
      hc.continuousAt.eventually_mem (hO.mem_nhds (by simpa using hy))
    exact this.filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, ∀ i : Fin m, 0 ≤ (y.1 + t • v) i := by
    rw [eventually_all]
    intro i
    rcases eq_or_lt_of_le (y.2 i) with h0 | hpos
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← h0, zero_add]
      exact mul_nonneg ht (hv i h0.symm)
    · have hci : Continuous fun t : ℝ => (y.1 + t • v) i := by fun_prop
      have : ∀ᶠ t : ℝ in 𝓝 0, 0 < (y.1 + t • v) i :=
        hci.continuousAt.eventually (lt_mem_nhds (by simpa using hpos))
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
  filter_upwards [h1, h2] with t ht1 ht2
  exact ⟨⟨y.1 + t • v, ht2⟩, ht1, rfl⟩

end CornerSanity

namespace CornerSanity

open Filter Topology

variable {m : ℕ}

/-- Let `g` extend a map `f` of an open subset `S` of the quadrant into the quadrant, and let `g`
be differentiable at `y ∈ S`. The derivative of `g` at `y` sends an inward vector `v` at `y` to
an inward vector at `f y`: if `f y` has `j`-th coordinate zero, the `j`-th coordinate of the
image of `v` is nonnegative. -/
theorem fderiv_apply_nonneg_of_inward {S : Set (EuclideanQuadrant m)} (hS : IsOpen S)
    {y : EuclideanQuadrant m} (hy : y ∈ S) (f : EuclideanQuadrant m → EuclideanQuadrant m)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (hg : DifferentiableAt ℝ g y.1)
    (hgf : ∀ z ∈ S, g z.1 = (f z).1) (v : EuclideanSpace ℝ (Fin m))
    (hv : ∀ i, y.1 i = 0 → 0 ≤ v i) (j : Fin m) (hj : (f y).1 j = 0) :
    0 ≤ (fderiv ℝ g y.1 v) j := by
  set c : ℝ → EuclideanSpace ℝ (Fin m) := fun t => y.1 + t • v with hc_def
  have hc : HasDerivAt c v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y.1
    rw [one_smul] at h
    exact h
  have hc0 : c 0 = y.1 := by simp [hc_def]
  have hgc : HasDerivAt (fun t => g (c t)) (fderiv ℝ g y.1 v) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc0 ▸ hg.hasFDerivAt) hc
  have hh : HasDerivAt (fun t => (g (c t)) j) ((fderiv ℝ g y.1 v) j) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hgc
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1
    hh.hasDerivWithinAt
  refine ge_of_tendsto hslope ?_
  have hev := (eventually_exists_mem_of_inward hS hy v hv).filter_mono
    (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
  filter_upwards [hev, self_mem_nhdsWithin] with t ⟨z, hzS, hz⟩ ht
  have h0 : (g (c 0)) j = 0 := by rw [hc0, hgf y hy, hj]
  have h1 : 0 ≤ (g (c t)) j := by
    rw [show c t = z.1 from hz.symm, hgf z hzS]
    exact (f z).2 j
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact div_nonneg h1 (le_of_lt ht)

/-- If `g'` undoes `g` on an open subset `S` of the quadrant, then at a point `y ∈ S` the
derivative of `g'` undoes the derivative of `g` on inward vectors. -/
theorem fderiv_fderiv_eq_of_inward {S : Set (EuclideanQuadrant m)} (hS : IsOpen S)
    {y : EuclideanQuadrant m} (hy : y ∈ S)
    (g g' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (hg : DifferentiableAt ℝ g y.1)
    (hg' : DifferentiableAt ℝ g' (g y.1)) (hinv : ∀ z ∈ S, g' (g z.1) = z.1)
    (v : EuclideanSpace ℝ (Fin m)) (hv : ∀ i, y.1 i = 0 → 0 ≤ v i) :
    fderiv ℝ g' (g y.1) (fderiv ℝ g y.1 v) = v := by
  set c : ℝ → EuclideanSpace ℝ (Fin m) := fun t => y.1 + t • v with hc_def
  have hc : HasDerivAt c v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y.1
    rw [one_smul] at h
    exact h
  have hc0 : c 0 = y.1 := by simp [hc_def]
  have hgc : HasDerivAt (fun t => g (c t)) (fderiv ℝ g y.1 v) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc0 ▸ hg.hasFDerivAt) hc
  have hk : HasDerivAt (fun t => g' (g (c t))) (fderiv ℝ g' (g y.1) (fderiv ℝ g y.1 v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [hc0]; exact hg'.hasFDerivAt) hgc
  have hev : (fun t => g' (g (c t))) =ᶠ[𝓝[Ici 0] 0] c := by
    filter_upwards [eventually_exists_mem_of_inward hS hy v hv] with t ⟨z, hzS, hz⟩
    rw [show c t = z.1 from hz.symm, hinv z hzS]
  have h1 : HasDerivWithinAt c (fderiv ℝ g' (g y.1) (fderiv ℝ g y.1 v)) (Ici 0) 0 :=
    hk.hasDerivWithinAt.congr_of_eventuallyEq hev.symm (by rw [hc0, hinv y hy])
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 hc.hasDerivWithinAt

end CornerSanity

namespace CornerSanity

open Filter Topology

variable {m : ℕ}

/-- A homeomorphism between open subsets of the quadrant `ℝ^m_+` that is smooth with smooth
inverse, both in the sense of `EuclideanQuadrant.SmoothOnSubset`, does not lower the number of
nonzero coordinates of a point. -/
theorem card_ne_zero_le_of_smoothOnSubset
    (T : OpenPartialHomeomorph (EuclideanQuadrant m) (EuclideanQuadrant m))
    (h : EuclideanQuadrant.SmoothOnSubset T.source T)
    (h' : EuclideanQuadrant.SmoothOnSubset T.target T.symm) {y : EuclideanQuadrant m}
    (hy : y ∈ T.source) :
    Fintype.card {i : Fin m // y.1 i ≠ 0} ≤ Fintype.card {j : Fin m // (T y).1 j ≠ 0} := by
  obtain ⟨W, g, hW, hSW, hg, hgT⟩ := h
  obtain ⟨W', g', hW', hSW', hg', hgT'⟩ := h'
  have hgy : g y.1 = (T y).1 := hgT y hy
  have hdg : DifferentiableAt ℝ g y.1 :=
    (hg.contDiffAt (hW.mem_nhds (hSW ⟨y, hy, rfl⟩))).differentiableAt (by simp)
  have hdg' : DifferentiableAt ℝ g' (g y.1) := by
    rw [hgy]
    exact (hg'.contDiffAt (hW'.mem_nhds (hSW' ⟨T y, T.map_source hy, rfl⟩))).differentiableAt
      (by simp)
  have hinv : ∀ z ∈ T.source, g' (g z.1) = z.1 := fun z hz => by
    rw [hgT z hz, hgT' (T z) (T.map_source hz), T.left_inv hz]
  set A := fderiv ℝ g y.1 with hA
  set B := fderiv ℝ g' (g y.1) with hB
  -- `B ∘ A` is the identity: inward vectors span.
  have hBA : ∀ v, B (A v) = v := by
    intro v
    let vp : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => max (v i) 0
    let vn : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => max (-v i) 0
    have hvp : B (A vp) = vp :=
      fderiv_fderiv_eq_of_inward T.open_source hy g g' hdg hdg' hinv vp
        fun i _ => le_max_right _ _
    have hvn : B (A vn) = vn :=
      fderiv_fderiv_eq_of_inward T.open_source hy g g' hdg hdg' hinv vn
        fun i _ => le_max_right _ _
    have hv : v = vp - vn := by
      ext i
      simp only [vp, vn, PiLp.sub_apply]
      rcases le_total 0 (v i) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    rw [hv, map_sub, map_sub, hvp, hvn]
  -- `A` sends vectors vanishing on the zero coordinates of `y` to vectors vanishing on the
  -- zero coordinates of `T y`.
  have hA0 : ∀ v : EuclideanSpace ℝ (Fin m), (∀ i, y.1 i = 0 → v i = 0) →
      ∀ j, (T y).1 j = 0 → (A v) j = 0 := by
    intro v hv j hj
    have h1 := fderiv_apply_nonneg_of_inward T.open_source hy T g hdg hgT v
      (fun i hi => (hv i hi).ge) j hj
    have h2 := fderiv_apply_nonneg_of_inward T.open_source hy T g hdg hgT (-v)
      (fun i hi => by simp [hv i hi]) j hj
    rw [map_neg, PiLp.neg_apply] at h2
    exact le_antisymm (by linarith) h1
  -- extension by zero, then `A`, then restriction
  let ext : ({i : Fin m // y.1 i ≠ 0} → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ
      Function.ExtendByZero.linearMap ℝ Subtype.val
  let res : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ({j : Fin m // (T y).1 j ≠ 0} → ℝ) :=
    LinearMap.funLeft ℝ ℝ Subtype.val ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap
  have hext : ∀ w i, ext w i = Function.extend Subtype.val w 0 i := fun w i => rfl
  have hres : ∀ u (j : {j : Fin m // (T y).1 j ≠ 0}), res u j = u j.1 := fun u j => rfl
  have hinj : Function.Injective (res ∘ₗ A.toLinearMap ∘ₗ ext) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hext0 : ∀ i, y.1 i = 0 → ext w i = 0 := fun i hi => by
      rw [hext, Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact a.2 hi)]
      rfl
    have hAu : A (ext w) = 0 := by
      ext j
      by_cases hj : (T y).1 j = 0
      · exact hA0 _ hext0 j hj
      · exact congrFun hw ⟨j, hj⟩
    have hu : ext w = 0 := by rw [← hBA (ext w), hAu, map_zero]
    funext n
    have := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin m) => (u : Fin m → ℝ)) hu) n.1
    rw [hext, Subtype.val_injective.extend_apply] at this
    exact this
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

end CornerSanity

namespace CornerSanity

open Filter Topology

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- The number of vanishing coordinates is the same in two compatible charts at a common point
of their domains: the index at `x` does not depend on the chart. -/
theorem cornerIndex_eq_of_cornerCompatible
    {φ φ' : OpenPartialHomeomorph X (EuclideanQuadrant m)} (h : φ.CornerCompatible φ') {x : X}
    (hx : x ∈ φ.source) (hx' : x ∈ φ'.source) : φ.cornerIndex x = φ'.cornerIndex x := by
  set T := φ.symm.trans φ' with hT
  have hsymm : T.symm = φ'.symm.trans φ := by
    rw [hT, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  have hy : φ x ∈ T.source := by
    rw [hT, OpenPartialHomeomorph.trans_source]
    exact ⟨φ.map_source hx, by
      show φ.symm (φ x) ∈ φ'.source
      rw [φ.left_inv hx]; exact hx'⟩
  have hTy : T (φ x) = φ' x := by
    show φ' (φ.symm (φ x)) = φ' x
    rw [φ.left_inv hx]
  have h2' : EuclideanQuadrant.SmoothOnSubset T.target T.symm := by
    have := h.2
    rw [← hsymm] at this
    exact this
  have h1 := card_ne_zero_le_of_smoothOnSubset T h.1 h2' hy
  have h2 := card_ne_zero_le_of_smoothOnSubset T.symm h2' h.1 (T.map_source hy)
  rw [T.left_inv hy] at h2
  rw [hTy] at h1 h2
  have hcard := le_antisymm h1 h2
  simp only [Fintype.card_subtype, ne_eq] at hcard
  have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i : Fin m => (φ x).1 i = 0)
  have e2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i : Fin m => (φ' x).1 i = 0)
  unfold OpenPartialHomeomorph.cornerIndex
  omega

/-- The index of a point with respect to an atlas is its index in every chart of the atlas at
that point: the chart chosen by `CornerAtlas.chartAt` plays no role. -/
theorem index_eq_cornerIndex (A : CornerAtlas X m)
    {φ : OpenPartialHomeomorph X (EuclideanQuadrant m)} (hφ : φ ∈ A.charts) {x : X}
    (hx : x ∈ φ.source) : A.index x = φ.cornerIndex x := by
  have hc := (A.exists_mem_source x).choose_spec
  exact cornerIndex_eq_of_cornerCompatible (A.compatible _ hc.1 _ hφ) hc.2 hx

end CornerSanity

namespace CornerSanity

open Filter Topology

/-- A chart of the half-line `ℝ^1_+` that is defined everywhere and cubes the coordinate is not
compatible with the identity chart: the inverse transition `x ↦ x^(1/3)` has no differentiable
extension near `0`. -/
theorem not_cornerCompatible_refl_of_cube
    (e : OpenPartialHomeomorph (EuclideanQuadrant 1) (EuclideanQuadrant 1))
    (hsrc : e.source = univ) (he : ∀ x, (e x).1 0 = (x.1 0) ^ 3) :
    ¬ (OpenPartialHomeomorph.refl (EuclideanQuadrant 1)).CornerCompatible e := by
  rintro ⟨-, W, g, hW, hsub, hg, hgf⟩
  set w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => 1
  set φ : ℝ → ℝ := fun s => EuclideanSpace.proj (0 : Fin 1) (g (s • w))
  let p : ℝ → EuclideanQuadrant 1 := fun t => ⟨(max t 0) • w, fun i => by
    simp only [w, PiLp.smul_apply, smul_eq_mul, mul_one]
    exact le_max_right _ _⟩
  have hp : ∀ t, 0 ≤ t → (p t).1 0 = t := fun t ht => by
    simp only [p, w, PiLp.smul_apply, smul_eq_mul, mul_one, max_eq_left ht]
  have hmem : ∀ t, e (p t) ∈ (e.symm.trans (OpenPartialHomeomorph.refl _)).source := fun t => by
    simp only [OpenPartialHomeomorph.trans_refl, OpenPartialHomeomorph.symm_source]
    exact e.map_source (hsrc ▸ mem_univ _)
  have hval : ∀ t, 0 ≤ t → (e (p t)).1 = (t ^ 3) • w := fun t ht => by
    ext i
    rw [Subsingleton.elim i 0, he, hp t ht]
    simp only [w, PiLp.smul_apply, smul_eq_mul, mul_one]
  have hback : ∀ t, 0 ≤ t → φ (t ^ 3) = t := fun t ht => by
    have h1 := hgf (e (p t)) (hmem t)
    rw [hval t ht] at h1
    have h2 : ((e.symm.trans (OpenPartialHomeomorph.refl _)) (e (p t))).1 = (p t).1 := by
      show (e.symm (e (p t))).1 = (p t).1
      rw [e.left_inv (hsrc ▸ mem_univ _)]
    show (g ((t ^ 3) • w)) 0 = t
    rw [h1, h2, hp t ht]
  have h0W : (0 : EuclideanSpace ℝ (Fin 1)) ∈ W :=
    hsub ⟨e (p 0), hmem 0, by rw [hval 0 le_rfl]; simp⟩
  have hφd : DifferentiableAt ℝ φ ((0 : ℝ) ^ 3) := by
    have hgd : DifferentiableAt ℝ g ((0 ^ 3 : ℝ) • w) := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul]
      exact (hg.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp only [ne_eq,
          WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
    have hL : DifferentiableAt ℝ (fun s : ℝ => s • w) ((0 : ℝ) ^ 3) :=
      differentiableAt_id.smul_const w
    exact (EuclideanSpace.proj (0 : Fin 1)).differentiableAt.comp _
      (hgd.comp ((0 : ℝ) ^ 3) hL)
  have h1 : HasDerivWithinAt (φ ∘ fun t : ℝ => t ^ 3)
      (deriv φ ((0 : ℝ) ^ 3) * ((3 : ℕ) * (0 : ℝ) ^ (3 - 1))) (Ici 0) 0 :=
    (HasDerivAt.comp (h := fun t : ℝ => t ^ 3) 0 hφd.hasDerivAt
      (hasDerivAt_pow 3 (0 : ℝ))).hasDerivWithinAt
  have heq : EqOn (φ ∘ fun t : ℝ => t ^ 3) id (Ici 0) := fun t ht => hback t ht
  have h2 : HasDerivWithinAt (φ ∘ fun t : ℝ => t ^ 3) 1 (Ici 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr heq (heq (mem_Ici.2 le_rfl))
  have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h2
  norm_num at this

/-- No atlas of the half-line `ℝ^1_+` contains both the identity chart and a chart defined
everywhere that cubes the coordinate: the charts of an atlas are pairwise compatible. -/
theorem not_exists_atlas_refl_cube :
    ¬ ∃ A : CornerAtlas (EuclideanQuadrant 1) 1,
      OpenPartialHomeomorph.refl (EuclideanQuadrant 1) ∈ A.charts ∧
        ∃ e ∈ A.charts, e.source = univ ∧ ∀ x, (e x).1 0 = (x.1 0) ^ 3 := by
  rintro ⟨A, hrefl, e, he, hsrc, hcube⟩
  exact not_cornerCompatible_refl_of_cube e hsrc hcube (A.compatible _ hrefl _ he)

/-- A map agreeing on `S` with a translation `y ↦ y + c` is smooth on `S` in the sense of
`EuclideanQuadrant.SmoothOnSubset`. -/
theorem smoothOnSubset_of_eq_add_const {m : ℕ} (c : EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanQuadrant m)) (f : EuclideanQuadrant m → EuclideanQuadrant m)
    (hf : ∀ y ∈ S, (f y).1 = y.1 + c) : EuclideanQuadrant.SmoothOnSubset S f :=
  ⟨univ, fun v => v + c, isOpen_univ, subset_univ _, (contDiff_id.add contDiff_const).contDiffOn,
    fun y hy => (hf y hy).symm⟩

/-- The chart `x ↦ x + 1` of the half-line `ℝ^1_+ = [0, ∞)`, defined on the open subset
`(0, ∞)`, with image the open subset `(1, ∞)`. Off its domain the inverse is clamped to `0`. -/
def shiftChart : OpenPartialHomeomorph (EuclideanQuadrant 1) (EuclideanQuadrant 1) where
  toFun x := ⟨WithLp.toLp 2 fun _ => x.1 0 + 1, fun _ => add_nonneg (x.2 0) zero_le_one⟩
  invFun x := ⟨WithLp.toLp 2 fun _ => max (x.1 0 - 1) 0, fun _ => le_max_right _ _⟩
  source := {x | 0 < x.1 0}
  target := {x | 1 < x.1 0}
  map_source' x hx := by
    show (1 : ℝ) < x.1 0 + 1
    have : 0 < x.1 0 := hx
    linarith
  map_target' x hx := by
    show (0 : ℝ) < max (x.1 0 - 1) 0
    have : 1 < x.1 0 := hx
    exact lt_max_of_lt_left (by linarith)
  left_inv' x hx := EuclideanQuadrant.ext _ _ <| by
    ext i
    rw [Subsingleton.elim i 0]
    show max (x.1 0 + 1 - 1) 0 = x.1 0
    rw [add_sub_cancel_right, max_eq_left (x.2 0)]
  right_inv' x hx := EuclideanQuadrant.ext _ _ <| by
    ext i
    rw [Subsingleton.elim i 0]
    have : 1 < x.1 0 := hx
    show max (x.1 0 - 1) 0 + 1 = x.1 0
    rw [max_eq_left (by linarith)]; ring
  open_source := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  open_target := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  continuousOn_toFun := Continuous.continuousOn <| by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => ?_)
    exact ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).add continuous_const
  continuousOn_invFun := Continuous.continuousOn <| by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => ?_)
    exact (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).sub continuous_const).max
      continuous_const

end CornerSanity

namespace CornerSanity

open Filter Topology

/-- The identity chart of the half-line and `shiftChart` are compatible: on `(0, ∞)` and on
`(1, ∞)` the transition maps are the translations by `1` and by `-1`. -/
theorem cornerCompatible_refl_shiftChart :
    (OpenPartialHomeomorph.refl (EuclideanQuadrant 1)).CornerCompatible shiftChart := by
  constructor
  · refine smoothOnSubset_of_eq_add_const (WithLp.toLp 2 fun _ => 1) _ _ fun y _ => ?_
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  · refine smoothOnSubset_of_eq_add_const (WithLp.toLp 2 fun _ => -1) _ _ fun y hy => ?_
    have h1 : (1 : ℝ) < y.1 0 := by
      simp only [OpenPartialHomeomorph.trans_refl, OpenPartialHomeomorph.symm_source] at hy
      exact hy
    ext i
    rw [Subsingleton.elim i 0]
    show max (y.1 0 - 1) 0 = y.1 0 + -1
    rw [max_eq_left (by linarith)]
    ring

/-- The atlas of the half-line `ℝ^1_+` made of the identity chart and of `shiftChart`, whose
domain `(0, ∞)` misses the boundary point. -/
def shiftAtlas : CornerAtlas (EuclideanQuadrant 1) 1 where
  charts := {OpenPartialHomeomorph.refl _, shiftChart}
  compatible := by
    rintro φ (rfl | rfl) φ' (rfl | rfl)
    · exact cornerCompatible_self _
    · exact cornerCompatible_refl_shiftChart
    · exact ⟨cornerCompatible_refl_shiftChart.2, cornerCompatible_refl_shiftChart.1⟩
    · exact cornerCompatible_self _
  exists_mem_source x := ⟨OpenPartialHomeomorph.refl _, Or.inl rfl, by simp only
      [OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source, mem_univ]⟩

/-- The boundary point `0` of the half-line is not in the domain of `shiftChart`, and the value
of that chart there, which is junk, has no vanishing coordinate. -/
theorem shiftChart_zero :
    (0 : EuclideanQuadrant 1) ∉ shiftChart.source ∧ shiftChart.cornerIndex 0 = 0 := by
  refine ⟨fun h => lt_irrefl (0 : ℝ) h, ?_⟩
  show (Finset.univ.filter fun i : Fin 1 => (0 : ℝ) + 1 = 0).card = 0
  simp

/-- In `shiftAtlas` the boundary point `0` has index `1`, read in the one chart of the atlas
at that point, although the other chart of the atlas takes a junk value of index `0` there. -/
theorem index_shiftAtlas_zero : shiftAtlas.index 0 = 1 := by
  rw [index_eq_cornerIndex shiftAtlas (φ := OpenPartialHomeomorph.refl _) (Or.inl rfl)
    (by simp only [OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source, mem_univ])]
  exact cornerIndex_refl_zero 1

/-- In `shiftAtlas` the interior point `1` has index `0`, in either chart. -/
theorem index_shiftAtlas_onesPt :
    shiftAtlas.index (onesPt 1) = 0 ∧ shiftChart.cornerIndex (onesPt 1) = 0 := by
  have hmem : onesPt 1 ∈ shiftChart.source := by
    show (0 : ℝ) < 1
    exact one_pos
  have h := index_eq_cornerIndex shiftAtlas (φ := shiftChart) (Or.inr rfl) hmem
  have h2 : shiftChart.cornerIndex (onesPt 1) = 0 := by
    show (Finset.univ.filter fun i : Fin 1 => (1 : ℝ) + 1 = 0).card = 0
    simp
  exact ⟨h.trans h2, h2⟩

/-- The index of a point is at most the dimension. -/
theorem index_le {X : Type*} [TopologicalSpace X] {m : ℕ} (A : CornerAtlas X m) (x : X) :
    A.index x ≤ m := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin m))
    fun i => ((A.chartAt x) x).1 i = 0
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- The point `(0, 1)` of the quadrant `ℝ^2_+`: it lies on one edge and is not the corner. -/
def edgePt : EuclideanQuadrant 2 :=
  ⟨WithLp.toLp 2 ![0, 1], fun i => by fin_cases i <;> simp⟩

/-- A value strictly between `0` and the dimension: the identity chart of the quadrant `ℝ^2_+`
has index `1` at the point `(0, 1)` of an edge, where exactly one coordinate vanishes. -/
theorem cornerIndex_refl_edgePt :
    (OpenPartialHomeomorph.refl (EuclideanQuadrant 2)).cornerIndex edgePt = 1 := by
  show (Finset.univ.filter fun i : Fin 2 =>
    (WithLp.toLp 2 ![(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) i = 0).card = 1
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext i
  fin_cases i <;> simp

/-- The point `(0, 1)` of an edge of the quadrant has index `1` in the two-chart atlas of the
quadrant `ℝ^2_+`, between the index `2` of the corner and the index `0` of an interior point. -/
theorem index_planeQuadrantAtlas_edgePt : planeQuadrantAtlas.index edgePt = 1 := by
  rw [planeQuadrantAtlas, index_twoChartAtlas_eq]
  exact cornerIndex_refl_edgePt

/-- The order on atlases is inclusion of the families of charts: an atlas is below another one
exactly when each of its charts is a chart of the other, and two atlases below each other are
equal. -/
theorem atlas_le_iff_forall_mem {X : Type*} [TopologicalSpace X] {m : ℕ}
    (A B : CornerAtlas X m) :
    (A ≤ B ↔ ∀ φ ∈ A.charts, φ ∈ B.charts) ∧ (A ≤ B → B ≤ A → A = B) :=
  ⟨Iff.rfl, le_antisymm⟩

/-- Adding a chart that is compatible with the charts of an atlas gives an atlas above it which
has the new chart. -/
theorem exists_atlas_ge_of_compatible {X : Type*} [TopologicalSpace X] {m : ℕ}
    (A : CornerAtlas X m) (e : OpenPartialHomeomorph X (EuclideanQuadrant m))
    (he : ∀ φ ∈ A.charts, φ.CornerCompatible e) :
    ∃ B : CornerAtlas X m, A ≤ B ∧ e ∈ B.charts := by
  obtain ⟨B, hB⟩ := exists_atlas_insert A e he
  exact ⟨B, fun φ hφ => hB ▸ Set.mem_insert_of_mem e hφ, hB ▸ Set.mem_insert e A.charts⟩

open Filter Topology in
/-- Smoothness of maps of the quadrant is of all orders: the map `x ↦ x ^ (3 / 2)` of the
half-line, whose first derivative extends continuously to `0`, has no smooth extension across
`0`, since that derivative grows there like the square root. -/
theorem not_smoothOnSubset_rpow_three_halves
    (f : EuclideanQuadrant 1 → EuclideanQuadrant 1)
    (hf : ∀ y, (f y).1 0 = y.1 0 ^ (3 / 2 : ℝ)) :
    ¬ EuclideanQuadrant.SmoothOnSubset univ f := by
  rintro ⟨W, g, hW, hsub, hg, hgf⟩
  set w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => 1
  set φ : ℝ → ℝ := fun s => EuclideanSpace.proj (0 : Fin 1) (g (s • w))
  have hval : ∀ t, 0 ≤ t → φ t = t ^ (3 / 2 : ℝ) := fun t ht => by
    have hy := hgf ⟨t • w, fun i => by simpa [w] using ht⟩ trivial
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hy
    simpa [φ, w, hf] using hi
  set U : Set ℝ := (fun s : ℝ => s • w) ⁻¹' W
  have hU : IsOpen U := hW.preimage (by fun_prop)
  have h0U : (0 : ℝ) ∈ U := hsub ⟨⟨(0 : ℝ) • w, fun i => by simp⟩, trivial, rfl⟩
  have hφ : ContDiffOn ℝ 2 φ U :=
    (EuclideanSpace.proj (0 : Fin 1)).contDiff.comp_contDiffOn
      ((contDiffOn_infty.1 hg 2).comp
        (contDiff_id.smul contDiff_const).contDiffOn (mapsTo_preimage _ _))
  have hd : DifferentiableAt ℝ (deriv φ) 0 :=
    ((((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hU).1 hφ).2.2).differentiableOn
      (by norm_num)).differentiableAt (hU.mem_nhds h0U)
  have h0 : deriv φ 0 = 0 := by
    have h2 : HasDerivWithinAt φ 0 (Ici 0) 0 := by
      have hr := Real.hasDerivAt_rpow_const (x := 0) (p := 3 / 2) (Or.inr (by norm_num))
      rw [Real.zero_rpow (by norm_num), mul_zero] at hr
      exact hr.hasDerivWithinAt.congr (fun t ht => hval t ht) (hval 0 le_rfl)
    have h1 := ((hφ.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds h0U)).hasDerivAt.hasDerivWithinAt (s := Ici 0)
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h2
  have hpos : ∀ t : ℝ, 0 < t → deriv φ t = 3 / 2 * √t := fun t ht => by
    have he : φ =ᶠ[𝓝 t] fun u => u ^ (3 / 2 : ℝ) :=
      eventually_of_mem (Ioi_mem_nhds ht) fun u hu => hval u (le_of_lt hu)
    rw [he.deriv_eq, (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).deriv, Real.sqrt_eq_rpow]
    norm_num
  obtain ⟨C, hC⟩ := hd.hasDerivAt.isBigO_sub.bound
  rw [h0] at hC
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖deriv φ t - 0‖ ≤ C * ‖t - 0‖ ∧ C * √t < 1 ∧ 0 < t := by
    have hc : Tendsto (fun t : ℝ => C * √t) (𝓝 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.const_mul C).tendsto 0)
    exact (hC.filter_mono nhdsWithin_le_nhds).and
      (((hc.eventually (gt_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds).and
        eventually_mem_nhdsWithin)
  obtain ⟨t, hb, hlt, ht⟩ := hev.exists
  rw [sub_zero, sub_zero, hpos t ht, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (by positivity)] at hb
  have hs := Real.sqrt_pos.2 ht
  nlinarith [Real.mul_self_sqrt ht.le, mul_lt_mul_of_pos_right hlt hs]

/-- The transition maps of an atlas are smooth of all orders, not just continuously
differentiable: no atlas of the half-line contains both the identity chart and a chart defined
everywhere by `x ↦ x + 2/3 x ^ (3 / 2)`, whose derivative `1 + √x` is continuous and positive and
has no derivative at `0`. -/
theorem not_exists_atlas_refl_add_rpow :
    ¬ ∃ A : CornerAtlas (EuclideanQuadrant 1) 1,
      OpenPartialHomeomorph.refl (EuclideanQuadrant 1) ∈ A.charts ∧
        ∃ e ∈ A.charts, e.source = univ ∧
          ∀ x, (e x).1 0 = x.1 0 + 2 / 3 * x.1 0 ^ (3 / 2 : ℝ) := by
  rintro ⟨A, hrefl, e, he, hsrc, hval⟩
  obtain ⟨W, g, hW, hsub, hg, hgf⟩ := (A.compatible _ hrefl _ he).1
  refine not_smoothOnSubset_rpow_three_halves
    (fun y => ⟨WithLp.toLp 2 fun i => y.1 i ^ (3 / 2 : ℝ), fun i => Real.rpow_nonneg (y.2 i) _⟩)
    (fun y => rfl) ⟨W, fun v => (3 / 2 : ℝ) • (g v - v), hW, ?_, ?_, fun y _ => ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact hsub ⟨y, by simp [hsrc], rfl⟩
  · exact (hg.sub contDiffOn_id).const_smul _
  · have h := hgf y (by simp [hsrc])
    show (3 / 2 : ℝ) • (g y.1 - y.1) = WithLp.toLp 2 fun i => y.1 i ^ (3 / 2 : ℝ)
    rw [h]
    ext i
    rw [Subsingleton.elim i 0]
    show (3 / 2 : ℝ) * ((e y).1 0 - y.1 0) = y.1 0 ^ (3 / 2 : ℝ)
    rw [hval]
    ring

end CornerSanity

end

attribute [local simp] OpenPartialHomeomorph.cornerIndex

namespace QT.Witnesses.Geometry.Manifold.Corners

end QT.Witnesses.Geometry.Manifold.Corners
