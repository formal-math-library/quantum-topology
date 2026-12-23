/-
Tests of the solutions of the Kapustin–Witten equations and of the Nahm pole condition.
-/
import Canon.Gauge.NahmPole
import Canon.Gauge.KapustinWitten.Sanity
import Canon.Gauge.PrincipalTriple.Sanity
import Canon.Lemmas.Gauge.NahmPole.HalfSpacePole
import Canon.Lemmas.Gauge.NahmPole.HalfSpaceReflection
import Canon.Lemmas.Manifold.HalfSpaceWeightedMetric
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for solutions and the Nahm pole condition

On the flat half space, for a triple with `[t₀, t₁] = t₂` and cyclically, the fields `A = 0`,
`Φ = ∑ tₐ dxᵃ / y` solve the equations and have the Nahm pole of `t`; this applies to the principal
triple of `SU(2)`.  The same fields solve nothing for the reversed orientation or with the sign of
the pole reversed, and then they do not have the Nahm pole of `t` either: the pole determines
the triple up to a rotation and a gauge.  Regular fields have no
Nahm pole of a non-zero triple.  Fields have no jumps in the interior, `d_A ⋆ φ = 0` is one of the equations, and a pole of
the connection or of the normal component of `Φ` is not allowed.  The centraliser parts of the
tangential connection and of the normal component of `Φ` must vanish at the boundary, other parts
and that of the tangential components of `Φ` need not, and where spin one half occurs a remainder of
size `y^(-1/2)` is too large, though not elsewhere; a pure gauge connection is allowed.  Fields have values in the Lie algebra and are glued by
conjugation.  The left sides of the equations contain the non-abelian curvature, covariant
derivatives and the star of the metric.
-/

noncomputable section

namespace KapustinWitten.NahmPoleSanity

open Set Filter Module HalfSpace
open scoped Manifold ContDiff Bundle Topology Matrix

set_option maxSynthPendingDepth 3

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {t : Fin 3 → 𝔸}

/-- The jet of the model in the standard chart is the jet of the pole at height `y`. -/
theorem jet_poleFields {ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)} {z : Coord}
    (hpos : 0 < z 3) (i : (bundle G).ι) :
    jet ((poleFields t ht).higgsIn chart i) z = KapustinWitten.Sanity.poleJet t (z 3) := by
  rw [jet_higgsIn_poleFields hpos i]
  refine Prod.ext (funext fun ν => ?_) (funext₂ fun μ ν => ?_)
  · fin_cases ν <;> simp [KapustinWitten.Sanity.poleJet, Fin.snoc, Fin.castLT]
  · fin_cases μ <;> fin_cases ν <;> simp [KapustinWitten.Sanity.poleJet, Fin.snoc, Fin.castLT]

/-- **The Nahm pole is a solution**, in every oriented chart. -/
theorem isSolution_poleFields (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (h0 : t 0 * t 1 - t 1 * t 0 = t 2) (h1 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h2 : t 2 * t 0 - t 0 * t 2 = t 1) :
    IsSolution metric HalfSpace.orientation (poleFields t ht) := by
  intro φ hφ i z hz hpos _
  have hpos' : 0 < coords chart (param φ z) 3 :=
    (coords_param_pos_iff hφ.1 chart_mem_maximalAtlas hz trivial).2 hpos
  rw [equations, equations_poleFields hφ hz hpos i, jet_poleFields hpos' i]
  refine Prod.ext (funext₂ fun μ ν => ?_) (KapustinWitten.Sanity.equations_pole t _).1
  simp [pullTwo, KapustinWitten.Sanity.equations_nahm t h0 h1 h2]

/-- **The model fields have the Nahm pole** of their triple. -/
theorem isNahmPole_poleFields (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (h0 : t 0 * t 1 - t 1 * t 0 = t 2) (h1 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h2 : t 2 * t 0 - t 0 * t 2 = t 1) :
    IsNahmPole metric HalfSpace.orientation t (poleFields t ht) := by
  refine ⟨⟨ht, h0, h1, h2⟩, 1, one_pos, fun _ => by norm_num, fun x _ => ⟨chart, PUnit.unit, 1, 1,
    fun _ => 1, 0,
    ⟨mem_source_chart x, isOrientedChart_chart, isProductChart_chart, subset_univ _⟩,
    ⟨contDiffOn_const, contDiffOn_const, fun z _ => ⟨G.one_mem, G.one_mem, by simp, by simp⟩⟩,
    ⟨fun _ _ => contDiffOn_const, fun z hz => ⟨by simp, ?_⟩⟩, fun z _ hpos μ => ?_,
    fun ℓ _ z₀ _ _ => ⟨fun a => ?_, ?_⟩⟩⟩
  · ext a b
    simp [gram_chart (mem_domain_chart.1 hz), Matrix.one_apply]
  · rw [show (poleFields t ht).connectionIn chart PUnit.unit = 0 from connectionIn_poleFields _ _,
      show (poleFields t ht).higgsIn chart PUnit.unit z μ = _ from higgsIn_poleFields hpos _ μ]
    refine ⟨by simp, le_of_eq ?_⟩
    rw [zero_mul, norm_eq_zero]
    induction μ using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_last]
      simp
    | cast a => simp [Matrix.one_apply]
  · simpa [show (poleFields t ht).connectionIn chart PUnit.unit = 0 from connectionIn_poleFields _ _]
      using tendsto_const_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [show (poleFields t ht).higgsIn chart PUnit.unit z 3 = _ from higgsIn_poleFields hz.2 _ 3]
    simp [Fin.snoc]

/-- **The residue is a homomorphism from `su(2)`**: the model fields of a triple that breaks a
relation, though they are `y⁻¹ ∑ tₐ dxᵃ`, do not have a Nahm pole of it. -/
theorem not_isNahmPole_of_commutator_ne (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hne : t 0 * t 1 - t 1 * t 0 ≠ t 2) :
    ¬ IsNahmPole metric HalfSpace.orientation t (poleFields t ht) :=
  fun h => hne h.1.2.1

/-- Fields are smooth in the interior: none has a component with a jump there. -/
theorem not_exists_fields_jump {a : 𝔸} (ha : a ≠ 0) (i : (bundle G).ι) :
    ¬ ∃ F : Fields (bundle G), ∀ z : Coord, 0 < z 3 →
      F.higgsIn chart i z 0 = if z 0 < 0 then a else 0 := by
  rintro ⟨F, hF⟩
  set z : Coord := Pi.single 3 1 with hzdef
  have h3 : (0 : ℝ) < z 3 := by simp [hzdef]
  have hc := (continuousAt_connectionIn_higgsIn F chart_mem_maximalAtlas (i := i)
    (subset_univ _) (mem_domain_chart.2 h3.le) h3 0).2
  set line : ℝ → Coord := fun r => z - r • (Pi.single 0 1 : Coord) with hline
  have hl : Continuous line := by fun_prop
  have hlz : line 0 = z := by simp [hline]
  have h1 : Tendsto (fun r => F.higgsIn chart i (line r) 0) (𝓝[>] 0) (𝓝 (F.higgsIn chart i z 0)) :=
    hc.tendsto.comp ((hlz ▸ hl.continuousAt.tendsto : Tendsto line (𝓝 0) (𝓝 z)).mono_left
      nhdsWithin_le_nhds)
  have h2 : Tendsto (fun r => F.higgsIn chart i (line r) 0) (𝓝[>] 0) (𝓝 a) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [hF _ (by simp [hline, hzdef]), if_pos (by simp [hline, hzdef, hr])]
  have := tendsto_nhds_unique h1 h2
  rw [hF z h3, if_neg (by simp [hzdef])] at this
  exact ha this.symm

variable (G) in
/-- The zero fields. -/
def zeroFields : Fields (bundle G) :=
  fields (fun _ => 0) contDiffOn_const fun _ _ => Submodule.zero_mem _

/-- Their components vanish in every chart. -/
theorem zeroFields_components (φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4))
    (i : (bundle G).ι) :
    (zeroFields G).connectionIn φ i = 0 ∧ (zeroFields G).higgsIn φ i = 0 := by
  constructor <;> funext z μ <;>
    simp only [Fields.connectionIn, Fields.higgsIn, component, Pi.zero_apply] <;> split_ifs
  · rfl
  · rfl
  · refine (oneForm_apply (fun _ => (0 : Fin 4 → 𝔸)) _ ![(frame φ z μ : EuclideanSpace ℝ (Fin 4))]).trans ?_
    simp
  · rfl

/-- The trivial fields solve the equations. -/
theorem isSolution_zeroFields : IsSolution metric HalfSpace.orientation (zeroFields G) := by
  intro φ _ i z _ _ _
  obtain ⟨hA, hΦ⟩ := zeroFields_components (G := G) φ i
  rw [equations, hA, hΦ]
  simp [jetEquations, starTwo, divergence, jet]
  rfl

/-- The coordinate segment over a boundary point stays in the chart. -/
theorem eventually_mem_domain {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)} {z : Coord}
    (hz : z ∈ domain φ) (h3 : z 3 = 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), z + s • (Pi.single 3 1 : Coord) ∈ domain φ ∩ {w | 0 < w 3} := by
  obtain ⟨U, hU, hDU⟩ := exists_isOpen_domain_eq φ
  rw [hDU] at hz ⊢
  have hc : ContinuousAt (fun s : ℝ => z + s • (Pi.single 3 1 : Coord)) 0 := by fun_prop
  filter_upwards [nhdsWithin_le_nhds (hc.preimage_mem_nhds
    (by simpa using hU.mem_nhds hz.1)), self_mem_nhdsWithin] with s hs (hs' : 0 < s)
  exact ⟨⟨hs, by simp [h3, hs'.le]⟩, by simp [h3, hs']⟩

/-- A chart at the boundary point `0` has it at height `0`. -/
theorem coords_zero {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half) (hx : param chart 0 ∈ φ.source) :
    coords φ (param chart 0) 3 = 0 := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (nonneg_of_mem_domain (coords_mem_domain hx))
  have hp := (param_mem_interior_iff hφ (coords_mem_domain hx)).2 h
  rw [param_coords hx, param_mem_interior_iff chart_mem_maximalAtlas (mem_domain_chart.2 le_rfl)]
    at hp
  exact lt_irrefl (0 : ℝ) hp

/-- The limit at the boundary that a pole prescribes. -/
theorem tendsto_of_bound {ε C : ℝ} (hε : 0 < ε) {f : ℝ → 𝔸} {w : 𝔸}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖f s - s⁻¹ • w‖ ≤ C * s ^ (ε - 1)) :
    Tendsto (fun s => s • f s) (𝓝[>] 0) (𝓝 w) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun s : ℝ => C * s ^ ε) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_rpow_const hε.le).tendsto 0).const_mul C
    rw [Real.zero_rpow hε.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [h, self_mem_nhdsWithin] with s hs (hpos : 0 < s)
  have e : s • f s - w = s • (f s - s⁻¹ • w) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [e, norm_smul, Real.norm_of_nonneg hpos.le]
  refine (mul_le_mul_of_nonneg_left hs hpos.le).trans_eq ?_
  rw [Real.rpow_sub hpos, Real.rpow_one]
  field_simp

/-- **Regular fields have no Nahm pole**: the zero fields have that of the zero triple alone. -/
theorem not_isNahmPole_zeroFields (ht : t ≠ 0) :
    ¬ IsNahmPole metric HalfSpace.orientation t (zeroFields G) := by
  rintro ⟨-, ε, hε, -, h⟩
  obtain ⟨φ, i, u, v, e, C, ⟨hx, hφ, -, -⟩, -, ⟨-, he⟩, hb, -⟩ := h _ param_zero_mem_boundary
  set z := coords φ (param chart 0) with hzdef
  have hz : z ∈ domain φ := coords_mem_domain hx
  have h3 : z 3 = 0 := coords_zero hφ.1 hx
  have hw : ∀ b : Fin 3, ∑ a, e (Fin.init z) a b • t a = 0 := by
    intro b
    have hlim : Tendsto (fun s : ℝ => s • (0 : 𝔸)) (𝓝[>] 0)
        (𝓝 (∑ a, e (Fin.init z) a b • t a)) := by
      refine tendsto_of_bound (C := C) hε ?_
      filter_upwards [eventually_mem_domain hz h3] with s hs
      have h := (hb _ hs.1 hs.2 b.castSucc).2
      have hi : Fin.init (z + s • (Pi.single 3 1 : Coord)) = Fin.init z := funext fun a => by
        simp [Fin.init, Pi.single_eq_of_ne (show a.castSucc ≠ (3 : Fin 4) from
          (Fin.castSucc_lt_last a).ne)]
      rw [(zeroFields_components φ i).2, Fin.snoc_castSucc, hi] at h
      simpa [h3] using h
    exact tendsto_nhds_unique hlim (by simp)
  refine ht (funext fun a => ?_)
  have hu : IsUnit (e (Fin.init z)).det := isUnit_iff_ne_zero.2 (he z hz).1.ne'
  have : ∑ b, (e (Fin.init z))⁻¹ b a • ∑ c, e (Fin.init z) c b • t c = t a := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, mul_comm ((e (Fin.init z))⁻¹ _ a), ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_apply]
    simp
  rw [← this]
  simp [hw]

section Orientation

/-- The Jacobian up to the boundary of the change from a chart to the standard one. -/
def jacobianWithin (φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)) (z : Coord) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν => fderivWithin ℝ (coords chart ∘ param φ) (domain φ) z (Pi.single μ 1) ν

variable {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)} {z : Coord}

/-- The change of coordinates is smooth up to the boundary. -/
theorem contDiffOn_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half) :
    ContDiffOn ℝ ∞ (coords chart ∘ param φ) (domain φ) :=
  (contDiffOn_coords_param hφ chart_mem_maximalAtlas).mono fun w hw =>
    ⟨hw, mem_source_chart (param φ w)⟩

/-- The coordinate vectors are given by the Jacobian. -/
theorem frame_eq_jacobianWithin (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half)
    (hz : z ∈ domain φ) (μ : Fin 4) :
    (frame φ z μ : EuclideanSpace ℝ (Fin 4)) =
      ∑ ν, jacobianWithin φ z μ ν • reorder (Pi.single ν 1) := by
  have hD : domain φ ∩ param φ ⁻¹' chart.source = domain φ :=
    inter_eq_left.2 fun w _ => mem_source_chart (param φ w)
  rw [frame_eq_sum hφ chart_mem_maximalAtlas hz (mem_source_chart _) μ, hD]
  exact Finset.sum_congr rfl fun ν _ => congrArg _
    (frame_chart (nonneg_of_mem_domain (coords_mem_domain (mem_source_chart _))) ν)

/-- In an oriented product chart of the flat metric the Jacobian at the boundary is a positive
block and `1`. -/
theorem jacobianWithin_boundary (hφ : IsOrientedChart HalfSpace.orientation φ)
    (hp : IsProductChart metric φ) (hz : z ∈ domain φ) (h3 : z 3 = 0) :
    0 < ((jacobianWithin φ z).submatrix Fin.castSucc Fin.castSucc).det ∧
      jacobianWithin φ z 3 3 = 1 ∧ (∀ a : Fin 3, jacobianWithin φ z a.castSucc 3 = 0) ∧
      ∀ a b : Fin 3, gram metric φ z a.castSucc b.castSucc =
        ∑ c : Fin 3, jacobianWithin φ z a.castSucc c.castSucc *
          jacobianWithin φ z b.castSucc c.castSucc := by
  set J := jacobianWithin φ z with hJdef
  have hgram : ∀ μ ν, gram metric φ z μ ν = ∑ κ, J μ κ * J ν κ := fun μ ν => by
    refine (Manifold.halfSpaceFlatMetric_inner 4 _ _ _).trans ?_
    rw [frame_eq_jacobianWithin hφ.1 hz, frame_eq_jacobianWithin hφ.1 hz]
    simp only [← map_smul, ← map_sum, inner_reorder]
    simp [Finset.sum_apply, Pi.single_apply, J]
  have hdet : 0 < J.det := by
    obtain ⟨b, hb, ho⟩ := hφ.2 z hz
    let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) := b
    have hd : 0 < HalfSpace.basis.det b' :=
      (Basis.orientation_eq_iff_det_pos HalfSpace.basis b').1
        (show b'.orientation = _ from ho).symm
    have hM : HalfSpace.basis.toMatrix b' = Jᵀ.submatrix (finCongr finrank_euclideanSpace_fin)
        (finCongr finrank_euclideanSpace_fin) := by
      ext i j
      rw [Basis.toMatrix_apply,
        show b' j = _ from (hb j).trans (frame_eq_jacobianWithin hφ.1 hz _)]
      simp [HalfSpace.basis, J, Matrix.transpose_apply, Pi.single_apply]
    rwa [Basis.det_apply, hM, Matrix.det_submatrix_equiv_self, Matrix.det_transpose] at hd
  -- the boundary goes to the boundary
  have hS : ContDiffOn ℝ ∞ (coords chart ∘ param φ) (domain φ) := contDiffOn_change hφ.1
  have hd : HasFDerivWithinAt (fun w => (coords chart ∘ param φ) w 3)
      ((ContinuousLinearMap.proj 3).comp (fderivWithin ℝ (coords chart ∘ param φ) (domain φ) z))
      (domain φ) z :=
    hasFDerivWithinAt_pi'.1 ((hS z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt 3
  have hS0 : ∀ w ∈ domain φ, w 3 = 0 → coords chart (param φ w) 3 = 0 := fun w hw hw3 =>
    le_antisymm (le_of_not_gt fun hlt => by
      have := (coords_param_pos_iff hφ.1 chart_mem_maximalAtlas hw (mem_source_chart _)).1 hlt
      rw [hw3] at this; exact lt_irrefl 0 this)
      (nonneg_of_mem_domain (coords_mem_domain (mem_source_chart _)))
  obtain ⟨U, hU, hDU⟩ := exists_isOpen_domain_eq φ
  have hzU : z ∈ U := by rw [hDU] at hz; exact hz.1
  have hJa : ∀ a : Fin 3, J a.castSucc 3 = 0 := fun a => by
    set line : ℝ → Coord := fun r => z + r • (Pi.single a.castSucc 1 : Coord) with hline
    have hl : HasDerivAt line (Pi.single a.castSucc 1) 0 := by
      simpa [hline] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single a.castSucc 1 : Coord)).const_add z
    have hlz : line 0 = z := by simp [hline]
    have hl3 : ∀ r, line r 3 = 0 := fun r => by
      simp [hline, h3, Pi.single_eq_of_ne (show (3 : Fin 4) ≠ a.castSucc from
        (Fin.castSucc_lt_last a).ne')]
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), line r ∈ domain φ := by
      filter_upwards [hl.continuousAt.preimage_mem_nhds (hU.mem_nhds (hlz ▸ hzU))] with r hr
      rw [hDU]
      exact ⟨hr, (hl3 r).ge⟩
    have h1 := (hd.congr_of_eventuallyEq EventuallyEq.rfl rfl)
    rw [← hlz] at h1
    have h2 := h1.comp_hasDerivAt (0 : ℝ) hl hev
    have h3' := h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun r hr => hS0 _ hr (hl3 r)))
    rw [hlz] at h3'
    exact h3'
  have hJnn : 0 ≤ J 3 3 := by
    set line : ℝ → Coord := fun r => z + r • (Pi.single 3 1 : Coord) with hline
    have hl : HasDerivAt line (Pi.single 3 1) 0 := by
      simpa [hline] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single 3 1 : Coord)).const_add z
    have hlz : line 0 = z := by simp [hline]
    rw [← hlz] at hd
    have h1 := hd.comp_hasDerivWithinAt (0 : ℝ) (s := line ⁻¹' domain φ) hl.hasDerivWithinAt
      fun _ hr => hr
    have hmem : line ⁻¹' domain φ ∈ 𝓝[>] (0 : ℝ) :=
      (eventually_mem_domain hz h3).mono fun r hr => hr.1
    have h1' := hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi |>.1
      (h1.mono_of_mem_nhdsWithin hmem)
    rw [hlz] at h1'
    refine ge_of_tendsto h1' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [slope_def_field, sub_zero]
    refine div_nonneg (sub_nonneg.2 ?_) hr.le
    show coords chart (param φ (line 0)) 3 ≤ coords chart (param φ (line r)) 3
    rw [hlz, hS0 z hz h3]
    exact nonneg_of_mem_domain (coords_mem_domain (mem_source_chart _))
  set B := J.submatrix Fin.castSucc Fin.castSucc with hBdef
  have hexp : J.det = J 3 3 * B.det := by
    rw [Matrix.det_succ_column J 3, Fin.sum_univ_four]
    have e0 : J 0 3 = 0 := hJa 0
    have e1 : J 1 3 = 0 := hJa 1
    have e2 : J 2 3 = 0 := hJa 2
    rw [e0, e1, e2]
    have hs : (3 : Fin 4).succAbove = Fin.castSucc := Fin.succAbove_last
    simp [hs, B]
    norm_num
  have hBdet : B.det ≠ 0 := fun h0 => by rw [hexp, h0, mul_zero] at hdet; exact lt_irrefl _ hdet
  have hp0 : ∀ c : Fin 3, J 3 c.castSucc = 0 := by
    have hmul : B.mulVec (fun c => J 3 c.castSucc) = 0 := funext fun a => by
      have := (hp.2.1 z hz).2 a
      rw [hgram, Fin.sum_univ_castSucc] at this
      simpa [Matrix.mulVec, dotProduct, B, hJa a] using this
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hBdet hmul)
  have h33 : J 3 3 = 1 := by
    have := (hp.2.1 z hz).1
    rw [hgram, Fin.sum_univ_castSucc] at this
    simp only [hp0, mul_zero, Finset.sum_const_zero, zero_add] at this
    exact (mul_self_eq_one_iff.1 this).resolve_right fun h => by
      have hlast : J 3 3 = -1 := h
      linarith
  refine ⟨?_, h33, hJa, fun a b => ?_⟩
  · rw [hexp, h33, one_mul] at hdet
    exact hdet
  · rw [hgram, Fin.sum_univ_castSucc]
    simp [hJa a, hJa b]

/-- Along the normal line at the boundary point `0` the height grows like the parameter. -/
theorem tendsto_height (hφ : IsOrientedChart HalfSpace.orientation φ) (hp : IsProductChart metric φ)
    (hx : param chart 0 ∈ φ.source) :
    Tendsto (fun s : ℝ => s * (coords chart (param φ (coords φ (param chart 0) +
      s • (Pi.single 3 1 : Coord))) 3)⁻¹) (𝓝[>] 0) (𝓝 1) := by
  set z := coords φ (param chart 0) with hzdef
  have hz : z ∈ domain φ := coords_mem_domain hx
  have h3 : z 3 = 0 := coords_zero hφ.1 hx
  have h33 := (jacobianWithin_boundary hφ hp hz h3).2.1
  set J := jacobianWithin φ z
  set line : ℝ → Coord := fun s => z + s • (Pi.single 3 1 : Coord) with hline
  have hlz : line 0 = z := by simp [hline]
  have hS := contDiffOn_change hφ.1
  have hd := hasFDerivWithinAt_pi'.1 ((hS z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt 3
  have hl : HasDerivAt line (Pi.single 3 1) 0 := by
    simpa [hline] using ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single 3 1 : Coord)).const_add z
  rw [← hlz] at hd
  have h1 := hd.comp_hasDerivWithinAt (0 : ℝ) (s := line ⁻¹' domain φ) hl.hasDerivWithinAt
    fun _ hr => hr
  have h1' := hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi |>.1
    (h1.mono_of_mem_nhdsWithin ((eventually_mem_domain hz h3).mono fun r hr => hr.1))
  rw [hlz] at h1'
  have h1'' := h1'.inv₀ (show J 3 3 ≠ 0 by rw [h33]; exact one_ne_zero)
  rw [show ((ContinuousLinearMap.proj 3).comp (fderivWithin ℝ (coords chart ∘ param φ) (domain φ) z))
    (Pi.single 3 1) = J 3 3 from rfl, h33, inv_one] at h1''
  refine h1''.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have h0' : coords chart (param φ z) 3 = 0 := by
    rw [hzdef, param_coords hx, coords_param (mem_domain_chart.2 le_rfl)]
    rfl
  rw [slope_def_field, sub_zero]
  show ((coords chart (param φ (line s)) 3 - coords chart (param φ (line 0)) 3) / s)⁻¹ = _
  rw [hlz, h0', sub_zero, inv_div, div_eq_mul_inv]

/-- A matrix acting on a triple. -/
def act (M : Matrix (Fin 3) (Fin 3) ℝ) (T : Fin 3 → 𝔸) (b : Fin 3) : 𝔸 := ∑ a, M b a • T a

/-- The action is one. -/
theorem act_mul (M N : Matrix (Fin 3) (Fin 3) ℝ) (T : Fin 3 → 𝔸) :
    act (M * N) T = act M (act N T) := by
  funext b
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The commutator of two combinations of a triple with the relations is their cross product. -/
theorem commutator_act {T : Fin 3 → 𝔸} (h0 : T 0 * T 1 - T 1 * T 0 = T 2)
    (h1 : T 1 * T 2 - T 2 * T 1 = T 0) (h2 : T 2 * T 0 - T 0 * T 2 = T 1)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    act Q T 0 * act Q T 1 - act Q T 1 * act Q T 0 = act (Q.adjugateᵀ) T 2 := by
  have e : act Q T 0 * act Q T 1 - act Q T 1 * act Q T 0 =
      (Q 0 1 * Q 1 2 - Q 0 2 * Q 1 1) • (T 1 * T 2 - T 2 * T 1) +
      (Q 0 2 * Q 1 0 - Q 0 0 * Q 1 2) • (T 2 * T 0 - T 0 * T 2) +
      (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) • (T 0 * T 1 - T 1 * T 0) := by
    simp only [act, Fin.sum_univ_three, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    module
  rw [e, h0, h1, h2]
  simp [act, Fin.sum_univ_three, Matrix.adjugate_fin_three]
  module

/-- A rotation cannot be replaced by a reflection: a negative orthogonal image of a triple with
the relations does not satisfy them, unless it is zero. -/
theorem eq_zero_of_act_reflection {T s : Fin 3 → 𝔸} (h0 : T 0 * T 1 - T 1 * T 0 = T 2)
    (h1 : T 1 * T 2 - T 2 * T 1 = T 0) (h2 : T 2 * T 0 - T 0 * T 2 = T 1)
    (hs : s 0 * s 1 - s 1 * s 0 = s 2) {Q : Matrix (Fin 3) (Fin 3) ℝ} (horth : Q * Qᵀ = 1)
    (hneg : Q.det < 0) (hst : s = act Q T) : s 2 = 0 := by
  have hsq : Q.det * Q.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det horth
  have hd : Q.det = -1 := (mul_self_eq_one_iff.1 hsq).resolve_left fun h => by linarith
  have hadj : Q.adjugate = -Qᵀ := by
    have h : Q.adjugate * (Q * Qᵀ) = -Qᵀ := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hd]
      simp
    rwa [horth, Matrix.mul_one] at h
  have h := commutator_act h0 h1 h2 Q
  rw [← hst, hs, hadj, Matrix.transpose_neg, Matrix.transpose_transpose] at h
  have h' : s 2 = -s 2 := by
    refine h.trans ?_
    rw [hst]
    simp [act]
  have h'' : (2 : ℝ) • s 2 = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h'
  exact (smul_eq_zero.1 h'').resolve_left two_ne_zero

/-- **The pole determines the triple up to a rotation and a gauge**: if the model fields of `t'`
have the Nahm pole of `t`, then `t` is a rotated conjugate of `t'`. -/
theorem exists_rotation_of_isNahmPole {t' : Fin 3 → 𝔸}
    {ht' : ∀ a, t' a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)}
    (h : IsNahmPole metric HalfSpace.orientation t (poleFields t' ht')) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (g g' : 𝔸), Q * Qᵀ = 1 ∧ 0 < Q.det ∧ (g ∈ G ∧ g' ∈ G) ∧
      g * g' = 1 ∧ g' * g = 1 ∧ t = act Q fun a => g' * t' a * g := by
  obtain ⟨-, ε, hε, -, h⟩ := h
  obtain ⟨φ, i, u, v, e, C, ⟨hx, hφ, hp, -⟩, ⟨hu, hv, huv⟩, ⟨-, he⟩, hb, -⟩ :=
    h _ param_zero_mem_boundary
  set z := coords φ (param chart 0) with hzdef
  have hz : z ∈ domain φ := coords_mem_domain hx
  have h3 : z 3 = 0 := coords_zero hφ.1 hx
  obtain ⟨hBdet, h33, hJa, hgram⟩ := jacobianWithin_boundary hφ hp hz h3
  set J := jacobianWithin φ z
  set E := e (Fin.init z)
  set line : ℝ → Coord := fun s => z + s • (Pi.single 3 1 : Coord) with hline
  have hlz : line 0 = z := by simp [hline]
  have hlt : Tendsto line (𝓝[>] 0) (𝓝[domain φ] z) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, (eventually_mem_domain hz h3).mono fun s hs => hs.1⟩
    have hc : Continuous line := by fun_prop
    exact hlz ▸ hc.continuousAt.mono_left nhdsWithin_le_nhds
  have hS := contDiffOn_change hφ.1
  have hJc : ∀ μ ν, Tendsto (fun s => jacobianWithin φ (line s) μ ν) (𝓝[>] 0) (𝓝 (J μ ν)) :=
    fun μ ν => by
    have hc := ((continuous_apply ν).comp_continuousOn ((hS.continuousOn_fderivWithin
      (uniqueDiffOn_domain φ) (by simp)).clm_apply (continuousOn_const (c := (Pi.single μ 1 : Coord)))))
    exact (hc z hz).tendsto.comp hlt
  have hrat := tendsto_height hφ hp hx
  set T : Fin 3 → 𝔸 := fun a => v z * t' a * u z
  have hlim : ∀ b : Fin 3, act Eᵀ t b = act (J.submatrix Fin.castSucc Fin.castSucc) T b := by
    intro b
    have hw : Tendsto (fun s => s • (v (line s) * (poleFields t' ht').higgsIn φ i (line s)
        b.castSucc * u (line s))) (𝓝[>] 0) (𝓝 (act Eᵀ t b)) := by
      refine tendsto_of_bound (C := C) hε ?_
      filter_upwards [eventually_mem_domain hz h3] with s hs
      have h := (hb _ hs.1 hs.2 b.castSucc).2
      have hi : Fin.init (line s) = Fin.init z := funext fun a => by
        simp [hline, Fin.init, Pi.single_eq_of_ne (show a.castSucc ≠ (3 : Fin 4) from
          (Fin.castSucc_lt_last a).ne)]
      rw [Fin.snoc_castSucc, hi] at h
      simpa [hline, h3, act, E] using h
    have hev : (fun s => ∑ ν, (jacobianWithin φ (line s) b.castSucc ν *
        (s * (coords chart (param φ (line s)) 3)⁻¹)) •
          (v (line s) * (Fin.snoc t' 0 : Fin 4 → 𝔸) ν * u (line s))) =ᶠ[𝓝[>] 0]
        fun s => s • (v (line s) * (poleFields t' ht').higgsIn φ i
          (line s) b.castSucc * u (line s)) := by
      filter_upwards [eventually_mem_domain hz h3] with s hs
      have hpos' : 0 < coords chart (param φ (line s)) 3 :=
        (coords_param_pos_iff hφ.1 chart_mem_maximalAtlas hs.1 trivial).2 hs.2
      have hc : (poleFields t' ht').higgsIn φ i (line s)
          b.castSucc = ∑ ν, jacobianWithin φ (line s) b.castSucc ν •
            ((coords chart (param φ (line s)) 3)⁻¹ • (Fin.snoc t' 0 : Fin 4 → 𝔸) ν) := by
        refine (component_eq_sum _ hφ.1 chart_mem_maximalAtlas hs.1 hs.2 trivial _).trans
          (Finset.sum_congr rfl fun ν _ => ?_)
        rw [show domain φ ∩ param φ ⁻¹' chart.source = domain φ from
          inter_eq_left.2 fun w _ => mem_source_chart (param φ w)]
        exact congrArg _ (higgsIn_poleFields (t := t') hpos' i ν)
      rw [hc]
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, mul_smul_comm, smul_mul_assoc,
        smul_smul]
      exact Finset.sum_congr rfl fun ν _ => by ring_nf
    have hR := (tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun ν _ =>
      (((hJc b.castSucc ν).mul hrat).smul ((((hv z hz).continuousWithinAt.tendsto.comp hlt).mul
        (tendsto_const_nhds (x := (Fin.snoc t' 0 : Fin 4 → 𝔸) ν))).mul
          ((hu z hz).continuousWithinAt.tendsto.comp hlt)))).congr' hev
    rw [tendsto_nhds_unique hw hR, Fin.sum_univ_castSucc]
    simp [act, T, hJa b]
  have hEd : IsUnit E.det := isUnit_iff_ne_zero.2 (he z hz).1.ne'
  set M : Matrix (Fin 3) (Fin 3) ℝ := J.submatrix Fin.castSucc Fin.castSucc with hMdef
  have hMM : M * Mᵀ = Eᵀ * E := by
    rw [(he z hz).2]
    ext a b
    simp [M, Matrix.mul_apply, hgram a b]
  have hEt : IsUnit Eᵀ.det := by rwa [Matrix.det_transpose]
  refine ⟨Eᵀ⁻¹ * M, u z, v z, ?_, ?_, ⟨(huv z hz).1, (huv z hz).2.1⟩, (huv z hz).2.2.1,
    (huv z hz).2.2.2, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc M, hMM, Matrix.mul_assoc Eᵀ,
      Matrix.mul_nonsing_inv _ hEd, Matrix.mul_one, Matrix.nonsing_inv_mul _ hEt]
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_transpose, Ring.inverse_eq_inv']
    exact mul_pos (inv_pos.2 (he z hz).1) hBdet
  · rw [act_mul, ← funext hlim, ← act_mul, Matrix.nonsing_inv_mul _ hEt]
    funext a
    simp [act, Matrix.one_apply]

omit [NormedAlgebra ℝ 𝔸] in
/-- Conjugates of a triple with the relations have them. -/
theorem commutator_conj {g g' : 𝔸} (hg : g * g' = 1) {a b c : 𝔸} (h : a * b - b * a = c) :
    g' * a * g * (g' * b * g) - g' * b * g * (g' * a * g) = g' * c * g := by
  have e : ∀ x y : 𝔸, g' * x * g * (g' * y * g) = g' * (x * y) * g := fun x y => by
    simp only [mul_assoc]
    rw [← mul_assoc g g', hg, one_mul]
  rw [e, e, ← h, mul_sub, sub_mul]

/-- **The sign of the pole is fixed**: with the opposite sign the model has no Nahm pole of `t`. -/
theorem not_isNahmPole_neg (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (h0 : t 0 * t 1 - t 1 * t 0 = t 2) (h1 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h2 : t 2 * t 0 - t 0 * t 2 = t 1) (hne : t 2 ≠ 0) :
    ¬ IsNahmPole metric HalfSpace.orientation t
      (poleFields (-t) fun a => Submodule.neg_mem _ (ht a)) := by
  intro h
  obtain ⟨Q, g, g', horth, hQ, -, hg, -, hst⟩ := exists_rotation_of_isNahmPole h
  refine hne (eq_zero_of_act_reflection (Q := -Q) (T := fun a => g' * t a * g) (commutator_conj (g' := g') hg h0)
    (commutator_conj hg h1) (commutator_conj hg h2) h0
    (by rw [Matrix.transpose_neg, neg_mul_neg, horth]) ?_ (hst.trans ?_))
  · rw [Matrix.det_neg]
    simpa [pow_succ] using hQ
  · funext b
    simp [act]

/-- **The size of the pole is fixed**: stretched in one direction it is not the Nahm pole of
`t`. -/
theorem not_isNahmPole_stretched (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (h0 : t 0 * t 1 - t 1 * t 0 = t 2) (h1 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h2 : t 2 * t 0 - t 0 * t 2 = t 1) (hne : t 2 ≠ 0) :
    ¬ IsNahmPole metric HalfSpace.orientation t
      (poleFields (fun a => (if a = 0 then (2 : ℝ) else 1) • t a)
        fun a => Submodule.smul_mem _ _ (ht a)) := by
  intro h
  obtain ⟨Q, g, g', horth, hQ, -, hg, hg', hst⟩ := exists_rotation_of_isNahmPole h
  set T : Fin 3 → 𝔸 := fun a => g' * t a * g with hTdef
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun a => if a = 0 then 2 else 1 with hD
  have hDt : t = act (Q * D) T := by
    rw [act_mul]
    refine hst.trans (congrArg (act Q) (funext fun a => ?_))
    simp [act, D, T, Matrix.diagonal_apply]
  have hdet : Q.det = 1 := by
    have hsq : Q.det * Q.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det horth
    exact (mul_self_eq_one_iff.1 hsq).resolve_right fun h => by linarith
  have hadj : Q.adjugate = Qᵀ := by
    have h : Q.adjugate * (Q * Qᵀ) = Qᵀ := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hdet]
      simp
    rwa [horth, Matrix.mul_one] at h
  have hDadj : D.adjugateᵀ = Matrix.diagonal fun a => if a = 0 then 1 else 2 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [D]
  have hz := commutator_act (T := T) (commutator_conj (g' := g') hg h0) (commutator_conj hg h1)
    (commutator_conj hg h2) (Q * D)
  rw [← hDt, h0, Matrix.adjugate_mul_distrib, Matrix.transpose_mul, hadj,
    Matrix.transpose_transpose, hDadj] at hz
  -- cyclically permuted rows give the other two equations
  have hrow : ∀ σ : Fin 3 → Fin 3, σ = (fun i => i + 1) ∨ σ = (fun i => i + 2) →
      t (σ 2) = act (Q * Matrix.diagonal fun a => if a = 0 then 1 else 2) T (σ 2) := by
    intro σ hσ
    have hQ' : ((Q * D).submatrix σ id).adjugateᵀ 2 =
        (Q * D).adjugateᵀ (σ 2) := by
      funext a
      rcases hσ with rfl | rfl <;> fin_cases a <;>
        simp [Matrix.adjugate_fin_three] <;> ring
    have hm := commutator_act (T := T) (commutator_conj (g' := g') hg h0) (commutator_conj hg h1)
      (commutator_conj hg h2) ((Q * D).submatrix σ id)
    have hact : ∀ b, act ((Q * D).submatrix σ id) T b = t (σ b) := fun b => by
      rw [hDt]; simp [act, T]
    rw [hact, hact] at hm
    have hrel : t (σ 0) * t (σ 1) - t (σ 1) * t (σ 0) = t (σ 2) := by
      rcases hσ with rfl | rfl
      · simpa using h1
      · simpa using h2
    refine (hrel.symm.trans hm).trans ?_
    simp only [act, hQ']
    rw [Matrix.adjugate_mul_distrib, Matrix.transpose_mul, hadj, Matrix.transpose_transpose, hDadj]
  have h2t : act (Q * Matrix.diagonal fun a => if a = 0 then 1 else 2) T =
      act (Q * D) T := by
    rw [← hDt]
    funext b
    fin_cases b
    · simpa using (hrow _ (Or.inl rfl)).symm
    · simpa using (hrow _ (Or.inr rfl)).symm
    · exact hz.symm
  have hQu : Qᵀ * Q = 1 := mul_eq_one_comm.1 horth
  have hkey := congrArg (act Qᵀ) h2t
  rw [← act_mul, ← act_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQu, Matrix.one_mul,
    Matrix.one_mul] at hkey
  have hT2 := congrFun hkey 2
  simp [act, D, Matrix.diagonal_apply, two_smul] at hT2
  have : g * (g' * t 2 * g) * g' = t 2 := by
    simp only [← mul_assoc, hg, one_mul]
    rw [mul_assoc, hg, mul_one]
  exact hne (by rw [← this, show g' * t 2 * g = 0 from hT2, mul_zero, zero_mul])

end Orientation

/-- **The orientation matters**: with the reversed one the model is no solution. -/
theorem not_isSolution_reversed (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (h0 : t 0 * t 1 - t 1 * t 0 = t 2) (hne : t 2 ≠ 0) :
    ¬ IsSolution metric (-HalfSpace.orientation) (poleFields t ht) := by
  intro h
  set z : Coord := Pi.single 3 1 with hzdef
  have h3 : z 3 = 1 := by simp [hzdef]
  have hD : z ∈ domain reflectionChart := mem_domain_reflectionChart (by rw [h3]; norm_num)
  have e := congrFun (congrFun (congrArg Prod.fst (h _ isOrientedChart_reflectionChart PUnit.unit z
    hD (by rw [h3]; norm_num) trivial)) 0) 1
  have hsgn : ∀ μ : Fin 4, reflection (reorder (Pi.single μ 1)) =
      (if μ = 0 then (-1 : ℝ) else 1) • reorder (Pi.single μ 1) := fun μ => by
    ext j
    rw [reflection_apply]
    simp [reorder_single]
    fin_cases μ <;> fin_cases j <;> simp
  have hg : gram metric reflectionChart =ᶠ[𝓝[domain reflectionChart] z] fun _ => 1 := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    ext μ ν
    refine (Manifold.halfSpaceFlatMetric_inner 4 _ _ _).trans ?_
    rw [frame_reflectionChart (nonneg_of_mem_domain hw), frame_reflectionChart
      (nonneg_of_mem_domain hw), hsgn, hsgn, real_inner_smul_left, real_inner_smul_right,
      inner_reorder]
    by_cases hμν : μ = ν
    · subst hμν; simp [Pi.single_apply]; split_ifs <;> norm_num
    · simp [Pi.single_apply, hμν, Ne.symm hμν]
  have hgz := hg.self_of_nhdsWithin hD
  have hc : ∀ w : Coord, 0 < w 3 → ∀ μ, (poleFields t ht).higgsIn reflectionChart PUnit.unit w μ =
      (w 3)⁻¹ • (if μ = 0 then (-1 : ℝ) else 1) • (Fin.snoc t 0 : Fin 4 → 𝔸) μ := by
    intro w hw μ
    have hm : param reflectionChart w ∈ interiorOpens Half := (param_mem_interior_iff
      reflectionChart_mem (mem_domain_reflectionChart hw.le)).2 hw
    simp only [Fields.higgsIn, component]
    rw [dif_pos hm]
    refine (oneForm_apply (poleComponents t) _
      ![(frame reflectionChart w μ : EuclideanSpace ℝ (Fin 4))]).trans ?_
    have hfr : (![(frame reflectionChart w μ : EuclideanSpace ℝ (Fin 4))] : Fin 1 → _) 0 =
        (if μ = 0 then (-1 : ℝ) else 1) • reorder (Pi.single μ 1) :=
      (frame_reflectionChart hw.le μ).trans (hsgn μ)
    refine (congrArg (fun x : EuclideanSpace ℝ (Fin 4) => ∑ ν, reorder.symm x ν •
      poleComponents t (position ⟨param reflectionChart w, hm⟩) ν) hfr).trans ?_
    have hp : position ⟨param reflectionChart w, hm⟩ 3 = w 3 := by
      show (reorder.symm (param reflectionChart w).1) 3 = w 3
      rw [coe_param_reflectionChart hw.le, ← reorder_apply_zero (reorder.symm _),
        ContinuousLinearEquiv.apply_symm_apply, reflection_apply, if_neg (by decide),
        reorder_apply_zero]
    by_cases hμ : μ = 0 <;> simp [poleComponents, hp, hμ, Pi.single_apply, smul_smul]
  have hj : jet ((poleFields t ht).higgsIn reflectionChart PUnit.unit) z =
      KapustinWitten.Sanity.poleJet ![-t 0, t 1, t 2] 1 := by
    refine Prod.ext (funext fun ν => ?_) (funext₂ fun μ ν => ?_)
    · show (poleFields t ht).higgsIn reflectionChart PUnit.unit z ν = _
      rw [hc z (by rw [h3]; norm_num), h3]
      fin_cases ν <;> simp [KapustinWitten.Sanity.poleJet, Fin.snoc, Fin.castLT]
    · have hev : (fun w => (poleFields t ht).higgsIn reflectionChart PUnit.unit w ν) =ᶠ[𝓝 z]
          fun w => (w 3)⁻¹ • (if ν = 0 then (-1 : ℝ) else 1) • (Fin.snoc t 0 : Fin 4 → 𝔸) ν :=
        eventuallyEq_of_mem ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds
          (show (0 : ℝ) < z 3 by rw [h3]; norm_num)) fun w hw => hc w hw ν
      have hd : HasFDerivAt (fun w : Coord => (w 3)⁻¹) (-(((z 3) ^ 2)⁻¹) •
          (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ)) z :=
        (hasDerivAt_inv (by rw [h3]; norm_num)).comp_hasFDerivAt z
          (hasFDerivAt_apply (𝕜 := ℝ) (i := (3 : Fin 4)) z)
      simp only [jet]
      rw [hev.fderiv_eq, (hd.smul_const _).fderiv, h3]
      fin_cases μ <;> fin_cases ν <;>
        simp [KapustinWitten.Sanity.poleJet, Fin.snoc, Fin.castLT]
  have hA : jet ((poleFields t ht).connectionIn reflectionChart PUnit.unit) z = 0 := by
    rw [show (poleFields t ht).connectionIn reflectionChart PUnit.unit = 0 from
      connectionIn_poleFields _ _]
    refine Prod.ext rfl (funext₂ fun μ ν => ?_)
    simp [jet]
  have hdiv : divCoeff (gram metric reflectionChart) (domain reflectionChart) z = 0 := by
    funext ν
    simp only [divCoeff, Pi.zero_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun μ _ => ?_)
    have he : (fun w => Real.sqrt (gram metric reflectionChart w).det *
        (gram metric reflectionChart w)⁻¹ μ ν) =ᶠ[𝓝[domain reflectionChart] z]
        fun _ => Real.sqrt (1 : Matrix (Fin 4) (Fin 4) ℝ).det *
          (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ μ ν := hg.mono fun w hw => by simp only [hw]
    rw [he.fderivWithin_eq_of_mem hD]
    simp
  simp only [equations] at e
  rw [hgz, hdiv, hA, hj, (KapustinWitten.Sanity.equations_pole _ _).2.1] at e
  simp at e
  have : (2 : ℝ) • t 2 = 0 := by
    rw [two_smul]
    linear_combination (norm := abel) e - h0
  exact hne ((smul_eq_zero.1 this).resolve_left two_ne_zero)

/-- **The sign matters**: with the opposite sign the model is no solution. -/
theorem not_isSolution_neg (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (h0 : t 0 * t 1 - t 1 * t 0 = t 2) (hne : t 2 ≠ 0) :
    ¬ IsSolution metric HalfSpace.orientation
      (poleFields (-t) fun a => Submodule.neg_mem _ (ht a)) := by
  intro h
  have hz : (0 : ℝ) < (Pi.single 3 1 : Coord) 3 := by simp
  have e := congrFun (congrFun (congrArg Prod.fst (h _ isOrientedChart_chart PUnit.unit _
    (mem_domain_chart.2 hz.le) hz trivial)) 0) 1
  simp only [equations] at e
  rw [gram_chart hz.le, divCoeff_chart hz.le,
    show jet ((poleFields (-t) _).higgsIn chart PUnit.unit) _ = _ from jet_poleFields hz PUnit.unit,
    show jet ((poleFields (-t) _).connectionIn chart PUnit.unit) _ = 0 from ?_,
    (KapustinWitten.Sanity.equations_pole _ _).2.1] at e
  · simp [h0] at e
    have : (2 : ℝ) • t 2 = 0 := by
      rw [two_smul]
      linear_combination (norm := abel) -e
    exact hne ((smul_eq_zero.1 this).resolve_left two_ne_zero)
  · rw [show (poleFields (-t) _).connectionIn chart PUnit.unit = 0 from connectionIn_poleFields _ _]
    refine Prod.ext rfl (funext₂ fun μ ν => ?_)
    simp [jet]

/-! ### The second equation and the bound on the connection -/

section Linear

/-- The components `x⁰ a dx⁰`. -/
def linearComponents (a : 𝔸) (z : Coord) (μ : Fin 4) : 𝔸 := z 0 • (Pi.single 0 a : Fin 4 → 𝔸) μ

/-- They are smooth. -/
theorem contDiff_linearComponents (a : 𝔸) : ContDiff ℝ ∞ (linearComponents a) :=
  contDiff_pi.2 fun _ => (contDiff_apply ℝ ℝ (0 : Fin 4)).smul contDiff_const

/-- They lie in the span of the Lie algebra when `a` does. -/
theorem linearComponents_mem {a : 𝔸} (hmem : a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (z : Coord)
    (μ : Fin 4) : linearComponents a z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  refine Submodule.smul_mem _ _ ?_
  by_cases h : μ = 0
  · subst h; simpa using hmem
  · simp [h]

/-- The fields `A = 0`, `Φ = x⁰ a dx⁰`. -/
def linearFields {a : 𝔸} (hmem : a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) : Fields (bundle G) :=
  fields (linearComponents a) (contDiff_linearComponents a).contDiffOn (linearComponents_mem hmem)

/-- **`d_A ⋆ φ = 0` is one of the equations**: `A = 0`, `Φ = x⁰ a dx⁰` satisfy the first equation
alone. -/
theorem not_isSolution_linear {a : 𝔸} (hmem : a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (ha : a ≠ 0) :
    ¬ IsSolution metric HalfSpace.orientation (linearFields hmem) := by
  intro h
  set z : Coord := Pi.single 3 1 with hzdef
  have hpos : (0 : ℝ) < z 3 := by simp [hzdef]
  have e := congrArg Prod.snd
    (h _ isOrientedChart_chart PUnit.unit z (mem_domain_chart.2 hpos.le) hpos trivial)
  simp only [equations] at e
  rw [gram_chart hpos.le, divCoeff_chart hpos.le] at e
  simp only [jetEquations, divergence, jet] at e
  rw [show (linearFields hmem).connectionIn chart PUnit.unit z = 0 from connectionIn_fields,
    show (linearFields hmem).higgsIn chart PUnit.unit z = linearComponents a z from
      higgsIn_fields hpos] at e
  have hev : ∀ ν, (fun v => (linearFields hmem).higgsIn chart PUnit.unit v ν) =ᶠ[𝓝 z]
      fun v => linearComponents a v ν := fun ν =>
    eventuallyEq_of_mem ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hpos)
      fun v hv => congrFun (higgsIn_fields hv) ν
  have hd : fderiv ℝ (fun v => linearComponents a v 0) z (Pi.single 0 1) = a := by
    simp only [linearComponents, Pi.single_eq_same]
    rw [((hasFDerivAt_apply (𝕜 := ℝ) (i := (0 : Fin 4)) z).smul_const a).fderiv]
    simp
  have hd' : ∀ μ : Fin 4, μ ≠ 0 → fderiv ℝ (fun v => linearComponents a v μ) z = 0 := fun μ hμ => by
    simp [linearComponents, Pi.single_eq_of_ne hμ]
  simp [Fin.sum_univ_four, Matrix.one_apply, (hev _).fderiv_eq, hd, hd'] at e
  exact ha e

end Linear

section Warped

/-- The warped metric `dy² + e^y dx²`. -/
def warped :=
  Manifold.halfSpaceWeightedMetric (n := 4) (B := Manifold.tangentialForm 4) one_pos
    Manifold.tangentialForm_symm_nonneg.1 Manifold.tangentialForm_symm_nonneg.2
    Manifold.exp_sub_one_props.1 Manifold.exp_sub_one_props.2

/-- Its Gram matrix in the standard chart. -/
theorem gram_warped {z : Coord} (hz : 0 ≤ z 3) :
    gram warped chart z =
      Matrix.diagonal ![Real.exp (z 3), Real.exp (z 3), Real.exp (z 3), 1] := by
  ext μ ν
  rw [gram_chart_apply _ hz, warped, Manifold.halfSpaceWeightedMetric_inner,
    Manifold.tangentialForm_apply, inner_reorder, reorder_apply_zero, reorder_apply_zero,
    Fin.sum_univ_four]
  have hy : (param chart z).1 0 = z 3 := by
    rw [← coords_chart_three, coords_param (mem_domain_chart.2 hz)]
  fin_cases μ <;> fin_cases ν <;> simp [hy]

/-- **The divergence is that of the Levi-Civita connection**: on `dy² + e^y dx²`, where the volume
grows like `e^{3y/2}`, the constant one-form `a dy` has `d_A ⋆ φ = (3/2) a` times the volume. -/
theorem equations_warped_divergence {a : 𝔸}
    (F : Fields (bundle G)) (hA : ∀ z, F.connectionIn chart PUnit.unit z = 0)
    (hΦ : ∀ z : Coord, 0 < z 3 → F.higgsIn chart PUnit.unit z = Pi.single 3 a) :
    (equations warped F chart PUnit.unit (Pi.single 3 1)).2 = (3 / 2 : ℝ) • a := by
  set z : Coord := Pi.single 3 1 with hzdef
  have hpos : (0 : ℝ) < z 3 := by simp [hzdef]
  set e : ℝ → ℝ := fun y => Real.exp (3 / 2 * y) with he
  have hpw : ∀ᶠ w in 𝓝 z, 0 < w 3 :=
    (isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hpos
  have hnhds : domain chart ∈ 𝓝 z := Filter.mem_of_superset hpw fun w hw =>
    mem_domain_chart.2 (show (0 : ℝ) < w 3 from hw).le
  have hdet : ∀ w : Coord, 0 ≤ w 3 → Real.sqrt (gram warped chart w).det = e (w 3) := by
    intro w hw
    rw [gram_warped hw, Matrix.det_diagonal, he, Real.sqrt_eq_iff_mul_self_eq
      (Finset.prod_nonneg fun i _ => by fin_cases i <;> simp [(Real.exp_pos _).le])
      (Real.exp_pos _).le, Fin.prod_univ_four, ← Real.exp_add]
    simp [← Real.exp_add]
    ring
  have hinv : ∀ w : Coord, 0 ≤ w 3 → (gram warped chart w)⁻¹ =
      Matrix.diagonal ![Real.exp (-w 3), Real.exp (-w 3), Real.exp (-w 3), 1] := by
    intro w hw
    refine Matrix.inv_eq_right_inv ?_
    rw [gram_warped hw, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [← Real.exp_add]
  have hd : HasFDerivAt (fun w : Coord => e (w 3))
      ((e (z 3) * (3 / 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) z := by
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) (i := (3 : Fin 4)) z).const_mul (3 / 2 : ℝ)).exp
    simpa [he, smul_smul] using h
  have hc : ∀ μ, fderivWithin ℝ (fun w => Real.sqrt (gram warped chart w).det *
      (gram warped chart w)⁻¹ μ 3) (domain chart) z (Pi.single μ 1) =
      if μ = 3 then e (z 3) * (3 / 2) else 0 := fun μ => by
    rw [fderivWithin_of_mem_nhds hnhds]
    by_cases hμ : μ = 3
    · subst hμ
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := fun w : Coord => Real.sqrt (gram warped chart w).det *
        (gram warped chart w)⁻¹ 3 3) (f := fun w => e (w 3)) (hpw.mono fun w hw => by
          simp [hdet w hw.le, hinv w hw.le]), hd.fderiv]
      simp
    · rw [Filter.EventuallyEq.fderiv_eq (f₁ := fun w : Coord => Real.sqrt (gram warped chart w).det *
        (gram warped chart w)⁻¹ μ 3) (f := fun _ => (0 : ℝ)) (hpw.mono fun w hw => by
          simp [hinv w hw.le, Matrix.diagonal_apply_ne _ hμ])]
      simp [hμ]
  have hcoef : divCoeff (gram warped chart) (domain chart) z 3 = 3 / 2 := by
    simp only [divCoeff, hc, hdet z hpos.le, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
  have hΦd : ∀ μ ν, fderiv ℝ (fun w => F.higgsIn chart PUnit.unit w ν) z (Pi.single μ 1) = 0 :=
    fun μ ν => by
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := fun w => F.higgsIn chart PUnit.unit w ν)
        (f := fun _ => (Pi.single 3 a : Fin 4 → 𝔸) ν)
        (hpw.mono fun w hw => congrFun (hΦ w hw) ν)]
      simp
  simp only [equations, jetEquations, divergence, jet, hA z, hΦ z hpos, hΦd]
  simp [Fin.sum_univ_four, hcoef]

/-- Such fields exist. -/
theorem exists_fields_warped {a : 𝔸} (hmem : a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    ∃ F : Fields (bundle G), (equations warped F chart PUnit.unit (Pi.single 3 1)).2 =
      (3 / 2 : ℝ) • a :=
  ⟨_, equations_warped_divergence
    (fields (fun _ => Pi.single 3 a) contDiffOn_const fun _ μ => by
      rcases eq_or_ne μ 3 with rfl | hμ
      · simpa using hmem
      · simp [hμ])
    (fun _ => connectionIn_fields) fun _ h => higgsIn_fields h⟩

end Warped

section Connection

/-- The components `a dy / y`. -/
def normalComponents (a : 𝔸) (z : Coord) (μ : Fin 4) : 𝔸 :=
  (z 3)⁻¹ • (Pi.single 3 a : Fin 4 → 𝔸) μ

/-- They are smooth where `y > 0`. -/
theorem contDiffOn_normalComponents (a : 𝔸) :
    ContDiffOn ℝ ∞ (normalComponents a) {z : Coord | 0 < z 3} :=
  contDiffOn_pi.2 fun _ => (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn).inv
    fun _ h => ne_of_gt h).smul contDiffOn_const

/-- Every element is in the Lie algebra of the whole algebra. -/
theorem mem_lieAlgebra_top (x : 𝔸) : x ∈ Gauge.lieAlgebra (⊤ : Submonoid 𝔸) := fun _ => trivial

/-- The fields with connection `a dy / y` and one-form zero. -/
def singularConnection (a : 𝔸) : Fields (bundle (⊤ : Submonoid 𝔸)) where
  connection :=
    { form := fun _ => oneForm (normalComponents a)
      smoothOn := fun _ x₀ => (contDiffOn_formInChartB_oneForm (contDiffOn_normalComponents a)
        x₀).mono inter_subset_left
      mem_lieAlgebra := fun _ _ _ _ => mem_lieAlgebra_top _
      form_eq_zero := fun _ _ h => (h trivial).elim
      compatible := fun _ _ x _ v => by
        simp only [interiorBundle, bundle, mfderiv_const, one_mul, mul_one]
        exact (add_zero _).symm }
  higgs := (fields (G := (⊤ : Submonoid 𝔸)) (fun _ => 0) contDiffOn_const
    fun _ _ => Submodule.zero_mem _).higgs

/-- A point on the normal line in an oriented product chart, with the convergences there. -/
theorem normal_component {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)}
    (hφ : IsOrientedChart HalfSpace.orientation φ) (hp : IsProductChart metric φ)
    (hx : param chart 0 ∈ φ.source) {f : Coord → Fin 4 → 𝔸} {r : ℝ → ℝ} {a : 𝔸}
    (hf : ContDiffOn ℝ ∞ f {z | 0 < z 3})
    (hfr : ∀ z : Coord, 0 < z 3 → ∀ μ, f z μ = r (z 3) • (Pi.single 3 a : Fin 4 → 𝔸) μ) :
    Tendsto (fun s : ℝ => coords φ (param chart 0) + s • (Pi.single 3 1 : Coord)) (𝓝[>] 0)
        (𝓝[domain φ ∩ {w | 0 < w 3}] coords φ (param chart 0)) ∧
      Tendsto (fun s : ℝ => jacobianWithin φ
        (coords φ (param chart 0) + s • (Pi.single 3 1 : Coord)) 3 3) (𝓝[>] 0) (𝓝 1) ∧
      (fun s : ℝ => component φ (oneForm f)
          (coords φ (param chart 0) + s • (Pi.single 3 1 : Coord)) 3) =ᶠ[𝓝[>] 0] fun s =>
        (jacobianWithin φ (coords φ (param chart 0) + s • (Pi.single 3 1 : Coord)) 3 3 *
          r (coords chart (param φ (coords φ (param chart 0) +
            s • (Pi.single 3 1 : Coord))) 3)) • a := by
  set z := coords φ (param chart 0) with hzdef
  have hz : z ∈ domain φ := coords_mem_domain hx
  have h3 : z 3 = 0 := coords_zero hφ.1 hx
  obtain ⟨-, h33, -, -⟩ := jacobianWithin_boundary hφ hp hz h3
  set line : ℝ → Coord := fun s => z + s • (Pi.single 3 1 : Coord) with hline
  have hlz : line 0 = z := by simp [hline]
  have hlt : Tendsto line (𝓝[>] 0) (𝓝[domain φ ∩ {w | 0 < w 3}] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_domain hz h3⟩
    have hc : Continuous line := by fun_prop
    exact hlz ▸ hc.continuousAt.mono_left nhdsWithin_le_nhds
  refine ⟨hlt, ?_, ?_⟩
  · have hc := ((continuous_apply (3 : Fin 4)).comp_continuousOn
      (((contDiffOn_change hφ.1).continuousOn_fderivWithin (uniqueDiffOn_domain φ)
        (by simp)).clm_apply (continuousOn_const (c := (Pi.single 3 1 : Coord)))))
    exact ((hc z hz).tendsto.comp
      (hlt.mono_right (nhdsWithin_mono z inter_subset_left))).mono_right
        (le_of_eq (congrArg 𝓝 h33))
  filter_upwards [eventually_mem_domain hz h3] with s hs
  have hpos' : 0 < coords chart (param φ (line s)) 3 :=
    (coords_param_pos_iff hφ.1 chart_mem_maximalAtlas hs.1 trivial).2 hs.2
  have hform : ∀ ν, component chart (oneForm f) (coords chart (param φ (line s))) ν =
      f (coords chart (param φ (line s))) ν :=
    fun ν => congrFun (higgsIn_fields (G := (⊤ : Submonoid 𝔸)) (hf := hf)
      (hmem := fun _ _ => Submodule.subset_span (mem_lieAlgebra_top _)) hpos') ν
  refine (component_eq_sum (oneForm f) hφ.1 chart_mem_maximalAtlas hs.1 hs.2 trivial 3).trans ?_
  rw [show domain φ ∩ param φ ⁻¹' chart.source = domain φ from
      inter_eq_left.2 fun w _ => mem_source_chart (param φ w), Finset.sum_eq_single 3]
  · rw [hform, hfr _ hpos']
    simp [jacobianWithin, hline, smul_smul]
  · intro ν _ hν
    rw [hform, hfr _ hpos']
    simp [hν]
  · simp

/-- The terms of the connection that come from the gauge are bounded at the boundary. -/
theorem tendsto_gauge {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half)
    (hx : param chart 0 ∈ φ.source) {u v : Coord → 𝔸} (hu : ContDiffOn ℝ ∞ u (domain φ))
    (hv : ContDiffOn ℝ ∞ v (domain φ)) (e : Coord) :
    Tendsto (fun s : ℝ => v (coords φ (param chart 0) + s • (Pi.single 3 1 : Coord)) *
        fderiv ℝ u (coords φ (param chart 0) + s • (Pi.single 3 1 : Coord)) e) (𝓝[>] 0)
      (𝓝 (v (coords φ (param chart 0)) *
        fderivWithin ℝ u (domain φ) (coords φ (param chart 0)) e)) := by
  set z := coords φ (param chart 0) with hzdef
  have hz : z ∈ domain φ := coords_mem_domain hx
  have h3 : z 3 = 0 := coords_zero hφ hx
  set line : ℝ → Coord := fun s => z + s • (Pi.single 3 1 : Coord) with hline
  have hlz : Tendsto line (𝓝[>] 0) (𝓝 z) := by
    have h0 : Continuous line := by fun_prop
    simpa [hline] using (h0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hlt : Tendsto line (𝓝[>] 0) (𝓝[domain φ] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hlz, (eventually_mem_domain hz h3).mono fun s hs => hs.1⟩
  refine (((hv z hz).continuousWithinAt.tendsto.comp hlt).mul
    ((((hu.continuousOn_fderivWithin (uniqueDiffOn_domain φ) (by simp)).clm_apply
      (continuousOn_const (c := e))) z hz).tendsto.comp hlt)).congr' ?_
  filter_upwards [eventually_mem_domain hz h3] with s hs
  simp [hline, fderivWithin_of_mem_nhds
    (mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds hs) inter_subset_left)]

/-- A normal connection component `r(y) a` with a weight `w`, `w(s) r(h(s)) → 1` for the height
`h` and `w(s) (1 + C s^(ε-1)) → 0`, cannot be `O(y^(ε-1))` in a gauge unless `a = 0`. -/
theorem normalConnection_eq_zero {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)}
    (hφ : IsOrientedChart HalfSpace.orientation φ) (hp : IsProductChart metric φ)
    (hx : param chart 0 ∈ φ.source) {f : Coord → Fin 4 → 𝔸} {r w : ℝ → ℝ} {a : 𝔸}
    (hf : ContDiffOn ℝ ∞ f {z | 0 < z 3})
    (hfr : ∀ z : Coord, 0 < z 3 → ∀ μ, f z μ = r (z 3) • (Pi.single 3 a : Fin 4 → 𝔸) μ)
    {u v : Coord → 𝔸} (hu : ContDiffOn ℝ ∞ u (domain φ)) (hv : ContDiffOn ℝ ∞ v (domain φ))
    (huv : ∀ z ∈ domain φ, u z * v z = 1) {C ε : ℝ}
    (hb : ∀ z ∈ domain φ, 0 < z 3 → ‖v z * component φ (oneForm f) z 3 * u z +
      v z * fderiv ℝ u z (Pi.single 3 1)‖ ≤ C * z 3 ^ (ε - 1))
    (hwr : Tendsto (fun s => w s * r (coords chart (param φ (coords φ (param chart 0) +
      s • (Pi.single 3 1 : Coord))) 3)) (𝓝[>] 0) (𝓝 1))
    (hw : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hwb : Tendsto (fun s => ‖w s‖ * (C * s ^ (ε - 1))) (𝓝[>] 0) (𝓝 0)) : a = 0 := by
  obtain ⟨hlt, hJc, hcomp⟩ := normal_component hφ hp hx hf hfr
  set z := coords φ (param chart 0) with hzdef
  have hz : z ∈ domain φ := coords_mem_domain hx
  have h3 : z 3 = 0 := coords_zero hφ.1 hx
  set line : ℝ → Coord := fun s => z + s • (Pi.single 3 1 : Coord) with hline
  have hlt' : Tendsto line (𝓝[>] 0) (𝓝[domain φ] z) :=
    hlt.mono_right (nhdsWithin_mono z inter_subset_left)
  have hu1 := tendsto_gauge hφ.1 hx hu hv (Pi.single 3 1)
  have hA : Tendsto (fun s => w s • (v (line s) * component φ (oneForm f) (line s) 3 * u (line s)))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto (fun s => w s • (v (line s) * component φ (oneForm f) (line s) 3 *
        u (line s) + v (line s) * fderiv ℝ u (line s) (Pi.single 3 1))) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hwb
      filter_upwards [eventually_mem_domain hz h3] with s hs
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simpa [hline, h3] using hb _ hs.1 hs.2
    have := hsum.sub (hw.smul hu1)
    simp only [zero_smul, sub_zero] at this
    exact this.congr fun s => by rw [smul_add, add_sub_cancel_right]
  have hR : Tendsto (fun s => w s • (v (line s) * component φ (oneForm f) (line s) 3 * u (line s)))
      (𝓝[>] 0) (𝓝 (((1 : ℝ) * 1) • (v z * a * u z))) := by
    refine ((hJc.mul hwr).smul ((((hv z hz).continuousWithinAt.tendsto.comp hlt').mul
      (tendsto_const_nhds (x := a))).mul ((hu z hz).continuousWithinAt.tendsto.comp hlt'))).congr' ?_
    filter_upwards [hcomp] with s hs
    simp only [hline] at *
    rw [hs]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Function.comp_apply]
    ring_nf
  have h0 : v z * a * u z = 0 := by simpa using (tendsto_nhds_unique hR hA)
  calc a = u z * (v z * a * u z) * v z := by
        simp only [← mul_assoc, huv z hz, one_mul]
        rw [mul_assoc, huv z hz, mul_one]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

/-- **The connection may not have a pole**: `A = a dy / y`, `Φ = 0` is not of Nahm type. -/
theorem not_isNahmPole_singularConnection {a : 𝔸} (ha : a ≠ 0) :
    ¬ IsNahmPole metric HalfSpace.orientation 0 (singularConnection a) := by
  rintro ⟨-, ε, hε, -, h⟩
  obtain ⟨φ, i, u, v, e, C, ⟨hx, hφ, hp, -⟩, ⟨hu, hv, huv⟩, -, hb, -⟩ :=
    h _ param_zero_mem_boundary
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine ha (normalConnection_eq_zero (r := fun y => y⁻¹) (w := fun s => s) hφ hp hx
    (contDiffOn_normalComponents a) (fun z _ μ => rfl) hu hv (fun z hz => (huv z hz).2.2.1)
    (fun z hz hpos => (hb z hz hpos 3).1) (tendsto_height hφ hp hx) hid ?_)
  have h0 : Tendsto (fun s : ℝ => C * s ^ ε) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_rpow_const hε.le).tendsto 0).const_mul C
    rw [Real.zero_rpow hε.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [Real.norm_of_nonneg hs.le, Real.rpow_sub hs, Real.rpow_one]
  field_simp

end Connection

section Curvature

/-- The fields with connection `f` and one-form `h`, all elements being allowed as values. -/
def connectionFields (f h : Coord → Fin 4 → 𝔸) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    Fields (bundle (⊤ : Submonoid 𝔸)) where
  connection :=
    { form := fun _ => oneForm f
      smoothOn := fun _ x₀ => (contDiffOn_formInChartB_oneForm hf.contDiffOn x₀).mono
        inter_subset_left
      mem_lieAlgebra := fun _ _ _ _ => mem_lieAlgebra_top _
      form_eq_zero := fun _ _ h => (h trivial).elim
      compatible := fun _ _ x _ v => by
        simp only [interiorBundle, bundle, mfderiv_const, one_mul, mul_one]
        exact (add_zero _).symm }
  higgs := (fields (G := (⊤ : Submonoid 𝔸)) h hh.contDiffOn
    fun _ _ => Submodule.subset_span (mem_lieAlgebra_top _)).higgs

variable {f h : Coord → Fin 4 → 𝔸} {hf : ContDiff ℝ ∞ f} {hh : ContDiff ℝ ∞ h}

/-- Their jets in the standard chart. -/
theorem jet_connectionFields {z : Coord} (hz : 0 < z 3) :
    jet ((connectionFields f h hf hh).connectionIn chart PUnit.unit) z = jet f z ∧
      jet ((connectionFields f h hf hh).higgsIn chart PUnit.unit) z = jet h z := by
  have hA : ∀ w : Coord, 0 < w 3 →
      (connectionFields f h hf hh).connectionIn chart PUnit.unit w = f w := fun w hw =>
    higgsIn_fields (G := (⊤ : Submonoid 𝔸)) (hf := hf.contDiffOn)
      (hmem := fun _ _ => Submodule.subset_span (mem_lieAlgebra_top _)) hw
  have hH : ∀ w : Coord, 0 < w 3 →
      (connectionFields f h hf hh).higgsIn chart PUnit.unit w = h w := fun w hw =>
    higgsIn_fields (G := (⊤ : Submonoid 𝔸)) (hf := hh.contDiffOn)
      (hmem := fun _ _ => Submodule.subset_span (mem_lieAlgebra_top _)) hw
  have hpw : ∀ᶠ w in 𝓝 z, 0 < w 3 :=
    (isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hz
  constructor
  · refine Prod.ext (hA z hz) (funext₂ fun μ ν => ?_)
    simp only [jet]
    rw [Filter.EventuallyEq.fderiv_eq (hpw.mono fun w hw => congrFun (hA w hw) ν)]
  · refine Prod.ext (hH z hz) (funext₂ fun μ ν => ?_)
    simp only [jet]
    rw [Filter.EventuallyEq.fderiv_eq (hpw.mono fun w hw => congrFun (hH w hw) ν)]

/-- The components `x⁰ a dx¹`. -/
def curvedComponents (a : 𝔸) (z : Coord) (μ : Fin 4) : 𝔸 := z 0 • (Pi.single 1 a : Fin 4 → 𝔸) μ

/-- They are smooth. -/
theorem contDiff_curvedComponents (a : 𝔸) : ContDiff ℝ ∞ (curvedComponents a) :=
  contDiff_pi.2 fun _ => ((contDiff_apply ℝ ℝ (0 : Fin 4))).smul contDiff_const

/-- Their jet. -/
theorem jet_curvedComponents (a : 𝔸) (z : Coord) :
    jet (curvedComponents a) z =
      (fun ν => z 0 • (Pi.single 1 a : Fin 4 → 𝔸) ν,
        fun μ ν => (Pi.single μ 1 : Coord) 0 • (Pi.single 1 a : Fin 4 → 𝔸) ν) := by
  refine Prod.ext rfl (funext₂ fun μ ν => ?_)
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) (i := (0 : Fin 4)) z).smul_const
    ((Pi.single 1 a : Fin 4 → 𝔸) ν))
  simp only [jet, curvedComponents, h.fderiv]
  simp

/-- **The curvature**: for `A = x⁰ a dx¹` and `Φ = 0` the two-form is `a dx⁰ ∧ dx¹`. -/
theorem equations_curvature (a : 𝔸) :
    (equations metric (connectionFields (curvedComponents a) 0 (contDiff_curvedComponents a)
      contDiff_const) chart PUnit.unit (Pi.single 3 1)).1 0 1 = a := by
  obtain ⟨hA, hH⟩ := jet_connectionFields (f := curvedComponents a) (h := 0)
    (hf := contDiff_curvedComponents a) (hh := contDiff_const) (z := Pi.single 3 1) (by simp)
  simp only [equations, hA, hH, jet_curvedComponents, jetEquations]
  simp [jet, starTwo]

/-- **The derivative of `Φ` is covariant**: for constant `A = a dx⁰`, `Φ = b dx¹` the two-form has
`[a, b]` on `(2, 3)`. -/
theorem equations_covariant (a b : 𝔸) :
    (equations metric (connectionFields (fun _ => Pi.single 0 a) (fun _ => Pi.single 1 b)
      contDiff_const contDiff_const) chart PUnit.unit (Pi.single 3 1)).1 2 3 = a * b - b * a := by
  obtain ⟨hA, hH⟩ := jet_connectionFields (f := fun _ => (Pi.single 0 a : Fin 4 → 𝔸))
    (h := fun _ => Pi.single 1 b)
    (hf := contDiff_const) (hh := contDiff_const) (z := Pi.single 3 1) (by simp)
  simp only [equations, hA, hH, jetEquations, gram_chart (z := Pi.single 3 1) (by simp)]
  simp [jet, starTwo, Fin.sum_univ_four, Matrix.one_apply, KapustinWitten.Sanity.leviCivita_eq]
  module

/-- **The star is that of the metric**: on `dy² + e^y dx²` the one-form `x⁰ a dx¹` gives
`e^(-1/2) a` on `(2, 3)` at height `1`. -/
theorem equations_warped_star (a : 𝔸) :
    (equations warped (connectionFields 0 (curvedComponents a) contDiff_const
      (contDiff_curvedComponents a)) chart PUnit.unit (Pi.single 3 1)).1 2 3 =
        Real.exp (-(1 / 2)) • a := by
  set z : Coord := Pi.single 3 1 with hzdef
  have hz : (0 : ℝ) < z 3 := by simp [hzdef]
  obtain ⟨hA, hH⟩ := jet_connectionFields (f := 0) (h := curvedComponents a)
    (hf := contDiff_const) (hh := contDiff_curvedComponents a) hz
  have hdet : Real.sqrt (gram warped chart z).det = Real.exp (3 / 2) := by
    rw [gram_warped hz.le, Matrix.det_diagonal, Real.sqrt_eq_iff_mul_self_eq
      (Finset.prod_nonneg fun i _ => by fin_cases i <;> simp [(Real.exp_pos _).le])
      (Real.exp_pos _).le, Fin.prod_univ_four, ← Real.exp_add]
    simp [hzdef, ← Real.exp_add]
    ring
  have hinv : (gram warped chart z)⁻¹ =
      Matrix.diagonal ![Real.exp (-1), Real.exp (-1), Real.exp (-1), 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [gram_warped hz.le, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [hzdef, ← Real.exp_add]
  simp only [equations, hA, hH, jet_curvedComponents, jetEquations]
  simp [jet, starTwo, hdet, hinv, Matrix.diagonal_apply, Fin.sum_univ_four,
    KapustinWitten.Sanity.leviCivita_eq]
  rw [show Real.exp (-2⁻¹) = Real.exp (3 / 2) * (Real.exp (-1) * Real.exp (-1)) by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num]
  module

/-- **The curvature is non-abelian**: constant `A = a dx⁰ + b dx¹` has `F = [a, b] dx⁰ ∧ dx¹`. -/
theorem equations_curvature_commutator (a b : 𝔸) :
    (equations metric (connectionFields (fun _ => Pi.single 0 a + Pi.single 1 b) 0
      contDiff_const contDiff_const) chart PUnit.unit (Pi.single 3 1)).1 0 1 = a * b - b * a := by
  obtain ⟨hA, hH⟩ := jet_connectionFields
    (f := fun _ => (Pi.single 0 a + Pi.single 1 b : Fin 4 → 𝔸)) (h := 0)
    (hf := contDiff_const) (hh := contDiff_const) (z := Pi.single 3 1) (by simp)
  simp only [equations, hA, hH, jetEquations]
  simp [jet, starTwo]

/-- **The divergence is covariant**: constant `A = a dx⁰` and `Φ = b dx⁰` have `D_μ Φ^μ = [a, b]`. -/
theorem equations_divergence_covariant (a b : 𝔸) :
    (equations metric (connectionFields (fun _ => Pi.single 0 a) (fun _ => Pi.single 0 b)
      contDiff_const contDiff_const) chart PUnit.unit (Pi.single 3 1)).2 = a * b - b * a := by
  obtain ⟨hA, hH⟩ := jet_connectionFields (f := fun _ => (Pi.single 0 a : Fin 4 → 𝔸))
    (h := fun _ => Pi.single 0 b)
    (hf := contDiff_const) (hh := contDiff_const) (z := Pi.single 3 1) (by simp)
  have hc : divCoeff (gram metric chart) (domain chart) (Pi.single 3 1) = 0 := funext fun ν => by
    simp only [divCoeff, Pi.zero_apply]
    rw [Finset.sum_eq_zero fun μ _ => ?_, mul_zero]
    rw [fderivWithin_congr' (f := fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν)
      (fun w hw => by simp [gram_chart (mem_domain_chart.1 hw)]) (mem_domain_chart.2 (by simp))]
    simp
  simp only [equations, hA, hH, jetEquations, hc, gram_chart (z := Pi.single 3 1) (by simp)]
  simp [jet, divergence, Fin.sum_univ_four, Matrix.one_apply]

/-- The inclusion of the tangential coordinates at height `0`. -/
def boundaryInclusion : (Fin 3 → ℝ) →L[ℝ] Coord :=
  ContinuousLinearMap.pi
    (Fin.snoc (fun a => ContinuousLinearMap.proj a) 0 : Fin 4 → (Fin 3 → ℝ) →L[ℝ] ℝ)

/-- It is `x ↦ (x, 0)`. -/
theorem boundaryInclusion_apply (x : Fin 3 → ℝ) :
    boundaryInclusion x = (Fin.snoc x 0 : Fin 4 → ℝ) := by
  funext μ
  induction μ using Fin.lastCases with
  | last => simp only [boundaryInclusion, ContinuousLinearMap.pi_apply, Fin.snoc_last]; rfl
  | cast a => simp [boundaryInclusion]

/-- **The centraliser part of the tangential connection vanishes at the boundary**: with `ϱ = 0`
the connection `A = x⁰ dx¹`, whose curvature along the boundary is not zero, fails the condition in
every gauge. -/
theorem not_isNahmPole_curvedConnection :
    ¬ IsNahmPole metric HalfSpace.orientation 0 (connectionFields (curvedComponents (1 : ℝ)) 0
      (contDiff_curvedComponents 1) contDiff_const) := by
  rintro ⟨-, ε, -, -, h⟩
  obtain ⟨φ, i, u, v, e, C, ⟨hx, hφ, hp, -⟩, ⟨hu, hv, huv⟩, -, -, hc⟩ :=
    h _ param_zero_mem_boundary
  set E := boundaryInclusion with hEdef
  set T : Coord → Coord := coords chart ∘ param φ with hTdef
  have hT : ContDiffOn ℝ ∞ T (domain φ) := contDiffOn_change hφ.1
  obtain ⟨U, hU, hDU⟩ := exists_isOpen_domain_eq φ
  have hE3 : ∀ x, E x 3 = 0 := fun x => by
    rw [hEdef, boundaryInclusion_apply, show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  have hEe : ∀ a : Fin 3, E (Pi.single a 1) = (Pi.single a.castSucc 1 : Coord) := fun a => by
    rw [hEdef, boundaryInclusion_apply]
    funext μ
    induction μ using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Pi.single_eq_of_ne (Fin.castSucc_lt_last a).ne']
    | cast b => simp [Pi.single_apply]
  set S : Set (Fin 3 → ℝ) := E ⁻¹' U with hSdef
  have hS : IsOpen S := hU.preimage E.continuous
  have hSD : ∀ x ∈ S, E x ∈ domain φ := fun x hx' => by
    rw [hDU]
    exact ⟨hx', (hE3 x).ge⟩
  have hev : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, E y ∈ domain φ := fun x hx' =>
    Filter.mem_of_superset (hS.mem_nhds hx') hSD
  -- the limit of the gauged connection along the boundary
  have hkey : ∀ x ∈ S, ∀ a : Fin 3, v (E x) * fderivWithin ℝ u (domain φ) (E x) (E (Pi.single a 1))
      = -(T (E x) 0) * fderivWithin ℝ T (domain φ) (E x) (E (Pi.single a 1)) 1 := by
    intro x hx' a
    have hz := hSD x hx'
    have h3 := hE3 x
    set z := E x
    rw [hEe a]
    set line : ℝ → Coord := fun s => z + s • (Pi.single 3 1 : Coord) with hline
    have hlz : Tendsto line (𝓝[>] 0) (𝓝 z) := by
      have h0 : Continuous line := by fun_prop
      simpa [hline] using (h0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hlt : Tendsto line (𝓝[>] 0) (𝓝[domain φ ∩ {w | 0 < w 3}] z) :=
      tendsto_nhdsWithin_iff.2 ⟨hlz, eventually_mem_domain hz h3⟩
    have hlt' := hlt.mono_right (nhdsWithin_mono z inter_subset_left)
    have hl := ((hc (ContinuousLinearMap.id ℝ ℝ) (by simp) z hz h3).1 a).comp hlt
    have hDT := (((continuous_apply (1 : Fin 4)).comp_continuousOn
      ((hT.continuousOn_fderivWithin (uniqueDiffOn_domain φ) (by simp)).clm_apply
        (continuousOn_const (c := (Pi.single a.castSucc 1 : Coord))))) z hz).tendsto.comp hlt'
    have hT0 := (((continuous_apply (0 : Fin 4)).comp_continuousOn hT.continuousOn) z hz).tendsto.comp
      hlt'
    have hDu := (((hv.continuousOn).mul ((hu.continuousOn_fderivWithin (uniqueDiffOn_domain φ)
      (by simp)).clm_apply (continuousOn_const (c := (Pi.single a.castSucc 1 : Coord))))) z
        hz).tendsto.comp hlt'
    have hlim := tendsto_nhds_unique ((hT0.mul hDT).add hDu) (hl.congr' ?_)
    · simp only [Function.comp_apply, Pi.mul_apply] at hlim
      linear_combination hlim
    filter_upwards [eventually_mem_domain hz h3] with s hs
    have hpos : 0 < coords chart (param φ (line s)) 3 :=
      (coords_param_pos_iff hφ.1 chart_mem_maximalAtlas hs.1 trivial).2 hs.2
    have hform : ∀ ν, component chart (oneForm (curvedComponents (1 : ℝ)))
        (coords chart (param φ (line s))) ν =
          curvedComponents (1 : ℝ) (coords chart (param φ (line s))) ν :=
      fun ν => congrFun (higgsIn_fields (G := (⊤ : Submonoid ℝ))
        (hf := (contDiff_curvedComponents (1 : ℝ)).contDiffOn)
        (hmem := fun _ _ => Submodule.subset_span (mem_lieAlgebra_top _)) hpos) ν
    have hcomp : component φ (oneForm (curvedComponents (1 : ℝ))) (line s) a.castSucc =
        coords chart (param φ (line s)) 0 *
          fderivWithin ℝ T (domain φ) (line s) (Pi.single a.castSucc 1) 1 := by
      refine (component_eq_sum _ hφ.1 chart_mem_maximalAtlas hs.1 hs.2 trivial a.castSucc).trans ?_
      rw [show domain φ ∩ param φ ⁻¹' chart.source = domain φ from
        inter_eq_left.2 fun w _ => mem_source_chart (param φ w), Finset.sum_eq_single 1]
      · rw [hform]
        simp [curvedComponents, hTdef, hline, mul_comm]
      · intro ν _ hν
        rw [hform]
        simp [curvedComponents, hν]
      · simp
    show v (line s) * component φ (oneForm (curvedComponents (1 : ℝ))) (line s) a.castSucc *
        u (line s) + v (line s) * fderiv ℝ u (line s) (Pi.single a.castSucc 1) = _
    rw [hcomp, ← fderivWithin_of_mem_nhds
      (mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds hs) inter_subset_left)]
    simp only [Function.comp_apply, Pi.mul_apply, hTdef]
    linear_combination (coords chart (param φ (line s)) 0 *
      fderivWithin ℝ (coords chart ∘ param φ) (domain φ) (line s) (Pi.single a.castSucc 1) 1) *
        (huv _ hs.1).2.2.2
  -- the logarithm of the gauge has symmetrical second derivative
  have hTE : ∀ x ∈ S, HasFDerivAt (T ∘ E) ((fderivWithin ℝ T (domain φ) (E x)).comp E) x :=
    fun x hx' => ((hT _ (hSD x hx')).differentiableWithinAt (by simp)).hasFDerivWithinAt
      |>.comp_hasFDerivAt x E.hasFDerivAt (hev x hx')
  set f0 : (Fin 3 → ℝ) → ℝ := fun x => T (E x) 0 with hf0
  set f1 : (Fin 3 → ℝ) → ℝ := fun x => T (E x) 1 with hf1
  have hfd : ∀ x ∈ S, ∀ c : Fin 4, HasFDerivAt (fun y => T (E y) c)
      ((ContinuousLinearMap.proj c).comp ((fderivWithin ℝ T (domain φ) (E x)).comp E)) x :=
    fun x hx' c => hasFDerivAt_pi'.1 (hTE x hx') c
  have hlog : ∀ x ∈ S, HasFDerivAt (fun y => Real.log (u (E y))) ((-f0 x) • fderiv ℝ f1 x) x := by
    intro x hx'
    have hune : u (E x) ≠ 0 := left_ne_zero_of_mul_eq_one (huv _ (hSD x hx')).2.2.1
    have h := (((hu _ (hSD x hx')).differentiableWithinAt (by simp)).hasFDerivWithinAt
      |>.comp_hasFDerivAt x E.hasFDerivAt (hev x hx')).log hune
    refine h.congr_fderiv (ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun a => ?_))
    refine LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single,
      ContinuousLinearMap.coe_coe, hf1, (hfd x hx' 1).fderiv, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [inv_eq_of_mul_eq_one_right (huv _ (hSD x hx')).2.2.1]
    exact hkey x hx' a
  set z₀ := coords φ (param chart 0)
  have hz₀ : z₀ ∈ domain φ := coords_mem_domain hx
  have h3 : z₀ 3 = 0 := coords_zero hφ.1 hx
  set x₀ : Fin 3 → ℝ := Fin.init z₀
  have hEx : E x₀ = z₀ := by
    rw [hEdef, boundaryInclusion_apply]
    exact (congrArg (Fin.snoc (Fin.init z₀) : ℝ → Coord) h3.symm).trans (Fin.snoc_init_self z₀)
  have hx₀ : x₀ ∈ S := by
    show E x₀ ∈ U
    rw [hEx]
    exact (hDU ▸ hz₀ : z₀ ∈ U ∩ {w | 0 ≤ w 3}).1
  have hsmooth : ∀ c : Fin 4, ContDiffAt ℝ ∞ (fun y => T (E y) c) x₀ := fun c =>
    (contDiffOn_pi.1 (hT.comp E.contDiff.contDiffOn hSD) c).contDiffAt (hS.mem_nhds hx₀)
  have hf' := (((hsmooth 0).differentiableAt (by simp)).hasFDerivAt.neg).smul
    (((hsmooth 1).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero).hasFDerivAt
  have hsym : ∀ a b : Fin 3, fderiv ℝ f0 x₀ (Pi.single a 1) * fderiv ℝ f1 x₀ (Pi.single b 1) =
      fderiv ℝ f0 x₀ (Pi.single b 1) * fderiv ℝ f1 x₀ (Pi.single a 1) := by
    intro a b
    have h := second_derivative_symmetric_of_eventually
      (Filter.mem_of_superset (hS.mem_nhds hx₀) hlog) hf' (Pi.single a 1) (Pi.single b 1)
    have h' := ((hsmooth 1).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) (Pi.single a 1) (Pi.single b 1)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.neg_apply, smul_eq_mul] at h
    simp only [hf0, hf1, Pi.neg_apply] at *
    linear_combination -h - T (E x₀) 0 * h'
  have hB := (jacobianWithin_boundary hφ hp hz₀ h3).1
  refine hB.ne' ?_
  have hJ : ∀ (c : Fin 4) (a : Fin 3), fderiv ℝ (fun y => T (E y) c) x₀ (Pi.single a 1) =
      jacobianWithin φ z₀ a.castSucc c := fun c a => by
    rw [(hfd x₀ hx₀ c).fderiv]
    simp [hEx, hEe, jacobianWithin, hTdef]
  simp only [hf0, hf1, hJ] at hsym
  obtain ⟨e0, e1, e2⟩ : (0 : Fin 3).castSucc = (0 : Fin 4) ∧ (1 : Fin 3).castSucc = (1 : Fin 4) ∧
      (2 : Fin 3).castSucc = (2 : Fin 4) := ⟨rfl, rfl, rfl⟩
  have h01 := hsym 0 1
  have h12 := hsym 1 2
  have h20 := hsym 2 0
  simp only [e0, e1, e2] at h01 h12 h20
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, e0, e1, e2]
  linear_combination (jacobianWithin φ z₀ 1 2) * h20 + (jacobianWithin φ z₀ 2 2) * h01 +
    (jacobianWithin φ z₀ 0 2) * h12

end Curvature

section GaugeFreedom

/-- **The gauge is free**: with `ϱ = 0` the pure gauge connection `A = -dx⁰`, which does not tend
to zero at the boundary, satisfies the condition. -/
theorem isNahmPole_pureGauge :
    IsNahmPole metric HalfSpace.orientation 0
      (connectionFields (fun _ => Pi.single 0 (-1 : ℝ)) 0 contDiff_const contDiff_const) := by
  refine ⟨⟨fun _ => zero_mem _, by simp, by simp, by simp⟩, 1, one_pos, fun _ => by norm_num,
    fun x _ => ⟨chart, PUnit.unit, fun z => Real.exp (z 0), fun z => Real.exp (-z 0), fun _ => 1, 0,
    ⟨mem_source_chart x, isOrientedChart_chart, isProductChart_chart, subset_univ _⟩,
    ⟨((contDiff_apply ℝ ℝ (0 : Fin 4)).exp).contDiffOn,
      ((contDiff_apply ℝ ℝ (0 : Fin 4)).neg.exp).contDiffOn,
      fun z _ => ⟨trivial, trivial, by simp [← Real.exp_add], by simp [← Real.exp_add]⟩⟩,
    ⟨fun _ _ => contDiffOn_const, fun z hz => ⟨by simp, ?_⟩⟩, ?_⟩⟩
  · ext b c
    simp [gram_chart (mem_domain_chart.1 hz), Matrix.one_apply]
  have hd : ∀ (z : Coord) (μ : Fin 4), fderiv ℝ (fun w : Coord => Real.exp (w 0)) z (Pi.single μ 1) =
      Real.exp (z 0) * (Pi.single μ 1 : Coord) 0 := fun z μ => by
    rw [((hasFDerivAt_apply (𝕜 := ℝ) (i := (0 : Fin 4)) z).exp).fderiv]
    simp
  set F := connectionFields (fun _ => (Pi.single 0 (-1 : ℝ) : Fin 4 → ℝ)) 0 contDiff_const
    contDiff_const
  have hA : ∀ z : Coord, 0 < z 3 → F.connectionIn chart PUnit.unit z = Pi.single 0 (-1) :=
    fun z hz => higgsIn_fields (G := (⊤ : Submonoid ℝ)) (hf := contDiffOn_const)
      (hmem := fun _ _ => Submodule.subset_span (mem_lieAlgebra_top _)) hz
  have hH : ∀ z : Coord, 0 < z 3 → F.higgsIn chart PUnit.unit z = 0 :=
    fun z hz => higgsIn_fields (G := (⊤ : Submonoid ℝ)) (f := fun _ => 0) (hf := contDiffOn_const)
      (hmem := fun _ _ => Submodule.subset_span (mem_lieAlgebra_top _)) hz
  have hgauge : ∀ z : Coord, 0 < z 3 → ∀ μ, Real.exp (-z 0) * F.connectionIn chart PUnit.unit z μ *
      Real.exp (z 0) + Real.exp (-z 0) * fderiv ℝ (fun w : Coord => Real.exp (w 0)) z
        (Pi.single μ 1) = 0 := fun z hz μ => by
    rw [hA z hz, hd]
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp [← Real.exp_add]
    · simp [hμ, hμ.symm]
  refine ⟨fun z _ hpos μ => ?_, fun ℓ _ z₀ _ _ => ⟨fun b => ?_, ?_⟩⟩
  · rw [hgauge z hpos μ, hH z hpos]
    refine ⟨by simp, ?_⟩
    induction μ using Fin.lastCases with
    | last => rw [Fin.snoc_last]; simp
    | cast b => simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [hgauge z hz.2, map_zero]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [hH z hz.2]

/-- The components `y^(-1/2) dy`. -/
def halfPowerComponents (z : Coord) (μ : Fin 4) : ℝ :=
  (Real.sqrt (z 3))⁻¹ * (Pi.single 3 1 : Fin 4 → ℝ) μ

/-- The fields with connection `y^(-1/2) dy` and one-form zero. -/
def halfPowerFields : Fields (bundle (⊤ : Submonoid ℝ)) where
  connection :=
    { form := fun _ => oneForm halfPowerComponents
      smoothOn := fun _ x₀ => (contDiffOn_formInChartB_oneForm
        (contDiffOn_pi.2 fun _ => ((((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn).sqrt
          fun _ h => ne_of_gt h).inv fun _ h => (Real.sqrt_pos.2 h).ne').mul contDiffOn_const)
        x₀).mono inter_subset_left
      mem_lieAlgebra := fun _ _ _ _ => mem_lieAlgebra_top _
      form_eq_zero := fun _ _ h => (h trivial).elim
      compatible := fun _ _ x _ v => by
        simp only [interiorBundle, bundle, mfderiv_const, one_mul, mul_one]
        exact (add_zero _).symm }
  higgs := (fields (G := (⊤ : Submonoid ℝ)) (fun _ => 0) contDiffOn_const
    fun _ _ => Submodule.zero_mem _).higgs

/-- **Without spin one half a remainder of size `y^(-1/2)` is allowed**: here `ϱ = 0`. -/
theorem isNahmPole_halfPowerFields :
    IsNahmPole metric HalfSpace.orientation 0 halfPowerFields := by
  refine ⟨⟨fun _ => zero_mem _, by simp, by simp, by simp⟩, 1 / 2, by norm_num,
    fun ⟨X, _, hX, h⟩ => absurd (by simpa using h) hX, fun x _ => ⟨chart, PUnit.unit, 1, 1,
    fun _ => 1, 1,
    ⟨mem_source_chart x, isOrientedChart_chart, isProductChart_chart, subset_univ _⟩,
    ⟨contDiffOn_const, contDiffOn_const, fun z _ => ⟨trivial, trivial, by simp, by simp⟩⟩,
    ⟨fun _ _ => contDiffOn_const, fun z hz => ⟨by simp, ?_⟩⟩, ?_⟩⟩
  · ext b c
    simp [gram_chart (mem_domain_chart.1 hz), Matrix.one_apply]
  have hA : ∀ z : Coord, 0 < z 3 →
      halfPowerFields.connectionIn chart PUnit.unit z = halfPowerComponents z :=
    fun z hz => higgsIn_fields (G := (⊤ : Submonoid ℝ))
      (hf := contDiffOn_pi.2 fun _ => ((((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn).sqrt
          fun _ h => ne_of_gt h).inv fun _ h => (Real.sqrt_pos.2 h).ne').mul contDiffOn_const)
      (hmem := fun _ _ => Submodule.subset_span (mem_lieAlgebra_top _)) hz
  have hH : ∀ z : Coord, 0 < z 3 → halfPowerFields.higgsIn chart PUnit.unit z = 0 :=
    fun z hz => higgsIn_fields (G := (⊤ : Submonoid ℝ)) (f := fun _ => 0) (hf := contDiffOn_const)
      (hmem := fun _ _ => Submodule.subset_span (mem_lieAlgebra_top _)) hz
  refine ⟨fun z _ hpos μ => ?_, fun ℓ _ z₀ _ _ => ⟨fun b => ?_, ?_⟩⟩
  · have hr : (Real.sqrt (z 3))⁻¹ = z 3 ^ ((1 / 2 : ℝ) - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
      norm_num
    have h0 : 0 ≤ z 3 ^ ((1 / 2 : ℝ) - 1) := Real.rpow_nonneg hpos.le _
    rw [hA z hpos, hH z hpos, one_mul]
    refine ⟨?_, ?_⟩
    · rcases eq_or_ne μ 3 with rfl | hμ
      · rw [← hr]
        simp [halfPowerComponents, abs_of_nonneg (Real.sqrt_nonneg (z 3))]
      · simpa [halfPowerComponents, hμ] using h0
    · induction μ using Fin.lastCases with
      | last => rw [Fin.snoc_last]; simpa using h0
      | cast b => simpa using h0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hA z hz.2]
    simp [halfPowerComponents, Pi.single_eq_of_ne (show b.castSucc ≠ (3 : Fin 4) from
      (Fin.castSucc_lt_last b).ne)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [hH z hz.2]

end GaugeFreedom

section Gluing

open scoped Quaternion

/-- Fields in two trivialisations differ by conjugation with the transition function. -/
theorem higgsIn_change {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {P : Gauge.MatrixBundle (𝓡∂ 4) W G} (F : Fields P)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i j : P.ι} {z : Coord}
    (h : param φ z ∈ interiorOpens W) (hi : param φ z ∈ P.baseSet i)
    (hj : param φ z ∈ P.baseSet j) (μ : Fin 4) :
    F.higgsIn φ j z μ = P.transition j i (param φ z) * F.higgsIn φ i z μ *
      P.transition i j (param φ z) := by
  simp only [Fields.higgsIn, component, dif_pos h]
  exact F.higgs.2.2.2.2 i j ⟨param φ z, h⟩ ⟨hi, hj⟩ _

/-- The unit `i`. -/
def unitI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The unit `j`. -/
def unitJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- Its square is `-1`. -/
theorem unitI_mul_unitI : unitI * unitI = -1 := by
  ext <;> simp [unitI] <;> erw [QuaternionAlgebra.mk_mul_mk] <;> simp

/-- The bundle with two trivialisations of the half space that differ by `i`. -/
def twistedBundle : Gauge.MatrixBundle.{0} (𝓡∂ 4) Half (⊤ : Submonoid ℍ[ℝ]) where
  ι := Bool
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  exists_mem _ := ⟨true, trivial⟩
  transition i j _ := if i = j then 1 else if i then unitI else -unitI
  contMDiffOn_transition _ _ := contMDiffOn_const
  transition_mem _ _ _ _ := trivial
  transition_self _ _ _ := if_pos rfl
  transition_mul i j k _ _ := by
    cases i <;> cases j <;> cases k <;> simp [unitI_mul_unitI]

/-- **The one-form is a section of the adjoint bundle**: no fields on this bundle have the
component `j` in both trivialisations. -/
theorem not_exists_fields_unglued :
    ¬ ∃ F : Fields twistedBundle, ∀ (i : Bool) (z : Coord), 0 < z 3 →
      F.higgsIn chart i z 0 = unitJ := by
  rintro ⟨F, hF⟩
  set z : Coord := Pi.single 3 1 with hzdef
  have hz : (0 : ℝ) < z 3 := by simp [hzdef]
  have h := higgsIn_change F (φ := chart) (i := false) (j := true)
    ((param_mem_interior_iff chart_mem_maximalAtlas (mem_domain_chart.2 hz.le)).2 hz) trivial
    trivial 0
  rw [hF true z hz, hF false z hz] at h
  have h' := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  simp [twistedBundle, show unitI.re = 0 from rfl, show unitI.imI = 1 from rfl,
    show unitI.imJ = 0 from rfl, show unitI.imK = 0 from rfl, show unitJ.re = 0 from rfl,
    show unitJ.imI = 0 from rfl, show unitJ.imJ = 1 from rfl, show unitJ.imK = 0 from rfl] at h'
  norm_num at h'

/-- **The one-form takes values in the Lie algebra**: for the trivial group none has the component
`1`. -/
theorem not_exists_fields_outside_lieAlgebra (i : (bundle (⊥ : Submonoid ℝ)).ι) :
    ¬ ∃ F : Fields (bundle (⊥ : Submonoid ℝ)), ∀ z : Coord, 0 < z 3 →
      F.higgsIn chart i z 0 = 1 := by
  rintro ⟨F, hF⟩
  set z : Coord := Pi.single 3 1 with hzdef
  have hz : (0 : ℝ) < z 3 := by simp [hzdef]
  have hm : param chart z ∈ interiorOpens Half :=
    (param_mem_interior_iff chart_mem_maximalAtlas (mem_domain_chart.2 hz.le)).2 hz
  have hspan : Submodule.span ℝ (Gauge.lieAlgebra (⊥ : Submonoid ℝ)) = ⊥ := by
    refine Submodule.span_eq_bot.2 fun x hx => ?_
    have h1 := Submonoid.mem_bot.1 (hx 1)
    rw [one_smul, ← Real.exp_eq_exp_ℝ] at h1
    exact (Real.exp_eq_one_iff x).1 h1
  have h := F.higgs.2.2.1 i ⟨param chart z, hm⟩
    ![(frame chart z 0 : EuclideanSpace ℝ (Fin 4))]
  have hv : F.higgs.1 i ⟨param chart z, hm⟩ ![(frame chart z 0 : EuclideanSpace ℝ (Fin 4))] = 1 := by
    have := hF z hz
    simpa only [Fields.higgsIn, component, dif_pos hm] using this
  rw [hspan, hv, Submodule.mem_bot] at h
  exact one_ne_zero h

end Gluing

section Centraliser

variable {a : 𝔸} (hmem : a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))

/-- The fields `A = 0`, `Φ = a dx^μ`, constant. -/
def constantHiggs (μ : Fin 4) : Fields (bundle G) :=
  fields (fun _ => Pi.single μ a) contDiffOn_const fun _ ν => by
    rcases eq_or_ne ν μ with rfl | hν
    · simpa using hmem
    · simp [hν]

/-- **The centraliser part of the tangential `Φ` is free**: with `ϱ = 0` the constant fields
`Φ = a dx⁰` satisfy the condition. -/
theorem isNahmPole_tangentialHiggs :
    IsNahmPole metric HalfSpace.orientation 0 (constantHiggs hmem 0) := by
  refine ⟨⟨fun _ => zero_mem _, by simp, by simp, by simp⟩, 1, one_pos, fun _ => by norm_num,
    fun x _ => ⟨chart, PUnit.unit, 1, 1, fun _ => 1, ‖a‖,
    ⟨mem_source_chart x, isOrientedChart_chart, isProductChart_chart, subset_univ _⟩,
    ⟨contDiffOn_const, contDiffOn_const, fun z _ => ⟨G.one_mem, G.one_mem, by simp, by simp⟩⟩,
    ⟨fun _ _ => contDiffOn_const, fun z hz => ⟨by simp, ?_⟩⟩, fun z _ hpos μ => ?_,
    fun ℓ _ z₀ _ _ => ⟨fun b => ?_, ?_⟩⟩⟩
  · ext b c
    simp [gram_chart (mem_domain_chart.1 hz), Matrix.one_apply]
  · rw [show (constantHiggs hmem 0).connectionIn chart PUnit.unit z = 0 from connectionIn_fields,
      show (constantHiggs hmem 0).higgsIn chart PUnit.unit z = Pi.single 0 a from
        higgsIn_fields hpos]
    refine ⟨by simp, ?_⟩
    induction μ using Fin.lastCases with
    | last => rw [Fin.snoc_last]; simp
    | cast b => by_cases hb : b = 0 <;> simp [hb]
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun z => ?_)
    have hA : (constantHiggs hmem 0).connectionIn chart PUnit.unit z b.castSucc = 0 :=
      congrFun connectionIn_fields _
    simp only [Pi.one_apply, one_mul, mul_one, fderiv_one, Pi.zero_apply, zero_apply, add_zero]
    exact ((congrArg ℓ hA).trans (map_zero ℓ)).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [show (constantHiggs hmem 0).higgsIn chart PUnit.unit z = Pi.single 0 a from
      higgsIn_fields hz.2]
    simp

/-- **The centraliser part of the normal `Φ` vanishes at the boundary**: with `ϱ = 0` the regular
fields `Φ = a dy` with `a ≠ 0` fail the condition. -/
theorem not_isNahmPole_normalHiggs (ha : a ≠ 0) :
    ¬ IsNahmPole metric HalfSpace.orientation 0 (constantHiggs hmem 3) := by
  rintro ⟨-, ε, -, -, h⟩
  obtain ⟨φ, i, u, v, e, C, ⟨hx, hφ, hp, -⟩, ⟨hu, hv, huv⟩, -, -, hc⟩ :=
    h _ param_zero_mem_boundary
  obtain ⟨hlt, hJc, hcomp⟩ := normal_component (r := fun _ => (1 : ℝ))
    (f := fun _ => (Pi.single 3 a : Fin 4 → 𝔸)) (a := a) hφ hp hx contDiffOn_const
    fun z _ μ => (one_smul ℝ _).symm
  set z := coords φ (param chart 0) with hzdef
  have hz : z ∈ domain φ := coords_mem_domain hx
  have h3 : z 3 = 0 := coords_zero hφ.1 hx
  have hlt' := hlt.mono_right (nhdsWithin_mono z inter_subset_left)
  have hR := ((hJc.mul (tendsto_const_nhds (x := (1 : ℝ)))).smul
    ((((hv z hz).continuousWithinAt.tendsto.comp hlt').mul (tendsto_const_nhds (x := a))).mul
      ((hu z hz).continuousWithinAt.tendsto.comp hlt')))
  have h0 : v z * a * u z = 0 := by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ => ?_
    have h1 : Tendsto (fun s : ℝ => ℓ (v (z + s • (Pi.single 3 1 : Coord)) *
        component φ (oneForm fun _ => (Pi.single 3 a : Fin 4 → 𝔸))
          (z + s • (Pi.single 3 1 : Coord)) 3 * u (z + s • (Pi.single 3 1 : Coord))))
        (𝓝[>] 0) (𝓝 0) :=
      ((hc ℓ (by simp) z hz h3).2.comp hlt).congr' (Eventually.of_forall fun s => rfl)
    refine tendsto_nhds_unique ?_ h1
    refine ((ℓ.continuous.tendsto _).comp ((one_smul ℝ (v z * a * u z)) ▸ (one_mul (1 : ℝ)) ▸ hR)).congr' ?_
    filter_upwards [hcomp] with s hs
    simp [hs]
  refine ha ?_
  calc a = u z * (v z * a * u z) * v z := by
        simp only [← mul_assoc, (huv z hz).2.2.1, one_mul]
        rw [mul_assoc, (huv z hz).2.2.1, mul_one]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

end Centraliser

section SpinHalf

open scoped Quaternion

/-- The linear maps of `ℍ × ℝ`: under the triple below the maps `ℝ → ℍ` have spin one half. -/
abbrev HalfEnd : Type := (ℍ[ℝ] × ℝ) →L[ℝ] (ℍ[ℝ] × ℝ)

/-- Half the imaginary units. -/
def halfUnits : Fin 3 → ℍ[ℝ] := ![⟨0, 1 / 2, 0, 0⟩, ⟨0, 0, 1 / 2, 0⟩, ⟨0, 0, 0, 1 / 2⟩]

/-- The triple of left multiplications by them on the first summand. -/
def halfTriple (a : Fin 3) : HalfEnd :=
  (ContinuousLinearMap.inl ℝ ℍ[ℝ] ℝ).comp
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (halfUnits a)).comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] ℝ))

/-- The map `(q, r) ↦ (r, 0)`. -/
def halfVector : HalfEnd :=
  (ContinuousLinearMap.inl ℝ ℍ[ℝ] ℝ).comp
    ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℍ[ℝ])).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] ℝ))

/-- The triple is a homomorphism of `su(2)`. -/
theorem halfTriple_relations :
    halfTriple 0 * halfTriple 1 - halfTriple 1 * halfTriple 0 = halfTriple 2 ∧
      halfTriple 1 * halfTriple 2 - halfTriple 2 * halfTriple 1 = halfTriple 0 ∧
      halfTriple 2 * halfTriple 0 - halfTriple 0 * halfTriple 2 = halfTriple 1 := by
  have h : halfUnits 0 * halfUnits 1 - halfUnits 1 * halfUnits 0 = halfUnits 2 ∧
      halfUnits 1 * halfUnits 2 - halfUnits 2 * halfUnits 1 = halfUnits 0 ∧
      halfUnits 2 * halfUnits 0 - halfUnits 0 * halfUnits 2 = halfUnits 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp only [halfUnits, Matrix.cons_val] <;> simp <;>
      erw [QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.mk_mul_mk] <;> norm_num
  refine ⟨?_, ?_, ?_⟩ <;> refine ContinuousLinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp [halfTriple, ← mul_assoc, ← sub_mul, h.1, h.2.1, h.2.2]

/-- The vector has spin one half. -/
theorem halfVector_spin : halfVector ≠ 0 ∧ ∑ a, (halfTriple a * (halfTriple a * halfVector -
    halfVector * halfTriple a) - (halfTriple a * halfVector - halfVector * halfTriple a) *
      halfTriple a) = -(3 / 4 : ℝ) • halfVector := by
  refine ⟨fun h => one_ne_zero (α := ℍ[ℝ]) ?_, ?_⟩
  · simpa [halfVector] using congrArg (fun L : HalfEnd => (L (0, 1)).1) h
  · have hsq : halfUnits 0 * halfUnits 0 + halfUnits 1 * halfUnits 1 + halfUnits 2 * halfUnits 2 =
        -(3 / 4 : ℝ) • (1 : ℍ[ℝ]) := by
      ext <;> simp only [halfUnits, Matrix.cons_val] <;> simp <;>
        erw [QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.mk_mul_mk,
          QuaternionAlgebra.mk_mul_mk] <;> norm_num
    refine ContinuousLinearMap.ext fun p => Prod.ext ?_ ?_
    · simp [halfTriple, halfVector, Fin.sum_univ_three]
      rw [← smul_add, ← smul_add, hsq, smul_smul, smul_smul, mul_comm, neg_mul, neg_smul]
    · simp [halfTriple, halfVector, Fin.sum_univ_three]

/-- The components `y^(-1/2) X dy`. -/
def halfComponents (z : Coord) (μ : Fin 4) : HalfEnd :=
  (Real.sqrt (z 3))⁻¹ • (Pi.single 3 halfVector : Fin 4 → HalfEnd) μ

/-- They are smooth where `y > 0`. -/
theorem contDiffOn_halfComponents : ContDiffOn ℝ ∞ halfComponents {z : Coord | 0 < z 3} :=
  contDiffOn_pi.2 fun _ => ((((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn).sqrt
    fun _ h => ne_of_gt h).inv fun _ h => (Real.sqrt_pos.2 h).ne').smul contDiffOn_const

/-- The fields with connection `y^(-1/2) X dy` and the Nahm pole of the triple. -/
def halfFields : Fields (bundle (⊤ : Submonoid HalfEnd)) where
  connection :=
    { form := fun _ => oneForm halfComponents
      smoothOn := fun _ x₀ => (contDiffOn_formInChartB_oneForm contDiffOn_halfComponents
        x₀).mono inter_subset_left
      mem_lieAlgebra := fun _ _ _ _ => mem_lieAlgebra_top _
      form_eq_zero := fun _ _ h => (h trivial).elim
      compatible := fun _ _ x _ v => by
        simp only [interiorBundle, bundle, mfderiv_const, one_mul, mul_one]
        exact (add_zero _).symm }
  higgs := (poleFields (G := (⊤ : Submonoid HalfEnd)) halfTriple
    fun _ => Submodule.subset_span (mem_lieAlgebra_top _)).higgs

/-- **Where spin one half occurs the remainder is less singular than `y^(-1/2)`**: a connection
`y^(-1/2) X dy` with `X` of spin one half is not allowed. -/
theorem not_isNahmPole_halfFields :
    ¬ IsNahmPole metric HalfSpace.orientation halfTriple halfFields := by
  rintro ⟨-, ε, hε, hspin, h⟩
  have hε2 := hspin ⟨halfVector, Submodule.subset_span (mem_lieAlgebra_top _), halfVector_spin⟩
  obtain ⟨φ, i, u, v, e, C, ⟨hx, hφ, hp, -⟩, ⟨hu, hv, huv⟩, -, hb, -⟩ :=
    h _ param_zero_mem_boundary
  refine halfVector_spin.1 (normalConnection_eq_zero (r := fun y => (Real.sqrt y)⁻¹)
    (w := Real.sqrt) hφ hp hx contDiffOn_halfComponents (fun z _ μ => rfl) hu hv
    (fun z hz => (huv z hz).2.2.1) (fun z hz hpos => (hb z hz hpos 3).1) ?_ ?_ ?_)
  · have := (Real.continuous_sqrt.tendsto 1).comp (tendsto_height hφ hp hx)
    rw [Real.sqrt_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp [Real.sqrt_mul hs.le, Real.sqrt_inv]
  · simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  · have h0 : Tendsto (fun s : ℝ => C * s ^ (ε - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuous_rpow_const (q := ε - 1 / 2) (by linarith)).tendsto 0).const_mul C
      rw [Real.zero_rpow (by linarith), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg s), Real.sqrt_eq_rpow,
      show ε - 1 / 2 = 1 / 2 + (ε - 1) by ring, Real.rpow_add hs]
    ring

end SpinHalf

section Remainder

/-- The components `y^p ∑ w_μ dx^μ`. -/
def powerComponents (p : ℝ) (w : Fin 4 → 𝔸) (z : Coord) (μ : Fin 4) : 𝔸 := z 3 ^ p • w μ

/-- They are smooth where `y > 0`. -/
theorem contDiffOn_powerComponents (p : ℝ) (w : Fin 4 → 𝔸) :
    ContDiffOn ℝ ∞ (powerComponents p w) {z : Coord | 0 < z 3} :=
  contDiffOn_pi.2 fun _ => (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn).rpow_const_of_ne
    fun _ h => ne_of_gt h).smul contDiffOn_const

/-- The fields with connection `y^p ∑ w_μ dx^μ` and one-form `y⁻¹ ∑ x_μ dx^μ`. -/
def powerFields (p : ℝ) (w x : Fin 4 → 𝔸) : Fields (bundle (⊤ : Submonoid 𝔸)) where
  connection :=
    { form := fun _ => oneForm (powerComponents p w)
      smoothOn := fun _ x₀ => (contDiffOn_formInChartB_oneForm (contDiffOn_powerComponents p w)
        x₀).mono inter_subset_left
      mem_lieAlgebra := fun _ _ _ _ => mem_lieAlgebra_top _
      form_eq_zero := fun _ _ h => (h trivial).elim
      compatible := fun _ _ x _ v => by
        simp only [interiorBundle, bundle, mfderiv_const, one_mul, mul_one]
        exact (add_zero _).symm }
  higgs := (fields (G := (⊤ : Submonoid 𝔸)) (powerComponents (-1) x)
    (contDiffOn_powerComponents _ _) fun _ _ => Submodule.subset_span (mem_lieAlgebra_top _)).higgs

variable {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)}

/-- In a product chart of the flat metric the normal coordinate vector at the boundary is normal. -/
theorem jacobianWithin_normal (hφ : IsOrientedChart HalfSpace.orientation φ)
    (hp : IsProductChart metric φ) {z : Coord} (hz : z ∈ domain φ) (h3 : z 3 = 0) (a : Fin 3) :
    jacobianWithin φ z 3 a.castSucc = 0 := by
  have h := (Manifold.halfSpaceFlatMetric_inner 4 _ _ _).symm.trans (hp.2.1 z hz).1
  rw [frame_eq_jacobianWithin hφ.1 hz] at h
  simp only [← map_smul, ← map_sum, inner_reorder] at h
  have h' : ∑ c : Fin 3, jacobianWithin φ z 3 c.castSucc ^ 2 = 0 := by
    have h33 := (jacobianWithin_boundary hφ hp hz h3).2.1
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← sq] at h
    rw [Fin.sum_univ_castSucc, show Fin.last 3 = (3 : Fin 4) from rfl, h33] at h
    linarith
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h' a (Finset.mem_univ a))

/-- The components of `y^p ∑ w_μ dx^μ` in another chart, on its normal line at `0`. -/
theorem component_powerComponents (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half)
    (hx : param chart 0 ∈ φ.source) (p : ℝ) (w : Fin 4 → 𝔸) (μ : Fin 4) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), component φ (oneForm (powerComponents p w))
        (coords φ (param chart 0) + s • (Pi.single 3 1 : Coord)) μ =
      coords chart (param φ (coords φ (param chart 0) + s • (Pi.single 3 1 : Coord))) 3 ^ p •
        ∑ ν, jacobianWithin φ (coords φ (param chart 0) + s • (Pi.single 3 1 : Coord)) μ ν • w ν := by
  filter_upwards [eventually_mem_domain (coords_mem_domain hx) (coords_zero hφ hx)] with s hs
  have hpos := (coords_param_pos_iff hφ chart_mem_maximalAtlas hs.1 (mem_source_chart _)).2 hs.2
  refine (component_eq_sum _ hφ chart_mem_maximalAtlas hs.1 hs.2 (mem_source_chart _) μ).trans ?_
  rw [show domain φ ∩ param φ ⁻¹' chart.source = domain φ from
    inter_eq_left.2 fun w _ => mem_source_chart (param φ w), Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [smul_comm]
  exact congrArg _ (congrFun (higgsIn_fields (G := (⊤ : Submonoid 𝔸))
    (hf := contDiffOn_powerComponents p w)
    (hmem := fun _ _ => Submodule.subset_span (mem_lieAlgebra_top _)) hpos) ν)

/-- A component of a pole `y⁻¹ ∑ w_μ dx^μ` that is `O(y^(ε-1))` in a gauge, up to a bounded term,
vanishes at the boundary. -/
theorem sum_jacobianWithin_eq_zero (hφ : IsOrientedChart HalfSpace.orientation φ)
    (hp : IsProductChart metric φ) (hx : param chart 0 ∈ φ.source) {w : Fin 4 → 𝔸} {μ : Fin 4}
    {u v : Coord → 𝔸} (hu : ContDiffOn ℝ ∞ u (domain φ)) (hv : ContDiffOn ℝ ∞ v (domain φ))
    (huv : ∀ z ∈ domain φ, u z * v z = 1) {D : Coord → 𝔸} {d : 𝔸}
    (hD : Tendsto (fun s : ℝ => D (coords φ (param chart 0) + s • (Pi.single 3 1 : Coord)))
      (𝓝[>] 0) (𝓝 d)) {C ε : ℝ} (hε : 0 < ε)
    (hb : ∀ z ∈ domain φ, 0 < z 3 → ‖v z * component φ (oneForm (powerComponents (-1) w)) z μ *
      u z + D z‖ ≤ C * z 3 ^ (ε - 1)) :
    ∑ ν, jacobianWithin φ (coords φ (param chart 0)) μ ν • w ν = 0 := by
  have hcomp := component_powerComponents hφ.1 hx (-1) w μ
  have hrat := tendsto_height hφ hp hx
  set z := coords φ (param chart 0) with hzdef
  have hz : z ∈ domain φ := coords_mem_domain hx
  have h3 : z 3 = 0 := coords_zero hφ.1 hx
  set line : ℝ → Coord := fun s => z + s • (Pi.single 3 1 : Coord) with hline
  have hlz : Tendsto line (𝓝[>] 0) (𝓝 z) := by
    have h0 : Continuous line := by fun_prop
    simpa [hline] using (h0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hlt : Tendsto line (𝓝[>] 0) (𝓝[domain φ] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hlz, (eventually_mem_domain hz h3).mono fun s hs => hs.1⟩
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun s => s • (v (line s) *
      component φ (oneForm (powerComponents (-1) w)) (line s) μ * u (line s))) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_of_bound (w := (0 : 𝔸)) (C := C) hε
      (f := fun s => v (line s) * component φ (oneForm (powerComponents (-1) w)) (line s) μ *
        u (line s) + D (line s)) ?_).sub (hid.smul hD)
    · rw [zero_smul, sub_zero] at h
      exact h.congr fun s => by rw [smul_add, add_sub_cancel_right]
    · filter_upwards [eventually_mem_domain hz h3] with s hs
      simpa [hline, h3] using hb _ hs.1 hs.2
  have hJ : Tendsto (fun s => ∑ ν, jacobianWithin φ (line s) μ ν • w ν) (𝓝[>] 0)
      (𝓝 (∑ ν, jacobianWithin φ z μ ν • w ν)) :=
    tendsto_finsetSum _ fun ν _ => ((((continuous_apply ν).comp_continuousOn
      (((contDiffOn_change hφ.1).continuousOn_fderivWithin (uniqueDiffOn_domain φ)
        (by simp)).clm_apply (continuousOn_const (c := (Pi.single μ 1 : Coord))))) z
          hz).tendsto.comp hlt).smul_const _
  have h2 := hrat.smul ((((hv z hz).continuousWithinAt.tendsto.comp hlt).mul hJ).mul
    ((hu z hz).continuousWithinAt.tendsto.comp hlt))
  have h0 : v z * (∑ ν, jacobianWithin φ z μ ν • w ν) * u z = 0 := by
    rw [← one_smul ℝ (_ * u z)]
    refine tendsto_nhds_unique h2 (h1.congr' ?_)
    filter_upwards [hcomp] with s hs
    simp only [hline] at hs ⊢
    rw [hs, Real.rpow_neg_one]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Function.comp_apply]
  calc _ = u z * (v z * (∑ ν, jacobianWithin φ z μ ν • w ν) * u z) * v z := by
        simp only [← mul_assoc, huv z hz, one_mul]
        rw [mul_assoc, huv z hz, mul_one]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

/-- **The normal component of `Φ` has no pole**: with `y⁻¹ t₀ dy` added the model has no Nahm pole. -/
theorem not_isNahmPole_normalPole (hne : t 0 ≠ 0) :
    ¬ IsNahmPole metric HalfSpace.orientation t (powerFields 0 0 (Fin.snoc t (t 0))) := by
  rintro ⟨-, ε, hε, -, h⟩
  obtain ⟨φ, i, u, v, e, C, ⟨hx, hφ, hp, -⟩, ⟨hu, hv, huv⟩, -, hb, -⟩ :=
    h _ param_zero_mem_boundary
  have h0 := sum_jacobianWithin_eq_zero (w := (Fin.snoc t (t 0) : Fin 4 → 𝔸)) (μ := 3)
    (D := 0) (C := C) hφ hp hx hu hv (fun z hz => (huv z hz).2.2.1) tendsto_const_nhds hε
    fun z hz hpos => by
      have := (hb z hz hpos 3).2
      rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last, smul_zero, sub_zero] at this
      rw [Pi.zero_apply, add_zero]
      exact this
  have hz := coords_mem_domain hx
  have h3 := coords_zero hφ.1 hx
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, show Fin.last 3 = (3 : Fin 4) from rfl,
    (jacobianWithin_boundary hφ hp hz h3).2.1] at h0
  refine hne ?_
  simpa [jacobianWithin_normal hφ hp hz h3] using h0

/-- **The tangential connection has no pole**: with `A = y⁻¹ t₀ dx⁰` the model has no Nahm pole. -/
theorem not_isNahmPole_tangentialPole (hne : t 0 ≠ 0) :
    ¬ IsNahmPole metric HalfSpace.orientation t
      (powerFields (-1) (Pi.single 0 (t 0)) (Fin.snoc t 0)) := by
  rintro ⟨-, ε, hε, -, h⟩
  obtain ⟨φ, i, u, v, e, C, ⟨hx, hφ, hp, -⟩, ⟨hu, hv, huv⟩, -, hb, -⟩ :=
    h _ param_zero_mem_boundary
  have hz := coords_mem_domain hx
  have h3 := coords_zero hφ.1 hx
  have hJ (a : Fin 3) : jacobianWithin φ (coords φ (param chart 0)) a.castSucc 0 = 0 := by
    have h0 := sum_jacobianWithin_eq_zero (w := Pi.single 0 (t 0)) (μ := a.castSucc)
      (D := fun z => v z * fderiv ℝ u z (Pi.single a.castSucc 1)) (C := C) hφ hp hx hu hv
      (fun z hz => (huv z hz).2.2.1) (tendsto_gauge hφ.1 hx hu hv _) hε
      fun z hz hpos => (hb z hz hpos a.castSucc).1
    simpa [Pi.single_apply, hne] using h0
  refine (jacobianWithin_boundary hφ hp hz h3).1.ne' (Matrix.det_eq_zero_of_column_eq_zero 0 hJ)

/-- **Only the centraliser of the whole triple must vanish at the boundary**: beside the pole the
connection `A = y^(-1/4) ∑ tₐ dxᵃ` is allowed, as the `tₐ` are commutators of each other. -/
theorem isNahmPole_commutatorConnection (h0 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h1 : t 1 * t 2 - t 2 * t 1 = t 0) (h2 : t 2 * t 0 - t 0 * t 2 = t 1) :
    IsNahmPole metric HalfSpace.orientation t
      (powerFields (-(1 / 4)) (Fin.snoc t 0) (Fin.snoc t 0)) := by
  have hmem (x : 𝔸) : x ∈ Submodule.span ℝ (Gauge.lieAlgebra (⊤ : Submonoid 𝔸)) :=
    Submodule.subset_span (mem_lieAlgebra_top x)
  have hc (p : ℝ) (w : Fin 4 → 𝔸) {z : Coord} (hz : 0 < z 3) :
      component chart (oneForm (powerComponents p w)) z = powerComponents p w z :=
    higgsIn_fields (G := (⊤ : Submonoid 𝔸)) (hf := contDiffOn_powerComponents p w)
      (hmem := fun _ _ => hmem _) hz
  have hA {z : Coord} (hz : 0 < z 3) : (powerFields (-(1 / 4)) (Fin.snoc t 0)
      (Fin.snoc t 0)).connectionIn chart PUnit.unit z = _ := hc _ _ hz
  have hH {z : Coord} (hz : 0 < z 3) : (powerFields (-(1 / 4)) (Fin.snoc t 0)
      (Fin.snoc t 0)).higgsIn chart PUnit.unit z = _ := hc _ _ hz
  refine ⟨⟨fun _ => hmem _, h0, h1, h2⟩, 3 / 4, by norm_num, fun _ => by norm_num, fun x _ => ⟨chart,
    PUnit.unit, 1, 1, fun _ => 1, ‖(Fin.snoc t 0 : Fin 4 → 𝔸)‖,
    ⟨mem_source_chart x, isOrientedChart_chart, isProductChart_chart, subset_univ _⟩,
    ⟨contDiffOn_const, contDiffOn_const, fun z _ => ⟨trivial, trivial, by simp, by simp⟩⟩,
    ⟨fun _ _ => contDiffOn_const, fun z hz => ⟨by simp, ?_⟩⟩, fun z _ hpos μ => ⟨?_, ?_⟩,
    fun ℓ hℓ z₀ _ _ => ⟨fun a => ?_, ?_⟩⟩⟩
  · ext b c
    simp [gram_chart (mem_domain_chart.1 hz), Matrix.one_apply]
  · rw [hA hpos, powerComponents, show (3 / 4 - 1 : ℝ) = -(1 / 4) by norm_num, mul_comm]
    simpa [norm_smul, Real.rpow_nonneg hpos.le, abs_of_nonneg] using
      mul_le_mul_of_nonneg_left (norm_le_pi_norm (Fin.snoc t 0 : Fin 4 → 𝔸) μ)
        (Real.rpow_nonneg hpos.le (-(1 / 4)))
  · rw [hH hpos, powerComponents, Real.rpow_neg_one]
    refine (le_of_eq ?_).trans (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hpos.le _))
    induction μ using Fin.lastCases <;> simp [Matrix.one_apply]
  · have h (a : Fin 3) : ℓ (t a) = 0 := by
      fin_cases a
      · exact h1 ▸ hℓ 1 _ (hmem _)
      · exact h2 ▸ hℓ 2 _ (hmem _)
      · exact h0 ▸ hℓ 0 _ (hmem _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hA hz.2]
    simp [powerComponents, h]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hH hz.2, powerComponents, show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
    simp

end Remainder

section Principal

open scoped Matrix.Norms.Frobenius

open Gauge.PrincipalTripleSanity

/-- The example of the source: the principal triple of `SU(2)`. -/
theorem exists_solution_with_nahmPole :
    Gauge.IsPrincipalTriple (Matrix.specialUnitaryGroup (Fin 2) ℂ) standardTriple ∧
      ∃ F : Fields (bundle (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
        IsSolution metric HalfSpace.orientation F ∧
          IsNahmPole metric HalfSpace.orientation standardTriple F := by
  obtain ⟨hmem, ⟨h0, h1, h2⟩, -⟩ := isPrincipalTriple_standardTriple
  exact ⟨isPrincipalTriple_standardTriple,
    poleFields standardTriple fun a => Submodule.subset_span (hmem a),
    isSolution_poleFields _ h0 h1 h2, isNahmPole_poleFields _ h0 h1 h2⟩

end Principal

end KapustinWitten.NahmPoleSanity

end
