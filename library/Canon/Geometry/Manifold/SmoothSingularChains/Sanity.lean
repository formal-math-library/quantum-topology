import Canon.Geometry.Manifold.SmoothSingularChains
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `Manifold.smoothSingularChainComplex`

The chain groups are free on the smooth singular simplices, the boundary of a simplex is the
alternating sum of its faces, and a face omits one vertex. A smooth simplex is a simplex of the
singular simplicial set of Mathlib, with the same faces. On the real line the boundary of the unit
interval is its end point minus its starting point. The boundary of the standard triangle consists
of its three edges, and the loop round the circle is a cycle. A path with a corner is not a smooth
simplex, nor is one of finite order of differentiability, while a smooth path that is not analytic
is one. A path that leaves the end point of the half-line with speed one is no smooth simplex.
Constant simplices give the chain complex of a point.
-/

namespace Manifold.smoothSingularChainComplex

open CategoryTheory
open scoped Manifold ContDiff

universe u

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- In degree `k` the complex is the free abelian group on the smooth singular `k`-simplices. -/
theorem X_eq (k : ℕ) :
    (smoothSingularChainComplex I M).X k = ModuleCat.of ℤ (SmoothSimplex I M k →₀ ℤ) :=
  rfl

/-- The boundary map is the alternating sum of the face maps, each the linear extension of
the composition with the inclusion of a face of the standard simplex. -/
theorem d_eq (k : ℕ) :
    ((smoothSingularChainComplex I M).d (k + 1) k).hom =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
        (Finsupp.lmapDomain ℤ ℤ (SmoothSimplex.comap i.succAbove) :
          (SmoothSimplex I M (k + 1) →₀ ℤ) →ₗ[ℤ] (SmoothSimplex I M k →₀ ℤ)) := by
  have h1 : ((smoothSingularChainComplex I M).d (k + 1) k).hom =
      (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • (smoothSingularChains I M).δ i).hom :=
    congrArg ModuleCat.Hom.hom (AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ k)
  have h2 : (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • (smoothSingularChains I M).δ i).hom =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • ((smoothSingularChains I M).δ i).hom := by
    rw [ModuleCat.hom_sum]
    exact Finset.sum_congr rfl fun i _ => ModuleCat.hom_zsmul _ _
  exact h1.trans h2

/-- The boundary of a smooth singular simplex is the alternating sum of its faces. -/
theorem d_single (k : ℕ) (σ : SmoothSimplex I M (k + 1)) :
    ((smoothSingularChainComplex I M).d (k + 1) k).hom (Finsupp.single σ 1) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.comap i.succAbove) (1 : ℤ) := by
  refine (LinearMap.congr_fun (d_eq I M k) _).trans ?_
  change (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
    (Finsupp.lmapDomain ℤ ℤ (SmoothSimplex.comap i.succAbove) :
      (SmoothSimplex I M (k + 1) →₀ ℤ) →ₗ[ℤ] (SmoothSimplex I M k →₀ ℤ)))
        (Finsupp.single σ 1) = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

omit [IsManifold I ∞ M] in
/-- The `i`-th face of `σ` sends the vertices `e_0, …, e_k` of the standard `k`-simplex, in
order, to the values of `σ` at the vertices other than `e_i`. -/
theorem comap_succAbove_vertex (k : ℕ) (σ : SmoothSimplex I M (k + 1)) (i : Fin (k + 2))
    (j : Fin (k + 1)) :
    (σ.comap i.succAbove).1 (stdSimplex.vertex j) = σ.1 (stdSimplex.vertex (i.succAbove j)) :=
  congrArg σ.1 (stdSimplex.map_vertex _ _)

/-- The boundary of a boundary vanishes. -/
theorem d_comp_d (k : ℕ) :
    (smoothSingularChainComplex I M).d (k + 2) (k + 1) ≫
      (smoothSingularChainComplex I M).d (k + 1) k = 0 :=
  HomologicalComplex.d_comp_d _ _ _ _

omit [IsManifold I ∞ M] in
/-- A smooth singular simplex is a singular simplex: it is continuous. -/
theorem continuous_coe (k : ℕ) (σ : SmoothSimplex I M k) : Continuous σ.1 := by
  obtain ⟨U, g, -, hsub, hg, hσ⟩ := σ.2
  have h : Continuous fun x : stdSimplex ℝ (Fin (k + 1)) => g x :=
    hg.continuousOn.comp_continuous continuous_subtype_val fun x => hsub x.2
  exact h.congr hσ

open Simplicial in
omit [IsManifold I ∞ M] in
/-- A smooth singular simplex is a singular simplex of the space `M`, and its faces are the faces
in the singular simplicial set of `M`. -/
theorem exists_singularSimplex (k : ℕ) (σ : SmoothSimplex I M (k + 1)) :
    ∃ τ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k + 1⦌,
      (∀ x, (TopCat.of M).toSSetObjEquiv _ τ x = σ.1 x) ∧
        ∀ (i : Fin (k + 2)) (x : stdSimplex ℝ (Fin (k + 1))),
          (TopCat.of M).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of M)).δ i τ) x =
            (σ.comap i.succAbove).1 x := by
  have h (x : stdSimplex ℝ (Fin (k + 1 + 1))) : (TopCat.of M).toSSetObjEquiv _
      (((TopCat.of M).toSSetObjEquiv (.op ⦋k + 1⦌)).symm ⟨σ.1, continuous_coe I M _ σ⟩) x =
        σ.1 x :=
    rfl
  exact ⟨_, h, fun i x => h (stdSimplex.map i.succAbove x)⟩

/-- The constant smooth singular `k`-simplex at a point of `M`. -/
def const (k : ℕ) (p : M) : SmoothSimplex I M k :=
  ⟨fun _ => p, Set.univ, fun _ => p, isOpen_univ, Set.subset_univ _, contMDiffOn_const,
    fun _ => rfl⟩

/-- The smooth singular `0`-simplices of `M` are the points of `M`: every map from the one-point
simplex is smooth. -/
def zeroSimplexEquiv : SmoothSimplex I M 0 ≃ M where
  toFun σ := σ.1 (stdSimplex.vertex 0)
  invFun p := const I M 0 p
  left_inv σ :=
    have : Subsingleton (stdSimplex ℝ (Fin (0 + 1))) :=
      inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
    Subtype.ext (funext fun _ => congrArg σ.1 (Subsingleton.elim _ _))
  right_inv _ := rfl

/-- The boundary of a constant simplex: all its faces are the constant simplex of one dimension
less, so the signs add up. -/
theorem d_const (k : ℕ) (p : M) :
    ((smoothSingularChainComplex I M).d (k + 1) k).hom (Finsupp.single (const I M (k + 1) p) 1) =
      (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (const I M k p) (1 : ℤ) := by
  rw [d_single, Finset.sum_smul]
  rfl

/-- A constant `1`-simplex has boundary zero. -/
theorem d_const_one (p : M) :
    ((smoothSingularChainComplex I M).d 1 0).hom (Finsupp.single (const I M 1 p) 1) = 0 := by
  rw [d_const]
  simp [Fin.sum_univ_two]
  rfl

/-- The boundary of a constant `2`-simplex is the constant `1`-simplex. -/
theorem d_const_two (p : M) :
    ((smoothSingularChainComplex I M).d 2 1).hom (Finsupp.single (const I M 2 p) 1) =
      Finsupp.single (const I M 1 p) 1 := by
  rw [d_const]
  simp [Fin.sum_univ_three]
  rfl

end General

section Line

/-- The unit interval, as a smooth singular `1`-simplex of the real line: the path from `0` at
the vertex `e_0` to `1` at the vertex `e_1`. -/
def unitInterval : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1 :=
  ⟨fun x => x.1 1, Set.univ, fun x => x 1, isOpen_univ, Set.subset_univ _,
    (contDiff_apply ℝ ℝ (1 : Fin 2)).contMDiff.contMDiffOn, fun _ => rfl⟩

/-- The boundary of the unit interval is its end point minus its starting point. -/
theorem d_unitInterval :
    ((smoothSingularChainComplex 𝓘(ℝ, ℝ) ℝ).d 1 0).hom (Finsupp.single unitInterval 1) =
      Finsupp.single (const 𝓘(ℝ, ℝ) ℝ 0 1) 1 - Finsupp.single (const 𝓘(ℝ, ℝ) ℝ 0 0) 1 := by
  have h0 : unitInterval.comap (Fin.succAbove (0 : Fin 2)) = const 𝓘(ℝ, ℝ) ℝ 0 1 := by
    refine Subtype.ext (funext fun x => ?_)
    change (stdSimplex.map (Fin.succAbove (0 : Fin 2)) x : Fin 2 → ℝ) 1 = 1
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, ← stdSimplex.sum_eq_one x]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    fin_cases j
    simp
  have h1 : unitInterval.comap (Fin.succAbove (1 : Fin 2)) = const 𝓘(ℝ, ℝ) ℝ 0 0 := by
    refine Subtype.ext (funext fun x => ?_)
    change (stdSimplex.map (Fin.succAbove (1 : Fin 2)) x : Fin 2 → ℝ) 1 = 0
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    fin_cases j
    simp at hj
  rw [d_single, Fin.sum_univ_two, h0, h1]
  simp
  exact (sub_eq_add_neg _ _).symm

/-- When a smooth singular `1`-simplex of the real line is a function `f` of `t - 1/2`, where `t`
runs from `0` to `1`, then `f` is smooth at `0`. -/
theorem contDiffAt_of_isSmoothOnSimplex {f : ℝ → ℝ}
    (h : IsSmoothOnSimplex 𝓘(ℝ, ℝ) ℝ 1 fun x : stdSimplex ℝ (Fin 2) => f (x.1 1 - 1 / 2)) :
    ContDiffAt ℝ ∞ f 0 := by
  obtain ⟨U, g, hU, hΔU, hg, hgσ⟩ := h
  let p : ℝ → Fin 2 → ℝ := fun t => ![1 / 2 - t, 1 / 2 + t]
  have hp : ContDiff ℝ ∞ p := contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_const.sub contDiff_id
    · exact contDiff_const.add contDiff_id
  have hpΔ : ∀ t : ℝ, t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) → p t ∈ stdSimplex ℝ (Fin 2) := by
    intro t ht
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact sub_nonneg.2 ht.2
      · exact neg_le_iff_add_nonneg'.1 ht.1
    · simp [p, Fin.sum_univ_two]
      ring
  have hgd : ContDiffAt ℝ ∞ g (p 0) := (contMDiffOn_iff_contDiffOn.1 hg).contDiffAt
    (hU.mem_nhds (hΔU (hpΔ 0 (by norm_num))))
  refine (hgd.comp 0 hp.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
    with t ht
  have key : g (p t) = f (p t 1 - 1 / 2) := hgσ ⟨p t, hpΔ t ht⟩
  rw [Function.comp_apply, key]
  simp [p]

/-- Non-example: the path `t ↦ |t - 1/2|` in the real line has a corner, so it is not a smooth
singular simplex. -/
theorem not_isSmoothOnSimplex_corner :
    ¬ IsSmoothOnSimplex 𝓘(ℝ, ℝ) ℝ 1 fun x : stdSimplex ℝ (Fin 2) => |x.1 1 - 1 / 2| := fun h =>
  not_differentiableAt_abs_zero
    ((contDiffAt_of_isSmoothOnSimplex (f := abs) h).differentiableAt (by simp))

/-- The derivative of `|t| t ^ (n + 1)` is `(n + 2) |t| t ^ n`. -/
theorem hasDerivAt_abs_mul_pow (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => |t| * t ^ (n + 1)) ((n + 2) * (|t| * t ^ n)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (((hasDerivAt_pow (n + 2) t).neg).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [abs_of_neg ht]; push_cast; ring
    · filter_upwards [Iio_mem_nhds ht] with s hs
      rw [abs_of_neg hs]; simp; ring
  · rw [hasDerivAt_iff_tendsto_slope]
    have hc : Filter.Tendsto (fun s : ℝ => |s| * s ^ n) (nhds 0)
        (nhds ((n + 2) * (|0| * 0 ^ n))) := by
      have : Continuous fun s : ℝ => |s| * s ^ n := by fun_prop
      simpa using this.tendsto 0
    refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    rw [slope_def_field]
    field_simp
    simp
    ring
  · refine ((hasDerivAt_pow (n + 2) t).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [abs_of_pos ht]; push_cast; ring
    · filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs]; ring

/-- Non-example: the path `t ↦ |t - 1/2| (t - 1/2) ^ n` in the real line is `n` times continuously
differentiable, but not a smooth singular simplex. -/
theorem not_isSmoothOnSimplex_abs_mul_pow (n : ℕ) :
    ¬ IsSmoothOnSimplex 𝓘(ℝ, ℝ) ℝ 1
      fun x : stdSimplex ℝ (Fin 2) => |x.1 1 - 1 / 2| * (x.1 1 - 1 / 2) ^ n := by
  refine fun h => absurd (contDiffAt_of_isSmoothOnSimplex (f := fun t => |t| * t ^ n) h) ?_
  clear h
  induction n with
  | zero =>
    exact fun h => not_differentiableAt_abs_zero (by simpa using h.differentiableAt (by simp))
  | succ n ih =>
    refine fun h => ih ?_
    have hd : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ (fun t : ℝ => |t| * t ^ (n + 1)) t 1) 0 :=
      (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    refine (hd.const_smul ((n + 2 : ℝ)⁻¹)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    have hn : (n + 2 : ℝ) ≠ 0 := by positivity
    simp [(hasDerivAt_abs_mul_pow n t).hasFDerivAt.fderiv, inv_mul_cancel_left₀ hn]

/-- A smooth singular simplex need not be analytic: a path in the real line may rest for half of
the time and then move. -/
theorem isSmoothOnSimplex_expNegInvGlue :
    IsSmoothOnSimplex 𝓘(ℝ, ℝ) ℝ 1
      fun x : stdSimplex ℝ (Fin 2) => expNegInvGlue (x.1 1 - 1 / 2) :=
  ⟨Set.univ, fun x => expNegInvGlue (x 1 - 1 / 2), isOpen_univ, Set.subset_univ _,
    (expNegInvGlue.contDiff.comp ((contDiff_apply ℝ ℝ (1 : Fin 2)).sub
      contDiff_const)).contMDiff.contMDiffOn, fun _ => rfl⟩

/-- Non-example: the path with a corner occurs in no `1`-chain of the real line, since it is not
among the smooth singular simplices that generate the group of `1`-chains. -/
theorem ne_corner_of_mem_support (c : (smoothSingularChainComplex 𝓘(ℝ, ℝ) ℝ).X 1)
    (σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1)
    (_ : σ ∈ Finsupp.support (c : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1 →₀ ℤ)) :
    σ.1 ≠ fun x : stdSimplex ℝ (Fin 2) => |x.1 1 - 1 / 2| :=
  fun h => not_isSmoothOnSimplex_corner (h ▸ σ.2)

/-- Non-example: the path `t ↦ |t - 1/2| (t - 1/2) ^ n` is `n` times continuously differentiable,
but it occurs in no `1`-chain of the real line. -/
theorem ne_abs_mul_pow_of_mem_support (n : ℕ) (c : (smoothSingularChainComplex 𝓘(ℝ, ℝ) ℝ).X 1)
    (σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1)
    (_ : σ ∈ Finsupp.support (c : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1 →₀ ℤ)) :
    σ.1 ≠ fun x : stdSimplex ℝ (Fin 2) => |x.1 1 - 1 / 2| * (x.1 1 - 1 / 2) ^ n :=
  fun h => not_isSmoothOnSimplex_abs_mul_pow n (h ▸ σ.2)

/-- The path that rests for half of the time and then moves is smooth and not analytic. It occurs
in a `1`-chain of the real line. -/
theorem exists_mem_support_expNegInvGlue :
    ∃ (c : (smoothSingularChainComplex 𝓘(ℝ, ℝ) ℝ).X 1) (σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1),
      σ ∈ Finsupp.support (c : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1 →₀ ℤ) ∧
        σ.1 = fun x => expNegInvGlue (x.1 1 - 1 / 2) :=
  let σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1 := ⟨_, isSmoothOnSimplex_expNegInvGlue⟩
  ⟨Finsupp.single σ 1, σ, by simp, rfl⟩

end Line

section Circle

/-- The loop that runs once round the circle, as a smooth singular `1`-simplex. -/
noncomputable def circleLoop : SmoothSimplex (𝓡 1) Circle 1 :=
  ⟨fun x => Circle.exp (2 * Real.pi * x.1 1), Set.univ, fun x => Circle.exp (2 * Real.pi * x 1),
    isOpen_univ, Set.subset_univ _, (contMDiff_circleExp.comp (contDiff_const.mul
      (contDiff_apply ℝ ℝ (1 : Fin 2))).contMDiff).contMDiffOn, fun _ => rfl⟩

/-- The loop that runs once round the circle is a cycle. -/
theorem d_circleLoop :
    ((smoothSingularChainComplex (𝓡 1) Circle).d 1 0).hom (Finsupp.single circleLoop 1) = 0 := by
  have h (i : Fin 2) : circleLoop.comap i.succAbove = const (𝓡 1) Circle 0 1 := by
    refine (zeroSimplexEquiv (𝓡 1) Circle).injective ?_
    refine (comap_succAbove_vertex (𝓡 1) Circle 0 circleLoop i 0).trans ?_
    change Circle.exp (2 * Real.pi * _) = 1
    fin_cases i <;> simp
  rw [d_single, Fin.sum_univ_two, h, h]
  simp
  rfl

end Circle

section Triangle

/-- The edge of the standard triangle from the vertex `e_i` to the vertex `e_j`, as a smooth
singular `1`-simplex of the space around it. -/
noncomputable def edge (i j : Fin 3) : SmoothSimplex 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 1 :=
  ⟨fun x => x.1 0 • Pi.single i 1 + x.1 1 • Pi.single j 1, Set.univ,
    fun x => x 0 • Pi.single i 1 + x 1 • Pi.single j 1, isOpen_univ, Set.subset_univ _,
    (((contDiff_apply ℝ ℝ (0 : Fin 2)).smul contDiff_const).add
      ((contDiff_apply ℝ ℝ (1 : Fin 2)).smul contDiff_const)).contMDiff.contMDiffOn, fun _ => rfl⟩

/-- The standard triangle, as a smooth singular `2`-simplex of the space around it. -/
def triangle : SmoothSimplex 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 2 :=
  ⟨fun x => x.1, Set.univ, id, isOpen_univ, Set.subset_univ _, contMDiffOn_id, fun _ => rfl⟩

/-- The boundary of the standard triangle is the edge from `e_1` to `e_2`, minus the edge from
`e_0` to `e_2`, plus the edge from `e_0` to `e_1`. -/
theorem d_triangle :
    ((smoothSingularChainComplex 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).d 2 1).hom
        (Finsupp.single triangle 1) =
      Finsupp.single (edge 1 2) 1 - Finsupp.single (edge 0 2) 1 + Finsupp.single (edge 0 1) 1 := by
  have h (i : Fin 3) : triangle.comap i.succAbove = edge (i.succAbove 0) (i.succAbove 1) := by
    refine Subtype.ext (funext fun x => ?_)
    change (stdSimplex.map i.succAbove x : Fin 3 → ℝ) = _
    ext j
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
      Fin.sum_univ_two]
    simp [edge, Pi.single_apply, eq_comm]
    rfl
  rw [d_single, Fin.sum_univ_three, h, h, h]
  simp
  exact congrArg (· + Finsupp.single (edge 0 1) 1) (sub_eq_add_neg _ _).symm

end Triangle

section HalfLine

/-- Non-example: the path that leaves the end point of the half-line with speed one is not a smooth
singular simplex, since a smooth map of an open set to the half-line has derivative zero where it
takes the end point as its value. -/
theorem not_isSmoothOnSimplex_halfLine :
    ¬ IsSmoothOnSimplex (𝓡∂ 1) (EuclideanHalfSpace 1) 1 fun x => ⟨!₂[x.1 1], x.2.1 1⟩ := by
  rintro ⟨U, g, hU, hΔU, hg, hgσ⟩
  let p : ℝ → Fin 2 → ℝ := fun t => ![1 - t, t]
  have hp : ContDiff ℝ ∞ p := contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_const.sub contDiff_id
    · exact contDiff_id
  have hpΔ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : p t ∈ stdSimplex ℝ (Fin 2) :=
    ⟨fun i => by fin_cases i <;> simp [p, ht.1, ht.2], by simp [p]⟩
  let h : ℝ → ℝ := fun t => (g (p t)).1 0
  have h0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : h t = t :=
    congrArg (fun y : EuclideanHalfSpace 1 => y.1 0) (hgσ ⟨p t, hpΔ t ht⟩)
  have hd : DifferentiableAt ℝ h 0 := by
    have h1 := ((𝓡∂ 1).contMDiff (n := ∞)).comp_contMDiffOn hg
    have h2 := (contMDiffOn_iff_contDiffOn.1 h1).contDiffAt
      (hU.mem_nhds (hΔU (hpΔ 0 (by simp))))
    exact differentiableAt_euclidean.1 ((h2.comp 0 hp.contDiffAt).differentiableAt (by simp)) 0
  have h1 : deriv h 0 = 0 := IsLocalMin.deriv_eq_zero (.of_forall fun t => by
    rw [h0 0 (by simp)]
    exact (g (p t)).2)
  have h2 := (hasDerivWithinAt_id (0 : ℝ) (Set.Icc 0 1)).congr h0 (h0 0 (by simp))
  have h3 := (uniqueDiffOn_Icc zero_lt_one 0 (by simp)).eq_deriv _ h2 hd.hasDerivAt.hasDerivWithinAt
  simp [h1] at h3

/-- Non-example: the path that leaves the end point of the half-line with speed one occurs in no
`1`-chain of the half-line. It is smooth on the standard simplex, but extends to no smooth path on
a neighbourhood. -/
theorem ne_halfLine_of_mem_support
    (c : (smoothSingularChainComplex (𝓡∂ 1) (EuclideanHalfSpace 1)).X 1)
    (σ : SmoothSimplex (𝓡∂ 1) (EuclideanHalfSpace 1) 1)
    (_ : σ ∈ Finsupp.support (c : SmoothSimplex (𝓡∂ 1) (EuclideanHalfSpace 1) 1 →₀ ℤ)) :
    σ.1 ≠ fun x => ⟨!₂[x.1 1], x.2.1 1⟩ :=
  fun h => not_isSmoothOnSimplex_halfLine (h ▸ σ.2)

/-- The path at the distance `t ^ 2` from the end point of the half-line is a smooth singular
simplex. -/
theorem isSmoothOnSimplex_halfLine_sq :
    IsSmoothOnSimplex (𝓡∂ 1) (EuclideanHalfSpace 1) 1 fun x => ⟨!₂[x.1 1 ^ 2], sq_nonneg _⟩ :=
  ⟨Set.univ, (𝓡∂ 1).symm ∘ fun x => !₂[x 1 ^ 2], isOpen_univ, Set.subset_univ _,
    (𝓡∂ 1).contMDiffOn_symm.comp (contDiff_euclidean.2 fun _ => by
      simpa using (contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2).contMDiff.contMDiffOn
      fun x _ => ⟨⟨!₂[x 1 ^ 2], sq_nonneg _⟩, rfl⟩,
    fun x => (𝓡∂ 1).left_inv ⟨!₂[x.1 1 ^ 2], sq_nonneg _⟩⟩

end HalfLine

end Manifold.smoothSingularChainComplex
