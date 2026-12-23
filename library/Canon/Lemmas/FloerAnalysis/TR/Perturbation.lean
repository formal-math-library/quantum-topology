/-
Perturbations of a path of almost complex structures supported in charts.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Perturbations of paths of almost complex structures

An endomorphism `L` of the model space, multiplied by a cut off function `χ` of `s` and of the
coordinates of a chart, gives a smooth path of endomorphisms of the tangent spaces.  Finitely
many such paths `Y_i` give, for small parameters `a`, the conjugates
`J_a = (1 + Σ a_i Y_i) J (1 + Σ a_i Y_i)⁻¹` of a path `J` of almost complex structures: a smooth
family of such paths, equal to `J` where all `Y_i` vanish, whose derivative at `a = 0` is
`Σ a_i [Y_i, J]`.

## Main results

* `FloerAnalysis.contDiffOn_coefficients_chartEndomorphism`: the cut off path is smooth.
* `FloerAnalysis.exists_conjugateFamily`: the family of conjugates.
* `FloerAnalysis.exists_commutator_eq`: every vector is a value of a commutator with a complex
  structure at a given non-zero vector.
-/

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients

namespace FloerAnalysis

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a complex structure `j` and vectors `v ≠ 0` and `w`, some commutator `[L, j]` sends
`v` to `w`. -/
theorem exists_commutator_eq [FiniteDimensional ℝ E] {j : E →L[ℝ] E} (hj : ∀ u, j (j u) = -u)
    {v : E} (hv : v ≠ 0) (w : E) : ∃ L : E →L[ℝ] E, L (j v) - j (L v) = w := by
  have hind : LinearIndependent ℝ ![v, j v] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have h' : a • j v - b • v = 0 := by
      have := congrArg j h
      simpa [hj, sub_eq_add_neg] using this
    have h2 : (a * a + b * b) • v = 0 := by
      calc (a * a + b * b) • v = a • (a • v + b • j v) - b • (a • j v - b • v) := by module
        _ = 0 := by rw [h, h']; simp
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact ⟨by nlinarith [mul_self_nonneg a, mul_self_nonneg b],
        by nlinarith [mul_self_nonneg a, mul_self_nonneg b]⟩
    · exact absurd h3 hv
  obtain ⟨φ, hφ0, hφ1⟩ : ∃ φ : E →L[ℝ] ℝ, φ v = 0 ∧ φ (j v) = 1 := by
    obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_le_ker_of_notMem (p := Submodule.span ℝ {v})
      (v := j v) fun h => by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
        have h2 := LinearIndependent.pair_iff.1 hind c (-1) (by rw [hc]; simp)
        norm_num at h2
    refine ⟨LinearMap.toContinuousLinearMap ((φ (j v))⁻¹ • φ), ?_, ?_⟩
    · simp [LinearMap.mem_ker.1 (hφ' (Submodule.mem_span_singleton_self v))]
    · simp [hφ]
  exact ⟨φ.smulRight w, by simp [hφ0, hφ1]⟩

/-- In a complete normed algebra the derivative at `r = 0` of the conjugates of `c` by `1 + r l` is
the commutator of `l` and `c`. -/
theorem hasDerivAt_mul_inverse {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (l c : R) : HasDerivAt (fun r : ℝ => (1 + r • l) * (c * Ring.inverse (1 + r • l)))
      (l * c - c * l) 0 := by
  have hf : HasDerivAt (fun r : ℝ => 1 + r • l) l 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const l).const_add 1
  have hinv : HasDerivAt (fun r : ℝ => Ring.inverse (1 + r • l)) (-l) 0 := by
    simpa [Function.comp_def] using (hasFDerivAt_ringInverse (1 : Rˣ)).comp_hasDerivAt_of_eq 0 hf
      (by simp)
  exact (hf.mul ((hasDerivAt_const (0 : ℝ) c).mul hinv)).congr_deriv (by simp [sub_eq_add_neg])

/-- The derivative at `0` of the conjugates of an endomorphism `c` by `f r = 1 + r L` is the
commutator of `L` and `c`. -/
theorem hasDerivAt_conjugate [CompleteSpace E] {f : ℝ → E →L[ℝ] E} {L : E →L[ℝ] E}
    (hf : ∀ r : ℝ, f r = ContinuousLinearMap.id ℝ E + r • L) (c : E →L[ℝ] E) :
    HasDerivAt (fun r => (f r).comp (c.comp (f r).inverse)) (L.comp c - c.comp L) 0 := by
  have h := hasDerivAt_mul_inverse L c
  simp only [ContinuousLinearMap.ringInverse_eq_inverse] at h
  rw [funext hf]
  exact h

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

open Classical in
/-- The endomorphism `L` of the model space times the function `χ` of `s` and of the coordinates,
carried to the tangent spaces by the chart at `x₀`, and zero outside the chart. -/
noncomputable def chartEndomorphism (x₀ : X) (χ : ℝ × E → ℝ) (L : E →L[ℝ] E) :
    EndomorphismPath 𝓘(ℝ, E) X := fun s x =>
  if x ∈ (chartAt E x₀).source then
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x)).comp
      ((χ (s, extChartAt 𝓘(ℝ, E) x₀ x) • L).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x))
  else 0

/-- The value of the cut off path in the chart. -/
theorem chartEndomorphism_of_mem {x₀ x : X} (χ : ℝ × E → ℝ) (L : E →L[ℝ] E) (s : ℝ)
    (hx : x ∈ (chartAt E x₀).source) :
    chartEndomorphism x₀ χ L s x =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x)).comp
        ((χ (s, extChartAt 𝓘(ℝ, E) x₀ x) • L).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x)) :=
  if_pos hx

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The derivative of a chart followed by that of its inverse is the identity. -/
theorem mfderiv_extChartAt_symm_comp {x₀ x : X} (hx : x ∈ (chartAt E x₀).source) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x)).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x) = ContinuousLinearMap.id ℝ _ := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E))
    (x := x₀) (y := x) (by rwa [extChartAt_source])
  rwa [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h

/-- The derivative of the inverse of a chart followed by that of the chart is the identity. -/
theorem mfderiv_extChartAt_comp_symm {x₀ x : X} (hx : x ∈ (chartAt E x₀).source) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x)) =
        ContinuousLinearMap.id ℝ _ := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hx' : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E))
    ((extChartAt 𝓘(ℝ, E) x₀).map_source hx')
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ,
    (extChartAt 𝓘(ℝ, E) x₀).left_inv hx'] at h
  exact h

/-- In its own chart the cut off path has the coefficients `χ • L`. -/
theorem coefficients_chartEndomorphism_self {x₀ : X} {χ : ℝ × E → ℝ} {L : E →L[ℝ] E} {p : ℝ × E}
    (hp : p.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    coefficients (chartEndomorphism x₀ χ L) x₀ p = χ p • L := by
  set x := (extChartAt 𝓘(ℝ, E) x₀).symm p.2 with hx
  have hxs : x ∈ (chartAt E x₀).source := by
    have := (extChartAt 𝓘(ℝ, E) x₀).map_target hp
    rwa [extChartAt_source] at this
  have hy : extChartAt 𝓘(ℝ, E) x₀ x = p.2 := (extChartAt 𝓘(ℝ, E) x₀).right_inv hp
  have h1 := mfderiv_extChartAt_comp_symm hxs
  refine ContinuousLinearMap.ext fun v => ?_
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x
    (chartEndomorphism x₀ χ L p.1 x
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm p.2 v)) = χ p • L v
  rw [chartEndomorphism_of_mem χ L p.1 hxs, ← hy]
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x)
      ((χ (p.1, extChartAt 𝓘(ℝ, E) x₀ x) • L)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
            (extChartAt 𝓘(ℝ, E) x₀ x) v)))) = _
  rw [hy]
  rw [hy] at h1
  refine (ContinuousLinearMap.ext_iff.1 h1 _).trans ?_
  exact congrArg (fun u => (χ p • L) u) (ContinuousLinearMap.ext_iff.1 h1 v)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The cut off path vanishes off the image of the support of the cut off function. -/
theorem chartEndomorphism_eq_zero {x₀ x : X} {χ : ℝ × E → ℝ} {L : E →L[ℝ] E} {s : ℝ}
    (h : x ∈ (chartAt E x₀).source → χ (s, extChartAt 𝓘(ℝ, E) x₀ x) = 0) :
    chartEndomorphism x₀ χ L s x = 0 := by
  by_cases hx : x ∈ (chartAt E x₀).source
  · rw [chartEndomorphism_of_mem χ L s hx]
    refine ContinuousLinearMap.ext fun v => ?_
    show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x)
      ((χ (s, extChartAt 𝓘(ℝ, E) x₀ x) • L)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x v)) = 0
    rw [h hx, zero_smul]
    exact map_zero _
  · exact if_neg hx

/-- A smooth cut off function with compact support in a chart gives a path whose coefficients
are smooth in every chart. -/
theorem contDiffOn_coefficients_chartEndomorphism [FiniteDimensional ℝ E] [T2Space X] {x₀ : X}
    {χ : ℝ × E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) (L : E →L[ℝ] E) (x₁ : X) :
    ContDiffOn ℝ ∞ (coefficients (chartEndomorphism x₀ χ L) x₁)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  refine contDiffOn_coefficients ?_ x₁
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) x₀ with he
  set C := (extChartAt 𝓘(ℝ, E) x₀).symm '' (Prod.snd '' tsupport χ) with hC
  have hCt : Prod.snd '' tsupport χ ⊆ (extChartAt 𝓘(ℝ, E) x₀).target :=
    fun y ⟨a, ha, hay⟩ => hay ▸ (hs ha).2
  have hCc : IsClosed C := ((hc.image continuous_snd).image_of_continuousOn
    ((continuousOn_extChartAt_symm x₀).mono hCt)).isClosed
  have hproj : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      fun a : ℝ × TangentBundle 𝓘(ℝ, E) X => a.2.1 :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))).comp contMDiff_snd
  refine ContMDiff.contMDiffOn fun a₀ => ?_
  by_cases ha : a₀.2.1 ∈ (chartAt E x₀).source
  · set W := {a : ℝ × TangentBundle 𝓘(ℝ, E) X | a.2.1 ∈ (chartAt E x₀).source} with hW
    have hWo : IsOpen W := (chartAt E x₀).open_source.preimage hproj.continuous
    have htriv : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
        (fun a : ℝ × TangentBundle 𝓘(ℝ, E) X => (e a.2).2) W :=
      contMDiff_snd.comp_contMDiffOn ((Bundle.Trivialization.contMDiffOn e).comp
        contMDiff_snd.contMDiffOn fun a ha => by rwa [mem_preimage, e.mem_source])
    have hcoord : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, ℝ × E) ∞
        (fun a : ℝ × TangentBundle 𝓘(ℝ, E) X => (a.1, extChartAt 𝓘(ℝ, E) x₀ a.2.1)) W :=
      contMDiff_fst.contMDiffOn.prodMk_space
        (contMDiffOn_extChartAt.comp hproj.contMDiffOn fun a ha => ha)
    have hval : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
        (fun a : ℝ × TangentBundle 𝓘(ℝ, E) X =>
          χ (a.1, extChartAt 𝓘(ℝ, E) x₀ a.2.1) • L (e a.2).2) W :=
      (hχ.contMDiff.comp_contMDiffOn hcoord).smul (L.contMDiff.comp_contMDiffOn htriv)
    have hsymm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
        (fun a : ℝ × TangentBundle 𝓘(ℝ, E) X => e.toOpenPartialHomeomorph.symm
          (a.2.1, χ (a.1, extChartAt 𝓘(ℝ, E) x₀ a.2.1) • L (e a.2).2)) W :=
      (Bundle.Trivialization.contMDiffOn_symm e).comp (hproj.contMDiffOn.prodMk hval)
        fun a ha => by rwa [mem_preimage, e.mem_target]
    refine (hsymm.congr ?_).contMDiffAt (hWo.mem_nhds ha)
    intro a ha
    rw [← e.mk_symm ha, ← e.symmL_apply (R := ℝ) ha, TangentBundle.symmL_trivializationAt ha,
      ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) ha,
      TangentBundle.continuousLinearMapAt_trivializationAt ha, modelWithCornersSelf_coe,
      range_id, mfderivWithin_univ]
    rw [chartEndomorphism_of_mem χ L a.1 (show a.2.1 ∈ (chartAt E x₀).source from ha)]
    rfl
  · have haC : a₀.2.1 ∉ C := by
      rintro ⟨y, hy, hy'⟩
      refine ha ?_
      rw [← hy']
      have := (extChartAt 𝓘(ℝ, E) x₀).map_target (hCt hy)
      rwa [extChartAt_source] at this
    have hzero : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
        fun a : ℝ × TangentBundle 𝓘(ℝ, E) X =>
          (Bundle.zeroSection E (TangentSpace 𝓘(ℝ, E)) a.2.1 : TangentBundle 𝓘(ℝ, E) X) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E) : X → Type _)).comp hproj
    refine hzero.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(hCc.isOpen_compl.preimage hproj.continuous).mem_nhds haC] with a hmem
    have h0 : chartEndomorphism x₀ χ L a.1 a.2.1 = 0 := chartEndomorphism_eq_zero fun hx => by
      by_contra hne
      exact hmem ⟨_, ⟨_, subset_tsupport χ hne, rfl⟩,
        (extChartAt 𝓘(ℝ, E) x₀).left_inv (by rwa [extChartAt_source])⟩
    simp [h0, Bundle.zeroSection]

variable {ι : Type*} [Fintype ι]

/-- The coefficients of `1 + Σ a_i Y_i` are the identity plus those of the `Y_i`. -/
theorem coefficients_id_add_sum (Y : ι → EndomorphismPath 𝓘(ℝ, E) X) (a : ι → ℝ) (x₀ : X)
    {p : ℝ × E} (hp : p.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    coefficients (fun s x => ContinuousLinearMap.id ℝ _ + ∑ i, a i • Y i s x) x₀ p =
      ContinuousLinearMap.id ℝ E + ∑ i, a i • coefficients (Y i) x₀ p := by
  set x := (extChartAt 𝓘(ℝ, E) x₀).symm p.2 with hx
  have hxs : x ∈ (chartAt E x₀).source := by
    have := (extChartAt 𝓘(ℝ, E) x₀).map_target hp
    rwa [extChartAt_source] at this
  have hy : extChartAt 𝓘(ℝ, E) x₀ x = p.2 := (extChartAt 𝓘(ℝ, E) x₀).right_inv hp
  have h1 := mfderiv_extChartAt_comp_symm hxs
  rw [hy] at h1
  have key : ∀ (D D' A : E →L[ℝ] E) (B : ι → E →L[ℝ] E), D.comp D' = ContinuousLinearMap.id ℝ E →
      D.comp ((ContinuousLinearMap.id ℝ E + ∑ i, a i • B i).comp D') =
        ContinuousLinearMap.id ℝ E + ∑ i, a i • D.comp ((B i).comp D') := by
    intro D D' _ B h
    simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum, h]
  exact key _ _ 0 (fun i => Y i p.1 x) h1

/-- An endomorphism is invertible when its coefficient in a chart is. -/
theorem isInvertible_of_coefficients {A : EndomorphismPath 𝓘(ℝ, E) X} {x₀ : X} {p : ℝ × E}
    (hp : p.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (h : (coefficients A x₀ p).IsInvertible) :
    (A p.1 ((extChartAt 𝓘(ℝ, E) x₀).symm p.2)).IsInvertible := by
  set x := (extChartAt 𝓘(ℝ, E) x₀).symm p.2 with hx
  have hxs : x ∈ (chartAt E x₀).source := by
    have := (extChartAt 𝓘(ℝ, E) x₀).map_target hp
    rwa [extChartAt_source] at this
  have hy : extChartAt 𝓘(ℝ, E) x₀ x = p.2 := (extChartAt 𝓘(ℝ, E) x₀).right_inv hp
  have h1 := mfderiv_extChartAt_comp_symm hxs
  have h2 := mfderiv_extChartAt_symm_comp hxs
  rw [hy] at h1 h2
  have key : ∀ D D' B : E →L[ℝ] E, D.comp D' = ContinuousLinearMap.id ℝ E →
      D'.comp D = ContinuousLinearMap.id ℝ E → (D.comp (B.comp D')).IsInvertible →
      B.IsInvertible := by
    intro D D' B h1 h2 h
    have hB : B = D'.comp ((D.comp (B.comp D')).comp D) := by
      refine ContinuousLinearMap.ext fun v => ?_
      have e : ∀ w, D' (D w) = w := fun w => ContinuousLinearMap.ext_iff.1 h2 w
      simp [e]
    rw [hB]
    exact (ContinuousLinearMap.IsInvertible.of_inverse h2 h1).comp
      (h.comp (ContinuousLinearMap.IsInvertible.of_inverse h1 h2))
  exact key _ _ _ h1 h2 h

/-- The coefficient of the inverse of an invertible endomorphism is the inverse of its
coefficient. -/
theorem coefficients_inverse {A : EndomorphismPath 𝓘(ℝ, E) X} {x₀ : X} {p : ℝ × E}
    (hp : p.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (h : (A p.1 ((extChartAt 𝓘(ℝ, E) x₀).symm p.2)).IsInvertible) :
    coefficients (fun s x => (A s x).inverse) x₀ p = (coefficients A x₀ p).inverse := by
  set x := (extChartAt 𝓘(ℝ, E) x₀).symm p.2 with hx
  have hxs : x ∈ (chartAt E x₀).source := by
    have := (extChartAt 𝓘(ℝ, E) x₀).map_target hp
    rwa [extChartAt_source] at this
  have hy : extChartAt 𝓘(ℝ, E) x₀ x = p.2 := (extChartAt 𝓘(ℝ, E) x₀).right_inv hp
  have h1 := mfderiv_extChartAt_comp_symm hxs
  have h2 := mfderiv_extChartAt_symm_comp hxs
  rw [hy] at h1 h2
  have key : ∀ D D' B : E →L[ℝ] E, D.comp D' = ContinuousLinearMap.id ℝ E →
      D'.comp D = ContinuousLinearMap.id ℝ E → B.IsInvertible →
      D.comp (B.inverse.comp D') = (D.comp (B.comp D')).inverse := by
    intro D D' B h1 h2 hB
    have e1 : ∀ w, D (D' w) = w := fun w => ContinuousLinearMap.ext_iff.1 h1 w
    have e2 : ∀ w, D' (D w) = w := fun w => ContinuousLinearMap.ext_iff.1 h2 w
    refine (ContinuousLinearMap.inverse_eq (ContinuousLinearMap.ext fun v => ?_)
      (ContinuousLinearMap.ext fun v => ?_)).symm
    · simp [e1, e2, hB.self_apply_inverse]
    · simp [e1, e2, hB.inverse_apply_self]
  exact key _ _ _ h1 h2 h

/-- For small parameters all the endomorphisms `1 + Σ a_i Y_i` are invertible. -/
theorem eventually_isInvertible [CompleteSpace E] [CompactSpace X]
    {Y : ι → EndomorphismPath 𝓘(ℝ, E) X}
    (hY : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (Y i) x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) :
    ∀ᶠ a : ι → ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : X,
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) + ∑ i, a i • Y i s x).IsInvertible := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set X)) := isCompact_Icc.prod isCompact_univ
  have hloc : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set X), ∀ᶠ az : (ι → ℝ) × (ℝ × X) in 𝓝 (0, z),
      az.2.1 ∈ Icc (0 : ℝ) 1 →
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) az.2.2) +
          ∑ i, az.1 i • Y i az.2.1 az.2.2).IsInvertible := by
    rintro ⟨s₀, x₀⟩ ⟨hs₀, -⟩
    set M : (ι → ℝ) × (ℝ × X) → E →L[ℝ] E := fun az => ContinuousLinearMap.id ℝ E +
      ∑ i, az.1 i • coefficients (Y i) x₀ (az.2.1, extChartAt 𝓘(ℝ, E) x₀ az.2.2) with hM
    have hc : ContinuousOn M (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).source)) := by
      refine continuousOn_const.add (continuousOn_finsetSum _ fun i _ => ?_)
      refine ((continuous_apply i).comp continuous_fst).continuousOn.smul ?_
      refine (hY i x₀).continuousOn.comp ?_ fun az haz =>
        ⟨haz.2.1, (extChartAt 𝓘(ℝ, E) x₀).map_source haz.2.2⟩
      exact (continuous_fst.comp continuous_snd).continuousOn.prodMk
        ((continuousOn_extChartAt x₀).comp (continuous_snd.comp continuous_snd).continuousOn
          fun az haz => haz.2.2)
    have hmem : ((0, s₀, x₀) : (ι → ℝ) × (ℝ × X)) ∈
        univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).source) :=
      ⟨mem_univ _, hs₀, mem_extChartAt_source x₀⟩
    have h0 : M (0, s₀, x₀) = ContinuousLinearMap.id ℝ E := by simp [hM]
    have hev : ∀ᶠ az in 𝓝[univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).source)] (0, s₀, x₀),
        (M az).IsInvertible := by
      have hn := hc _ hmem (ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.refl ℝ E) |>
        fun h => by rw [h0]; exact h)
      filter_upwards [hn] with az haz
      exact haz
    have hsrc : ∀ᶠ az : (ι → ℝ) × (ℝ × X) in 𝓝 (0, s₀, x₀),
        az.2.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).source :=
      ((isOpen_extChartAt_source x₀).preimage (continuous_snd.comp continuous_snd)).mem_nhds
        (mem_extChartAt_source x₀)
    filter_upwards [eventually_nhdsWithin_iff.1 hev, hsrc] with az haz hx hs
    have hx' : (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ az.2.2) = az.2.2 :=
      (extChartAt 𝓘(ℝ, E) x₀).left_inv hx
    have ht := (extChartAt 𝓘(ℝ, E) x₀).map_source hx
    have key : ∀ y, y = az.2.2 →
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) y) +
          ∑ i, az.1 i • Y i az.2.1 y).IsInvertible →
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) az.2.2) +
          ∑ i, az.1 i • Y i az.2.1 az.2.2).IsInvertible := by
      rintro y rfl h
      exact h
    have h := isInvertible_of_coefficients
      (A := fun s x => ContinuousLinearMap.id ℝ _ + ∑ i, az.1 i • Y i s x)
      (p := (az.2.1, extChartAt 𝓘(ℝ, E) x₀ az.2.2)) ht
      (by rw [coefficients_id_add_sum Y az.1 x₀ (p := (az.2.1, extChartAt 𝓘(ℝ, E) x₀ az.2.2)) ht]
          exact haz ⟨mem_univ _, hs, hx⟩)
    exact key _ hx' h
  filter_upwards [hK.eventually_forall_of_forall_eventually
    (P := fun (a : ι → ℝ) (z : ℝ × X) => z.1 ∈ Icc (0 : ℝ) 1 →
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) z.2) +
        ∑ i, a i • Y i z.1 z.2).IsInvertible) hloc] with a ha s hs x
  exact ha (s, x) ⟨hs, mem_univ _⟩ hs

/-- Finitely many smooth paths `Y_i` of endomorphisms give, for small parameters, a smooth
family of conjugates of a path `J` of almost complex structures: they are such paths, equal to
`J` where all `Y_i` vanish, and the derivative at `0` is the commutator with `Σ a_i Y_i`. -/
theorem exists_conjugateFamily [FiniteDimensional ℝ E] [CompactSpace X]
    {J : EndomorphismPath 𝓘(ℝ, E) X} (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J)
    {Y : ι → EndomorphismPath 𝓘(ℝ, E) X}
    (hY : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (Y i) x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) :
    ∃ (U : Set (ι → ℝ)) (Jt : (ι → ℝ) → EndomorphismPath 𝓘(ℝ, E) X),
      IsOpen U ∧ 0 ∈ U ∧ Jt 0 = J ∧ ContinuousOn Jt U ∧
      (∀ a ∈ U, IsAlmostComplexPath 𝓘(ℝ, E) (Jt a)) ∧
      (∀ a s x, (∀ i, Y i s x = 0) → Jt a s x = J s x) ∧
      (∀ x₀ : X, ContDiffOn ℝ ∞ (fun b : (ι → ℝ) × (ℝ × E) => coefficients (Jt b.1) x₀ b.2)
        (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))) ∧
      ∀ (x₀ : X) (p : ℝ × E), p ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target →
        ∀ a : ι → ℝ, HasDerivAt (fun r : ℝ => coefficients (Jt (r • a)) x₀ p)
          (∑ i, a i • ((coefficients (Y i) x₀ p).comp (coefficients J x₀ p) -
            (coefficients J x₀ p).comp (coefficients (Y i) x₀ p))) 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set A : (ι → ℝ) → EndomorphismPath 𝓘(ℝ, E) X :=
    fun a s x => ContinuousLinearMap.id ℝ _ + ∑ i, a i • Y i s x with hA
  obtain ⟨U, hUsub, hU, hU0⟩ := mem_nhds_iff.1 (eventually_isInvertible hY)
  set Jt : (ι → ℝ) → EndomorphismPath 𝓘(ℝ, E) X :=
    fun a s x => (A a s x).comp ((J s x).comp (A a s x).inverse) with hJt
  have htriv : ∀ a s x, A a s x = ContinuousLinearMap.id ℝ _ → Jt a s x = J s x := fun a s x h =>
    by simp [hJt, h]
  have hcA : ∀ (a : ι → ℝ) (x₀ : X) (p : ℝ × E), p ∈ Icc (0 : ℝ) 1 ×ˢ
      (extChartAt 𝓘(ℝ, E) x₀).target → coefficients (A a) x₀ p =
        ContinuousLinearMap.id ℝ E + ∑ i, a i • coefficients (Y i) x₀ p :=
    fun a x₀ p hp => coefficients_id_add_sum Y a x₀ hp.2
  have hcJ : ∀ a ∈ U, ∀ (x₀ : X) (p : ℝ × E),
      p ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target →
        coefficients (Jt a) x₀ p = (coefficients (A a) x₀ p).comp
          ((coefficients J x₀ p).comp (coefficients (A a) x₀ p).inverse) := by
    intro a ha x₀ p hp
    rw [hJt]
    rw [coefficients_comp (A a) (fun s x => (J s x).comp (A a s x).inverse) x₀ hp.2,
      coefficients_comp J (fun s x => (A a s x).inverse) x₀ hp.2,
      coefficients_inverse hp.2 (hUsub ha p.1 hp.1 _)]
  have hinv : ∀ a ∈ U, ∀ (x₀ : X) (p : ℝ × E),
      p ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target →
        (coefficients (A a) x₀ p).IsInvertible := by
    intro a ha x₀ p hp
    have hxs : (extChartAt 𝓘(ℝ, E) x₀).symm p.2 ∈ (chartAt E x₀).source := by
      have := (extChartAt 𝓘(ℝ, E) x₀).map_target hp.2
      rwa [extChartAt_source] at this
    have h1 := mfderiv_extChartAt_comp_symm hxs
    have h2 := mfderiv_extChartAt_symm_comp hxs
    rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hp.2] at h1 h2
    exact (ContinuousLinearMap.IsInvertible.of_inverse h1 h2).comp
      ((hUsub ha p.1 hp.1 _).comp (ContinuousLinearMap.IsInvertible.of_inverse h2 h1))
  have hsmooth : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : (ι → ℝ) × (ℝ × E) => coefficients (Jt b.1) x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) := by
    intro x₀
    have hAs : ContDiffOn ℝ ∞ (fun b : (ι → ℝ) × (ℝ × E) => coefficients (A b.1) x₀ b.2)
        (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) := by
      refine (contDiffOn_const.add (ContDiffOn.sum (s := Finset.univ)
        fun i _ => ?_)).congr fun b hb => hcA b.1 x₀ b.2 hb.2
      exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst).contDiffOn.smul
        ((hY i x₀).comp contDiff_snd.contDiffOn fun b hb => hb.2)
    have hAi : ContDiffOn ℝ ∞ (fun b : (ι → ℝ) × (ℝ × E) => (coefficients (A b.1) x₀ b.2).inverse)
        (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) := fun b hb => by
      obtain ⟨e, he⟩ := hinv b.1 hb.1 x₀ b.2 hb.2
      have hd : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse
          (coefficients (A b.1) x₀ b.2) := he ▸ contDiffAt_map_inverse e
      exact hd.comp_contDiffWithinAt b (hAs b hb)
    exact (hAs.clm_comp (((contDiffOn_coefficients hJ.2 x₀).comp contDiff_snd.contDiffOn
      fun b hb => hb.2).clm_comp hAi)).congr fun b hb => hcJ b.1 hb.1 x₀ b.2 hb.2
  refine ⟨U, Jt, hU, hU0, ?_, continuousOn_smoothFamily hU hsmooth, ?_, ?_, hsmooth, ?_⟩
  · funext s x
    exact htriv 0 s x (by simp [hA])
  · intro a ha
    refine ⟨fun s hs x v => ?_, ?_⟩
    · have hB := hUsub ha s hs x
      show A a s x (J s x ((A a s x).inverse (A a s x (J s x ((A a s x).inverse v))))) = -v
      rw [hB.inverse_apply_self, hJ.1 s hs x, map_neg, hB.self_apply_inverse]
    · exact (contMDiffOn_of_coefficients hsmooth).comp
        (contMDiff_const.prodMk (contMDiff_fst.prodMk contMDiff_snd)).contMDiffOn
        fun b hb => ⟨ha, hb⟩
  · intro a s x h
    exact htriv a s x (by simp [hA, h])
  · intro x₀ p hp a
    set c := coefficients J x₀ p with hc
    set L := ∑ i, a i • coefficients (Y i) x₀ p with hL
    have hline : ∀ r : ℝ, coefficients (A (r • a)) x₀ p = ContinuousLinearMap.id ℝ E + r • L :=
      fun r => by
        rw [hcA _ x₀ p hp, hL, Finset.smul_sum]
        simp [smul_smul]
    have hev : ∀ᶠ r : ℝ in 𝓝 0, r • a ∈ U :=
      (hU.preimage (continuous_id.smul continuous_const)).mem_nhds (by simpa using hU0)
    refine ((hasDerivAt_conjugate hline c).congr_of_eventuallyEq
      (hev.mono fun r hr => hcJ _ hr x₀ p hp)).congr_deriv ?_
    simp [hL, smul_sub, ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]

end FloerAnalysis
