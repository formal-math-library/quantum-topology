/-
Tests of Floer's equation for Lagrangian submanifolds of Kähler submanifolds.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading.Sanity
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Sanity
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass
import Canon.Lemmas.FurtherNotions.KahlerFloer.CutOut
import Canon.Lemmas.FurtherNotions.KahlerFloer.Lens.Pair
import Canon.Lemmas.FurtherNotions.KahlerFloer.NodalCubic
import Canon.Lemmas.FurtherNotions.KahlerFloer.RealStrip
import Canon.Lemmas.FurtherNotions.KahlerFloer.StripSpace
import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularPathExists
import Canon.Lemmas.Symplectic.FloerEquation
import Canon.Lemmas.Symplectic.PlaneModel
import Canon.Lemmas.Symplectic.PointModel
import Canon.Lemmas.Symplectic.TamePlane
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Tests of Floer's equation

* Kähler embeddings: `ℂ^d` in itself, a point and a parabola; the conjugate of the identity is none,
  and nor is an inclusion whose image is not closed, or the nodal cubic, which crosses itself.
* The complex structure of each closed Kähler submanifold is an admissible path, and each admissible
  path is that structure outside a compact set, where the structures may change with the time; its
  negative and a compatible structure that differs from it everywhere are not admissible, and a map
  that is not holomorphic has no admissible path.
  On `ℂ²` nor is a structure that is only tamed by the Kähler form; on `ℂ` nor are compatible
  structures that jump at one time, or rotations by less than a right angle.
  For compact Lagrangian submanifolds all solutions lie in one compact set.
* A strip is cut out transversally when the linearised operator is onto, and its index, the
  dimension of the kernel, is unique: zero for the constant strip where two lines cross, one for a
  bigon.  Where a line meets itself the operator of the constant strip has no kernel, but it is not
  onto.  The index is the dimension of the space of solutions; so those of index zero are constant.
* The rigid strips are the solutions of the source's equation of index one, up to translations.  For
  a regular path each solution is the strip of one disk, which is cut out transversally, and rigid
  strips are isolated up to translation.
* There is one rigid strip from one corner of a lens to the other, and none in the other direction.
* Two compact exact Lagrangian submanifolds that meet transversely have a regular path, and then
  finitely many rigid strips.  Those with a common tangent vector have none.
-/

noncomputable section

namespace EmbeddedKahler.FloerSanity

open Set HeegaardFloer Manifold
open scoped ContDiff InnerProductSpace

open Models
open FurtherNotions.KahlerFloer (nodalCubic not_injective_nodalCubic)

/-! ### Kähler embeddings and the induced form -/

/-- `ℂ^d` is a Kähler submanifold of Hermitian `ℂ^d`. -/
theorem isKahlerEmbedding_flat (d : ℕ) : IsKahlerEmbedding (d := d) ⇑(flatEmb d) := by
  refine ⟨isSmoothEmbedding_flatEmb d, by simp [range_flatEmb], fun p v => ?_⟩
  simp only [differentialAt, mfderiv_flatEmb]
  exact flatEmb_smul _ v

/-- So is a point. -/
theorem isKahlerEmbedding_point : IsKahlerEmbedding (d := 0) pointEmb :=
  ⟨isSmoothEmbedding_pointEmb, by simp [range_pointEmb], fun p v => by
    rw [Subsingleton.elim (α := Point) v 0, smul_zero]
    exact ((differentialAt pointEmb p).map_zero).trans
      (((congrArg (Complex.I • ·) (differentialAt pointEmb p).map_zero)).trans (smul_zero _)).symm⟩

/-- Complex conjugation does not commute with `i`. -/
theorem not_isKahlerEmbedding_conj :
    ¬ IsKahlerEmbedding (d := 1) fun v : Fin 1 → ℂ =>
      flatEmb 1 (fun j => (starRingEnd ℂ) (v j)) := by
  rintro ⟨-, -, h⟩
  let L : (Fin 1 → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 1) :=
    (flatEmb 1).comp (ContinuousLinearMap.pi fun j => (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj j))
  have e : differentialAt (fun v : Fin 1 → ℂ => flatEmb 1 fun j => (starRingEnd ℂ) (v j)) 0 = L :=
    mfderiv_eq_fderiv.trans L.fderiv
  have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 1) => w 0) (h 0 fun _ => 1)
  simp [e, L, flatEmb_apply, Complex.ext_iff] at h1
  norm_num at h1

/-- The plane without the origin is not closed in `ℂ`. -/
theorem not_isKahlerEmbedding_punctured : ¬ IsKahlerEmbedding (d := 1) puncturedEmb :=
  fun h => not_isClosed_range_puncturedEmb h.2.1

/-- The parabola `v ↦ (v, v²)` in Hermitian `ℂ²`. -/
def parabola (v : Fin 1 → ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm ![v 0, v 0 ^ 2]

/-- A curved affine curve is Kähler, though its differential is no isometry of the chart. -/
theorem isKahlerEmbedding_parabola : IsKahlerEmbedding (d := 1) parabola := by
  have hC : ContDiff ℂ ∞ parabola := by
    refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.contDiff.comp (contDiff_pi.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hd : ∀ p, differentialAt parabola p = (fderiv ℂ parabola p).restrictScalars ℝ := fun p =>
    mfderiv_eq_fderiv.trans ((hC.differentiable (by simp) p).hasFDerivAt.restrictScalars ℝ).fderiv
  let π : EuclideanSpace ℂ (Fin 2) →L[ℂ] (Fin 1 → ℂ) :=
    ContinuousLinearMap.pi fun _ => EuclideanSpace.proj (0 : Fin 2)
  have hπ : Function.LeftInverse π parabola := fun v => funext fun k => by
    simp [π, parabola, Subsingleton.elim k 0]
  have hinj : ∀ p, Function.Injective (differentialAt parabola p) := fun p a b hab => by
    have hl : (π.comp (fderiv ℂ parabola p)) = ContinuousLinearMap.id ℂ (Fin 1 → ℂ) := by
      have h1 := π.hasFDerivAt.comp p (hC.differentiable (by simp) p).hasFDerivAt
      rw [show π ∘ parabola = id from funext hπ] at h1
      exact h1.unique (hasFDerivAt_id p)
    rw [hd] at hab
    have hab' := congrArg π hab
    calc a = π (fderiv ℂ parabola p a) := (DFunLike.congr_fun hl a).symm
      _ = π (fderiv ℂ parabola p b) := hab'
      _ = b := DFunLike.congr_fun hl b
  have he := hπ.isClosedEmbedding π.continuous hC.continuous
  refine ⟨⟨Manifold.isImmersion_of_injective_mfderiv (by simp) (hC.restrict_scalars ℝ).contMDiff
    hinj, he.isEmbedding⟩, he.isClosed_range, fun p v => ?_⟩
  rw [hd]
  exact (fderiv ℂ parabola p).map_smul Complex.I v

/-- The nodal cubic `v ↦ (v² - 1, v³ - v)` is a holomorphic immersion with closed image, but it
passes twice through the origin. -/
theorem not_isKahlerEmbedding_nodalCubic : ¬ IsKahlerEmbedding (d := 1) nodalCubic :=
  fun h => not_injective_nodalCubic h.1.isEmbedding.injective

/-- The form induced on `ℂ^1` is `dx ∧ dy`. -/
theorem inducedForm_plane (p v w : Fin 1 → ℂ) :
    inducedForm (d := 1) ⇑(flatEmb 1) p v w = (v 0).re * (w 0).im - (v 0).im * (w 0).re := by
  simp only [inducedForm, differentialAt, mfderiv_flatEmb, symplecticForm, PiLp.inner_apply,
    Fin.sum_univ_one, flatEmb_apply, RCLike.inner_apply, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- On `ℂ^d` it is the standard one. -/
theorem inducedForm_flat_self {d : ℕ} (p v : Fin d → ℂ) :
    inducedForm (d := d) ⇑(flatEmb d) p v (Complex.I • v) = ‖flatEmb d v‖ ^ 2 := by
  simp only [inducedForm, differentialAt, mfderiv_flatEmb, flatEmb_smul]
  exact EmbeddedKahler.Sanity.symplecticForm_self_I _

/-! ### Admissible paths -/

section Paths

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}

/-- The complex structure of a closed Kähler submanifold is an admissible path. -/
theorem isFloerPath_complexStructure (hι : IsKahlerEmbedding (d := d) ι) :
    IsFloerPath ι (complexStructurePath (d := d) M) :=
  SeidelSmith.isFloerPath_complexStructurePath hι

/-- Outside a compact set each admissible path is the complex structure of the submanifold. -/
theorem exists_eq_complexStructure {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    (hJ : IsFloerPath ι J) : ∃ K : Set M, IsCompact K ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, J s p = complexStructure M p :=
  SeidelSmith.exists_eq_complexStructure hJ

/-- **The maximum principle**: for compact Lagrangian submanifolds and an admissible path, all
solutions of Floer's equation lie in one compact set. -/
theorem exists_isCompact_forall_mem [FiniteDimensional ℂ E]
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ : IsFloerPath ι J) {L₀ L₁ : Set E}
    (h₀ : IsCompact L₀) (h₁ : IsCompact L₁) : ∃ K : Set M, IsCompact K ∧
      ∀ (x y : M) (φ : WhitneyClass (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y),
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y φ, ∀ z, u z ∈ K :=
  hJ.exists_isCompact_forall_mem h₀ h₁

end Paths

/-- So the complex structure of `ℂ^d` is admissible. -/
theorem isFloerPath_standard (d : ℕ) :
    IsFloerPath (d := d) ⇑(flatEmb d) (complexStructurePath (Fin d → ℂ)) :=
  isFloerPath_complexStructure (isKahlerEmbedding_flat d)

/-- A map that is not holomorphic has no admissible path. -/
theorem not_isFloerPath_conj (J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) :
    ¬ IsFloerPath (d := 1) (fun v : Fin 1 → ℂ => flatEmb 1 fun j => (starRingEnd ℂ) (v j)) J :=
  fun h => not_isKahlerEmbedding_conj h.2.2.2

/-- The negative of the complex structure is not compatible. -/
theorem not_isFloerPath_neg :
    ¬ IsFloerPath (d := 1) ⇑(flatEmb 1) (fun s p => -complexStructurePath (Fin 1 → ℂ) s p) := by
  rintro ⟨-, h, -⟩
  have h0 := (h 0 ⟨le_rfl, zero_le_one⟩ 0 (fun _ => 1) 0).2 (fun e => by simpa using congrFun e 0)
  change 0 < inducedForm (d := 1) ⇑(flatEmb 1) 0 (fun _ => 1)
    (-(Complex.I • fun _ : Fin 1 => (1 : ℂ))) at h0
  simp [inducedForm_plane] at h0
  norm_num at h0

/-- The compatible structure `(x, y) ↦ (-4 y, x / 4)` differs from the complex one everywhere. -/
def squeezed : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  ContinuousLinearMap.pi fun j =>
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      (((-4 : ℝ) • Complex.imCLM).prod ((1 / 4 : ℝ) • Complex.reCLM) |>.comp
        (ContinuousLinearMap.proj j))

/-- It is compatible, and it is no admissible path. -/
theorem not_isFloerPath_squeezed :
    ¬ IsFloerPath (d := 1) ⇑(flatEmb 1) (fun _ _ => squeezed) := by
  rintro ⟨-, -, ⟨K, hK, h⟩, -⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin 1 → ℂ, p ∉ K := by
    by_contra hall
    push Not at hall
    exact noncompact_univ (Fin 1 → ℂ) (eq_univ_of_forall hall ▸ hK)
  have h1 := h 0 ⟨le_rfl, zero_le_one⟩ p hp fun _ => 1
  simp only [differentialAt, mfderiv_flatEmb] at h1
  have h2 : squeezed (fun _ => 1) 0 = Complex.I * 1 :=
    congrArg (fun v : EuclideanSpace ℂ (Fin 1) => v 0) h1
  simp [squeezed, Complex.ext_iff] at h2

/-- The complex structure sheared by `a`: in real coordinates `S i S⁻¹` for
`S = (x, y) ↦ (x + a y, y)`. -/
def shear (a : ℝ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  ContinuousLinearMap.pi fun j =>
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      ((a • Complex.reCLM - (1 + a ^ 2) • Complex.imCLM).prod (Complex.reCLM - a • Complex.imCLM)
        |>.comp (ContinuousLinearMap.proj j))

theorem shear_apply (a : ℝ) (v : Fin 1 → ℂ) (j : Fin 1) :
    shear a v j = ⟨a * (v j).re - (1 + a ^ 2) * (v j).im, (v j).re - a * (v j).im⟩ := by
  simp [shear, Complex.ext_iff]

theorem shear_shear (a : ℝ) (v : Fin 1 → ℂ) : shear a (shear a v) = -v := by
  funext j
  simp only [shear_apply, Pi.neg_apply, Complex.ext_iff, Complex.neg_re, Complex.neg_im]
  constructor <;> ring

theorem contMDiff_fieldApply {F : ℝ × (Fin 1 → ℂ) × (Fin 1 → ℂ) → (Fin 1 → ℂ)}
    (hF : ContDiff ℝ ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) => F (a.1, a.2.proj, a.2.2)) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) => a.2.proj) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin 1 → ℂ))).comp contMDiff_snd
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) => (a.2.2 : Fin 1 → ℂ)) :=
    (contMDiff_snd_tangentBundle_modelSpace (Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)).comp contMDiff_snd
  exact hF.contMDiff.comp (contMDiff_fst.prodMk_space (h1.prodMk_space h3))

/-- Shears by a smooth function of the time and the point that vanishes outside a ball are an
admissible path. -/
theorem isFloerPath_shear_of_contDiff {a : ℝ × (Fin 1 → ℂ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (h0 : ∀ s, ∀ p ∉ Metric.closedBall (0 : Fin 1 → ℂ) 2, a (s, p) = 0) :
    IsFloerPath (d := 1) ⇑(flatEmb 1) (fun s p => shear (a (s, p))) := by
  refine ⟨⟨fun s _ p v => shear_shear (a (s, p)) v, ContMDiff.contMDiffOn fun q => ?_⟩,
    fun s _ p v w => ⟨?_, fun hv => ?_⟩,
    ⟨Metric.closedBall 0 2, isCompact_closedBall _ _, fun s _ p hp v => ?_⟩,
    isKahlerEmbedding_flat 1⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ) ∞
        (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) => a.2.proj) :=
      (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin 1 → ℂ))).comp contMDiff_snd
    have hf : ContDiff ℝ ∞ fun q : ℝ × (Fin 1 → ℂ) × (Fin 1 → ℂ) =>
        shear (a (q.1, q.2.1)) q.2.2 := by
      refine contDiff_pi.2 fun j => ?_
      have hb : ContDiff ℝ ∞ fun q : ℝ × (Fin 1 → ℂ) × (Fin 1 → ℂ) => a (q.1, q.2.1) :=
        ha.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
      simp only [shear, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply]
      refine (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.comp ?_
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
        sub_apply, smul_apply, smul_eq_mul]
      fun_prop
    have h2 := contMDiff_fieldApply hf
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨h1.contMDiffAt, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact h2.contMDiffAt
  · change inducedForm (d := 1) ⇑(flatEmb 1) p (shear (a (s, p)) v) (shear (a (s, p)) w) = _
    simp [inducedForm_plane, shear]
    ring
  · change 0 < inducedForm (d := 1) ⇑(flatEmb 1) p v (shear (a (s, p)) v)
    simp [inducedForm_plane, shear]
    rcases eq_or_ne (v 0).im 0 with hi | hi
    · have hr : (v 0).re ≠ 0 := fun e => hv (funext fun j => by
        rw [Subsingleton.elim j 0]; exact Complex.ext e hi)
      rw [hi]
      nlinarith [mul_self_pos.2 hr]
    · nlinarith [mul_self_pos.2 hi, mul_self_nonneg ((v 0).re - a (s, p) * (v 0).im)]
  · have h1 : shear 0 v = Complex.I • v := funext fun j => by
      apply Complex.ext <;> simp [shear]
    simp only [h0 s p hp]
    exact (congrArg _ h1).trans ((isKahlerEmbedding_flat 1).2.2 p v)

/-- A bump at the origin of the plane. -/
def bump : ContDiffBump (0 : Fin 1 → ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- Compatible structures may differ from the complex one on a compact set. -/
theorem isFloerPath_shear :
    IsFloerPath (d := 1) ⇑(flatEmb 1) (fun _ p => shear (bump p)) ∧
      shear (bump 0) ≠ complexStructure (Fin 1 → ℂ) 0 := by
  refine ⟨isFloerPath_shear_of_contDiff (a := fun q => bump q.2) (bump.contDiff.comp contDiff_snd)
    fun _ _ hp => bump.zero_of_le_dist (le_of_lt (not_le.1 hp)), fun h => ?_⟩
  have h1 := congrArg (fun L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => L (fun _ => 1) 0) h
  rw [show bump 0 = 1 from bump.eventuallyEq_one.eq_of_nhds] at h1
  simp [shear, complexStructure, Complex.ext_iff] at h1

/-- **They may change with the time**: so they do if the shear is multiplied by it. -/
theorem isFloerPath_shear_time :
    IsFloerPath (d := 1) ⇑(flatEmb 1) (fun s p => shear (s * bump p)) ∧
      shear (0 * bump 0) ≠ shear (1 * bump 0) := by
  refine ⟨isFloerPath_shear_of_contDiff (a := fun q => q.1 * bump q.2)
    (contDiff_fst.mul (bump.contDiff.comp contDiff_snd)) fun s _ hp =>
      mul_eq_zero_of_right s (bump.zero_of_le_dist (le_of_lt (not_le.1 hp))), fun h => ?_⟩
  have h1 := congrArg (fun L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => L (fun _ => 1) 0) h
  rw [show bump 0 = 1 from bump.eventuallyEq_one.eq_of_nhds] at h1
  simp [shear_apply] at h1

/-- The structures of an admissible path do not jump: sheared at the time `0` only, they are no
admissible path. -/
theorem not_isFloerPath_jump :
    ¬ IsFloerPath (d := 1) ⇑(flatEmb 1) (fun s p => shear (indicator {0} 1 s * bump p)) := by
  rintro ⟨⟨-, hJ⟩, -⟩
  let e := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 1 → ℂ)
  have h1 : ContinuousOn (fun s : ℝ => (shear (indicator {0} 1 s * bump 0) (fun _ => 1) 0).re)
      (Icc 0 1) := by
    have h2 := hJ.continuousOn.comp (s := Icc (0 : ℝ) 1)
      (f := fun s : ℝ => (s, e.symm (0, fun _ => 1)))
      (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, mem_univ _⟩
    exact Complex.continuous_re.comp_continuousOn ((continuous_apply (0 : Fin 1)).comp_continuousOn
      (continuous_snd.comp_continuousOn (e.continuous.comp_continuousOn h2)))
  have h3 := ((h1 0 (left_mem_Icc.2 zero_le_one)).mono Ioc_subset_Icc_self).mem_closure_image
    (by simp [closure_Ioc])
  have h4 := closure_mono (image_subset_iff.2 fun s hs => ?_ : _ ⊆ ({0} : Set ℝ)) h3
  · rw [closure_singleton, mem_singleton_iff, shear_apply,
      show bump 0 = 1 from bump.eventuallyEq_one.eq_of_nhds] at h4
    simp at h4
  · simp [shear_apply, hs.1.ne']

/-- Nor are rotations that are by less than a right angle near the origin. -/
theorem not_isFloerPath_turn :
    ¬ IsFloerPath (d := 1) ⇑(flatEmb 1) (fun _ p =>
      (Complex.exp ((Real.pi / 2 - Real.pi / 4 * bump p : ℝ) * Complex.I) •
        ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ) := by
  rintro ⟨⟨h, -⟩, -⟩
  have h1 : Complex.exp ((Real.pi / 2 - Real.pi / 4 * bump 0 : ℝ) * Complex.I) *
      (Complex.exp ((Real.pi / 2 - Real.pi / 4 * bump 0 : ℝ) * Complex.I) * 1) = -1 :=
    congrFun (h 0 ⟨le_rfl, zero_le_one⟩ 0 fun _ => 1) 0
  rw [mul_one, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    show bump 0 = 1 from bump.eventuallyEq_one.eq_of_nhds,
    show Real.pi / 2 - Real.pi / 4 * 1 + (Real.pi / 2 - Real.pi / 4 * 1) = Real.pi / 2 by ring]
    at h1
  simp [Complex.ext_iff] at h1

/-- **Tame structures are not enough.**  On `ℂ²` there is a smooth path of almost complex structures
that the Kähler form tames, equal to the complex structure outside a compact set, and yet it is not
admissible, since it is not compatible. -/
theorem exists_tame_not_isFloerPath :
    ∃ J : EndomorphismPath 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ),
      IsAlmostComplexPath 𝓘(ℝ, Fin 2 → ℂ) J ∧
        (∀ (s : ℝ) (p v : Fin 2 → ℂ), v ≠ 0 →
          0 < inducedForm (d := 2) ⇑(flatEmb 2) p v (J s p v)) ∧
        (∃ K : Set (Fin 2 → ℂ), IsCompact K ∧
          ∀ (s : ℝ), ∀ p ∉ K, ∀ v : Fin 2 → ℂ, J s p v = Complex.I • v) ∧
        ¬ IsFloerPath (d := 2) ⇑(flatEmb 2) J := by
  refine ⟨fun _ p => twist (spaceBump p), isAlmostComplexPath_twist,
    fun _ p v hv => inducedForm_twist_pos ?_ p hv,
    ⟨Metric.closedBall 0 2, isCompact_closedBall _ _, fun _ p hp v => ?_⟩, fun h => ?_⟩
  · rw [abs_of_nonneg spaceBump.nonneg]
    exact spaceBump.le_one
  · exact (congrArg (fun a => twist a v) (spaceBump.zero_of_le_dist (le_of_lt (not_le.1 hp)))).trans
      (twist_zero v)
  · obtain ⟨v, w, hne⟩ := exists_inducedForm_twist_ne (a := spaceBump 0)
      (by rw [spaceBump.eventuallyEq_one.eq_of_nhds]; exact one_ne_zero) 0
    exact hne (h.2.1 0 ⟨le_rfl, zero_le_one⟩ 0 v w).1

/-! ### Strips that are cut out transversally -/

open HeegaardFloer.PlaneModel
open FloerAnalysis.Orientation (crossingClass crossingRep)
open FurtherNotions.KahlerFloer (lineRep isSmoothlyOver_lineRep isLinearization_lineRep)

/-- The constant path at the complex structure of the plane. -/
abbrev planeJ : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) :=
  complexStructurePath (d := 1) (Fin 1 → ℂ)

section CutOut

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {u : C(Metric.closedBall (0 : ℂ) 1, X)}
include hJ

/-- A strip is cut out transversally with index `n` exactly when in any frame along it the
linearised operator is onto and `n` independent solutions span its kernel. -/
theorem isCutOutWithIndex_iff {r : StripRep d X} (hr : r.IsOver φ)
    (hm : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) (hl : r.IsLinearization J)
    (n : ℕ) :
    IsCutOutWithIndex J φ u n ↔ SurjOn (r.operator J) (stripSections d) (stripTargets d) ∧
      ∃ v : Fin n → ℝ × ℝ → Fin d → ℂ, LinearIndependent ℝ v ∧
        {ξ | ξ ∈ stripSections d ∧ r.operator J ξ = 0} = Submodule.span ℝ (range v) :=
  EmbeddedKahler.isCutOutWithIndex_iff hJ hr hm hl n

/-- The index of a strip that is cut out is determined. -/
theorem index_eq {k l : ℕ} (h : IsCutOutWithIndex J φ u k) (h' : IsCutOutWithIndex J φ u l) :
    k = l :=
  h.index_eq hJ h'

end CutOut

/-- The strips over the point are cut out with index zero. -/
theorem isCutOutWithIndex_point (J : EndomorphismPath 𝓘(ℝ, Point) Point) {Tα Tβ : Set Point}
    {x y : Point} (hα : x ∈ Tα) (hβ : x ∈ Tβ) (φ : WhitneyClass Tα Tβ x y)
    (u : C(Metric.closedBall (0 : ℂ) 1, Point)) : IsCutOutWithIndex J φ u 0 :=
  Models.isCutOutWithIndex_point J hα hβ φ u

/-- They are cut out with no other index. -/
theorem index_point (J : EndomorphismPath 𝓘(ℝ, Point) Point) {Tα Tβ : Set Point}
    {x y : Point} (φ : WhitneyClass Tα Tβ x y) (u : C(Metric.closedBall (0 : ℂ) 1, Point))
    {n : ℕ} (h : IsCutOutWithIndex J φ u n) : n = 0 :=
  Models.index_point J φ u h

/-- Where the real and the imaginary axis cross, the constant strip is cut out with index zero. -/
theorem isCutOutWithIndex_crossing :
    IsCutOutWithIndex (d := 1) planeJ crossingClass (ContinuousMap.const _ 0) 0 := by
  refine ⟨crossingRep, FloerAnalysis.Orientation.noBorder 1,
    FloerAnalysis.Orientation.isSmoothlyOver_crossingRep.1, fun q _ => ?_,
    FloerAnalysis.Orientation.isLinearization_crossingRep, rfl, rfl,
    FloerAnalysis.Orientation.isFraming_crossingRep⟩
  have : crossingRep.map q = (0 : Fin 1 → ℂ) := by simp [crossingRep]
  rw [this]
  unfold diskExtension
  split <;> rfl

/-- Where the real axis meets itself, the constant strip is not cut out: the operator has no kernel,
but it is not onto. -/
theorem not_isCutOutWithIndex_line (n : ℕ) (h : IsWhitneyDisk {w : Fin 1 → ℂ | (w 0).im = 0}
      {w | (w 0).im = 0} 0 0 (ContinuousMap.const _ 0)) :
    ¬ IsCutOutWithIndex (d := 1) planeJ (Quot.mk _ ⟨_, h⟩ : WhitneyClass _ _ _ _)
      (ContinuousMap.const _ 0) n := fun hn =>
  FurtherNotions.KahlerFloer.not_surjOn_operator_lineRep ((isCutOutWithIndex_iff
    (isAlmostComplexPath_smul_I 1) isSmoothlyOver_lineRep.1 (fun q _ => by
      have : lineRep.map q = (0 : Fin 1 → ℂ) := by simp [lineRep]
      rw [this]
      unfold diskExtension
      split <;> rfl) isLinearization_lineRep n).1 hn).1

/-- The bigon of the real axis and the unit circle without `-i` is cut out with index one. -/
theorem isCutOutWithIndex_bigon :
    IsCutOutWithIndex (d := 1) planeJ bigonClass (planeDisk bigonDisk) 1 :=
  SeidelSmith.isCutOutWithIndex_bigonDisk (.refl _) isWhitneyDisk_planeDisk_bigonDisk

/-! ### Rigid strips -/

/-- No strip over the point is rigid. -/
theorem rigidStrips_point (J : EndomorphismPath 𝓘(ℝ, Point) Point) (Tα Tβ : Set Point)
    (x y : Point) : rigidStrips J Tα Tβ x y = ∅ :=
  Models.rigidStrips_point J Tα Tβ x y

/-- None between the two axes is. -/
theorem rigidStrips_crossing :
    rigidStrips (d := 1) planeJ (planeEmb ⁻¹' axis₀) (planeEmb ⁻¹' axis₁) 0 0 = ∅ :=
  rigidStrips_eq_empty fun φ u hu => ⟨0, zero_ne_one, by
    obtain ⟨rfl, rfl⟩ := eq_zero_of_mem_moduliSpace_crossing hu
    exact isCutOutWithIndex_crossing⟩

/-- Between the real axis and the unit circle without `-i` there is exactly one rigid strip from
`-1` at `-∞` to `1` at `+∞`. -/
theorem rigidStrips_bigon : rigidStrips (d := 1) planeJ realAxisTorus puncturedCircleTorus
      (fun _ => -1) (fun _ => 1) = {{v | IsTranslate (planeDisk bigonDisk) v}} := by
  refine Subset.antisymm ?_ ?_
  · rintro O ⟨φ, hO, -⟩
    by_cases h : φ = bigonClass
    · subst h
      exact unparametrizedModuli_bigonClass.le hO
    · exact absurd ((unparametrizedModuli_eq_empty_of_ne_bigonClass h).le hO) (notMem_empty O)
  · rintro O rfl
    exact ⟨bigonClass, ⟨_, FloerAnalysis.Orientation.planeDisk_bigonDisk_mem, rfl⟩, _,
      IsTranslate.refl _, isCutOutWithIndex_bigon⟩

/-- There is none in the other direction. -/
theorem rigidStrips_bigon_reversed : rigidStrips (d := 1) planeJ realAxisTorus puncturedCircleTorus
      (fun _ => 1) (fun _ => -1) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun O ⟨φ, hO, _⟩ =>
    notMem_empty O ((unparametrizedModuli_reversed_eq_empty φ).le hO)

/-! ### The source's equation -/

section Equation

open Filter Topology

variable {d : ℕ} {X : Type*} [TopologicalSpace X] {L₀ L₁ : Set X} {x y : X} {v : ℝ × ℝ → X}

/-- The disk `u` as a map of the strip in the source's coordinates: `σ` on the line, the time `τ`
in `[0, 1]`. -/
theorem floerStrip_apply (u : C(Metric.closedBall (0 : ℂ) 1, X)) (p : ℝ × ℝ) :
    floerStrip u p = diskExtension u (stripPoint (1 - p.2, p.1)) :=
  (FloerAnalysis.Transverse.diskExtension_stripPoint u _).symm

variable [ChartedSpace (Fin d → ℂ) X]

/-- The source's equation is `∂v/∂σ + I_τ ∂v/∂τ = 0`, with the edge of time `0` in `L₀` and that of
time `1` in `L₁`, from `x` at `-∞` to `y` at `+∞`. -/
theorem isFloerStrip_iff {I : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} :
    IsFloerStrip I L₀ L₁ x y v ↔ ContinuousOn v (univ ×ˢ Icc 0 1) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (univ ×ˢ Ioo 0 1) ∧
      (∀ p ∈ univ ×ˢ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v p (1, 0) +
        I p.2 (v p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v p (0, 1)) = 0) ∧
      (∀ σ : ℝ, v (σ, 0) ∈ L₀ ∧ v (σ, 1) ∈ L₁) ∧
      Tendsto v (atBot ×ˢ 𝓟 (Icc 0 1)) (𝓝 x) ∧ Tendsto v (atTop ×ˢ 𝓟 (Icc 0 1)) (𝓝 y) :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **The rigid strips are solutions of the source's equation** `∂v/∂σ + I_τ ∂v/∂τ = 0`, for the
path `I_τ = J_{1-τ}`, up to translations of `σ`. -/
theorem mem_rigidStrips_iff [T2Space X] (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} :
    O ∈ rigidStrips J L₀ L₁ x y ↔ ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X))
      (h : IsWhitneyDisk L₀ L₁ x y u),
      IsFloerStrip (fun τ => J (1 - τ)) L₀ L₁ x y (floerStrip u) ∧
        IsCutOutWithIndex J (Quot.mk _ ⟨u, h⟩) u 1 ∧
        O = {w | ∃ c : ℝ, ∀ σ, ∀ τ ∈ Icc (0 : ℝ) 1,
          floerStrip w (σ, τ) = floerStrip u (σ + c, τ)} :=
  EmbeddedKahler.mem_rigidStrips_iff hJ

/-- **For a regular path each solution of the source's equation** between common points is the strip
of exactly one disk, and this is cut out transversally. -/
theorem existsUnique_isCutOutWithIndex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : X → E} {L₀ L₁ : Set E} (hJ : IsRegularPath ι J L₀ L₁) (hx : ι x ∈ L₀ ∩ L₁)
    (hy : ι y ∈ L₀ ∩ L₁) (hv : IsFloerStrip (fun τ => J (1 - τ)) (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y v) :
    ∃! u : C(Metric.closedBall (0 : ℂ) 1, X), EqOn (floerStrip u) v (univ ×ˢ Icc 0 1) ∧
      ∃ (h : IsWhitneyDisk (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y u) (n : ℕ),
        IsCutOutWithIndex J (Quot.mk _ ⟨u, h⟩) u n :=
  hJ.existsUnique_isCutOutWithIndex hx hy hv

end Equation

/-! ### Regular paths -/

section Regular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {L₀ L₁ : Set E}

/-- No path is regular for two submanifolds with a common tangent vector at a common point. -/
theorem not_isRegularPath_of_tangent {y v : E} (hy : y ∈ L₀ ∩ L₁) (hv : v ≠ 0)
    (h0 : v ∈ tangent L₀ y) (h1 : v ∈ tangent L₁ y) : ¬ IsRegularPath ι J L₀ L₁ := fun hr => by
  have := hr.2.1 y hy ▸ Submodule.mem_inf.2 ⟨h0, h1⟩
  exact hv ((Submodule.mem_bot ℝ).1 this)

/-- Without common points every admissible path is regular. -/
theorem isRegularPath_of_disjoint (hJ : IsFloerPath ι J) (h : L₀ ∩ L₁ = ∅) :
    IsRegularPath ι J L₀ L₁ :=
  ⟨hJ, by simp [h], fun x hx => by simp [h] at hx⟩

/-- So then the regular paths are the admissible ones. -/
theorem isRegularPath_iff_of_disjoint (h : L₀ ∩ L₁ = ∅) :
    IsRegularPath ι J L₀ L₁ ↔ IsFloerPath ι J :=
  ⟨And.left, fun hJ => isRegularPath_of_disjoint hJ h⟩

/-- On `ℂ²` there is a smooth path of almost complex structures, tamed by the Kähler form, that is
regular for no two submanifolds. -/
theorem exists_tame_not_isRegularPath :
    ∃ J : EndomorphismPath 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ),
      IsAlmostComplexPath 𝓘(ℝ, Fin 2 → ℂ) J ∧
        ∀ L₀ L₁ : Set (EuclideanSpace ℂ (Fin 2)),
          ¬ IsRegularPath (d := 2) ⇑(flatEmb 2) J L₀ L₁ :=
  let ⟨J, hJ, _, _, h⟩ := exists_tame_not_isFloerPath
  ⟨J, hJ, fun _ _ hr => h hr.1⟩

variable [FiniteDimensional ℂ E] {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ}

section Solutions

variable (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
  (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) (hJ : IsFloerPath ι J) {x y : M}
  (hx : x ∈ ι ⁻¹' (L₀ ∩ L₁)) (hy : y ∈ ι ⁻¹' (L₀ ∩ L₁))
  {φ : WhitneyClass (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y} {u : C(Metric.closedBall (0 : ℂ) 1, M)}
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y φ)
include h₀ h₁ ht hJ hx hy hu

/-- **The index is the dimension of the space of solutions**: those in the class of a solution that
is cut out with index `n` form a manifold of dimension `n` near it. -/
theorem exists_chart_of_isCutOutWithIndex {n : ℕ} (h : IsCutOutWithIndex J φ u n) :
    ∃ e : OpenPartialHomeomorph (moduliSpace 𝓘(ℝ, Fin d → ℂ) J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y φ)
      (EuclideanSpace ℝ (Fin n)), ⟨u, hu⟩ ∈ e.source := by
  have := hJ.2.2.2.1.isEmbedding.t2Space
  have := FiniteDimensional.complexToReal E
  exact (SeidelSmith.isStraightPair_preimage hJ.2.2.2 h₀.2.1 h₁.2.1 h₀.1 h₁.1
    ht).exists_chart_moduliSpace (SeidelSmith.isTamedPath_of_isFloerPath hJ.2.2.2 hJ h₀.2.2.1
      h₁.2.2.1) (SeidelSmith.isAlmostComplexPath_complexStructurePath hJ.2.2.2) hx hy hu h

/-- So a solution that is cut out with index zero is constant, as its translates are near it. -/
theorem eq_of_isCutOutWithIndex_zero (h : IsCutOutWithIndex J φ u 0)
    (z : Metric.closedBall (0 : ℂ) 1) : u z = x := by
  have := hJ.2.2.2.1.isEmbedding.t2Space
  have := FiniteDimensional.complexToReal E
  exact (SeidelSmith.isStraightPair_preimage hJ.2.2.2 h₀.2.1 h₁.2.1 h₀.1 h₁.1
    ht).eq_of_isCutOutWithIndex_zero (SeidelSmith.isTamedPath_of_isFloerPath hJ.2.2.2 hJ h₀.2.2.1
      h₁.2.2.1) (SeidelSmith.isAlmostComplexPath_complexStructurePath hJ.2.2.2) hx hy hu h z

end Solutions

variable (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
include h₀ h₁

/-- **Rigid strips are isolated up to translation**: the translates of one form an open set in the
space of all solutions between its ends. -/
theorem exists_isOpen_of_mem_rigidStrips (hη : IsVolumeFormOn (range ι) η)
    (hJ : IsRegularPath ι J L₀ L₁) {x y : M} (hx : x ∈ ι ⁻¹' (L₀ ∩ L₁))
    (hy : y ∈ ι ⁻¹' (L₀ ∩ L₁)) {O : Set C(Metric.closedBall (0 : ℂ) 1, M)}
    (hO : O ∈ rigidStrips J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y) : ∃ U, IsOpen U ∧
      O = U ∩ ⋃ φ, moduliSpace 𝓘(ℝ, Fin d → ℂ) J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y φ :=
  SeidelSmith.exists_isOpen_of_mem_rigidStrips hJ.1.2.2.2 h₀ h₁ hη hJ hx hy hO

variable (hι : IsKahlerEmbedding (d := d) ι) (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
include hι hc₀ hc₁

/-- Two compact exact Lagrangian submanifolds that meet transversely have a regular path. -/
theorem exists_isRegularPath (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) :
    ∃ J, IsRegularPath (d := d) ι J L₀ L₁ :=
  SeidelSmith.exists_isRegularPath hι h₀ h₁ hc₀ hc₁ ht

/-- Its rigid strips between two common points are finite in number. -/
theorem finite_rigidStrips (hη : IsVolumeFormOn (range ι) η) (hJ : IsRegularPath ι J L₀ L₁)
    {x y : M} (hx : x ∈ ι ⁻¹' (L₀ ∩ L₁)) (hy : y ∈ ι ⁻¹' (L₀ ∩ L₁)) :
    (rigidStrips J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y).Finite :=
  SeidelSmith.finite_rigidStrips_of_isRegularPath hι h₀ h₁ hc₀ hc₁ hη hJ hx hy

end Regular

/-- The plane is a Kähler submanifold of `ℂ`. -/
theorem isKahlerEmbedding_plane : IsKahlerEmbedding (d := 1) ⇑planeEmb :=
  isKahlerEmbedding_planeEmb

theorem axis₀_inter_axis₁ : axis₀ ∩ axis₁ = {0} := by
  ext z
  simp [axis₀, axis₁, Complex.ext_iff, and_comm]

theorem line_half : GradingTest.line (1 / 2) = Submodule.span ℝ {Complex.I} := by
  rw [GradingTest.line, Circle.coe_exp,
    show ((Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

theorem tangent_axis₁ {y : ℂ} (hy : y ∈ axis₁) : tangent axis₁ y = GradingTest.line (1 / 2) := by
  rw [line_half]
  refine le_antisymm (Submodule.span_le.2 fun v hv => ?_) ?_
  · have hd : HasFDerivWithinAt (fun z : ℂ => z.re) Complex.reCLM axis₁ y :=
      Complex.reCLM.hasFDerivWithinAt
    have h0 : HasFDerivWithinAt (fun z : ℂ => z.re) (0 : ℂ →L[ℝ] ℝ) axis₁ y :=
      (hasFDerivWithinAt_const (0 : ℝ) y axis₁).congr (fun x hx => hx) hy
    have hre : v.re = 0 := by simpa using hd.unique_on h0 hv
    exact Submodule.mem_span_singleton.2 ⟨v.im, Complex.ext (by simp [hre]) (by simp)⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ?_
    rw [← add_sub_cancel_left y Complex.I]
    refine mem_tangentConeAt_of_segment_subset ?_
    rintro z ⟨r, s, -, -, -, rfl⟩
    simp [axis₁, show y.re = 0 from hy]

/-- The complex structure is regular for the two axes. -/
theorem isRegularPath_axes : IsRegularPath (d := 1) ⇑planeEmb planeJ axis₀ axis₁ := by
  refine ⟨isFloerPath_complexStructure isKahlerEmbedding_plane, fun y hy => ?_,
    fun x hx y hy => ?_⟩
  · obtain rfl : y = 0 := by simpa [axis₀_inter_axis₁] using hy
    rw [tangent_axis₀ hy.1, tangent_axis₁ hy.2, eq_bot_iff]
    intro v hv
    simp only [Submodule.mem_inf, line_half, Submodule.mem_span_singleton] at hv
    obtain ⟨⟨a, rfl⟩, b, hb⟩ := hv
    have h2 := congrArg Complex.re hb
    simp at h2
    simp [← h2]
  · have h0 : ∀ z : Fin 1 → ℂ, z ∈ planeEmb ⁻¹' (axis₀ ∩ axis₁) → z = 0 := fun z hz => by
      rw [axis₀_inter_axis₁] at hz
      exact funext fun k => Subsingleton.elim k 0 ▸ hz
    obtain rfl := h0 x hx
    obtain rfl := h0 y hy
    refine fun φ u hu => ⟨0, ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_zero_of_mem_moduliSpace_crossing hu
    exact isCutOutWithIndex_crossing

/-- No path is regular for the real axis and itself. -/
theorem not_isRegularPath_line (J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) :
    ¬ IsRegularPath (d := 1) ⇑planeEmb J axis₀ axis₀ := by
  have h : (1 : ℂ) ∈ tangent axis₀ 0 := by
    rw [tangent_axis₀ Complex.zero_im]
    exact Submodule.mem_span_singleton_self _
  exact not_isRegularPath_of_tangent ⟨Complex.zero_im, Complex.zero_im⟩ one_ne_zero h h

/-- A point meets itself transversally, but its constant strip is not cut out: half dimension
fails. -/
theorem not_isRegularPath_point :
    (∀ y ∈ ({0} : Set (EuclideanSpace ℂ (Fin 1))) ∩ {0},
        tangent ({0} : Set (EuclideanSpace ℂ (Fin 1))) y ⊓
          tangent ({0} : Set (EuclideanSpace ℂ (Fin 1))) y = ⊥) ∧
      ¬ IsRegularPath (d := 1) ⇑(flatEmb 1) (complexStructurePath (Fin 1 → ℂ)) {0} {0} := by
  refine ⟨fun y hy => by
    rw [mem_singleton_iff.1 hy.1, EmbeddedKahler.Sanity.tangent_singleton, inf_bot_eq],
    fun ⟨hJ, _, hc⟩ => ?_⟩
  have h0 : (0 : Fin 1 → ℂ) ∈ flatEmb 1 ⁻¹' ({0} ∩ {0}) := ⟨map_zero _, map_zero _⟩
  let u : C(Metric.closedBall (0 : ℂ) 1, Fin 1 → ℂ) := ContinuousMap.const _ 0
  have hu : IsWhitneyDisk (flatEmb 1 ⁻¹' {0}) (flatEmb 1 ⁻¹' {0}) 0 0 u :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => map_zero _, fun _ _ _ => map_zero _⟩
  obtain ⟨n, r, b, ⟨-, hinv, -, -, hT, -, -⟩, -⟩ :=
    hc 0 h0 0 h0 (Quot.mk _ ⟨u, hu⟩) u ⟨hJ.1, hu, rfl, isHolomorphicDisk_constDisk _ _⟩
  have hp : ((1, 0) : ℝ × ℝ) ∈ strip := ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
  have he : r.frame (1, 0) (fun _ => 1) ∈
      tangentVectors (flatEmb 1 ⁻¹' {0}) (r.map (1, 0)) :=
    (hT 0).1 ▸ ⟨fun _ => 1, fun _ => Complex.one_im, rfl⟩
  obtain ⟨c, -, hrange, -, hv⟩ := he
  have hconst : c = fun _ => 0 := funext fun t =>
    (EuclideanSpace.equiv (Fin 1) ℂ).symm.injective
      ((hrange (mem_range_self t)).trans (map_zero _).symm)
  subst hconst
  rw [mfderiv_const] at hv
  have h1 := DFunLike.congr_fun (hinv (1, 0) hp).2 (fun _ => 1)
  rw [ContinuousLinearMap.comp_apply, ← hv] at h1
  simp at h1
  exact one_ne_zero ((congrFun h1 0).symm.trans (congrFun (map_zero _) 0))

/-! ### Two circles -/

section Circles

open FurtherNotions.KahlerFloer.Lens

/-- Two circles that bound a lens, in the plane without two points: the complex structure is regular
for them. -/
theorem isRegularPath_circles :
    IsRegularPath (d := 1) embedding (complexStructurePath plane) (lagrangian (-1))
      (lagrangian 1) :=
  isRegularPath_complexStructurePath

/-- They meet in the corners of the lens, with one rigid strip from the corner `-i` to the corner
`i`. -/
theorem rigidStrips_corners : circle (-1) ∩ circle 1 = {bottom, top} ∧
    (rigidStrips (d := 1) (complexStructurePath plane) (circle (-1)) (circle 1) bottom top).ncard =
      1 := by
  rw [rigidStrips_bottom_top, ncard_singleton]
  exact ⟨circle_inter_circle, rfl⟩

end Circles

/-! ### Graded Lagrangian submanifolds and volume forms -/

/-- The point `1` with the grading that is zero there is a graded exact Lagrangian submanifold of
itself, whatever the values of the grading elsewhere. -/
theorem isGradedLagrangian_one :
    IsGradedLagrangian (d := 0) ({1} : Set ℂ)
      (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1) {1}
      (fun y => if y = 1 then 0 else 1 / 2) := by
  refine ⟨subset_rfl, fun x hx => ?_, fun y hy v hv w _ => ?_,
    ⟨univ, fun _ => 0, isOpen_univ, subset_univ _, contDiffOn_const, fun y hy v hv => ?_⟩,
    continuousOn_singleton _ _, fun y hy => ?_⟩
  · obtain rfl : x = 1 := hx
    let F : ℂ →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM]
    refine ⟨2, fun z => F z - F 1, by simp [Complex.finrank_real_complex],
      F.contDiff.sub contDiff_const, ?_, univ, isOpen_univ, mem_univ _, ?_⟩
    · rw [(F.hasFDerivAt.sub_const (F 1)).fderiv]
      exact fun w => ⟨⟨w 0, w 1⟩, funext fun i => by fin_cases i <;> simp [F]⟩
    · ext z
      simp [F, funext_iff, Fin.forall_fin_two, Complex.ext_iff, sub_eq_zero]
  all_goals obtain rfl : y = 1 := hy
  · rw [EmbeddedKahler.Sanity.tangent_singleton, Submodule.mem_bot] at hv
    simp [symplecticForm, hv]
  · rw [EmbeddedKahler.Sanity.tangent_singleton, Submodule.mem_bot] at hv
    simp [liouvilleForm, symplecticForm, hv]
  · have : Subsingleton (tangent ({1} : Set ℂ) 1) := by
      rw [EmbeddedKahler.Sanity.tangent_singleton]
      infer_instance
    exact ⟨Module.Basis.empty _, by simp, by simp [AlternatingMap.constOfIsEmpty]⟩

/-- A form that jumps on a set is no volume form on it, however it behaves elsewhere. -/
theorem not_isVolumeFormOn_jump :
    ¬ IsVolumeFormOn (d := 0) {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}
      (fun y => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) (if 0 < y.re then 2 else 1)) := by
  rintro ⟨hc, -⟩
  have h := hc.comp_continuous (f := fun r : NNReal => (((r : ℝ) : ℂ), (0 : Fin 0 → ℂ)))
    (by fun_prop) fun r => ⟨⟨by simp, by simp⟩, fun i => i.elim0⟩
  have h' : Continuous fun r : NNReal => (if 0 < r then (2 : ℂ) else 1) :=
    h.congr fun r => by simp [AlternatingMap.constOfIsEmpty]
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 (h'.continuousAt (x := 0)) 1 one_pos
  lift δ to NNReal using hδ.le
  have hr : (0 : NNReal) < δ / 2 := by exact_mod_cast half_pos hδ
  have := hb (x := δ / 2) (by
    rw [NNReal.dist_eq]; push_cast; rw [sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  norm_num [hr, dist_eq_norm] at this

end EmbeddedKahler.FloerSanity

end
