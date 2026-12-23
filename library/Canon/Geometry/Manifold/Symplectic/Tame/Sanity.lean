import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Geometry.Manifold.ChernSimons.WKB
import Canon.Lemmas.Manifold.AlmostComplexShear
import Canon.Models.SymplecticPlane
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Tests for tame structures, Lagrangian embeddings and areas

On the plane multiplication by `i` is tamed by `dx ∧ dy` and by its positive multiples only.  The
twisted turns of `ℂ²` are tamed up to a bound, without preserving the form.  Lagrangians are totally
real for a tame structure.  The real line is
Lagrangian, but not the line wound around a circle, and in `ℂ²` the real plane is Lagrangian while a
complex line, which has half the dimension, is not; the graph of a one-form is Lagrangian exactly
when the form is closed.  The disc of radius `r` has area `π r²`, with sign `-` for the reversed
orientation.
-/

noncomputable section

namespace SymplecticForm.TameSanity

open Metric Complex MeasureTheory
open Canon.Models.SymplecticPlane
open scoped Manifold ContDiff

/-- A constant field of endomorphisms of square `-1` is an almost complex structure. -/
theorem isAlmostComplexStructure_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (hT : ∀ v, T (T v) = -v) :
    IsAlmostComplexStructure (M := E) fun _ => T where
  comp_self _ := ContinuousLinearMap.ext hT
  contMDiff x₀ := (contMDiffAt_endSection_model_iff _ x₀).2 contDiffAt_const

/-- Multiplication by `a` is an almost complex structure that is tamed by `c dx ∧ dy` exactly when
`a² = -1` and `0 < c Im a`. -/
theorem isTamed_mulField_iff (c : ℝ) (hc : c ≠ 0) (a : ℂ) :
    (form c hc).IsTamed (mulField a) ↔ a * a = -1 ∧ 0 < c * a.im := by
  have key : ∀ v : ℂ, (c • areaForm) ![v, a * v] = c * a.im * normSq v := fun v => by
    rw [ContinuousAlternatingMap.smul_apply, areaForm_apply, smul_eq_mul, normSq_apply, mul_re,
      mul_im]
    ring
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨isAlmostComplexStructure_const _ fun v => ?_,
    fun x v hv => ?_⟩⟩
  · have h1 : a * (a * 1) = -1 := DFunLike.congr_fun (h.comp_self (0 : ℂ)) (1 : ℂ)
    rwa [mul_one] at h1
  · have h1 : 0 < (c • areaForm) ![(1 : ℂ), a * 1] := h.pos (0 : ℂ) (1 : ℂ) (one_ne_zero (α := ℂ))
    rw [key] at h1
    simpa using h1
  · change a * (a * v) = -v
    rw [← mul_assoc, h.1, neg_one_mul]
  · exact (key v).symm ▸ mul_pos h.2 (normSq_pos.2 hv) |>.trans_eq rfl

/-- Multiplication by `i` is tamed by the positive multiples of `dx ∧ dy` only, and `-i` and the
zero field are not tamed by `dx ∧ dy`. -/
theorem isTamed_mulI_iff (c : ℝ) (hc : c ≠ 0) :
    ((form c hc).IsTamed (mulField I) ↔ 0 < c) ∧
      ¬ (form 1 one_ne_zero).IsTamed (mulField (-I)) ∧
      ¬ (form 1 one_ne_zero).IsTamed (mulField 0) := by
  simp [isTamed_mulField_iff]

/-- The form is positive also on the lines of `1 + i`, but this is no almost complex structure. -/
theorem not_isTamed_one_add_I : ¬ (form 1 one_ne_zero).IsTamed (mulField (1 + I)) := by
  rw [isTamed_mulField_iff]
  rintro ⟨h, -⟩
  have := congrArg im h
  norm_num at this

/-- The map `(z, w) ↦ (i z + c w̄, i w)` of `ℂ²`. -/
def twistedTurn (c : ℝ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  ((ContinuousLinearMap.mul ℝ ℂ I).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    c • (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
      ((ContinuousLinearMap.mul ℝ ℂ I).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

/-- The values of the twisted turn. -/
theorem twistedTurn_apply (c : ℝ) (v : ℂ × ℂ) :
    twistedTurn c v = (I * v.1 + c • starRingEnd ℂ v.2, I * v.2) :=
  rfl

/-- The standard form on the lines of the twisted turn. -/
theorem areaFormTwo_twistedTurn (c : ℝ) (v : ℂ × ℂ) : areaFormTwo ![v, twistedTurn c v] =
    (v.1.re - c / 2 * v.2.im) ^ 2 + (v.1.im - c / 2 * v.2.re) ^ 2 +
      (1 - c ^ 2 / 4) * (v.2.re ^ 2 + v.2.im ^ 2) := by
  rw [areaFormTwo_apply, twistedTurn_apply]
  simp
  ring

/-- The standard form of `ℂ²` tames the twisted turns with `|c| < 2` only. -/
theorem isTamed_twistedTurn_iff (c : ℝ) :
    formTwo.IsTamed (fun _ => twistedTurn c) ↔ c ^ 2 < 4 := by
  refine ⟨fun h => ?_, fun h => ⟨isAlmostComplexStructure_const _ fun v => ?_, fun x v hv => ?_⟩⟩
  · have h1 : 0 < areaFormTwo ![(((c / 2 : ℝ) : ℂ), I), twistedTurn c (((c / 2 : ℝ) : ℂ), I)] :=
      h.pos (0 : ℂ × ℂ) (((c / 2 : ℝ) : ℂ), I) fun h0 => I_ne_zero (congrArg Prod.snd h0)
    rw [areaFormTwo_twistedTurn] at h1
    simp at h1
    linarith
  · rw [twistedTurn_apply, twistedTurn_apply]
    refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp
  · have key (v : ℂ × ℂ) (hv : v ≠ 0) : 0 < areaFormTwo ![v, twistedTurn c v] := by
      rw [areaFormTwo_twistedTurn]
      by_contra hn
      have h0 : v.2.re ^ 2 + v.2.im ^ 2 = 0 := by
        nlinarith [sq_nonneg (v.1.re - c / 2 * v.2.im), sq_nonneg (v.1.im - c / 2 * v.2.re),
          sq_nonneg v.2.re, sq_nonneg v.2.im]
      have h1 : v.2 = 0 := normSq_eq_zero.1 ((normSq_apply _).trans (by nlinarith))
      refine hv (Prod.ext (normSq_eq_zero.1 ((normSq_apply _).trans ?_)) h1)
      simp only [h1, zero_re, zero_im] at hn
      nlinarith [sq_nonneg v.1.re, sq_nonneg v.1.im]
    exact key v hv

/-- The standard form of `ℂ²` tames a field of twisted turns exactly when the field is smooth and
stays below the bound of `isTamed_twistedTurn_iff`. -/
theorem isTamed_twistedTurn_field_iff (f : ℂ × ℂ → ℝ) :
    formTwo.IsTamed (fun x => twistedTurn (f x)) ↔ ContDiff ℝ ∞ f ∧ ∀ x, f x ^ 2 < 4 := by
  have e (c : ℝ) : twistedTurn c = twistedTurn 0 + c • (twistedTurn 1 - twistedTurn 0) :=
    ContinuousLinearMap.ext fun v => by simp [twistedTurn_apply]
  refine ⟨fun h => ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_⟩, fun h => ⟨⟨fun x => ?_,
    fun x => ?_⟩, fun x => ((isTamed_twistedTurn_iff _).2 (h.2 x)).pos x⟩⟩
  · have h1 := (contMDiffAt_endSection_model_iff _ x).1 (h.contMDiff x)
    have h2 : ContDiffAt ℝ ∞ (fun x => (twistedTurn (f x) (0, 1)).1.re) x :=
      reCLM.contDiff.contDiffAt.comp x (contDiffAt_fst.comp x (h1.clm_apply contDiffAt_const))
    simpa [twistedTurn_apply] using h2
  · have h1 : 0 < areaFormTwo ![(((f x / 2 : ℝ) : ℂ), I),
        twistedTurn (f x) (((f x / 2 : ℝ) : ℂ), I)] :=
      h.pos x (((f x / 2 : ℝ) : ℂ), I) fun h0 => I_ne_zero (congrArg Prod.snd h0)
    rw [areaFormTwo_twistedTurn] at h1
    simp at h1
    linarith
  · exact ((isTamed_twistedTurn_iff _).2 (h.2 x)).comp_self x
  · refine (contMDiffAt_endSection_model_iff _ x).2 ?_
    have h1 := h.1.contDiffAt (x := x)
    change ContDiffAt ℝ ∞ (fun x => twistedTurn (f x)) x
    simp only [e (f _)]
    fun_prop

/-- A tame structure need not preserve the form. -/
theorem exists_isTamed_not_invariant : ∃ T : ℂ × ℂ →L[ℝ] ℂ × ℂ, formTwo.IsTamed (fun _ => T) ∧
    ∃ v w, areaFormTwo ![T v, T w] ≠ areaFormTwo ![v, w] := by
  refine ⟨twistedTurn 1, (isTamed_twistedTurn_iff 1).2 (by norm_num), (1, 0), (0, 1), ?_⟩
  rw [areaFormTwo_apply, areaFormTwo_apply, twistedTurn_apply, twistedTurn_apply]
  simp

/-- The zero field is tamed by no form on the plane. -/
theorem not_isTamed_zero (σ : SymplecticForm 𝓘(ℝ, ℂ) ℂ) : ¬ σ.IsTamed (fun _ => 0) := fun h => by
  have h1 := h.pos (0 : ℂ) (1 : ℂ) (one_ne_zero (α := ℂ))
  rw [(σ.toFun 0).map_coord_zero (i := (1 : Fin 2)) (show (0 : ℂ →L[ℝ] ℂ) (1 : ℂ) = 0 from rfl)] at h1
  exact lt_irrefl _ h1

/-- **Lagrangian submanifolds are totally real** for a tame almost complex structure: it takes no
nonzero vector tangent to them to a tangent one. -/
theorem eq_zero_of_isLagrangianEmbedding {E F M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y] {σ : SymplecticForm 𝓘(ℝ, E) M}
    {J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hJ : σ.IsTamed J) {i : Y → M}
    (hi : σ.IsLagrangianEmbedding 𝓘(ℝ, F) i) {y : Y} {v w : TangentSpace 𝓘(ℝ, F) y}
    (h : J (i y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i y v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i y w) : v = 0 := by
  by_contra hv
  have h1 := hJ.pos (i y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i y v) fun h0 =>
    hv (hi.1.injective_mfderiv y (h0.trans (map_zero _).symm))
  rw [h, hi.2.2] at h1
  exact lt_irrefl _ h1

/-- A point is Lagrangian for no form on the plane. -/
theorem not_isLagrangianEmbedding_point_any (σ : SymplecticForm 𝓘(ℝ, ℂ) ℂ) :
    ¬ σ.IsLagrangianEmbedding 𝓘(ℝ, Fin 0 → ℝ) (fun _ : Fin 0 → ℝ => (0 : ℂ)) := fun h => by
  have := h.2.1
  simp [finrank_real_complex] at this

/-- A linear injection is an embedded submanifold. -/
theorem isEmbeddedSubmanifold_clm {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] (g : F →L[ℝ] E)
    (hg : Function.Injective g) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) (g : F → E) where
  isEmbedding := (g.toLinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 hg)).isEmbedding
  contMDiff := g.contMDiff
  injective_mfderiv y := by
    rw [mfderiv_eq_fderiv, g.fderiv]
    exact hg

/-- A linear injection of a space of half the dimension on which the constant form vanishes is
Lagrangian, and only then. -/
theorem isLagrangianEmbedding_clm_iff {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (α : E [⋀^Fin 2]→L[ℝ] ℝ) (hα : ∀ v, (∀ w, α ![v, w] = 0) → v = 0) (g : F →L[ℝ] E)
    (hg : Function.Injective g) :
    (constForm α hα).IsLagrangianEmbedding 𝓘(ℝ, F) (g : F → E) ↔
      Module.finrank ℝ E = 2 * Module.finrank ℝ F ∧ ∀ v w, α ![g v, g w] = 0 := by
  refine ⟨fun h => ⟨h.2.1, fun v w => ?_⟩, fun h => ⟨isEmbeddedSubmanifold_clm g hg, h.1,
    fun y v w => ?_⟩⟩
  · have := h.2.2 0 v w
    simp only [mfderiv_eq_fderiv, g.fderiv] at this
    exact this
  · simp only [mfderiv_eq_fderiv, g.fderiv]
    exact h.2 v w

/-- The real line is Lagrangian in the plane. -/
theorem isLagrangianEmbedding_realLine :
    (form 1 one_ne_zero).IsLagrangianEmbedding 𝓘(ℝ, ℝ) (fun t : ℝ => (t : ℂ)) :=
  (isLagrangianEmbedding_clm_iff _ _ ofRealCLM ofReal_injective).2
    ⟨by simp [finrank_real_complex], fun v w => by simp [areaForm_apply]⟩

/-- The positive half-line is Lagrangian in the plane, though it is not closed. -/
theorem isLagrangianEmbedding_halfLine :
    (form 1 one_ne_zero).IsLagrangianEmbedding 𝓘(ℝ, ℝ) (fun t : ℝ => ((Real.exp t : ℝ) : ℂ)) := by
  have key (t v : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => ((Real.exp t : ℝ) : ℂ)) t v =
      ((v * Real.exp t : ℝ) : ℂ) := by
    rw [mfderiv_eq_fderiv, (Real.hasDerivAt_exp t).ofReal_comp.hasFDerivAt.fderiv]
    change v • ((Real.exp t : ℝ) : ℂ) = _
    simp
  have inj (t : ℝ) : Function.Injective fun v : ℝ => ((v * Real.exp t : ℝ) : ℂ) := fun v w h =>
    mul_right_cancel₀ (Real.exp_pos t).ne' (ofReal_injective h)
  refine ⟨⟨isometry_ofReal.isEmbedding.comp Real.isOpenEmbedding_exp.isEmbedding, ?_,
    fun t v w h => inj t ((key t v).symm.trans (h.trans (key t w)))⟩,
    by simp [finrank_real_complex], fun t v w => ?_⟩
  · rw [contMDiff_iff_contDiff]
    exact ofRealCLM.contDiff.comp Real.contDiff_exp
  · refine Eq.trans (congrArg₂ (fun a b : ℂ => ((1 : ℝ) • areaForm) ![a, b]) (key t v) (key t w)) ?_
    rw [ContinuousAlternatingMap.smul_apply, areaForm_apply]
    simp

/-- The whole plane is not Lagrangian in itself. -/
theorem not_isLagrangianEmbedding_id :
    ¬ (form 1 one_ne_zero).IsLagrangianEmbedding 𝓘(ℝ, ℂ) (fun z : ℂ => z) := fun h => by
  have := h.2.1
  simp [finrank_real_complex] at this

/-- A point is not Lagrangian in the plane, though the form vanishes on it. -/
theorem not_isLagrangianEmbedding_point :
    ¬ (form 1 one_ne_zero).IsLagrangianEmbedding 𝓘(ℝ, Fin 0 → ℝ) (fun _ : Fin 0 → ℝ => (0 : ℂ)) :=
  fun h => by
  have := h.2.1
  simp [finrank_real_complex] at this

/-- A constant map of the line is not Lagrangian: it is no embedding. -/
theorem not_isLagrangianEmbedding_const :
    ¬ (form 1 one_ne_zero).IsLagrangianEmbedding 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℂ)) := fun h =>
  zero_ne_one (α := ℝ) (h.1.isEmbedding.injective rfl)

/-- The line wound around the unit circle is immersed, but it is no embedding and so not
Lagrangian. -/
theorem not_isLagrangianEmbedding_winding :
    ¬ (form 1 one_ne_zero).IsLagrangianEmbedding 𝓘(ℝ, ℝ) (fun t : ℝ => exp (t * I)) := fun h => by
  have : (2 * Real.pi : ℝ) = 0 := h.1.isEmbedding.injective (by simp)
  exact Real.two_pi_pos.ne' this

/-- The branch of a nodal cubic that starts at the node, passes it again and goes on to infinity is
immersed without double points, but it is no embedding and so not Lagrangian. -/
theorem not_isLagrangianEmbedding_node :
    ¬ (form 1 one_ne_zero).IsLagrangianEmbedding 𝓘(ℝ, ℝ)
      (fun t : ℝ => ((exp t - 1) ^ 2 - 1) * (1 + (exp t - 1) * I)) := fun h => by
  have h0 : Filter.Tendsto (fun t : ℝ => exp t) Filter.atBot (nhds 0) := by
    simpa [Function.comp_def] using (continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
  have h1 := (((h0.sub_const 1).pow 2).sub_const 1).mul
    (((h0.sub_const 1).mul_const I).const_add 1)
  have h2 : exp (Real.log 2 : ℝ) = 2 := by rw [← ofReal_exp, Real.exp_log two_pos, ofReal_ofNat]
  refine not_tendsto_nhds_of_tendsto_atBot Filter.tendsto_id (Real.log 2)
    (h.1.isEmbedding.tendsto_nhds_iff.2 (h1.mono_right (congrArg nhds ?_).le))
  simp only [h2]
  ring

/-- The real plane is Lagrangian in `ℂ²`. -/
theorem isLagrangianEmbedding_realPlane :
    formTwo.IsLagrangianEmbedding 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) :=
  (isLagrangianEmbedding_clm_iff _ _ (ofRealCLM.prodMap ofRealCLM)
    (ofReal_injective.prodMap ofReal_injective)).2
    ⟨by simp [finrank_real_complex], fun v w => by simp [areaFormTwo_apply]⟩

/-- A complex line of `ℂ²` has half the dimension and is not Lagrangian. -/
theorem not_isLagrangianEmbedding_complexLine :
    ¬ formTwo.IsLagrangianEmbedding 𝓘(ℝ, ℂ) (fun z : ℂ => (z, (0 : ℂ))) := fun h => by
  have := ((isLagrangianEmbedding_clm_iff _ _ (ContinuousLinearMap.inl ℝ ℂ ℂ)
    (fun a b hab => congrArg Prod.fst hab)).1 h).2 1 I
  simp [areaFormTwo_apply] at this

/-- The graph of the one-form `a dx + b dy` on the real plane, a surface in `ℂ²`, is Lagrangian
exactly when the one-form is closed. -/
theorem isLagrangianEmbedding_graph_iff (a b : ℝ × ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) :
    formTwo.IsLagrangianEmbedding 𝓘(ℝ, ℝ × ℝ)
        (fun p : ℝ × ℝ => ((p.1 + a p * I, p.2 + b p * I) : ℂ × ℂ)) ↔
      ∀ p, fderiv ℝ a p (0, 1) = fderiv ℝ b p (1, 0) := by
  let i : ℝ × ℝ → ℂ × ℂ := fun p => (p.1 + a p * I, p.2 + b p * I)
  have hi (p : ℝ × ℝ) : HasFDerivAt i
      ((ofRealCLM.comp (.fst ℝ ℝ ℝ) + (fderiv ℝ a p).smulRight I).prod
        (ofRealCLM.comp (.snd ℝ ℝ ℝ) + (fderiv ℝ b p).smulRight I)) p := by
    have h1 := ((ha.differentiable (by simp)) p).hasFDerivAt.smul_const I
    have h2 := ((hb.differentiable (by simp)) p).hasFDerivAt.smul_const I
    simpa [i] using ((ofRealCLM.comp (.fst ℝ ℝ ℝ)).hasFDerivAt.add h1).prodMk
      ((ofRealCLM.comp (.snd ℝ ℝ ℝ)).hasFDerivAt.add h2)
  have hd (p v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℂ) i p v =
      (v.1 + fderiv ℝ a p v * I, v.2 + fderiv ℝ b p v * I) := by
    rw [mfderiv_eq_fderiv, (hi p).fderiv]
    exact Prod.ext (congrArg ((v.1 : ℂ) + ·) real_smul) (congrArg ((v.2 : ℂ) + ·) real_smul)
  have key (p v w : ℝ × ℝ) : formTwo.toFun (i p) ![mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℂ) i p v,
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℂ) i p w] =
        (v.1 * w.2 - w.1 * v.2) * (fderiv ℝ a p (0, 1) - fderiv ℝ b p (1, 0)) := by
    have lin (f : ℝ × ℝ →L[ℝ] ℝ) (u : ℝ × ℝ) : f u = u.1 * f (1, 0) + u.2 * f (0, 1) := by
      conv_lhs => rw [show u = u.1 • ((1, 0) : ℝ × ℝ) + u.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    refine (congrArg₂ (fun s t => areaFormTwo ![s, t]) (hd p v) (hd p w)).trans ?_
    rw [areaFormTwo_apply, lin _ v, lin _ w, lin (fderiv ℝ b p) v, lin (fderiv ℝ b p) w]
    simp
    ring
  refine ⟨fun h p => ?_, fun h => ⟨⟨?_, ?_, fun p v w hvw => ?_⟩, ?_, fun p v w => ?_⟩⟩
  · have h1 := (key p (1, 0) (0, 1)).symm.trans (h.2.2 p (1, 0) (0, 1))
    simpa [sub_eq_zero] using h1
  · refine Function.LeftInverse.isEmbedding (f := fun q : ℂ × ℂ => (q.1.re, q.2.re))
      (fun p => by simp) (by fun_prop) ?_
    exact continuous_iff_continuousAt.2 fun p => (hi p).continuousAt
  · refine ContDiff.contMDiff ?_
    exact ((ofRealCLM.contDiff.comp contDiff_fst).add
      ((ofRealCLM.contDiff.comp ha).mul contDiff_const)).prodMk
        ((ofRealCLM.contDiff.comp contDiff_snd).add
          ((ofRealCLM.contDiff.comp hb).mul contDiff_const))
  · have h1 := (hd p v).symm.trans (hvw.trans (hd p w))
    exact Prod.ext (by simpa using congrArg (fun q : ℂ × ℂ => q.1.re) h1)
      (by simpa using congrArg (fun q : ℂ × ℂ => q.2.re) h1)
  · simp [finrank_real_complex]
  · exact (key p v w).trans (by rw [h p, sub_self, mul_zero])

/-- For a form on a vector space a Lagrangian embedding is a Lagrangian immersion in the sense
of the phase spaces of Chern–Simons theory. -/
theorem isLagrangianImmersion_of_isLagrangianEmbedding {F E : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (α : E [⋀^Fin 2]→L[ℝ] ℝ) (hα : ∀ v, (∀ w, α ![v, w] = 0) → v = 0)
    (i : F → E) (h : (constForm α hα).IsLagrangianEmbedding 𝓘(ℝ, F) i) :
    Symplectic.IsLagrangianImmersion 𝓘(ℝ, F) (fun _ => α) i :=
  .of_const hα h.1.contMDiff h.1.injective_mfderiv h.2.1.symm h.2.2

/-- The area of the disc of radius `r` under `z ↦ z` is `c π r²`. -/
theorem area_id (c : ℝ) (hc : c ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (form c hc).area (fun z : ℂ => z) (closedBall 0 r) = c * (Real.pi * r ^ 2) := by
  have h : ∀ z : ℂ, (form c hc).toFun z ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z) z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z) z I] = c := fun z => by
    simp only [mfderiv_eq_fderiv, fderiv_fun_id]
    change (form c hc).toFun z ![(1 : ℂ), I] = c
    simp [form_apply]
  simp only [area, h, setIntegral_const, smul_eq_mul, measureReal_def, Complex.volume_closedBall]
  simp [hr]
  ring

/-- Reversing the orientation changes the sign of the area. -/
theorem area_conj :
    (form 1 one_ne_zero).area (fun z : ℂ => starRingEnd ℂ z) (closedBall 0 1) = -Real.pi := by
  have h : ∀ z : ℂ, (form 1 one_ne_zero).toFun (starRingEnd ℂ z)
      ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => starRingEnd ℂ z) z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => starRingEnd ℂ z) z I] = -1 := fun z => by
    simp only [mfderiv_eq_fderiv]
    rw [show fderiv ℝ (fun z : ℂ => starRingEnd ℂ z) z = (conjCLE : ℂ →L[ℝ] ℂ) from
      (conjCLE : ℂ →L[ℝ] ℂ).fderiv]
    change (form 1 one_ne_zero).toFun _ ![starRingEnd ℂ 1, starRingEnd ℂ I] = -1
    simp [form_apply]
  simp only [area, h, setIntegral_const, smul_eq_mul, measureReal_def, Complex.volume_closedBall]
  simp

/-- A constant map has no area. -/
theorem area_const (c : ℝ) (hc : c ≠ 0) (p : ℂ) (A : Set ℂ) :
    (form c hc).area (fun _ : ℂ => p) A = 0 := by
  have key : ∀ f : ℂ →L[ℝ] ℂ, f = 0 → (c • areaForm) ![f 1, f I] = 0 := fun f hf => by
    simp [hf, areaForm_apply]
  have h : ∀ z : ℂ, (form c hc).toFun p ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun _ : ℂ => p) z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun _ : ℂ => p) z I] = 0 := fun z => key _ mfderiv_const
  simp only [area, h, integral_zero]

/-- **The area counts multiplicities**: `z ↦ z ^ n` covers the disc `n` times and has `n` times its
area. -/
theorem area_pow (c : ℝ) (hc : c ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (form c hc).area (fun z : ℂ => z ^ n) (closedBall 0 1) = c * (n * Real.pi) := by
  have h (z : ℂ) : (form c hc).toFun (z ^ n)
      ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z ^ n) z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z ^ n) z I] = c * (n * ‖z‖ ^ (n - 1)) ^ 2 := by
    have hd := ((hasDerivAt_pow n z).hasFDerivAt.restrictScalars ℝ).fderiv
    have key (a b : ℂ) (hb : b = a) : (form c hc).toFun (z ^ n) ![b, I * a] = c * ‖a‖ ^ 2 := by
      rw [form_apply, ← normSq_eq_norm_sq, normSq_apply, hb]
      simp
    simp only [mfderiv_eq_fderiv]
    rw [hd]
    exact (key (n * z ^ (n - 1)) _ (one_mul _)).trans (by simp)
  simp only [area, h]
  rw [← integral_indicator measurableSet_closedBall]
  have h1 : (closedBall (0 : ℂ) 1).indicator (fun z => c * (n * ‖z‖ ^ (n - 1)) ^ 2) =
      fun z => (Set.Iic (1 : ℝ)).indicator (fun r => c * (n * r ^ (n - 1)) ^ 2) ‖z‖ := by
    ext z
    simp [Set.indicator]
  rw [h1, integral_fun_norm_addHaar, finrank_real_complex, measureReal_def, Complex.volume_ball]
  have h2 : ∫ y in Set.Ioi (0 : ℝ), y ^ (2 - 1) •
      (Set.Iic (1 : ℝ)).indicator (fun r => c * (n * r ^ (n - 1)) ^ 2) y = c * n / 2 := by
    have h3 (y : ℝ) : y ^ (2 - 1) • (c * (n * y ^ (n - 1)) ^ 2) = c * n ^ 2 * y ^ (2 * n - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
      rw [smul_eq_mul, show 2 * (k + 1) - 1 = 2 * k + 1 by lia, Nat.add_sub_cancel]
      ring
    have h4 : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * n := by
      exact_mod_cast show 2 * n - 1 + 1 = 2 * n by lia
    rw [← Set.indicator_smul, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp only [h3, intervalIntegral.integral_const_mul, integral_pow, h4]
    simp
    field_simp
  rw [h2]
  simp
  ring

/-- **The area is the energy.**  For a tame almost complex structure `J` the area of a
pseudoholomorphic map is half the integral of `|∂ₓu|² + |∂ᵧu|²`, where `|v|² = ω(v, J v)` for a
tangent vector `v`, and so it is not negative. -/
theorem area_eq_energy {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hJ : σ.IsTamed J)
    {u : ℂ → X} {A : Set ℂ} (hA : MeasurableSet A)
    (hu : ∀ z ∈ A, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z I = J (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ))) :
    σ.area u A = ∫ z in A, (1 / 2 : ℝ) *
        (σ.toFun (u z) ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ),
            J (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ))] +
          σ.toFun (u z) ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z I,
            J (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z I)]) ∧ 0 ≤ σ.area u A := by
  have key (x : X) (v w : TangentSpace 𝓘(ℝ, E) x) (h : w = J x v) :
      σ.toFun x ![v, w] = (1 / 2 : ℝ) * (σ.toFun x ![v, J x v] + σ.toFun x ![w, J x w]) ∧
        0 ≤ σ.toFun x ![v, w] := by
    subst h
    have h1 : σ.toFun x ![J x v, J x (J x v)] = σ.toFun x ![v, J x v] := by
      let α := (σ.toFun x).toAlternatingMap
      calc α ![J x v, J x (J x v)]
          = α (Function.update ![J x v, v] 1 (-v)) := by
            rw [show J x (J x v) = -v from DFunLike.congr_fun (hJ.comp_self x) v]
            exact congrArg α (funext fun i => by fin_cases i <;> rfl)
        _ = -α (![v, J x v] ∘ Equiv.swap 0 1) := by
            rw [α.map_update_neg]
            exact congrArg (fun m => -α m) (funext fun i => by fin_cases i <;> rfl)
        _ = α ![v, J x v] := by rw [α.map_swap _ (by decide), neg_neg]
    refine ⟨by rw [h1]; ring, ?_⟩
    · rcases eq_or_ne v 0 with rfl | hv
      · exact ((σ.toFun x).map_coord_zero 0 rfl).ge
      · exact (hJ.pos x v hv).le
  exact ⟨setIntegral_congr_fun hA fun z hz => (key _ _ _ (hu z hz)).1,
    setIntegral_nonneg hA fun z hz => (key _ _ _ (hu z hz)).2⟩

/-- Only the values inside the open disc count for the area of the closed disc. -/
theorem area_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (σ : SymplecticForm 𝓘(ℝ, E) M) {u v : ℂ → M} (h : Set.EqOn u v (ball 0 1)) :
    σ.area u (closedBall 0 1) = σ.area v (closedBall 0 1) := by
  have hae : ball (0 : ℂ) 1 =ᵐ[volume] closedBall (0 : ℂ) 1 := by
    refine ae_eq_of_subset_of_measure_ge ball_subset_closedBall ?_
      measurableSet_ball.nullMeasurableSet (by simp)
    simp [Complex.volume_ball, Complex.volume_closedBall]
  simp only [area, ← setIntegral_congr_set hae]
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have he : u =ᶠ[nhds z] v := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) h
  simp only [he.mfderiv_eq]
  rw [he.eq_of_nhds]

end SymplecticForm.TameSanity

end
