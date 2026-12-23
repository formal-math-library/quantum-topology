import Canon.Bordism.Higher.Submanifold
import Canon.CobordismLow.Framed.Surface
import Canon.FactorizationHomology.FramedManifold
import Canon.Lemmas.CobordismLow.Glue
import Canon.Lemmas.CobordismLow.Curves
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Canon.Lemmas.CobordismLow.Submanifold
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Geometry.Manifold.EmbeddedSubmanifold.Space
import Canon.Geometry.Manifold.Euclidean.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Tests for submanifold charts and framed surfaces

Examples are the plane, a parabola, the half plane and the twisted strands. A half line, a half
plane, a corner and a cross are not submanifolds of the expected dimension. In finite dimension
the sets with charts are those given by regular local equations; tangent spans agree with the
tangent planes of the manifold library. Images of smooth embeddings have charts, and fields of
tangent frames are framings by their graphs.
-/

noncomputable section

namespace CobordismLow.SurfaceSanity

open Set Filter Topology FramedSurface Models
open scoped ContDiff

/-- The plane of heights and times at the origin of `ℓ²`. -/
def plane : Set SurfaceSpace := {q | q.2.2 = 0}

/-- The carrier of the sheet of the positive point is the plane. -/
theorem positive_sheet_carrier : FramedPoints.positive.sheet.carrier = plane := by
  ext q
  simp [plane, FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton]

/-- At a point with a chart the number of independent tangent vectors is at most the dimension. -/
theorem card_le_dim {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d n : ℕ} {S : Set V}
    {p : V} {v : Fin n → V} (c : SubmanifoldChart d S) (hc : p ∈ c.source)
    (hv : IsTangentFrame S p v) : n ≤ d := by
  have h : LinearIndependent ℝ (fderiv ℝ c.coord p ∘ v) := by
    refine LinearIndependent.of_comp (fderiv ℝ c.param (c.coord p)).toLinearMap ?_
    convert hv.2.1 using 1
    exact funext fun i ↦ c.fderiv_param_coord ⟨hv.1, hc⟩ (hv.2.2 i)
  simpa using h.fintype_card_le_finrank

/-- At a minimum on `S` of a linear function, the parametrisation of a chart moves to first order
in its kernel. -/
theorem chart_apply_eq_zero_of_min {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    {S : Set V} {p : V} (c : SubmanifoldChart d S) (hp : p ∈ S ∩ c.source) (φ : V →L[ℝ] ℝ)
    (h : ∀ q ∈ S, φ p ≤ φ q) (a : Fin d → ℝ) : φ (fderiv ℝ c.param (c.coord p) a) = 0 := by
  have hx := c.coord_mem p hp.2
  have hmin : IsLocalMin (φ ∘ c.param) (c.coord p) := by
    filter_upwards [c.isOpen_domain.mem_nhds hx] with y hy
    simpa [c.param_coord p hp] using h _ (c.param_mem y hy).1
  have := IsLocalMin.fderiv_eq_zero hmin
  rw [(φ.hasFDerivAt.comp _ (c.differentiableAt_param hx).hasFDerivAt).fderiv] at this
  exact DFunLike.congr_fun this a

/-- The tangent vectors to a set in the kernel of a linear map lie in that kernel. -/
theorem apply_eq_zero_of_mem_span {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set V} {p w : V} (φ : V →L[ℝ] W) (hp : p ∈ S)
    (h : ∀ q ∈ S, φ q = 0) (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ S p)) : φ w = 0 := by
  have h' : HasFDerivWithinAt φ (0 : V →L[ℝ] W) S p :=
    (hasFDerivWithinAt_const (0 : W) p S).congr h (h p hp)
  exact eqOn_span_tangentConeAt φ.hasFDerivAt.hasFDerivWithinAt h' hw

/-! ### Charts -/

/-- A parabola has one chart, which is defined everywhere and takes `2` to `(2, 4)`. -/
theorem exists_chart_parabola : ∃ c : SubmanifoldChart 1 {p : ℝ × ℝ | p.2 = p.1 ^ 2},
    c.source = univ ∧ c.param (fun _ ↦ 2) = (2, 4) := ⟨{
  domain := univ
  source := univ
  param := fun x ↦ (x 0, x 0 ^ 2)
  coord := fun p _ ↦ p.1
  isOpen_domain := isOpen_univ
  isOpen_source := isOpen_univ
  contDiffOn_param := ((contDiff_apply ℝ ℝ (0 : Fin 1)).prodMk
    ((contDiff_apply ℝ ℝ (0 : Fin 1)).pow 2)).contDiffOn
  contDiffOn_coord := (contDiff_pi.2 fun _ ↦ contDiff_fst).contDiffOn
  param_mem := fun x _ ↦ ⟨rfl, trivial⟩
  coord_mem := fun _ _ ↦ trivial
  coord_param := fun x _ ↦ funext fun i ↦ by rw [Fin.eq_zero i]
  param_coord := fun p hp ↦ Prod.ext rfl hp.1.symm }, rfl, by norm_num⟩

/-- The end of a closed half line has no chart. -/
theorem no_chart_halfLine (c : SubmanifoldChart 1 {x : ℝ | 0 ≤ x}) : (0 : ℝ) ∉ c.source :=
  fun hc ↦ by
  have hmem : (0 : ℝ) ∈ {x : ℝ | 0 ≤ x} := le_refl (0 : ℝ)
  have h0 := chart_apply_eq_zero_of_min c ⟨hmem, hc⟩ (ContinuousLinearMap.id ℝ ℝ)
    (fun q hq ↦ hq) 1
  have h := c.fderiv_coord_param (c.coord_mem 0 hc) 1
  rw [c.param_coord 0 ⟨hmem, hc⟩, show fderiv ℝ c.param (c.coord 0) 1 = 0 from h0,
    map_zero] at h
  exact one_ne_zero h.symm

/-- The graph of the absolute value has no chart at its corner. -/
theorem no_chart_corner (c : SubmanifoldChart 1 {p : ℝ × ℝ | p.2 = |p.1|}) : 0 ∉ c.source :=
  fun hc ↦ by
  have hp : (0 : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.2 = |p.1|} ∩ c.source := ⟨by simp, hc⟩
  have h1 := chart_apply_eq_zero_of_min c hp (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (fun q (hq : q.2 = |q.1|) ↦ by simp [hq]) 1
  have h2 := chart_apply_eq_zero_of_min c hp
    (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)
    (fun q (hq : q.2 = |q.1|) ↦ by simp [hq, le_abs_self]) 1
  simp at h1 h2
  have h := c.fderiv_coord_param (c.coord_mem 0 hc) 1
  rw [c.param_coord 0 hp, show fderiv ℝ c.param (c.coord 0) 1 = 0 from
    Prod.ext (by simpa [h1] using h2) h1, map_zero] at h
  exact one_ne_zero h.symm

/-- A cross has no chart of dimension one at the crossing, where it has two independent tangent
vectors. -/
theorem no_chart_cross (c : SubmanifoldChart 1 {p : ℝ × ℝ | p.1 * p.2 = 0}) : 0 ∉ c.source :=
  fun hc ↦ by
  refine absurd (card_le_dim (n := 2) (p := 0) (v := ![(1, 0), (0, 1)]) c hc
    ⟨by simp, LinearIndependent.pair_iff.2 fun s t h ↦ by simpa using Prod.ext_iff.1 h,
      fun i ↦ Submodule.subset_span ?_⟩) (by norm_num)
  have key : ∀ v : ℝ × ℝ, segment ℝ 0 v ⊆ {p : ℝ × ℝ | p.1 * p.2 = 0} →
      v ∈ tangentConeAt ℝ {p : ℝ × ℝ | p.1 * p.2 = 0} 0 := fun v hv ↦ by
    have := mem_tangentConeAt_of_segment_subset (x := (0 : ℝ × ℝ)) (y := v) (by simpa using hv)
    simpa using this
  refine key _ ?_
  rw [segment_eq_image']
  rintro _ ⟨r, -, rfl⟩
  fin_cases i <;> simp

/-- One point of the line has no chart of dimension one: a chart gives its parameters back. -/
theorem no_chart_one_point (c : SubmanifoldChart 1 ({0} : Set ℝ)) : (0 : ℝ) ∉ c.source :=
  fun hc ↦ by
  have hp : ∀ x ∈ c.domain, x = c.coord 0 := fun x hx ↦ by
    rw [← c.coord_param x hx, (c.param_mem x hx).1]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 c.isOpen_domain _ (c.coord_mem 0 hc)
  have := congrFun (hp (c.coord 0 + fun _ ↦ ε / 2) (hball (by
    simp [dist_eq_norm, abs_of_pos hε, hε]))) 0
  simp at this
  linarith

/-- In finite dimension a set that is a submanifold by regular local equations, in the sense of
`HigherBord.IsSubmanifold`, has a chart at each of its points. -/
theorem isSubmanifold_of_localEquations {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {M : Set E} (h : HigherBord.IsSubmanifold d M) :
    ∀ x ∈ M, ∃ c : SubmanifoldChart d M, x ∈ c.source := fun x hx ↦ by
  obtain ⟨c, F, hcd, hF, hsurj, U, hUo, hxU, hMU⟩ := h x hx
  set f := fderiv ℝ F x with hf
  have hker : Module.finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] Fin c → ℝ)) = d := by
    have := LinearMap.finrank_range_add_finrank_ker (f : E →ₗ[ℝ] Fin c → ℝ)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun] at this
    omega
  obtain ⟨Q, hQ⟩ := (LinearMap.ker (f : E →ₗ[ℝ] Fin c → ℝ)).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let e₀ := LinearEquiv.ofFinrankEq (LinearMap.ker (f : E →ₗ[ℝ] Fin c → ℝ)) (Fin d → ℝ)
    (by rw [hker, Module.finrank_fin_fun])
  let P : E →L[ℝ] Fin d → ℝ := (e₀.toLinearMap.comp Q).toContinuousLinearMap
  let Φ : E → (Fin c → ℝ) × (Fin d → ℝ) := fun q ↦ (F q, P q)
  have hinj : Function.Injective (f.prod P).toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun v hv ↦ by
      obtain ⟨hv₁, hv₂⟩ := Prod.ext_iff.1 hv
      have := congrArg Subtype.val (e₀.map_eq_zero_iff.1 hv₂)
      rwa [show Q v = ⟨v, hv₁⟩ from LinearMap.congr_fun hQ ⟨v, hv₁⟩] at this
  let A : E ≃L[ℝ] (Fin c → ℝ) × (Fin d → ℝ) :=
    (LinearEquiv.ofInjectiveOfFinrankEq _ hinj (by simp [hcd])).toContinuousLinearEquiv
  have hΦ : ContDiff ℝ ∞ Φ := hF.prodMk P.contDiff
  have hA : HasFDerivAt Φ (A : E →L[ℝ] _) x := by
    have : (A : E →L[ℝ] (Fin c → ℝ) × (Fin d → ℝ)) = f.prod P := rfl
    rw [this]
    exact (hF.differentiable (by simp) x).hasFDerivAt.prodMk P.hasFDerivAt
  let Ψ := hΦ.contDiffAt.toOpenPartialHomeomorph Φ hA (by simp)
  let W := Ψ.source ∩ (U ∩
    {q | fderiv ℝ Φ q ∈ range ((↑) : (E ≃L[ℝ] (Fin c → ℝ) × (Fin d → ℝ)) → E →L[ℝ] _)})
  have hWo : IsOpen W := Ψ.open_source.inter (hUo.inter
    (ContinuousLinearEquiv.isOpen.preimage (hΦ.continuous_fderiv (by simp))))
  have hxW : x ∈ W := ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ hA (by simp), hxU,
    A, hA.fderiv.symm⟩
  let D := {a : Fin d → ℝ | ((0 : Fin c → ℝ), a) ∈ Ψ.target ∩ Ψ.symm ⁻¹' W}
  have hDo : IsOpen D :=
    (Ψ.isOpen_inter_preimage_symm hWo).preimage (continuous_const.prodMk continuous_id)
  have hsymm : ∀ a ∈ D, Φ (Ψ.symm (0, a)) = (0, a) := fun a ha ↦ Ψ.right_inv ha.1
  have hzero : ∀ q ∈ M ∩ W, Φ q = (0, P q) := fun q hq ↦ by
    have hq' : q ∈ F ⁻¹' {0} ∩ U := hMU ▸ ⟨hq.1, hq.2.2.1⟩
    exact Prod.ext hq'.1 rfl
  refine ⟨{
    domain := D
    source := W ∩ P ⁻¹' D
    param := fun a ↦ Ψ.symm (0, a)
    coord := P
    isOpen_domain := hDo
    isOpen_source := hWo.inter (hDo.preimage P.continuous)
    contDiffOn_param := fun a ha ↦ by
      obtain ⟨-, -, B, hB⟩ := ha.2
      refine ((Ψ.contDiffAt_symm ha.1 (f₀' := B) ?_ hΦ.contDiffAt).comp a
        (contDiff_const.prodMk contDiff_id).contDiffAt).contDiffWithinAt
      rw [hB]
      exact (hΦ.differentiable (by simp) _).hasFDerivAt
    contDiffOn_coord := P.contDiff.contDiffOn
    param_mem := fun a ha ↦ by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hsymm a ha)
      have hM : Ψ.symm (0, a) ∈ M ∩ U := hMU ▸ ⟨h₁, ha.2.2.1⟩
      exact ⟨hM.1, ha.2, show P (Ψ.symm (0, a)) ∈ D by rwa [show P (Ψ.symm (0, a)) = a from h₂]⟩
    coord_mem := fun _ hq ↦ hq.2
    coord_param := fun a ha ↦ (Prod.ext_iff.1 (hsymm a ha)).2
    param_coord := fun q hq ↦ by
      rw [← hzero q ⟨hq.1, hq.2.1⟩]
      exact Ψ.left_inv hq.2.1.1 }, hxW, ?_⟩
  show ((0 : Fin c → ℝ), P x) ∈ Ψ.target ∩ Ψ.symm ⁻¹' W
  rw [← hzero x ⟨hx, hxW⟩]
  refine ⟨Ψ.map_source hxW.1, ?_⟩
  rw [mem_preimage, show Φ x = Ψ x from rfl, Ψ.left_inv hxW.1]
  exact hxW

/-- The axis of the plane has no chart of dimension two. -/
theorem no_chart_two_axis (c : SubmanifoldChart 2 {x : ℝ × ℝ | x.2 = 0}) : 0 ∉ c.source :=
  fun hc ↦ by
  have hp : (0 : ℝ × ℝ) ∈ {x : ℝ × ℝ | x.2 = 0} ∩ c.source := ⟨rfl, hc⟩
  set D := fderiv ℝ c.param (c.coord 0)
  have hz : ∀ a, (D a).2 = 0 := fun a ↦ apply_eq_zero_of_mem_span
    (ContinuousLinearMap.snd ℝ ℝ ℝ) hp.1 (fun q hq ↦ hq) (c.fderiv_param_mem_span hp a)
  have hinj : ∀ a, D a = 0 → a = 0 := fun a ha ↦ by
    have := c.fderiv_coord_param (c.coord_mem 0 hc) a
    rw [c.param_coord 0 hp, show fderiv ℝ c.param (c.coord 0) a = 0 from ha, map_zero] at this
    exact this.symm
  have hcomb := hinj ((D ![0, 1]).1 • ![1, 0] - (D ![1, 0]).1 • ![0, 1]) (by
    rw [map_sub, map_smul, map_smul]
    ext <;> simp [hz, mul_comm])
  have h01 : (D ![0, 1]).1 = 0 := by simpa using congrFun hcomb 0
  have := hinj ![0, 1] (Prod.ext h01 (hz _))
  simpa using congrFun this 1

/-- The circle is a curve which no single chart covers. -/
theorem circle_submanifold_no_global_chart :
    IsSubmanifold 1 {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} ∧
      ∀ c : SubmanifoldChart 1 {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1},
        ¬ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} ⊆ c.source := by
  set S := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} with hS
  let chart : ∀ σ : ℝ, σ ^ 2 = 1 → SubmanifoldChart 1 S := fun σ hσ ↦
    { domain := univ
      source := {p | σ * p.2 ≠ 1}
      param := fun x ↦ (2 * x 0 / (x 0 ^ 2 + 1), σ * ((x 0 ^ 2 - 1) / (x 0 ^ 2 + 1)))
      coord := fun p _ ↦ p.1 / (1 - σ * p.2)
      isOpen_domain := isOpen_univ
      isOpen_source := isOpen_ne_fun (by fun_prop) continuous_const
      contDiffOn_param := by
        have h : ∀ x : Fin 1 → ℝ, x 0 ^ 2 + 1 ≠ 0 := fun x ↦ by positivity
        apply ContDiff.contDiffOn
        fun_prop (disch := exact h)
      contDiffOn_coord := contDiffOn_pi.2 fun _ ↦ contDiff_fst.contDiffOn.div
        (by fun_prop) fun p hp h ↦ hp (by linarith)
      param_mem := fun x _ ↦ by
        have h : x 0 ^ 2 + 1 ≠ 0 := by positivity
        refine ⟨?_, ?_⟩
        · show _ ^ 2 + _ ^ 2 = (1 : ℝ)
          rw [mul_pow, hσ]
          field_simp
          ring
        · show σ * (σ * _) ≠ 1
          rw [← mul_assoc, ← sq, hσ, one_mul, ne_eq, div_eq_one_iff_eq h]
          linarith
      coord_mem := fun _ _ ↦ trivial
      coord_param := fun x _ ↦ funext fun i ↦ by
        have h : x 0 ^ 2 + 1 ≠ 0 := by positivity
        rw [Fin.eq_zero i]
        show 2 * x 0 / (x 0 ^ 2 + 1) / (1 - σ * (σ * ((x 0 ^ 2 - 1) / (x 0 ^ 2 + 1)))) = x 0
        rw [← mul_assoc, ← sq, hσ, one_mul]
        field_simp
        ring
      param_coord := fun p hp ↦ by
        obtain ⟨hp1, hp2⟩ := hp
        have hne : 1 - σ * p.2 ≠ 0 := sub_ne_zero.2 (Ne.symm hp2)
        have key : (p.1 / (1 - σ * p.2)) ^ 2 + 1 = 2 / (1 - σ * p.2) := by
          field_simp
          have : p.1 ^ 2 + p.2 ^ 2 = 1 := hp1
          linear_combination this + p.2 ^ 2 * hσ
        refine Prod.ext ?_ ?_ <;> simp only [key]
        · field_simp
        · rw [eq_sub_of_add_eq key]
          field_simp
          linear_combination (2 * p.2) * hσ }
  refine ⟨fun p hp ↦ ?_, fun c hc ↦ ?_⟩
  · by_cases h : p.2 = 1
    · exact ⟨chart (-1) (by norm_num), show (-1 : ℝ) * p.2 ≠ 1 by rw [h]; norm_num⟩
    · exact ⟨chart 1 (by norm_num), show (1 : ℝ) * p.2 ≠ 1 by rwa [one_mul]⟩
  · have hdom : c.domain = c.coord '' S := by
      refine Subset.antisymm (fun x hx ↦ ⟨c.param x, (c.param_mem x hx).1, c.coord_param x hx⟩) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact c.coord_mem p (hc hp)
    have hbox : IsCompact S := by
      refine (isCompact_Icc (a := ((-1, -1) : ℝ × ℝ)) (b := (1, 1))).of_isClosed_subset
        (isClosed_eq (by fun_prop) continuous_const) fun p (hp : p.1 ^ 2 + p.2 ^ 2 = 1) ↦ ?_
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    have hK : IsCompact c.domain :=
      hdom ▸ hbox.image_of_continuousOn (c.contDiffOn_coord.continuousOn.mono hc)
    have hne : c.domain.Nonempty :=
      ⟨c.coord (1, 0), c.coord_mem _ (hc (by simp [hS]))⟩
    have huniv : c.domain = univ := IsClopen.eq_univ ⟨hK.isClosed, c.isOpen_domain⟩ hne
    exact noncompact_univ (Fin 1 → ℝ) (huniv ▸ hK)

/-- The graph of `x ↦ x * |x|` has no chart at the origin: a chart is smooth, not only
continuously differentiable. -/
theorem no_chart_second_kink (c : SubmanifoldChart 1 {p : ℝ × ℝ | p.2 = p.1 * |p.1|}) :
    0 ∉ c.source := fun hc ↦ by
  have hp : (0 : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.2 = p.1 * |p.1|} ∩ c.source := ⟨by simp, hc⟩
  set l : ℝ → Fin 1 → ℝ := fun t ↦ c.coord 0 + t • 1 with hl
  have hl0 : l 0 = c.coord 0 := by simp [hl]
  have hlc : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hld : HasDerivAt l 1 0 := by
    simpa [hl] using ((hasDerivAt_id (0 : ℝ)).smul_const (1 : Fin 1 → ℝ)).const_add (c.coord 0)
  obtain ⟨U, hU, hUo, h0⟩ := mem_nhds_iff.1
    ((hlc.continuous.tendsto 0).eventually
      (c.isOpen_domain.mem_nhds (hl0 ▸ c.coord_mem 0 hc)))
  set f : ℝ → ℝ := fun t ↦ (c.param (l t)).1
  set g : ℝ → ℝ := fun t ↦ (c.param (l t)).2
  have hcd : ContDiffOn ℝ ∞ (c.param ∘ l) U := c.contDiffOn_param.comp hlc.contDiffOn hU
  have hf : ContDiffOn ℝ ∞ f U := hcd.fst
  have hg : ContDiffOn ℝ ∞ g U := hcd.snd
  have hgf : ∀ t ∈ U, g t = f t * |f t| := fun t ht ↦ (c.param_mem (l t) (hU ht)).1
  have hv : HasDerivAt (c.param ∘ l) (fderiv ℝ c.param (c.coord 0) 1) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0
      (c.differentiableAt_param (c.coord_mem 0 hc)).hasFDerivAt hld hl0.symm
  set v := fderiv ℝ c.param (c.coord 0) 1 with hvdef
  have hf0 : f 0 = 0 := by simp [f, hl0, c.param_coord 0 hp]
  have hfv : HasDerivAt f v.1 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hv)
  -- the second component starts flat
  have hgv : v.2 = 0 := by
    have h : HasDerivAt g v.2 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
    refine h.unique (HasDerivAt.congr_of_eventuallyEq ?_
      (eventually_of_mem (hUo.mem_nhds h0) hgf))
    refine hasDerivAt_iff_tendsto_slope.2 ?_
    have h1 : Tendsto (fun t ↦ slope f 0 t * |f t|) (𝓝[≠] 0) (𝓝 (v.1 * |f 0|)) :=
      (hasDerivAt_iff_tendsto_slope.1 hfv).mul
        (hfv.continuousAt.abs.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hf0, abs_zero, mul_zero] at h1
    exact h1.congr fun t ↦ by simp [slope_def_field, hf0, div_mul_eq_mul_div]
  have hv1 : v.1 ≠ 0 := fun h ↦ by
    have := c.fderiv_coord_param (c.coord_mem 0 hc) 1
    rw [c.param_coord 0 hp, ← hvdef, show v = 0 from Prod.ext h hgv, map_zero] at this
    exact one_ne_zero this.symm
  -- off the origin the derivative of the second component is `2 |f| f'`, so `|f|` is differentiable
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ≠ 0 := hfv.eventually_ne hv1
  have hd : ∀ᶠ t in 𝓝[≠] 0, deriv g t = 2 * |f t| * deriv f t := by
    filter_upwards [hne, nhdsWithin_le_nhds (hUo.mem_nhds h0)] with t hft htU
    have hft' := ((hf.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds htU)).hasDerivAt
    have h := hft'.mul ((hasDerivAt_abs hft).comp t hft')
    rw [Filter.EventuallyEq.deriv_eq (f := fun t ↦ f t * |f t|)
      (eventually_of_mem (hUo.mem_nhds htU) hgf)]
    exact h.deriv.trans <| by
      rcases hft.lt_or_gt with h | h <;> simp [abs_of_neg, abs_of_pos, h] <;> ring
  have hdf := (contDiffOn_infty_iff_deriv_of_isOpen hUo).1 hf
  have hdg := (contDiffOn_infty_iff_deriv_of_isOpen hUo).1 hg
  have hfd : DifferentiableAt ℝ (deriv f) 0 :=
    (hdf.2.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds h0)
  have hgd : DifferentiableAt ℝ (deriv g) 0 :=
    (hdg.2.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds h0)
  have hdg0 : deriv g 0 = 0 := by
    have h : HasDerivAt g v.2 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
    rw [h.deriv, hgv]
  have hne' : deriv f 0 ≠ 0 := hfv.deriv ▸ hv1
  have habs : (fun t ↦ |f t|) =ᶠ[𝓝 0] fun t ↦ deriv g t / (2 * deriv f t) := by
    filter_upwards [hfd.continuousAt.eventually_ne hne', eventually_nhdsWithin_iff.1 hd]
      with t ht h
    by_cases h0' : t = 0
    · simp [h0', hf0, hdg0]
    · rw [h h0']
      field_simp
  have hD : HasDerivAt (fun t ↦ |f t|) (deriv (fun t ↦ |f t|) 0) 0 :=
    ((hgd.div (hfd.const_mul 2) (mul_ne_zero two_ne_zero hne')).congr_of_eventuallyEq
      habs).hasDerivAt
  have hmin : IsLocalMin (fun t ↦ |f t|) 0 := .of_forall fun t ↦ by simp [hf0]
  rw [IsLocalMin.deriv_eq_zero hmin] at hD
  refine hv1 (hfv.unique ?_)
  have ho := hasDerivAt_iff_isLittleO_nhds_zero.1 hD
  refine hasDerivAt_iff_isLittleO_nhds_zero.2 ?_
  simp only [zero_add, hf0, abs_zero, sub_zero, smul_zero] at ho ⊢
  exact (Asymptotics.isLittleO_abs_left.1 ho)

/-! ### Dimension and tangent frames -/

/-- The plane is a two-dimensional submanifold. -/
theorem isSubmanifold_plane : IsSubmanifold 2 plane :=
  positive_sheet_carrier ▸ FramedPoints.positive.sheet.isSubmanifold

/-- The height and the time directions form a tangent frame of the plane at each point. -/
theorem isTangentFrame_plane (q : SurfaceSpace) (hq : q ∈ plane) :
    IsTangentFrame plane q ![((1 : ℝ), ((0 : ℝ), (0 : Ambient))), (0, (1, 0))] := by
  have h := FramedPoints.positive.sheet.isTangentFrame q (positive_sheet_carrier ▸ hq)
  rw [positive_sheet_carrier] at h
  convert h using 1
  funext i
  fin_cases i <;>
    simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton,
      show q.2.2 = 0 from hq]

/-- The plane has no chart of dimension one. -/
theorem no_chart_one_plane (c : SubmanifoldChart 1 plane) : 0 ∉ c.source := fun hc ↦
  absurd (card_le_dim c hc (isTangentFrame_plane 0 rfl)) (by norm_num)

/-- A vector across the plane is not tangent to it. -/
theorem not_isTangentFrame_normal :
    ¬ IsTangentFrame plane 0 ![((1 : ℝ), ((0 : ℝ), (0 : Ambient))), (0, (0, axis 0))] := by
  rintro ⟨hp, -, h⟩
  have := apply_eq_zero_of_mem_span
    ((ContinuousLinearMap.snd ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))) hp
    (fun q hq ↦ hq) (h 1)
  simpa using congrArg (axisCoord 0) (show axis 0 = 0 from this)

/-- The vertical direction is not tangent to the horizontal axis of the plane. -/
theorem not_isTangentFrame_vertical :
    ¬ IsTangentFrame {x : ℝ × ℝ | x.2 = 0} 0 ![((0 : ℝ), (1 : ℝ))] := by
  rintro ⟨hp, -, h⟩
  exact one_ne_zero (apply_eq_zero_of_mem_span (ContinuousLinearMap.snd ℝ ℝ ℝ) hp
    (fun q hq ↦ hq) (h 0) : (1 : ℝ) = 0)

/-- A repeated vector is no framing. -/
theorem not_isTangentFrame_degenerate :
    ¬ IsTangentFrame plane 0 ![((1 : ℝ), ((0 : ℝ), (0 : Ambient))), (1, (0, 0))] := by
  rintro ⟨-, h, -⟩
  exact absurd (h.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- A frame is attached to a point of the set. -/
theorem not_isTangentFrame_off (v : Fin 2 → SurfaceSpace) :
    ¬ IsTangentFrame plane (0, (0, axis 0)) v := fun h ↦ by
  simpa using congrArg (axisCoord 0) (show axis 0 = 0 from h.1)

/-! ### Framed surfaces -/

/-- The framing spans all tangent vectors. -/
theorem frame_spans (S : FramedSurface) {p : SurfaceSpace} (hp : p ∈ S.carrier) {w : SurfaceSpace}
    (hw : w ∈ tangentConeAt ℝ S.carrier p) :
    ∃ a b : ℝ, a • S.frame p 0 + b • S.frame p 1 = w := by
  obtain ⟨a, ha⟩ :=
    (S.isTangentFrame p hp).exists_sum_smul_eq S.isSubmanifold (Submodule.subset_span hw)
  exact ⟨a 0, a 1, by simpa [Fin.sum_univ_two] using ha⟩

/-- The two vectors of a framing are different at every point of the surface. -/
theorem frame_ne (S : FramedSurface) {p : SurfaceSpace} (hp : p ∈ S.carrier) :
    S.frame p 0 ≠ S.frame p 1 := fun he ↦
  absurd ((S.isTangentFrame p hp).2.1.injective he) (by decide)

/-- The framing of a plane lies in the directions of the plane. -/
theorem frame_tangent_plane (S : FramedSurface) (hS : S.carrier = plane) {p : SurfaceSpace}
    (hp : p ∈ S.carrier) (i : Fin 2) : (S.frame p i).2.2 = 0 :=
  apply_eq_zero_of_mem_span
    ((ContinuousLinearMap.snd ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))) hp
    (fun q hq ↦ by rw [hS] at hq; exact hq) ((S.isTangentFrame p hp).2.2 i)

/-- The plane carries framings of both orientations, those of the two standard points. -/
theorem exists_plane_framings : ∃ S T : FramedSurface, S.carrier = plane ∧ T.carrier = plane ∧
    S.frame 0 = ![(1, (0, 0)), (0, (1, 0))] ∧ T.frame 0 = ![(1, (0, 0)), (0, (-1, 0))] := by
  refine ⟨FramedPoints.positive.sheet, FramedPoints.negative.sheet, positive_sheet_carrier,
    ?_, ?_, ?_⟩
  · ext q
    simp [plane, FramedPoints.sheet, FramedPoints.negative, FramedPoints.singleton]
  all_goals
    funext i
    fin_cases i <;>
      simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.negative,
        FramedPoints.singleton]

/-- A framed surface is determined by its points and the framing at them. -/
theorem eq_of_eqOn (S T : FramedSurface) (hc : S.carrier = T.carrier)
    (h : EqOn S.frame T.frame S.carrier) : S = T :=
  ext_of_eqOn hc h

/-- A line is not the carrier of a framed surface. -/
theorem carrier_ne_line (S : FramedSurface) : S.carrier ≠ {q : SurfaceSpace | q.2 = 0} := by
  intro h
  have hS := S.isTangentFrame 0 (h ▸ (rfl : (0 : SurfaceSpace).2 = 0))
  have hz : ∀ i, (S.frame 0 i).2 = 0 := fun i ↦
    apply_eq_zero_of_mem_span (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient)) hS.1
      (fun q hq ↦ by rw [h] at hq; exact hq) (hS.2.2 i)
  have h' := Fintype.linearIndependent_iff.1 hS.2.1
    ![(S.frame 0 1).1, -(S.frame 0 0).1] (by
      ext <;> simp [Fin.sum_univ_two, hz]; ring)
  refine hS.2.1.ne_zero 1 (Prod.ext ?_ (hz 1))
  simpa using h' 0

/-- A single point carries no framed surface. -/
theorem carrier_ne_singleton (S : FramedSurface) (p : SurfaceSpace) : S.carrier ≠ {p} := by
  intro h
  obtain ⟨hp, hind, hsp⟩ := S.isTangentFrame p (h ▸ rfl)
  exact hind.ne_zero 0 (by
    by_contra hne
    have hd : HasFDerivWithinAt (id : SurfaceSpace → SurfaceSpace)
        (0 : SurfaceSpace →L[ℝ] SurfaceSpace) S.carrier p := by
      rw [h]; exact hasFDerivWithinAt_singleton id p
    exact hne (eqOn_span_tangentConeAt (hasFDerivAt_id p).hasFDerivWithinAt hd (hsp 0)))

/-- Framings need be neither orthogonal nor of area one. -/
theorem exists_skew_plane : ∃ S : FramedSurface, S.carrier = plane ∧
    S.frame 0 = ![(2, (0, 0)), (1, (1, 0))] := by
  refine ⟨(FramedPoints.singleton 0 ![(2, 0), (1, 1)] <| LinearIndependent.pair_iff.2 fun s t h ↦ by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp at h1 h2
      constructor <;> linarith).sheet, ?_, ?_⟩
  · ext q
    simp [plane, FramedPoints.sheet, FramedPoints.singleton]
  · funext i
    fin_cases i <;> simp [FramedPoints.sheet, FramedPoints.singleton]

/-- A closed half plane is not the carrier of a framed surface. -/
theorem carrier_ne_halfPlane (S : FramedSurface) :
    S.carrier ≠ {q : SurfaceSpace | q.2.2 = 0 ∧ 0 ≤ q.1} := by
  intro h
  obtain ⟨c, hc⟩ := S.isSubmanifold 0 (h ▸ (⟨rfl, le_refl (0 : ℝ)⟩ :
    (0 : SurfaceSpace).2.2 = 0 ∧ (0 : ℝ) ≤ (0 : SurfaceSpace).1))
  have hp : (0 : SurfaceSpace) ∈ S.carrier ∩ c.source :=
    ⟨h ▸ (⟨rfl, le_refl (0 : ℝ)⟩ : (0 : SurfaceSpace).2.2 = 0 ∧ _), hc⟩
  set D := fderiv ℝ c.param (c.coord 0)
  have hfst : ∀ a, (D a).1 = 0 := fun a ↦
    chart_apply_eq_zero_of_min c hp (ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient))
      (fun q hq ↦ by rw [h] at hq; exact hq.2) a
  have hsnd : ∀ a, (D a).2.2 = 0 := fun a ↦
    apply_eq_zero_of_mem_span
      ((ContinuousLinearMap.snd ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient)))
      hp.1 (fun q hq ↦ by rw [h] at hq; exact hq.1) (c.fderiv_param_mem_span hp a)
  have hinj : ∀ a, D a = 0 → a = 0 := fun a ha ↦ by
    have := c.fderiv_coord_param (c.coord_mem 0 hc) a
    rw [c.param_coord 0 hp, show fderiv ℝ c.param (c.coord 0) a = 0 from ha, map_zero] at this
    exact this.symm
  have hD : ∀ a, D a = (0, ((D a).2.1, 0)) := fun a ↦ Prod.ext (hfst a) (Prod.ext rfl (hsnd a))
  have hcomb := hinj ((D ![0, 1]).2.1 • ![1, 0] - (D ![1, 0]).2.1 • ![0, 1]) (by
    rw [map_sub, map_smul, map_smul, hD ![0, 1], hD ![1, 0]]
    ext <;> simp [mul_comm])
  have h01 : (D ![0, 1]).2.1 = 0 := by simpa using congrFun hcomb 0
  have := hinj ![0, 1] (by rw [hD ![0, 1], h01]; rfl)
  simpa using congrFun this 1

/-- The framing varies continuously: it cannot jump from one orientation to the other. -/
theorem frame_continuous (S : FramedSurface) (hS : S.carrier = plane) :
    ¬ ∀ t : ℝ, (S.frame (0, (t, 0)) 1).2.1 = if t < 0 then 1 else -1 := by
  intro h
  have hc : Continuous fun t : ℝ ↦ (S.frame (0, (t, 0)) 1).2.1 :=
    continuous_fst.comp <| continuous_snd.comp <| (continuous_apply 1).comp <|
      S.continuousOn_frame.comp_continuous
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        fun t ↦ hS ▸ (rfl : ((0, (t, 0)) : SurfaceSpace).2.2 = 0)
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc (c := (0 : ℝ))
    ⟨1, by norm_num [h]⟩ ⟨-1, by norm_num [h]⟩
  simp only [h] at ht
  split_ifs at ht <;> norm_num at ht

/-- The framing is smooth, not merely continuous: it has no kink. -/
theorem frame_no_kink (S : FramedSurface) (hS : S.carrier = plane) :
    ¬ ∀ t : ℝ, (S.frame (0, (t, 0)) 1).2.1 = 1 + |t| := fun h ↦ by
  have hd : ContDiff ℝ ∞ fun t : ℝ ↦ (S.frame (0, (t, 0)) 1).2.1 :=
    contDiff_fst.comp <| contDiff_snd.comp <| (contDiff_apply ℝ SurfaceSpace (1 : Fin 2)).comp <|
      S.contDiffOn_frame.comp_contDiff
        (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
        fun t ↦ hS ▸ (rfl : ((0, (t, 0)) : SurfaceSpace).2.2 = 0)
  rw [funext h] at hd
  exact not_differentiableAt_abs_zero <| by
    simpa using ((hd.differentiable (by simp)) 0).sub_const 1

/-- The framing is differentiable more than once: its second derivative does not jump. -/
theorem frame_no_second_kink (S : FramedSurface) (hS : S.carrier = plane) :
    ¬ ∀ t : ℝ, (S.frame (0, (t, 0)) 1).2.1 = 1 + t * (t + |t|) := fun h ↦ by
  have hd : ContDiff ℝ ∞ fun t : ℝ ↦ (S.frame (0, (t, 0)) 1).2.1 :=
    contDiff_fst.comp <| contDiff_snd.comp <| (contDiff_apply ℝ SurfaceSpace (1 : Fin 2)).comp <|
      S.contDiffOn_frame.comp_contDiff
        (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
        fun t ↦ hS ▸ (rfl : ((0, (t, 0)) : SurfaceSpace).2.2 = 0)
  rw [funext h] at hd
  have hc : Continuous (deriv (deriv fun t : ℝ ↦ 1 + t * (t + |t|))) :=
    (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hd).2).2.continuous
  have hpos : EqOn (deriv (deriv fun t : ℝ ↦ 1 + t * (t + |t|))) (fun _ ↦ 4) (Ioi 0) :=
    fun t ht ↦ by
    have he : (fun t : ℝ ↦ 1 + t * (t + |t|)) =ᶠ[𝓝 t] fun s ↦ 1 + 2 * s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
      ring
    have h' : deriv (fun s : ℝ ↦ 1 + 2 * s ^ 2) = fun s ↦ 4 * s :=
      funext fun s ↦ by simp; ring
    rw [he.deriv.deriv_eq, h']
    simp
  have hneg : EqOn (deriv (deriv fun t : ℝ ↦ 1 + t * (t + |t|))) (fun _ ↦ 0) (Iio 0) :=
    fun t ht ↦ by
    have he : (fun t : ℝ ↦ 1 + t * (t + |t|)) =ᶠ[𝓝 t] fun _ ↦ 1 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [abs_of_neg hs]
      ring
    rw [he.deriv.deriv_eq]
    simp
  have h4 := hpos.closure hc continuous_const (show (0 : ℝ) ∈ closure (Ioi 0) by simp)
  have h0 := hneg.closure hc continuous_const (show (0 : ℝ) ∈ closure (Iio 0) by simp)
  exact four_ne_zero (h4.symm.trans h0 : (4 : ℝ) = 0)

/-- The open half plane is a framed surface: nothing is asked at a missing edge. -/
theorem exists_openHalfPlane : ∃ S : FramedSurface, S.carrier = {q | q.2.2 = 0 ∧ 0 < q.1} :=
  ⟨FramedPoints.positive.sheet.restrict (isOpen_aboveHeight 0), by
    ext q
    rw [mem_restrict, positive_sheet_carrier]
    rfl⟩

/-! ### Agreement, translation, invariance in height -/

/-- Half a turn reverses both vectors. -/
theorem rotatedBasis_half :
    rotatedBasis (twistAngle 1 (1 / 2)) = ![(-1, 0), (0, -1)] := by
  have h : Real.smoothTransition (1 / 2) = 1 / 2 := by
    have hg : expNegInvGlue (1 / 2) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
    rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    ring
  have : twistAngle 1 (1 / 2) = Real.pi := by
    rw [twistAngle, show 3 * (1 / 2 : ℝ) - 1 = 1 / 2 by norm_num, h]
    push_cast
    ring
  rw [this, rotatedBasis]
  simp

/-- Surfaces with equal points and equal framing before time `1/3` agree there. -/
theorem agreeOn_twist : AgreeOn (beforeTime (1 / 3)) (twistSurface 1) (twistSurface 0) :=
  fun q hq ↦ by
    simp only [beforeTime, mem_ofPred_eq] at hq
    refine ⟨by simp [mem_twistSurface], ?_⟩
    by_cases h0 : q.2.2 = 0
    · funext i
      rw [twistSurface_frame h0, twistSurface_frame h0, twistAngle, twistAngle,
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp
    · rw [(twistSurface 1).frame_eq_zero _ (mt mem_twistSurface.1 h0),
        (twistSurface 0).frame_eq_zero _ (mt mem_twistSurface.1 h0)]

/-- Equal points are not enough to agree: a half turn differs from the constant framing. -/
theorem not_agreeOn_twist : ¬ AgreeOn (beforeTime 1) (twistSurface 1) (twistSurface 0) := fun h ↦ by
  have := congrFun (h (0, (1 / 2, 0)) (by norm_num [beforeTime])).2 0
  rw [twistSurface_frame rfl, twistSurface_frame rfl, rotatedBasis_half] at this
  norm_num [rotatedBasis, twistAngle] at this

/-- Equal framings at common points are not enough to agree: the surface must have the same
points. -/
theorem not_agreeOn_missing : ¬ AgreeOn (belowHeight 0)
    (FramedPoints.positive.sheet.restrict (isOpen_aboveHeight 0))
    FramedPoints.positive.sheet := fun h ↦ by
  have := (h (-1, (0, 0)) (by norm_num [belowHeight])).1
  rw [mem_restrict, positive_sheet_carrier] at this
  norm_num [plane, aboveHeight] at this

/-- Translation by `(0, 1)` puts at time `3/2` the framing from time `1/2`. -/
theorem translate_twist :
    ((twistSurface 1).translate 0 1).frame (0, (3 / 2, 0)) 0 = (-1, (0, 0)) := by
  rw [frame_translate]
  show (twistSurface 1).frame (0 - 0, (3 / 2 - 1, 0)) 0 = _
  rw [sub_zero, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, twistSurface_frame rfl, rotatedBasis_half]
  simp

/-- Translation by `(1, 0)` moves a half plane up. -/
theorem translate_halfPlane (q : SurfaceSpace) :
    q ∈ ((FramedPoints.positive.sheet.restrict (isOpen_aboveHeight 0)).translate 1 0).carrier ↔
      q.2.2 = 0 ∧ 1 < q.1 := by
  simp [mem_translate, mem_restrict, positive_sheet_carrier, plane, aboveHeight]

/-- The twisted strands are invariant in height. -/
theorem isHeightInvariant_twist (n : ℤ) : (twistSurface n).IsHeightInvariant :=
  (twist n).isHeightInvariant

/-- A half plane is not invariant in height. -/
theorem not_isHeightInvariant_halfPlane :
    ¬ (FramedPoints.positive.sheet.restrict (isOpen_aboveHeight 0)).IsHeightInvariant := fun h ↦ by
  have := h.mem_iff 1 (-1, (0, 0))
  simp [mem_restrict, positive_sheet_carrier, plane, aboveHeight] at this
  norm_num at this

section Links

open scoped Manifold
open Manifold (tangentPlane IsSmoothEmbedding)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} {S : Set V} {p : V}

/-- The tangent span of a submanifold at one of its points is the span of the velocities of the
smooth curves in it, `Manifold.tangentPlane`. -/
theorem tangentPlane_eq_span_tangentConeAt (hS : IsSubmanifold d S) (hp : p ∈ S) :
    tangentPlane 𝓘(ℝ, V) S p = Submodule.span ℝ (tangentConeAt ℝ S p) := by
  obtain ⟨c, hc⟩ := hS p hp
  refine le_antisymm (Submodule.span_le.2 ?_) fun w hw ↦ ?_
  · rintro v ⟨γ, hγ, h0, hγS, rfl⟩
    have hd : HasFDerivAt γ (fderiv ℝ γ 0) 0 :=
      ((contMDiff_iff_contDiff.1 hγ).differentiable (by simp) 0).hasFDerivAt
    have := mapsTo_span_tangentConeAt (v := (1 : ℝ)) (t := S) (hd.hasFDerivWithinAt (s := univ))
      (fun t _ ↦ hγS t) (Submodule.subset_span (by simp))
    rw [h0] at this
    rw [mfderiv_eq_fderiv]
    exact this
  · set a := fderiv ℝ c.coord p w
    have hx := c.coord_mem p hc
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 c.isOpen_domain _ hx
    set δ : ℝ := ε / (4 * (‖a‖ + 1))
    have hδ : 0 < δ := by positivity
    set l : ℝ → Fin d → ℝ := fun t ↦ c.coord p + (δ * Real.arctan t) • a with hl
    have hlm : ∀ t, l t ∈ c.domain := fun t ↦ hball (by
      have h1 : |Real.arctan t| < 2 := abs_lt.2
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_le_four],
          by linarith [Real.arctan_lt_pi_div_two t, Real.pi_le_four]⟩
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [hl, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
      calc δ * |Real.arctan t| * ‖a‖ ≤ δ * 2 * (‖a‖ + 1) := by gcongr; linarith
        _ = ε / 2 := by simp only [δ]; field_simp; ring
        _ < ε := by linarith)
    have hls : ContDiff ℝ ∞ l :=
      contDiff_const.add ((contDiff_const.mul Real.contDiff_arctan).smul contDiff_const)
    have hl0 : l 0 = c.coord p := by simp [hl]
    have hγ : ContDiff ℝ ∞ (c.param ∘ l) := c.contDiffOn_param.comp_contDiff hls hlm
    have hld : HasDerivAt l (δ • a) 0 := by
      simpa [hl] using
        (((Real.hasDerivAt_arctan 0).const_mul δ).smul_const a).const_add (c.coord p)
    have hγd : HasDerivAt (c.param ∘ l) (fderiv ℝ c.param (c.coord p) (δ • a)) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 (c.differentiableAt_param hx).hasFDerivAt hld hl0.symm
    have hmem : fderiv ℝ c.param (c.coord p) (δ • a) ∈ tangentPlane 𝓘(ℝ, V) S p :=
      Submodule.subset_span ⟨c.param ∘ l, contMDiff_iff_contDiff.2 hγ,
        by simp [hl0, c.param_coord p ⟨hp, hc⟩], fun t ↦ (c.param_mem _ (hlm t)).1,
        by rw [mfderiv_eq_fderiv]; exact hγd.hasFDerivAt.fderiv ▸ one_smul ℝ _⟩
    rw [map_smul] at hmem
    have h := (Submodule.smul_mem_iff (tangentPlane 𝓘(ℝ, V) S p) hδ.ne').1 hmem
    rw [c.fderiv_param_coord ⟨hp, hc⟩ hw] at h
    exact h

/-- A tangent frame of a submanifold consists of independent vectors of its tangent plane. -/
theorem isTangentFrame_iff_mem_tangentPlane (hS : IsSubmanifold d S) {n : ℕ} (v : Fin n → V) :
    IsTangentFrame S p v ↔
      p ∈ S ∧ LinearIndependent ℝ v ∧ ∀ i, v i ∈ tangentPlane 𝓘(ℝ, V) S p := by
  refine and_congr_right fun hp ↦ ?_
  rw [tangentPlane_eq_span_tangentConeAt hS hp]
  rfl

/-- At each point of a framed surface the tangent plane of the manifold library is the span of
the frame. -/
theorem tangentPlane_eq_span_frame (T : FramedSurface) {q : SurfaceSpace} (hq : q ∈ T.carrier) :
    tangentPlane 𝓘(ℝ, SurfaceSpace) T.carrier q = Submodule.span ℝ (range (T.frame q)) := by
  rw [tangentPlane_eq_span_tangentConeAt T.isSubmanifold hq]
  refine le_antisymm (Submodule.span_le.2 fun w hw ↦ ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨a, b, rfl⟩ := frame_spans T hq hw
    exact add_mem (Submodule.smul_mem _ a (Submodule.subset_span (mem_range_self 0)))
      (Submodule.smul_mem _ b (Submodule.subset_span (mem_range_self 1)))
  · rintro _ ⟨i, rfl⟩
    exact (T.isTangentFrame q hq).2.2 i

/-- The image of a smooth embedding of a manifold in Mathlib's sense is a submanifold, so that
every member of `Manifold.embeddedSubmanifolds` is one. -/
theorem isSubmanifold_range {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] {f : N → V}
    (hf : IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, V) ∞ f) :
    ∀ q ∈ range f, ∃ c : SubmanifoldChart d (range f), q ∈ c.source := by
  rintro _ ⟨m, rfl⟩
  have h := hf.isImmersion.isImmersionAt m
  set φ := h.domChart
  set ψ := h.codChart
  obtain ⟨U, hUo, hU⟩ := hf.isEmbedding.isInducing.isOpen_iff.1 φ.open_source
  let e := EuclideanSpace.equiv (Fin d) ℝ
  set D : Set (Fin d → ℝ) := e.symm ⁻¹' φ.target with hD
  let π : V → Fin d → ℝ := fun q ↦ e (h.equiv.symm (ψ q)).1
  have hDo : IsOpen D := φ.open_target.preimage e.symm.continuous
  have hπ : ContDiffOn ℝ ∞ π ψ.source := (e.contDiff.comp (contDiff_fst.comp
    h.equiv.symm.contDiff)).comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas))
  have hw : ∀ y ∈ φ.source, π (f y) = e (φ y) := fun y hy ↦ by
    have := h.writtenInCharts
      (show φ y ∈ (h.domChart.extend (𝓡 d)).target by simpa [φ] using φ.map_source hy)
    simp [φ.left_inv hy, φ] at this
    simp [π, ψ, φ, this]
  refine ⟨{
    domain := D
    source := U ∩ (ψ.source ∩ π ⁻¹' D)
    param := fun a ↦ f (φ.symm (e.symm a))
    coord := π
    isOpen_domain := hDo
    isOpen_source := hUo.inter (hπ.continuousOn.isOpen_inter_preimage ψ.open_source hDo)
    contDiffOn_param := contMDiffOn_iff_contDiffOn.1
      (hf.isImmersion.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
          e.symm.contDiff.contMDiff.contMDiffOn fun _ ha ↦ ha))
    contDiffOn_coord := hπ.mono (inter_subset_right.trans inter_subset_left)
    param_mem := fun a ha ↦ by
      have hs := φ.map_target ha
      refine ⟨mem_range_self _, show φ.symm (e.symm a) ∈ f ⁻¹' U by rwa [hU],
        h.source_subset_preimage_source hs, ?_⟩
      rw [mem_preimage, hw _ hs, φ.right_inv ha, e.apply_symm_apply]
      exact ha
    coord_mem := fun _ hq ↦ hq.2.2
    coord_param := fun a ha ↦ by rw [hw _ (φ.map_target ha), φ.right_inv ha, e.apply_symm_apply]
    param_coord := by
      rintro _ ⟨⟨y, rfl⟩, hy⟩
      have hys : y ∈ φ.source := hU ▸ hy.1
      rw [hw y hys, e.symm_apply_apply, φ.left_inv hys] }, ?_⟩
  refine ⟨show m ∈ f ⁻¹' U by rw [hU]; exact h.mem_domChart_source, h.mem_codChart_source, ?_⟩
  rw [mem_preimage, hw m h.mem_domChart_source, hD, mem_preimage, e.symm_apply_apply]
  exact φ.map_source h.mem_domChart_source

/-- A submanifold of a coordinate space is a smooth manifold by local parametrizations,
`CoordinateSpace.IsSmoothManifold`. -/
theorem isSmoothManifold_coordinateSpace {N : ℕ} {A : Set (Fin N → ℝ)} (hA : IsSubmanifold d A) :
    CoordinateSpace.IsSmoothManifold A d := fun x hx ↦ by
  classical
  obtain ⟨c, hc⟩ := hA x hx
  let g : (Fin d → ℝ) → A := fun a ↦
    if h : a ∈ c.domain then ⟨c.param a, (c.param_mem a h).1⟩ else ⟨x, hx⟩
  have hg : ∀ a ∈ c.domain, (g a : Fin N → ℝ) = c.param a := fun a ha ↦ by simp [g, ha]
  refine ⟨{
    toFun := g
    invFun := fun q ↦ c.coord q
    source := c.domain
    target := Subtype.val ⁻¹' c.source
    map_source' := fun a ha ↦ by rw [mem_preimage, hg a ha]; exact (c.param_mem a ha).2
    map_target' := fun q hq ↦ c.coord_mem _ hq
    left_inv' := fun a ha ↦ by rw [hg a ha]; exact c.coord_param a ha
    right_inv' := fun q hq ↦ Subtype.ext
      ((hg _ (c.coord_mem _ hq)).trans (c.param_coord _ ⟨q.2, hq⟩))
    open_source := c.isOpen_domain
    open_target := c.isOpen_source.preimage continuous_subtype_val
    continuousOn_toFun := (Topology.IsInducing.subtypeVal.continuousOn_iff).2
      (c.contDiffOn_param.continuousOn.congr hg)
    continuousOn_invFun :=
      c.contDiffOn_coord.continuousOn.comp continuous_subtype_val.continuousOn fun _ hq ↦ hq
    smoothOn := fun i ↦ ((contDiff_apply ℝ ℝ i).comp_contDiffOn c.contDiffOn_param).congr
      fun a ha ↦ congrFun (hg a ha) i
    linearIndependent := fun a ha ↦ ?_ }, hc⟩
  have h : LinearIndependent ℝ fun i : Fin d ↦ fderiv ℝ c.param a (Pi.single i 1) := by
    refine LinearIndependent.of_comp (fderiv ℝ c.coord (c.param a)).toLinearMap ?_
    have he : ⇑(fderiv ℝ c.coord (c.param a)).toLinearMap ∘
        (fun i : Fin d ↦ fderiv ℝ c.param a (Pi.single i 1)) = ⇑(Pi.basisFun ℝ (Fin d)) := by
      funext i
      simp [c.fderiv_coord_param ha]
    rw [he]
    exact (Pi.basisFun ℝ (Fin d)).linearIndependent
  convert h using 2 with i
  funext k
  have he : (fun w ↦ (g w : Fin N → ℝ) k) =ᶠ[𝓝 a] fun w ↦ c.param w k :=
    eventually_of_mem (c.isOpen_domain.mem_nhds ha) fun w hw ↦ congrFun (hg w hw) k
  rw [CoordinateSpace.partialDeriv, he.fderiv_eq]
  exact congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1))
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).hasFDerivAt.comp a
      (c.differentiableAt_param ha).hasFDerivAt).fderiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E}

/-- In finite dimension a point with a chart has a local equation with values in `ℝ^k`, where
`k + d` is the dimension of the space. -/
theorem exists_isLocalEquation (c : SubmanifoldChart d M) {x : E} (hx : x ∈ M)
    (hc : x ∈ c.source) : ∃ (k : ℕ) (F : E → Fin k → ℝ),
      k + d = Module.finrank ℝ E ∧ HigherBord.IsLocalEquation M x F := by
  have hxd := c.coord_mem x hc
  set B := fderiv ℝ c.coord x with hB
  set A := fderiv ℝ c.param (c.coord x)
  have hBA : ∀ a, B (A a) = a := fun a ↦ by
    simpa [c.param_coord x ⟨hx, hc⟩] using c.fderiv_coord_param hxd a
  set K := LinearMap.ker (B : E →ₗ[ℝ] Fin d → ℝ) with hK
  have hsum : Module.finrank ℝ K + d = Module.finrank ℝ E := by
    have := LinearMap.finrank_range_add_finrank_ker (B : E →ₗ[ℝ] Fin d → ℝ)
    rw [LinearMap.range_eq_top.2 (fun a ↦ ⟨A a, hBA a⟩), finrank_top, Module.finrank_fin_fun,
      add_comm] at this
    exact this
  obtain ⟨Q, hQ⟩ := K.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  let e := LinearEquiv.ofFinrankEq K (Fin (Module.finrank ℝ K) → ℝ) (Module.finrank_fin_fun ℝ).symm
  let L : E →L[ℝ] Fin (Module.finrank ℝ K) → ℝ := (e.toLinearMap.comp Q).toContinuousLinearMap
  have hL : ∀ k : K, L k = e k := fun k ↦ congrArg e (LinearMap.congr_fun hQ k)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 c.isOpen_source x hc
  let χ : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
  set φ : E → E := fun q ↦ c.param (c.coord q) with hφ
  set F : E → Fin (Module.finrank ℝ K) → ℝ := fun q ↦ χ q • L (q - φ q) with hF
  have hφd : ContDiffOn ℝ ∞ φ c.source := c.contDiffOn_param.comp c.contDiffOn_coord c.coord_mem
  have hFd : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun q ↦ by
    by_cases hq : q ∈ c.source
    · exact χ.contDiffAt.smul (L.contDiff.contDiffAt.comp q
        (contDiffAt_id.sub (hφd.contDiffAt (c.isOpen_source.mem_nhds hq))))
    · have hq' : q ∉ tsupport χ := fun h ↦ hq (hsub (by
        rw [χ.tsupport_eq, Metric.mem_closedBall] at h
        rw [Metric.mem_ball]
        show dist q x < r
        linarith [show χ.rOut = r / 2 from rfl]))
      refine (contDiffAt_const (c := (0 : Fin _ → ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hq'] with y hy
      simp [hF, hy]
  have h1 : ∀ q ∈ Metric.ball x (r / 4), F q = L (q - φ q) := fun q hq ↦ by
    have : χ q = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hq)
    simp [hF, this]
  have hφx : φ x = x := c.param_coord x ⟨hx, hc⟩
  have hφD : HasFDerivAt φ (A.comp B) x :=
    (c.differentiableAt_param hxd).hasFDerivAt.comp x (c.differentiableAt_coord hc).hasFDerivAt
  have hD : HasFDerivAt F (L.comp (ContinuousLinearMap.id ℝ E - A.comp B)) x :=
    (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub hφD)).congr_of_eventuallyEq
      (eventually_of_mem (Metric.ball_mem_nhds x (by linarith)) h1)
  refine ⟨_, F, hsum, hFd, fun w ↦ ?_, ?_⟩
  · refine ⟨(e.symm w : K), ?_⟩
    have hk : B (e.symm w : K) = 0 := (e.symm w).2
    rw [hD.fderiv]
    simp [hk, hL]
  let f : E →L[ℝ] (Fin (Module.finrank ℝ K) → ℝ) × (Fin d → ℝ) :=
    (L.comp (ContinuousLinearMap.id ℝ E - A.comp B)).prod B
  have hinj : Function.Injective f.toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv ↦ by
    obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
    have hv2 : B v = 0 := hv2
    have : L (v : E) = 0 := by simpa [f, hv2] using hv1
    rw [show v = ((⟨v, hv2⟩ : K) : E) from rfl, hL] at this
    exact congrArg Subtype.val (e.map_eq_zero_iff.1 this)
  let f' : E ≃L[ℝ] (Fin (Module.finrank ℝ K) → ℝ) × (Fin d → ℝ) :=
    (LinearEquiv.ofInjectiveOfFinrankEq _ hinj (by simp [hsum])).toContinuousLinearEquiv
  have hΦ : HasFDerivAt (fun q ↦ (F q, c.coord q)) (f' : E →L[ℝ] _) x :=
    hD.prodMk (c.differentiableAt_coord hc).hasFDerivAt
  have hΦd : ContDiffAt ℝ ∞ (fun q ↦ (F q, c.coord q)) x :=
    hFd.contDiffAt.prodMk (c.contDiffOn_coord.contDiffAt (c.isOpen_source.mem_nhds hc))
  let Ψ := hΦd.toOpenPartialHomeomorph _ hΦ (by simp)
  set W := Ψ.source ∩ Metric.ball x (r / 4) with hW
  have hWo : IsOpen W := Ψ.open_source.inter Metric.isOpen_ball
  have hxW : x ∈ W := ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ hΦ (by simp),
    Metric.mem_ball_self (by linarith)⟩
  refine ⟨W ∩ (c.source ∩ φ ⁻¹' W), hWo.inter (hφd.continuousOn.isOpen_inter_preimage
    c.isOpen_source hWo), ⟨hxW, hc, by rwa [mem_preimage, hφx]⟩, ?_⟩
  ext q
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  refine and_congr_left fun ⟨hq, hqc, hqW⟩ ↦ ⟨fun hqM ↦ ?_, fun hFq ↦ ?_⟩
  · rw [h1 q hq.2, show φ q = q from c.param_coord q ⟨hqM, hqc⟩, sub_self, map_zero]
  · have hm := c.param_mem _ (c.coord_mem q hqc)
    have : (F (φ q), c.coord (φ q)) = (F q, c.coord q) := by
      rw [hFq, h1 _ hqW.2, show c.coord (φ q) = c.coord q from c.coord_param _ (c.coord_mem q hqc),
        show φ (φ q) = φ q from c.param_coord _ hm, sub_self, map_zero]
    rw [← Ψ.injOn hqW.1 hq.1 this]
    exact hm.1

/-- In finite dimension a set with a chart at each of its points has a local equation at each of
them, `HigherBord.IsSubmanifold`. -/
theorem higherBord_isSubmanifold (hM : IsSubmanifold d M) : HigherBord.IsSubmanifold d M :=
  fun x hx ↦ (hM x hx).elim fun c hc ↦ exists_isLocalEquation c hx hc

/-- At a point of a submanifold of a finite-dimensional space the tangent span is
`HigherBord.tangentSpace`. -/
theorem tangentSpace_eq_span_tangentConeAt (hM : IsSubmanifold d M) {x : E} (hx : x ∈ M) :
    HigherBord.tangentSpace M x = Submodule.span ℝ (tangentConeAt ℝ M x) := by
  obtain ⟨c, hc⟩ := hM x hx
  obtain ⟨k, F, hkd, hF⟩ := higherBord_isSubmanifold hM x hx
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [HigherBord.tangentSpace_eq_ker hF hx]
  refine (Submodule.eq_of_le_of_finrank_le (fun w hw ↦ ?_) ?_).symm
  · obtain ⟨U, hUo, hxU, hMU⟩ := hF.2.2
    have hzero : HasFDerivWithinAt F (0 : E →L[ℝ] Fin k → ℝ) M x := by
      refine (hasFDerivWithinAt_const (0 : Fin k → ℝ) x M).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hxU), self_mem_nhdsWithin] with q hq hqM
        exact ((Set.ext_iff.1 hMU q).1 ⟨hqM, hq⟩).1
      · exact ((Set.ext_iff.1 hMU x).1 ⟨hx, hxU⟩).1
    exact LinearMap.mem_ker.2 (eqOn_span_tangentConeAt
      (hF.1.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt hzero hw)
  · have hle : LinearMap.range (fderiv ℝ c.param (c.coord x) : (Fin d → ℝ) →ₗ[ℝ] E) ≤
        Submodule.span ℝ (tangentConeAt ℝ M x) := by
      rintro _ ⟨a, rfl⟩
      exact c.fderiv_param_mem_span ⟨hx, hc⟩ a
    refine le_trans ?_ (Submodule.finrank_mono hle)
    rw [LinearMap.finrank_range_of_inj fun a b hab ↦ ?_, Module.finrank_fin_fun]
    · have := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F x : E →ₗ[ℝ] Fin k → ℝ)
      rw [LinearMap.range_eq_top.2 hF.2.1, finrank_top, Module.finrank_fin_fun] at this
      omega
    · have hab' := congrArg (fderiv ℝ c.coord (c.param (c.coord x))) hab
      simpa [c.fderiv_coord_param (c.coord_mem x hc)] using hab'

/-- In finite dimension the sets with charts are exactly the submanifolds by local equations. -/
theorem isSubmanifold_iff_higherBord :
    (∀ x ∈ M, ∃ c : SubmanifoldChart d M, x ∈ c.source) ↔ HigherBord.IsSubmanifold d M :=
  ⟨higherBord_isSubmanifold, fun h ↦ isSubmanifold_of_localEquations h⟩

end Links

section FramingGraphLink

open FactorizationHomology (toInf IsFramingGraph)

variable {r n : ℕ} {M : Set ((Fin r → ℝ) × (Fin n → ℝ))}

/-- The tangent vectors at a point of a submanifold are the combinations of a tangent frame. -/
theorem span_range_eq_tangentSpace (hM : IsSubmanifold n M) {y : (Fin r → ℝ) × (Fin n → ℝ)}
    {v : Fin n → (Fin r → ℝ) × (Fin n → ℝ)} (hv : IsTangentFrame M y v) :
    Submodule.span ℝ (range v) = HigherBord.tangentSpace M y := by
  obtain ⟨c, hc⟩ := hM y hv.1
  rw [tangentSpace_eq_span_tangentConeAt hM hv.1]
  refine Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.2 (range_subset_iff.2 hv.2.2)) ?_
  rw [finrank_span_eq_card hv.2.1, Fintype.card_fin]
  calc Module.finrank ℝ (Submodule.span ℝ (tangentConeAt ℝ M y))
      ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ c.param (c.coord y)).toLinearMap) :=
        Submodule.finrank_mono fun w hw ↦ ⟨_, c.fderiv_param_coord ⟨hv.1, hc⟩ hw⟩
    _ ≤ Module.finrank ℝ (Fin n → ℝ) := LinearMap.finrank_range_le _
    _ = n := Module.finrank_fin_fun ℝ

/-- A continuous field of tangent frames on a submanifold of `ℝ^r × ℝ^n` is a framing of it in
the sense of `FactorizationHomology.FramedManifold`: its graph is a framing graph. -/
theorem isFramingGraph_of_isTangentFrame (hM : ∀ y ∈ M, ∃ c : SubmanifoldChart n M, y ∈ c.source)
    {v : (Fin r → ℝ) × (Fin n → ℝ) → Fin n → (Fin r → ℝ) × (Fin n → ℝ)}
    (hv : ContinuousOn v M) (hf : ∀ y ∈ M, IsTangentFrame M y (v y)) :
    IsFramingGraph {g | ∃ y ∈ M, ∃ c : Fin n → ℝ,
      g = (toInf r n y, toInf r n (∑ i, c i • v y i), c)} := by
  classical
  set L : M → (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) := fun y ↦
    (Fintype.linearCombination ℝ (v y)).toContinuousLinearMap with hL
  have hLa : ∀ y c, L y c = ∑ i, c i • v y i := fun y c ↦ Fintype.linearCombination_apply ℝ _ c
  have hrange : ∀ y : M, LinearMap.range (L y).toLinearMap = HigherBord.tangentSpace M y.1 :=
    fun y ↦ (Fintype.range_linearCombination ℝ (v y)).trans
      (span_range_eq_tangentSpace hM (hf _ y.2))
  have hinj : ∀ y : M, Function.Injective (L y).toLinearMap := fun y ↦
    (hf _ y.2).2.1.fintypeLinearCombination_injective
  set φ : ∀ y : M, HigherBord.tangentSpace M y.1 ≃ₗ[ℝ] (Fin n → ℝ) := fun y ↦
    (LinearEquiv.ofEq _ _ (hrange y).symm).trans (LinearEquiv.ofInjective _ (hinj y)).symm with hφ
  have hφL : ∀ y u, L y (φ y u) = u.1 := fun y u ↦ by
    have := LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective _ (hinj y))
      (LinearEquiv.ofEq _ _ (hrange y).symm u)
    exact congrArg Subtype.val this
  have hLc : Continuous L := continuous_clm_apply.2 fun c ↦ by
    simp only [hLa]
    exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp
      (continuousOn_iff_continuous_domRestrict.1 hv)).const_smul (c i)
  refine ⟨r, M, φ, higherBord_isSubmanifold hM, isHomeomorph_iff_exists_inverse.2 ⟨?_,
    fun q ↦ ⟨(q.1, L q.1 q.2), (hrange q.1).le ⟨q.2, rfl⟩⟩, ?_, ?_, ?_⟩, ?_⟩
  · refine (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_iff_continuousAt.2 fun p ↦ ?_)
    obtain ⟨P, hP⟩ := (L p.1.1).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (hinj p.1.1))
    set A : M → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun y ↦
      P.toContinuousLinearMap.comp (L y) with hA
    have hAc : Continuous A := continuous_const.clm_comp hLc
    have hA1 : A p.1.1 = 1 := ContinuousLinearMap.ext fun c ↦ LinearMap.congr_fun hP c
    have hpr : Continuous fun q : {q : M × ((Fin r → ℝ) × (Fin n → ℝ)) //
        q.2 ∈ HigherBord.tangentSpace M q.1.1} ↦ q.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hI : ContinuousAt (fun q : {q : M × ((Fin r → ℝ) × (Fin n → ℝ)) //
        q.2 ∈ HigherBord.tangentSpace M q.1.1} ↦
          Ring.inverse (A q.1.1) (P.toContinuousLinearMap q.1.2)) p := by
      refine ContinuousAt.clm_apply ?_ ((P.toContinuousLinearMap.continuous.comp
        (continuous_snd.comp continuous_subtype_val)).continuousAt)
      refine ContinuousAt.comp' ?_ (hAc.comp hpr).continuousAt
      rw [hA1]
      exact NormedRing.inverse_continuousAt 1
    refine hI.congr ?_
    have hU : ∀ᶠ q in 𝓝 p, IsUnit (A q.1.1) := (hAc.comp hpr).continuousAt
      (Units.isOpen.mem_nhds (by rw [Function.comp_apply, hA1]; exact isUnit_one))
    filter_upwards [hU] with q hq
    have h : A q.1.1 (φ q.1.1 ⟨q.1.2, q.2⟩) = P.toContinuousLinearMap q.1.2 :=
      congrArg P.toContinuousLinearMap (hφL _ _)
    rw [← h, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hq]
    rfl
  · exact fun p ↦ Subtype.ext (Prod.ext rfl (hφL _ _))
  · exact fun q ↦ Prod.ext rfl ((hinj q.1) ((hφL _ _)))
  · refine Continuous.subtype_mk (continuous_fst.prodMk ?_) _
    exact (hLc.comp continuous_fst).clm_apply continuous_snd
  · ext g
    refine ⟨fun ⟨y, hy, c, hg⟩ ↦ ⟨⟨y, hy⟩, ⟨L ⟨y, hy⟩ c, (hrange _).le ⟨c, rfl⟩⟩, ?_⟩,
      fun ⟨y, u, hg⟩ ↦ ⟨y, y.2, φ y u, ?_⟩⟩
    · have : φ ⟨y, hy⟩ ⟨L ⟨y, hy⟩ c, (hrange _).le ⟨c, rfl⟩⟩ = c := hinj _ (hφL _ _)
      rw [this, hg]
      exact congrArg (fun w ↦ (toInf r n y, toInf r n w, c)) (hLa ⟨y, hy⟩ c).symm
    · rw [hg, ← hLa, hφL]

end FramingGraphLink

end CobordismLow.SurfaceSanity

end
