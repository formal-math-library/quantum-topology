import Canon.Geometry.Manifold.VectorBundle.HarmonicBundle.Standardized
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures

open Bundle Filter Set Topology Manifold
open scoped Manifold ContDiff

namespace Manifold.StandardizedSanity

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The constant sequence `id` tends to the identity in `C^∞`. -/
lemma tendstoIdCInfty_id : TendstoIdCInfty I (fun _ : ℕ ↦ (id : M → M)) := fun x ↦
  ⟨(chartAt H x).source, (chartAt H x).open_source, mem_chart_source H x, subset_rfl,
    Eventually.of_forall fun _ ↦ mapsTo_id _, Eventually.of_forall fun _ ↦ contMDiffOn_id,
    fun _ _ hu ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu⟩

/-- `C^∞` convergence to the identity implies pointwise convergence. -/
lemma tendsto_of_tendstoIdCInfty {g : ℕ → M → M} (hg : TendstoIdCInfty I g) (x : M) :
    Tendsto (fun i ↦ g i x) atTop (𝓝 x) := by
  obtain ⟨U, -, hxU, -, hmaps, -, hconv⟩ := hg x
  have h0 := ((continuous_eval_const (Fin.elim0 : Fin 0 → E)).tendsto _).comp
    ((hconv 0).tendsto_at (mem_image_of_mem _ hxU))
  simp only [Function.comp_def, iteratedFDerivWithin_zero_apply, extChartAt_to_inv] at h0
  have h1 := (continuousAt_extChartAt_symm x).tendsto.comp h0
  rw [extChartAt_to_inv] at h1
  refine h1.congr' ?_
  filter_upwards [hmaps] with i hi
  exact (extChartAt I x).left_inv (by rw [extChartAt_source]; exact hi hxU)

end Helpers

/-- The iterated derivatives in the second variable of a jointly `C^∞` map are jointly
`C^∞`. -/
lemma contDiffAt_iteratedFDeriv_param {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (k : ℕ) :
    ∀ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E' → E → G) (x₀ : E' × E),
      ContDiffAt ℝ ∞ (Function.uncurry f) x₀ →
      ContDiffAt ℝ ∞ (fun p : E' × E ↦ iteratedFDeriv ℝ k (f p.1) p.2) x₀ := by
  induction k with
  | zero =>
    intro G _ _ f x₀ hf
    simp only [iteratedFDeriv_zero_eq_comp]
    exact hf.continuousLinearMap_comp
      (continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv.toContinuousLinearMap
  | succ k ih =>
    intro G _ _ f x₀ hf
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have h := ih f x₀ hf
    have hd : ContDiffAt ℝ ∞ (fun p : E' × E ↦ fderiv ℝ (iteratedFDeriv ℝ k (f p.1)) p.2) x₀ :=
      ContDiffAt.fderiv (f := fun (p : E' × E) (z : E) ↦ iteratedFDeriv ℝ k (f p.1) z)
        (g := Prod.snd) (h.comp (x₀, x₀.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
        contDiffAt_snd (by simp)
    exact hd.continuousLinearMap_comp
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) G).symm :
        _ →L[ℝ] E [×(k + 1)]→L[ℝ] G)

/-- A jointly `C^∞` family `G : P × B → Q` over an open set of a boundaryless manifold
base `B`, with `P` boundaryless, is `C^∞` in the fibre variable (`FiberwiseContMDiffOn`). -/
lemma fiberwiseContMDiffOn_of_contMDiffOn
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless] [TopologicalSpace P] [ChartedSpace HP P]
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless] [TopologicalSpace B] [ChartedSpace HB B]
    {G : P × B → Q} {U : Set B} (hU : IsOpen U)
    (hG : ContMDiffOn (IP.prod IB) IQ ∞ G (univ ×ˢ U)) : FiberwiseContMDiffOn IP IQ G U := by
  refine ⟨hG.continuousOn, fun s hs y ↦ ?_, fun k y s hs ↦ ?_⟩
  · exact (hG.contMDiffAt (prod_mem_nhds univ_mem (hU.mem_nhds hs))).comp y
      (contMDiffAt_id.prodMk contMDiffAt_const)
  · have hGa : ContMDiffAt (IP.prod IB) IQ ∞ G (y, s) :=
      hG.contMDiffAt (prod_mem_nhds univ_mem (hU.mem_nhds hs))
    refine ContinuousAt.continuousWithinAt ?_
    let φ : EB → EP → EQ := fun w z ↦
      extChartAt IQ (G (y, s)) (G ((extChartAt IP y).symm z, (extChartAt IB s).symm w))
    have hφ : ContDiffAt ℝ ∞ (Function.uncurry φ) (extChartAt IB s s, extChartAt IP y y) := by
      have h := (contMDiffAt_iff.1 hGa).2
      rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ, extChartAt_prod] at h
      have hsw : ContDiffAt ℝ ∞ (fun p : EB × EP ↦ (p.2, p.1))
          (extChartAt IB s s, extChartAt IP y y) :=
        contDiffAt_snd.prodMk contDiffAt_fst
      exact ContDiffAt.comp (f := fun p : EB × EP ↦ (p.2, p.1))
        (g := extChartAt IQ (G (y, s)) ∘ G ∘ ((extChartAt IP y).prod (extChartAt IB s)).symm)
        (extChartAt IB s s, extChartAt IP y y) h hsw
    have hc := (contDiffAt_iteratedFDeriv_param k φ _ hφ).continuousAt
    have hmap : ContinuousAt (fun q : P × B ↦ (extChartAt IB s q.2, extChartAt IP y q.1)) (y, s) :=
      ((continuousAt_extChartAt (I := IB) s).comp (f := Prod.snd) continuousAt_snd).prodMk
        ((continuousAt_extChartAt (I := IP) y).comp (f := Prod.fst) continuousAt_fst)
    refine (ContinuousAt.comp (x := (y, s)) hc hmap).congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := IB) s)]
      with q hq
    simp only [ModelWithCorners.range_eq_univ, iteratedFDerivWithin_univ, Function.comp_apply]
    congr 1
    funext z
    simp only [φ, Function.comp_apply, (extChartAt IB s).left_inv hq]

/-- The fibre `ℝ → ℝ × ℝ`, `y ↦ (y, 0)`, of `pr₂` over `0`. -/
def ι₀ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), ℝ × ℝ⟯ :=
  ⟨fun y ↦ (y, 0), contMDiff_id.prodMk contMDiff_const⟩

/-- The sequence `s(i) = 1/(i+1)`. -/
noncomputable def s₀ (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

/-- `s(i) = 1/(i+1) → 0`. -/
lemma tendsto_s₀ : Tendsto s₀ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The product family `pr₂ : ℝ × ℝ → ℝ` as a set `X₀ ⊆ (ℝ × ℝ) × ℝ`, with fibre
`ℝ × {s}` over `s` in the ambient manifold `ℝ × ℝ`. -/
def X₀ : Set ((ℝ × ℝ) × ℝ) := {p | p.1.2 = p.2}

/-- The identity trivialization `Φ(y, s) = (y, s)` of the product family `pr₂ : ℝ × ℝ → ℝ` near
`t = 0`, with fibre `ℝ` identified by `ι y = (y, 0)`: the Ehresmann trivialization of a product
family (node characterisation ⸤Existence (Ehresmann)⸥). -/
def triv₀ :
    FamilyTrivializationAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) X₀ ι₀ 0 where
  toFun p := p
  invFun p := p.1.1
  baseSet := univ
  isOpen_baseSet := isOpen_univ
  mem_baseSet := mem_univ 0
  fiberwiseContMDiffOn_toFun := fiberwiseContMDiffOn_of_contMDiffOn (IB := 𝓘(ℝ, ℝ))
    isOpen_univ contMDiff_id.contMDiffOn
  contMDiffOn_invFun _ _ := contMDiff_fst.contMDiffOn
  mem_toFun _ _ _ := rfl
  invFun_toFun _ _ _ := rfl
  toFun_invFun _ hp _ := Prod.ext rfl hp.symm
  toFun_base _ := rfl

/-- The oscillating maps `x ↦ x + sin((i+1)x)/(i+1)` of `ℝ`. -/
noncomputable def osc (i : ℕ) (x : ℝ) : ℝ := x + Real.sin (((i : ℝ) + 1) * x) / ((i : ℝ) + 1)

/-- The derivative of `osc i` at `0` is `1 + cos 0 = 2`. -/
lemma hasDerivAt_osc (i : ℕ) : HasDerivAt (osc i) 2 0 := by
  have hc : ((i : ℝ) + 1) ≠ 0 := by positivity
  refine ((hasDerivAt_id (0 : ℝ)).add (((Real.hasDerivAt_sin (((i : ℝ) + 1) * 0)).comp (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_mul ((i : ℝ) + 1))).div_const ((i : ℝ) + 1))).congr_deriv ?_
  rw [mul_zero, Real.cos_zero, one_mul, mul_one, div_self hc]
  norm_num

/-- `x + sin((i+1)x)/(i+1)` converges to `x` uniformly, but its derivative at `0` is `2` for every
`i`; so it does not converge to the identity in `C^∞`.
Catalogue: rt-def-standardized-sequence-diffeomorphisms. -/
theorem not_tendstoIdCInfty_osc : ¬ TendstoIdCInfty 𝓘(ℝ, ℝ) osc := by
  intro h
  obtain ⟨U, -, hxU, -, -, -, hconv⟩ := h 0
  have h1 := (hconv 1).tendsto_at (mem_image_of_mem _ hxU)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
    modelWithCornersSelf_coe, Set.range_id, iteratedFDerivWithin_univ, Function.comp_id,
    Function.id_comp, id_eq] at h1
  have h2 := ((continuous_eval_const (fun _ : Fin 1 ↦ (1 : ℝ))).tendsto _).comp h1
  simp only [Function.comp_def, iteratedFDeriv_one_apply, fderiv_id,
    ContinuousLinearMap.id_apply] at h2
  have hd : ∀ i : ℕ, fderiv ℝ (osc i) 0 1 = 2 := fun i ↦ (hasDerivAt_osc i).deriv
  simp only [hd] at h2
  have := tendsto_nhds_unique tendsto_const_nhds h2
  norm_num at this

/-- The Ehresmann sequence `Υ_i(y) = (y, 1/(i+1))` of the product family `ℝ × ℝ → ℝ` is a
standardized sequence of diffeomorphisms.
Catalogue: rt-def-standardized-sequence-diffeomorphisms. -/
theorem isStandardizedSeq_ehresmann :
    IsStandardizedSeq 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) X₀ ι₀ s₀ 0
      (fun i y ↦ (y, s₀ i)) := by
  unfold IsStandardizedSeq FamilyTrivializationAt.IsStandardizedSeq
  exact ⟨tendsto_s₀, triv₀, fun _ ↦ Diffeomorph.refl _ _ _, tendstoIdCInfty_id,
    Eventually.of_forall fun _ _ ↦ rfl⟩

/-- The shifted sequence `Υ_i(y) = (y + 1, 1/(i+1))` is not standardized: a standardized sequence
tends pointwise to the identification `ι y = (y, 0)` of the central fibre.
Catalogue: rt-def-standardized-sequence-diffeomorphisms. -/
theorem not_isStandardizedSeq_shift :
    ¬ IsStandardizedSeq 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) X₀ ι₀ s₀ 0
      (fun i y ↦ (y + 1, s₀ i)) := by
  intro h
  unfold IsStandardizedSeq FamilyTrivializationAt.IsStandardizedSeq at h
  obtain ⟨hs, Φ, g, hg, hev⟩ := h
  have hΦ : ContinuousAt Φ.toFun ((0 : ℝ), (0 : ℝ)) :=
    Φ.fiberwiseContMDiffOn_toFun.1.continuousAt
      (prod_mem_nhds univ_mem (Φ.isOpen_baseSet.mem_nhds Φ.mem_baseSet))
  have h1 := hΦ.tendsto.comp ((tendsto_of_tendstoIdCInfty hg 0).prodMk_nhds hs)
  rw [Φ.toFun_base] at h1
  have h2 : Tendsto (fun i : ℕ ↦ ((0 : ℝ) + 1, s₀ i)) atTop (𝓝 ((0 : ℝ) + 1, (0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds hs
  have h3 := tendsto_nhds_unique (h1.congr' (hev.mono fun i hi ↦ (hi 0).symm)) h2
  have h4 : (ι₀ 0).1 = 0 := rfl
  have := congrArg Prod.fst h3
  rw [h4] at this
  norm_num at this

/-- If `s(i) = 1` does not converge to `t = 0`, no sequence is standardized, not even the
Ehresmann one `Υ_i(y) = (y, 1)`.
Catalogue: rt-def-standardized-sequence-diffeomorphisms. -/
theorem not_isStandardizedSeq_of_not_tendsto :
    ¬ IsStandardizedSeq 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) X₀ ι₀ (fun _ ↦ 1) 0
      (fun _ y ↦ (y, 1)) := by
  intro h
  unfold IsStandardizedSeq at h
  have := tendsto_nhds_unique h.1 tendsto_const_nhds
  norm_num at this

/-- For any family `X ⊆ M × B` over a topological space `B`, a trivialization near `t` normalised
by `ι` forces `ι` onto the fibre `X_t = {x | (x, t) ∈ X}`: each `Φ(·, s)` is onto `X_s`. Without
the condition `Φ(Φ⁻¹(x, s), s) = x` on `X` this fails for the family with fibres
`ℝ × {s} ∪ ℝ × {s + 10}` over `s ∈ (-1, 1)`, where `Φ(·, s)` may reach only the first strip and
`ι y = (y, 0)` misses `(0, 10)`.
Catalogue: rt-def-standardized-sequence-diffeomorphisms. -/
theorem preimage_singleton_subset_range {EF HF F : Type*} [NormedAddCommGroup EF]
    [NormedSpace ℝ EF] [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F]
    [ChartedSpace HF F] {B : Type*} [TopologicalSpace B]
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {X : Set (M × B)} {ι : F → M} {t : B} (Φ : FamilyTrivializationAt IF IM X ι t) :
    {x | (x, t) ∈ X} ⊆ range ι := by
  intro x hx
  refine ⟨Φ.invFun (x, t), ?_⟩
  rw [← Φ.toFun_base]
  exact Φ.toFun_invFun (x, t) hx Φ.mem_baseSet

/-- The trivial real line bundle on `ℝ × ℝ`. -/
abbrev L := Bundle.Trivial (ℝ × ℝ) ℝ

/-- The identity lift `Ψ(v, s) = v` of `triv₀` to the trivial real line bundle `L` on `ℝ × ℝ`:
each `V_t|_y = ℝ → ℝ = V|_{(y, s)}` is the identity (node characterisation ⸤Existence⸥). -/
def bTriv₀ :
    BundleFamilyTrivializationAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) L (F₀ := ℝ) triv₀ where
  linearMap _ _ := LinearMap.id
  bijective _ _ _ := ⟨fun _ _ h ↦ h, fun x ↦ ⟨x, rfl⟩⟩
  fiberwiseContMDiffOn := fiberwiseContMDiffOn_of_contMDiffOn (IB := 𝓘(ℝ, ℝ)) isOpen_univ <| by
    have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun v : TotalSpace ℝ (⇑ι₀ *ᵖ L) ↦ (v.2 : ℝ)) := fun v ↦
      ((contMDiffAt_totalSpace (IB := 𝓘(ℝ, ℝ)) (IM := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (f := (id : TotalSpace ℝ (⇑ι₀ *ᵖ L) → _)) (x₀ := v)).1 contMDiffAt_id).2
    intro p _
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_totalSpace]
    exact ⟨(((contMDiff_proj (⇑ι₀ *ᵖ L)).comp contMDiff_fst).prodMk contMDiff_snd) p,
      (hsnd.comp contMDiff_fst) p⟩
  base _ := rfl

/-- The identity isomorphisms `V_t|_y = ℝ ≅ ℝ = V|_{(y, s(i))}` of the trivial line bundle, over the
Ehresmann sequence, form a standardized sequence of bundle isomorphisms.
Catalogue: rt-def-standardized-sequence-bundle-isomorphisms. -/
theorem isStandardizedBundleSeq_id :
    IsStandardizedBundleSeq 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) L (F₀ := ℝ) X₀ ι₀ s₀ 0
      (fun i y ↦ (y, s₀ i)) (fun _ _ ↦ LinearEquiv.refl ℝ ℝ) := by
  unfold IsStandardizedBundleSeq FamilyTrivializationAt.IsStandardizedSeq
  exact ⟨tendsto_s₀, triv₀, bTriv₀, ⟨fun _ ↦ Diffeomorph.refl _ _ _, tendstoIdCInfty_id,
    Eventually.of_forall fun _ _ ↦ rfl⟩, fun _ ↦ id, tendstoIdCInfty_id,
    Eventually.of_forall fun _ _ ↦ rfl⟩

/-- The isomorphisms `-1 : V_t|_y ≅ V|_{(y, s(i))}` over the Ehresmann sequence are not a
standardized sequence: a standardized sequence tends to the identity of `V_t`.
Catalogue: rt-def-standardized-sequence-bundle-isomorphisms. -/
theorem not_isStandardizedBundleSeq_neg :
    ¬ IsStandardizedBundleSeq 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) L (F₀ := ℝ) X₀ ι₀ s₀
      0 (fun i y ↦ (y, s₀ i)) (fun _ _ ↦ LinearEquiv.neg ℝ) := by
  intro h
  unfold IsStandardizedBundleSeq at h
  obtain ⟨hs, Φ, Ψ, -, h, hh, hev⟩ := h
  let v₀ : TotalSpace ℝ (⇑ι₀ *ᵖ L) := ⟨0, (1 : ℝ)⟩
  have hΨ : ContinuousAt Ψ.toFun (v₀, 0) :=
    Ψ.fiberwiseContMDiffOn.1.continuousAt
      (prod_mem_nhds univ_mem (Φ.isOpen_baseSet.mem_nhds Φ.mem_baseSet))
  have h1 := hΨ.tendsto.comp ((tendsto_of_tendstoIdCInfty hh v₀).prodMk_nhds hs)
  have hb : Ψ.toFun (v₀, 0) = Pullback.lift ι₀ v₀ := Ψ.base v₀
  rw [hb] at h1
  have hc : Continuous (fun z : TotalSpace ℝ L ↦ (z.2 : ℝ)) :=
    continuous_snd.comp (Bundle.Trivial.homeomorphProd (ℝ × ℝ) ℝ).continuous
  have h2 : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 1) := by
    refine ((hc.tendsto _).comp h1).congr' ?_
    filter_upwards [hev] with i hi
    simp only [Function.comp_apply]
    rw [← hi v₀]
    simp only [LinearEquiv.coe_neg, Pi.neg_apply, id_eq, v₀]
  have := tendsto_nhds_unique tendsto_const_nhds h2
  norm_num at this

/-- `φ(y) = y² + y|y|`, which is `2y²` for `y ≥ 0` and `0` for `y ≤ 0`; it is `C^1` but
not `C^2` at `0`. -/
noncomputable def kink (y : ℝ) : ℝ := y ^ 2 + y * |y|

/-- `φ ≥ 0`. -/
lemma kink_nonneg (y : ℝ) : 0 ≤ kink y := by
  unfold kink
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; positivity
  · rw [abs_of_nonpos hy]; nlinarith

/-- `y ↦ y|y|` has derivative `2|y|` everywhere. -/
lemma hasDerivAt_mul_abs (y : ℝ) : HasDerivAt (fun z : ℝ ↦ z * |z|) (2 * |y|) y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun z : ℝ ↦ |z|) =o[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero)
    simpa only [zero_add, zero_mul, sub_zero, abs_zero, mul_zero, smul_zero, mul_one] using
      (Asymptotics.isBigO_refl (fun z : ℝ ↦ z) (𝓝 0)).mul_isLittleO h1
  · refine ((hasDerivAt_id' y).mul (hasDerivAt_abs hy)).congr_deriv ?_
    rw [one_mul, self_mul_sign, two_mul]

/-- `φ` has derivative `2y + 2|y|` everywhere. -/
lemma hasDerivAt_kink (y : ℝ) : HasDerivAt kink (2 * y + 2 * |y|) y := by
  have h := (hasDerivAt_pow 2 y).add (hasDerivAt_mul_abs y)
  simp only [Nat.cast_ofNat, pow_one, Nat.add_one_sub_one] at h
  exact h

/-- `φ` is not `C^2` at `0`, since its derivative `2y + 2|y|` is not differentiable
there. -/
lemma not_contDiffAt_kink : ¬ ContDiffAt ℝ 2 kink 0 := by
  intro h
  have h1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ kink y 1) 0 :=
    ((h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have h2 : (fun y ↦ fderiv ℝ kink y 1) = fun y ↦ 2 * y + 2 * |y| :=
    funext fun y ↦ (hasDerivAt_kink y).deriv
  rw [h2] at h1
  have h3 : DifferentiableAt ℝ (fun y : ℝ ↦ ((2 * y + 2 * |y|) - 2 * y) / 2) 0 :=
    (h1.sub ((differentiableAt_id).const_mul 2)).div_const 2
  apply not_differentiableAt_abs_zero
  convert h3 using 2 with y
  ring

/-- The scalars `c_i(y) = 1 + φ(y)/(i+2) ≥ 1`. They tend to `1`, with their first
derivative, uniformly on bounded sets, but `c_i` is not `C^2` at `0`. -/
noncomputable def kinkScalar (i : ℕ) (y : ℝ) : ℝ := 1 + kink y / ((i : ℝ) + 2)

/-- `c_i(y) ≠ 0`. -/
lemma kinkScalar_ne_zero (i : ℕ) (y : ℝ) : kinkScalar i y ≠ 0 := by
  have : 0 ≤ kink y / ((i : ℝ) + 2) := div_nonneg (kink_nonneg y) (by positivity)
  unfold kinkScalar
  positivity

/-- `c_i` is not `C^∞` at `0`. -/
lemma not_contDiffAt_kinkScalar (i : ℕ) : ¬ ContDiffAt ℝ ∞ (kinkScalar i) 0 := by
  intro h
  apply not_contDiffAt_kink
  have hi : ((i : ℝ) + 2) ≠ 0 := by positivity
  have h2 : ContDiffAt ℝ 2 (fun y ↦ (kinkScalar i y - 1) * ((i : ℝ) + 2)) 0 :=
    ((h.of_le (by norm_cast)).sub contDiffAt_const).mul contDiffAt_const
  convert h2 using 1
  funext y
  unfold kinkScalar
  field_simp
  ring

/-- The bundle isomorphisms `ψ_i(y) = c_i(y) = 1 + φ(y)/(i+2)` of the trivial line bundle, with
`φ(y) = y² + y|y|`, over the Ehresmann sequence, are not a standardized sequence: the map
`(y, v) ↦ c_i(y) v` of total spaces is not `C^∞` (`c_i` is `C^1` but not `C^2` at `0`). Without
the smoothness clause of `TendstoIdCInfty` this sequence would pass: `c_i → 1` with its first
derivative, and every higher derivative is `O(1/(i+2))` off `y = 0` and the junk value `0` on it.
Catalogue: rt-def-standardized-sequence-bundle-isomorphisms. -/
theorem not_isStandardizedBundleSeq_kink :
    ¬ IsStandardizedBundleSeq 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) L (F₀ := ℝ) X₀ ι₀ s₀
      0 (fun i y ↦ (y, s₀ i))
      (fun i y ↦ LinearEquiv.smulOfNeZero ℝ ℝ (kinkScalar i y) (kinkScalar_ne_zero i y)) := by
  intro h
  obtain ⟨hs, Φ, Ψ, -, h, hh, hev⟩ := h
  let v₀ : TotalSpace ℝ (⇑ι₀ *ᵖ L) := ⟨0, (1 : ℝ)⟩
  obtain ⟨U, hU, hv₀, -, -, hsm, -⟩ := hh v₀
  obtain ⟨i, hi, hiU, hbase⟩ := (hev.and (hsm.and
    (hs.eventually (Φ.isOpen_baseSet.mem_nhds Φ.mem_baseSet)))).exists
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun v ↦ Ψ.toFun (v, s₀ i)) :=
    Ψ.fiberwiseContMDiffOn.2.1 (s₀ i) hbase
  have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun v ↦ Ψ.toFun (h i v, s₀ i)) v₀ :=
    (hΨ (h i v₀)).comp v₀ (hiU.contMDiffAt (hU.mem_nhds hv₀))
  have hσ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun y : ℝ ↦ (⟨y, (1 : ℝ)⟩ : TotalSpace ℝ (⇑ι₀ *ᵖ L))) 0 := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, contMDiffAt_const⟩
  have hc : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace ℝ L ↦ (z.2 : ℝ)) (Ψ.toFun (h i v₀, s₀ i)) :=
    ((contMDiffAt_totalSpace (IB := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (IM := (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (f := (id : TotalSpace ℝ L → _)) (x₀ := Ψ.toFun (h i v₀, s₀ i))).1 contMDiffAt_id).2
  have hy : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (kinkScalar i) 0 := by
    refine (hc.comp (0 : ℝ) (hcomp.comp (0 : ℝ) hσ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)
    have := congrArg (fun z : TotalSpace ℝ L ↦ (z.2 : ℝ)) (hi ⟨y, (1 : ℝ)⟩)
    exact (mul_one (kinkScalar i y)).symm.trans this
  exact not_contDiffAt_kinkScalar i (contMDiffAt_iff_contDiffAt.1 hy)

/-- If `s(i) = 1` does not converge to `t = 0`, no sequence of bundle isomorphisms is
standardized, over any sequence `Υ` (degenerate case).
Catalogue: rt-def-standardized-sequence-bundle-isomorphisms. -/
theorem not_isStandardizedBundleSeq_of_not_tendsto (Υ : ℕ → ℝ → ℝ × ℝ)
    (ψ : ∀ (i : ℕ) (y : ℝ), L (ι₀ y) ≃ₗ[ℝ] L (Υ i y)) :
    ¬ IsStandardizedBundleSeq 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) L (F₀ := ℝ) X₀ ι₀
      (fun _ ↦ 1) 0 Υ ψ := by
  intro h
  have := tendsto_nhds_unique h.1 tendsto_const_nhds
  norm_num at this

/-- The shear trivialization `Φ(y, s) = (y + s, s)` of the product family `pr₂ : ℝ × ℝ → ℝ` near
`t = 0`, with fibrewise inverse `((x, u), s) ↦ x - s` and `Φ(·, 0) = ι`, `ι y = (y, 0)`. Neither
structure map is the identity: `Φ(·, s)` is the translation by `s` of the fibre. It is the Ehresmann
trivialization of the product family for the horizontal distribution spanned by `∂_x + ∂_s`
(the notion's characterisation ⸤Existence (Ehresmann)⸥). -/
def trivShear :
    FamilyTrivializationAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) X₀ ι₀ 0 where
  toFun p := (p.1 + p.2, p.2)
  invFun p := p.1.1 - p.2
  baseSet := univ
  isOpen_baseSet := isOpen_univ
  mem_baseSet := mem_univ 0
  fiberwiseContMDiffOn_toFun := fiberwiseContMDiffOn_of_contMDiffOn (IB := 𝓘(ℝ, ℝ))
    isOpen_univ ((contMDiff_fst.add contMDiff_snd).prodMk contMDiff_snd).contMDiffOn
  contMDiffOn_invFun _ _ := (contMDiff_fst.sub contMDiff_const).contMDiffOn
  mem_toFun _ _ _ := rfl
  invFun_toFun y s _ := add_sub_cancel_right y s
  toFun_invFun p hp _ := Prod.ext (sub_add_cancel p.1.1 p.2) hp.symm
  toFun_base y := Prod.ext (add_zero y) rfl

/-- The lift `Ψ(v, s) = eˢ v` of the shear trivialization `trivShear` to the trivial real line
bundle `L` on `ℝ × ℝ`: each `V_t|_y = ℝ → ℝ = V|_{(y + s, s)}` is multiplication by `eˢ`, the
identity at `s = 0` and not elsewhere. -/
noncomputable def bTrivShear :
    BundleFamilyTrivializationAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) L (F₀ := ℝ)
      trivShear where
  linearMap _ s := Real.exp s • LinearMap.id
  bijective _ s _ := ⟨fun _ _ h ↦ mul_left_cancel₀ (Real.exp_ne_zero s) h,
    fun x ↦ ⟨x / Real.exp s, mul_div_cancel₀ x (Real.exp_ne_zero s)⟩⟩
  fiberwiseContMDiffOn := fiberwiseContMDiffOn_of_contMDiffOn (IB := 𝓘(ℝ, ℝ)) isOpen_univ <| by
    have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun v : TotalSpace ℝ (⇑ι₀ *ᵖ L) ↦ (v.2 : ℝ)) := fun v ↦
      ((contMDiffAt_totalSpace (IB := 𝓘(ℝ, ℝ)) (IM := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (f := (id : TotalSpace ℝ (⇑ι₀ *ᵖ L) → _)) (x₀ := v)).1 contMDiffAt_id).2
    have hproj : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : TotalSpace ℝ (⇑ι₀ *ᵖ L) × ℝ ↦ p.1.proj) :=
      (contMDiff_proj (⇑ι₀ *ᵖ L)).comp contMDiff_fst
    intro p _
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_totalSpace]
    exact ⟨((hproj.add contMDiff_snd).prodMk contMDiff_snd) p,
      ((Real.contDiff_exp.contMDiff.comp contMDiff_snd).mul (hsnd.comp contMDiff_fst)) p⟩
  base v := by
    refine TotalSpace.ext
      (Prod.ext (add_zero v.proj) rfl : ((v.proj + 0, (0 : ℝ)) : ℝ × ℝ) = (v.proj, 0))
      (heq_of_eq ?_)
    change (Real.exp 0 • LinearMap.id : ℝ →ₗ[ℝ] ℝ) (v.2 : ℝ) = (v.2 : ℝ)
    rw [Real.exp_zero, one_smul]
    rfl

end Manifold.StandardizedSanity
