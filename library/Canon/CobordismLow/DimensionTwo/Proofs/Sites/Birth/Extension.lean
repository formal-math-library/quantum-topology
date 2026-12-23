import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Chart
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Integral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The profile of a birth chart on all of the line

The critical values along the fold of a star are only determined over the first times of the fold.
Their extension has the third derivative `χ μ''' + (1 - χ)` for a cut-off `χ` which is one
between two levels near the ends of the box and vanishes outside two levels further out, and is
integrated three times from the centre.  It has positive third derivative, is smooth along
fibres, is the profile near the closed span between the levels at one sixth, and depends only on
the profile over the first times of the fold.

## Main definitions

* `CobordismLow.Sites.windowCutoff`, `CobordismLow.Sites.primitiveFrom`.
* `CobordismLow.Sites.thirdExtension`, `CobordismLow.Sites.BirthChart.extendedProfile`.

## Main results

* `CobordismLow.Sites.BirthChart.isSmoothAlongFibres_extendedProfile`,
  `hasPositiveThird_extendedProfile`.
* `CobordismLow.Sites.BirthChart.extendedProfile_eventuallyEq`: it is the profile on the span.
* `CobordismLow.Sites.BirthChart.extendedProfile_congr`: it depends only on the fold.
-/

open Set Filter Function Canon Canon.Bordism Real
open CobordismLow.DimensionTwo.Framed (labelType)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

variable {P : Type*} [TopologicalSpace P] {μ g : ℝ × P → ℝ}

/-- A cut-off which is one between two moving times and zero outside two further ones. -/
def windowCutoff (a' a b b' : C(P, ℝ)) (z : ℝ × P) : ℝ :=
  smoothTransition ((z.1 - a' z.2) * (a z.2 - a' z.2)⁻¹) *
    smoothTransition ((b' z.2 - z.1) * (b' z.2 - b z.2)⁻¹)

/-- The integral of a family of functions from a moving time. -/
def primitiveFrom (c : C(P, ℝ)) (g : ℝ × P → ℝ) (z : ℝ × P) : ℝ :=
  ∫ t in c z.2..z.1, g (t, z.2)

/-- The function with the third derivative that of `μ` weighted by the cut-off and one
elsewhere, which is `μ` about the time `c`. -/
def thirdExtension (μ : ℝ × P → ℝ) (a' a c b b' : C(P, ℝ)) (z : ℝ × P) : ℝ :=
  μ z + primitiveFrom c (primitiveFrom c (primitiveFrom c fun w ↦
    (1 - windowCutoff a' a b b' w) * (1 - iteratedDeriv 3 (fun x ↦ μ (x, w.2)) w.1))) z

/-- The derivatives along the line of a family smooth along fibres are smooth along fibres. -/
theorem isSmoothAlongFibres_iteratedDeriv (hμ : IsSmoothAlongFibres μ univ) :
    ∀ n, IsSmoothAlongFibres (fun z : ℝ × P ↦ iteratedDeriv n (fun x ↦ μ (x, z.2)) z.1) univ
  | 0 => by simpa using hμ
  | n + 1 => by
    have h := isSmoothAlongFibres_iteratedDeriv hμ n
    refine ((h.fibreDeriv isOpen_univ).comp_left
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).congr isOpen_univ fun z _ ↦ ?_
    show iteratedDeriv (n + 1) (fun x ↦ μ (x, z.2)) z.1 = _
    rw [iteratedDeriv_succ]
    exact (h.hasFDerivAt (q := z) trivial).hasDerivAt.deriv

/-- The primitive has the function as its derivative. -/
theorem hasDerivAt_primitiveFrom (c : C(P, ℝ)) (hg : IsSmoothAlongFibres g univ) (z : ℝ × P) :
    HasDerivAt (fun x ↦ primitiveFrom c g (x, z.2)) (g z) z.1 :=
  (((continuousOn_univ.1 hg.continuousOn).comp
    (Continuous.prodMk_left z.2)).integral_hasStrictDerivAt (c z.2) z.1).hasDerivAt

/-- Primitives of families smooth along fibres are smooth along fibres. -/
theorem isSmoothAlongFibres_primitiveFrom (c : C(P, ℝ)) (hg : IsSmoothAlongFibres g univ) :
    IsSmoothAlongFibres (primitiveFrom c g) univ := by
  have hs : IsSmoothAlongFibres
      (fun q : ℝ × P × ℝ ↦ c q.2.1 + (q.1 - c q.2.1) * q.2.2) univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun w : ℝ × ℝ × ℝ ↦ w.2.1 + (w.1 - w.2.1) * w.2.2)
      (by fun_prop) (φ := fun r : P × ℝ ↦ (c r.1, r.2)) (by fun_prop) univ
  have hi := DimensionTwo.isSmoothAlongFibres_unitIntegral
    (f := fun q : ℝ × P × ℝ ↦ g (c q.2.1 + (q.1 - c q.2.1) * q.2.2, q.2.1))
    (((hg.pullback (continuous_fst (X := P) (Y := ℝ))).mono fun _ _ ↦ trivial).comp hs
      isOpen_univ isOpen_univ (mapsTo_univ _ _))
  have hl : IsSmoothAlongFibres (fun z : ℝ × P ↦ z.1 - c z.2) univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun w : ℝ × ℝ ↦ w.1 - w.2) (by fun_prop)
      c.continuous univ
  refine ((hl.prodMk hi).comp_contDiff (g := fun w : ℝ × ℝ ↦ w.1 • w.2) (by fun_prop)
    isOpen_univ).congr isOpen_univ fun z _ ↦ ?_
  show primitiveFrom c g z = (z.1 - c z.2) • ∫ u in (0 : ℝ)..1, g (c z.2 + (z.1 - c z.2) * u, z.2)
  rw [intervalIntegral.smul_integral_comp_add_mul (fun t ↦ g (t, z.2))]
  simp [primitiveFrom]

/-- The primitive of a function which vanishes between two times around the first one vanishes
there. -/
theorem primitiveFrom_eq_zero (c : C(P, ℝ)) {s : P} {a b : ℝ} (hc : c s ∈ Icc a b)
    (hg : ∀ x ∈ Icc a b, g (x, s) = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    primitiveFrom c g (x, s) = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
    intervalIntegral.integral_zero
  exact hg t (ordConnected_Icc.uIcc_subset hc hx ht)

/-- Functions of the same `n`-th derivative which agree near a point are equal. -/
theorem eq_of_iteratedDeriv_eq : ∀ {n : ℕ} {f f' : ℝ → ℝ} {x₀ : ℝ}, ContDiff ℝ n f →
    ContDiff ℝ n f' → iteratedDeriv n f = iteratedDeriv n f' → f =ᶠ[𝓝 x₀] f' → f = f'
  | 0, f, f', _, _, _, h, _ => by simpa using h
  | n + 1, f, f', x₀, hf, hf', h, he => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ'] at h
    rw [Nat.cast_succ, contDiff_succ_iff_deriv] at hf hf'
    have hd := eq_of_iteratedDeriv_eq hf.2.2 hf'.2.2 h he.deriv
    exact funext fun x ↦ isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ hf.1.differentiableOn
      hf'.1.differentiableOn (fun y _ ↦ congrFun hd y) (mem_univ x₀) he.self_of_nhds (mem_univ x)

section Cutoff

variable {a' a b b' : C(P, ℝ)} (ha : ∀ s, a' s < a s) (hb : ∀ s, b s < b' s)
include ha hb

/-- The cut-off is smooth along fibres. -/
theorem isSmoothAlongFibres_windowCutoff :
    IsSmoothAlongFibres (windowCutoff a' a b b') univ :=
  IsSmoothAlongFibres.of_contDiff_param
    (g := fun w : ℝ × (ℝ × ℝ) × ℝ × ℝ ↦ smoothTransition ((w.1 - w.2.1.1) * w.2.1.2) *
      smoothTransition ((w.2.2.1 - w.1) * w.2.2.2))
    ((smoothTransition.contDiff.comp (by fun_prop)).mul
      (smoothTransition.contDiff.comp (by fun_prop)))
    (φ := fun s ↦ ((a' s, (a s - a' s)⁻¹), b' s, (b' s - b s)⁻¹))
    ((a'.continuous.prodMk ((a.continuous.sub a'.continuous).inv₀
      fun s ↦ (sub_pos.2 (ha s)).ne')).prodMk (b'.continuous.prodMk
        ((b'.continuous.sub b.continuous).inv₀ fun s ↦ (sub_pos.2 (hb s)).ne'))) univ

/-- The cut-off is one between the two times. -/
theorem windowCutoff_eq_one {x : ℝ} {s : P} (hx : x ∈ Icc (a s) (b s)) :
    windowCutoff a' a b b' (x, s) = 1 := by
  rw [windowCutoff, smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, one_mul]
  · rw [← div_eq_mul_inv, one_le_div (sub_pos.2 (hb s))]
    linarith [hx.2]
  · rw [← div_eq_mul_inv, one_le_div (sub_pos.2 (ha s))]
    linarith [hx.1]

/-- The cut-off vanishes outside the two further times. -/
theorem windowCutoff_eq_zero {x : ℝ} {s : P} (hx : x ∉ Ioo (a' s) (b' s)) :
    windowCutoff a' a b b' (x, s) = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with hx | hx
  · rw [windowCutoff, smoothTransition.zero_of_nonpos, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (inv_nonneg.2 (sub_pos.2 (ha s)).le)
  · rw [windowCutoff, smoothTransition.zero_of_nonpos
      (x := (b' s - x) * (b' s - b s)⁻¹), mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (inv_nonneg.2 (sub_pos.2 (hb s)).le)

variable (hμ : IsSmoothAlongFibres μ univ) (c : C(P, ℝ))
include hμ

/-- The correction of the third derivative is smooth along fibres. -/
theorem isSmoothAlongFibres_correction : IsSmoothAlongFibres (fun w : ℝ × P ↦
    (1 - windowCutoff a' a b b' w) * (1 - iteratedDeriv 3 (fun x ↦ μ (x, w.2)) w.1)) univ :=
  ((isSmoothAlongFibres_windowCutoff ha hb).prodMk
    (isSmoothAlongFibres_iteratedDeriv hμ 3)).comp_contDiff
      (g := fun w : ℝ × ℝ ↦ (1 - w.1) * (1 - w.2)) (by fun_prop) isOpen_univ

/-- The extension is smooth along fibres. -/
theorem isSmoothAlongFibres_thirdExtension :
    IsSmoothAlongFibres (thirdExtension μ a' a c b b') univ :=
  hμ.add (isSmoothAlongFibres_primitiveFrom c (isSmoothAlongFibres_primitiveFrom c
    (isSmoothAlongFibres_primitiveFrom c (isSmoothAlongFibres_correction ha hb hμ))))

/-- The third derivative of the extension. -/
theorem iteratedDeriv_thirdExtension (z : ℝ × P) :
    iteratedDeriv 3 (fun x ↦ thirdExtension μ a' a c b b' (x, z.2)) z.1 =
      windowCutoff a' a b b' z * iteratedDeriv 3 (fun x ↦ μ (x, z.2)) z.1 +
        (1 - windowCutoff a' a b b' z) := by
  set h : ℝ × P → ℝ := fun w ↦
    (1 - windowCutoff a' a b b' w) * (1 - iteratedDeriv 3 (fun x ↦ μ (x, w.2)) w.1) with hh
  have h₀ := isSmoothAlongFibres_correction ha hb hμ
  have h₁ := isSmoothAlongFibres_primitiveFrom c h₀
  have h₂ := isSmoothAlongFibres_primitiveFrom c h₁
  have h₃ := isSmoothAlongFibres_primitiveFrom c h₂
  have hd : ∀ {g : ℝ × P → ℝ}, IsSmoothAlongFibres g univ →
      deriv (fun x ↦ primitiveFrom c g (x, z.2)) = fun x ↦ g (x, z.2) := fun hg ↦
    funext fun x ↦ (hasDerivAt_primitiveFrom c hg (x, z.2)).deriv
  show iteratedDeriv 3
    ((fun x ↦ μ (x, z.2)) + fun x ↦
      primitiveFrom c (primitiveFrom c (primitiveFrom c h)) (x, z.2)) z.1 = _
  rw [iteratedDeriv_add ((hμ.1 z trivial).of_le (WithTop.coe_le_coe.2 le_top))
    ((h₃.1 z trivial).of_le (WithTop.coe_le_coe.2 le_top))]
  have e : iteratedDeriv 3
      (fun x ↦ primitiveFrom c (primitiveFrom c (primitiveFrom c h)) (x, z.2)) z.1 = h z := by
    rw [iteratedDeriv_succ', hd h₂, iteratedDeriv_succ', hd h₁, iteratedDeriv_succ', hd h₀,
      iteratedDeriv_zero]
  rw [e, hh]
  ring

/-- The extension has a positive third derivative when the function has one. -/
theorem hasPositiveThird_thirdExtension {s : P} (h : HasPositiveThird fun x ↦ μ (x, s)) :
    HasPositiveThird fun x ↦ thirdExtension μ a' a c b b' (x, s) := fun x ↦ by
  rw [iteratedDeriv_thirdExtension ha hb hμ c (x, s)]
  have h₁ : windowCutoff a' a b b' (x, s) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩
  have h₂ := (convex_Ioi (0 : ℝ)) (show (0 : ℝ) < iteratedDeriv 3 (fun y ↦ μ (y, s)) x from h x)
    (show (0 : ℝ) < 1 from one_pos) h₁.1 (sub_nonneg.2 h₁.2) (add_sub_cancel _ _)
  simpa using h₂

omit hμ in
/-- The extension is the function between the two times. -/
theorem thirdExtension_eq_of_mem {x : ℝ} {s : P} (hc : c s ∈ Icc (a s) (b s))
    (hx : x ∈ Icc (a s) (b s)) : thirdExtension μ a' a c b b' (x, s) = μ (x, s) := by
  refine add_eq_left.2 (primitiveFrom_eq_zero c hc (fun y hy ↦ primitiveFrom_eq_zero c hc
    (fun y hy ↦ primitiveFrom_eq_zero c hc (fun y hy ↦ ?_) hy) hy) hx)
  simp [windowCutoff_eq_one ha hb hy]

/-- The extension depends only on the function between the further times. -/
theorem thirdExtension_congr {Q : Type*} [TopologicalSpace Q] {μ₂ : ℝ × Q → ℝ}
    (hμ₂ : IsSmoothAlongFibres μ₂ univ) {a₂' a₂ c₂ b₂ b₂' : C(Q, ℝ)} (ha₂ : ∀ t, a₂' t < a₂ t)
    (hb₂ : ∀ t, b₂ t < b₂' t) {s : P} {t : Q}
    (e₁ : a₂' t = a' s) (e₂ : a₂ t = a s) (e₃ : c₂ t = c s) (e₄ : b₂ t = b s) (e₅ : b₂' t = b' s)
    (hc : c s ∈ Ioo (a s) (b s)) (hμμ₂ : EqOn (fun x ↦ μ₂ (x, t)) (fun x ↦ μ (x, s))
      (Ioo (a' s) (b' s))) :
    (fun x ↦ thirdExtension μ₂ a₂' a₂ c₂ b₂ b₂' (x, t)) =
      fun x ↦ thirdExtension μ a' a c b b' (x, s) := by
  have hsm := isSmoothAlongFibres_thirdExtension ha hb hμ c
  have hsm₂ := isSmoothAlongFibres_thirdExtension ha₂ hb₂ hμ₂ c₂
  refine eq_of_iteratedDeriv_eq (n := 3) (x₀ := c s)
    (contDiff_iff_contDiffAt.2 fun x ↦
      (hsm₂.1 (x, t) trivial).of_le (WithTop.coe_le_coe.2 le_top))
    (contDiff_iff_contDiffAt.2 fun x ↦ (hsm.1 (x, s) trivial).of_le (WithTop.coe_le_coe.2 le_top))
    (funext fun x ↦ ?_) ?_
  · rw [iteratedDeriv_thirdExtension ha₂ hb₂ hμ₂ c₂ (x, t),
      iteratedDeriv_thirdExtension ha hb hμ c (x, s)]
    have hcut : windowCutoff a₂' a₂ b₂ b₂' (x, t) = windowCutoff a' a b b' (x, s) := by
      simp only [windowCutoff, e₁, e₂, e₄, e₅]
    rw [hcut]
    by_cases hx : x ∈ Ioo (a' s) (b' s)
    · congr 2
      exact ((hμμ₂.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).iteratedDeriv_eq 3 :)
    · simp [windowCutoff_eq_zero ha hb hx]
  · filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx
    rw [thirdExtension_eq_of_mem ha hb c (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hx),
      thirdExtension_eq_of_mem ha₂ hb₂ c₂ (by rw [e₂, e₃, e₄]; exact Ioo_subset_Icc_self hc)
        (by rw [e₂, e₄]; exact Ioo_subset_Icc_self hx)]
    exact hμμ₂ ⟨(ha s).trans hx.1, hx.2.trans (hb s)⟩

end Cutoff

namespace BirthChart

variable {m m' : ℕ} {k k' : Fin 2 → ℕ} {a b : SimplexCategory} {ε : ℝ}
  {σ : StructuredFamily (fieldStructure labelType) m k a} (C : BirthChart ε σ)

/-- The first time of the fold at the fraction `θ` of the first interval of the last time. -/
def lowerPoint (θ : ℝ) (h₀ : 0 < θ) (h₁ : θ < 1) : C(Canon.TopologicalSimplex a.len, ℝ) :=
  ⟨levelPoint C.profile C.foldSet (lowerLevel C.grid θ),
    C.isStarFold.continuous_levelPoint C.smooth (isLevel_lowerLevel h₀ h₁)
      (lowerLevel C.grid θ).continuous⟩

/-- The first time of the fold at the fraction `θ`, from above, of the last interval of the last
time. -/
def upperPoint (θ : ℝ) (h₀ : 0 < θ) (h₁ : θ < 1) : C(Canon.TopologicalSimplex a.len, ℝ) :=
  ⟨levelPoint C.profile C.foldSet (upperLevel C.grid θ),
    C.isStarFold.continuous_levelPoint C.smooth (isLevel_upperLevel h₀ h₁)
      (upperLevel C.grid θ).continuous⟩

/-- The points at lower fractions come first. -/
theorem lowerPoint_lt {θ θ' : ℝ} {h₀ : 0 < θ} {h₁ : θ < 1} {h₀' : 0 < θ'} {h₁' : θ' < 1}
    (h : θ < θ') (s : Canon.TopologicalSimplex a.len) :
    C.lowerPoint θ h₀ h₁ s < C.lowerPoint θ' h₀' h₁' s := by
  obtain ⟨hx, ex⟩ := C.isStarFold.levelPoint_spec (isLevel_lowerLevel h₀ h₁) s
  refine (C.isStarFold.lt_levelPoint_iff C.smooth (isLevel_lowerLevel h₀' h₁') hx).1 ?_
  rw [ex]
  have := C.grid.lo_lt_hi 1 0 s
  simp only [lowerLevel, ContinuousMap.coe_mk]
  nlinarith

/-- From above, the points at lower fractions come last. -/
theorem upperPoint_lt {θ θ' : ℝ} {h₀ : 0 < θ} {h₁ : θ < 1} {h₀' : 0 < θ'} {h₁' : θ' < 1}
    (h : θ < θ') (s : Canon.TopologicalSimplex a.len) :
    C.upperPoint θ' h₀' h₁' s < C.upperPoint θ h₀ h₁ s := by
  obtain ⟨hx, ex⟩ := C.isStarFold.levelPoint_spec (isLevel_upperLevel h₀' h₁') s
  refine (C.isStarFold.lt_levelPoint_iff C.smooth (isLevel_upperLevel h₀ h₁) hx).1 ?_
  rw [ex]
  have := C.grid.lo_lt_hi 1 (Fin.last _) s
  simp only [upperLevel, ContinuousMap.coe_mk]
  nlinarith

/-- The lower points come before the upper ones. -/
theorem lowerPoint_lt_upperPoint {θ θ' : ℝ} {h₀ : 0 < θ} {h₁ : θ < 1} {h₀' : 0 < θ'}
    {h₁' : θ' < 1} (h : θ + θ' < 1) (s : Canon.TopologicalSimplex a.len) :
    C.lowerPoint θ h₀ h₁ s < C.upperPoint θ' h₀' h₁' s := by
  obtain ⟨hx, ex⟩ := C.isStarFold.levelPoint_spec (isLevel_lowerLevel h₀ h₁) s
  refine (C.isStarFold.lt_levelPoint_iff C.smooth (isLevel_upperLevel h₀' h₁') hx).1 ?_
  rw [ex]
  have := C.grid.lo_lt_hi 1 0 s
  have := C.grid.monotone_lo 1 s (Fin.zero_le (Fin.last (k 1)))
  have := C.grid.monotone_hi 1 s (Fin.zero_le (Fin.last (k 1)))
  simp only [lowerLevel, upperLevel, ContinuousMap.coe_mk]
  nlinarith

/-- The profile with the third derivative cut off between the levels at one twelfth and one
eighth, integrated from the centre: it depends only on the fold. -/
def extendedProfile : ℝ × Canon.TopologicalSimplex a.len → ℝ :=
  thirdExtension C.profile (C.lowerPoint (1 / 12) (by norm_num) (by norm_num))
    (C.lowerPoint (1 / 8) (by norm_num) (by norm_num)) ⟨C.centre, C.continuous_centre⟩
    (C.upperPoint (1 / 8) (by norm_num) (by norm_num))
    (C.upperPoint (1 / 12) (by norm_num) (by norm_num))

/-- The extended profile is smooth along fibres. -/
theorem isSmoothAlongFibres_extendedProfile : IsSmoothAlongFibres C.extendedProfile univ :=
  isSmoothAlongFibres_thirdExtension (C.lowerPoint_lt (by norm_num)) (C.upperPoint_lt (by norm_num))
    C.smooth _

/-- The extended profile has positive third derivative. -/
theorem hasPositiveThird_extendedProfile (s : Canon.TopologicalSimplex a.len) :
    HasPositiveThird fun x ↦ C.extendedProfile (x, s) :=
  hasPositiveThird_thirdExtension (C.lowerPoint_lt (by norm_num)) (C.upperPoint_lt (by norm_num))
    C.smooth _ (C.third s)

/-- The centre lies between the levels at one eighth. -/
theorem centre_mem_Ioo (s : Canon.TopologicalSimplex a.len) :
    C.centre s ∈ Ioo (C.lowerPoint (1 / 8) (by norm_num) (by norm_num) s)
      (C.upperPoint (1 / 8) (by norm_num) (by norm_num) s) :=
  ⟨C.lowerPoint_lt (θ' := 1 / 2) (h₀' := by norm_num) (h₁' := by norm_num) (by norm_num) s,
    C.lowerPoint_lt_upperPoint (θ := 1 / 2) (h₀ := by norm_num) (h₁ := by norm_num)
      (by norm_num) s⟩

/-- Near the closed span between the levels at one sixth the extended profile is the profile, so
it has the same derivatives there. -/
theorem extendedProfile_eventuallyEq {x : ℝ} {s : Canon.TopologicalSimplex a.len}
    (hx : x ∈ Icc (C.lowerPoint (1 / 6) (by norm_num) (by norm_num) s)
      (C.upperPoint (1 / 6) (by norm_num) (by norm_num) s)) :
    (fun y ↦ C.extendedProfile (y, s)) =ᶠ[𝓝 x] fun y ↦ C.profile (y, s) := by
  filter_upwards [Icc_mem_nhds
    ((C.lowerPoint_lt (θ := 1 / 8) (h₀ := by norm_num) (h₁ := by norm_num) (by norm_num) s).trans_le
      hx.1)
    (hx.2.trans_lt (C.upperPoint_lt (θ := 1 / 8) (h₀ := by norm_num) (h₁ := by norm_num)
      (by norm_num) s))] with y hy
  exact thirdExtension_eq_of_mem (C.lowerPoint_lt (by norm_num)) (C.upperPoint_lt (by norm_num))
    _ (Ioo_subset_Icc_self (C.centre_mem_Ioo s)) hy

/-- Charts with one fold at two parameters have one extended profile there. -/
theorem extendedProfile_congr {σ' : StructuredFamily (fieldStructure labelType) m' k' b}
    (C' : BirthChart ε σ') {s : Canon.TopologicalSimplex a.len}
    {t : Canon.TopologicalSimplex b.len} (hlo : C'.grid.lo 1 0 t = C.grid.lo 1 0 s)
    (hhi : C'.grid.hi 1 0 t = C.grid.hi 1 0 s)
    (hlo' : C'.grid.lo 1 (Fin.last _) t = C.grid.lo 1 (Fin.last _) s)
    (hhi' : C'.grid.hi 1 (Fin.last _) t = C.grid.hi 1 (Fin.last _) s)
    (hset : C'.foldSet t = C.foldSet s)
    (hμ : ∀ x ∈ C.foldSet s, C'.profile (x, t) = C.profile (x, s)) :
    (fun x ↦ C'.extendedProfile (x, t)) = fun x ↦ C.extendedProfile (x, s) := by
  have key : ∀ (v : Canon.TopologicalSimplex a.len → ℝ) (w : Canon.TopologicalSimplex b.len → ℝ),
      w t = v s → levelPoint C'.profile C'.foldSet w t = levelPoint C.profile C.foldSet v s := by
    intro v w e
    refine congrArg sSup (Set.ext fun x ↦ ?_)
    rw [mem_ofPred_eq, mem_ofPred_eq, hset, e]
    exact and_congr_right fun hx ↦ by rw [hμ x hx]
  have hlow : ∀ θ, lowerLevel C'.grid θ t = lowerLevel C.grid θ s := fun θ ↦ by
    simp [lowerLevel, hlo, hhi]
  have hup : ∀ θ, upperLevel C'.grid θ t = upperLevel C.grid θ s := fun θ ↦ by
    simp [upperLevel, hlo', hhi']
  refine thirdExtension_congr (C.lowerPoint_lt (by norm_num)) (C.upperPoint_lt (by norm_num))
    C.smooth ⟨C.centre, C.continuous_centre⟩ C'.smooth (C'.lowerPoint_lt (by norm_num))
    (C'.upperPoint_lt (by norm_num)) (key _ _ (hlow _)) (key _ _ (hlow _)) (key _ _ (hlow _))
    (key _ _ (hup _)) (key _ _ (hup _)) (C.centre_mem_Ioo s) fun x hx ↦ hμ x ?_
  obtain ⟨p, q, -, hI, -, -, -⟩ := C.isStarFold.exists_eq_Ioo C.smooth s
  have h₀ : C.lowerPoint (1 / 12) (by norm_num) (by norm_num) s ∈ Ioo p q :=
    hI ▸ (C.isStarFold.levelPoint_spec (isLevel_lowerLevel (by norm_num) (by norm_num)) s).1
  have h₁ : C.upperPoint (1 / 12) (by norm_num) (by norm_num) s ∈ Ioo p q :=
    hI ▸ (C.isStarFold.levelPoint_spec (isLevel_upperLevel (by norm_num) (by norm_num)) s).1
  rw [hI]
  exact ⟨h₀.1.trans hx.1, hx.2.trans h₁.2⟩

end BirthChart

end CobordismLow.Sites
