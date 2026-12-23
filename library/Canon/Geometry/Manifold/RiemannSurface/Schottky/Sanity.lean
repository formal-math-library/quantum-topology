import Canon.Geometry.Manifold.RiemannSurface.Schottky
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Complex Set Filter TopologicalRecursion
open scoped Real Manifold

namespace RiemannSurface

/-- The unit circle `t ↦ e^{2πit}` is a simple loop in `ℂ`. -/
theorem isSimpleLoop_circle : IsSimpleLoop (fun t : ℝ => cexp (2 * π * I * t)) where
  periodic t := by
    simp only [ofReal_add, ofReal_one, mul_add, mul_one, Complex.exp_add, exp_two_pi_mul_I]
  contMDiff :=
    contMDiff_iff_contDiff.2 ((contDiff_const.mul ofRealCLM.contDiff).cexp)
  injOn s hs t ht h := by
    dsimp only at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have h0 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have h2 : (s : ℂ) = t + n := mul_left_cancel₀ h0 (by linear_combination hn)
    have h3 : s = t + n := by exact_mod_cast h2
    have h4 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h5 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
    have h6 : n = 0 := by
      have : n < 1 := by exact_mod_cast h4
      have : -1 < n := by exact_mod_cast h5
      omega
    simpa [h6] using h3

/-- A constant map is not a simple loop: it is not injective on `[0, 1)`. -/
theorem not_isSimpleLoop_const : ¬ IsSimpleLoop (fun _ : ℝ => (0 : ℂ)) := fun h => by
  have := h.injOn (show (0 : ℝ) ∈ Ico 0 1 by norm_num) (show (1 / 2 : ℝ) ∈ Ico 0 1 by norm_num)
    rfl
  norm_num at this

/-- The real axis crosses the imaginary axis positively at `0` (complex orientation). -/
theorem isPositiveCrossing_ofReal_mul_I :
    IsPositiveCrossing (fun s : ℝ => (s : ℂ)) (fun t : ℝ => (t : ℂ) * I) 0 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) (1 * I) 0 := h1.mul_const I
  refine ⟨by simp, ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]
  rw [h1.deriv, h2.deriv]
  simp

/-- The imaginary axis does not cross the real axis positively at `0`: the order matters. -/
theorem not_isPositiveCrossing_mul_I_ofReal :
    ¬ IsPositiveCrossing (fun t : ℝ => (t : ℂ) * I) (fun s : ℝ => (s : ℂ)) 0 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) (1 * I) 0 := h1.mul_const I
  rintro ⟨-, h⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
  rw [h2.deriv, h1.deriv] at h
  norm_num at h

/-- Exchanging the `A`- and `B`-loops of a canonical system in genus `g ≥ 1` does not give a
canonical system (`B_i · A_i = -1`). -/
theorem IsCanonicalLoopSystem.not_swap {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {g : ℕ} {A B : Fin g → ℝ → X} (h : IsCanonicalLoopSystem A B) (i : Fin g) :
    ¬ IsCanonicalLoopSystem B A := fun h' => by
  obtain ⟨s, t, hst⟩ := h.exists_crossing i
  have p1 := (h.isPositiveCrossing i s t hst).2
  have p2 := (h'.isPositiveCrossing i t s hst.symm).2
  rw [hst] at p1
  generalize deriv (extChartAt 𝓘(ℂ) (B i t) ∘ A i) s = a at p1 p2
  generalize deriv (extChartAt 𝓘(ℂ) (B i t) ∘ B i) t = b at p1 p2
  have : (starRingEnd ℂ b * a).im = -(starRingEnd ℂ a * b).im := by
    simp only [mul_im, conj_re, conj_im]; ring
  linarith

/-- A system of two handles whose two `A`-loops coincide is not canonical. -/
theorem not_isCanonicalLoopSystem_of_cycleA_eq {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {A B : Fin 2 → ℝ → X} (hA : A 0 = A 1) : ¬ IsCanonicalLoopSystem A B :=
  fun h => (h.disjoint_A_A 0 1 (by decide)).ne_of_mem (mem_range_self 0) ⟨0, by rw [hA]⟩ rfl

/-- The period matrix of a marked surface is the source's `τ_ij = ∮_{B_i} ω_j`. -/
theorem MarkedRiemannSurface.periodMatrix_apply {g : ℕ} (S : MarkedRiemannSurface g)
    (i j : Fin g) : S.periodMatrix i j = integralAlong (S.form j) (S.cycleB i) := by
  have h1 : (Matrix.of fun i j => integralAlong (S.form j) (S.cycleA i)) = 1 := by
    ext i j
    simp [S.integralAlong_cycleA, Matrix.one_apply]
  rw [MarkedRiemannSurface.periodMatrix, RiemannSurface.periodMatrix, h1, inv_one, mul_one,
    Matrix.of_apply]

/-- The normalized holomorphic forms of a marked surface are nonzero. -/
theorem MarkedRiemannSurface.form_ne_zero {g : ℕ} (S : MarkedRiemannSurface g) (i : Fin g) :
    S.form i ≠ 0 := by
  intro h
  have := S.integralAlong_cycleA i i
  rw [h] at this
  simp [integralAlong] at this

/-- Membership in the Schottky locus in the source's terms: `τ` is in the Siegel upper half space
and `τ_ij = ∮_{B_i} ω_j` for some marked compact Riemann surface of genus `g`. -/
theorem mem_schottkyLocus_iff {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    τ ∈ schottkyLocus g ↔ τ.IsSymm ∧ (τ.map im).PosDef ∧
      ∃ S : MarkedRiemannSurface g, ∀ i j, integralAlong (S.form j) (S.cycleB i) = τ i j := by
  change (τ.IsSymm ∧ (τ.map im).PosDef ∧ ∃ S : MarkedRiemannSurface g, S.periodMatrix = τ) ↔ _
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun S => ?_
  constructor
  · rintro rfl i j
    exact (S.periodMatrix_apply i j).symm
  · intro h
    ext i j
    rw [S.periodMatrix_apply, h]

/-- Relabelling the handles: the Schottky locus is stable under `τ ↦ (τ_{e i, e j})`. -/
theorem submatrix_mem_schottkyLocus {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ schottkyLocus g) (e : Fin g ≃ Fin g) : τ.submatrix e e ∈ schottkyLocus g := by
  rw [mem_schottkyLocus_iff] at hτ ⊢
  obtain ⟨hs, hp, S, hS⟩ := hτ
  refine ⟨hs.submatrix e, ?_, ?_⟩
  · have := hp.submatrix e.injective
    rwa [Matrix.submatrix_map] at this
  · let h := S.isCanonicalLoopSystem
    let T : MarkedRiemannSurface g :=
      { Carrier := S.Carrier
        cycleA := fun i => S.cycleA (e i)
        cycleB := fun i => S.cycleB (e i)
        isCanonicalLoopSystem :=
          { isSimpleLoop_A := fun i => h.isSimpleLoop_A (e i)
            isSimpleLoop_B := fun i => h.isSimpleLoop_B (e i)
            disjoint_A_A := fun i j hij => h.disjoint_A_A (e i) (e j) (e.injective.ne hij)
            disjoint_B_B := fun i j hij => h.disjoint_B_B (e i) (e j) (e.injective.ne hij)
            disjoint_A_B := fun i j hij => h.disjoint_A_B (e i) (e j) (e.injective.ne hij)
            exists_crossing := fun i => h.exists_crossing (e i)
            crossing_unique := fun i => h.crossing_unique (e i)
            isPositiveCrossing := fun i => h.isPositiveCrossing (e i) }
        form := fun j => S.form (e j)
        isFirstKind_form := fun j => S.isFirstKind_form (e j)
        exists_eventuallyEq_sum := fun η hη => by
          obtain ⟨c, hc⟩ := S.exists_eventuallyEq_sum η hη
          refine ⟨fun j => c (e j), hc.mono fun p hp => ?_⟩
          rw [hp]
          exact (e.sum_comp fun j => c j * S.form j p).symm
        integralAlong_cycleA := fun i j => by
          show integralAlong (S.form (e j)) (S.cycleA (e i)) = _
          rw [S.integralAlong_cycleA]
          simp }
    exact ⟨T, fun i j => hS (e i) (e j)⟩

end RiemannSurface

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.RiemannSurface.Schottky

open Topology
open scoped ContDiff

/-- The square torus `ℂ / (ℤ + ℤ i)`. -/
def SquareTorus : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

instance : TopologicalSpace SquareTorus :=
  inferInstanceAs (TopologicalSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
instance : CompactSpace SquareTorus :=
  inferInstanceAs (CompactSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
instance : ConnectedSpace SquareTorus :=
  inferInstanceAs (ConnectedSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
instance : T2Space SquareTorus :=
  inferInstanceAs (T2Space (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

/-- The projection `ℂ → ℂ / (ℤ + ℤ i)`. -/
def proj (w : ℂ) : SquareTorus := ((w.re : AddCircle (1 : ℝ)), (w.im : AddCircle (1 : ℝ)))

theorem continuous_proj : Continuous proj :=
  ((AddCircle.continuous_mk' 1).comp continuous_re).prodMk
    ((AddCircle.continuous_mk' 1).comp continuous_im)

/-- The translation chart cut along `re = a`, `im = b`: the inverse of the projection on the open
square `(a, a + 1) × (b, b + 1)`. -/
def cutChart (a b : ℝ) : OpenPartialHomeomorph SquareTorus ℂ :=
  ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm.prod
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) b).symm).transHomeomorph
    equivRealProdCLM.symm.toHomeomorph

theorem cutChart_symm_apply (a b : ℝ) (z : ℂ) : (cutChart a b).symm z = proj z := rfl

theorem cutChart_source (a b : ℝ) :
    (cutChart a b).source = {(a : AddCircle (1 : ℝ))}ᶜ ×ˢ {(b : AddCircle (1 : ℝ))}ᶜ := rfl

/-- Away from the cut, the inverse of the projection `ℝ → AddCircle 1` is locally a translation
by an integer. -/
theorem eventually_equivIco_coe (a w₀ : ℝ) (h : (w₀ : AddCircle (1 : ℝ)) ≠ a) :
    ∃ k : ℤ, ∀ᶠ w : ℝ in 𝓝 w₀,
      (AddCircle.equivIco (1 : ℝ) a (w : AddCircle (1 : ℝ)) : ℝ) = w + k := by
  set v : ℝ := ↑(AddCircle.equivIco (1 : ℝ) a (w₀ : AddCircle (1 : ℝ))) with hv
  have hvI : v ∈ Ico a (a + 1) := (AddCircle.equivIco (1 : ℝ) a (w₀ : AddCircle (1 : ℝ))).2
  have hvw : (v : AddCircle (1 : ℝ)) = w₀ := (AddCircle.equivIco (1 : ℝ) a).symm_apply_apply _
  have hva : v ≠ a := by
    rintro hva
    exact h (by rw [← hvw, hva])
  have hvI' : v ∈ Ioo a (a + 1) := ⟨lt_of_le_of_ne hvI.1 (Ne.symm hva), hvI.2⟩
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
    (show ((v - w₀ : ℝ) : AddCircle (1 : ℝ)) = 0 by rw [AddCircle.coe_sub, hvw, sub_self])
  refine ⟨n, ?_⟩
  have hw : v = w₀ + n := by simp only [zsmul_eq_mul, mul_one] at hn; linarith
  have hev : ∀ᶠ w : ℝ in 𝓝 w₀, w + (n : ℝ) ∈ Ioo a (a + 1) :=
    ((continuous_id.add continuous_const).tendsto w₀).eventually
      (isOpen_Ioo.mem_nhds (by simpa [hw] using hvI'))
  filter_upwards [hev] with w hw'
  have : ((w + n : ℝ) : AddCircle (1 : ℝ)) = w := by
    rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
    exact ⟨n, by simp⟩
  rw [← this, AddCircle.equivIco_coe_eq (Ioo_subset_Ico_self hw')]

/-- Every chart is locally a translation `w ↦ w + c` after the projection. -/
theorem eventually_cutChart_proj (a b : ℝ) (w₀ : ℂ) (h : proj w₀ ∈ (cutChart a b).source) :
    ∃ c : ℂ, ∀ᶠ w in 𝓝 w₀, cutChart a b (proj w) = w + c := by
  rw [cutChart_source] at h
  obtain ⟨k, hk⟩ := eventually_equivIco_coe a w₀.re h.1
  obtain ⟨l, hl⟩ := eventually_equivIco_coe b w₀.im h.2
  refine ⟨k + l * I, ?_⟩
  filter_upwards [continuous_re.continuousAt.eventually hk,
    continuous_im.continuousAt.eventually hl] with w hwk hwl
  change equivRealProdCLM.symm ((AddCircle.equivIco (1 : ℝ) a w.re : ℝ),
    (AddCircle.equivIco (1 : ℝ) b w.im : ℝ)) = _
  rw [hwk, hwl, equivRealProdCLM_symm_apply]
  apply Complex.ext <;> simp

/-- The representative of a point of `AddCircle 1` in `[0, 1)`. -/
def rep (x : AddCircle (1 : ℝ)) : ℝ := AddCircle.equivIco (1 : ℝ) 0 x

theorem coe_rep_add_half_ne (x : AddCircle (1 : ℝ)) :
    x ≠ ((rep x + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  intro h
  have hx : ((rep x : ℝ) : AddCircle (1 : ℝ)) = x :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply _
  rw [AddCircle.coe_add, hx, left_eq_add,
    AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num)] at h
  norm_num at h

/-- The translation atlas of the square torus. -/
instance : ChartedSpace ℂ SquareTorus where
  atlas := range fun ab : ℝ × ℝ => cutChart ab.1 ab.2
  chartAt := fun p => cutChart (rep p.1 + 1 / 2) (rep p.2 + 1 / 2)
  mem_chart_source := fun p => ⟨coe_rep_add_half_ne p.1, coe_rep_add_half_ne p.2⟩
  chart_mem_atlas _ := ⟨(_, _), rfl⟩

theorem chartAt_eq (p : SquareTorus) :
    chartAt ℂ p = cutChart (rep p.1 + 1 / 2) (rep p.2 + 1 / 2) := rfl

/-- Near a point of its source, every chart composed with the projection is a translation. -/
theorem eventually_chartAt_proj (p : SquareTorus) (w₀ : ℂ) (h : proj w₀ ∈ (chartAt ℂ p).source) :
    ∃ c : ℂ, ∀ᶠ w in 𝓝 w₀, extChartAt 𝓘(ℂ) p (proj w) = w + c :=
  eventually_cutChart_proj _ _ w₀ h

theorem hasDerivAt_extChartAt_proj_comp {p : SquareTorus} {φ : ℝ → ℂ} {φ' : ℂ} {s : ℝ}
    (hφ : HasDerivAt φ φ' s) (hs : proj (φ s) ∈ (chartAt ℂ p).source) :
    HasDerivAt (extChartAt 𝓘(ℂ) p ∘ (proj ∘ φ)) φ' s := by
  obtain ⟨c, hc⟩ := eventually_chartAt_proj p (φ s) hs
  refine (hφ.add_const c).congr_of_eventuallyEq ?_
  filter_upwards [hφ.continuousAt.eventually hc] with u hu
  exact hu

theorem contMDiff_proj_comp {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (proj ∘ φ) := by
  intro s
  rw [contMDiffAt_iff]
  refine ⟨(continuous_proj.comp hφ.continuous).continuousAt, ?_⟩
  obtain ⟨c, hc⟩ := eventually_chartAt_proj (proj (φ s)) (φ s) (mem_chart_source ℂ _)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, modelWithCornersSelf_coe, range_id, id]
  refine ContDiffAt.contDiffWithinAt
    ((hφ.contDiffAt.add (contDiffAt_const (c := c))).congr_of_eventuallyEq ?_)
  filter_upwards [hφ.continuous.continuousAt.eventually hc] with u hu
  exact hu

theorem proj_ofReal_add_one (t : ℝ) : proj ((t + 1 : ℝ) : ℂ) = proj (t : ℂ) := by
  refine Prod.ext ?_ rfl
  simp only [proj, ofReal_re, AddCircle.coe_add, AddCircle.coe_period, add_zero]

theorem proj_ofReal_add_one_mul_I (t : ℝ) :
    proj (((t + 1 : ℝ) : ℂ) * I) = proj ((t : ℂ) * I) := by
  refine Prod.ext ?_ ?_
  · simp [proj]
  · simp only [proj, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero,
      AddCircle.coe_add, AddCircle.coe_period]

theorem coe_injOn_Ico : InjOn (fun t : ℝ => (t : AddCircle (1 : ℝ))) (Ico 0 1) :=
  fun s hs t ht h => (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using hs)
    (by simpa using ht)).1 h

/-- The `A`-cycle `t ↦ [t]` of the square torus. -/
def cycleA : Fin 1 → ℝ → SquareTorus := fun _ t => proj (t : ℂ)

/-- The `B`-cycle `t ↦ [t i]` of the square torus. -/
def cycleB : Fin 1 → ℝ → SquareTorus := fun _ t => proj ((t : ℂ) * I)

theorem cycleA_eq_cycleB {i : Fin 1} {s t : ℝ} (h : cycleA i s = cycleB i t) :
    cycleA i s = cycleA i 0 := by
  have h1 := congrArg Prod.fst h
  simp only [cycleA, cycleB, proj, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
    mul_one, sub_self] at h1
  exact Prod.ext (by simpa [cycleA, proj] using h1) rfl

/-- The square torus is a Riemann surface: its transition maps are locally translations. -/
instance : IsManifold 𝓘(ℂ) ω SquareTorus := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨a, b⟩, rfl⟩ ⟨⟨a', b'⟩, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  intro z hz
  obtain ⟨c, hc⟩ := eventually_cutChart_proj a' b' z hz.2
  refine ContDiffAt.contDiffWithinAt
    ((contDiffAt_id.add (contDiffAt_const (c := c))).congr_of_eventuallyEq ?_)
  filter_upwards [hc] with w hw
  exact hw

theorem deriv_extChartAt_comp_symm (p : SquareTorus) (z : ℂ) :
    deriv (extChartAt 𝓘(ℂ) ((extChartAt 𝓘(ℂ) p).symm z) ∘ (extChartAt 𝓘(ℂ) p).symm) z = 1 := by
  obtain ⟨c, hc⟩ := eventually_chartAt_proj (proj z) z (mem_chart_source ℂ _)
  have : HasDerivAt
      (extChartAt 𝓘(ℂ) ((extChartAt 𝓘(ℂ) p).symm z) ∘ (extChartAt 𝓘(ℂ) p).symm) 1 z :=
    ((hasDerivAt_id z).add_const c).congr_of_eventuallyEq (by
      filter_upwards [hc] with w hw
      exact hw)
  exact this.deriv

/-- In the translation atlas a one-form has coefficient `η ∘ proj` in every chart. -/
theorem chartCoeff_eq (η : SquareTorus → ℂ) (p : SquareTorus) : chartCoeff η p = η ∘ proj := by
  funext z
  simp only [chartCoeff, deriv_extChartAt_comp_symm, mul_one]
  rfl

/-- The holomorphic one-form `dz` of the square torus. -/
def formDz : Fin 1 → SquareTorus → ℂ := fun _ _ => 1

theorem isFirstKind_one : IsFirstKind (fun _ : SquareTorus => (1 : ℂ)) := by
  have h : ∀ p, chartCoeff (fun _ : SquareTorus => (1 : ℂ)) p = fun _ => 1 :=
    fun p => chartCoeff_eq _ p
  refine ⟨fun p => ?_, fun p => ?_⟩
  · rw [h]
    exact analyticAt_const.meromorphicAt
  · rw [h]
    exact analyticAt_const.meromorphicOrderAt_nonneg

theorem integralAlong_one_cycleA (i : Fin 1) :
    integralAlong (fun _ : SquareTorus => (1 : ℂ)) (cycleA i) = 1 := by
  have h : ∀ t : ℝ, deriv (extChartAt 𝓘(ℂ) (cycleA i t) ∘ cycleA i) t = 1 := fun t =>
    (hasDerivAt_extChartAt_proj_comp (φ := fun u : ℝ => (u : ℂ)) (hasDerivAt_id' t).ofReal_comp
      (mem_chart_source ℂ _)).deriv
  simp only [integralAlong, h, one_mul]
  simp

theorem tendsto_add_const_nhdsNE (w d : ℂ) : Tendsto (· + d) (𝓝[≠] w) (𝓝[≠] (w + d)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_add_const d).tendsto w).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun v hv => by simpa using hv)

theorem proj_add_sub {w w' : ℂ} (h : proj w = proj w') (v : ℂ) :
    proj (v + (w' - w)) = proj v := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [proj] at h1 h2
  refine Prod.ext ?_ ?_
  · simp only [proj, add_re, sub_re, AddCircle.coe_add, AddCircle.coe_sub, h1, sub_self, add_zero]
  · simp only [proj, add_im, sub_im, AddCircle.coe_add, AddCircle.coe_sub, h2, sub_self, add_zero]

theorem eq_of_eventuallyEq_nhdsNE {F g₁ g₂ : ℂ → ℂ} {v : ℂ} (h₁ : F =ᶠ[𝓝[≠] v] g₁)
    (h₂ : F =ᶠ[𝓝[≠] v] g₂) (c₁ : ContinuousAt g₁ v) (c₂ : ContinuousAt g₂ v) : g₁ v = g₂ v :=
  tendsto_nhds_unique (Tendsto.congr' h₁.symm (c₁.tendsto.mono_left nhdsWithin_le_nhds))
    (Tendsto.congr' h₂.symm (c₂.tendsto.mono_left nhdsWithin_le_nhds))

/-- Every holomorphic one-form on the square torus is a constant multiple of `dz` (up to the junk
values on a discrete set): its lift to `ℂ` extends to a doubly periodic entire function, which is
constant by Liouville's theorem. -/
theorem exists_eventuallyEq_const (η : SquareTorus → ℂ) (hη : IsFirstKind η) :
    ∃ c : ℂ, ∀ᶠ p in codiscrete SquareTorus, η p = c := by
  set F : ℂ → ℂ := η ∘ proj with hF
  have hFper : ∀ w w', proj w = proj w' → ∀ v, F (v + (w' - w)) = F v := fun w w' h v => by
    simp only [hF, Function.comp, proj_add_sub h v]
  have hloc : ∀ w, ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧ F =ᶠ[𝓝[≠] w] g := by
    intro w
    set z₀ := extChartAt 𝓘(ℂ) (proj w) (proj w)
    have hz₀ : proj z₀ = proj w := (chartAt ℂ (proj w)).left_inv (mem_chart_source ℂ _)
    have hm := hη.1 (proj w)
    have ho := hη.2 (proj w)
    rw [chartCoeff_eq] at hm ho
    obtain ⟨g, hg, hFg⟩ := hm.meromorphicOrderAt_nonneg_iff.1 ho
    refine ⟨fun v => g (v + (z₀ - w)), ?_, ?_⟩
    · have hg' : AnalyticAt ℂ g ((fun v => v + (z₀ - w)) w) := by
        simp only [add_sub_cancel]
        exact hg
      exact hg'.comp (f := fun v => v + (z₀ - w)) (by fun_prop)
    · have ht := tendsto_add_const_nhdsNE w (z₀ - w)
      rw [show w + (z₀ - w) = z₀ by ring] at ht
      filter_upwards [ht.eventually hFg] with v hv
      rw [← hFper w z₀ hz₀.symm v]
      exact hv
  choose g hg hFg using hloc
  set G : ℂ → ℂ := fun w => g w w with hG
  have hGw : ∀ w, G =ᶠ[𝓝 w] g w := by
    intro w
    have h1 : ∀ᶠ v in 𝓝 w, ∀ᶠ u in 𝓝 v, u ≠ w → F u = g w u :=
      (eventually_nhdsWithin_iff.1 (hFg w)).eventually_nhds
    have h2 : ∀ᶠ v in 𝓝 w, ContinuousAt (g w) v :=
      (hg w).eventually_analyticAt.mono fun v h => h.continuousAt
    filter_upwards [h1, h2] with v hv1 hv2
    by_cases hvw : v = w
    · subst hvw
      rfl
    · have h3 : F =ᶠ[𝓝[≠] v] g w := nhdsWithin_le_nhds (by
        filter_upwards [hv1, isOpen_compl_singleton.mem_nhds hvw] with u hu hu'
        exact hu hu')
      show g v v = g w v
      exact eq_of_eventuallyEq_nhdsNE (hFg v) h3 (hg v).continuousAt hv2
  have hGan : ∀ w, AnalyticAt ℂ G w := fun w => (hg w).congr (hGw w).symm
  have hGcont : Continuous G := continuous_iff_continuousAt.2 fun w => (hGan w).continuousAt
  have hFG : ∀ w, F =ᶠ[𝓝[≠] w] G := fun w =>
    (hFg w).trans ((hGw w).symm.filter_mono nhdsWithin_le_nhds)
  have hGper : ∀ w w', proj w = proj w' → G w = G w' := by
    intro w w' h
    have ht := tendsto_add_const_nhdsNE w (w' - w)
    rw [show w + (w' - w) = w' by ring] at ht
    have h3 : F =ᶠ[𝓝[≠] w] fun v => G (v + (w' - w)) := by
      filter_upwards [ht.eventually (hFG w')] with v hv
      rw [← hFper w w' h v]
      exact hv
    have := eq_of_eventuallyEq_nhdsNE (hFG w) h3 (hGan w).continuousAt
      (hGcont.comp (continuous_id.add continuous_const)).continuousAt
    simpa using this
  set K : Set ℂ := equivRealProdCLM.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image equivRealProdCLM.symm.continuous
  have hrange : range G ⊆ G '' K := by
    rintro _ ⟨w, rfl⟩
    refine ⟨equivRealProdCLM.symm (Int.fract w.re, Int.fract w.im),
      ⟨(Int.fract w.re, Int.fract w.im), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, rfl⟩, hGper _ _ ?_⟩
    refine Prod.ext ?_ ?_ <;> simp [proj, equivRealProdCLM_symm_apply]
  have hconst : ∀ w, G w = G 0 := fun w =>
    Differentiable.apply_eq_apply_of_bounded (fun v => (hGan v).differentiableAt)
      ((hK.image hGcont).isBounded.subset hrange) w 0
  refine ⟨G 0, ?_⟩
  rw [Filter.Eventually, mem_codiscrete]
  intro p
  rw [disjoint_principal_right, compl_compl]
  have hFc : ∀ᶠ v in 𝓝[≠] (chartAt ℂ p p), F v = G 0 :=
    (hFG _).mono fun v hv => hv.trans (hconst v)
  have hsrc : ∀ᶠ q in 𝓝[≠] p, q ∈ (chartAt ℂ p).source :=
    nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
  have ht : Tendsto (chartAt ℂ p) (𝓝[≠] p) (𝓝[≠] (chartAt ℂ p p)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).tendsto.mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [hsrc, self_mem_nhdsWithin] with q hq hqp
    exact fun h => hqp ((chartAt ℂ p).injOn hq (mem_chart_source ℂ p) h)
  filter_upwards [ht.eventually hFc, hsrc] with q hq hqs
  have hpq : proj (chartAt ℂ p q) = q := (chartAt ℂ p).left_inv hqs
  simpa [hF, hpq] using hq

theorem integralAlong_one_cycleB (i : Fin 1) :
    integralAlong (fun _ : SquareTorus => (1 : ℂ)) (cycleB i) = I := by
  have h : ∀ t : ℝ, deriv (extChartAt 𝓘(ℂ) (cycleB i t) ∘ cycleB i) t = 1 * I := fun t =>
    (hasDerivAt_extChartAt_proj_comp (φ := fun u : ℝ => (u : ℂ) * I)
      ((hasDerivAt_id' t).ofReal_comp.mul_const I) (mem_chart_source ℂ _)).deriv
  simp only [integralAlong, h, one_mul]
  simp

theorem isSimpleLoop_cycleA (i : Fin 1) : _root_.RiemannSurface.IsSimpleLoop (cycleA i) where
  periodic t := proj_ofReal_add_one t
  contMDiff := contMDiff_proj_comp ofRealCLM.contDiff
  injOn s hs t ht h := coe_injOn_Ico hs ht (by simpa [cycleA, proj] using congrArg Prod.fst h)

theorem isSimpleLoop_cycleB (i : Fin 1) : _root_.RiemannSurface.IsSimpleLoop (cycleB i) where
  periodic t := proj_ofReal_add_one_mul_I t
  contMDiff := contMDiff_proj_comp (ofRealCLM.contDiff.mul contDiff_const)
  injOn s hs t ht h := coe_injOn_Ico hs ht (by simpa [cycleB, proj] using congrArg Prod.snd h)
/-- The standard `A`- and `B`-cycles of the square torus form a canonical loop system of genus
one: they cross once, at `[0]`, positively (`A · B = +1`). -/
theorem isCanonicalLoopSystem_cycle :
    _root_.RiemannSurface.IsCanonicalLoopSystem cycleA cycleB where
  isSimpleLoop_A := isSimpleLoop_cycleA
  isSimpleLoop_B := isSimpleLoop_cycleB
  disjoint_A_A i j hij := absurd (Subsingleton.elim i j) hij
  disjoint_B_B i j hij := absurd (Subsingleton.elim i j) hij
  disjoint_A_B i j hij := absurd (Subsingleton.elim i j) hij
  exists_crossing i := ⟨0, 0, by simp [cycleA, cycleB]⟩
  crossing_unique i s t s' t' h h' := (cycleA_eq_cycleB h).trans (cycleA_eq_cycleB h').symm
  isPositiveCrossing i s t h := by
    refine ⟨h, ?_⟩
    have hA : HasDerivAt (extChartAt 𝓘(ℂ) (cycleA i s) ∘ cycleA i) 1 s :=
      hasDerivAt_extChartAt_proj_comp (φ := fun u : ℝ => (u : ℂ)) (hasDerivAt_id' s).ofReal_comp
        (mem_chart_source ℂ _)
    have hB : HasDerivAt (extChartAt 𝓘(ℂ) (cycleA i s) ∘ cycleB i) (1 * I) t :=
      hasDerivAt_extChartAt_proj_comp (φ := fun u : ℝ => (u : ℂ) * I)
        ((hasDerivAt_id' t).ofReal_comp.mul_const I)
        (by rw [show proj ((t : ℂ) * I) = cycleA i s from h.symm]; exact mem_chart_source ℂ _)
    rw [hA.deriv, hB.deriv]
    simp

/-- The square torus `ℂ / (ℤ + ℤ i)` as a marked compact Riemann surface of genus one: the standard
cycles `A = [t]`, `B = [t i]` and the normalized form `ω = dz`. Its period matrix is `(i)`. -/
def squareTorusMarked : _root_.RiemannSurface.MarkedRiemannSurface 1 where
  Carrier := SquareTorus
  cycleA := cycleA
  cycleB := cycleB
  isCanonicalLoopSystem := isCanonicalLoopSystem_cycle
  form := formDz
  isFirstKind_form _ := isFirstKind_one
  exists_eventuallyEq_sum η hη := by
    obtain ⟨c, hc⟩ := exists_eventuallyEq_const η hη
    exact ⟨fun _ => c, hc.mono fun p hp => by simp [formDz, hp]⟩
  integralAlong_cycleA i j := by
    obtain rfl : i = j := Subsingleton.elim _ _
    rw [if_pos rfl]
    exact integralAlong_one_cycleA i

/-- The period matrix of the marked square torus is `τ = (i)`. -/
theorem periodMatrix_squareTorusMarked :
    squareTorusMarked.periodMatrix = Matrix.of fun _ _ => I := by
  ext i j
  rw [_root_.RiemannSurface.MarkedRiemannSurface.periodMatrix_apply]
  exact integralAlong_one_cycleB i

end QT.Witnesses.Geometry.Manifold.RiemannSurface.Schottky

end

namespace RiemannSurface

/-- The Schottky locus in genus one contains `τ = (i)`, the period matrix of the square torus
`ℂ / (ℤ + ℤ i)`. -/
theorem of_I_mem_schottkyLocus_one :
    (Matrix.of fun _ _ => I : Matrix (Fin 1) (Fin 1) ℂ) ∈ schottkyLocus 1 := by
  refine ⟨?_, ?_, QT.Witnesses.Geometry.Manifold.RiemannSurface.Schottky.squareTorusMarked,
    QT.Witnesses.Geometry.Manifold.RiemannSurface.Schottky.periodMatrix_squareTorusMarked⟩
  · ext i j
    rfl
  · have h : ((Matrix.of fun _ _ => I : Matrix (Fin 1) (Fin 1) ℂ).map im) = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp only [Matrix.map_apply, Matrix.of_apply, I_im, Matrix.one_apply_eq]
    rw [h]
    exact Matrix.PosDef.one

/-- The zero matrix is not in the Schottky locus in genus one: its imaginary part is not positive
definite. -/
theorem zero_notMem_schottkyLocus_one : (0 : Matrix (Fin 1) (Fin 1) ℂ) ∉ schottkyLocus 1 := by
  rintro ⟨-, h, -⟩
  have := h.diag_pos (i := 0)
  simp only [Matrix.map_apply, Matrix.zero_apply, zero_im, lt_self_iff_false] at this

/-- In genus zero the Siegel conditions are empty, so the Schottky locus is the one-point Siegel
space exactly when a marked compact Riemann surface of genus zero exists. -/
theorem schottkyLocus_zero_eq_univ_iff :
    schottkyLocus 0 = Set.univ ↔ Nonempty (MarkedRiemannSurface 0) := by
  constructor
  · intro h
    obtain ⟨-, -, S, -⟩ : (0 : Matrix (Fin 0) (Fin 0) ℂ) ∈ schottkyLocus 0 := h ▸ mem_univ _
    exact ⟨S⟩
  · rintro ⟨S⟩
    refine eq_univ_of_forall fun τ => ⟨Subsingleton.elim _ _, ?_, S, Subsingleton.elim _ _⟩
    exact ⟨Subsingleton.elim _ _, fun x hx => (hx (Subsingleton.elim _ _)).elim⟩

/-- In genus zero the empty system is a canonical loop system. -/
theorem isCanonicalLoopSystem_fin_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (A B : Fin 0 → ℝ → X) : IsCanonicalLoopSystem A B where
  isSimpleLoop_A i := i.elim0
  isSimpleLoop_B i := i.elim0
  disjoint_A_A i := i.elim0
  disjoint_B_B i := i.elim0
  disjoint_A_B i := i.elim0
  exists_crossing i := i.elim0
  crossing_unique i := i.elim0
  isPositiveCrossing i := i.elim0

end RiemannSurface

namespace RiemannSurface

/-- The standard `A`- and `B`-cycles `[t]`, `[t i]` of the square torus `ℂ / (ℤ + ℤ i)` form a
canonical loop system of genus one: one pair of simple loops crossing exactly once, positively.
Catalogue: qt-def-schottky-locus. -/
theorem isCanonicalLoopSystem_prepWitness :
    IsCanonicalLoopSystem QT.Witnesses.Geometry.Manifold.RiemannSurface.Schottky.cycleA
      QT.Witnesses.Geometry.Manifold.RiemannSurface.Schottky.cycleB :=
  QT.Witnesses.Geometry.Manifold.RiemannSurface.Schottky.isCanonicalLoopSystem_cycle

/-- The square torus `ℂ / (ℤ + ℤ i)` as a marked compact Riemann surface of genus one, with the
standard cycles and the form `dz`; its period matrix is `(i)`.
Catalogue: qt-def-schottky-locus. -/
noncomputable def squareTorusMarked_prepWitness : MarkedRiemannSurface 1 :=
  QT.Witnesses.Geometry.Manifold.RiemannSurface.Schottky.squareTorusMarked

end RiemannSurface

