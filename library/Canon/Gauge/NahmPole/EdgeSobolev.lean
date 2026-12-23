/-
Weighted edge Sobolev spaces of pairs of adjoint one-forms and the linearised equations on them.
-/
import Canon.Gauge.NahmPole.Linearisation
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weighted edge Sobolev spaces

Over a finite atlas of oriented charts with trivialisations, a pair of adjoint one-forms in
`y^λ H¹₀` is recorded by `u = y^{-λ} (a, ϕ)` and its derivatives along the edge vector fields
`y ∂ᵤ`, square integrable for `dx dy`; an element of `y^λ L²` in the values of the linearised
equations by `y^{-λ}` times it.

## Main definitions

* `KapustinWitten.Atlas P o`: a finite oriented atlas adapted to the bundle.
* `KapustinWitten.EdgeSobolev 𝒰 lam`: the space `y^λ H¹₀`.
* `KapustinWitten.EdgeLebesgue 𝒰 lam`: the space `y^λ L²` in the values of the equations.
* `KapustinWitten.IsLinearisationOn`: an operator between these is the linearisation.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- A **finite oriented atlas adapted to the bundle** `P`: oriented charts, each inside a member
of the trivialising cover, with smaller open cores that still cover the manifold and have compact
closure in their charts.  Weighted spaces are defined by it.

See more: mazzeo-witten-nahm-pole-boundary p.41
Convention: the atlas serves to write the norms of the weighted spaces; in every chart the weight is the normal coordinate, comparable on a core with the distance to the boundary. -/
structure Atlas (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G)
    (o : Manifold.Orientation (𝓡∂ 4) W) where
  /-- The number of charts. -/
  size : ℕ
  /-- The charts. -/
  chart : Fin size → OpenPartialHomeomorph W (EuclideanHalfSpace 4)
  /-- The trivialisation over each chart. -/
  triv : Fin size → P.ι
  /-- The cores. -/
  core : Fin size → Set W
  /-- The charts are oriented. -/
  isOrientedChart : ∀ c, IsOrientedChart o (chart c)
  /-- Each chart lies in a member of the trivialising cover. -/
  source_subset : ∀ c, (chart c).source ⊆ P.baseSet (triv c)
  /-- The cores are open. -/
  isOpen_core : ∀ c, IsOpen (core c)
  /-- The closure of a core is compact. -/
  isCompact_closure_core : ∀ c, IsCompact (closure (core c))
  /-- The closure of a core lies in its chart. -/
  closure_core_subset : ∀ c, closure (core c) ⊆ (chart c).source
  /-- The cores cover the manifold. -/
  exists_mem_core : ∀ x, ∃ c, x ∈ core c

variable {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

namespace Atlas

variable (𝒰 : Atlas P o)

/-- The interior part of a core in the coordinates of its chart. -/
def region (c : Fin 𝒰.size) : Set Coord :=
  domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' 𝒰.core c ∩ {z | 0 < z 3}

/-- The coordinates in the chart `d` of the point with coordinates `z` in the chart `c`. -/
def change (c d : Fin 𝒰.size) (z : Coord) : Coord :=
  coords (𝒰.chart d) (param (𝒰.chart c) z)

/-- The partial derivatives `∂ z'^ν / ∂ z^μ` of a change of coordinates. -/
def jacobian (c d : Fin 𝒰.size) (z : Coord) (μ ν : Fin 4) : ℝ :=
  fderiv ℝ (𝒰.change c d) z (Pi.single μ 1) ν

/-- A value in the trivialisation of the chart `d` carried to that of the chart `c`. -/
def carry (c d : Fin 𝒰.size) (z : Coord) (X : 𝔸) : 𝔸 :=
  P.transition (𝒰.triv c) (𝒰.triv d) (param (𝒰.chart c) z) * X *
    P.transition (𝒰.triv d) (𝒰.triv c) (param (𝒰.chart c) z)

theorem carry_add (c d : Fin 𝒰.size) (z : Coord) (X Y : 𝔸) :
    𝒰.carry c d z (X + Y) = 𝒰.carry c d z X + 𝒰.carry c d z Y := by
  simp [carry, mul_add, add_mul]

theorem carry_smul (c d : Fin 𝒰.size) (z : Coord) (r : ℝ) (X : 𝔸) :
    𝒰.carry c d z (r • X) = r • 𝒰.carry c d z X := by
  simp [carry]

theorem carry_zero (c d : Fin 𝒰.size) (z : Coord) : 𝒰.carry c d z 0 = 0 := by simp [carry]

end Atlas

/-- The jet of `a = y^λ u` from the jet of `u` along the edge vector fields `y ∂ᵤ`. -/
def unweight (lam y : ℝ) (j : OneJet 𝔸) : OneJet 𝔸 :=
  (y ^ lam • j.1, fun μ ν => y ^ (lam - 1) • (j.2 μ ν + (if μ = 3 then lam else 0) • j.1 ν))

theorem unweight_add (lam y : ℝ) (j j' : OneJet 𝔸) :
    unweight lam y (j + j') = unweight lam y j + unweight lam y j' := by
  refine Prod.ext ?_ ?_
  · simp [unweight]
  · funext μ ν; simp only [unweight, Prod.snd_add, Prod.fst_add, Pi.add_apply, smul_add]; abel

theorem unweight_smul (lam y r : ℝ) (j : OneJet 𝔸) :
    unweight lam y (r • j) = r • unweight lam y j := by
  refine Prod.ext ?_ ?_
  · simp [unweight, smul_comm r]
  · funext μ ν
    simp only [unweight, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply]
    rw [smul_comm _ r, ← smul_add, smul_comm _ r]

/-- The conditions on one component pair, a one-form `u` recorded with its edge derivatives in
the region of each chart: values in the Lie algebra, weak derivatives, the rule of change. -/
def Atlas.IsWeightedForm (𝒰 : Atlas P o) (lam : ℝ) (j : Fin 𝒰.size → Coord → OneJet 𝔸) : Prop :=
  (∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c), (∀ ν, (j c z).1 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
    ∀ μ ν, (j c z).2 μ ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
  (∀ c, ∀ χ : Coord → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ 𝒰.region c →
    ∀ μ ν, ∫ z in 𝒰.region c, fderiv ℝ χ z (Pi.single μ 1) • (unweight lam (z 3) (j c z)).1 ν =
      -∫ z in 𝒰.region c, χ z • (unweight lam (z 3) (j c z)).2 μ ν) ∧
  ∀ c d, ∀ᵐ z ∂volume.restrict (𝒰.region c), param (𝒰.chart c) z ∈ 𝒰.core d → ∀ μ,
    z 3 ^ lam • (j c z).1 μ = ∑ ν, 𝒰.jacobian c d z μ ν •
      𝒰.carry c d z (𝒰.change c d z 3 ^ lam • (j d (𝒰.change c d z)).1 ν)


/-- A continuous function with compact support in the interior times a square integrable one is
integrable. -/
theorem integrable_smul_of_tsupport_subset {S : Set Coord} (hS : S ⊆ {z | 0 < z 3})
    {f : Coord → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ S)
    {u : Coord → 𝔸} (hu : MemLp u 2 (volume.restrict S)) (p : ℝ) :
    IntegrableOn (fun z => f z • z 3 ^ p • u z) S := by
  have hcont : Continuous fun z : Coord => f z * z 3 ^ p := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport f
    · exact hf.continuousAt.mul
        ((continuous_apply 3).continuousAt.rpow_const (Or.inl (hS (hs hz)).ne'))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      rw [hy]; simp
  have h : Integrable (fun z => (f z * z 3 ^ p) • u z) (volume.restrict S) :=
    memLp_one_iff_integrable.1 
      (hu.smul (p := 2) (hcont.memLp_of_hasCompactSupport hc.mul_right))
  exact h.congr (Filter.Eventually.of_forall fun z => mul_smul (f z) (z 3 ^ p) (u z))

variable {𝒰 : Atlas P o} {lam : ℝ}

/-- The two sides of the weak derivative condition are integrable. -/
theorem Atlas.integrableOn_pairing (c : Fin 𝒰.size) {j : Coord → OneJet 𝔸}
    (hj : MemLp j 2 (volume.restrict (𝒰.region c))) {χ : Coord → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ 𝒰.region c) (μ ν : Fin 4) :
    IntegrableOn (fun z => fderiv ℝ χ z (Pi.single μ 1) • (unweight lam (z 3) (j z)).1 ν)
        (𝒰.region c) ∧
      IntegrableOn (fun z => χ z • (unweight lam (z 3) (j z)).2 μ ν) (𝒰.region c) := by
  have hS : 𝒰.region c ⊆ {z | 0 < z 3} := fun z hz => hz.2
  let L : OneJet 𝔸 →L[ℝ] 𝔸 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν).comp
    (ContinuousLinearMap.fst ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸))
  let L' : OneJet 𝔸 →L[ℝ] 𝔸 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → 𝔸) μ).comp
      (ContinuousLinearMap.snd ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸)))
  have h1 : MemLp (fun z => (j z).1 ν) 2 (volume.restrict (𝒰.region c)) := L.comp_memLp' hj
  have h2 : MemLp (fun z => (j z).2 μ ν + (if μ = 3 then lam else 0) • (j z).1 ν) 2
      (volume.restrict (𝒰.region c)) :=
    (L'.comp_memLp' hj).add (h1.const_smul (if μ = 3 then lam else (0 : ℝ)))
  exact ⟨integrable_smul_of_tsupport_subset hS
      ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans hs) h1 lam,
    integrable_smul_of_tsupport_subset hS hχ.continuous hc hs h2 (lam - 1)⟩

theorem Atlas.IsWeightedForm.add {j j' : Fin 𝒰.size → Coord → OneJet 𝔸}
    (hj : ∀ c, MemLp (j c) 2 (volume.restrict (𝒰.region c)))
    (hj' : ∀ c, MemLp (j' c) 2 (volume.restrict (𝒰.region c)))
    (h : 𝒰.IsWeightedForm lam j) (h' : 𝒰.IsWeightedForm lam j') :
    𝒰.IsWeightedForm lam fun c z => j c z + j' c z := by
  refine ⟨fun c => ?_, fun c χ h1 h2 h3 μ ν => ?_, fun c d => ?_⟩
  · filter_upwards [h.1 c, h'.1 c] with z hz hz'
    exact ⟨fun ν => add_mem (hz.1 ν) (hz'.1 ν), fun μ ν => add_mem (hz.2 μ ν) (hz'.2 μ ν)⟩
  · obtain ⟨p, q⟩ := Atlas.integrableOn_pairing c (hj c) (lam := lam) h1 h2 h3 μ ν
    obtain ⟨p', q'⟩ := Atlas.integrableOn_pairing c (hj' c) (lam := lam) h1 h2 h3 μ ν
    simp only [unweight_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add]
    rw [integral_add p p', integral_add q q', h.2.1 c χ h1 h2 h3 μ ν, h'.2.1 c χ h1 h2 h3 μ ν,
      neg_add]
  · filter_upwards [h.2.2 c d, h'.2.2 c d] with z hz hz' hd μ
    simp only [Prod.fst_add, Pi.add_apply, smul_add, hz hd μ, hz' hd μ, Atlas.carry_add,
      Finset.sum_add_distrib]

theorem Atlas.IsWeightedForm.smul {j : Fin 𝒰.size → Coord → OneJet 𝔸} (r : ℝ)
    (h : 𝒰.IsWeightedForm lam j) : 𝒰.IsWeightedForm lam fun c z => r • j c z := by
  refine ⟨fun c => ?_, fun c χ h1 h2 h3 μ ν => ?_, fun c d => ?_⟩
  · filter_upwards [h.1 c] with z hz
    exact ⟨fun ν => Submodule.smul_mem _ r (hz.1 ν), fun μ ν => Submodule.smul_mem _ r (hz.2 μ ν)⟩
  · simp only [unweight_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_comm _ r,
      integral_smul, h.2.1 c χ h1 h2 h3 μ ν, smul_neg]
  · filter_upwards [h.2.2 c d] with z hz hd μ
    simp only [Prod.smul_fst, Pi.smul_apply, smul_comm _ r, hz hd μ, Atlas.carry_smul,
      Finset.smul_sum]

theorem Atlas.IsWeightedForm.zero :
    𝒰.IsWeightedForm lam fun _ _ => (0 : OneJet 𝔸) := by
  refine ⟨fun c => ?_, fun c χ _ _ _ μ ν => ?_, fun c d => ?_⟩
  · exact Filter.Eventually.of_forall fun z => ⟨fun ν => zero_mem _, fun μ ν => zero_mem _⟩
  · simp [unweight]
  · exact Filter.Eventually.of_forall fun z _ μ => by simp [Atlas.carry_zero]

/-- The space underlying `KapustinWitten.EdgeSobolev`, among the families of square integrable
classes of jets. -/
def edgeSobolevSubmodule (𝒰 : Atlas P o) (lam : ℝ) :
    Submodule ℝ ((c : Fin 𝒰.size) →
      Lp (OneJet 𝔸 × OneJet 𝔸) 2 (volume.restrict (𝒰.region c))) where
  carrier := {F | ∃ j : Fin 𝒰.size → Coord → OneJet 𝔸 × OneJet 𝔸,
    (∀ c, F c =ᵐ[volume.restrict (𝒰.region c)] j c) ∧
      𝒰.IsWeightedForm lam (fun c z => (j c z).1) ∧ 𝒰.IsWeightedForm lam fun c z => (j c z).2}
  add_mem' := by
    rintro F F' ⟨j, e, h1, h2⟩ ⟨j', e', h1', h2'⟩
    have m := fun c => (Lp.memLp (F c)).ae_eq (e c)
    have m' := fun c => (Lp.memLp (F' c)).ae_eq (e' c)
    refine ⟨fun c z => j c z + j' c z, fun c => (Lp.coeFn_add _ _).trans ((e c).add (e' c)), ?_, ?_⟩
    · exact h1.add (fun c => (ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (m c))
        (fun c => (ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (m' c)) h1'
    · exact h2.add (fun c => (ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (m c))
        (fun c => (ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (m' c)) h2'
  zero_mem' := ⟨fun _ _ => 0, fun _ => Lp.coeFn_zero _ _ _, .zero, .zero⟩
  smul_mem' r F := by
    rintro ⟨j, e, h1, h2⟩
    exact ⟨fun c z => r • j c z, fun c => (Lp.coeFn_smul r _).trans ((e c).const_smul r),
      h1.smul r, h2.smul r⟩

/-- The conditions on a value of the equations in the charts, in the weight `y^λ`: values in the
Lie algebra, skew symmetry of the two-form, the rule of change of a two-form and two scalars. -/
def Atlas.IsWeightedValue (𝒰 : Atlas P o) (lam : ℝ) (v : Fin 𝒰.size → Coord → Target 𝔸) : Prop :=
  (∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c),
    (∀ μ ν, (v c z).1 ν μ = -(v c z).1 μ ν ∧
      (v c z).1 μ ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
    (v c z).2.1 ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
    (v c z).2.2 ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
  ∀ c d, ∀ᵐ z ∂volume.restrict (𝒰.region c), param (𝒰.chart c) z ∈ 𝒰.core d →
    (∀ μ ν, z 3 ^ lam • (v c z).1 μ ν = ∑ κ, ∑ l,
      (𝒰.jacobian c d z μ κ * 𝒰.jacobian c d z ν l) •
        𝒰.carry c d z (𝒰.change c d z 3 ^ lam • (v d (𝒰.change c d z)).1 κ l)) ∧
    z 3 ^ lam • (v c z).2.1 =
      𝒰.carry c d z (𝒰.change c d z 3 ^ lam • (v d (𝒰.change c d z)).2.1) ∧
    z 3 ^ lam • (v c z).2.2 =
      𝒰.carry c d z (𝒰.change c d z 3 ^ lam • (v d (𝒰.change c d z)).2.2)

/-- The space underlying `KapustinWitten.EdgeLebesgue`, among the families of square integrable
classes of values. -/
def edgeLebesgueSubmodule (𝒰 : Atlas P o) (lam : ℝ) :
    Submodule ℝ ((c : Fin 𝒰.size) → Lp (Target 𝔸) 2 (volume.restrict (𝒰.region c))) where
  carrier := {F | ∃ v : Fin 𝒰.size → Coord → Target 𝔸,
    (∀ c, F c =ᵐ[volume.restrict (𝒰.region c)] v c) ∧ 𝒰.IsWeightedValue lam v}
  add_mem' := by
    rintro F F' ⟨v, e, h⟩ ⟨v', e', h'⟩
    refine ⟨fun c z => v c z + v' c z, fun c => (Lp.coeFn_add _ _).trans ((e c).add (e' c)),
      fun c => ?_, fun c d => ?_⟩
    · filter_upwards [h.1 c, h'.1 c] with z hz hz'
      exact ⟨fun μ ν => ⟨by simp [(hz.1 μ ν).1, (hz'.1 μ ν).1]; abel,
          add_mem (hz.1 μ ν).2 (hz'.1 μ ν).2⟩, add_mem hz.2.1 hz'.2.1, add_mem hz.2.2 hz'.2.2⟩
    · filter_upwards [h.2 c d, h'.2 c d] with z hz hz' hd
      obtain ⟨a, b, b'⟩ := hz hd
      obtain ⟨a', c1, c2⟩ := hz' hd
      refine ⟨fun μ ν => ?_, ?_, ?_⟩
      · simp only [Prod.fst_add, Pi.add_apply, smul_add, a μ ν, a' μ ν, Atlas.carry_add,
          Finset.sum_add_distrib]
      · simp only [Prod.fst_add, Prod.snd_add, smul_add, b, c1, Atlas.carry_add]
      · simp only [Prod.snd_add, smul_add, b', c2, Atlas.carry_add]
  zero_mem' := ⟨fun _ _ => 0, fun _ => Lp.coeFn_zero _ _ _,
    fun c => Filter.Eventually.of_forall fun z => ⟨fun μ ν => ⟨by simp, zero_mem _⟩,
      zero_mem _, zero_mem _⟩,
    fun c d => Filter.Eventually.of_forall fun z _ => by simp [Atlas.carry_zero]⟩
  smul_mem' r F := by
    rintro ⟨v, e, h⟩
    refine ⟨fun c z => r • v c z, fun c => (Lp.coeFn_smul r _).trans ((e c).const_smul r),
      fun c => ?_, fun c d => ?_⟩
    · filter_upwards [h.1 c] with z hz
      exact ⟨fun μ ν => ⟨by simp [(hz.1 μ ν).1], Submodule.smul_mem _ r (hz.1 μ ν).2⟩,
        Submodule.smul_mem _ r hz.2.1, Submodule.smul_mem _ r hz.2.2⟩
    · filter_upwards [h.2 c d] with z hz hd
      obtain ⟨a, b, b'⟩ := hz hd
      refine ⟨fun μ ν => ?_, ?_, ?_⟩
      · simp only [Prod.smul_fst, Pi.smul_apply, smul_comm _ r, a μ ν, Atlas.carry_smul,
          Finset.smul_sum]
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_comm _ r, b, Atlas.carry_smul]
      · simp only [Prod.smul_snd, smul_comm _ r, b', Atlas.carry_smul]

/-- The weighted space `y^λ H¹₀` of pairs `(a, ϕ)` of adjoint one-forms, by the two components
`y^{-λ} (a, ϕ)` in the charts of the atlas, each with its derivatives along the edge vector
fields `y ∂ᵤ`: square integrable for `dx dy`, with values in the Lie algebra, related on
overlaps, and with the derivatives those of the fields in the weak sense.

See more: mazzeo-witten-nahm-pole-boundary p.41
Convention: `𝔸` is complete, as weak derivatives use Bochner integrals; the weight is `y^λ`, so `λ = λ₀ + 1/2` in the exponents of the source; the norm is the largest over the charts, equivalent to any other choice; classes are represented by functions for the rule on overlaps. -/
def EdgeSobolev [CompleteSpace 𝔸] (𝒰 : Atlas P o) (lam : ℝ) : Type _ := edgeSobolevSubmodule 𝒰 lam

set_option backward.inferInstanceAs.wrap false in
instance [CompleteSpace 𝔸] : NormedAddCommGroup (EdgeSobolev 𝒰 lam) :=
  inferInstanceAs (NormedAddCommGroup (edgeSobolevSubmodule 𝒰 lam))

set_option backward.inferInstanceAs.wrap false in
instance [CompleteSpace 𝔸] : NormedSpace ℝ (EdgeSobolev 𝒰 lam) :=
  inferInstanceAs (NormedSpace ℝ (edgeSobolevSubmodule 𝒰 lam))

/-- The weighted space `y^λ L²` in the values of the linearised equations, a two-form and two
scalars with values in the adjoint bundle, by `y^{-λ}` times the value in the charts of the atlas,
square integrable for `dx dy`.

See more: mazzeo-witten-nahm-pole-boundary p.41
Convention: the weight is `y^λ`; four-forms are given by their multiples of the volume form, which are scalars. -/
def EdgeLebesgue (𝒰 : Atlas P o) (lam : ℝ) : Type _ := edgeLebesgueSubmodule 𝒰 lam

set_option backward.inferInstanceAs.wrap false in
instance : NormedAddCommGroup (EdgeLebesgue 𝒰 lam) :=
  inferInstanceAs (NormedAddCommGroup (edgeLebesgueSubmodule 𝒰 lam))

set_option backward.inferInstanceAs.wrap false in
instance : NormedSpace ℝ (EdgeLebesgue 𝒰 lam) :=
  inferInstanceAs (NormedSpace ℝ (edgeLebesgueSubmodule 𝒰 lam))

/-- The jets `y^{-λ} (a, ϕ)` of an element in the chart `c`. -/
def EdgeSobolev.rep [CompleteSpace 𝔸] (f : EdgeSobolev 𝒰 lam) (c : Fin 𝒰.size) : Coord → OneJet 𝔸 × OneJet 𝔸 :=
  f.1 c

/-- The weighted values of an element in the chart `c`. -/
def EdgeLebesgue.rep (f : EdgeLebesgue 𝒰 lam) (c : Fin 𝒰.size) : Coord → Target 𝔸 :=
  f.1 c

/-- The bounded operator `T : y^λ H¹₀ → y^{λ-1} L²` is the **linearisation** of the
Kapustin–Witten equations at `(A, Φ)` with gauge fixing: in every chart of the atlas its value at
`(a, ϕ)` is almost everywhere `KapustinWitten.linearization` of the jets of `(a, ϕ)`.

See more: mazzeo-witten-nahm-pole-boundary p.42
Convention: both sides are in the weighted coordinates, `y^{-λ}` of the arguments and `y^{1-λ}` of the value. -/
def IsLinearisationOn [CompleteSpace 𝔸] (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)) : Prop :=
  ∀ f, ∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c),
    (T f).rep c z = z 3 ^ (1 - lam) •
      linearization g F (𝒰.chart c) (𝒰.triv c) z
        (unweight lam (z 3) (f.rep c z).1, unweight lam (z 3) (f.rep c z).2)

end KapustinWitten

end
