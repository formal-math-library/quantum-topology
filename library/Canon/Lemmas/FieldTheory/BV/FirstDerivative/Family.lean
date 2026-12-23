/-
First derivatives applied to smooth families of arrays.
-/
import Canon.Lemmas.Analysis.SmoothDualFamily
import Canon.Lemmas.FieldTheory.BV.Euclidean.Smooth
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Basic
import Canon.Lemmas.FieldTheory.BV.Fubini

/-!
# First derivatives on smooth families

A smooth family of functionals, such as the first derivative of a functional with compact
support, taken at one point of a tuple and applied to an array that depends smoothly on the tuple
and on parameters, is smooth in both.  In
coordinates near the support this is joint smoothness for smooth families of forms.

## Main results

* `BVTheory.IsSmoothFamily.contMDiff_apply_family`: joint smoothness.
* `BVTheory.IsSmoothFamily.contMDiff_apply_point`: the case of one point.
* `BVTheory.IsSmoothFamily.integrable_apply`: the integrands are integrable.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {E : FieldBundle n M}
  {μ : Measure M} {k : ℕ} {F : Functional E (1 + k)} {δ : M → Fin E.size → Functional E k}
  {C : Set M}

/-- A **smooth family of functionals** in a point and an index, with supports in the power of
`C` and zero off `C`. -/
structure IsSmoothFamily (C : Set M) (δ : M → Fin E.size → Functional E k) : Prop where
  /-- Each value is a functional. -/
  isDistribution : ∀ x c, IsDistribution (δ x c)
  /-- It depends smoothly on the point. -/
  contMDiff_apply : ∀ c w, IsTestKernel w → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => δ x c w
  /-- The supports are in the power of `C`. -/
  distSupport_subset : ∀ x c, distSupport (δ x c) ⊆ univ.pi fun _ => C
  /-- It is zero off `C`. -/
  eq_zero_of_notMem : ∀ x, x ∉ C → ∀ c, δ x c = 0

/-- The first derivative of a functional with support in the power of `C` is a smooth family. -/
theorem IsFirstDerivative.isSmoothFamily (hC : IsCompact C)
    (hFC : distSupport F ⊆ univ.pi fun _ => C) (hμ : IsSmoothPositiveDensity n μ)
    (hF : IsDistribution F) (h : IsFirstDerivative μ F δ) : IsSmoothFamily C δ :=
  ⟨h.isDistribution, h.contMDiff_apply, fun x c => h.distSupport_subset hC hFC hμ hF x c,
    fun _ hx c => h.eq_zero_of_notMem hC hFC hμ hF hx c⟩

namespace IsSmoothFamily

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- The values have compact support. -/
theorem isCompact_distSupport (h : IsSmoothFamily C δ) (hC : IsCompact C) (x : M)
    (c : Fin E.size) : IsCompact (distSupport (δ x c)) :=
  (isCompact_univ_pi fun _ : Fin k => hC).of_isClosed_subset (isClosed_distSupport _)
    (h.distSupport_subset x c)

omit [MeasurableSpace M] [BorelSpace M] in
/-- At each point the value on a smooth array depends smoothly on the point. -/
theorem contMDiff_apply_isSmoothKernel (h : IsSmoothFamily C δ) (hC : IsCompact C)
    (c : Fin E.size) {w : Kernel E k} (hw : IsSmoothKernel w) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => δ x c w := by
  obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) (isCompact_univ_pi fun _ : Fin k => hC)
    isOpen_univ (subset_univ _)
  refine (h.contMDiff_apply c _ (hw.isTestKernel_mul_fun hχ hc)).congr fun x => ?_
  exact ((h.isDistribution x c).apply_mul_fun (h.isCompact_distSupport hC x c) hχ
    (fun z hz => h1 z (h.distSupport_subset x c hz)) hw).symm

omit [MeasurableSpace M] [BorelSpace M] in
/-- A smooth family of functionals on a smooth family is smooth near a point of the parameters. -/
theorem contMDiffAt_apply_family (h : IsSmoothFamily C δ) (hC : IsCompact C) (c : Fin E.size)
    {m j : ℕ} (i : Fin j)
    (Φ : EuclideanSpace ℝ (Fin m) → (Fin j → M) → Kernel E k)
    (hΦ : ContMDiff (((𝓡 m).prod (powModel n j)).prod (powModel n k))
      𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun q : (EuclideanSpace ℝ (Fin m) × (Fin j → M)) × (Fin k → M) => Φ q.1.1 q.1.2 q.2)
    (t₀ : EuclideanSpace ℝ (Fin m)) (y₀ : Fin j → M) :
    ContMDiffAt ((𝓡 m).prod (powModel n j)) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin m) × (Fin j → M) => δ (p.2 i) c (Φ p.1 p.2)) (t₀, y₀) := by
  choose g hg hinv using fun r => exists_global_chart_symm (n := n) (y₀ r)
  -- cut-off functions with coordinates on the support
  choose e gk χ he hgk hχ hχ1 hkinv using fun z => exists_pow_coordinates n (M := M) (k := k) z
  choose b hb hbc hb1 using fun z : Fin k → M =>
    (exists_pow_bump (n := n) isOpen_univ (mem_univ z)).imp fun b hb =>
      show _ ∧ _ ∧ _ from ⟨hb.1, hb.2.1, hb.2.2.2⟩
  obtain ⟨P, ψ, -, hψ, O, hO, hCO, hsum⟩ := exists_cutoffs (isCompact_univ_pi fun _ : Fin k => hC)
    (fun z => χ z * b z) (fun z _ => (hχ z).mul (hb z)) fun z _ => by
      filter_upwards [hχ1 z, hb1 z] with y h1 h2
      simp [h1, h2]
  have hψs : ∀ z ∈ P, tsupport (ψ z) ⊆ tsupport (χ z) ∧ IsCompact (tsupport (ψ z)) := fun z hz =>
    ⟨(hψ z hz).2.1.trans tsupport_mul_subset_left, (hbc z).of_isClosed_subset (isClosed_tsupport _)
      ((hψ z hz).2.1.trans tsupport_mul_subset_right)⟩
  have hdc := fun x => h.isCompact_distSupport hC x c
  have hdec : ∀ x, ∀ {w : Kernel E k}, IsSmoothKernel w →
      δ x c w = ∑ z ∈ P, ∑ α, localDual (δ x c) (ψ z) (e z) α fun a => w (gk z a) α := by
    intro x w hw
    have hz : ∀ z ∈ P, δ x c (ψ z • w) =
        ∑ α, localDual (δ x c) (ψ z) (e z) α fun a => w (gk z a) α := fun z hz => by
      rw [sum_localDual (h.isDistribution x c) (hdc x) (hψ z hz).1 (he z)
        (h := fun α a => w (gk z a) α) fun α =>
        contMDiff_iff_contDiff.1 ((contMDiff_pi_space.1 hw α).comp (hgk z))]
      refine congrArg (δ x c) (funext fun y => funext fun α => ?_)
      by_cases h0 : ψ z y = 0
      · simp [h0]
      · simp [hkinv z y ((hψs z hz).1 (subset_tsupport _ h0))]
    rw [← Finset.sum_congr rfl hz,
      ← (h.isDistribution x c).map_sum (hdc x) P fun z hz => hw.mul_fun (hψ z hz).1]
    refine ((h.isDistribution x c).apply_congr (hdc x) (isSmoothKernel_sum P fun z hz =>
      hw.mul_fun (hψ z hz).1) hw fun y hy => Filter.eventually_of_mem
        (hO.mem_nhds (hCO (h.distSupport_subset x c hy))) fun y' hy' => ?_).symm
    funext α
    simp [Finset.sum_apply, ← Finset.sum_mul, hsum y' hy']
  -- smoothness in coordinates
  let T := EuclideanSpace ℝ (Fin m) × (Fin j → EuclideanSpace ℝ (Fin n))
  let G : T → EuclideanSpace ℝ (Fin m) × (Fin j → M) := fun τ => (τ.1, fun r => g r (τ.2 r))
  have hG : ContMDiff 𝓘(ℝ, T) ((𝓡 m).prod (powModel n j)) ∞ G :=
    contDiff_fst.contMDiff.prodMk (contMDiff_pow_iff.2 fun r => (hg r).comp
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j => EuclideanSpace ℝ (Fin n))
        r).contDiff).comp (contDiff_snd (E := EuclideanSpace ℝ (Fin m)))).contMDiff))
  have hGi : ContMDiff 𝓘(ℝ, T) (𝓡 n) ∞ fun τ => (G τ).2 i :=
    (contMDiff_pow_apply i).comp (contMDiff_snd.comp hG)
  have hcoord : ContDiff ℝ ∞ fun τ : T => δ ((G τ).2 i) c (Φ (G τ).1 (G τ).2) := by
    have hw : ∀ τ, IsSmoothKernel (Φ (G τ).1 (G τ).2) := fun τ =>
      hΦ.comp (contMDiff_const.prodMk contMDiff_id)
    simp only [fun τ => hdec ((G τ).2 i) (hw τ)]
    refine ContDiff.sum fun z hz => ContDiff.sum fun α _ => ?_
    obtain ⟨ρ, hρ, hρc, -, hρ1⟩ := exists_pow_cutoff (n := n)
      ((hψs z hz).2.image (he z).continuous) isOpen_univ (subset_univ _)
    have hΛ : SmoothFamily.IsSmoothDualFamily ρ
        fun τ : T => localDual (δ ((G τ).2 i) c) (ψ z) (e z) α := by
      refine ⟨fun τ => isSmoothDual_localDual (h.isDistribution _ c) (hdc _) (hψ z hz).1 (he z) α,
        fun τ f hf => congrArg (δ ((G τ).2 i) c) (funext fun y => funext fun α' => ?_),
        fun f hf => contMDiff_iff_contDiff.1 ((h.contMDiff_apply_isSmoothKernel hC c
          (isSmoothKernel_component (hψ z hz).1 (he z) hf α)).comp hGi)⟩
      by_cases h0 : ψ z y = 0
      · simp [h0]
      · simp [(hρ1 _ ⟨y, subset_tsupport _ h0, rfl⟩).self_of_nhds]
    have hS : ContDiff ℝ ∞ fun r : T × (Fin k → EuclideanSpace ℝ (Fin n)) =>
        Φ (G r.1).1 (G r.1).2 (gk z r.2) α :=
      contMDiff_iff_contDiff.1 ((contMDiff_pi_space.1 hΦ α).comp
        ((hG.comp contDiff_fst.contMDiff).prodMk ((hgk z).comp contDiff_snd.contMDiff)))
    exact (hΛ.contDiff_apply_family (contMDiff_pow_iff_contDiff.1 hρ) hρc hS).comp
      (contDiff_id.prodMk contDiff_id)
  -- the chart of the parameters
  have hchart : ∀ r, ContMDiffAt ((𝓡 m).prod (powModel n j)) (𝓡 n) ∞
      (fun p : EuclideanSpace ℝ (Fin m) × (Fin j → M) => extChartAt (𝓡 n) (y₀ r) (p.2 r))
      (t₀, y₀) := fun r => by
    have h1 : ContMDiff ((𝓡 m).prod (powModel n j)) (𝓡 n) ∞
        fun p : EuclideanSpace ℝ (Fin m) × (Fin j → M) => p.2 r :=
      (contMDiff_pow_apply (n := n) r).comp contMDiff_snd
    exact ContMDiffAt.comp (x := (t₀, y₀)) (g := extChartAt (𝓡 n) (y₀ r))
      (contMDiffAt_extChartAt (x := y₀ r)) h1.contMDiffAt
  have hpair : ContMDiffAt ((𝓡 m).prod (powModel n j)) 𝓘(ℝ, T) ∞
      (fun p : EuclideanSpace ℝ (Fin m) × (Fin j → M) =>
        (p.1, fun r => extChartAt (𝓡 n) (y₀ r) (p.2 r))) (t₀, y₀) :=
    contMDiffAt_fst.prodMk_space (contMDiffAt_pi_space.2 hchart)
  refine (hcoord.contMDiff.contMDiffAt.comp _ hpair).congr_of_eventuallyEq ?_
  filter_upwards [Filter.eventually_all.2 fun r =>
    (((continuous_apply r).comp continuous_snd).continuousAt
      (x := (t₀, y₀))).eventually (hinv r)] with p hp
  have hp' : (fun r => g r (extChartAt (𝓡 n) (y₀ r) (p.2 r))) = p.2 := funext hp
  show δ (p.2 i) c (Φ p.1 p.2) = δ ((fun r => g r (extChartAt (𝓡 n) (y₀ r) (p.2 r))) i) c
    (Φ p.1 fun r => g r (extChartAt (𝓡 n) (y₀ r) (p.2 r)))
  rw [hp']

omit [MeasurableSpace M] [BorelSpace M] in
/-- **A smooth family of functionals on a smooth family**, taken at one of the points, is smooth. -/
theorem contMDiff_apply_family (h : IsSmoothFamily C δ) (hC : IsCompact C) (c : Fin E.size)
    {m j : ℕ} (i : Fin j)
    (Φ : EuclideanSpace ℝ (Fin m) → (Fin j → M) → Kernel E k)
    (hΦ : ContMDiff (((𝓡 m).prod (powModel n j)).prod (powModel n k))
      𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun q : (EuclideanSpace ℝ (Fin m) × (Fin j → M)) × (Fin k → M) => Φ q.1.1 q.1.2 q.2) :
    ContMDiff ((𝓡 m).prod (powModel n j)) 𝓘(ℝ, ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin m) × (Fin j → M) => δ (p.2 i) c (Φ p.1 p.2) :=
  fun p => h.contMDiffAt_apply_family hC c i Φ hΦ p.1 p.2

omit [MeasurableSpace M] [BorelSpace M] in
/-- A smooth family of functionals on a smooth family of arrays parametrised by its point. -/
theorem contMDiff_apply_point (h : IsSmoothFamily C δ) (hC : IsCompact C) (c : Fin E.size)
    (Φ : M → Kernel E k)
    (hΦ : ContMDiff ((𝓡 n).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun q : M × (Fin k → M) => Φ q.1 q.2) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => δ x c (Φ x) :=
  (h.contMDiff_apply_family hC c (m := 0) (j := 1) 0 (fun _ y => Φ (y 0))
    (hΦ.comp (((contMDiff_pow_apply 0).comp (contMDiff_snd.comp contMDiff_fst)).prodMk
      contMDiff_snd))).comp ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk
        (contMDiff_pow_iff.2 fun _ => contMDiff_id))

/-- The integrand of the representation is integrable, with a continuous weight. -/
theorem integrable_apply (h : IsSmoothFamily C δ) (hC : IsCompact C)
    (hμ : IsSmoothPositiveDensity n μ) (c : Fin E.size) (Φ : M → Kernel E k)
    (hΦ : ContMDiff ((𝓡 n).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun q : M × (Fin k → M) => Φ q.1 q.2) {f : M → ℝ} (hf : Continuous f) :
    Integrable (fun x => f x * δ x c (Φ x)) μ := by
  have := hμ.isLocallyFiniteMeasure
  refine (hf.mul (h.contMDiff_apply_point hC c Φ hΦ).continuous
    ).integrable_of_hasCompactSupport (HasCompactSupport.intro hC fun x hx => ?_)
  simp [h.eq_zero_of_notMem x hx c]

end IsSmoothFamily

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- The slices of a smooth array form a smooth family in the first point. -/
theorem contMDiff_sliceFirst {s : Kernel E (1 + k)} (hs : IsSmoothKernel s) (c : Fin E.size) :
    ContMDiff ((𝓡 n).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun q : M × (Fin k → M) => BVTheory.sliceFirst q.1 c s q.2 :=
  contMDiff_pi_space.2 fun β => (contMDiff_pi_space.1 hs (Fin.append ![c] β)).comp
    (contMDiff_append.comp ((contMDiff_pow_iff.2 fun r => contMDiff_fst.congr fun q => by
      rw [Subsingleton.elim r 0]; rfl).prodMk contMDiff_snd))

end BVTheory
