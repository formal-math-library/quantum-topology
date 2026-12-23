/-
Divisor classes of degree zero on a compact Riemann surface.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Periods
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The theorem of Abel and Jacobi, as a theorem on divisor classes

On a compact connected Riemann surface every divisor of degree zero has a weak solution, and the
functional of its form, taken modulo the periods, vanishes exactly on the divisors of meromorphic
functions and takes every value.  So the classes of degree zero are the dual of the holomorphic
forms modulo the periods, and they are divisible.

## Main definitions

* `degreeZero X`, `principalDivisors X`.

## Main results

* `exists_isWeakSolution`, `classMap_surjective`, `ker_classMap`.
* `exists_nsmul_add_mem_principalDivisors`.
-/

open Set Filter Metric StableMappingClass.Moduli RiemannSurface
open scoped Topology ContDiff Manifold Real

noncomputable section

namespace CurveField.Complex

universe u

variable (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The divisors of degree zero. -/
def degreeZero : AddSubgroup (X →₀ ℤ) where
  carrier := {D | D.sum (fun _ n => n) = 0}
  zero_mem' := Finsupp.sum_zero_index
  add_mem' {D E} hD hE := by
    simp only [mem_ofPred_eq] at hD hE ⊢
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hD, hE, add_zero]
  neg_mem' {D} hD := by
    simp only [mem_ofPred_eq] at hD ⊢
    rw [Finsupp.sum_neg_index (fun _ => rfl)]
    simp only [Finsupp.sum, Finset.sum_neg_distrib] at hD ⊢
    rw [hD, neg_zero]

/-- The divisors of the meromorphic functions. -/
def principalDivisors : AddSubgroup (X →₀ ℤ) where
  carrier := {D | ∃ f, IsWeakSolution D f 0}
  zero_mem' := ⟨1, isWeakSolution_one⟩
  add_mem' := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f * g, by simpa using hf.mul hg⟩
  neg_mem' := fun ⟨f, hf⟩ => ⟨f⁻¹, by simpa using hf.inv⟩

variable {X} [CompactSpace X]

omit [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] in
/-- A divisor of degree zero is a combination of differences with a fixed point. -/
theorem eq_sum_single_sub {D : X →₀ ℤ} (hD : D ∈ degreeZero X) (x₀ : X) :
    D = ∑ p ∈ D.support, D p • (Finsupp.single p 1 - Finsupp.single x₀ 1) := by
  have h : ∑ p ∈ D.support, D p • Finsupp.single x₀ (1 : ℤ) = 0 := by
    rw [← Finset.sum_smul, show ∑ p ∈ D.support, D p = 0 from hD, zero_smul]
  conv_lhs => rw [← D.sum_single]
  simp only [smul_sub, Finset.sum_sub_distrib, h, sub_zero]
  exact Finset.sum_congr rfl fun p _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Weak solutions of a difference of points exist for points on one component. -/
theorem exists_isWeakSolution_single_sub [ConnectedSpace X] (p q : X) :
    ∃ (f : X → ℂ) (σ : zeroOneForms X),
      IsWeakSolution (Finsupp.single p 1 - Finsupp.single q 1) f σ.1 := by
  classical
  set S : Set X := {y | ∃ (f : X → ℂ) (σ : zeroOneForms X),
    IsWeakSolution (Finsupp.single y 1 - Finsupp.single q 1) f σ.1}
  have hnhds : ∀ x : X, ∀ᶠ y in 𝓝 x, ∃ (f : X → ℂ) (σ : zeroOneForms X),
      IsWeakSolution (Finsupp.single y 1 - Finsupp.single x 1) f σ.1 := fun x => by
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))
    set r := ε / 12 with hr
    have hr0 : 0 < r := by positivity
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x),
      ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).eventually_mem
        (ball_mem_nhds _ hr0)] with y hy hyb
    obtain ⟨f, σ, h, -⟩ := exists_dipole (chartMem x) hr0 (c := chartAt ℂ x x)
      (by rwa [hr, mul_div_cancel₀ _ (by norm_num : (12 : ℝ) ≠ 0)]) hyb (mem_ball_self hr0)
    refine ⟨f, ⟨σ, h.mem⟩, ?_⟩
    rwa [show (chartMem x).1.symm (chartAt ℂ x y) = y from (chartAt ℂ x).left_inv hy,
      show (chartMem x).1.symm (chartAt ℂ x x) = x from
        (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h
  have hS : ∀ x, ∀ᶠ y in 𝓝 x, y ∈ S ↔ x ∈ S := fun x => by
    filter_upwards [hnhds x] with y hy
    obtain ⟨g, τ, hg⟩ := hy
    constructor
    · rintro ⟨f, σ, hf⟩
      exact ⟨_, σ + -τ, by simpa using hf.mul hg.inv⟩
    · rintro ⟨f, σ, hf⟩
      exact ⟨_, σ + τ, by simpa using hf.mul hg⟩
  have hopen : IsOpen S := isOpen_iff_mem_nhds.2 fun x hx => (hS x).mono fun y h => h.2 hx
  have hclosed : IsClosed S := ⟨isOpen_iff_mem_nhds.2 fun x hx =>
    (hS x).mono fun y h hy => hx (h.1 hy)⟩
  have hne : S.Nonempty := ⟨q, 1, 0, by simpa using isWeakSolution_one⟩
  have := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  exact (this.symm ▸ mem_univ p : p ∈ S)

/-- **Weak solutions exist in degree zero.** -/
theorem exists_isWeakSolution [ConnectedSpace X] {D : X →₀ ℤ} (hD : D ∈ degreeZero X) :
    ∃ (f : X → ℂ) (σ : zeroOneForms X), IsWeakSolution D f σ.1 := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let W : AddSubgroup (X →₀ ℤ) :=
    { carrier := {E | ∃ (f : X → ℂ) (σ : zeroOneForms X), IsWeakSolution E f σ.1}
      zero_mem' := ⟨1, 0, isWeakSolution_one⟩
      add_mem' := fun ⟨f, σ, hf⟩ ⟨g, τ, hg⟩ => ⟨f * g, σ + τ, hf.mul hg⟩
      neg_mem' := fun ⟨f, σ, hf⟩ => ⟨f⁻¹, -σ, hf.inv⟩ }
  show D ∈ W
  rw [eq_sum_single_sub hD x₀]
  exact sum_mem fun p _ => zsmul_mem (exists_isWeakSolution_single_sub p x₀) _

/-- Two forms of weak solutions of one divisor differ by a period. -/
theorem dualPairing_sub_mem_periods {D : X →₀ ℤ} {f g : X → ℂ} {σ τ : zeroOneForms X}
    (hf : IsWeakSolution D f σ.1) (hg : IsWeakSolution D g τ.1) :
    dualPairing X σ - dualPairing X τ ∈ periods X :=
  mem_periods_iff.2 ⟨f * g⁻¹, σ + -τ, by simpa using hf.mul hg.inv,
    by rw [map_add, map_neg, sub_eq_add_neg]⟩

variable (X) in
/-- The class of a divisor of degree zero: the functional of a weak solution, modulo periods. -/
def classMap [ConnectedSpace X] :
    degreeZero X →+ Module.Dual ℂ (holomorphicOneForms X) ⧸ periods X :=
  AddMonoidHom.mk' (fun D => QuotientAddGroup.mk (dualPairing X
    (exists_isWeakSolution D.2).choose_spec.choose)) fun D E => by
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = (exists_isWeakSolution D.2).choose_spec.choose := ⟨_, rfl⟩
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = (exists_isWeakSolution E.2).choose_spec.choose := ⟨_, rfl⟩
    rw [← hσ, ← hτ, ← QuotientAddGroup.mk_add, ← map_add, QuotientAddGroup.eq_iff_sub_mem]
    exact dualPairing_sub_mem_periods (exists_isWeakSolution (D + E).2).choose_spec.choose_spec
      (hσ ▸ hτ ▸ ((exists_isWeakSolution D.2).choose_spec.choose_spec.mul
        (exists_isWeakSolution E.2).choose_spec.choose_spec))

/-- The class is computed by any weak solution. -/
theorem classMap_eq [ConnectedSpace X] (D : degreeZero X) {f : X → ℂ} {σ : zeroOneForms X}
    (h : IsWeakSolution (D : X →₀ ℤ) f σ.1) :
    classMap X D = QuotientAddGroup.mk (dualPairing X σ) :=
  (QuotientAddGroup.eq_iff_sub_mem).2
    (dualPairing_sub_mem_periods (exists_isWeakSolution D.2).choose_spec.choose_spec h)

/-- **Abel.** The class vanishes exactly on the divisors of meromorphic functions. -/
theorem ker_classMap [ConnectedSpace X] :
    (classMap X).ker = (principalDivisors X).addSubgroupOf (degreeZero X) := by
  ext D
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  constructor
  · intro h
    obtain ⟨f, σ, hf⟩ := exists_isWeakSolution D.2
    rw [classMap_eq D hf, QuotientAddGroup.eq_zero_iff, mem_periods_iff] at h
    obtain ⟨g, τ, hg, hv⟩ := h
    obtain ⟨u, hu, hud⟩ := dualPairing_eq_zero_iff.1
      (show dualPairing X (σ - τ) = 0 by rw [map_sub, hv, sub_self])
    have hu' : IsSmoothFunction fun x => -u x := fun e => (hu e).neg
    have hneg : dbar (fun x => -u x) = -dbar u := by
      have h1 := (dbar_const_mul (-1) hu).1
      simpa [neg_one_smul] using h1
    have h2 := (hf.mul hg.inv).exp_smul hu'
    rw [neg_zero, add_zero, hneg, hud] at h2
    refine ⟨f * g⁻¹ * fun x => Complex.exp (-u x), ?_⟩
    convert h2 using 1
    simp only [Submodule.coe_sub]
    abel
  · rintro ⟨f, hf⟩
    rw [classMap_eq D (σ := 0) (by simpa using hf), map_zero, QuotientAddGroup.mk_zero]

omit [RiemannSurface X] [CompactSpace X] in
/-- A form vanishing at the centre of every chart is zero. -/
theorem holomorphicOneForms_eq_zero {θ : holomorphicOneForms X}
    (h : ∀ p : X, θ.1 (chartMem p) (chartAt ℂ p p) = 0) : θ = 0 := by
  refine Subtype.ext (funext fun e => funext fun z => ?_)
  by_cases hz : z ∈ e.1.target
  · have hw : z ∈ (e.1.symm.trans (chartMem (e.1.symm z)).1).source :=
      ⟨hz, mem_chart_source ℂ _⟩
    rw [(θ.2 (chartMem (e.1.symm z)) e).2.2 z hw]
    simp [show (e.1.symm.trans (chartMem (e.1.symm z)).1) z =
      chartAt ℂ (e.1.symm z) (e.1.symm z) from rfl, h]
  · exact (θ.2 e e).2.1 hz

/-- Points and discs about them at which the values of the forms span all functionals. -/
theorem exists_points_span : ∃ (m : ℕ) (p : Fin m → X), ∀ φ : Module.Dual ℂ (holomorphicOneForms X),
    ∃ c : Fin m → ℂ, ∀ θ, φ θ = ∑ i, c i * θ.1 (chartMem (p i)) (chartAt ℂ (p i) (p i)) := by
  let ev : X → Module.Dual ℂ (holomorphicOneForms X) := fun p =>
    { toFun := fun θ => θ.1 (chartMem p) (chartAt ℂ p p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have htop : Submodule.span ℂ (Set.range ev) = ⊤ := by
    by_contra hne
    obtain ⟨ψ, hψ0, hψ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨θ, rfl⟩ := (Module.bijective_dual_eval ℂ (holomorphicOneForms X)).2 ψ
    refine hψ0 ?_
    rw [holomorphicOneForms_eq_zero fun p => hψ (Submodule.subset_span ⟨p, rfl⟩), map_zero]
  obtain ⟨m, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (Module.Finite.fg_top (R := ℂ) (M := Module.Dual ℂ (holomorphicOneForms X)))
  have hmem : ∀ j, ∃ s : Finset X, v j ∈ Submodule.span ℂ (ev '' s) := fun j => by
    classical
    obtain ⟨t, hts, ht⟩ := Submodule.mem_span_finite_of_mem_span
      (htop.symm ▸ Submodule.mem_top : v j ∈ Submodule.span ℂ (Set.range ev))
    choose g hg using fun x : t => hts x.2
    refine ⟨Finset.univ.image g, Submodule.span_mono (fun x hx => ?_) ht⟩
    exact ⟨g ⟨x, hx⟩, by simp, hg ⟨x, hx⟩⟩
  classical
  choose s hs using hmem
  let S := Finset.univ.biUnion s
  refine ⟨S.card, fun i => (S.equivFin.symm i).1, fun φ => ?_⟩
  have hφ : φ ∈ Submodule.span ℂ (Set.range fun i => ev (S.equivFin.symm i).1) := by
    refine (hv.symm.le.trans (Submodule.span_le.2 (range_subset_iff.2 fun j =>
      Submodule.span_mono ?_ (hs j)))) Submodule.mem_top
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨S.equivFin ⟨x, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩⟩, by simp⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hφ
  exact ⟨c, fun θ => by rw [← hc]; simp [ev]⟩

/-- The functionals of weak solutions fill a neighbourhood of zero, so are all. -/
theorem classMap_surjective [ConnectedSpace X] : Function.Surjective (classMap X) := by
  classical
  obtain ⟨m, p, hp⟩ := exists_points_span (X := X)
  let b := Module.finBasis ℂ (holomorphicOneForms X)
  set g := Module.finrank ℂ (holomorphicOneForms X)
  let P : AddSubgroup (Fin g → ℂ) :=
    { carrier := {v | ∃ (D : degreeZero X) (f : X → ℂ) (σ : zeroOneForms X),
        IsWeakSolution (D : X →₀ ℤ) f σ.1 ∧ ∀ j, dualPairing X σ (b j) = v j}
      zero_mem' := ⟨0, 1, 0, isWeakSolution_one, fun j => by simp⟩
      add_mem' := fun ⟨D, f, σ, hf, hv⟩ ⟨E, f', τ, hf', hw⟩ =>
        ⟨D + E, f * f', σ + τ, hf.mul hf', fun j => by simp [hv, hw]⟩
      neg_mem' := fun ⟨D, f, σ, hf, hv⟩ => ⟨-D, f⁻¹, -σ, hf.inv, fun j => by simp [hv]⟩ }
  have hex : ∀ i, ∃ r : ℝ, 0 < r ∧
      closedBall (chartAt ℂ (p i) (p i)) (12 * r) ⊆ (chartAt ℂ (p i)).target := fun i => by
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((chartAt ℂ (p i)).open_target.mem_nhds (mem_chart_target ℂ (p i)))
    exact ⟨ε / 12, by positivity, by rwa [mul_div_cancel₀ _ (by norm_num : (12 : ℝ) ≠ 0)]⟩
  choose r hr hrt using hex
  set c : Fin m → ℂ := fun i => chartAt ℂ (p i) (p i)
  set θ : Fin g → Fin m → ℂ → ℂ := fun j i => (b j).1 (chartMem (p i))
  have hprim : ∀ j i, ∃ H : ℂ → ℂ, ∀ z ∈ ball (c i) (5 * r i), HasDerivAt H (θ j i z) z :=
    fun j i => ((((b j).2 (chartMem (p i)) (chartMem (p i))).1).mono
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr i]))).trans
        (hrt i))).isExactOn_ball
  choose H hH using hprim
  -- the functionals of sums of dipoles
  set F : (Fin m → ℂ) → Fin g → ℂ := fun w j => ∑ i, (π : ℂ) * (H j i (w i) - H j i (c i))
  have hF : ∀ᶠ w in 𝓝 c, F w ∈ P := by
    filter_upwards [eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually_mem
      (ball_mem_nhds (c i) (hr i))] with w hw
    suffices h : ∀ i, (fun j => (π : ℂ) * (H j i (w i) - H j i (c i))) ∈ P by
      rw [show F w = ∑ i, fun j => (π : ℂ) * (H j i (w i) - H j i (c i)) from
        funext fun j => by simp [F, Finset.sum_apply]]
      exact sum_mem fun i _ => h i
    intro i
    obtain ⟨f, σ, hf, hσ⟩ :=
      exists_dipole (chartMem (p i)) (hr i) (hrt i) (hw i) (mem_ball_self (hr i))
    refine ⟨⟨_, ?_⟩, f, ⟨σ, hf.mem⟩, hf, fun j => ?_⟩
    · show (Finsupp.sum _ fun _ n => n) = 0
      rw [Finsupp.sum_sub_index (fun _ _ _ => rfl)]
      simp
    · rw [dualPairing_apply, hσ _ (b j).2 (H j i) (hH j i)]
  -- the derivative is onto
  set L : (Fin m → ℂ) →L[ℂ] Fin g → ℂ := ContinuousLinearMap.pi fun j =>
    ∑ i, ((π : ℂ) * θ j i (c i)) • (ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ)
  have hL : HasStrictFDerivAt F L c := hasStrictFDerivAt_pi.2 fun j => by
    refine HasStrictFDerivAt.fun_sum fun i _ => ?_
    have hd : DifferentiableOn ℂ (H j i) (ball (c i) (5 * r i)) := fun z hz =>
      (hH j i z hz).differentiableAt.differentiableWithinAt
    have hc : c i ∈ ball (c i) (5 * r i) := mem_ball_self (by linarith [hr i])
    have hs : HasStrictDerivAt (H j i) (θ j i (c i)) (c i) := by
      have := (hd.analyticAt (isOpen_ball.mem_nhds hc)).hasStrictDerivAt
      rwa [(hH j i _ hc).deriv] at this
    have := ((hs.comp_hasStrictFDerivAt c
      ((ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ).hasStrictFDerivAt)).sub_const
        (H j i (c i))).const_mul (π : ℂ)
    simpa [smul_smul, Function.comp_def] using this
  have hsurj : (L : (Fin m → ℂ) →ₗ[ℂ] Fin g → ℂ).range = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨a, ha⟩ := hp (b.constr ℂ v)
    refine ⟨fun i => a i / π, funext fun j => ?_⟩
    rw [← b.constr_basis ℂ v j, ha]
    simp only [L, ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply,
      FunLike.coe_sum, Finset.sum_apply, θ, c]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    field_simp [Complex.ofReal_ne_zero.2 Real.pi_ne_zero]
  have hP : (P : Set (Fin g → ℂ)) ∈ 𝓝 (0 : Fin g → ℂ) := by
    have h0 : F c = 0 := funext fun j => by simp [F]
    rw [← h0, ← hL.map_nhds_eq_of_surj hsurj]
    exact hF
  have htop : ∀ v, v ∈ P := fun v => by
    have hlim : Tendsto (fun n : ℕ => ((n : ℂ))⁻¹ • v) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const v
      simpa using this
    obtain ⟨n, hn, hn1⟩ := ((hlim.eventually_mem hP).and (eventually_ge_atTop 1)).exists
    have := nsmul_mem (show ((n : ℂ))⁻¹ • v ∈ P from hn) n
    rwa [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast (by omega : n ≠ 0)), one_smul] at this
  intro x
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨D, f, σ, hf, hv⟩ := htop fun j => φ (b j)
  exact ⟨D, by rw [classMap_eq D hf, b.ext hv]⟩

variable (X) in
/-- Classes of degree zero as functionals modulo periods. -/
def classEquiv [ConnectedSpace X] :
    degreeZero X ⧸ (principalDivisors X).addSubgroupOf (degreeZero X) ≃+
      Module.Dual ℂ (holomorphicOneForms X) ⧸ periods X :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_classMap.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (classMap X) classMap_surjective)

/-- **The classes of degree zero are divisible.** -/
theorem exists_nsmul_add_mem_principalDivisors [ConnectedSpace X] {D : X →₀ ℤ}
    (hD : D ∈ degreeZero X) {n : ℕ} (hn : n ≠ 0) :
    ∃ E ∈ degreeZero X, D - n • E ∈ principalDivisors X := by
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (classMap X ⟨D, hD⟩)
  obtain ⟨E, hE⟩ := classMap_surjective (QuotientAddGroup.mk ((n : ℂ)⁻¹ • v))
  refine ⟨E.1, E.2, ?_⟩
  have : (⟨D, hD⟩ : degreeZero X) - n • E ∈ (classMap X).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, hE, ← hv, ← QuotientAddGroup.mk_nsmul,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul,
      sub_self]
  rw [ker_classMap, AddSubgroup.mem_addSubgroupOf] at this
  simpa using this

end CurveField.Complex
