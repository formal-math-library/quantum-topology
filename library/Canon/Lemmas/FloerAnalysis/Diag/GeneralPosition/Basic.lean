/-
Divisors at which the holomorphic forms are independent.
-/
import Canon.Lemmas.FloerAnalysis.Diag.FormPrimitives
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.FormOrder
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus

/-!
# Points in general position on a Riemann surface

As many points as the genus are in general position when no non-zero holomorphic form vanishes at
all of them.  Then no non-constant holomorphic sphere passes through their divisor; and they fail
to be in general position exactly when some function with at most simple poles at them has a
residue.

## Main definitions

* `FloerAnalysis.Diag.IsInGeneralPosition a`: no non-zero form vanishes at all the `a i`.

## Main results

* `FloerAnalysis.Diag.IsInGeneralPosition.eq_apply_zero`: spheres through the divisor are
  constant.
* `FloerAnalysis.Diag.not_isInGeneralPosition_iff`: otherwise some function has a residue.
-/

open Set Function Filter Topology Module RiemannSurface StableMappingClass.Moduli

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ}

/-- The holomorphic forms are determined by their values at the points. -/
def IsInGeneralPosition (a : Fin d → S) : Prop :=
  Injective (formValues a)

omit [RiemannSurface S] [CompactSpace S] in
/-- The value of a form at a point in another chart is the value in the chart at the point times
the derivative of the change of charts. -/
theorem coefficient_eq_mul_deriv {θ : atlas ℂ S → ℂ → ℂ} (hθ : θ ∈ holomorphicOneForms S)
    (e e' : atlas ℂ S) {x : S} (hx : x ∈ e.1.source) (hx' : x ∈ e'.1.source) :
    θ e' (e'.1 x) = θ e (e.1 x) * deriv (e.1 ∘ e'.1.symm) (e'.1 x) := by
  have hz : e'.1 x ∈ (e'.1.symm.trans e.1).source :=
    ⟨e'.1.map_source hx', show e'.1.symm (e'.1 x) ∈ e.1.source by rwa [e'.1.left_inv hx']⟩
  rw [(hθ e e').2.2 _ hz]
  simp [e'.1.left_inv hx']

omit [CompactSpace S] in
/-- A holomorphic form has local primitives with its values as derivatives. -/
theorem exists_isPrimitiveSystem_of_mem {θ : atlas ℂ S → ℂ → ℂ}
    (hθ : θ ∈ holomorphicOneForms S) :
    ∃ h : S → S → ℂ, IsPrimitiveSystem h ∧
      ∀ x, coordDeriv (h x) x = θ (chartMem x) (chartAt ℂ x x) := by
  refine exists_isPrimitiveSystem (ξ := fun x => θ (chartMem x) (chartAt ℂ x x)) fun s => ?_
  refine ⟨fun t => θ (chartMem s) (chartAt ℂ s t), chartAt ℂ s, ?_⟩
  filter_upwards [(chartAt ℂ s).open_source.mem_nhds (mem_chart_source ℂ s)] with t ht
  have hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ s) t :=
    (contMDiffAt_of_mem_maximalAtlas (n := ω) (IsManifold.chart_mem_maximalAtlas s)
      ht).mdifferentiableAt (by simp)
  refine ⟨?_, hc, coefficient_eq_mul_deriv hθ (chartMem s) (chartMem t) ht
    (mem_chart_source ℂ t)⟩
  exact MDifferentiableAt.comp (I' := 𝓘(ℂ)) t (mdifferentiableAt_iff_differentiableAt.2
    ((hθ (chartMem s) (chartMem s)).1.differentiableAt
      ((chartAt ℂ s).open_target.mem_nhds ((chartAt ℂ s).map_source ht)))) hc

variable [ConnectedSpace S]

/-- The number of independent holomorphic forms of a surface of genus `g` is `g`. -/
theorem finrank_holomorphicOneForms_of_isOfType {g : ℕ} (hg : Surface.IsOfType S g 0 0) :
    finrank ℂ (holomorphicOneForms S) = g := by
  rw [StableMappingClass.Moduli.finrank_holomorphicOneForms,
    (StableMappingClass.Moduli.isOfType_genus S).genus_unique hg]

omit [ConnectedSpace S] in
/-- **No sphere passes through a divisor in general position.** -/
theorem IsInGeneralPosition.eq_apply_zero [Nonempty S] (hd : finrank ℂ (holomorphicOneForms S) = d)
    {a : Fin d → S} (ha : IsInGeneralPosition a) {u v : ℂ → SymmetricProductSpace S d}
    (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u)
    (hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v) (huv : ∀ z : ℂ, z ≠ 0 → u z = v z⁻¹)
    (h0 : u 0 = SymmetricProductSpace.mk a) (z : ℂ) : u z = u 0 := by
  set b := Module.finBasisOfFinrankEq ℂ (holomorphicOneForms S) hd
  choose h hh hval using fun i => exists_isPrimitiveSystem_of_mem (b i).2
  refine eq_apply_zero_of_det_ne_zero hh ?_ hu hv huv h0 z
  have hli : LinearIndependent ℂ fun i => formValues a (b i) :=
    b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 ha)
  have hM : (Matrix.of fun i k => deriv (h i (a k) ∘ (chartAt ℂ (a k)).symm)
      (chartAt ℂ (a k) (a k))) = Matrix.of fun i => formValues a (b i) := by
    ext i k
    exact hval i (a k)
  rw [hM, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli

omit [ConnectedSpace S] in
/-- Distinct points as many as the independent forms are not in general position exactly when
some function with at most simple poles at them has a residue. -/
theorem not_isInGeneralPosition_iff (hd : finrank ℂ (holomorphicOneForms S) = d)
    {a : Fin d → S} (hinj : Injective a) :
    ¬IsInGeneralPosition a ↔
      ∃ F : polarFunctions (κ := Empty) Empty.elim a, residueMap Empty.elim a F ≠ 0 := by
  have hfr : finrank ℂ (holomorphicOneForms S) = finrank ℂ (Fin d → ℂ) := by simp [hd]
  constructor
  · intro h
    have hr : LinearMap.range (formValues a) ≠ ⊤ := fun hr =>
      h ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).2
        (LinearMap.range_eq_top.1 hr))
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hr)
    have happ : ∀ v : Fin d → ℂ, φ v = ∑ j, φ (Pi.single j 1) * v j := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp [mul_comm]
    obtain ⟨F, hF⟩ := (exists_residue_eq_iff hinj fun j => φ (Pi.single j 1)).2 fun θ => by
      rw [← happ]
      exact hφ ⟨θ, rfl⟩
    refine ⟨F, fun h0 => hφ0 (LinearMap.ext fun v => ?_)⟩
    rw [happ v]
    simp [fun j => congrFun (hF.symm.trans h0) j]
  · rintro ⟨F, hF⟩ h
    refine hF (funext fun j => ?_)
    obtain ⟨θ, hθ⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 h
      (Pi.single j 1)
    have := sum_residue_mul_formValues_eq_zero hinj F θ
    rw [hθ] at this
    simpa [Pi.single_apply] using this

end FloerAnalysis.Diag

end
