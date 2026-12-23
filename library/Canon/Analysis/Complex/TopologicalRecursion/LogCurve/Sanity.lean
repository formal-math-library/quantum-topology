/-
Tests of symplectic bases, periods and Bergman kernels.
-/
import Canon.Analysis.Complex.TopologicalRecursion.BergmanKernel
import Canon.Analysis.Complex.TopologicalRecursion.LogCurve
import Canon.Lemmas.FurtherTheory.LogCurve.GenusTwo
import Canon.Lemmas.FurtherTheory.LogCurve.OtherKernels
import Canon.Lemmas.FurtherTheory.LogCurve.Sphere
import Canon.Lemmas.FurtherTheory.LogCurve.SquareTorus
import Canon.Lemmas.FurtherNotions.LogCurve.SquareTorusConstant

/-!
# Cycles, periods and Bergman kernels

* a symplectic basis is a canonical system of loops, as many as the genus;
* it has unique period data, whose matrix lies in the Siegel upper half space, and a unique
  normalised Bergman kernel, whose integrals over the `B` cycles are the holomorphic forms;
* any other Bergman kernel differs from it by a quadratic form in the holomorphic forms;
* the torus `ℂ / (ℤ + iℤ)` has a horizontal and a vertical loop as a symplectic basis, with
  `η = dz`, `τ = i` and the kernel `(℘ (z - w) + π) dz dw`; loops in the wrong order, or that meet
  twice, are none, nor are curves that are not closed or not smooth; the sphere has the empty one.
* on a hyperelliptic curve of genus two, four ovals over segments between roots are one.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold ContDiff OnePoint Real

namespace TopologicalRecursion.LogCurveSanity

section General

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X}

/-- A symplectic basis is a canonical system of loops, as many as the genus. -/
theorem isMarking_iff : IsMarking A B ↔ RiemannSurface.IsCanonicalLoopSystem A B ∧
    Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) = g :=
  FurtherTheory.Marking.isMarking_iff

/-- It has unique period data. -/
theorem existsUnique_isPeriodData (h : IsMarking A B) :
    ∃! d : (Fin g → X → ℂ) × Matrix (Fin g) (Fin g) ℂ, IsPeriodData A B d.1 d.2 := by
  obtain ⟨η, τ, hη⟩ := FurtherTheory.Marking.exists_isPeriodData h
  exact ⟨(η, τ), hη, fun d hd => Prod.ext (FurtherTheory.Marking.eq_of_isPeriodData hη hd).1
    (FurtherTheory.Marking.eq_of_isPeriodData hη hd).2⟩

variable {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}

/-- The matrix of the periods is symmetric with positive definite imaginary part. -/
theorem isSymm_and_posDef (hη : IsPeriodData A B η τ) : τ.IsSymm ∧ (τ.map Complex.im).PosDef :=
  FurtherTheory.Marking.isSymm_and_posDef hη

/-- There is a normalised Bergman kernel. -/
theorem exists_isNormalised (h : IsMarking A B) : ∃ K, IsNormalised h K :=
  FurtherTheory.Marking.exists_isNormalised h

/-- It is unique. -/
theorem eq_of_isNormalised {h : IsMarking A B} {K K' : X → X → ℂ} (hK : IsNormalised h K)
    (hK' : IsNormalised h K') {p q : X} (hpq : p ≠ q) : K' p q = K p q :=
  FurtherTheory.Marking.eq_of_isNormalised hK hK' hpq

/-- Its integrals over the `B` cycles are the holomorphic forms. -/
theorem integralAlong_cycleB (hη : IsPeriodData A B η τ) {K : X → X → ℂ}
    (hK : IsNormalised hη.isMarking K) (j : Fin g) {p : X} (hA : ∀ i, p ∉ range (A i))
    (hB : ∀ i, p ∉ range (B i)) : integralAlong (K p) (B j) = 2 * π * Complex.I * η j p :=
  FurtherTheory.Marking.integralAlong_cycleB hη hK j hA hB

/-- It is the symmetric kernel that is a Bergman kernel for the `A` cycles in the sense of
`TopologicalRecursion.IsBergmanKernel`. -/
theorem isNormalised_iff {h : IsMarking A B} {K : X → X → ℂ} :
    IsNormalised h K ↔ (∀ p q, K p q = K q p) ∧ IsBergmanKernel A K := by
  have hA : ∀ i, A i '' Icc 0 1 = range (A i) := fun i => by
    simpa using (h.periodic i).1.image_Icc one_pos 0
  refine ⟨fun hK => ⟨hK.symm, ?_⟩, fun ⟨hs, hK⟩ => ?_⟩
  · have h1 : ∀ q, (fun p => K p q) = K q := fun q => funext fun p => hK.symm p q
    simp only [IsBergmanKernel, h1, ← one_div, hA]
    exact fun q => ⟨fun p hp => hK.analyticAt p q hp, hK.diagonal q,
      fun i hq => hK.integralAlong_eq_zero i q hq⟩
  · have h1 : ∀ q, (fun p => K p q) = K q := fun q => funext fun p => hs p q
    simp only [IsBergmanKernel, h1, ← one_div, hA] at hK
    exact ⟨hs, fun p q hp => (hK q).1 p hp, fun q => (hK q).2.1, fun i p hp => (hK p).2.2 i hp⟩

/-- Another Bergman kernel is the normalised one plus a quadratic form in the holomorphic forms. -/
theorem exists_kappa (hη : IsPeriodData A B η τ) {K K' : X → X → ℂ}
    (hK : IsNormalised hη.isMarking K) (hs : ∀ p q, K' p q = K' q p)
    (hK' : IsBergmanKernel (Fin.elim0 : Fin 0 → ℝ → X) K') :
    ∃ κ : Matrix (Fin g) (Fin g) ℂ, κ.IsSymm ∧
      ∀ p q, p ≠ q → K' p q = modifiedBergmanKernel K η κ p q := by
  have h : ∀ q, (fun p => K' p q) = K' q := fun q => funext fun p => hs p q
  simp only [IsBergmanKernel, h, ← one_div] at hK'
  exact FurtherTheory.Marking.exists_isSymm_eq_add hη hK hs fun p => ⟨(hK' p).1, (hK' p).2.1⟩

omit [CompactSpace X] [ConnectedSpace X] in
/-- In every chart the form `df / f` is a logarithmic derivative. -/
theorem chartCoeff_dlog (f : X → ℂ) {a : X} {z : ℂ} (hz : z ∈ (extChartAt 𝓘(ℂ) a).target) :
    chartCoeff (dlog f) a z = logDeriv (f ∘ (extChartAt 𝓘(ℂ) a).symm) z :=
  TopologicalRecursion.chartCoeff_dlog f hz

end General

section Torus

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin.Torus

attribute [local instance] riemannSurface

/-- A horizontal and a vertical loop on the torus are a symplectic basis. -/
theorem isMarking_torus : IsMarking (cycleA 0) (cycleB 0) :=
  FurtherTheory.SquareTorus.isMarking 0 0

/-- On the torus a symplectic basis has one pair of cycles. -/
theorem exists_isMarking_torus_iff (g : ℕ) :
    (∃ A B : Fin g → ℝ → SquareTorus, IsMarking A B) ↔ g = 1 :=
  ⟨fun ⟨_, _, h⟩ => (FurtherTheory.Marking.finrank_eq h).symm.trans
    (FurtherTheory.Marking.finrank_eq isMarking_torus), fun h => by
      subst h
      exact ⟨_, _, isMarking_torus⟩⟩

/-- In the other order the loops are no symplectic basis: `B` has to cross `A` to the left. -/
theorem not_isMarking_torus_swap : ¬IsMarking (cycleB 0) (cycleA 0) := fun h => by
  have h1 := h.crossing 0 0 0 (by simp [cycleA, cycleB, loop])
  rw [cycleA, cycleB, FurtherTheory.SquareTorus.velocity_loop,
    FurtherTheory.SquareTorus.velocity_loop] at h1
  norm_num at h1

/-- The horizontal loop and one that winds twice in the vertical direction are none: they meet in
two points. -/
theorem not_isMarking_torus_twice :
    ¬IsMarking (cycleA 0) fun _ : Fin 1 => loop 0 (1 + 2 * Complex.I) := fun h => by
  obtain ⟨q, -, hq⟩ := h.meet 0
  have h1 := hq (loop 0 (1 + 2 * Complex.I) 0) ⟨⟨0, by simp [cycleA, loop]⟩, 0, rfl⟩
  have h2 := hq (loop 0 (1 + 2 * Complex.I) (1 / 2)) ⟨⟨1 / 2, ?_⟩, 1 / 2, rfl⟩
  · obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (h1.trans h2.symm)
    have h3 := congrArg Complex.re he
    simp at h3
    have h4 : ((2 * a : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h5 : 2 * a = 1 := by exact_mod_cast h4
    omega
  · show proj _ = proj _
    rw [← proj_add_int _ 0 1]
    congr 1
    push_cast
    ring

/-- Half of the horizontal loop is no cycle. -/
theorem not_isMarking_halfA : ¬IsMarking (halfA 0) (cycleB 0) := fun h => by
  obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (((h.periodic 0).1 0).symm :)
  have h3 := congrArg Complex.re he
  simp at h3
  have h4 : ((2 * a : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h5 : 2 * a = 1 := by exact_mod_cast h4
  omega

/-- Nor is a curve with jumps. -/
theorem not_isMarking_jumpA : ¬IsMarking (jumpA 0) (cycleB (1 / 4)) := fun h => by
  have h1 := ((h.contMDiff 0).1.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 := ((contMDiff_loop ((0 : ℝ) * Complex.I) 1).continuous.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have h3 := tendsto_nhds_unique (h1.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    have h4 : Int.fract t = t := Int.fract_eq_self.2 ⟨ht.1.le, ht.2.trans (by norm_num)⟩
    rw [jumpA, jumpShift, if_neg (by rw [h4]; exact not_or.2 ⟨ht.1.ne', ht.2.ne⟩)]
    rfl)) h2
  rw [jumpA, jumpShift, if_pos (by simp)] at h3
  obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (show proj _ = proj _ from h3.symm)
  have h4 := congrArg Complex.re he
  simp at h4
  have h5 : ((2 * a : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h6 : 2 * a = 1 := by exact_mod_cast h5
  omega

/-- The normalised form is `dz` and its other period is `i`. -/
theorem isPeriodData_torus :
    IsPeriodData (cycleA 0) (cycleB 0) (fun _ _ => 1) !![Complex.I] :=
  FurtherTheory.SquareTorus.isPeriodData 0 0

/-- In the other order the loops have no period data. -/
theorem not_isPeriodData_torus_swap (η : Fin 1 → SquareTorus → ℂ) (τ : Matrix (Fin 1) (Fin 1) ℂ) :
    ¬IsPeriodData (cycleB 0) (cycleA 0) η τ := fun h => not_isMarking_torus_swap h.isMarking

/-- The Bergman kernel `(℘ (z - w) + k) dz dw` is normalised for one `k` only. -/
theorem isNormalised_torus (h : IsMarking (cycleA 0) (cycleB 0)) (k : ℂ) :
    IsNormalised h (fun p q => bergman p q + k) ↔ k = -FurtherTheory.SquareTorus.constantC :=
  FurtherTheory.SquareTorus.isNormalised_iff 0 0 k

/-- This constant is `π`, as the integral over the vertical loop is `2πi`. -/
theorem isNormalised_torus_iff_eq_pi (h : IsMarking (cycleA 0) (cycleB 0)) (k : ℂ) :
    IsNormalised h (fun p q => bergman p q + k) ↔ k = π := by
  rw [isNormalised_torus, FurtherNotions.SquareTorus.constantC_eq, neg_neg]

end Torus

/-- On the hyperelliptic curve `y² = (1 - x²) (x² - 144/169) (x² - 9/25)` of genus two the ovals over
the two outer segments between its roots and those over the segments next to them are a symplectic
basis. -/
theorem isMarking_genusTwo :
    IsMarking FurtherTheory.GenusTwo.cycleA FurtherTheory.GenusTwo.cycleB :=
  isMarking_iff.2
    ⟨FurtherTheory.GenusTwo.isCanonicalLoopSystem, FurtherTheory.GenusTwo.finrank_eq_two⟩

section Sphere

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- On the sphere a symplectic basis has no cycles. -/
theorem exists_isMarking_sphere_iff (g : ℕ) :
    (∃ A B : Fin g → ℝ → OnePoint ℂ, IsMarking A B) ↔ g = 0 :=
  ⟨fun ⟨_, _, h⟩ => FurtherTheory.Sphere.eq_zero_of_isMarking h, fun h => by
    subst h
    exact ⟨Fin.elim0, Fin.elim0, FurtherTheory.Sphere.isMarking _ _⟩⟩

/-- The Bergman kernel of the sphere is `ds dt / (s - t)²`. -/
theorem sphere_bergman {A B : Fin 0 → ℝ → OnePoint ℂ} (h : IsMarking A B)
    {K : OnePoint ℂ → OnePoint ℂ → ℂ} (hK : IsNormalised h K) {s t : ℂ} (hst : s ≠ t) :
    K s t = 1 / (s - t) ^ 2 :=
  FurtherTheory.Marking.eq_of_isNormalised (FurtherTheory.SphereForms.isNormalised h) hK
    fun e => hst (OnePoint.coe_injective e)

end Sphere

end TopologicalRecursion.LogCurveSanity

end
