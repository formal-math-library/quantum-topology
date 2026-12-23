/-
The Gauss equation for the curvature of a metric in coordinates.
-/
import Canon.Lemmas.Riemannian.CurvatureTensor

/-!
# The Gauss equation

A smooth immersion `s` of an open set `U` of `E` into an open set `V` of `F` carries a metric `g`
on `V` to the metric `Checks.inducedMetric g s` on `U`.  The Christoffel symbols of the two
metrics differ by the second fundamental form `Checks.secondForm g s`, which is normal to the
image, and their curvatures are related by the Gauss equation.

## Main statements

* `Checks.isMetricOn_inducedMetric`: the induced metric is a metric.
* `Checks.apply_secondForm_fderiv`: the second fundamental form is normal to the image.
* `Checks.inducedMetric_curvature`: the Gauss equation.
* `Checks.sectionalCurvature_inducedMetric`: the Gauss equation for the sectional curvature.
-/

open Filter Riemannian
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {g : F → F →L[ℝ] F →L[ℝ] ℝ} {s : E → F} {U : Set E} {V : Set F} {y : E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The metric which the map `s` induces from the metric `g`: the inner product of `u` and `v` at
`z` is that of their images under the derivative of `s`. -/
def inducedMetric (g : F → F →L[ℝ] F →L[ℝ] ℝ) (s : E → F) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (g (s z)).bilinearComp (fderiv ℝ s z) (fderiv ℝ s z)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The values of the induced metric. -/
@[simp]
theorem inducedMetric_apply (g : F → F →L[ℝ] F →L[ℝ] ℝ) (s : E → F) (z u v : E) :
    inducedMetric g s z u v = g (s z) (fderiv ℝ s z u) (fderiv ℝ s z v) :=
  rfl

omit [FiniteDimensional ℝ F] in
/-- The metric induced by a smooth immersion is a metric. -/
theorem isMetricOn_inducedMetric (hg : IsMetricOn g V) (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ s U)
    (hsV : Set.MapsTo s U V) (hi : ∀ z ∈ U, Function.Injective (fderiv ℝ s z)) :
    IsMetricOn (inducedMetric g s) U where
  isOpen := hU
  contDiffOn := by
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ s) U := hs.fderiv_of_isOpen hU (by simp)
    refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => ?_
    exact ((hg.contDiffOn.comp hs hsV).clm_apply (hd.clm_apply contDiffOn_const)).clm_apply
      (hd.clm_apply contDiffOn_const)
  symm z u v := hg.symm _ _ _
  pos z hz u hu := hg.pos _ (hsV hz) _ fun h => hu (hi z hz (by simpa using h))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The second fundamental form of the map `s` into a space with the metric `g`: the difference of
the covariant derivatives of the ambient metric and of the induced one. -/
def secondForm (g : F → F →L[ℝ] F →L[ℝ] ℝ) (s : E → F) (z u v : E) : F :=
  fderiv ℝ (fderiv ℝ s) z u v + christoffel g (s z) (fderiv ℝ s z u) (fderiv ℝ s z v) -
    fderiv ℝ s z (christoffel (inducedMetric g s) z u v)

/-- The second fundamental form is normal to the image. -/
theorem apply_secondForm_fderiv (hg : IsMetricOn g V) (hm : IsMetricOn (inducedMetric g s) U)
    (hy : y ∈ U) (hsy : s y ∈ V) (hs : ContDiffAt ℝ 2 s y) (u v x : E) :
    g (s y) (secondForm g s y u v) (fderiv ℝ s y x) = 0 := by
  set A := fderiv ℝ s y with hA
  set B := fderiv ℝ (fderiv ℝ s) y with hB
  have hBs : ∀ a b, B a b = B b a := fun a b => (hs.isSymmSndFDerivAt (by simp)).eq a b
  have hsd : HasFDerivAt s A y := (hs.differentiableAt (by simp)).hasFDerivAt
  have hAd : HasFDerivAt (fderiv ℝ s) B y :=
    ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hmd : DifferentiableAt ℝ (inducedMetric g s) y :=
    (hm.contDiffAt hy).differentiableAt (by simp)
  have hgd : HasFDerivAt g (fderiv ℝ g (s y)) (s y) :=
    ((hg.contDiffAt hsy).differentiableAt (by simp)).hasFDerivAt
  have hd : ∀ w a b, fderiv ℝ (inducedMetric g s) y w a b =
      fderiv ℝ g (s y) (A w) (A a) (A b) + g (s y) (B w a) (A b) + g (s y) (A a) (B w b) :=
    fun w a b => by
      have h := ((hgd.comp y hsd).clm_apply (hAd.clm_apply (hasFDerivAt_const a y))).clm_apply
        (hAd.clm_apply (hasFDerivAt_const b y))
      have e : fderiv ℝ (fun z => inducedMetric g s z a b) y w = _ :=
        congrArg (fun L : E →L[ℝ] ℝ => L w) h.fderiv
      rw [fderiv_bilin_apply hmd] at e
      simp [← hA] at e
      linarith
  have h1 : g (s y) (A (christoffel (inducedMetric g s) y u v)) (A x) =
      christoffelLower (inducedMetric g s) y u v x := by
    rw [← inducedMetric_apply, christoffel, (hm.isInvertible hy).self_apply_inverse]
  have h2 : g (s y) (christoffel g (s y) (A u) (A v)) (A x) =
      christoffelLower g (s y) (A u) (A v) (A x) := by
    rw [christoffel, (hg.isInvertible hsy).self_apply_inverse]
  rw [secondForm, map_sub, map_add, sub_apply, add_apply, ← hA, ← hB, h1, h2,
    christoffelLower_eq, christoffelLower_eq, hd, hd, hd, hBs v u, hBs x u, hBs x v,
    hg.symm (s y) (B u x) (A v), hg.symm (s y) (A u) (B v x)]
  ring

/-- **The Gauss equation.** -/
theorem inducedMetric_curvature (hg : IsMetricOn g V) (hm : IsMetricOn (inducedMetric g s) U)
    (hy : y ∈ U) (hsV : Set.MapsTo s U V) (hs : ContDiffOn ℝ ∞ s U) (u v w x : E) :
    inducedMetric g s y (curvature (inducedMetric g s) y u v w) x =
      g (s y) (curvature g (s y) (fderiv ℝ s y u) (fderiv ℝ s y v) (fderiv ℝ s y w))
          (fderiv ℝ s y x) +
        g (s y) (secondForm g s y u x) (secondForm g s y v w) -
        g (s y) (secondForm g s y v x) (secondForm g s y u w) := by
  have hU := hm.isOpen.mem_nhds hy
  have hsy := hsV hy
  have hs3 : ContDiffAt ℝ 3 s y := (hs.contDiffAt hU).of_le (WithTop.coe_le_coe.2 le_top)
  set m := inducedMetric g s with hmdef
  set A := fderiv ℝ s y with hA
  set B := fderiv ℝ (fderiv ℝ s) y with hB
  set C := christoffelCLM m with hC
  set C' := christoffelCLM g with hC'
  set T := fderiv ℝ (fderiv ℝ (fderiv ℝ s)) y with hT
  set N := secondForm g s y with hN
  have hT3 : ContDiffAt ℝ 2 (fderiv ℝ s) y := hs3.fderiv_right (by norm_num)
  have hTs : ∀ a b c, T a b c = T b a c := fun a b c =>
    congrArg (fun L : E →L[ℝ] F => L c) ((hT3.isSymmSndFDerivAt (by simp)).eq a b)
  have hBs : ∀ a b, B a b = B b a := fun a b =>
    ((hs3.of_le (by norm_num)).isSymmSndFDerivAt (n := 2) (by simp)).eq a b
  have hsd : HasFDerivAt s A y := (hs3.differentiableAt (by simp)).hasFDerivAt
  have hAd : HasFDerivAt (fderiv ℝ s) B y := (hT3.differentiableAt (by simp)).hasFDerivAt
  have hBd : HasFDerivAt (fderiv ℝ (fderiv ℝ s)) T y :=
    ((hT3.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hCd : HasFDerivAt C (fderiv ℝ C y) y := (hm.differentiableAt_christoffelCLM hy).hasFDerivAt
  have hC'd : HasFDerivAt C' (fderiv ℝ C' (s y)) (s y) :=
    (hg.differentiableAt_christoffelCLM hsy).hasFDerivAt
  have hgd : HasFDerivAt g (fderiv ℝ g (s y)) (s y) :=
    ((hg.contDiffAt hsy).differentiableAt (by simp)).hasFDerivAt
  have hperp : ∀ᶠ z in 𝓝 y, ∀ p q x, g (s z) (secondForm g s z p q) (fderiv ℝ s z x) = 0 := by
    filter_upwards [hU] with z hz p q x
    exact apply_secondForm_fderiv hg hm hz (hsV hz)
      ((hs.contDiffAt (hm.isOpen.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)) p q x
  have h0 : ∀ p q x, g (s y) (N p q) (A x) = 0 := hperp.self_of_nhds
  have hNe : ∀ p q, N p q = B p q + C' (s y) (A p) (A q) - A (C y p q) := fun p q => rfl
  have hND : ∀ r p q, HasFDerivAt (fun z => secondForm g s z p q)
      (fderiv ℝ (fun z => secondForm g s z p q) y) y ∧
      fderiv ℝ (fun z => secondForm g s z p q) y r = T r p q +
        (fderiv ℝ C' (s y) (A r) (A p) (A q) + C' (s y) (B r p) (A q) +
          C' (s y) (A p) (B r q)) - (B r (C y p q) + A (fderiv ℝ C y r p q)) := fun r p q => by
    have e1 := (((hBd.clm_apply (hasFDerivAt_const p y)).clm_apply (hasFDerivAt_const q y)).add
      (((hC'd.comp y hsd).clm_apply (hAd.clm_apply (hasFDerivAt_const p y))).clm_apply
        (hAd.clm_apply (hasFDerivAt_const q y)))).sub
      (hAd.clm_apply ((hCd.clm_apply (hasFDerivAt_const p y)).clm_apply (hasFDerivAt_const q y)))
    have e2 : HasFDerivAt (fun z => secondForm g s z p q) _ y := e1
    refine ⟨e2.differentiableAt.hasFDerivAt, ?_⟩
    rw [e2.fderiv]
    simp [← hA]
    abel
  have hcomp : ∀ r a b, fderiv ℝ g (s y) r a b = g (s y) (C' (s y) r a) b +
      g (s y) a (C' (s y) r b) := fun r a b => by
    simpa [hC'] using fderiv_eq_christoffel hg.symm (hg.isInvertible hsy) r a b
  have key : ∀ r p q, g (s y) (fderiv ℝ (fun z => secondForm g s z p q) y r) (A x) +
      g (s y) (C' (s y) (A r) (N p q)) (A x) = -g (s y) (N p q) (N r x) := fun r p q => by
    have e := ((hgd.comp y hsd).clm_apply (hND r p q).1).clm_apply
      (hAd.clm_apply (hasFDerivAt_const x y))
    have e' := congrArg (fun L : E →L[ℝ] ℝ => L r) (e.unique
      ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq (hperp.mono fun z hz => hz p q x)))
    have h3 : g (s y) (N p q) (N r x) = g (s y) (N p q) (B r x) +
        g (s y) (N p q) (C' (s y) (A r) (A x)) := by
      rw [hNe r x, map_sub, map_add, h0, sub_zero]
    simp [← hA, hcomp] at e'
    linarith
  have k1 := key u v w
  have k2 := key v u w
  have k3 := h0 u (C y v w) x
  have k4 := h0 v (C y u w) x
  have e1 : C' (s y) (A u) (N v w) = C' (s y) (A u) (B v w) +
      C' (s y) (A u) (C' (s y) (A v) (A w)) - C' (s y) (A u) (A (C y v w)) := by
    rw [hNe, map_sub, map_add]
  have e2 : C' (s y) (A v) (N u w) = C' (s y) (A v) (B u w) +
      C' (s y) (A v) (C' (s y) (A u) (A w)) - C' (s y) (A v) (A (C y u w)) := by
    rw [hNe, map_sub, map_add]
  rw [(hND u v w).2, e1, hTs u v w, hBs u v] at k1
  rw [(hND v u w).2, e2] at k2
  rw [hNe] at k3 k4
  rw [hm.curvature_eq hy, hg.curvature_eq hsy, hmdef, inducedMetric_apply, ← hmdef, ← hA, ← hC,
    ← hC', hg.symm (s y) (N u x), hg.symm (s y) (N v x)]
  simp only [map_add, map_sub, add_apply, sub_apply] at k1 k2 k3 k4 ⊢
  linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The second fundamental form is symmetric. -/
theorem secondForm_comm (hg : ∀ z u v, g z u v = g z v u) (hs : ContDiffAt ℝ 2 s y) (u v : E) :
    secondForm g s y u v = secondForm g s y v u := by
  rw [secondForm, secondForm, (hs.isSymmSndFDerivAt (by simp)).eq u v, christoffel_comm hg,
    christoffel_comm (g := inducedMetric g s) (fun z a b => hg _ _ _) y u v]

/-- **The Gauss equation for the sectional curvature.** The sectional curvature of the induced
metric is that of the ambient one plus the determinant of the second fundamental form, divided by
the Gram determinant. -/
theorem sectionalCurvature_inducedMetric (hg : IsMetricOn g V)
    (hm : IsMetricOn (inducedMetric g s) U) (hy : y ∈ U) (hsV : Set.MapsTo s U V)
    (hs : ContDiffOn ℝ ∞ s U) (u v : E) :
    sectionalCurvature (inducedMetric g s) y u v =
      sectionalCurvature g (s y) (fderiv ℝ s y u) (fderiv ℝ s y v) +
        (g (s y) (secondForm g s y u u) (secondForm g s y v v) -
            g (s y) (secondForm g s y u v) (secondForm g s y u v)) /
          (inducedMetric g s y u u * inducedMetric g s y v v - inducedMetric g s y u v ^ 2) := by
  have hc := secondForm_comm hg.symm ((hs.contDiffAt (hm.isOpen.mem_nhds hy)).of_le
    (WithTop.coe_le_coe.2 le_top)) v u
  rw [sectionalCurvature, inducedMetric_curvature hg hm hy hsV hs, sectionalCurvature,
    hc, hg.symm (s y) (secondForm g s y v v)]
  simp only [inducedMetric_apply]
  rw [← add_div]
  congr 1
  ring

end Checks
