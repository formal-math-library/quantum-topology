/-
Gauge data with test residual coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.KernelTransport
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.BoundaryKernel
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GaugeGraphStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge

/-!
# Gauge data with test residual coordinates

The coordinates on the residual fields of a gauge fixing are enlarged by finitely many test
coordinates, two for each test form `β`: one for `β` and one for `dβ`.  In each new pair of forms
one is zero, so the kernel of the representatives and with it the derivative of the propagator are
unchanged, and the enlarged data still has what Stokes' theorem and the convergence of the state
use.  The variable of a vanishing form is dead: the state vanishes on every list containing it.

The side `inA t` says on which part of the boundary `β t` may pull back to something other than
zero: on `∂₁M` it is a representative for the `B`-fields, on `∂₂M` one for the `A`-fields.

## Main definitions

* `BVBFV.probeData`: the enlarged data.

## Main results

* `BVBFV.isStokesGaugeData_probeData`, `BVBFV.feynmanStateConverges_probeData`
* `BVBFV.pullback_chi_probeData`, `BVBFV.pullback_chiDual_probeData`
* `BVBFV.hiddenFacesVanish_probeData_iff`
* `BVBFV.feynmanState_eq_zero_of_residualForm_eq_zero`, `BVBFV.feynmanState_probeData_dead`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Cast

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {p q : ℕ}

/-- The value of a form with renamed degree is that of the form. -/
theorem sigma_castForm (h : p = q) (θ : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ) (x : X) :
    (⟨q, Manifold.LocalCohomology.castForm h θ x⟩ :
        Σ m, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) = ⟨p, θ x⟩ := by
  subst h
  rfl

/-- Renaming the degree of a form vanishing at a point. -/
theorem castForm_eq_zero_at (h : p = q) {θ : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} {x : X}
    (h0 : θ x = 0) : Manifold.LocalCohomology.castForm h θ x = 0 := by
  subst h
  exact h0

end Cast

section Dead

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

/-- A graph with a vanishing residual field has weight zero, so the state vanishes on a list with
a residual variable of vanishing form. -/
theorem feynmanState_eq_zero_of_residualForm_eq_zero (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N) {l : List (G.variables ι).Point} (a : Fin l.length)
    (ha : CompositeIndex.block? (l.get a).1 = none)
    (h0 : ∀ x, (residualForm (G := G) a x).2 = 0) :
    feynmanState V G oM oN l = 0 := by
  classical
  refine PowerSeries.ext fun k => ?_
  simp only [feynmanState, PowerSeries.coeff_mk, map_zero]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Γ hΓ => ?_)
  obtain ⟨h, hh, -⟩ := (Finset.mem_filter.1 hΓ).2.2.2 a ha
  have hI : graphIntegrand V G τ l Γ = fun _ _ _ => (0 : ℂ) := by
    funext x y w
    unfold graphIntegrand
    rw [wedgeValue_eq_zero_of_mem (q := (residualForm (G := G) a (h.point x y)).1) ?_,
      Complex.ofReal_zero, mul_zero]
    refine List.mem_map.2 ⟨(⟨_, 0⟩, some a),
      List.mem_append_right _ (List.mem_filterMap.2 ⟨h, mem_insertionList h, ?_⟩), rfl⟩
    simp only [HalfEdge.factor, hh, h0]
    rfl
  unfold graphWeight
  rw [hI]
  simp [configurationIntegral, configurationIntegrand, hbarMonomial]

end Dead

section Data

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf)
  {T : Type} [Fintype T] {p : T → ℕ} (inA : T → Bool) (hp : ∀ t, p t ≤ n)
  (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ)

/-- The test forms: `β t` and its derivative. -/
def probeForm : ∀ te : T × Bool,
    (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p te.1 + te.2.toNat)]→L[ℝ] ℝ
  | (t, false) => β t
  | (t, true) => Manifold.extDeriv (𝓡∂ (n + 1)) (β t)

variable (n p) in
/-- The degree for the `A`-fields of a test coordinate. -/
def probeDegree (te : T × Bool) : ℕ :=
  bif inA te.1 then n + 1 - (p te.1 + te.2.toNat) else p te.1 + te.2.toNat

omit [Fintype T] in
include hp in
/-- The degree of a test coordinate does not exceed the dimension. -/
theorem probeDegree_le (te : T × Bool) : probeDegree n p inA te ≤ n + 1 := by
  have := hp te.1
  have := te.2.toNat_le
  cases h : inA te.1 <;> simp only [probeDegree, h, cond_true, cond_false] <;> omega

/-- The representative for the `A`-fields of a test coordinate. -/
def probeChi (te : T × Bool) :
    (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (probeDegree n p inA te)]→L[ℝ] ℝ :=
  if h : inA te.1 = false then
    Manifold.LocalCohomology.castForm
      (show p te.1 + te.2.toNat = probeDegree n p inA te by simp [probeDegree, h]) (probeForm β te)
  else 0

/-- The representative for the `B`-fields of a test coordinate. -/
def probeChiDual (te : T × Bool) : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x
    [⋀^Fin (n + 1 - probeDegree n p inA te)]→L[ℝ] ℝ :=
  if h : inA te.1 = true then
    Manifold.LocalCohomology.castForm
      (show p te.1 + te.2.toNat = n + 1 - probeDegree n p inA te by
        have := hp te.1
        have := te.2.toNat_le
        simp only [probeDegree, h, cond_true]
        omega) (probeForm β te)
  else 0

/-- The forms of a gauge fixing in the coordinates of `c`, with the test coordinates `(t, false)`
for `β t` and `(t, true)` for its derivative added. -/
def probeData : GaugeData n P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := c.gaugeData.Res ⊕ (T × Bool)
  deg r := Sum.elim c.gaugeData.deg (probeDegree n p inA) r
  chi
    | Sum.inl r => c.gaugeData.chi r
    | Sum.inr te => probeChi inA β te
  chiDual
    | Sum.inl r => c.gaugeData.chiDual r
    | Sum.inr te => probeChiDual inA hp β te
  eta := gf.propagator

variable {inA} {hp} {β}

omit [Fintype T] in
/-- A test form is smooth. -/
theorem isSmoothForm_probeForm (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t)) :
    ∀ te, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (probeForm β te)
  | (t, false) => hβ t
  | (t, true) => (hβ t).extDeriv

omit [Fintype T] in
/-- The test forms are closed under the derivative. -/
theorem extDeriv_probeForm_true (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t)) (t : T) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (probeForm β (t, true)) = 0 :=
  Manifold.extDeriv_extDeriv (hβ t)

omit [Fintype T] in
/-- The pullbacks of `β` and of its derivative vanish on an open set of the boundary together. -/
theorem pullback_probeForm (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t)) {t : T}
    {U : Set P.N} (hU : IsOpen U)
    (h0 : ∀ y ∈ U, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0) :
    ∀ e, ∀ y ∈ U, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (probeForm β (t, e)) y = 0
  | false => h0
  | true => fun y hy => by
    show Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (Manifold.extDeriv (𝓡∂ (n + 1)) (β t)) y = 0
    rw [← Manifold.extDeriv_pullback (hβ t) P.smooth_incl,
      Manifold.extDeriv_congr_of_eqOn (η' := 0) hU (fun z hz => h0 z hz) hy]
    have hθ : Manifold.IsSmoothForm (𝓡∂ (n + 1))
        (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ) :=
      Manifold.isSmoothForm_zero
    have hf : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (fun _ : P.N => P.incl y) := contMDiff_const
    have hc : Manifold.extDeriv (𝓡 n) (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1))
          (fun _ : P.N => P.incl y)
          (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ)) y =
        Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (fun _ : P.N => P.incl y)
          (Manifold.extDeriv (𝓡∂ (n + 1))
            (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ)) y := by
      rw [Manifold.extDeriv_pullback hθ hf]
    rw [Manifold.pullback_zero] at hc
    refine hc.trans (ContinuousAlternatingMap.ext fun v => ?_)
    have hm : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (fun _ : P.N => P.incl y) y = 0 := mfderiv_const
    have hv := DFunLike.congr_fun hm (v 0)
    exact ContinuousAlternatingMap.map_coord_zero
      (Manifold.extDeriv (𝓡∂ (n + 1))
        (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ) (P.incl y))
      (m := fun i => mfderiv (𝓡 n) (𝓡∂ (n + 1)) (fun _ : P.N => P.incl y) y (v i)) 0 hv

omit [Fintype T] in
/-- The vanishing representative of a test coordinate on `∂₁M`. -/
theorem probeChi_eq_zero {te : T × Bool} (h : inA te.1 = true) :
    probeChi (n := n) (P := P) inA β te = 0 :=
  dif_neg (by simp [h])

omit [Fintype T] in
/-- The vanishing representative of a test coordinate on `∂₂M`. -/
theorem probeChiDual_eq_zero {te : T × Bool} (h : inA te.1 = false) :
    probeChiDual (n := n) (P := P) inA hp β te = 0 :=
  dif_neg (by simp [h])

omit [Fintype T] in
/-- The value of the representative of a test coordinate on `∂₂M`. -/
theorem probeChi_apply {te : T × Bool} (h : inA te.1 = false) (x : P.M) :
    (⟨probeDegree n p inA te, probeChi inA β te x⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) =
      ⟨p te.1 + te.2.toNat, probeForm β te x⟩ := by
  rw [probeChi, dif_pos h]
  exact sigma_castForm _ (probeForm β te) x

omit [Fintype T] in
/-- The value of the representative of a test coordinate on `∂₁M`. -/
theorem probeChiDual_apply {te : T × Bool} (h : inA te.1 = true) (x : P.M) :
    (⟨n + 1 - probeDegree n p inA te, probeChiDual inA hp β te x⟩ :
        HomForm (EuclideanSpace ℝ (Fin (n + 1)))) =
      ⟨p te.1 + te.2.toNat, probeForm β te x⟩ := by
  rw [probeChiDual, dif_pos h]
  exact sigma_castForm _ (probeForm β te) x

variable (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))

include hβ in
/-- The representatives for the `A`-fields are smooth. -/
theorem isSmoothForm_chi_probeData :
    ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) ((probeData c inA hp β).chi r)
  | Sum.inl r => (isStokesGaugeData_gaugeData c).smooth_chi r
  | Sum.inr te => by
    show Manifold.IsSmoothForm (𝓡∂ (n + 1)) (probeChi inA β te)
    unfold probeChi
    split
    · exact isSmoothForm_castForm _ (isSmoothForm_probeForm hβ te)
    · exact Manifold.isSmoothForm_zero

include hβ in
/-- The representatives for the `B`-fields are smooth. -/
theorem isSmoothForm_chiDual_probeData :
    ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) ((probeData c inA hp β).chiDual r)
  | Sum.inl r => (isStokesGaugeData_gaugeData c).smooth_chiDual r
  | Sum.inr te => by
    show Manifold.IsSmoothForm (𝓡∂ (n + 1)) (probeChiDual inA hp β te)
    unfold probeChiDual
    split
    · exact isSmoothForm_castForm _ (isSmoothForm_probeForm hβ te)
    · exact Manifold.isSmoothForm_zero

include hβ in
/-- **The enlarged data has what Stokes' theorem uses**: the derivative of the propagator is the
sum over all its coordinates. -/
theorem isStokesGaugeData_probeData : IsStokesGaugeData P (probeData c inA hp β) where
  incl_eq := rfl
  isClopen_aPart := P.isClopen_aPart
  smooth_eta := gf.isPropagator.1
  smooth_chi := isSmoothForm_chi_probeData c hβ
  smooth_chiDual := isSmoothForm_chiDual_probeData c hβ
  deg_le
    | Sum.inl r => (isStokesGaugeData_gaugeData c).deg_le r
    | Sum.inr te => probeDegree_le inA hp te
  extDeriv_eta x hx w := by
    refine ((isStokesGaugeData_gaugeData c).extDeriv_eta x hx w).trans
      (Eq.symm ((Fintype.sum_sum_type _).trans ?_))
    refine (add_eq_left).2 (Finset.sum_eq_zero fun te _ => mul_eq_zero_of_right _ ?_)
    show crossValue (probeChi inA β te x.1) (probeChiDual inA hp β te x.2) w = 0
    cases h : inA te.1
    · rw [probeChiDual_eq_zero h]
      exact wedgeValue_eq_zero_of_mem (q := n + 1 - probeDegree n p inA te)
        (List.mem_cons_of_mem _ (List.mem_singleton.2
          (congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun _ => rfl)))) w
    · rw [probeChi_eq_zero h]
      exact wedgeValue_eq_zero_of_mem (q := probeDegree n p inA te)
        (List.mem_cons.2 (Or.inl
          (congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun _ => rfl)))) w

include hβ in
/-- The state of the enlarged data converges. -/
theorem feynmanStateConverges_probeData {ι : Type} (V : Interaction n P.M ι) :
    FeynmanStateConverges V (probeData c inA hp β) P.orientation P.boundaryOrientation := by
  intro k τ l Γ hΓ
  obtain ⟨L, ς, hL, heq⟩ := exists_graphIntegrand_eq (G := probeData c inA hp β)
    (isSmoothForm_chi_probeData c hβ) (isSmoothForm_chiDual_probeData c hβ) Γ hΓ
  rw [funext fun x => funext fun y => funext fun w => heq x y w]
  exact isConfigurationIntegrable_regular rfl gf.isPropagator.1 L hL ς

variable (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
  Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)

include hβ hβ0 in
/-- The representatives for the `A`-fields pull back to zero on `∂₁M`. -/
theorem pullback_chi_probeData :
    ∀ r, ∀ y ∈ P.aPart,
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl ((probeData c inA hp β).chi r) y = 0
  | Sum.inl r => (gf.repA _ (c.basisA r.1 r.2)).1.2.2
  | Sum.inr te => fun y hy => by
    show Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (probeChi inA β te) y = 0
    unfold probeChi
    split
    · rename_i h
      have h0 := pullback_probeForm hβ P.isClopen_aPart.isOpen (t := te.1)
        (fun z hz => hβ0 te.1 z (by simp [h, PolarisedManifold.bPart, hz])) te.2 y hy
      rw [pullback_castForm]
      exact castForm_eq_zero_at _ h0
    · rw [Manifold.pullback_zero]
      rfl

include hβ hβ0 in
/-- The representatives for the `B`-fields pull back to zero on `∂₂M`. -/
theorem pullback_chiDual_probeData :
    ∀ r, ∀ y ∈ P.bPart,
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl ((probeData c inA hp β).chiDual r) y = 0
  | Sum.inl r => (gf.repB _ (c.basisB r.1 r.2)).1.2.2
  | Sum.inr te => fun y hy => by
    show Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (probeChiDual inA hp β te) y = 0
    unfold probeChiDual
    split
    · rename_i h
      have h0 := pullback_probeForm hβ P.isClopen_aPart.compl.isOpen (t := te.1)
        (fun z hz => hβ0 te.1 z (by simpa [h] using hz)) te.2 y hy
      rw [pullback_castForm]
      exact castForm_eq_zero_at _ h0
    · rw [Manifold.pullback_zero]
      rfl

/-- **Hidden faces do not see test coordinates.** -/
theorem hiddenFacesVanish_probeData_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Interaction n P.M ι) :
    HiddenFacesVanish V (probeData c inA hp β) ↔ HiddenFacesVanish V c.gaugeData :=
  (hiddenFacesVanish_boundaryData_iff (probeData c inA hp β)).symm.trans
    (hiddenFacesVanish_boundaryData_iff c.gaugeData)

/-- **A dead test coordinate kills the state**: it is zero on a list with a variable of the
vanishing form of a test coordinate. -/
theorem feynmanState_probeData_dead {ι : Type} (V : Interaction n P.M ι)
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) P.M) (oN : Manifold.Orientation (𝓡 n) P.N)
    {l : List ((probeData c inA hp β).variables ι).Point} {i : ι} {te : T × Bool}
    (hl : ∃ x ∈ l, x.1 = Sum.inl (inA te.1, i, Sum.inr te)) :
    feynmanState V (probeData c inA hp β) oM oN l = 0 := by
  obtain ⟨x, hx, hx1⟩ := hl
  obtain ⟨a, rfl⟩ := List.get_of_mem hx
  refine feynmanState_eq_zero_of_residualForm_eq_zero oM oN a
    (by rw [hx1]; rfl) fun z => ?_
  unfold residualForm
  revert hx1
  rcases l.get a with ⟨(⟨b, j, r⟩ | s), v⟩
  · intro hx1
    cases hx1
    cases h : inA te.1
    · show (show ℝ from v) • probeChiDual inA hp β te z = 0
      rw [probeChiDual_eq_zero h]
      exact smul_zero _
    · show (show ℝ from v) • probeChi inA β te z = 0
      rw [probeChi_eq_zero h]
      exact smul_zero _
  · intro hx1
    cases hx1

end Data

end BVBFV
