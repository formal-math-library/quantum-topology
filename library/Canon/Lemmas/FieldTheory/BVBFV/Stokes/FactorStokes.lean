/-
Integration by parts for a product of regular factors on configurations.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationLimit
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.BoundaryShift
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Differential
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.PointFunction
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Stokes' theorem for a product of factors away from the faces

The differential of a product of regular factors is the sum of the products with one factor
differentiated.  Each factor may carry its own form, so a product with one form of lower degree
among propagators is covered.

* `BVBFV.PointFactor.HasDifferential`: a factor and a factor that is its differential.
* `BVBFV.differentialProduct`: the differential of a product.
* `BVBFV.isConfigurationIntegrable_differentialProduct`: it is absolutely integrable.
* `BVBFV.configurationIntegral_factor_stokes`: integration by parts against a weight.

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m q : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N}

/-- The second factor is the differential of the first: at one point the exterior derivative of
the form, at two points a form equal to it off the diagonal. -/
inductive PointFactor.HasDifferential (G : GaugeData n P.M P.N) :
    PointFactor n k m P.M P.N → PointFactor n k m P.M P.N → Prop
  | point (p : Fin k ⊕ Fin m) (q : ℕ)
      (f : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
      HasDifferential G (.point p q f) (.point p (q + 1) (Manifold.extDeriv (𝓡∂ (n + 1)) f))
  | boundary (b : Fin m) (q : ℕ)
      (f : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) :
      HasDifferential G (.boundary b q f) (.boundary b (q + 1) (Manifold.extDeriv (𝓡 n) f))
  | edge (p p' : Fin k ⊕ Fin m) (g : P.PairForm (n + 1))
      (hg : ∀ x : P.M × P.M, x.1 ≠ x.2 →
        Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) G.eta x = g x) :
      HasDifferential G (.edge p p') (.pair p p' (n + 1) g)
  | pair (p p' : Fin k ⊕ Fin m) (q : ℕ) (f : P.PairForm q) (g : P.PairForm (q + 1))
      (hg : ∀ x : P.M × P.M, x.1 ≠ x.2 →
        Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f x = g x) :
      HasDifferential G (.pair p p' q f) (.pair p p' (q + 1) g)

/-- The differential has one degree more. -/
theorem PointFactor.HasDifferential.degree_eq {j j' : PointFactor n k m P.M P.N}
    (h : j.HasDifferential G j') : j'.degree = j.degree + 1 := by
  cases h <;> rfl

variable (G) in
/-- A factor read in a product of charts. -/
def factorReading (c : Fin k → P.M) (e : Fin m → P.N) (j : PointFactor n k m P.M P.N) :
    FormField (ConfigurationVector n k m) :=
  ⟨j.degree, fun u => (j.value G (configurationBulkPoint c u)
    (configurationBoundaryPoint e u)).compContinuousLinearMap (chartTangent c e u)⟩

/-- A form at two points read in a product of charts is smooth where the points differ, and its
differential is that of the form. -/
private theorem extDeriv_pairReading (hincl : G.incl = P.incl) {c : Fin k → P.M} {e : Fin m → P.N}
    {u : ConfigurationVector n k m} (hu : IsInteriorCoordinate c e u) (p p' : Fin k ⊕ Fin m)
    {f : P.PairForm q} (hf : IsSmoothOnTwoPoints P f)
    (hne : configurationPoint G.incl (configurationBulkPoint c u) (configurationBoundaryPoint e u)
      p ≠ configurationPoint G.incl (configurationBulkPoint c u) (configurationBoundaryPoint e u)
      p') {g : P.PairForm (q + 1)}
    (hg : ∀ x : P.M × P.M, x.1 ≠ x.2 →
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f x = g x) :
    ContDiffAt ℝ ∞ (factorReading G c e (.pair p p' q f)).2 u ∧
      _root_.extDeriv (factorReading G c e (.pair p p' q f)).2 u =
        ((PointFactor.pair p p' (q + 1) g).value G (configurationBulkPoint c u)
          (configurationBoundaryPoint e u)).compContinuousLinearMap (chartTangent c e u) := by
  have hsm : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ G.incl := hincl ▸ P.smooth_incl
  have hs : ∀ r, ∀ᶠ u' in 𝓝 u, ContMDiffAt 𝓘(ℝ, ConfigurationVector n k m) (𝓡∂ (n + 1)) ∞
      (fun u => configurationPoint G.incl (configurationBulkPoint c u)
        (configurationBoundaryPoint e u) r) u' := fun r =>
    (eventually_isInteriorCoordinate hu).mono fun u' hu' => contMDiffAt_configurationPoint hsm hu' r
  obtain ⟨h1, h2⟩ := contDiffAt_and_extDeriv_of_eventually_pullback
    (a := (factorReading G c e (PointFactor.pair p p' q f)).2)
    (fun u' => ((configurationPointDeriv G.incl (configurationBoundaryPoint e u') p).prod
      (configurationPointDeriv G.incl (configurationBoundaryPoint e u') p')).comp
        (chartTangent c e u'))
    (((hs p).and (hs p')).mono fun u' hu' => hu'.1.prodMk hu'.2)
    ((eventually_isInteriorCoordinate hu).mono fun u' hu' =>
      (hasMFDerivAt_configurationPoint hsm hu' p).prodMk
        (hasMFDerivAt_configurationPoint hsm hu' p'))
    (η := f) (hf.contDiffWithinAt _ hne) (Eventually.of_forall fun u' => rfl)
  refine ⟨h1, h2.trans (ContinuousAlternatingMap.ext fun w => ?_)⟩
  exact DFunLike.congr_fun (hg _ hne) _

/-- **The differential of a regular factor** in a product of charts, and its smoothness. -/
theorem extDeriv_factorReading (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    {c : Fin k → P.M} {e : Fin m → P.N} {u : ConfigurationVector n k m}
    (hu : IsInteriorCoordinate c e u) {j j' : PointFactor n k m P.M P.N} (hj : j.IsRegular)
    (hd : j.HasDifferential G j')
    (hne : ∀ p p', j.pointPair = some (p, p') →
      configurationPoint G.incl (configurationBulkPoint c u) (configurationBoundaryPoint e u) p ≠
        configurationPoint G.incl (configurationBulkPoint c u) (configurationBoundaryPoint e u)
          p') :
    ContDiffAt ℝ ∞ (factorReading G c e j).2 u ∧
      (⟨j.degree + 1, _root_.extDeriv (factorReading G c e j).2 u⟩ :
        HomForm (ConfigurationVector n k m)) =
          ⟨j'.degree, (j'.value G (configurationBulkPoint c u)
            (configurationBoundaryPoint e u)).compContinuousLinearMap (chartTangent c e u)⟩ := by
  have hsm : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ G.incl := hincl ▸ P.smooth_incl
  cases hd with
  | point p q f =>
    obtain ⟨h1, h2⟩ := contDiffAt_and_extDeriv_of_eventually_pullback
      (a := (factorReading G c e (PointFactor.point p q f)).2)
      (fun u' => (configurationPointDeriv G.incl (configurationBoundaryPoint e u') p).comp
        (chartTangent c e u'))
      ((eventually_isInteriorCoordinate hu).mono fun u' hu' =>
        contMDiffAt_configurationPoint hsm hu' p)
      ((eventually_isInteriorCoordinate hu).mono fun u' hu' =>
        hasMFDerivAt_configurationPoint hsm hu' p)
      (η := f) (IsSmoothForm.contDiffWithinAt hj _) (Eventually.of_forall fun u' => rfl)
    exact ⟨h1, congrArg (Sigma.mk (q + 1)) h2⟩
  | boundary b q f =>
    obtain ⟨h1, h2⟩ := contDiffAt_and_extDeriv_of_eventually_pullback
      (a := (factorReading G c e (PointFactor.boundary b q f)).2)
      (fun u' => (boundaryProjection n b).comp (chartTangent c e u'))
      ((eventually_isInteriorCoordinate hu).mono fun u' hu' =>
        contMDiffAt_configurationBoundaryPoint hu' b)
      ((eventually_isInteriorCoordinate hu).mono fun u' hu' =>
        hasMFDerivAt_configurationBoundaryPoint hu' b)
      (η := f) (IsSmoothForm.contDiffWithinAt hj _) (Eventually.of_forall fun u' => rfl)
    exact ⟨h1, congrArg (Sigma.mk (q + 1)) h2⟩
  | edge p p' g hg =>
    obtain ⟨h1, h2⟩ := extDeriv_pairReading hincl hu p p' heta (hne p p' rfl) hg
    exact ⟨h1, congrArg (Sigma.mk (n + 1)) h2⟩
  | pair p p' q f g hg =>
    obtain ⟨h1, h2⟩ := extDeriv_pairReading hincl hu p p' hj.2 (hne p p' rfl) hg
    exact ⟨h1, congrArg (Sigma.mk (q + 1)) h2⟩

variable (G) in
/-- The product of a list of factors in one degree. -/
def factorForm (S : List (PointFactor n k m P.M P.N)) (q : ℕ) (x : Fin k → P.M) (y : Fin m → P.N) :
    ConfigurationVector n k m [⋀^Fin q]→L[ℝ] ℝ :=
  wedgeForm q (S.map fun j => (⟨j.degree, j.value G x y⟩ : HomForm (ConfigurationVector n k m)))

variable (G) in
/-- The differential of a product of factors, `d` giving that of each. -/
def differentialProduct (S : List (PointFactor n k m P.M P.N))
    (d : PointFactor n k m P.M P.N → PointFactor n k m P.M P.N) (x : Fin k → P.M)
    (y : Fin m → P.N) (w : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) : ℂ :=
  ∑ i : Fin S.length, (-1 : ℂ) ^ ((S.take i).map PointFactor.degree).sum *
    (wedgeValue ((S.set i (d (S.get i))).map fun j => (⟨j.degree, j.value G x y⟩ :
      HomForm (ConfigurationVector n k m))) w : ℂ)

variable {S : List (PointFactor n k m P.M P.N)}
  {d : PointFactor n k m P.M P.N → PointFactor n k m P.M P.N}

/-- **The differential of a product is absolutely integrable.** -/
theorem isConfigurationIntegrable_differentialProduct (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ j ∈ S, j.IsRegular)
    (hdS : ∀ j ∈ S, (d j).IsRegular) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation (differentialProduct G S d) := by
  refine (configurationIntegral_finsetSum (oM := P.orientation) (oN := P.boundaryOrientation)
    (Finset.univ : Finset (Fin S.length)) _ fun i _ => ?_).1
  refine isConfigurationIntegrable_regular hincl heta _ (fun j hj => ?_) _
  rcases List.mem_or_eq_of_mem_set hj with h | h
  · exact hS j h
  · exact h ▸ hdS _ (List.get_mem _ _)

/-- A product of factors read in charts is the product of the factors read there. -/
theorem configurationReading_factorForm (c : Fin k → P.M) (e : Fin m → P.N) :
    configurationReading (factorForm G S q) c e =
      fun u => wedgeForm q ((S.map (factorReading G c e)).map fun a => a.at' u) := by
  funext u
  ext w
  rw [configurationReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, factorForm,
    wedgeForm_apply, wedgeForm_apply, ← wedgeValue_map_comp, List.map_map, List.map_map]
  rfl

/-- **The Leibniz rule for a product of regular factors**, where its two-point factors have
different points. -/
theorem configurationDifferential_factorForm (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ j ∈ S, j.IsRegular)
    (hd : ∀ j ∈ S, j.HasDifferential G (d j)) (hdeg : (S.map PointFactor.degree).sum = q)
    {x : Fin k → P.M} {y : Fin m → P.N} (hx : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v))
    (hne : ∀ j ∈ S, ∀ p p', j.pointPair = some (p, p') →
      configurationPoint G.incl x y p ≠ configurationPoint G.incl x y p')
    (hN : q + 1 = k * (n + 1) + m * n)
    (w : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) :
    (configurationDifferential (factorForm G S q) x y (w ∘ Fin.cast hN) : ℂ) =
      differentialProduct G S d x y w := by
  obtain ⟨h1, h2⟩ := points_configurationCoordinates (n := n) x y
  have hu := isInteriorCoordinate_configurationCoordinates y hx
  have hf : ∀ j ∈ S, ContDiffAt ℝ ∞ (factorReading G x y j).2 (configurationCoordinates x y) ∧
      (⟨j.degree + 1, _root_.extDeriv (factorReading G x y j).2 (configurationCoordinates x y)⟩ :
        HomForm (ConfigurationVector n k m)) = ⟨(d j).degree, (d j).value G x y⟩ := fun j hj => by
    obtain ⟨ha, hb⟩ := extDeriv_factorReading hincl heta hu (hS j hj) (hd j hj)
      fun p p' h => by rw [h1, h2]; exact hne j hj p p' h
    refine ⟨ha, hb.trans ?_⟩
    rw [h1, h2, chartTangent_configurationCoordinates]
    rfl
  rw [configurationDifferential, configurationReading_factorForm, ← extDerivWithin_univ,
    extDerivWithin_wedgeForm _ uniqueDiffWithinAt_univ ?_ ?_, differentialProduct]
  · push_cast
    have hlen : (S.map (factorReading G x y)).length = S.length := by simp
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
    have hget : (S.map (factorReading G x y)).get i =
        factorReading G x y (S.get (finCongr hlen i)) := by simp
    rw [hget, ← List.map_take]
    refine congrArg₂ (· * ·) (congrArg ((-1 : ℂ) ^ ·) ?_) (congrArg (fun r : ℝ => (r : ℂ)) ?_)
    · simp [totalDegree, factorReading, Function.comp_def]
    · rw [wedgeValue_congr_cast _ hN w]
      simp only [List.map_set, List.map_map]
      refine congrArg₂ (fun (L : List (HomForm (ConfigurationVector n k m))) a =>
        wedgeValue (L.set i a) (w ∘ Fin.cast hN)) (List.map_congr_left fun j _ => ?_) ?_
      · refine congrArg (Sigma.mk j.degree) ?_
        simp only [factorReading, h1, h2, chartTangent_configurationCoordinates]
        rfl
      · refine Eq.trans ?_ (hf _ (List.get_mem _ _)).2
        exact congrArg (Sigma.mk (β := fun q' =>
          ConfigurationVector n k m [⋀^Fin q']→L[ℝ] ℝ) _) (congrFun (extDerivWithin_univ _) _)
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact ((hf j hj).1.differentiableAt (by simp)).differentiableWithinAt
  · simpa [totalDegree, factorReading, Function.comp_def] using hdeg

/-- Two points of a configuration with distinct bulk points off the boundary that are equal are
boundary points. -/
theorem exists_boundary_indices_of_point_eq (hincl : G.incl = P.incl) {x : Fin k → P.M}
    {y : Fin m → P.N} (hx : Injective x) (hxi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v))
    {p p' : Fin k ⊕ Fin m} (hne : p ≠ p')
    (he : configurationPoint G.incl x y p = configurationPoint G.incl x y p') :
    ∃ b b', p = Sum.inr b ∧ p' = Sum.inr b' ∧ y b = y b' := by
  have hib : ∀ v z, x v ≠ G.incl z := fun v z h =>
    ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hxi v)
      (h ▸ hincl ▸ isBoundaryPoint_incl P z)
  rcases p with v | b <;> rcases p' with v' | b'
  · exact absurd (congrArg Sum.inl (hx he)) hne
  · exact absurd he (hib v _)
  · exact absurd he.symm (hib v' _)
  · exact ⟨b, b', rfl, rfl, P.isBoundary.2.1.injective (hincl ▸ he)⟩

/-- A product of regular factors read in a product of charts is smooth, also where boundary points
of one factor meet if a boundary form of the product vanishes nearby. -/
theorem contDiffAt_configurationReading_factorForm (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ j ∈ S, j.IsRegular)
    (hd : ∀ j ∈ S, j.HasDifferential G (d j))
    (hmeet : n ≠ 0 → ∀ j ∈ S, ∀ b b', j.pointPair = some (Sum.inr b, Sum.inr b') →
      ∀ y : Fin m → P.N, y b = y b' →
        ∃ b₀ q f, PointFactor.boundary b₀ q f ∈ S ∧ ∀ᶠ z in 𝓝 (y b₀), f z = 0)
    {c : Fin k → P.M} {e : Fin m → P.N} {u : ConfigurationVector n k m}
    (hu : IsInteriorCoordinate c e u) (hx : Injective (configurationBulkPoint c u))
    (hy : n = 0 → Injective (configurationBoundaryPoint e u)) :
    ContDiffAt ℝ 1 (configurationReading (factorForm G S q) c e) u := by
  refine ContDiffAt.of_le ?_ (WithTop.coe_le_coe.2 le_top : (1 : WithTop ℕ∞) ≤ ∞)
  have hi := fun v => isInteriorPoint_symm_of_pos (hu.1 v).1 (hu.1 v).2
  by_cases hap : ∀ j ∈ S, ∀ p p', j.pointPair = some (p, p') →
      configurationPoint G.incl (configurationBulkPoint c u) (configurationBoundaryPoint e u)
        p ≠ configurationPoint G.incl (configurationBulkPoint c u)
          (configurationBoundaryPoint e u) p'
  · rw [configurationReading_factorForm]
    refine contDiffAt_wedgeForm _ (fun a ha => ?_) q
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact (extDeriv_factorReading hincl heta hu (hS j hj) (hd j hj) (hap j hj)).1
  · push Not at hap
    obtain ⟨j, hj, p, p', hjp, he⟩ := hap
    obtain ⟨b, b', rfl, rfl, hyb⟩ := exists_boundary_indices_of_point_eq hincl hx hi
      (PointFactor.ne_of_pointPair (hS j hj) hjp) he
    have hn : n ≠ 0 := fun h => PointFactor.ne_of_pointPair (hS j hj) hjp
      (congrArg Sum.inr (hy h hyb))
    obtain ⟨b₀, q₀, f, hf, hf0⟩ := hmeet hn j hj b b' hjp _ hyb
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [(contMDiffAt_configurationBoundaryPoint hu b₀).continuousAt.eventually hf0]
      with u' hu'
    ext w
    rw [configurationReading, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      factorForm, wedgeForm_apply, wedgeValue_eq_zero_of_mem (q := q₀)]
    · rfl
    · refine List.mem_map.2 ⟨_, hf, Sigma.ext rfl (heq_of_eq ?_)⟩
      ext v
      simp only [PointFactor.value, hu']
      rfl

/-- **Integration by parts for a product of regular factors** against a weight vanishing near
equal bulk points and near the boundary: where boundary points of one factor meet, a boundary
form of the product vanishes nearby. -/
theorem configurationIntegral_factor_stokes (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ j ∈ S, j.IsRegular)
    (hd : ∀ j ∈ S, j.HasDifferential G (d j)) (hdS : ∀ j ∈ S, (d j).IsRegular)
    (hdeg : (S.map PointFactor.degree).sum + 1 = k * (n + 1) + m * n)
    (hmeet : n ≠ 0 → ∀ j ∈ S, ∀ b b', j.pointPair = some (Sum.inr b, Sum.inr b') →
      ∀ y : Fin m → P.N, y b = y b' →
        ∃ b₀ q f, PointFactor.boundary b₀ q f ∈ S ∧ ∀ᶠ z in 𝓝 (y b₀), f z = 0)
    (φ : PointFunction k m P.M P.N) (hφ : φ.IsSmooth (n := n))
    (hφ0 : ∀ z ∈ tsupport fun z : (Fin k → P.M) × (Fin m → P.N) => φ.eval G.incl z.1 z.2,
      Injective z.1 ∧ (n = 0 → Injective z.2) ∧ ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (z.1 v)) :
    configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
        (φ.eval G.incl x y : ℂ) * differentialProduct G S d x y w) +
      configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
        (wedgeValue (⟨1, φ.covector G x y⟩ :: S.map fun j => (⟨j.degree, j.value G x y⟩ :
          HomForm (ConfigurationVector n k m))) w : ℂ)) = 0 := by
  set q := (S.map PointFactor.degree).sum with hq
  have hsm : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ G.incl := hincl ▸ P.smooth_incl
  have hval : ∀ x y, (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) → HasFDerivAt
      (fun u => φ.eval G.incl (configurationBulkPoint x u) (configurationBoundaryPoint y u))
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ (0 : Fin 1)).symm
        (φ.covector G x y)) (configurationCoordinates x y) := by
    intro x y hxi
    obtain ⟨h1, h2⟩ := points_configurationCoordinates (n := n) x y
    obtain ⟨L, hL, hLw⟩ := PointFunction.hasFDerivAt_eval (G := G) hsm hφ
      (isInteriorCoordinate_configurationCoordinates y hxi)
    refine hL.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    rw [hLw, h1, h2, chartTangent_configurationCoordinates]
    exact congrArg (φ.covector G x y) (funext fun i => by fin_cases i; rfl)
  have hφc : ∀ c e u, IsInteriorCoordinate c e u → ContDiffAt ℝ 1
      (fun u => φ.eval G.incl (configurationBulkPoint c u) (configurationBoundaryPoint e u)) u :=
    fun c e u hu => (PointFunction.contDiffAt_eval hsm hφ hu).of_le
      (WithTop.coe_le_coe.2 le_top : (1 : WithTop ℕ∞) ≤ ∞)
  obtain ⟨-, he⟩ := configurationIntegral_smul_stokes (oM := P.orientation)
    (oN := P.boundaryOrientation) (fun x y => φ.eval G.incl x y)
    (fun x y => (ContinuousAlternatingMap.ofSubsingleton ℝ (ConfigurationVector n k m) ℝ
      (0 : Fin 1)).symm (φ.covector G x y))
    hφ0 hφc hval
    (fun c e u hu hx hy =>
      contDiffAt_configurationReading_factorForm hincl heta hS hd hmeet hu hx hy) hdeg
    (Dη := fun x y w => configurationDifferential (factorForm G S q) x y (w ∘ Fin.cast hdeg))
    fun _ _ _ _ _ _ => rfl
  have hcov : IsConfigurationIntegrable P.orientation P.boundaryOrientation (fun x y w =>
      (wedgeValue (⟨1, φ.covector G x y⟩ :: S.map fun j => (⟨j.degree, j.value G x y⟩ :
        HomForm (ConfigurationVector n k m))) w : ℂ)) := by
    simpa using PointFunction.isConfigurationIntegrable_covector hincl heta hφ S hS 1
  have hW : IsConfigurationIntegrable P.orientation P.boundaryOrientation (fun x y w =>
      (φ.eval G.incl x y : ℂ) * differentialProduct G S d x y w) :=
    IsConfigurationIntegrable.mul_continuous (χ := fun z => φ.eval G.incl z.1 z.2)
      (isConfigurationIntegrable_differentialProduct hincl heta hS hdS)
      (PointFunction.continuous_eval (n := n) hsm.continuous hφ)
  rw [← configurationIntegral_add hW hcov, ← he]
  refine (configurationIntegral_congr fun x y hx hy hxi w => ?_).2
  rw [Equiv.apply_symm_apply, ← configurationDifferential_factorForm hincl heta hS hd hq.symm hxi
    (fun j hj p p' hjp he => ?_) hdeg, add_comm]
  · congr 2
    exact wedgeValue_cons_wedgeForm _ _ (M := q) (by rw [degreeSum_map, ← hq])
      ((Nat.add_comm 1 q).trans hdeg) w
  · obtain ⟨b, b', rfl, rfl, hyb⟩ := exists_boundary_indices_of_point_eq hincl hx hxi
      (PointFactor.ne_of_pointPair (hS j hj) hjp) he
    exact PointFactor.ne_of_pointPair (hS j hj) hjp (congrArg Sum.inr (hy hyb))

end BVBFV
