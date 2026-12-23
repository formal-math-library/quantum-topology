/-
One bulk point joined to several boundary points.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.CollapseNormalisation
import Mathlib.MeasureTheory.Integral.Pi

/-!
# One bulk point joined to several boundary points

In the collapse of a bulk point and `m` boundary points, each joined to it by the propagator, the
limiting propagators depend on one relative position each.  So the integral of their product is a
product of `m` integrals, those for a single boundary point.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.integral_star_of_mem_aPart`: on `∂₁M` the integral is
  `(-1) ^ ((n + 1) * m)`.
* `FieldTheoryResults.BVBFV.ResidualSpace.integral_star_of_mem_bPart`: on `∂₂M` it is `1`.

This file contains lemmas and auxiliary definitions only.
-/

open Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n m : ℕ}

/-- Forms on the factors of a power, on the frame of the factors in order. -/
theorem wedgeValue_map_proj (f : Fin m → EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ) {N : ℕ}
    (hN : m * n = N) {w : Fin N → Fin m → EuclideanSpace ℝ (Fin n)}
    (hw : ∀ b i, w (Fin.cast hN (finProdFinEquiv (b, i))) =
      Pi.single b (EuclideanSpace.single i 1)) :
    wedgeValue ((List.finRange m).map fun b => (⟨n, (f b).compContinuousLinearMap
      (ContinuousLinearMap.proj b)⟩ : HomForm (Fin m → EuclideanSpace ℝ (Fin n)))) w =
        ∏ b, f b fun i => EuclideanSpace.single i 1 := by
  induction m generalizing N with
  | zero => simp [wedgeValue_nil, ← hN]
  | succ m ih =>
    obtain rfl : N = n + m * n := by rw [← hN]; ring
    let A : (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) →L[ℝ]
        EuclideanSpace ℝ (Fin n) × (Fin m → EuclideanSpace ℝ (Fin n)) :=
      (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.pi fun b =>
        ContinuousLinearMap.proj b.succ)
    let w' : Fin (m * n) → Fin m → EuclideanSpace ℝ (Fin n) := fun i =>
      Pi.single (finProdFinEquiv.symm i).1 (EuclideanSpace.single (finProdFinEquiv.symm i).2 1)
    have hw' : ∀ b i, w' (finProdFinEquiv (b, i)) = Pi.single b (EuclideanSpace.single i 1) :=
      fun b i => by simp only [w', Equiv.symm_apply_apply]
    let l : List (HomForm (Fin m → EuclideanSpace ℝ (Fin n))) := (List.finRange m).map fun b =>
      ⟨n, (f b.succ).compContinuousLinearMap (ContinuousLinearMap.proj b)⟩
    have hl : ∀ s : List (Fin m), degreeSum (s.map fun b => (⟨n, (f b.succ).compContinuousLinearMap
        (ContinuousLinearMap.proj b)⟩ : HomForm (Fin m → EuclideanSpace ℝ (Fin n)))) =
          s.length * n := fun s => by
      induction s with
      | nil => simp [degreeSum]
      | cons b s hs => simp [degreeSum, hs]; ring
    have hA : A ∘ w = Fin.append (fun i => (EuclideanSpace.single i 1, 0)) fun i => (0, w' i) :=
      funext fun i => by
        obtain ⟨⟨b, j⟩, rfl⟩ := (finProdFinEquiv.trans (finCongr hN)).surjective i
        refine (congrArg A (hw b j)).trans ?_
        cases b using Fin.cases with
        | zero =>
          have h0 : (finProdFinEquiv.trans (finCongr hN)) ((0 : Fin (m + 1)), j) =
              Fin.castAdd (m * n) j := Fin.ext (by simp [finProdFinEquiv])
          rw [h0, Fin.append_left]
          exact Prod.ext (by simp [A]) (funext fun b => by simp [A])
        | succ b =>
          have h1 : (finProdFinEquiv.trans (finCongr hN)) (b.succ, j) =
              Fin.natAdd n (finProdFinEquiv (b, j)) :=
            Fin.ext (by simp [finProdFinEquiv]; ring)
          rw [h1, Fin.append_right]
          exact Prod.ext (by simp [A]) (funext fun c => by simp [A, hw', Pi.single_apply])
    have h := wedgeValue_fst_snd [⟨n, f 0⟩] l (by simp [degreeSum]) ((hl _).trans (by simp))
      (fun i => EuclideanSpace.single i 1) w'
    rw [← hA, ← wedgeValue_map_comp, wedgeValue_singleton_apply,
      ih (fun b => f b.succ) rfl hw'] at h
    rw [Fin.prod_univ_succ, ← h, List.finRange_succ]
    simp only [List.map_cons, List.map_nil, List.map_map, List.map_append, l]
    rfl

variable {P : PolarisedManifold n}

/-- The positions of a collapse with the boundary point `b` alone. -/
def singlePosition (b : Fin m) : CollapseSpace n 0 m →L[ℝ] CollapseSpace n 0 1 :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((0 : _ →L[ℝ] _).prod (ContinuousLinearMap.pi fun _ =>
    ContinuousLinearMap.proj b ∘L ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _))

/-- The bulk point and the point `b` of a collapse do not depend on the other points. -/
theorem collapsingPoint_singlePosition (y : P.N) (t : ℝ) (b : Fin m) (c : FacePoint 0 1)
    (z : CollapseSpace n 0 m) :
    collapsingPoint P y t (c.map id fun _ => b) z =
      collapsingPoint P y t c (singlePosition b z) := by
  rcases c with v | c
  · obtain rfl : v = 0 := Fin.ext (by omega)
    rfl
  · rfl

/-- Almost all relative positions of boundary points are distinct. -/
theorem relativeDomain_ae_eq (hn : n ≠ 0 ∨ m ≤ 1) :
    relativeDomain (n := n) (k' := 0) m =ᵐ[volume] univ := by
  refine eventuallyEq_univ.2 ?_
  have h : ∀ b b' : Fin m, b ≠ b' → ∀ᵐ u : ConfigurationVector n 0 m, u.2 b ≠ u.2 b' := by
    intro b b' hb
    have : NeZero n := ⟨hn.resolve_right fun h => hb (Fin.ext (by omega))⟩
    let ℓ : ConfigurationVector n 0 m →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => EuclideanSpace ℝ (Fin n)) b -
        LinearMap.proj b') ∘ₗ LinearMap.snd ℝ _ _
    have hne : LinearMap.ker ℓ ≠ ⊤ := fun h => by
      have h1 := LinearMap.congr_fun (LinearMap.ker_eq_top.1 h)
        (0, Pi.single b (EuclideanSpace.single 0 1))
      simp [ℓ, hb.symm] at h1
    have := isAddHaarMeasure_volume_configurationVector (n := n) (k := 0) (m := m)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (Measure.addHaar_submodule (volume : Measure (ConfigurationVector n 0 m)) _ hne)] with u hu h
    exact hu (sub_eq_zero.2 h)
  filter_upwards [ae_all_iff.2 fun b => ae_all_iff.2 fun b' => ae_all_iff.2 (h b b')] with u hu
  exact ⟨fun v => v.elim0, fun v w _ => Fin.ext (by omega),
    fun b b' hb => by_contra fun h => hu b b' h hb⟩

/-- The relative positions are those of the boundary points. -/
theorem integral_configurationVector (f : ConfigurationVector n 0 m → ℝ) :
    ∫ u, f u = ∫ v, f (0, v) := by
  have h0 : (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))) = Measure.dirac 0 :=
    Measure.pi_of_empty _ _
  rw [Measure.volume_eq_prod, h0, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left _).integral_map]

namespace ResidualSpace

open Manifold

variable (W : ResidualSpace P) {y : P.N} {c c' : FacePoint 0 1} (hc : c ≠ c')
  (hbulk : ∀ d d', (c, c') ≠ (Sum.inr d, Sum.inr d'))

include hc hbulk in
/-- The limiting propagator between the bulk point and the point `b` depends on the position of `b`
only. -/
theorem limitingPropagator_map (b : Fin m) (u : ConfigurationVector n 0 m) :
    W.limitingPropagator y (c.map id fun _ => b) (c'.map id fun _ => b) u =
      (W.limitingPropagator y c c' (0, fun _ => u.2 b)).compContinuousLinearMap
        (singlePosition b) := by
  refine Tendsto.limUnder_eq ?_
  have h := W.tendsto_limitingPropagator y hc hbulk (u := (0, fun _ => u.2 b))
    (relativeDomain_one.symm ▸ mem_univ _)
  refine (((ContinuousAlternatingMap.compContinuousLinearMapCLM
    (singlePosition b)).continuous.tendsto _).comp h).congr' ?_
  filter_upwards [W.eventually_mdifferentiableAt_collapsingPoint y
    (u := ((0, fun _ => u.2 b) : ConfigurationVector n 0 1)) fun v => v.elim0] with t ht
  have h1 : (fun z => (collapsingPoint P y t (c.map id fun _ => b) z,
      collapsingPoint P y t (c'.map id fun _ => b) z)) =
        (fun z => (collapsingPoint P y t c z, collapsingPoint P y t c' z)) ∘ singlePosition b :=
    funext fun z => Prod.ext (collapsingPoint_singlePosition y t b c z)
      (collapsingPoint_singlePosition y t b c' z)
  have hd : MDifferentiableAt 𝓘(ℝ, CollapseSpace n 0 1) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun z => (collapsingPoint P y t c z, collapsingPoint P y t c' z))
      (singlePosition b (0, u)) := (ht c).prodMk (ht c')
  rw [h1]
  refine Eq.trans ?_ (BoundaryKernel.pullback_comp_apply hd
    (singlePosition b).mdifferentiableAt _).symm
  refine ContinuousAlternatingMap.ext fun v => Eq.trans ?_ (pullback_apply _ _ _ _).symm
  rw [(singlePosition b).mfderiv_eq]
  rfl

include hc hbulk in
/-- **The product of the limiting propagators of a star** is a product of functions of one relative
position. -/
theorem wedgeValue_star (u : ConfigurationVector n 0 m) :
    wedgeValue ((List.finRange m).map fun b => (⟨n, W.limitingPropagator y
        (c.map id fun _ => b) (c'.map id fun _ => b) u⟩ : HomForm (CollapseSpace n 0 m)))
      (fun i => (0, relativeFrame (n := n) (k' := 0) (m := m) i)) =
        ∏ b, W.limitingPropagator y c c' (0, fun _ => u.2 b)
          fun i => boundaryPosition n (EuclideanSpace.single i 1) := by
  let ι : (Fin m → EuclideanSpace ℝ (Fin n)) →L[ℝ] CollapseSpace n 0 m :=
    (0 : _ →L[ℝ] _).prod ((0 : _ →L[ℝ] _).prod (ContinuousLinearMap.id ℝ _))
  have hN : m * n = 0 * (n + 1) + m * n := by ring
  have hw : ∀ b i, (relativeFrame (n := n) (k' := 0) (m := m)
      (Fin.cast hN (finProdFinEquiv (b, i)))) = (0, Pi.single b (EuclideanSpace.single i 1)) := by
    intro b i
    have h1 : coordinateIndex n 0 m (Fin.cast hN (finProdFinEquiv (b, i))) = Sum.inr (b, i) := by
      rw [← Equiv.eq_symm_apply]
      ext
      simp [coordinateIndex]
    rw [relativeFrame, h1]
  let w : Fin (0 * (n + 1) + m * n) → Fin m → EuclideanSpace ℝ (Fin n) := fun i =>
    (relativeFrame (k' := 0) i).2
  have hι : (fun i => (0, relativeFrame i)) = ι ∘ w :=
    funext fun i => Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl)
  rw [hι, ← wedgeValue_map_comp, List.map_map]
  refine Eq.trans ?_ (wedgeValue_map_proj (fun b => (W.limitingPropagator y c c'
    (0, fun _ => u.2 b)).compContinuousLinearMap (boundaryPosition n)) hN (w := w) fun b i => ?_)
  · refine congrArg (wedgeValue · _) (List.map_congr_left fun b _ => ?_)
    rw [Function.comp_apply, W.limitingPropagator_map hc hbulk]
    rfl
  · exact congrArg Prod.snd (hw b i)

include hc hbulk in
/-- The integral of a star is a power. -/
theorem integral_star (hn : n ≠ 0 ∨ m ≤ 1) (h : n = 0 * (n + 1) + 1 * n) :
    relativeSign P.boundaryOrientation y m * ∫ u in relativeDomain (n := n) (k' := 0) m,
      wedgeValue ((List.finRange m).map fun b => (⟨n, W.limitingPropagator y
          (c.map id fun _ => b) (c'.map id fun _ => b) u⟩ : HomForm (CollapseSpace n 0 m)))
        (fun i => (0, relativeFrame (n := n) (k' := 0) (m := m) i)) =
      (relativeSign P.boundaryOrientation y 1 * ∫ u in relativeDomain (n := n) (k' := 0) 1,
        W.limitingPropagator y c c' u fun i => (0, relativeFrame (Fin.cast h i))) ^ m := by
  have h1 : ∀ b : EuclideanSpace ℝ (Fin n), (W.limitingPropagator y c c' (0, fun _ => b)
      fun i => (0, relativeFrame (Fin.cast h i))) = W.limitingPropagator y c c' (0, fun _ => b)
        fun i => boundaryPosition n (EuclideanSpace.single i 1) := fun b =>
    congrArg _ (funext fun i => by rw [relativeFrame_one]; rfl)
  simp_rw [W.wedgeValue_star hc hbulk]
  rw [setIntegral_congr_set (relativeDomain_ae_eq hn), setIntegral_univ, relativeDomain_one,
    setIntegral_univ, integral_configurationVector, integral_configurationVector_one, mul_pow]
  simp_rw [h1]
  refine congrArg₂ (· * ·) (by simp [relativeSign]) ?_
  rw [integral_fintype_prod_volume_eq_pow (ι := Fin m) fun x => W.limitingPropagator y c c'
    (0, fun _ => x) fun i => boundaryPosition n (EuclideanSpace.single i 1), Fintype.card_fin]

/-- **A bulk point joined to `m` boundary points** on `∂₁M`: the limiting propagators integrate to
one, up to a sign. -/
theorem integral_star_of_mem_aPart (hn : n ≠ 0 ∨ m ≤ 1) (hy : y ∈ P.aPart) :
    relativeSign P.boundaryOrientation y m * ∫ u in relativeDomain (n := n) (k' := 0) m,
      wedgeValue ((List.finRange m).map fun b =>
          (⟨n, W.limitingPropagator y (Sum.inl 0) (Sum.inr b) u⟩ : HomForm (CollapseSpace n 0 m)))
        (fun i => (0, relativeFrame (n := n) (k' := 0) (m := m) i)) = (-1) ^ ((n + 1) * m) := by
  have h : n = 0 * (n + 1) + 1 * n := by ring
  refine (W.integral_star (c := Sum.inl 0) (c' := Sum.inr 0) (by simp) (by simp) hn h).trans ?_
  rw [W.integral_limitingPropagator_of_mem_aPart hy h, pow_mul]

/-- **`m` boundary points joined to a bulk point** on `∂₂M`: the limiting propagators integrate to
one. -/
theorem integral_star_of_mem_bPart (hn : n ≠ 0 ∨ m ≤ 1) (hy : y ∈ P.bPart) :
    relativeSign P.boundaryOrientation y m * ∫ u in relativeDomain (n := n) (k' := 0) m,
      wedgeValue ((List.finRange m).map fun b =>
          (⟨n, W.limitingPropagator y (Sum.inr b) (Sum.inl 0) u⟩ : HomForm (CollapseSpace n 0 m)))
        (fun i => (0, relativeFrame (n := n) (k' := 0) (m := m) i)) = 1 := by
  have h : n = 0 * (n + 1) + 1 * n := by ring
  refine (W.integral_star (c := Sum.inr 0) (c' := Sum.inl 0) (by simp) (by simp) hn h).trans ?_
  rw [W.integral_limitingPropagator_of_mem_bPart hy h, one_pow]

end ResidualSpace

end FieldTheoryResults.BVBFV
