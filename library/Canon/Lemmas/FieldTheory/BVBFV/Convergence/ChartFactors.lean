/-
The factors of an integrand in centred coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.Centring
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.WedgeValue
import Canon.Manifold.Orientation.Prod
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# Factors in centred coordinates

In centred coordinates the factors of an integrand on configurations are continuous at separated
configurations and bounded there on velocities respecting the scales.

* `BVBFV.chartValue`: a factor in centred coordinates.
* `BVBFV.chartValue_deriv`: it is the factor read by the derivative of the coordinates.
* `BVBFV.exists_chartValue_bound`: the bound.
-/

open Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {c : Fin k → P.M} {e : Fin m → P.N}
  {s : Set (ConfigurationVector n k m)} (K : Centring P c e s) (G : GaugeData n P.M P.N)

/-- The coordinates with distinct points off the boundary in a centring. -/
def separatedSet (_K : Centring P c e s) : Set (ConfigurationVector n k m) :=
  {u | u ∈ s ∧ Function.Injective (bulkPoints P c u) ∧ Function.Injective (boundaryPoints P e u) ∧
    ∀ v, u.1 v 0 ≠ 0}

/-- The coordinates of a point in the chart at its centre. -/
def centredPosition (u : ConfigurationVector n k m) (p : Fin k ⊕ Fin m) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  extChartAt (𝓡∂ (n + 1)) (K.centre p) (chartPoint P c e u p)

/-- A factor in centred coordinates. -/
def chartValue (u : ConfigurationVector n k m) :
    (j : PointFactor n k m P.M P.N) → ConfigurationVector n k m [⋀^Fin j.degree]→L[ℝ] ℝ
  | PointFactor.point p _ f =>
      (Manifold.formInChartB (𝓡∂ (n + 1)) (K.centre p) f
        (centredPosition K u p)).compContinuousLinearMap (configurationPosition p)
  | PointFactor.boundary b _ f =>
      (Manifold.formInChartB (𝓡 n) (e b) f (u.2 b)).compContinuousLinearMap
        ((K.invDeriv b (u.2 b)).comp
          ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)))
  | PointFactor.edge p p' =>
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (K.centre p, K.centre p') G.eta
        (centredPosition K u p, centredPosition K u p')).compContinuousLinearMap
          ((configurationPosition p).prod (configurationPosition p'))
  | PointFactor.pair p p' _ f =>
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (K.centre p, K.centre p') f
        (centredPosition K u p, centredPosition K u p')).compContinuousLinearMap
          ((configurationPosition p).prod (configurationPosition p'))

variable {K G}

/-- Different points of a separated configuration are different. -/
theorem chartPoint_ne {u : ConfigurationVector n k m} (hu : u ∈ separatedSet K)
    {p q : Fin k ⊕ Fin m} (h : p ≠ q) : chartPoint P c e u p ≠ chartPoint P c e u q := by
  have hint : ∀ v b, bulkPoints P c u v ≠ P.incl (boundaryPoints P e u b) := by
    intro v b heq
    have hsrc : bulkPoints P c u v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).source :=
      (extChartAt (𝓡∂ (n + 1)) (c v)).map_target (K.bulk_mem u hu.1 v)
    have hbd : (𝓡∂ (n + 1)).IsBoundaryPoint (bulkPoints P c u v) := by
      have h1 : P.incl (boundaryPoints P e u b) ∈ range P.incl := ⟨_, rfl⟩
      rw [P.isBoundary.2.2.1] at h1
      rw [heq]
      exact h1
    have h0 := (extChartAt_apply_zero_eq_zero_iff hsrc).2 hbd
    rw [bulkPoints, (extChartAt (𝓡∂ (n + 1)) (c v)).right_inv (K.bulk_mem u hu.1 v)] at h0
    exact hu.2.2.2 v h0
  rcases p with v | b <;> rcases q with v' | b'
  · exact fun heq => h (congrArg Sum.inl (hu.2.1 heq))
  · exact hint v b'
  · exact fun heq => hint v' b heq.symm
  · exact fun heq => h (congrArg Sum.inr (hu.2.2.1 (P.isBoundary.2.1.injective heq)))

/-- Separated configurations are separated in centred coordinates. -/
theorem isSeparated_centredMap {u : ConfigurationVector n k m} (hu : u ∈ separatedSet K) :
    IsSeparated K.centre (centredMap P c e K.centre u) := by
  refine ⟨fun v => ?_, fun p q hpq hne heq => ?_⟩
  · have hsrc := K.source_mem u hu.1 (Sum.inl v)
    have hge : 0 ≤ extChartAt (𝓡∂ (n + 1)) (K.centre (Sum.inl v)) (bulkPoints P c u v) 0 := by
      have h := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) (K.centre (Sum.inl v))
        ((extChartAt (𝓡∂ (n + 1)) (K.centre (Sum.inl v))).map_source hsrc)
      rw [range_modelWithCornersEuclideanHalfSpace] at h
      exact h
    refine lt_of_le_of_ne hge fun h0 => hu.2.2.2 v ?_
    have h1 := (extChartAt_apply_zero_eq_zero_iff hsrc).1 h0.symm
    have hsrc' : bulkPoints P c u v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).source :=
      (extChartAt (𝓡∂ (n + 1)) (c v)).map_target (K.bulk_mem u hu.1 v)
    have h2 := (extChartAt_apply_zero_eq_zero_iff hsrc').2 h1
    rwa [bulkPoints, (extChartAt (𝓡∂ (n + 1)) (c v)).right_inv (K.bulk_mem u hu.1 v)] at h2
  · rw [K.position u hu.1 p, K.position u hu.1 q, hpq] at heq
    exact chartPoint_ne hu hne ((extChartAt (𝓡∂ (n + 1)) (K.centre q)).injOn
      (hpq ▸ K.source_mem u hu.1 p) (K.source_mem u hu.1 q) heq)

/-- The velocities of a point are read by the chart at its centre. -/
theorem tangentCoordChange_position_deriv (u : ConfigurationVector n k m) (hu : u ∈ s)
    (p : Fin k ⊕ Fin m) (x : ConfigurationVector n k m) :
    tangentCoordChange (𝓡∂ (n + 1)) (K.centre p) (chartPoint P c e u p) (chartPoint P c e u p)
        (configurationPosition p (K.deriv u x)) =
      configurationPointDeriv P.incl (boundaryPoints P e u) p (frameMap P c e u x) := by
  rw [← K.position_deriv u hu p x, tangentCoordChange_comp (I := 𝓡∂ (n + 1))
    ⟨⟨mem_extChartAt_source _, K.source_mem u hu p⟩, mem_extChartAt_source _⟩,
    tangentCoordChange_self (I := 𝓡∂ (n + 1)) (mem_extChartAt_source _)]

/-- Pullbacks of one form along maps with equal values have equal values. -/
theorem apply_pullback_congr {E E' V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup V] [NormedSpace ℝ V] {q : ℕ}
    {a b : E [⋀^Fin q]→L[ℝ] ℝ} {A : V →L[ℝ] E} {B : E' →L[ℝ] E} {B' : V →L[ℝ] E'}
    {x y : Fin q → V} (hab : a = b) (h : ∀ i, A (x i) = B (B' (y i))) :
    a.compContinuousLinearMap A x =
      (b.compContinuousLinearMap B).compContinuousLinearMap B' y := by
  subst hab
  exact congrArg a (funext h)

/-- On the derivatives of velocities a factor in centred coordinates is the factor. -/
theorem chartValue_deriv (hincl : G.incl = P.incl) {u : ConfigurationVector n k m} (hu : u ∈ s)
    (j : PointFactor n k m P.M P.N) (x : Fin j.degree → ConfigurationVector n k m) :
    j.value G (bulkPoints P c u) (boundaryPoints P e u) (⇑(frameMap P c e u) ∘ x) =
      chartValue K G u j (⇑(K.deriv u) ∘ x) := by
  have hsymm : ∀ p, (extChartAt (𝓡∂ (n + 1)) (K.centre p)).symm (centredPosition K u p) =
      chartPoint P c e u p := fun p =>
    (extChartAt (𝓡∂ (n + 1)) (K.centre p)).left_inv (K.source_mem u hu p)
  have key : ∀ (p p' : Fin k ⊕ Fin m) (q : ℕ) (f : P.PairForm q)
      (x : Fin q → ConfigurationVector n k m),
      (PointFactor.pair p p' q f).value G (bulkPoints P c u) (boundaryPoints P e u)
          (⇑(frameMap P c e u) ∘ x) =
        chartValue K G u (PointFactor.pair p p' q f) (⇑(K.deriv u) ∘ x) := by
    intro p p' q f x
    have hp := K.source_mem u hu p
    have hp' := K.source_mem u hu p'
    have hpair : (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (K.centre p, K.centre p')).symm
        (centredPosition K u p, centredPosition K u p') =
          (chartPoint P c e u p, chartPoint P c e u p') := by
      rw [extChartAt_prod]
      exact Prod.ext (hsymm p) (hsymm p')
    simp only [PointFactor.value, chartValue, Manifold.formInChartB, hincl, hpair]
    refine apply_pullback_congr (congrArg
      (fun X => (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin q]→L[ℝ] ℝ from f X)) ?_) fun i => ?_
    · rw [hincl]
      exact hpair.symm
    · rw [_root_.tangentCoordChange_prod (p := (K.centre p, K.centre p'))
        (q := (chartPoint P c e u p, chartPoint P c e u p'))
        (z := (chartPoint P c e u p, chartPoint P c e u p'))
        ⟨hp, mem_extChartAt_source _⟩ ⟨hp', mem_extChartAt_source _⟩]
      exact Prod.ext (tangentCoordChange_position_deriv u hu p (x i)).symm
        (tangentCoordChange_position_deriv u hu p' (x i)).symm
  cases j with
  | point p q f =>
    simp only [PointFactor.value, chartValue, Manifold.formInChartB, hincl, hsymm]
    refine apply_pullback_congr (congrArg
      (fun X => (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from f X)) ?_)
      fun i => (tangentCoordChange_position_deriv u hu p (x i)).symm
    rw [hincl]
    exact (hsymm p).symm
  | boundary b q f =>
    simp only [PointFactor.value, chartValue, Manifold.formInChartB]
    refine apply_pullback_congr rfl fun i => ?_
    change (frameMap P c e u (x i)).2 b = tangentCoordChange (𝓡 n) (e b) (boundaryPoints P e u b)
      (boundaryPoints P e u b) (K.invDeriv b (u.2 b) ((K.deriv u (x i)).2 b))
    rw [K.invDeriv_deriv u hu]
    rfl
  | edge p p' => exact key p p' n G.eta x
  | pair p p' q f => exact key p p' q f x

/-- The centred positions are continuous. -/
theorem continuousOn_centredPosition (p : Fin k ⊕ Fin m) :
    ContinuousOn (fun u => centredPosition K u p) s :=
  (((configurationPosition p).continuous.comp_continuousOn K.continuousOn)).congr
    fun u hu => (K.position u hu p).symm

/-- A form at two points read in centred charts is continuous where its points differ. -/
theorem continuousOn_chartValue_pair {q : ℕ} {f : P.PairForm q} (hf : IsSmoothOnTwoPoints P f)
    (p p' : Fin k ⊕ Fin m)
    {t : Set (ConfigurationVector n k m)} (ht : t ⊆ s)
    (hne : ∀ u ∈ t, chartPoint P c e u p ≠ chartPoint P c e u p') :
    ContinuousOn (fun u => chartValue K G u (PointFactor.pair p p' q f)) t := by
  refine (ContinuousAlternatingMap.compContinuousLinearMapCLM
    ((configurationPosition p).prod (configurationPosition p'))).continuous.comp_continuousOn ?_
  refine (hf.1 (K.centre p, K.centre p')).continuousOn.comp
    (((continuousOn_centredPosition p).mono ht).prodMk
      ((continuousOn_centredPosition p').mono ht)) fun u hu => ?_
  refine ⟨?_, ?_⟩
  · rw [extChartAt_prod]
    exact ⟨(extChartAt (𝓡∂ (n + 1)) _).map_source (K.source_mem u (ht hu) p),
      (extChartAt (𝓡∂ (n + 1)) _).map_source (K.source_mem u (ht hu) p')⟩
  · rw [mem_preimage, extChartAt_prod]
    change (extChartAt (𝓡∂ (n + 1)) _).symm _ ≠ (extChartAt (𝓡∂ (n + 1)) _).symm _
    rw [centredPosition, centredPosition,
      (extChartAt (𝓡∂ (n + 1)) _).left_inv (K.source_mem u (ht hu) p),
      (extChartAt (𝓡∂ (n + 1)) _).left_inv (K.source_mem u (ht hu) p')]
    exact hne u hu

/-- A one-point factor read in centred charts is continuous. -/
theorem continuousOn_chartValue_of_ne_edge {j : PointFactor n k m P.M P.N} (hj : j.IsRegular)
    (hedge : ∀ p p', j ≠ PointFactor.edge p p')
    (hpair : ∀ p p' q f, j ≠ PointFactor.pair p p' q f) :
    ContinuousOn (fun u => chartValue K G u j) s := by
  cases j with
  | point p q f =>
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (configurationPosition p)).continuous.comp_continuousOn ((hj _).continuousOn.comp
        (continuousOn_centredPosition p) fun u hu =>
          (extChartAt (𝓡∂ (n + 1)) _).map_source (K.source_mem u hu p))
  | boundary b q f =>
    have hL : ContinuousOn (fun u : ConfigurationVector n k m => (K.invDeriv b (u.2 b)).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => EuclideanSpace ℝ (Fin n))
          b).comp (ContinuousLinearMap.snd ℝ (Fin k → EuclideanSpace ℝ (Fin (n + 1)))
            (Fin m → EuclideanSpace ℝ (Fin n))))) s :=
      (K.continuousOn_invDeriv b).clm_comp continuousOn_const
    exact ((ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM (𝕜 := ℝ)
      (E := ConfigurationVector n k m) (F := EuclideanSpace ℝ (Fin n)) (G := ℝ)
      (ι := Fin q)).comp_continuousOn hL).clm_apply
        ((hj _).continuousOn.comp ((continuous_apply b).comp continuous_snd).continuousOn
          fun u hu => K.boundary_mem u hu b)
  | edge p p' => exact absurd rfl (hedge p p')
  | pair p p' q f => exact absurd rfl (hpair p p' q f)

/-- Regular factors in centred coordinates are continuous at separated configurations. -/
theorem continuousOn_chartValue (heta : IsSmoothOnTwoPoints P G.eta)
    {j : PointFactor n k m P.M P.N} (hj : j.IsRegular) :
    ContinuousOn (fun u => chartValue K G u j) (separatedSet K) := by
  cases j with
  | point p q f =>
    exact (continuousOn_chartValue_of_ne_edge hj (by simp) (by simp)).mono fun u hu => hu.1
  | boundary b q f =>
    exact (continuousOn_chartValue_of_ne_edge hj (by simp) (by simp)).mono fun u hu => hu.1
  | edge p p' =>
    exact continuousOn_chartValue_pair (G := G) heta p p' (fun u hu => hu.1)
      fun u hu => chartPoint_ne hu hj
  | pair p p' q f =>
    exact continuousOn_chartValue_pair hj.2 p p' (fun u hu => hu.1)
      fun u hu => chartPoint_ne hu hj.1

/-- A velocity `x` at `u` respects the scales with constant `C`. -/
def IsConfigurationTame (K : Centring P c e s) (C : ℝ) (u x : ConfigurationVector n k m) : Prop :=
  ‖x‖ ≤ C ∧ ∀ p q, K.centre p = K.centre q → p ≠ q →
    IsPairTame C (configurationPosition p (centredMap P c e K.centre u))
      (configurationPosition q (centredMap P c e K.centre u))
      (configurationPosition p x, configurationPosition q x)

/-- A continuous family of forms on a compact set is bounded on bounded vectors. -/
theorem exists_bound_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type*}
    [TopologicalSpace X] {t : Set X} (ht : IsCompact t) {q : ℕ} {a : X → V [⋀^Fin q]→L[ℝ] ℝ}
    (ha : ContinuousOn a t) (C : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u ∈ t, ∀ x : Fin q → V, (∀ i, ‖x i‖ ≤ C) → |a u x| ≤ R := by
  obtain ⟨R, hR⟩ := ht.exists_bound_of_continuousOn ha
  refine ⟨max R 0 * |C| ^ q, by positivity, fun u hu x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  refine ((a u).le_opNorm x).trans (mul_le_mul ((hR u hu).trans (le_max_left _ _)) ?_
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (le_max_right _ _))
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
    (hx i).trans (le_abs_self C)).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A form at two points in centred coordinates is bounded on velocities respecting the
scales. -/
theorem exists_chartValue_pair_bound (hs : IsCompact s) {q : ℕ} {f : P.PairForm q}
    (hf : IsSmoothOnTwoPoints P f) {p p' : Fin k ⊕ Fin m} (hne : p ≠ p') (C : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u ∈ separatedSet K, ∀ x : Fin q → ConfigurationVector n k m,
      (∀ i, IsConfigurationTame K C u (x i)) →
        |chartValue K G u (PointFactor.pair p p' q f) x| ≤ R := by
  by_cases hc : K.centre p = K.centre p'
  · let T := (fun u => centredPosition K u p) '' s ∪ (fun u => centredPosition K u p') '' s
    have hT : IsCompact T := (hs.image_of_continuousOn (continuousOn_centredPosition p)).union
      (hs.image_of_continuousOn (continuousOn_centredPosition p'))
    have hTt : T ⊆ (extChartAt (𝓡∂ (n + 1)) (K.centre p)).target := by
      rintro a (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact (extChartAt (𝓡∂ (n + 1)) _).map_source (K.source_mem u hu p)
      · change centredPosition K u p' ∈ _
        rw [hc]
        exact (extChartAt (𝓡∂ (n + 1)) _).map_source (K.source_mem u hu p')
    obtain ⟨R, hR0, hR⟩ := exists_nearbyPair_bound hf (K.centre p) hT hTt C
    refine ⟨R, hR0, fun u hu x hx => ?_⟩
    have hab : centredPosition K u p ≠ centredPosition K u p' := by
      intro h
      have := (isSeparated_centredMap hu).2 p p' hc hne
      rw [K.position u hu.1 p, K.position u hu.1 p'] at this
      exact this h
    refine le_trans (le_of_eq ?_) (hR _ (Or.inl ⟨u, hu.1, rfl⟩) _ (Or.inr ⟨u, hu.1, rfl⟩) hab
      (fun i => (configurationPosition p (x i), configurationPosition p' (x i))) fun i => ?_)
    · simp only [chartValue, ← hc]
      rfl
    · have h := (hx i).2 p p' hc hne
      rwa [K.position u hu.1 p, K.position u hu.1 p'] at h
  · obtain ⟨R, hR0, hR⟩ := exists_bound_apply hs (continuousOn_chartValue_pair (K := K) (G := G)
      hf p p' subset_rfl fun u hu => K.separated u hu p p' hc) C
    exact ⟨R, hR0, fun u hu x hx => hR u hu.1 x fun i => (hx i).1⟩

/-- Regular factors in centred coordinates are bounded on velocities respecting the scales. -/
theorem exists_chartValue_bound (hs : IsCompact s) (heta : IsSmoothOnTwoPoints P G.eta)
    {j : PointFactor n k m P.M P.N} (hj : j.IsRegular) (C : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u ∈ separatedSet K, ∀ x : Fin j.degree → ConfigurationVector n k m,
      (∀ i, IsConfigurationTame K C u (x i)) → |chartValue K G u j x| ≤ R := by
  cases j with
  | point p q f =>
    obtain ⟨R, hR0, hR⟩ := exists_bound_apply hs
      (continuousOn_chartValue_of_ne_edge (K := K) (G := G) hj (by simp) (by simp)) C
    exact ⟨R, hR0, fun u hu x hx => hR u hu.1 x fun i => (hx i).1⟩
  | boundary b q f =>
    obtain ⟨R, hR0, hR⟩ := exists_bound_apply hs
      (continuousOn_chartValue_of_ne_edge (K := K) (G := G) hj (by simp) (by simp)) C
    exact ⟨R, hR0, fun u hu x hx => hR u hu.1 x fun i => (hx i).1⟩
  | edge p p' => exact exists_chartValue_pair_bound (G := G) hs heta hj C
  | pair p p' q f => exact exists_chartValue_pair_bound hs hj.2 hj.1 C

end BVBFV
