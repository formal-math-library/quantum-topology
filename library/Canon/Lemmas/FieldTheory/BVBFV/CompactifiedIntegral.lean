/-
The integral over configurations is that over the compactified configuration space.
-/
import Canon.Lemmas.FieldTheory.BVBFV.CompactifiedIntegral.Section
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.Manifold.Integral.IntegrableParametrization

/-!
# Integrals over the compactified configuration space

`BVBFV.configurationIntegral` integrates over the configurations of distinct points.  These are the
interior of the compactified configuration space, a compact manifold with corners on which the forms
of Feynman graphs are smooth.  For any such compactification the integral is that of the form over
the compact manifold with corners; the form need not be continuous at the boundary if it is
absolutely integrable.

## Main definitions

* `BVBFV.IsCompactification`: a manifold with corners whose interior is the space of configurations.

## Main results

* `BVBFV.isCompactification_one`: a manifold with boundary is that of its one-point configurations.
* `BVBFV.IsCompactification.integral_eq`: the integrals of an integrable form agree.
* `BVBFV.IsCompactification.configurationIntegral_eq`: those of a form continuous in charts agree.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {C : Type*} [TopologicalSpace C] [ChartedSpace H C] [IsManifold J ∞ C]

/-- The maps `p`, `r` from a manifold with corners `C` to the points of `M` and of `N` make it a
compactified configuration space: they are smooth and identify its interior with the configurations
of distinct points of the interior of `M` and distinct points of `N` in an open part `P`, and `C` is
oriented as the product `M^k × N^m`.  In the applications `N` is the boundary of `M`, and `P` says
which of the points lie in which part of the boundary. -/
structure IsCompactification (hdim : k * (n + 1) + m * n = finrank ℝ E)
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)
    (P : Set (Fin m → N)) (o : Manifold.Orientation J C) (p : C → Fin k → M)
    (r : C → Fin m → N) : Prop where
  /-- The part of the powers of `N` is open. -/
  isOpen : IsOpen P
  /-- The points of `M` depend smoothly on the point of `C`. -/
  contMDiff_bulk : ∀ v, ContMDiff J (𝓡∂ (n + 1)) ∞ fun z => p z v
  /-- The points of `N` depend smoothly on the point of `C`. -/
  contMDiff_boundary : ∀ b, ContMDiff J (𝓡 n) ∞ fun z => r z b
  /-- The interior is the space of configurations. -/
  bijOn : BijOn (fun z => (p z, r z)) (J.interior C) (interiorConfigurations n P)
  /-- In the interior the coordinate frame of `M^k × N^m` comes from a frame of `C` of the same
  sign. -/
  exists_frame : ∀ z ∈ J.interior C, ∃ w : Fin (k * (n + 1) + m * n) → E,
    (∀ i, configurationDeriv J p r z (w i) = configurationFrame (p z) (p z) (r z) (r z) i) ∧
      Manifold.frameSign (o.toFun z) (fun i => w (Fin.cast hdim.symm i)) =
        configurationSign oM oN (p z) (p z) (r z) (r z)

variable {p : C → Fin k → M} {r : C → Fin m → N} {hdim : k * (n + 1) + m * n = finrank ℝ E}
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
  {P : Set (Fin m → N)} {o : Manifold.Orientation J C}

/-- **One point**: a manifold with boundary is the compactified space of its configurations of one
point. -/
theorem isCompactification_one
    (hdim : 1 * (n + 1) + 0 * n = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsCompactification hdim oM oN univ oM (fun z _ => z) (fun _ => Fin.elim0) where
  isOpen := isOpen_univ
  contMDiff_bulk _ := contMDiff_id
  contMDiff_boundary b := b.elim0
  bijOn := by
    refine ⟨fun z hz => ⟨⟨Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _, fun _ => hz⟩, mem_univ _⟩,
      fun z _ z' _ h => congrFun (congrArg Prod.fst h) 0, fun x hx => ⟨x.1 0, hx.1.2.2 0,
        Prod.ext (funext fun v => congrArg x.1 (Subsingleton.elim 0 v)) (Subsingleton.elim _ _)⟩⟩
  exists_frame z _ := by
    let w : Fin (1 * (n + 1) + 0 * n) → EuclideanSpace ℝ (Fin (n + 1)) := fun i =>
      (configurationFrame (N := N) (fun _ : Fin 1 => z) (fun _ => z) Fin.elim0 Fin.elim0 i).1 0
    refine ⟨w, fun i => Prod.ext (funext fun v => ?_) (Subsingleton.elim _ _), ?_⟩
    · rw [Subsingleton.elim v 0]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) =>
        L (w i)) (mfderiv_id (I := 𝓡∂ (n + 1)) (x := z))
    · rw [configurationSign, Fin.prod_univ_zero, mul_one, Fin.prod_univ_one]
      refine congrArg (Manifold.frameSign (oM.toFun z)) (funext fun a => ?_)
      have h : coordinateIndex n 1 0 (Fin.cast hdim.symm a) =
          Sum.inl (0, Fin.cast finrank_euclideanSpace_fin a) := by
        rw [← Equiv.eq_symm_apply]
        ext
        simp [coordinateIndex]
      simp only [w, configurationFrame, h]
      exact Pi.single_eq_same _ _

/-- The differential of the maps to the points is invertible in the interior. -/
theorem IsCompactification.bijective (h : IsCompactification hdim oM oN P o p r) {z : C}
    (hz : z ∈ J.interior C) : Function.Bijective (configurationDeriv (n := n) J p r z) := by
  obtain ⟨w, hw, -⟩ := h.exists_frame z hz
  have hs : Function.Surjective (configurationDeriv (n := n) J p r z) := by
    refine (LinearMap.range_eq_top (f := (configurationDeriv (n := n) J p r z).toLinearMap)).1
      (top_le_iff.1 ?_)
    rw [← (configurationBasis n k m).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨w i, (hw i).trans (configurationFrame_self_eq _ _ i)⟩
  have hfin : finrank ℝ E = finrank ℝ (ConfigurationVector n k m) := by
    rw [← hdim, ← Fintype.card_fin (k * (n + 1) + m * n)]
    exact (finrank_eq_card_basis (configurationBasis n k m)).symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f :=
    (configurationDeriv (n := n) J p r z).toLinearMap)).2 hs, hs⟩

/-- The values of a form on the compactified space are those of a form on configurations. -/
theorem IsCompactification.isConfigurationForm (h : IsCompactification hdim oM oN P o p r)
    {α : (z : C) → TangentSpace J z [⋀^Fin (k * (n + 1) + m * n)]→L[ℝ] ℂ}
    {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : ∀ z ∈ J.interior C, ∀ w : Fin (k * (n + 1) + m * n) → E,
      α z w = F (p z) (r z) fun i => configurationDeriv J p r z (w i))
    (hF0 : ∀ x, ∀ y ∉ P, ∀ w, F x y w = 0) :
    Supplements.IsConfigurationForm F := fun x y hx hy hi => by
  by_cases hP : y ∈ P
  swap
  · exact ⟨0, fun w => hF0 x y hP w⟩
  obtain ⟨z, hz, hxy⟩ := h.bijOn.surjOn (show (x, y) ∈ _ from ⟨⟨hx, hy, hi⟩, hP⟩)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
  let L := LinearEquiv.ofBijective (configurationDeriv (n := n) J p r z).toLinearMap
    (h.bijective hz)
  refine ⟨((α z).toAlternatingMap : E [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℂ).compLinearMap
    L.symm.toLinearMap, fun w => ?_⟩
  refine Eq.trans ?_ (hF z hz fun i => L.symm (w i)).symm
  exact congrArg _ (funext fun i => (L.apply_symm_apply (w i)).symm)

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] [CompactSpace M] [CompactSpace N] in
/-- Almost all coordinates of configurations are those of points in the interior. -/
theorem ae_interiorTarget (c : Fin k → M) (e : Fin m → N) :
    MeasurableSet (configurationTarget (n := n) c e ∩ {u | ∀ v, 0 < u.1 v 0}) ∧
      (configurationTarget (n := n) c e ∩ {u | ∀ v, 0 < u.1 v 0} : Set (ConfigurationVector n k m))
        =ᵐ[volume] configurationTarget (n := n) c e := by
  refine ⟨measurableSet_target.inter ?_, ?_⟩
  · have h : {u : ConfigurationVector n k m | ∀ v, 0 < u.1 v 0} =
        ⋂ v, {u : ConfigurationVector n k m | 0 < u.1 v 0} := by
      ext u
      simp
    rw [h]
    exact MeasurableSet.iInter fun v => (isOpen_lt continuous_const (by fun_prop)).measurableSet
  · have h0 : ∀ᵐ u : ConfigurationVector n k m, ∀ v, u.1 v 0 ≠ 0 :=
      ae_all_iff.2 fun v => measure_mono_null (fun u hu => not_not.1 hu) (volume_height_eq_zero v)
    filter_upwards [h0] with u hu
    refine propext ⟨fun h => h.1, fun h => ⟨h, fun v => lt_of_le_of_ne ?_ (hu v).symm⟩⟩
    have h1 := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) (c v) (h.1 v)
    rwa [range_modelWithCornersEuclideanHalfSpace] at h1

/-- The weighted coefficient of the form at the coordinates of a configuration is that of the form
on the compactified space on a frame over the coordinate frame. -/
theorem IsCompactification.configurationIntegrand_eq (h : IsCompactification hdim oM oN P o p r)
    {α : (z : C) → TangentSpace J z [⋀^Fin (k * (n + 1) + m * n)]→L[ℝ] ℂ}
    {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : ∀ z ∈ J.interior C, ∀ w : Fin (k * (n + 1) + m * n) → E,
      α z w = F (p z) (r z) fun i => configurationDeriv J p r z (w i))
    {c : Fin k → M} {e : Fin m → N} {u : ConfigurationVector n k m} (hu : u ∈ configurationBox c e)
    {z : C} (hz : z ∈ J.interior C) (h1 : p z = configurationBulkPoint c u)
    (h2 : r z = configurationBoundaryPoint e u) {w : Fin (k * (n + 1) + m * n) → E}
    (hw : ∀ i, configurationDeriv J p r z (w i) = chartTangent c e u (configurationBasis n k m i)) :
    Manifold.frameSign (o.toFun z) (fun i => w (Fin.cast hdim.symm i)) •
        (partitionWeight (n := n) (c, e) (p z) (r z) • α z) w =
      configurationIntegrand oM oN F c e u := by
  obtain ⟨w', hw', ho⟩ := h.exists_frame z hz
  have hs := frameSign_eq_configurationSign (oM := oM) (oN := oN) hdim (o.toFun z)
    (h.bijective hz).1 hu (fun i => (hw' i).trans (configurationFrame_self_eq _ _ i)) hw
    (by rw [← h1, ← h2]; exact ho)
  have hfr : (fun i => configurationDeriv (n := n) J p r z (w i)) =
      configurationFrame c (configurationBulkPoint c u) e (configurationBoundaryPoint e u) :=
    funext fun i => (hw i).trans ((congrArg (chartTangent c e u) (configurationBasis_apply i)).trans
      (configurationFrame_eq_chartTangent c e u i).symm)
  refine (congrArg (fun x : ℂ => Manifold.frameSign (o.toFun z)
    (fun i => w (Fin.cast hdim.symm i)) • (partitionWeight (n := n) (c, e) (p z) (r z) • x))
    (hF z hz w)).trans (Eq.trans ?_
      (congrFun (configurationIntegrand_eq_chartCoefficient (oM := oM) (oN := oN) (F := F) (c, e))
        u).symm)
  rw [hfr, h1, h2]
  refine (congrArg (fun s : ℝ => s • _) hs).trans ?_
  rw [Complex.real_smul, Complex.real_smul]
  rfl

omit [FiniteDimensional ℝ E] in
/-- A form weighted by a product of partitions of unity is continuous in charts. -/
theorem IsCompactification.continuousInCharts_smul (h : IsCompactification hdim oM oN P o p r)
    {α : (z : C) → TangentSpace J z [⋀^Fin (k * (n + 1) + m * n)]→L[ℝ] ℂ}
    (hα : Manifold.ContinuousInCharts J α) (ce : (Fin k → M) × (Fin m → N)) :
    Manifold.ContinuousInCharts J fun z => partitionWeight (n := n) ce (p z) (r z) • α z :=
  fun x v => ContinuousOn.smul (f := fun z => partitionWeight (n := n) ce (p z) (r z))
    (Continuous.continuousOn ((continuous_finsetProd _ fun v _ =>
      ((Manifold.chartPartition (𝓡∂ (n + 1)) M).1 (ce.1 v)).contMDiff.continuous.comp
        (h.contMDiff_bulk v).continuous).mul (continuous_finsetProd _ fun b _ =>
          ((Manifold.chartPartition (𝓡 n) N).1 (ce.2 b)).contMDiff.continuous.comp
            (h.contMDiff_boundary b).continuous))) (hα x v)

/-- **Coordinates on the interior**: the coordinates of configurations in a product of charts
parametrize the part of the interior where the weight of these charts is nonzero.  In them the
weighted form is the integrand of the integral over configurations. -/
theorem IsCompactification.exists_coordinates [Nonempty C]
    (h : IsCompactification hdim oM oN P o p r)
    {α : (z : C) → TangentSpace J z [⋀^Fin (k * (n + 1) + m * n)]→L[ℝ] ℂ}
    {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : ∀ z ∈ J.interior C, ∀ w : Fin (k * (n + 1) + m * n) → E,
      α z w = F (p z) (r z) fun i => configurationDeriv J p r z (w i))
    (hF0 : ∀ x, ∀ y ∉ P, ∀ w, F x y w = 0) (c : Fin k → M) (e : Fin m → N) :
    ∃ (U : Set (ConfigurationVector n k m)) (g : ConfigurationVector n k m → C), MeasurableSet U ∧
      (∀ u ∈ U, MDifferentiableAt 𝓘(ℝ, ConfigurationVector n k m) J g u) ∧ InjOn g U ∧
      (∀ z ∈ J.interior C, partitionWeight (n := n) (c, e) (p z) (r z) • α z ≠ 0 → z ∈ g '' U) ∧
      EqOn (fun u => Manifold.frameSign (o.toFun (g u)) (fun i =>
          mfderiv 𝓘(ℝ, ConfigurationVector n k m) J g u
            (configurationBasis n k m (Fin.cast hdim.symm i))) •
          (partitionWeight (n := n) (c, e) (p (g u)) (r (g u)) • α (g u)) fun i =>
            mfderiv 𝓘(ℝ, ConfigurationVector n k m) J g u (configurationBasis n k m i))
        (configurationIntegrand oM oN F c e) U ∧
      (IntegrableOn (configurationIntegrand oM oN F c e) (configurationTarget c e) ↔
        IntegrableOn (configurationIntegrand oM oN F c e) U) ∧
      ∫ u in configurationTarget c e, configurationIntegrand oM oN F c e u =
        ∫ u in U, configurationIntegrand oM oN F c e u := by
  obtain ⟨hS, hST⟩ := ae_interiorTarget (n := n) c e
  set S : Set (ConfigurationVector n k m) := configurationTarget c e ∩ {u | ∀ v, 0 < u.1 v 0}
  set U : Set (ConfigurationVector n k m) := S ∩ configurationBoundaryPoint e ⁻¹' P
  have hU : MeasurableSet U := measurableSet_inter_preimage hS (continuousOn_pi.2 fun b =>
    (continuousOn_configurationBoundaryPoint b).mono fun u hu => ⟨hu.1.1, hu.1.2.1⟩) h.isOpen
  have hzero : ∀ u ∈ S \ U, configurationIntegrand oM oN F c e u = 0 := fun u hu =>
    mul_eq_zero_of_right _ (hF0 _ _ (fun hP => hu.2 ⟨hu.1, hP⟩) _)
  obtain ⟨g, hg1, hg2⟩ := exists_configurationSection hdim.symm h.contMDiff_bulk
    h.contMDiff_boundary h.bijOn (fun z hz => (h.bijective hz).1) c e
  have hg := fun u (hu : u ∈ U) => hg2 u hu.1.1 ⟨fun v => ⟨hu.1.1.1 v, hu.1.2 v⟩, hu.1.1.2.1⟩ hu.2
  refine ⟨U, g, hU, fun u hu => (hg u hu).2.2.2.1, fun x hx y hy hxy => ?_, fun z hz hne => ?_,
    fun u hu => ?_, ?_, ?_⟩
  · obtain ⟨-, h1, h2, -⟩ := hg _ hx
    obtain ⟨-, h3, h4, -⟩ := hg _ hy
    have h5 := h1.symm.trans ((congrArg p hxy).trans h3)
    have h6 := h2.symm.trans ((congrArg r hxy).trans h4)
    exact Prod.ext (funext fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).symm.injOn (hx.1.1.1 v)
      (hy.1.1.1 v) (congrFun h5 v)) (funext fun v => (extChartAt (𝓡 n) (e v)).symm.injOn
        (hx.1.1.2.1 v) (hy.1.1.2.1 v) (congrFun h6 v))
  · obtain ⟨u, hu, hui, huP, hgu⟩ := hg1 z hz (by_contra fun h0 => hne
      ((congrArg (· • α z) (partitionWeight_eq_zero (ce := (c, e)) h0)).trans
        (zero_smul ℝ (α z))))
    exact ⟨u, ⟨⟨hu, fun v => (hui.1 v).2⟩, huP⟩, hgu⟩
  · exact h.configurationIntegrand_eq hF ⟨hu.1.1.1, hu.1.1.2.1⟩ (hg u hu).1 (hg u hu).2.1
      (hg u hu).2.2.1 (fun i => (hg u hu).2.2.2.2 (configurationBasis n k m i))
  · exact ⟨fun h => h.mono_set (inter_subset_left.trans inter_subset_left), fun h =>
      (integrableOn_congr_set_ae hST).1 (h.of_forall_sdiff_eq_zero hS hzero)⟩
  · rw [← setIntegral_congr_set hST, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS
      inter_subset_left hzero]

omit [FiniteDimensional ℝ E] in
/-- Without compactified configurations the integral over configurations is zero. -/
theorem IsCompactification.configurationIntegral_eq_zero [IsEmpty C]
    (h : IsCompactification hdim oM oN P o p r)
    {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF0 : ∀ x, ∀ y ∉ P, ∀ w, F x y w = 0) :
    IsConfigurationIntegrable oM oN F ∧ configurationIntegral oM oN F = 0 := by
  have hF := configurationIntegral_congr (oM := oM) (oN := oN) (F := F) (F' := fun _ _ _ => 0)
    fun x y hx hy hi w => hF0 x y (fun hP => by
      obtain ⟨z, -⟩ := h.bijOn.surjOn (show (x, y) ∈ _ from ⟨⟨hx, hy, hi⟩, hP⟩)
      exact isEmptyElim z) w
  exact ⟨hF.1.2 Supplements.isConfigurationIntegrable_zero,
    hF.2.trans Supplements.configurationIntegral_zero⟩

variable [MeasurableSpace E] [BorelSpace E] [T2Space C] [CompactSpace C]

/-- A form on the compactified space which is continuous in charts is absolutely integrable over the
configurations. -/
theorem IsCompactification.isConfigurationIntegrable (h : IsCompactification hdim oM oN P o p r)
    {α : (z : C) → TangentSpace J z [⋀^Fin (k * (n + 1) + m * n)]→L[ℝ] ℂ}
    (hα : Manifold.ContinuousInCharts J α)
    {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : ∀ z ∈ J.interior C, ∀ w : Fin (k * (n + 1) + m * n) → E,
      α z w = F (p z) (r z) fun i => configurationDeriv J p r z (w i))
    (hF0 : ∀ x, ∀ y ∉ P, ∀ w, F x y w = 0) : IsConfigurationIntegrable oM oN F := by
  rcases isEmpty_or_nonempty C with hC | hC
  · exact (h.configurationIntegral_eq_zero hF0).1
  refine ⟨h.isConfigurationForm hF hF0, fun c e => ?_⟩
  obtain ⟨U, g, hU, hg, hinj, hsurj, heq, hi, -⟩ := h.exists_coordinates hF hF0 c e
  have h1 := (Manifold.integral_eq_setIntegral_of_interior J o (h.continuousInCharts_smul hα (c, e))
    hdim (configurationBasis n k m) hU hg hinj hsurj).1
  rw [addHaar_configurationBasis] at h1
  exact hi.2 (h1.congr_fun heq hU)

/-- **The integral of an absolutely integrable form** over the configurations is that over the
compactified configuration space. -/
theorem IsCompactification.integral_eq (h : IsCompactification hdim oM oN P o p r)
    {α : (z : C) → TangentSpace J z [⋀^Fin (k * (n + 1) + m * n)]→L[ℝ] ℂ}
    {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : ∀ z ∈ J.interior C, ∀ w : Fin (k * (n + 1) + m * n) → E,
      α z w = F (p z) (r z) fun i => configurationDeriv J p r z (w i))
    (hF0 : ∀ x, ∀ y ∉ P, ∀ w, F x y w = 0) (hint : IsConfigurationIntegrable oM oN F) :
    Manifold.integral J o α = configurationIntegral oM oN F := by
  obtain ⟨S, hS, hS1⟩ := exists_finset_partitionWeight n k m M N
  rcases isEmpty_or_nonempty C with hC | hC
  · rw [(h.configurationIntegral_eq_zero hF0).2, Manifold.integral, dif_pos hdim]
    exact finsum_of_isEmpty _
  choose U g hU hg hinj hsurj heq hi hUi using fun ce : (Fin k → M) × (Fin m → N) =>
    h.exists_coordinates hF hF0 ce.1 ce.2
  have hα : α = fun z => ∑ ce ∈ S, partitionWeight (n := n) ce (p z) (r z) • α z :=
    funext fun z => by rw [← Finset.sum_smul, hS1, one_smul]
  rw [configurationIntegral_eq_sum hint hS, hα, Manifold.integral_sum_eq_sum_setIntegral J o S hdim
    (configurationBasis n k m) (fun ce _ => hU ce) (fun ce _ => hg ce) (fun ce _ => hinj ce)
    (fun ce _ => hsurj ce), addHaar_configurationBasis]
  · exact Finset.sum_congr rfl fun ce _ =>
      (setIntegral_congr_fun (hU ce) (heq ce)).trans (hUi ce).symm
  · rw [addHaar_configurationBasis]
    exact fun ce _ => ((hi ce).1 (hint.2 ce.1 ce.2)).congr_fun (heq ce).symm (hU ce)

/-- **The integral over configurations is that over the compactified configuration space**: a form
on the compactified space which is continuous in charts is absolutely integrable over the
configurations, and both integrals agree. -/
theorem IsCompactification.configurationIntegral_eq (h : IsCompactification hdim oM oN P o p r)
    {α : (z : C) → TangentSpace J z [⋀^Fin (k * (n + 1) + m * n)]→L[ℝ] ℂ}
    (hα : Manifold.ContinuousInCharts J α)
    {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : ∀ z ∈ J.interior C, ∀ w : Fin (k * (n + 1) + m * n) → E,
      α z w = F (p z) (r z) fun i => configurationDeriv J p r z (w i))
    (hF0 : ∀ x, ∀ y ∉ P, ∀ w, F x y w = 0) :
    IsConfigurationIntegrable oM oN F ∧
      configurationIntegral oM oN F = Manifold.integral J o α :=
  have hi := h.isConfigurationIntegrable hα hF hF0
  ⟨hi, (h.integral_eq hF hF0 hi).symm⟩

end BVBFV
