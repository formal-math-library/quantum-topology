/-
Coordinates of configurations centred at a given configuration.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ConfigurationScales
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.GraphFactors
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.Straighten

/-!
# Centred coordinates of configurations

Near a configuration each point is read in the chart centred at it, so that points which coincide
in it share a chart.  A boundary point is read by its horizontal coordinates there.

* `BVBFV.Centring`: such coordinates on a set of coordinates of configurations.
* `BVBFV.exists_centring`: they exist on a compact neighbourhood.
-/

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} (P : PolarisedManifold n) (c : Fin k → P.M) (e : Fin m → P.N)

/-- The bulk points of the configuration with coordinates `u` in the charts at `c`. -/
def bulkPoints (u : ConfigurationVector n k m) : Fin k → P.M :=
  fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).symm (u.1 v)

/-- The boundary points of the configuration with coordinates `u` in the charts at `e`. -/
def boundaryPoints (u : ConfigurationVector n k m) : Fin m → P.N :=
  fun b => (extChartAt (𝓡 n) (e b)).symm (u.2 b)

/-- The points in `M` of the configuration with coordinates `u`. -/
abbrev chartPoint (u : ConfigurationVector n k m) : Fin k ⊕ Fin m → P.M :=
  configurationPoint P.incl (bulkPoints P c u) (boundaryPoints P e u)

/-- The map of the coordinate frame at the configuration with coordinates `u`. -/
def frameMap (u : ConfigurationVector n k m) :
    ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m :=
  ((ContinuousLinearMap.pi fun v : Fin k =>
      (tangentCoordChange (𝓡∂ (n + 1)) (c v) (bulkPoints P c u v) (bulkPoints P c u v)).comp
        (ContinuousLinearMap.proj v)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.pi fun b : Fin m =>
      (tangentCoordChange (𝓡 n) (e b) (boundaryPoints P e u b) (boundaryPoints P e u b)).comp
        (ContinuousLinearMap.proj b)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The coordinate frame is the image of the standard basis. -/
theorem configurationFrame_eq (u : ConfigurationVector n k m) :
    configurationFrame c (bulkPoints P c u) e (boundaryPoints P e u) =
      ⇑(frameMap P c e u) ∘ ⇑(configurationBasis n k m) := by
  funext i
  rw [Function.comp_apply, configurationBasis_apply, configurationFrame]
  rcases coordinateIndex n k m i with ⟨v, a⟩ | ⟨v, a⟩
  · refine Prod.ext (funext fun w => ?_) (funext fun b => ?_)
    · rcases eq_or_ne w v with rfl | hw
      · simp [frameMap]
      · simp [frameMap, hw]
    · simp [frameMap]
  · refine Prod.ext (funext fun w => ?_) (funext fun b => ?_)
    · simp [frameMap]
    · rcases eq_or_ne b v with rfl | hb
      · simp [frameMap]
      · simp [frameMap, hb]

/-- The configuration read in the charts centred at `z`, boundary points horizontally. -/
def centredMap (z : Fin k ⊕ Fin m → P.M) (u : ConfigurationVector n k m) :
    ConfigurationVector n k m :=
  (fun v => extChartAt (𝓡∂ (n + 1)) (z (Sum.inl v)) (bulkPoints P c u v),
    fun b => horizontalProj n
      (extChartAt (𝓡∂ (n + 1)) (z (Sum.inr b)) (P.incl (boundaryPoints P e u b))))

/-- Centred coordinates on a set `s` of coordinates of configurations in the charts at `c`,
`e`. -/
structure Centring (s : Set (ConfigurationVector n k m)) where
  /-- The centres of the charts. -/
  centre : Fin k ⊕ Fin m → P.M
  /-- The derivative of the change of coordinates. -/
  deriv : ConfigurationVector n k m → ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m
  /-- The inverse derivative at a boundary point. -/
  invDeriv : Fin m → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
  bulk_mem : ∀ u ∈ s, ∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target
  boundary_mem : ∀ u ∈ s, ∀ b, u.2 b ∈ (extChartAt (𝓡 n) (e b)).target
  source_mem : ∀ u ∈ s, ∀ p, chartPoint P c e u p ∈ (extChartAt (𝓡∂ (n + 1)) (centre p)).source
  separated : ∀ u ∈ s, ∀ p q, centre p ≠ centre q → chartPoint P c e u p ≠ chartPoint P c e u q
  hasFDerivWithinAt : ∀ u ∈ s, HasFDerivWithinAt (centredMap P c e centre) (deriv u) s u
  injOn : InjOn (centredMap P c e centre) s
  continuousOn : ContinuousOn (centredMap P c e centre) s
  continuousOn_deriv : ContinuousOn deriv s
  continuousOn_invDeriv : ∀ b, ContinuousOn (fun u => invDeriv b (u.2 b)) s
  position : ∀ u ∈ s, ∀ p, configurationPosition p (centredMap P c e centre u) =
    extChartAt (𝓡∂ (n + 1)) (centre p) (chartPoint P c e u p)
  position_deriv : ∀ u ∈ s, ∀ p x,
    tangentCoordChange (𝓡∂ (n + 1)) (chartPoint P c e u p) (centre p) (chartPoint P c e u p)
        (configurationPointDeriv P.incl (boundaryPoints P e u) p (frameMap P c e u x)) =
      configurationPosition p (deriv u x)
  invDeriv_deriv : ∀ u ∈ s, ∀ b x, invDeriv b (u.2 b) ((deriv u x).2 b) = x.2 b

/-- Near every configuration with coordinates in the images of the charts there are centred
coordinates on a compact neighbourhood. -/
theorem exists_centring {u₀ : ConfigurationVector n k m}
    (hb : ∀ v, u₀.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target)
    (he : ∀ b, u₀.2 b ∈ (extChartAt (𝓡 n) (e b)).target) :
    ∃ s : Set (ConfigurationVector n k m), IsCompact s ∧
      s ∈ 𝓝[{u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 1))}] u₀ ∧ Nonempty (Centring P c e s) := by
  choose U D D' hUo hu₀U hUt hUs hUlift hUinj hUχ hUD hUD' hUinv hUder using fun b =>
    exists_boundaryStraightening P (e b) (he b)
  let A : Set (ConfigurationVector n k m) := {u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 1))}
  let z : Fin k ⊕ Fin m → P.M := chartPoint P c e u₀
  have hbulk : ∀ v, Tendsto (fun u : ConfigurationVector n k m => u.1 v) (𝓝[A] u₀)
      (𝓝[range (𝓡∂ (n + 1))] (u₀.1 v)) := fun v =>
    (((continuous_apply v).comp continuous_fst).continuousWithinAt).tendsto_nhdsWithin
      fun u hu => hu v
  have hbdry : ∀ b, Tendsto (fun u : ConfigurationVector n k m => u.2 b) (𝓝[A] u₀)
      (𝓝 (u₀.2 b)) := fun b =>
    (((continuous_apply b).comp continuous_snd).continuousWithinAt).tendsto
  have htarget : ∀ v, ∀ᶠ u in 𝓝[A] u₀, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target :=
    fun v => (hbulk v).eventually (extChartAt_target_mem_nhdsWithin_of_mem (hb v))
  have hX : ∀ p, Tendsto (fun u => chartPoint P c e u p) (𝓝[A] u₀) (𝓝 (z p)) := by
    rintro (v | b)
    · exact (((continuousOn_extChartAt_symm (c v)) _ (hb v)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin_of_mem (hb v))).tendsto.comp (hbulk v)
    · exact ((P.smooth_incl.continuous.continuousAt).comp
        (continuousAt_extChartAt_symm'' (he b))).tendsto.comp (hbdry b)
  have hall : ∀ᶠ u in 𝓝[A] u₀, (∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target) ∧
      (∀ b, u.2 b ∈ U b) ∧ (∀ p, chartPoint P c e u p ∈ (extChartAt (𝓡∂ (n + 1)) (z p)).source) ∧
      ∀ p q, z p ≠ z q → chartPoint P c e u p ≠ chartPoint P c e u q := by
    refine (eventually_all.2 htarget).and ((eventually_all.2 fun b =>
      (hbdry b).eventually ((hUo b).mem_nhds (hu₀U b))).and ((eventually_all.2 fun p =>
        (hX p).eventually ((isOpen_extChartAt_source (z p)).mem_nhds
          (mem_extChartAt_source (z p)))).and (eventually_all.2 fun p => eventually_all.2 fun q =>
            ?_)))
    rcases eq_or_ne (z p) (z q) with h | h
    · exact Eventually.of_forall fun u hne => absurd h hne
    · filter_upwards [((hX p).prodMk_nhds (hX q)).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h)] with u hu _ using hu
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.1 hall
  let s : Set (ConfigurationVector n k m) := Metric.closedBall u₀ (δ / 2) ∩ A
  have hs : ∀ u ∈ s, (∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target) ∧
      (∀ b, u.2 b ∈ U b) ∧ (∀ p, chartPoint P c e u p ∈ (extChartAt (𝓡∂ (n + 1)) (z p)).source) ∧
      ∀ p q, z p ≠ z q → chartPoint P c e u p ≠ chartPoint P c e u q := fun u hu =>
    hδsub ⟨lt_of_le_of_lt (Metric.mem_closedBall.1 hu.1) (by linarith), hu.2⟩
  have hAclosed : IsClosed A := by
    simp only [A, Set.ofPred_forall]
    exact isClosed_iInter fun v =>
      (𝓡∂ (n + 1)).isClosed_range.preimage ((continuous_apply v).comp continuous_fst)
  refine ⟨s, (isCompact_closedBall _ _).inter_right hAclosed,
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ (by linarith)))
      self_mem_nhdsWithin, ?_⟩
  let deriv : ConfigurationVector n k m →
      ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m := fun u =>
    (ContinuousLinearMap.pi fun v : Fin k =>
        (tangentCoordChange (𝓡∂ (n + 1)) (c v) (z (Sum.inl v)) (bulkPoints P c u v)).comp
          ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))).prod
      (ContinuousLinearMap.pi fun b : Fin m =>
        (D b (u.2 b)).comp ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hxsrc : ∀ u ∈ s, ∀ v,
      bulkPoints P c u v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).source := fun u hu v =>
    (extChartAt (𝓡∂ (n + 1)) (c v)).map_target ((hs u hu).1 v)
  have hd : ∀ u ∈ s, HasFDerivWithinAt (centredMap P c e z) (deriv u) s u := by
    intro u hu
    refine HasFDerivWithinAt.prodMk (hasFDerivWithinAt_pi.2 fun v => ?_)
      (hasFDerivWithinAt_pi.2 fun b => ?_)
    · have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ (n + 1)) (x := c v)
        (y := z (Sum.inl v)) (z := bulkPoints P c u v) ⟨hxsrc u hu v, (hs u hu).2.2.1 (Sum.inl v)⟩
      rw [show extChartAt (𝓡∂ (n + 1)) (c v) (bulkPoints P c u v) = u.1 v from
        (extChartAt (𝓡∂ (n + 1)) (c v)).right_inv ((hs u hu).1 v)] at h
      exact h.comp u ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin k => EuclideanSpace ℝ (Fin (n + 1))) v).comp
          (ContinuousLinearMap.fst ℝ _ _)).hasFDerivWithinAt fun x (hx : x ∈ s) => hx.2 v
    · exact (hUder b (u.2 b) ((hs u hu).2.1 b)).1.comp_hasFDerivWithinAt u
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => EuclideanSpace ℝ (Fin n))
          b).comp (ContinuousLinearMap.snd ℝ _ _)).hasFDerivWithinAt
  have hmaps : ∀ v, MapsTo (bulkPoints P c · v) s
      ((extChartAt (𝓡∂ (n + 1)) (c v)).source ∩
        (extChartAt (𝓡∂ (n + 1)) (z (Sum.inl v))).source) :=
    fun v u hu => ⟨hxsrc u hu v, (hs u hu).2.2.1 (Sum.inl v)⟩
  have hxc : ∀ v, ContinuousOn (bulkPoints P c · v) s := fun v =>
    (continuousOn_extChartAt_symm (c v)).comp
      ((continuous_apply v).comp continuous_fst).continuousOn fun u hu => (hs u hu).1 v
  refine ⟨{
    centre := z
    deriv := deriv
    invDeriv := D'
    bulk_mem := fun u hu => (hs u hu).1
    boundary_mem := fun u hu b => hUt b ((hs u hu).2.1 b)
    source_mem := fun u hu => (hs u hu).2.2.1
    separated := fun u hu => (hs u hu).2.2.2
    hasFDerivWithinAt := hd
    injOn := ?_
    continuousOn := fun u hu => (hd u hu).continuousWithinAt
    continuousOn_deriv := ?_
    continuousOn_invDeriv := fun b => (hUD' b).comp
      ((continuous_apply b).comp continuous_snd).continuousOn fun u hu => (hs u hu).2.1 b
    position := ?_
    position_deriv := ?_
    invDeriv_deriv := fun u hu b x => hUinv b (u.2 b) ((hs u hu).2.1 b) (x.2 b) }⟩
  · intro u hu u' hu' h
    refine Prod.ext (funext fun v => ?_) (funext fun b => ?_)
    · have h1 := congrFun (congrArg Prod.fst h) v
      have h2 := (extChartAt (𝓡∂ (n + 1)) (z (Sum.inl v))).injOn
        ((hs u hu).2.2.1 (Sum.inl v)) ((hs u' hu').2.2.1 (Sum.inl v)) h1
      exact (extChartAt (𝓡∂ (n + 1)) (c v)).symm.injOn ((hs u hu).1 v) ((hs u' hu').1 v) h2
    · exact hUinj b ((hs u hu).2.1 b) ((hs u' hu').2.1 b) (congrFun (congrArg Prod.snd h) b)
  · refine continuousOn_clm_apply.2 fun x => ?_
    refine (continuousOn_pi.2 fun v => ?_).prodMk (continuousOn_pi.2 fun b => ?_)
    · exact ((continuousOn_tangentCoordChange (I := 𝓡∂ (n + 1)) (c v) (z (Sum.inl v))).comp
        (hxc v) (hmaps v)).clm_apply continuousOn_const
    · exact ((hUD b).comp ((continuous_apply b).comp continuous_snd).continuousOn
        fun u hu => (hs u hu).2.1 b).clm_apply continuousOn_const
  · intro u hu p
    rcases p with v | b
    · rfl
    · exact hUlift b (u.2 b) ((hs u hu).2.1 b)
  · intro u hu p x
    rcases p with v | b
    · exact tangentCoordChange_comp (I := 𝓡∂ (n + 1))
        ⟨⟨hxsrc u hu v, mem_extChartAt_source _⟩, (hs u hu).2.2.1 (Sum.inl v)⟩
    · exact (hUder b (u.2 b) ((hs u hu).2.1 b)).2 (x.2 b)

end BVBFV
