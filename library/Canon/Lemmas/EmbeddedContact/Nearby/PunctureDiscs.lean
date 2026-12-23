/-
Holomorphic discs about the punctures of a surface with complex tangent planes.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.FarPoints
import Canon.Lemmas.EmbeddedContact.Nearby.SurfaceDisc
import Canon.Lemmas.EmbeddedContact.SheetedEnd.CurveEnds
import Canon.Lemmas.EmbeddedContact.SheetedEnd.EndWindings
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscFamily
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DoublePoints
import Canon.Lemmas.RiemannSurface.Trap

/-!
# Discs about punctures

An immersed surface whose tangent planes are complex lines is near each of its points a holomorphic
disc. If it is near a puncture close to a nondegenerate closed orbit, then it is there the image of
a punctured holomorphic disc.

## Main results

* `EmbeddedContact.exists_transition`: two holomorphic discs in the surface through one point differ
  by a holomorphic map.
* `EmbeddedContact.exists_punctureDisc`: the discs about the punctures.
-/

open FarFloer.Taubes Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Parametrisation

variable {M : Type*} [TopologicalSpace M] [T2Space M] {w : Parametrisation M}
  [CompactSpace w.Domain] [T2Space w.Domain] (hw : ContinuousOn w.map w.interior)
  (hp : ∀ p ∈ w.punctures, Tendsto (fun z => |(w.map z).1|) (𝓝[≠] p) atTop)

include hw hp

/-- **Discs in a surface** with isolated double points come from discs in its domain. -/
theorem exists_lift [Nonempty w.Domain] (h1 : ∀ z ∈ w.interior, ∀ᶠ z' in 𝓝[≠] z,
      w.interior ∩ w.map ⁻¹' {w.map z'} = {z'}) {U : Set ℂ} (hU : IsOpen U) {ψ : ℂ → ℝ × M}
    (hψ : ContinuousOn ψ U) (hi : InjOn ψ U) {k : ℕ} (hk : 0 < k)
    (hn : ∀ a ∈ U, (w.interior ∩ w.map ⁻¹' {ψ a}).ncard = k) :
    ∃ b : ℂ → w.Domain, ContinuousOn b U ∧ ∀ a ∈ U, w.interior ∩ w.map ⁻¹' {ψ a} = {b a} := by
  have h2 (a : ℂ) (ha : a ∈ U) : ∃ z, w.interior ∩ w.map ⁻¹' {ψ a} = {z} := by
    rw [← ncard_eq_one, hn a ha]
    have h2 := eventually_forall_mem hw hp (x := ψ a)
      (O := {z | w.map z = ψ a ∨ w.interior ∩ w.map ⁻¹' {w.map z} = {z}}) fun z hz hza => by
        filter_upwards [eventually_nhdsWithin_iff.1 (h1 z hz)] with z' h2
        exact or_iff_not_imp_left.2 fun h3 => h2 fun h => h3 (h ▸ hza)
    have h3 := (hψ.continuousAt (hU.mem_nhds ha)).eventually h2
    obtain ⟨a', ⟨h4, ha'⟩, hne⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      (h3.and (hU.mem_nhds ha))).and (self_mem_nhdsWithin (s := {a}ᶜ))).exists
    obtain ⟨z, hz, hza⟩ := nonempty_of_ncard_ne_zero ((hn a' ha').trans_ne hk.ne')
    rcases h4 z hz hza with h5 | h5
    · exact (hne (hi ha' ha (Eq.trans hza.symm h5))).elim
    · rw [← hn a' ha', ← ncard_singleton z, ← h5, show w.map z = ψ a' from hza]
  choose! b hb using h2
  refine ⟨b, fun a ha => ContinuousAt.continuousWithinAt fun O hO => ?_, hb⟩
  have h3 := eventually_forall_mem hw hp (x := ψ a) (O := O) fun z hz hza => by
    rwa [show z = b a from (hb a ha).le ⟨hz, hza⟩]
  change ∀ᶠ a' in 𝓝 a, b a' ∈ O
  filter_upwards [(hψ.continuousAt (hU.mem_nhds ha)).eventually h3, hU.mem_nhds ha] with a' h4 ha'
  have h5 := (hb a' ha').ge (mem_singleton _)
  exact h4 _ h5.1 h5.2

omit [T2Space M] hp in
/-- A punctured disc in a punctured surface whose height tends to infinity is one about a
puncture. -/
theorem tendsto_nhds_puncture {b : ℂ → w.Domain} (hb : ContinuousOn b (ball 0 1 \ {0}))
    (hbi : MapsTo b (ball 0 1 \ {0}) w.interior)
    (hh : Tendsto (fun a => |(w.map (b a)).1|) (𝓝[≠] 0) atTop) {p : w.Domain}
    (hpp : p ∈ w.punctures) (hp' : MapClusterPt p (𝓝[≠] 0) b) :
    Tendsto b (𝓝[≠] 0) (𝓝 p) := fun O hO => by
  obtain ⟨U, hU, hUd⟩ := w.punctures.finite_toSet.t2_separation
  obtain ⟨O', hO', hOo, hpO⟩ := mem_nhds_iff.1 hO
  have hN : O' ∩ U p ∈ 𝓝 p := inter_mem (hOo.mem_nhds hpO) ((hU p).2.mem_nhds (hU p).1)
  obtain ⟨S, hS⟩ := exists_forall_of_eventually hw (A := fun z => z ∈ O' ∩ U p ∪
    ⋃ q ∈ (w.punctures : Set w.Domain) \ {p}, U q) fun q hq => by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      by_cases hqp : q = p
      · exact mem_of_superset (hqp ▸ hN) subset_union_left
      · exact mem_of_superset ((hU q).2.mem_nhds (hU q).1) ((subset_biUnion_of_mem (u := U)
          (show q ∈ (w.punctures : Set w.Domain) \ {p} from ⟨hq, hqp⟩)).trans subset_union_right)
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem (hh.eventually_gt_atTop S)
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 one_pos)))
  have h2 : ball (0 : ℂ) ε ∩ {0}ᶜ ∈ 𝓝[≠] 0 := inter_mem
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hε)) self_mem_nhdsWithin
  have h3 : ball (0 : ℂ) ε ∩ {0}ᶜ ⊆ ball 0 1 \ {0} := fun a ha => ⟨(h1 ha).2, ha.2⟩
  have h4 : b '' (ball 0 ε ∩ {0}ᶜ) ⊆ O' ∩ U p := by
    refine (((BorderedRiemannSurface.isPreconnected_ball_diff_singleton hε).image b
      (hb.mono h3))).subset_left_of_subset_union
        (v := ⋃ q ∈ (w.punctures : Set w.Domain) \ {p}, U q) (hOo.inter (hU p).2)
        (isOpen_biUnion fun q _ => (hU q).2) ?_ ?_ ?_
    · exact disjoint_iUnion₂_right.2 fun q hq =>
        (hUd hpp hq.1 (Ne.symm hq.2)).mono_left inter_subset_right
    · rintro _ ⟨a, ha, rfl⟩
      exact hS _ (hbi (h3 ha)) (h1 ha).1
    · obtain ⟨a, ha, ha'⟩ := ((hp'.frequently hN).and_eventually h2).exists
      exact ⟨b a, ⟨a, ha', rfl⟩, ha⟩
  exact mem_map.2 (mem_of_superset h2 fun a ha => hO' (h4 ⟨a, ha, rfl⟩).1)

end EmbeddedContact.Parametrisation

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → ℝ × Space →L[ℝ] ℝ × Space} {w : Parametrisation M}
  [T1Space w.Domain]

/-- **Holomorphic discs through one point** of a surface differ by a holomorphic map, if the second
one is immersed and open there. -/
theorem exists_transition (hX : IsInvariantStructure X)
    (h1 : ∀ z ∈ w.interior, ∀ᶠ z' in 𝓝[≠] z, w.interior ∩ w.map ⁻¹' {w.map z'} = {z'})
    {b b' : ℂ → w.Domain} {U U' : Set ℂ} {a a' : ℂ} (hU : IsOpen U) (hU' : IsOpen U') (ha : a ∈ U)
    (ha' : a' ∈ U') (hb : IsHolomorphicMap X U (w.map ∘ b))
    (hb' : IsHolomorphicMap X U' (w.map ∘ b')) (hc : ContinuousAt b a)
    (hm : map b' (𝓝 a') = 𝓝 (b' a')) (hab : b' a' = b a) (hi : b a ∈ w.interior)
    (hd : curveDeriv (planeMap ∅ (w.map ∘ b')) a' ≠ 0) :
    ∃ θ : ℂ → ℂ, AnalyticAt ℂ θ a ∧ θ a = a' ∧ ∀ᶠ z in 𝓝 a, b' (θ z) = b z := by
  rcases hb.exists_factor hX hU hb' hU' ha ha' (congrArg w.map hab.symm) hd with
    ⟨N, hN, N', hN', h2⟩ | ⟨θ, hθ, rfl, h2⟩
  · have h3 : b' '' N' ∈ 𝓝 (b a) := hab ▸ hm ▸ image_mem_map hN'
    obtain ⟨z, ⟨hz, z', hz', hzz⟩, hne⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      ((eventually_mem_set.2 hN).and (hc.eventually h3))).and
        (self_mem_nhdsWithin (s := {a}ᶜ))).exists
    exact (hne (h2 z hz z' hz' (congrArg w.map hzz.symm))).elim
  · refine ⟨θ, hθ, rfl, ?_⟩
    have h3 : ∀ᶠ y in 𝓝 (b a), y ∈ w.interior ∧
        (y = b a ∨ w.interior ∩ w.map ⁻¹' {w.map y} = {y}) := by
      filter_upwards [w.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hi,
        eventually_nhdsWithin_iff.1 (h1 _ hi)] with y hy hy'
      exact ⟨hy, or_iff_not_imp_left.2 hy'⟩
    have h4 : Tendsto (b' ∘ θ) (𝓝 a) (𝓝 (b a)) := by
      rw [← hab, ← hm]
      exact tendsto_map.comp hθ.continuousAt
    filter_upwards [h2, hc.eventually h3, h4.eventually h3] with z hz ⟨h5, h6⟩ ⟨h7, h8⟩
    have hz' : w.map (b z) = w.map (b' (θ z)) := hz
    rcases h6 with h6 | h6
    · rcases h8 with h8 | h8
      · exact h8.trans h6.symm
      · exact (h8.le ⟨h5, hz'⟩).symm
    · exact h6.le ⟨h7, hz'.symm⟩

/-- **Injective holomorphic discs** in an immersed surface are immersed and open. -/
theorem map_nhds_eq_of_injOn [IsManifold 𝓘(ℂ) ω w.Domain] (hX : IsInvariantStructure X)
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior)
    (hi : ∀ z ∈ w.interior, Injective (curveDeriv w z)) (hc : HasComplexPlanes X w)
    (h1 : ∀ z ∈ w.interior, ∀ᶠ z' in 𝓝[≠] z, w.interior ∩ w.map ⁻¹' {w.map z'} = {z'})
    {b : ℂ → w.Domain} {U : Set ℂ} (hU : IsOpen U) (hb : ContinuousOn b U) (hbi : InjOn b U)
    (hbU : MapsTo b U w.interior) (hbX : IsHolomorphicMap X U (w.map ∘ b)) {a : ℂ} (ha : a ∈ U) :
    map b (𝓝 a) = 𝓝 (b a) ∧ curveDeriv (planeMap ∅ (w.map ∘ b)) a ≠ 0 := by
  obtain ⟨b', h0, hm, -, -, -, hbX', hd⟩ := hc.exists_disc hX hw hi (hbU ha) univ_mem
  obtain ⟨θ, hθ, hθa, h2⟩ := exists_transition hX h1 hU isOpen_ball ha (mem_ball_self one_pos) hbX
    hbX' (hb.continuousAt (hU.mem_nhds ha)) (h0 ▸ hm) h0 (hbU ha) (hd 0 (mem_ball_self one_pos))
  obtain ⟨V, hV, hVo, haV⟩ := _root_.eventually_nhds_iff.1 ((hU.eventually_mem ha).and
    (hθ.eventually_analyticAt.and h2))
  have h3 : deriv θ a ≠ 0 := StableMappingClass.Moduli.deriv_ne_zero_of_injOn hVo
    (fun z hz => (hV _ hz).2.1.differentiableAt.differentiableWithinAt)
    (fun z hz z' hz' h => hbi (hV _ hz).1 (hV _ hz').1 (by
      rw [← (hV _ hz).2.2, ← (hV _ hz').2.2, h])) haV
  constructor
  · rw [← map_congr h2]
    change map (b' ∘ θ) _ = _
    rw [← map_map, hθ.hasStrictDerivAt.map_nhds_eq h3, hθa, hm]
  · refine fun h4 => hd 0 (mem_ball_self one_pos) (ContinuousLinearMap.ext fun v => ?_)
    have h5 := (hθ.differentiableAt.hasDerivAt.complexToReal_fderiv).hasMFDerivAt
    have h6 : (w.map ∘ b') ∘ θ =ᶠ[𝓝 a] w.map ∘ b := h2.mono fun z hz => congrArg w.map hz
    have h7 := (congrFun (pairDeriv_congr h6) (v / deriv θ a)).trans (DFunLike.congr_fun h4 _)
    rw [pairDeriv_comp (hθa ▸ hbX'.mdifferentiableAt isOpen_ball (mem_ball_self one_pos))
      h5.mdifferentiableAt, h5.mfderiv, hθa] at h7
    exact (congrArg (pairDeriv (w.map ∘ b') 0) (mul_div_cancel₀ v h3)).symm.trans h7

section Ends

open Ends Manifold3

variable [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {P N : Set M →₀ ℕ} {C U : Set M} {σ : ℤˣ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}

omit [T1Space w.Domain] [T2Space M] [CompactSpace M] in
/-- At an end the height tends to infinity. -/
theorem Parametrisation.IsEnd.tendsto_abs_atTop {p : w.Domain} {k : ℕ} (h : w.IsEnd α p σ C k) :
    Tendsto (fun z => |(w.map z).1|) (𝓝[≠] p) atTop := by
  refine tendsto_atTop.2 fun R => eventually_nhdsWithin_iff.2 ((h.eventually_height R).mono
    fun z hz hzp => (hz hzp).le.trans ((le_abs_self _).trans_eq ?_))
  rw [abs_mul]
  obtain h | h := Int.units_eq_one_or σ <;> simp [h]

omit [T1Space w.Domain] in
/-- **A disc about a puncture** of an immersed complex surface. -/
theorem exists_punctureDisc [CompactSpace w.Domain] [T2Space w.Domain] [IsManifold 𝓘(ℂ) ω w.Domain]
    (hα : IsContactForm o α) (hX : IsInvariantStructure X)
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior)
    (hi : ∀ z ∈ w.interior, Injective (curveDeriv w z)) (hc : HasComplexPlanes X w)
    (hm : IsWeightedCurve X univ (fun x => (w.interior ∩ w.map ⁻¹' {x}).ncard))
    (hf : ∀ x, (w.interior ∩ w.map ⁻¹' {x}).Finite)
    (h1 : ∀ z ∈ w.interior, ∀ᶠ z' in 𝓝[≠] z, w.interior ∩ w.map ⁻¹' {w.map z'} = {z'})
    (hPN : w.HasEnds α P N) (hU : ∀ C' ∈ (P + N).support, C' ≠ C → Disjoint (closure U) C')
    (hΦ : IsFibredChart α' X σ C K Φ) (hn : ∀ n, IsNondegenerateTube n K)
    (hΦU : ∀ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < 1 → (Φ p).2 ∈ U) {p : w.Domain} (hpp : p ∈ w.punctures)
    {k : ℕ} (he : w.IsEnd α p σ C k) :
    ∃ (b : ℂ → w.Domain) (d : ℕ), b 0 = p ∧ ContinuousOn b (ball 0 1) ∧ InjOn b (ball 0 1) ∧
      MapsTo b (ball 0 1 \ {0}) w.interior ∧ map b (𝓝 0) = 𝓝 p ∧
      IsHolomorphicMap X (ball 0 1 \ {0}) (w.map ∘ b) ∧
        (planeMap {0} (w.map ∘ b)).IsEnd α' (0 : ℂ) σ C d := by
  have hUo : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hp' (q : w.Domain) (hq : q ∈ w.punctures) :
      Tendsto (fun z => |(w.map z).1|) (𝓝[≠] q) atTop :=
    let ⟨_, _, _, he', _⟩ := hPN
    (he' q hq).tendsto_abs_atTop
  have hme (x : ℝ × M) : (w.interior ∩ w.map ⁻¹' {x}).ncard ≠ 0 ↔ x ∈ w.image :=
    Nat.pos_iff_ne_zero.symm.trans (ncard_pos (hf x))
  obtain ⟨l, ψ, m, d, hψ, hψi, hcov, -⟩ := hm.exists_ends hΦ (fun ε hε => by
    simpa only [hme] using hPN.eventually_norm_lt hα hw.continuousOn hΦ hΦU hU hε) hn
  have hψi' (j : Fin l) : InjOn (ψ j) (ball 0 1 \ {0}) := fun a ha a' ha' h =>
    congrArg Prod.snd (hψi (x₁ := (j, a)) (x₂ := (j, a')) ha ha' h)
  have := Nonempty.intro p
  choose b hb hbψ using fun j => Parametrisation.exists_lift hw.continuousOn hp' h1 hUo
    (hψ j).2.1.1.continuousOn (hψi' j) (hψ j).1 fun a ha => ((hψ j).2.2.2 a ha).1
  have hbm (j : Fin l) (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1 \ {0}) :
      b j a ∈ w.interior ∧ w.map (b j a) = ψ j a := (hbψ j a ha).ge rfl
  have hbi {i j : Fin l} {a a' : ℂ} (ha : a ∈ ball (0 : ℂ) 1 \ {0})
      (ha' : a' ∈ ball (0 : ℂ) 1 \ {0}) (h : b i a = b j a') : (i, a) = (j, a') :=
    hψi (x₁ := (i, a)) (x₂ := (j, a')) ha ha' (by
      change ψ i a = ψ j a'
      rw [← (hbm i a ha).2, h, (hbm j a' ha').2])
  have hbX (j : Fin l) : IsHolomorphicMap X (ball 0 1 \ {0}) (w.map ∘ b j) :=
    isHolomorphicMap_of_forall fun a ha => ⟨_, hUo.mem_nhds ha, _, (hψ j).2.1, fun a ha =>
      (hbm j a ha).2⟩
  have hbo (j : Fin l) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1 \ {0}) : map (b j) (𝓝 a) = 𝓝 (b j a) :=
    (map_nhds_eq_of_injOn hX hw hi hc h1 hUo (hb j)
      (fun a ha a' ha' h => congrArg Prod.snd (hbi ha ha' h)) (fun a ha => (hbm j a ha).1)
        (hbX j) ha).1
  have hG (j : Fin l) : IsOpen (b j '' (ball 0 1 \ {0})) := isOpen_iff_mem_nhds.2
    fun _ ⟨a, ha, h⟩ => h ▸ hbo j ha ▸ image_mem_map (hUo.mem_nhds ha)
  have hcb : closedBall (0 : ℂ) (1 / 2) \ {0} ⊆ ball 0 1 \ {0} :=
    sdiff_subset_sdiff_left (closedBall_subset_ball (by norm_num))
  -- the discs cover a punctured neighbourhood of the puncture
  have h2 : ∀ᶠ z in 𝓝[≠] p, ∃ j, ∃ a ∈ closedBall (0 : ℂ) (1 / 2) \ {0}, b j a = z := by
    obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hcov
    obtain ⟨T, hT, B, hB⟩ := hΦ.exists_abs_sub_le
    obtain ⟨h2, h3⟩ := hΦ.isOpen_and_subset one_pos le_rfl
    filter_upwards [(he.tendsToEnd hα).near (h2.mem_nhdsSet.2 h3),
      eventually_nhdsWithin_iff.2 (he.eventually_height (T * s₁ + B)),
      nhdsNE_le_cofinite p w.punctures.finite_toSet.compl_mem_cofinite] with z hz hz' hzi
    obtain ⟨q, hq, hqz⟩ := hz 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨s, hs⟩ := hΦ.exists_translate q (w.map z).1
    have hs' : Φ (s, q.2) = w.map z := hs.trans (Prod.ext rfl hqz)
    have h4 := (abs_le.1 (hB s q.2.1 q.2.2 hq)).2
    rw [Prod.mk.eta, hs'] at h4
    obtain ⟨j, a, ha, hja⟩ := hs₁ s (le_of_mul_le_mul_left (by linarith) hT) q.2.1 q.2.2 hq
      ((hme _).2 ⟨z, hzi, hs'.symm⟩)
    exact ⟨j, a, ha, ((hbψ j a (hcb ha)).le ⟨hzi, (hja.trans hs').symm⟩).symm⟩
  -- it is connected, so one disc covers it
  have := ChartedSpace.locallyConnectedSpace ℂ w.Domain
  obtain ⟨O, ⟨hO, hpO, hOc⟩, h3⟩ := (LocallyConnectedSpace.open_connected_basis p).mem_iff.1
    (eventually_nhdsWithin_iff.1 h2)
  have := Parametrisation.neBot_nhdsNE p
  obtain ⟨z₁, hz₁⟩ : (O \ {p}).Nonempty :=
    nonempty_of_mem (f := 𝓝[≠] p) (sdiff_mem_nhdsWithin_compl (hO.mem_nhds hpO) {p})
  obtain ⟨j, a₁, ha₁, rfl⟩ := h3 hz₁.1 hz₁.2
  have h4 : O \ {p} ⊆ b j '' (ball 0 1 \ {0}) := by
    refine (RiemannSurface.Trap.isPreconnected_sdiff_singleton hO hOc.isPreconnected
      p).subset_left_of_subset_union (v := ⋃ i ∈ {i | i ≠ j}, b i '' (ball 0 1 \ {0})) (hG j)
        (isOpen_biUnion fun i _ => hG i) ?_ ?_ ⟨_, hz₁, a₁, hcb ha₁, rfl⟩
    · refine disjoint_iUnion₂_right.2 fun i hij => disjoint_left.2 ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨a', ha', h⟩
      exact hij (congrArg Prod.fst (hbi ha' ha h))
    · intro z hz
      obtain ⟨i, a, ha, rfl⟩ := h3 hz.1 hz.2
      by_cases hij : i = j
      · exact Or.inl ⟨a, hcb ha, hij ▸ rfl⟩
      · exact Or.inr (mem_biUnion (show i ∈ {i | i ≠ j} from hij) ⟨a, hcb ha, rfl⟩)
  have h5 : 𝓝[≠] p ≤ map (b j) (𝓝[≠] 0) := le_map_iff.2 fun s hs => by
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1 hs
    have hK : IsCompact (b j '' (closedBall 0 (1 / 2) \ ball 0 r)) :=
      ((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn ((hb j).mono
        fun a ha => hcb ⟨ha.1, fun h => ha.2 (h ▸ mem_ball_self hr)⟩)
    have hpK : p ∉ b j '' (closedBall 0 (1 / 2) \ ball 0 r) := by
      rintro ⟨a, ha, rfl⟩
      exact (hbm j a (hcb ⟨ha.1, fun h => ha.2 (h ▸ mem_ball_self hr)⟩)).1 hpp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hpK),
      mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hpO), self_mem_nhdsWithin] with z hz hzO hzp
    obtain ⟨i, a, ha, rfl⟩ := h3 hzO hzp
    obtain ⟨a', ha', h6⟩ := h4 ⟨hzO, hzp⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hbi ha' (hcb ha) h6)
    exact ⟨a', hrs ⟨by_contra fun h => hz ⟨a', ⟨ha.1, h⟩, rfl⟩, ha.2⟩, rfl⟩
  have hU0 : ball (0 : ℂ) 1 \ {0} ∈ 𝓝[≠] 0 :=
    sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 one_pos) {0}
  have h6 : Tendsto (b j) (𝓝[≠] 0) (𝓝 p) :=
    Parametrisation.tendsto_nhds_puncture hw.continuousOn (hb j) (fun a ha => (hbm j a ha).1)
      ((hψ j).2.2.1.tendsto_abs_atTop.congr' (mem_of_superset hU0 fun a ha =>
        congrArg (fun x : ℝ × M => |x.1|) (hbm j a ha).2.symm)) hpp
          (NeBot.mono ‹_› (le_inf nhdsWithin_le_nhds h5))
  have h7 {a : ℂ} (ha : a ≠ 0) : update (b j) 0 p a = b j a := update_of_ne ha _ _
  have h8 : map (update (b j) 0 p) (𝓝 0) = 𝓝 p := by
    have h8 : map (update (b j) 0 p) (𝓝[≠] 0) = 𝓝[≠] p := by
      have h8 : update (b j) 0 p =ᶠ[𝓝[≠] 0] b j := eventually_mem_nhdsWithin.mono fun a ha => h7 ha
      rw [Filter.map_congr h8]
      refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨h6, mem_of_superset hU0 fun a ha h => ?_⟩) h5
      exact (hbm j a ha).1 (h ▸ hpp)
    rw [← nhdsNE_sup_pure, Filter.map_sup, h8, Filter.map_pure, update_self, nhdsNE_sup_pure]
  refine ⟨update (b j) 0 p, d j, update_self .., fun a ha => ContinuousAt.continuousWithinAt ?_,
    fun a ha a' ha' h => ?_, fun a ha => ?_, h8, ?_, ?_⟩
  · by_cases h0 : a = 0
    · rw [h0, ContinuousAt, update_self]
      exact h8.le
    · exact ((hb j).continuousAt (hUo.mem_nhds ⟨ha, h0⟩)).congr
        ((eventually_ne_nhds h0).mono fun a ha => (h7 ha).symm)
  · by_cases h0 : a = 0
    · by_cases h0' : a' = 0
      · exact h0.trans h0'.symm
      · rw [h0, update_self, h7 h0'] at h
        exact ((hbm j a' ⟨ha', h0'⟩).1 (h ▸ hpp)).elim
    · by_cases h0' : a' = 0
      · rw [h0', update_self, h7 h0] at h
        exact ((hbm j a ⟨ha, h0⟩).1 (h ▸ hpp)).elim
      · rw [h7 h0, h7 h0'] at h
        exact congrArg Prod.snd (hbi ⟨ha, h0⟩ ⟨ha', h0'⟩ h)
  · rw [h7 ha.2]
    exact (hbm j a ha).1
  · exact isHolomorphicMap_of_forall fun a ha => ⟨_, hUo.mem_nhds ha, _, hbX j, fun a ha =>
      congrArg w.map (h7 ha.2)⟩
  · exact (hψ j).2.2.1.congr ((Parametrisation.eventually_endPoint (u := planeMap {0} (ψ j))
      (p := (0 : ℂ)) σ (P := fun a => ψ j a = w.map (update (b j) 0 p a)) (mem_of_superset hU0
        fun a ha => (hbm j a ha).2.symm.trans (congrArg w.map (h7 ha.2).symm))).mono
          fun r hr t => hr t)

end Ends

end EmbeddedContact
