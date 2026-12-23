/-
Somewhere injective holomorphic curves with one image are reparametrisations of each other.
-/
import Canon.Lemmas.EmbeddedContact.Index.Basic
import Canon.Lemmas.EmbeddedContact.Local.CountableSets
import Canon.Lemmas.EmbeddedContact.Local.InjectivePoints

/-!
# Curves with one image

Two somewhere injective curves with one image correspond to each other off countably many points.
The correspondence extends to a homeomorphism of the closed surfaces, since at each point there are
only countably many possible limits, and it is holomorphic.

## Main results

* `EmbeddedContact.Parametrisation.IsTamedCurve.exists_isReparametrisation`: somewhere injective
  curves with one image are reparametrisations of each other.
-/

open Filter Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {u u' : Parametrisation M}

namespace Parametrisation

/-- A point over which the values of a curve converge is not a puncture, and the curve has the limit
as value. -/
theorem map_eq_of_mapClusterPt [T2Space M] [T1Space u.Domain] (hu : ContinuousOn u.map u.interior)
    (he : ∀ p ∈ u.punctures, ∃ σ C m, u.IsEnd α p σ C m) {Y : Type*} {F : Filter Y}
    {φ : Y → u.Domain} {q : ℝ × M} (hφ : ∀ᶠ x in F, φ x ∈ u.interior)
    (hq : Tendsto (fun x => u.map (φ x)) F (𝓝 q)) {w : u.Domain} (hw : MapClusterPt w F φ) :
    w ∈ u.interior ∧ u.map w = q := by
  have h1 : w ∈ u.interior := fun hwp => by
    obtain ⟨σ, C, m, he⟩ := he w hwp
    have h2 : ∀ᶠ x in F, |(u.map (φ x)).1| < |q.1| + 1 :=
      ((continuous_fst.tendsto q).comp hq).abs.eventually_lt tendsto_const_nhds (lt_add_one _)
    obtain ⟨x, hx, hx1, hx2⟩ := ((hw.frequently (he.eventually_height (|q.1| + 1))).and_eventually
      (hφ.and h2)).exists
    have h3 := hx fun h => hx1 (h ▸ hwp)
    have h4 : ((σ : ℤ) : ℝ) * (u.map (φ x)).1 ≤ |(u.map (φ x)).1| := by
      refine (le_abs_self _).trans_eq ?_
      rw [abs_mul]
      obtain h | h := Int.units_eq_one_or σ <;> simp [h]
    linarith
  refine ⟨h1, ?_⟩
  have h2 : MapClusterPt (u.map w) F (u.map ∘ φ) := hw.continuousAt_comp
    (hu.continuousAt (u.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds h1))
  exact eq_of_nhds_neBot (ClusterPt.mono h2 hq)

/-- A curve is continuous off the punctures. -/
theorem IsCurve.continuousAt (hu : u.IsCurve α J) {z : u.Domain} (hz : z ∈ u.interior) :
    ContinuousAt u.map z :=
  hu.2.2.2.2.1.continuousOn.continuousAt (hu.isOpen_interior.mem_nhds hz)

theorem IsCurve.map_eq_of_mapClusterPt [T2Space M] (hu : u.IsCurve α J) {Y : Type*} {F : Filter Y}
    {φ : Y → u.Domain} {q : ℝ × M} (hφ : ∀ᶠ x in F, φ x ∈ u.interior)
    (hq : Tendsto (fun x => u.map (φ x)) F (𝓝 q)) {w : u.Domain} (hw : MapClusterPt w F φ) :
    w ∈ u.interior ∧ u.map w = q :=
  have := hu.2.1
  Parametrisation.map_eq_of_mapClusterPt hu.2.2.2.2.1.continuousOn hu.2.2.2.2.2.2.1 hφ hq hw

/-- The points where a curve is immersed and takes the value only once. -/
def injectivePoints (u : Parametrisation M) : Set u.Domain :=
  {z ∈ u.interior | (∀ z' ∈ u.interior, u.map z' = u.map z → z' = z) ∧ curveDeriv u z ≠ 0}

namespace IsTamedCurve

section

variable (hu : u.IsTamedCurve α X)
include hu

/-- A curve is continuous off the punctures. -/
theorem continuousAt {z : u.Domain} (hz : z ∈ u.interior) : ContinuousAt u.map z :=
  hu.2.2.2.2.1.continuousOn.continuousAt (hu.isOpen_interior.mem_nhds hz)

/-- A point over which the height of a curve tends to infinity is a puncture. -/
theorem mem_punctures_of_mapClusterPt {Y : Type*} {F : Filter Y} {φ : Y → u.Domain}
    (hq : Tendsto (fun x => |(u.map (φ x)).1|) F atTop) {w : u.Domain} (hw : MapClusterPt w F φ) :
    w ∈ u.punctures := by
  by_contra h
  have h1 : ∀ᶠ z in 𝓝 w, |(u.map z).1| < |(u.map w).1| + 1 :=
    (hu.continuousAt h).fst.abs.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨x, hx, hx'⟩ := ((hw.frequently h1).and_eventually
    (hq.eventually_ge_atTop (|(u.map w).1| + 1))).exists
  exact (hx.trans_le hx').false

/-- Near a puncture the height tends to infinity. -/
theorem tendsto_abs_atTop {p : u.Domain} (hp : p ∈ u.punctures) :
    Tendsto (fun z => |(u.map z).1|) (𝓝[u.interior] p) atTop := by
  obtain ⟨σ, C, m, he⟩ := hu.2.2.2.2.2.2.1 p hp
  refine tendsto_atTop.2 fun R => ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (he.eventually_height R), self_mem_nhdsWithin]
    with z hz hzi
  refine (hz fun h => hzi (h ▸ hp)).le.trans ((le_abs_self _).trans_eq ?_)
  rw [abs_mul]
  obtain h | h := Int.units_eq_one_or σ <;> simp [h]

end

variable (hX : IsInvariantStructure X) (hu : u.IsTamedCurve α X) (hu' : u'.IsTamedCurve α X)
include hX hu hu'

/-- If two curves have one image, then the first one is the second one after a continuous map of the
closed surfaces. -/
theorem exists_continuous [T2Space M] (h : u.image = u'.image) :
    ∃ φ : u.Domain → u'.Domain, Continuous φ ∧ (∀ z ∈ u.punctures, φ z ∈ u'.punctures) ∧
      ∀ z ∈ u.interior, φ z ∈ u'.interior ∧ u'.map (φ z) = u.map z := by
  have hS := (hu.countable_compl hX (S := u.injectivePoints) rfl).2
  have hS' := (hu'.countable_compl hX (S := u'.injectivePoints) rfl).2
  have := hu'.1
  have := hu'.2.1
  have := hu'.2.2.1
  have hex : ∀ z : u.Domain, ∃ z' : u'.Domain, z ∈ u.interior → z' ∈ u'.interior ∧
      u'.map z' = u.map z := fun z => by
    by_cases hz : z ∈ u.interior
    · obtain ⟨z', hz', he⟩ := (h ▸ mem_image_of_mem u.map hz : u.map z ∈ u'.image)
      exact ⟨z', fun _ => ⟨hz', he⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hz⟩
  choose f hf using hex
  set T := {z ∈ u.injectivePoints | f z ∈ u'.injectivePoints}
  have hTi : T ⊆ u.interior := fun z hz => hz.1.1
  have hT : Tᶜ.Countable := by
    refine (hS.union (MapsTo.countable_of_injOn (f := f)
      (s := {z ∈ u.injectivePoints | f z ∉ u'.injectivePoints}) (fun z hz => hz.2) ?_ hS')).mono ?_
    · exact fun z hz z' hz' hzz => hz'.1.2.1 z hz.1.1 (by
        rw [← (hf z hz.1.1).2, hzz, (hf z' hz'.1.1).2])
    · exact fun z hz => or_iff_not_imp_left.2 fun h1 => ⟨not_not.1 h1, fun h2 =>
        hz ⟨not_not.1 h1, h2⟩⟩
  have hev (z : u.Domain) : ∀ᶠ x in 𝓝[T] z, f x ∈ u'.interior ∧ u'.map (f x) = u.map x :=
    mem_of_superset self_mem_nhdsWithin fun x hx => hf x (hTi hx)
  -- the possible limits of `f`
  have hint {z : u.Domain} (hz : z ∈ u.interior) {w : u'.Domain}
      (hw : MapClusterPt w (𝓝[T] z) f) : w ∈ u'.interior ∧ u'.map w = u.map z :=
    map_eq_of_mapClusterPt hu'.2.2.2.2.1.continuousOn hu'.2.2.2.2.2.2.1
      ((hev z).mono fun x hx => hx.1) (((hu.continuousAt hz).mono_left nhdsWithin_le_nhds).congr'
        ((hev z).mono fun x hx => hx.2.symm)) hw
  have hpun {z : u.Domain} (hz : z ∈ u.punctures) {w : u'.Domain}
      (hw : MapClusterPt w (𝓝[T] z) f) : w ∈ u'.punctures :=
    hu'.mem_punctures_of_mapClusterPt (((hu.tendsto_abs_atTop hz).mono_left
      (nhdsWithin_mono z hTi)).congr' ((hev z).mono fun x hx => by simp only [hx.2])) hw
  have hfT : ContinuousOn f T := fun z hz => le_nhds_of_unique_clusterPt fun w hw => by
    have h1 := hint (hTi hz) hw
    exact hz.2.2.1 w h1.1 (h1.2.trans (hf z (hTi hz)).2.symm)
  have hlim (z : u.Domain) : ∃ w, Tendsto f (𝓝[T] z) (𝓝 w) := by
    refine exists_tendsto_of_countable_mapClusterPt hfT (hT.dense_of_chartedSpace z)
      (fun N hN => hT.exists_isPreconnected_inter hN) ?_
    by_cases hz : z ∈ u.interior
    · by_cases h1 : ∃ w ∈ u'.injectivePoints, u'.map w = u.map z
      · obtain ⟨w, hw, h1⟩ := h1
        exact (countable_singleton w).mono fun w' hw' =>
          hw.2.1 w' (hint hz hw').1 ((hint hz hw').2.trans h1.symm)
      · exact hS'.mono fun w hw hwS => h1 ⟨w, hwS, (hint hz hw).2⟩
    · exact u'.punctures.countable_toSet.mono fun w hw => hpun (not_not.1 hz) hw
  have hcl (z : u.Domain) : MapClusterPt (extendFrom T f z) (𝓝[T] z) f :=
    have := mem_closure_iff_nhdsWithin_neBot.1 (hT.dense_of_chartedSpace z)
    (tendsto_extendFrom (hlim z)).mapClusterPt
  exact ⟨extendFrom T f, continuous_extendFrom hT.dense_of_chartedSpace hlim,
    fun z hz => hpun hz (hcl z), fun z hz => hint hz (hcl z)⟩

/-- Two curves which take the same values at corresponding points correspond holomorphically, where
the second one is immersed. -/
theorem mdifferentiableAt {φ : u.Domain → u'.Domain} (hφ : Continuous φ)
    (h : ∀ z ∈ u.interior, φ z ∈ u'.interior ∧ u'.map (φ z) = u.map z) {z : u.Domain}
    (hz : z ∈ u.interior) (hφz : φ z ∈ u'.injectivePoints) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z := by
  have hi := hu.isOpen_interior.eventually_mem hz
  rcases hu.exists_factor hX hu' hz hφz.1 (h z hz).2.symm hφz.2.2 with
    ⟨N, hN, N', hN', h1⟩ | ⟨ψ, hψ, hψz, h1⟩
  · have h2 : ∀ᶠ y in 𝓝[≠] z, False := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hN, mem_nhdsWithin_of_mem_nhds
        (hφ.continuousAt hN'), mem_nhdsWithin_of_mem_nhds hi, self_mem_nhdsWithin]
        with y h2 h3 h4 h5
      exact h5 (h1 y h2 _ h3 (h y h4).2.symm)
    have := neBot_nhdsNE z
    exact h2.exists.choose_spec.elim
  · obtain ⟨W, hW, hinj⟩ := hu'.exists_injOn hX hφz.1 hφz.2.2
    refine (hψ.mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hφ.continuousAt hW, hψ.continuousAt (hψz.symm ▸ hW), hi, h1] with y h2 h3 h4 h5
    exact hinj h2 h3 ((h y h4).2.trans h5)

/-- A homeomorphism between the closed surfaces of two curves which take the same values at
corresponding points is holomorphic. -/
theorem contMDiff [T2Space M] (φ : u.Domain ≃ₜ u'.Domain)
    (h : ∀ z ∈ u.interior, φ z ∈ u'.interior ∧ u'.map (φ z) = u.map z) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ := by
  have := hu.2.2.2.1
  have := hu'.2.2.2.1
  have hS := (hu'.countable_compl hX (S := u'.injectivePoints) rfl).2
  refine φ.continuous.contMDiff_of_mdifferentiableAt (T := u.interior ∩ φ ⁻¹' u'.injectivePoints)
    ?_ fun z hz => hu.mdifferentiableAt hX hu' φ.continuous h hz.1 hz.2
  rw [compl_inter, interior, compl_compl, ← preimage_compl]
  exact u.punctures.countable_toSet.union (hS.preimage_of_injOn φ.injective.injOn)

/-- **Two somewhere injective curves with the same image** are reparametrisations of each other. -/
theorem exists_isReparametrisation [T2Space M] (h : u.image = u'.image) :
    ∃ φ, IsReparametrisation u u' φ := by
  have key {u u' : Parametrisation M} (hu : u.IsTamedCurve α X) {φ : u.Domain → u'.Domain}
      {ψ : u'.Domain → u.Domain} (hφ : Continuous φ) (hψ : Continuous ψ)
      (h1 : ∀ z ∈ u.interior, φ z ∈ u'.interior ∧ u'.map (φ z) = u.map z)
      (h2 : ∀ z ∈ u'.interior, ψ z ∈ u.interior ∧ u.map (ψ z) = u'.map z) (z : u.Domain) :
      ψ (φ z) = z := by
    have := hu.2.1
    refine congrFun ((hψ.comp hφ).ext_on
      (hu.countable_compl hX (S := u.injectivePoints) rfl).2.dense_of_chartedSpace continuous_id
      fun y hy => ?_) z
    have h3 := h1 y hy.1
    exact hy.2.1 _ (h2 _ h3.1).1 ((h2 _ h3.1).2.trans h3.2)
  obtain ⟨φ, hφ, hφp, hφi⟩ := hu.exists_continuous hX hu' h
  obtain ⟨ψ, hψ, -, hψi⟩ := hu'.exists_continuous hX hu h.symm
  let e : u.Domain ≃ₜ u'.Domain :=
    ⟨⟨φ, ψ, key hu hφ hψ hφi hψi, key hu' hψ hφ hψi hφi⟩, hφ, hψ⟩
  exact ⟨e, hu.contMDiff hX hu' e hφi, hu'.contMDiff hX hu e.symm hψi,
    fun z => ⟨fun hz => by_contra fun h0 => (hφi z h0).1 hz, hφp z⟩, fun z hz => (hφi z hz).2⟩

end IsTamedCurve

end Parametrisation

/-- Two somewhere injective curves in the symplectisation with the same image are reparametrisations
of each other. -/
theorem exists_isReparametrisation [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {u u' : Parametrisation M} (hu : u.IsCurve α J)
    (hu' : u'.IsCurve α J) (h : u.image = u'.image) : ∃ φ, IsReparametrisation u u' φ :=
  (hu.isTamedCurve hα hJ).exists_isReparametrisation
    (isTamedStructure_complexStructure hα hJ).toIsInvariantStructure (hu'.isTamedCurve hα hJ) h

end EmbeddedContact
