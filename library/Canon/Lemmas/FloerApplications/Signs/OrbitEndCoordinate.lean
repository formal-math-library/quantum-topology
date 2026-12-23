/-
The coordinate of the orbit space given by an open set of discs with one disc of each orbit on a
level of a reading.
-/
import Canon.Lemmas.FloerApplications.Signs.OrbitArc

/-!
# The coordinate of an open slice

Let on an open set of discs two readings be positive wherever the first has a given value, let
each orbit meet that level in the set at most once, and let the second value there determine the
disc.  Then the orbits of these discs form the domain of a positive coordinate, the second value.

## Main results

* `FarFloer.Signs.IsPositiveReading.speed_ne_zero`: the first speed of a positive pair.
* `FarFloer.Signs.exists_isPositiveCoordinate_of_slice`: the coordinate.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer SingularInstanton

noncomputable section

namespace FarFloer.Signs

open FloerAnalysis (translate stripForm UnparametrizedModuliSpace)

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {x y : ↥(Tα ∩ Tβ)} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {φ : WhitneyClass Tα Tβ (x : X) y}

/-- The first speed of a positive pair is not zero. -/
theorem IsPositiveReading.speed_ne_zero {u : C(closedBall (0 : ℂ) 1, X)} {a b : PointReading d X}
    (h : IsPositiveReading o J φ u a b) : a.speed u ≠ 0 := by
  obtain ⟨r, -, -, -, -, hpos⟩ := h.exists_rep
  exact fun h0 => by simp [h0] at hpos

/-- **The coordinate of an open slice.** -/
theorem exists_isPositiveCoordinate_of_slice
    {N : Set (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ)} (hN : IsOpen N)
    {a b : PointReading d X} {α : ℝ}
    (hpos : ∀ v ∈ N, a.value v.1 = α → IsPositiveReading o J φ v.1 a b)
    (hrep : ∀ v ∈ N, ∀ w ∈ N, a.value v.1 = α → a.value w.1 = α →
      UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ v =
        UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ w → v = w)
    (hinj : ∀ v ∈ N, ∀ w ∈ N, a.value v.1 = α → a.value w.1 = α → b.value v.1 = b.value w.1 →
      v = w) :
    ∃ c, IsPositiveCoordinate o J φ c ∧ ∀ v ∈ N, a.value v.1 = α →
      UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ v ∈ c.1 ∧
        c.2 (UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ v) =
          b.value v.1 := by
  classical
  set q := UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ
  let L : Set (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) := {v ∈ N | a.value v.1 = α}
  let f := fun m => if h : ∃ v ∈ L, q v = m then b.value h.choose.1 else 0
  have hf : ∀ v ∈ L, f (q v) = b.value v.1 := fun v hv => by
    have h : ∃ w ∈ L, q w = q v := ⟨v, hv, rfl⟩
    obtain ⟨hw, he⟩ := h.choose_spec
    simp only [f]
    rw [dif_pos h, hrep _ hw.1 _ hv.1 hw.2 hv.2 he]
  -- the orbits of a small piece of the slice are a neighbourhood
  have key : ∀ v ∈ L, ∀ U ∈ 𝓝 v, q '' (L ∩ U) ∈ 𝓝 (q v) := fun v hv U hU => by
    have h := hpos v hv.1 hv.2
    obtain ⟨μ, hμ, hmoved⟩ :=
      eventually_translate (u := v) ((hN.eventually_mem hv.1).and (show ∀ᶠ w in 𝓝 v, w ∈ U from hU))
    refine mem_of_superset (FloerAnalysis.GLUB.isOpenQuotientMap_mk.isOpenMap.image_mem_nhds
      ((IsOrbitSetting.eventually_exists_translate_value_eq (u := v) h.point_fst h.mem_fst
        h.speed_ne_zero hμ).and hmoved)) ?_
    rintro _ ⟨w, ⟨⟨τ, hτ, hτa⟩, hw⟩, rfl⟩
    obtain ⟨hwN, hwU⟩ := hw τ hτ.le
    exact ⟨_, ⟨⟨hwN, hτa.trans hv.2⟩, hwU⟩, ((FloerAnalysis.GLUB.mk_eq_mk_iff w _).2
      (FloerAnalysis.GLUB.isTranslate_translate τ w.1)).symm⟩
  refine ⟨(q '' L, f), ⟨isOpen_iff_mem_nhds.2 ?_, ?_, ?_, ?_⟩,
    fun v hv hva => ⟨mem_image_of_mem q ⟨hv, hva⟩, hf v ⟨hv, hva⟩⟩⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_of_superset (key v hv _ univ_mem) (image_mono inter_subset_left)
  · rintro _ ⟨v, hv, rfl⟩
    refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun ε hε => ?_)
    have h := hpos v hv.1 hv.2
    refine mem_of_superset (key v hv _ ((IsOrbitSetting.continuousAt_value (u := v)
      ⟨Ioo_subset_Icc_self h.point_snd.1, mem_univ _⟩ h.mem_snd).eventually
        (ball_mem_nhds _ hε))) ?_
    rintro _ ⟨w, ⟨hw, hwb⟩, rfl⟩
    show dist (f (q w)) (f (q v)) < ε
    rw [hf w hw, hf v hv]
    exact hwb
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ he
    simp only [hf v hv, hf w hw] at he
    exact congrArg q (hinj v hv.1 w hw.1 hv.2 hw.2 he)
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨v, a, b, rfl, hpos v hv.1 hv.2, ?_⟩
    filter_upwards [hN.eventually_mem hv.1] with w hw hwa
    exact hf w ⟨hw, hwa.trans hv.2⟩

end FarFloer.Signs

end
