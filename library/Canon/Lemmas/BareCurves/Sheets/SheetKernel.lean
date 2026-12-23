/-
Green's functions tell the sheets of a window apart.
-/
import Canon.Lemmas.BareCurves.Sheets.MapKernel

/-!
# Green's functions and sheets

## Main results

* `BareCurves.Sheets.IsWindow.exists_gap`: Green's function is larger than `1` on the sheet of the
  pole, uniformly in the pole.
* `BareCurves.Sheets.exists_kernel_eq`: a function of Green's functions of bare maps that tells the
  sheets of one of them apart.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {A : S → ℝ} {Z : Set S}

/-- Green's function is larger than `1` on the sheet of the pole, uniformly, and `1` on the others,
for poles and points in a set with the same sheets at the levels `0` and `4`. -/
theorem IsWindow.exists_gap (hA : IsWindow A) (hZ : IsClosed Z) (hZA : ∀ p ∈ Z, A p < -1)
    (hs : ∀ y ∈ Z, ∀ z ∈ Z, z ∈ connectedComponentIn {p | A p < 4} y →
      z ∈ connectedComponentIn {p | A p < 0} y) :
    ∃ η > 0, ∀ y ∈ Z, ∀ z ∈ Z,
      (z ∈ connectedComponentIn {p | A p < 4} y → (green A z y)⁻¹ ≤ 1 - η) ∧
        (z ∉ connectedComponentIn {p | A p < 4} y → (green A z y)⁻¹ = 1) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have hN : IsOpen {p | A p < 4} := isOpen_lt hA.continuous continuous_const
  have hmem {y : S} (hy : y ∈ Z) : y ∈ {p | A p < 4} := (hZA y hy).trans (by norm_num)
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ x ∈ Z ×ˢ Z, x.2 ∈ connectedComponentIn {p | A p < 4} x.1 →
      (green A x.2 x.1)⁻¹ ≤ 1 - η := by
    refine (hZ.prod hZ).isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
    have h2 := hmem hx.1
    have h3 := hmem hx.2
    by_cases h : x.2 ∈ connectedComponentIn {p | A p < 4} x.1
    · have hV := isGreen_green hA (hZA _ hx.2)
      have h4 : (green A x.2 x.1)⁻¹ < 1 := by
        rcases eq_or_ne x.1 x.2 with h5 | h5
        · rw [h5, hV.self, inv_zero]
          exact one_pos
        · have h6 : x.1 ∈ {p | A p < 0} := (hZA _ hx.1).trans (by norm_num)
          exact inv_lt_one_of_one_lt₀ (hV.one_lt hA h5 (connectedComponentIn_eq
            (hs _ hx.1 _ hx.2 h) ▸ mem_connectedComponentIn h6))
      have h5 := (continuousOn_inv_green hA).continuousAt ((isOpen_univ.prod (isOpen_lt
        hA.continuous continuous_const)).mem_nhds ⟨mem_univ _, hZA _ hx.2⟩ :
          univ ×ˢ {q | A q < -1} ∈ 𝓝 x)
      have h6 : Tendsto (fun z : ℝ × S × S => (green A z.2.2 z.2.1)⁻¹ + z.1) (𝓝 (0, x))
          (𝓝 ((green A x.2 x.1)⁻¹ + 0)) :=
        (h5.tendsto.comp (continuous_snd.tendsto (0, x))).add (continuous_fst.tendsto (0, x))
      filter_upwards [h6.eventually_lt_const (by linarith : (green A x.2 x.1)⁻¹ + 0 < 1)]
        with z hz _
      linarith
    · have h4 : ∀ᶠ z : ℝ × S × S in 𝓝 (0, x), z.2 ∈ connectedComponentIn {p | A p < 4} x.1 ×ˢ
          connectedComponentIn {p | A p < 4} x.2 :=
        (continuous_snd.tendsto (0, x)).eventually ((hN.connectedComponentIn.prod
          hN.connectedComponentIn).mem_nhds
            ⟨mem_connectedComponentIn h2, mem_connectedComponentIn h3⟩)
      filter_upwards [h4] with z hz h5
      refine (h ?_).elim
      rw [← connectedComponentIn_eq hz.1] at h5
      rw [connectedComponentIn_eq h5, ← connectedComponentIn_eq hz.2]
      exact mem_connectedComponentIn h3
  obtain ⟨η, h1, hη⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨η, hη, fun y hy z hz => ⟨h1 (y, z) ⟨hy, hz⟩, fun h => ?_⟩⟩
  rw [(isGreen_green hA (hZA z hz)).eq_one hA ((hZA z hz).trans (by norm_num)), inv_one]
  refine fun h2 => h ?_
  have h3 : y ∈ connectedComponentIn {p | A p < 4} z :=
    connectedComponentIn_mono z (fun p (hp : A p < 1) => hp.trans (by norm_num)) h2
  rw [← connectedComponentIn_eq h3]
  exact mem_connectedComponentIn (hmem hz)

end

variable {X : Type} [TopologicalSpace X] {L : Set X} {a κ : X → ℝ}

/-- There is a function of Green's functions of bare maps that tells the sheets of one of them
apart. -/
theorem exists_kernel_eq {u : BareMap L} (hA : IsWindow (a ∘ u.toFun)) {Z : Set u.carrier}
    (hZ : IsClosed Z) (hZA : ∀ p ∈ Z, a (u.toFun p) < -1) (hκZ : ∀ p ∉ Z, κ (u.toFun p) = 0)
    (hs : ∀ y ∈ Z, ∀ z ∈ Z, z ∈ connectedComponentIn {p | a (u.toFun p) < 4} y →
      z ∈ connectedComponentIn {p | a (u.toFun p) < 0} y) :
    ∃ φ : ℝ → ℝ → ℝ, (UniformContinuous fun x : ℝ × ℝ => φ x.1 x.2) ∧ (∀ x y, |φ x y| ≤ 1) ∧
      ∀ y ∈ Z, ∀ z,
        (z ∈ connectedComponentIn {p | a (u.toFun p) < 4} y →
          kernel a κ φ u y z = κ (u.toFun z)) ∧
        (z ∉ connectedComponentIn {p | a (u.toFun p) < 4} y → kernel a κ φ u y z = 0) := by
  obtain ⟨η, hη, h⟩ := hA.exists_gap hZ hZA hs
  refine ⟨fun x _ => max 0 (min 1 ((1 - x) / η)), ?_, fun x _ => ?_, fun y hy z => ?_⟩
  · have h1 : UniformContinuous fun x : ℝ × ℝ => η⁻¹ * (1 - x.1) :=
      Real.uniformContinuous_const_mul.comp (uniformContinuous_const.sub uniformContinuous_fst)
    simp only [← div_eq_inv_mul] at h1
    exact ((LipschitzWith.id.const_min 1).const_max 0).uniformContinuous.comp h1
  · rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · simp only [kernel, hA, if_true]
    by_cases hz : z ∈ Z
    · obtain ⟨h1, h2⟩ := h y hy z hz
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩
      · rw [min_eq_left ((one_le_div hη).2 (by linarith [h1 h3])), max_eq_right zero_le_one,
          mul_one]
      · rw [h2 h3, sub_self, zero_div, min_eq_right zero_le_one, max_self, mul_zero]
    · simp [hκZ z hz]

end BareCurves.Sheets
