/-
Orientable disoriented surfaces have signed regions.
-/
import Canon.ClarkMorrisonWalker.Surface.Witnesses.TypeUnique
import Canon.Models.TangentOrientationChart

/-!
# Orientations and regions

On an oriented surface a disorientation agrees with the orientation on some regions and not on the
others, and it does so on exactly one side of each seam.

## Main result

* `ClarkMorrisonWalker.SmoothSurface.HasType.exists_sign`.
-/

open Set Topology Module Manifold Filter Sum FurtherTheory.Disorientation
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A continuous frame is positive, or negative, for an orientation at all points close to a given
one. -/
theorem exists_eventually_frame_iff (o : Manifold.Orientation I M) {x₀ : M} {U : Set M}
    (hU : U ∈ 𝓝 x₀) {v : Fin (finrank ℝ E) → M → TangentBundle I M}
    (hv : ∀ i, ContinuousOn (v i) U)
    (hb : ∀ x ∈ U, ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      ∀ i, (v i x).proj = x ∧ b i = (v i x).2) :
    ∃ s : Bool, ∀ᶠ x in 𝓝 x₀, ∀ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      (∀ i, (v i x).proj = x ∧ b i = (v i x).2) → (b.orientation = o.toFun x ↔ s) := by
  let c := finBasis ℝ E
  obtain ⟨ε, hε, h⟩ := TangentOrientation.eventually_orientation_eq_iff
    (TangentOrientation.ofChartOrientation o) x₀ c
  have hS : (chartAt H x₀).source ∈ 𝓝 x₀ :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  let D : M → ℝ := fun y => c.det fun i => (trivializationAt E (TangentSpace I) x₀ (v i y)).2
  have hD : ContinuousAt D x₀ := by
    refine (TangentManifoldOrientation.continuous_basis_det (E := E) c).continuousAt.comp
      (continuousAt_pi.2 fun i => ContinuousOn.continuousAt ?_ (inter_mem hU hS))
    refine continuous_snd.comp_continuousOn
      ((trivializationAt E (TangentSpace I) x₀).continuousOn.comp
        ((hv i).mono inter_subset_left) ?_)
    intro y hy
    obtain ⟨b, hb⟩ := hb y hy.1
    rw [Bundle.Trivialization.mem_source, (hb i).1]
    simpa using hy.2
  -- the determinant of the frame in the chart
  have hdet : ∀ y ∈ (chartAt H x₀).source, ∀ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I y),
      (∀ i, (v i y).proj = y ∧ b i = (v i y).2) →
        c.det (fun i => mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y (b i)) = D y := fun y hy b hb => by
    refine congrArg c.det (funext fun i => ?_)
    rw [TangentManifoldOrientation.trivializationAt_snd (v i y) (hb i).1 hy, (hb i).2]
  have h0 : D x₀ ≠ 0 := by
    obtain ⟨b, hb⟩ := hb x₀ (mem_of_mem_nhds hU)
    rw [← hdet x₀ (mem_of_mem_nhds hS) b hb]
    exact (h.self_of_nhds b).1
  have hsign : ∀ᶠ y in 𝓝 x₀, (0 < ε * D y ↔ 0 < ε * D x₀) := by
    have hc : ContinuousAt (fun y => ε * D y) x₀ := continuousAt_const.mul hD
    rcases (mul_ne_zero hε h0).lt_or_gt with h | h
    · filter_upwards [hc.eventually_lt continuousAt_const h] with y hy
      exact iff_of_false hy.not_gt h.not_gt
    · filter_upwards [continuousAt_const.eventually_lt hc h] with y hy
      exact iff_of_true hy h
  refine ⟨decide (0 < ε * D x₀), ?_⟩
  filter_upwards [h, hS, hsign] with y hy hyS hys b hb
  rw [decide_eq_true_iff, ← hys, ← hdet y hyS b hb]
  exact (hy b).2

omit [FiniteDimensional ℝ E] in
/-- Two orientations are equal exactly when a basis is positive for both or for none. -/
theorem orientation_eq_iff {k : ℕ} (b : Basis (Fin k) ℝ E) {v w : Orientation ℝ E (Fin k)}
    {s t : Bool} (hv : b.orientation = v ↔ s) (hw : b.orientation = w ↔ t) : v = w ↔ s = t := by
  constructor
  · rintro rfl
    exact Bool.eq_iff_iff.2 (hv.symm.trans hw)
  · rintro rfl
    rcases b.orientation_eq_or_eq_neg v with h | h <;>
      rcases b.orientation_eq_or_eq_neg w with h' | h'
    · rw [h, h']
    · exact absurd ((hw.2 (hv.1 h.symm)).trans h') (Module.Ray.ne_neg_self _)
    · exact absurd ((hv.2 (hw.1 h'.symm)).trans h) (Module.Ray.ne_neg_self _)
    · rw [h, h']

variable {d : Khovanov.DisorientedManifold I M}

/-- Off the seam, the disorientation agrees with a given orientation close to a point or nowhere
close to it. -/
theorem isLocallyConstant_agrees (o : Manifold.Orientation I M) :
    IsLocallyConstant fun x : (d.seamᶜ : Set M) => d.orient x x.2 = o.toFun x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨x, hx⟩
  obtain ⟨U, hU, hUs, v, hv, s, hs⟩ := d.exists_frame x hx
  obtain ⟨s', hs'⟩ := exists_eventually_frame_iff o hU hv fun y hy => (hs y hy).imp fun _ h => h.1
  have key : ∀ᶠ y in 𝓝 x, ∀ hy : y ∉ d.seam, d.orient y hy = o.toFun y ↔ s = s' := by
    filter_upwards [hU, hs'] with y hyU hys hy
    obtain ⟨b, hb, hbs⟩ := hs y hyU
    exact orientation_eq_iff (E := E) b hbs (hys b hb)
  have h := key.self_of_nhds hx
  exact (continuous_subtype_val.continuousAt.eventually key).mono fun y hy =>
    propext ((hy y.2).trans h.symm)

/-- On opposite sides of a seam an orientation of the surface and the disorientation compare
differently. -/
theorem exists_eventually_agrees (o : Manifold.Orientation I M) {x : M} (hx : x ∈ d.seam) :
    ∃ ψ : M → ℝ, ψ x = 0 ∧ MDifferentiableAt I 𝓘(ℝ, ℝ) ψ x ∧
      d.fringe x hx = {v | @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ, ℝ) ψ x v)} ∧ ∃ s : Bool,
        ∀ᶠ y in 𝓝 x, ∀ hy : y ∉ d.seam, d.orient y hy = o.toFun y ↔ decide (0 < ψ y) = s := by
  obtain ⟨U, hU, ψ, hψ, hz, -, hfr, ⟨v, hv, s, hs⟩, -⟩ := d.exists_defining_function x hx
  have hxU := mem_of_mem_nhds hU
  obtain ⟨s', hs'⟩ := exists_eventually_frame_iff o hU hv fun y hy => (hs y hy).imp fun _ h => h.1
  refine ⟨ψ, (hz x hxU).2 hx, (hψ.contMDiffAt hU).mdifferentiableAt (by simp), hfr x hxU hx,
    s == s', ?_⟩
  filter_upwards [hU, hs'] with y hyU hys hy
  obtain ⟨b, hb, hbs⟩ := hs y hyU
  refine (orientation_eq_iff (E := E) b (s := decide (0 < ψ y) == s) ((hbs hy).trans ?_)
    (hys b hb)).trans ?_
  · cases s <;> simp
  · generalize decide (0 < ψ y) = a
    cases a <;> cases s <;> cases s' <;> simp

/-- **The regions of an orientable surface have signs**, which are different on the two sides of
every seam: the disorientation of a region agrees with an orientation of the surface or not. -/
theorem HasType.exists_sign (hM : ∀ x : M, I.IsInteriorPoint x)
    {Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty}
    (h : HasType d Y) (ho : Manifold.IsOrientableB I M) :
    ∃ sign : Y.Region → Bool, ∀ z, sign (Y.regionOf (inr (inr (z, false)))) =
      !sign (Y.regionOf (inr (inr (z, true)))) := by
  classical
  obtain ⟨o⟩ := ho
  obtain ⟨s, r, hside, -⟩ := h
  let f : (d.seamᶜ : Set M) → Bool := fun x => decide (d.orient x x.2 = o.toFun x)
  have hf : IsLocallyConstant f :=
    (isLocallyConstant_agrees (d := d) o).comp fun p : Prop => decide p
  refine ⟨fun R => hf.continuous.connectedComponentsLift (r.symm R), fun z => ?_⟩
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (s.symm z)
  obtain rfl : s (.mk x) = z := s.eq_symm_apply.1 hx
  obtain ⟨φ, h0, hd, hfr, hr⟩ := hside x
  obtain ⟨ψ, h0', hd', hfr', t, ht⟩ := exists_eventually_agrees o x.2
  have key : ∀ b, hf.continuous.connectedComponentsLift
      (r.symm (Y.regionOf (inr (inr (s (.mk x), b))))) = (b == t) := fun b => by
    obtain ⟨y, ⟨h1, h2⟩, hy, hb⟩ := exists_notMem_seam (φ := fun i => bif i then φ else ψ)
      (hM x) x.2 (Bool.forall_bool.2 ⟨h0', h0⟩) (Bool.forall_bool.2 ⟨hd', hd⟩)
      (Bool.forall_bool.2 ⟨hfr', hfr⟩) b (hr.and ht)
    have hb1 : decide (0 < φ y) = b := hb true
    have hb2 : decide (0 < ψ y) = b := hb false
    have h3 := h1 hy
    have h4 := h2 hy
    rw [hb1] at h3
    rw [hb2] at h4
    rw [← h3, Equiv.symm_apply_apply]
    refine (hf.continuous.connectedComponentsLift_apply_coe _).trans ?_
    rw [Bool.beq_eq_decide_eq]
    exact decide_eq_decide.2 h4
  refine (key false).trans ((congrArg not (key true)).trans ?_).symm
  cases t <;> rfl

end ClarkMorrisonWalker.SmoothSurface
