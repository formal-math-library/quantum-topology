/-
The part of the orientation double cover of a disoriented manifold that agrees with its regions.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.OrientationCover.Basic
import Canon.Topology.Knot.Khovanov.Disoriented.Manifold

/-!
# Disoriented manifolds and the orientation double cover

The points of the orientation double cover of a disoriented manifold whose orientation is that of
the region, together with all points over the seam, form a closed subset.  Near a point over the
seam it is one of the two sides of the seam.

## Main definitions

* `Khovanov.DisorientedManifold.cutSet`: the closed subset.

## Main results

* `Khovanov.DisorientedManifold.eventually_mem_cutSet_iff`: off the seam it is open too.
* `Khovanov.DisorientedManifold.exists_side`: near the seam it is one side.
-/

open Set Filter Topology Module Manifold Bundle Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.TwistedIBundle.Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- A continuous frame is positive for the points of the double cover close to a given one, or for
none of them. -/
theorem exists_eventually_frame_iff (ξ₀ : Cover I M) {U : Set M} (hU : U ∈ 𝓝 (proj ξ₀))
    {v : Fin (finrank ℝ E) → M → TangentBundle I M} (hv : ∀ i, ContinuousOn (v i) U)
    (hb : ∃ b : Basis (Fin (finrank ℝ E)) ℝ E,
      ∀ i, (v i (proj ξ₀)).proj = proj ξ₀ ∧ b i = (v i (proj ξ₀)).2) :
    ∃ s : Bool, ∀ᶠ ξ in 𝓝 ξ₀, ∀ b : Basis (Fin (finrank ℝ E)) ℝ E,
      (∀ i, (v i (proj ξ)).proj = proj ξ ∧ b i = (v i (proj ξ)).2) →
        (b.orientation = orient ξ ↔ s) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hb
  let x₀ := proj ξ₀
  let f : M → Fin (finrank ℝ E) → E := fun y i => (trivializationAt E (TangentSpace I) x₀ (v i y)).2
  have hread : ∀ (y : M) (p : TangentBundle I M), p.proj = y →
      (trivializationAt E (TangentSpace I) x₀ p).2 = tangentCoordChange I y x₀ y p.2 := by
    rintro y ⟨_, w⟩ rfl
    rfl
  have hf : ContinuousAt f x₀ := continuousAt_pi.2 fun i => by
    have h1 : ContinuousAt (v i) x₀ := (hv i).continuousAt hU
    have h2 : v i x₀ ∈ (trivializationAt E (TangentSpace I) x₀).source := by
      rw [Trivialization.mem_source, (hb₀ i).1]
      exact mem_baseSet_trivializationAt E (TangentSpace I) x₀
    exact continuousAt_snd.comp (((trivializationAt E (TangentSpace I)
      x₀).toOpenPartialHomeomorph.continuousAt h2).comp h1)
  have hone : b₀.det (f x₀) = 1 := by
    have : f x₀ = fun i => b₀ i := funext fun i => by
      refine (hread x₀ _ (hb₀ i).1).trans ?_
      rw [(hb₀ i).2]
      exact tangentCoordChange_self (mem_extChartAt_source x₀)
    rw [this]
    exact b₀.det_self
  have hdet : ∀ᶠ y in 𝓝 x₀, 0 < b₀.det (f y) :=
    ((continuous_basis_det b₀).continuousAt.comp hf).eventually
      (lt_mem_nhds (show 0 < b₀.det (f x₀) by rw [hone]; exact one_pos))
  refine ⟨decide (b₀.orientation = orient ξ₀), ?_⟩
  filter_upwards [sheet_mem_nhds ξ₀ hdet] with ξ ⟨hξd, A, hA, hAo⟩ b hbξ
  let A₀ : E ≃ₗ[ℝ] E := A
  have hA₀ : _root_.Orientation.map (Fin (finrank ℝ E)) A₀ (orient ξ) = orient ξ₀ := hAo
  have h1 : (b.map A₀).orientation = b₀.orientation := by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos]
    have : ⇑(b.map A₀) = f (proj ξ) := funext fun i => by
      rw [Basis.map_apply, (hbξ i).2]
      exact (hA _).trans (hread _ _ (hbξ i).1).symm
    rw [this]
    exact hξd
  rw [decide_eq_true_iff, ← h1, Basis.orientation_map, ← hA₀]
  exact ((_root_.Orientation.map (Fin (finrank ℝ E)) A₀).apply_eq_iff_eq).symm

end Manifold.TwistedIBundle.Cover

namespace Khovanov.DisorientedManifold

open TwistedIBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Two orientations are equal exactly when a basis is positive for both or for none. -/
theorem eq_iff_of_basis {k : ℕ} (b : Basis (Fin k) ℝ E) {v w : Orientation ℝ E (Fin k)} {p q : Prop}
    (hv : b.orientation = v ↔ p) (hw : b.orientation = w ↔ q) : v = w ↔ (p ↔ q) := by
  rw [← hv, ← hw]
  constructor
  · rintro rfl
    rfl
  · intro h
    rcases b.orientation_eq_or_eq_neg v with hv | hv <;>
      rcases b.orientation_eq_or_eq_neg w with hw | hw
    · exact hv.trans hw.symm
    · exact hv.trans (h.1 hv.symm)
    · exact (h.2 hw.symm).symm.trans hw.symm
    · exact hv.trans hw.symm

variable (d : DisorientedManifold I M)

/-- The points of the orientation double cover which lie over the seam, or carry the orientation of
the region in which they lie. -/
def cutSet : Set (Cover I M) :=
  {ξ | ∀ h : Cover.proj ξ ∉ d.seam, Cover.orient ξ = d.orient (Cover.proj ξ) h}

variable {d}

theorem mem_cutSet_of_mem_seam {ξ : Cover I M} (h : Cover.proj ξ ∈ d.seam) :
    ξ ∈ d.cutSet := fun h' => absurd h h'

/-- Off the seam the cut set is closed and open. -/
theorem eventually_mem_cutSet_iff {ξ₀ : Cover I M} (h : Cover.proj ξ₀ ∉ d.seam) :
    ∀ᶠ ξ in 𝓝 ξ₀, ξ ∈ d.cutSet ↔ ξ₀ ∈ d.cutSet := by
  obtain ⟨U, hU, hUs, v, hv, s, hs⟩ := d.exists_frame _ h
  obtain ⟨t, ht⟩ := Cover.exists_eventually_frame_iff ξ₀ hU hv
    ((hs _ (mem_of_mem_nhds hU)).imp fun _ h => h.1)
  have key : ∀ᶠ ξ in 𝓝 ξ₀, ξ ∈ d.cutSet ↔ (t = true ↔ s = true) := by
    filter_upwards [ht, Cover.continuous_proj.continuousAt.eventually hU] with ξ hξ hξU
    obtain ⟨b, hb, hbs⟩ := hs _ hξU
    refine Iff.trans ?_ (eq_iff_of_basis (E := E) b (hξ b hb) hbs)
    exact ⟨fun h => h _, fun h _ => h⟩
  exact key.mono fun ξ hξ => hξ.trans key.self_of_nhds.symm

/-- Over a neighbourhood of a seam point the cut set consists of the points over one side. -/
theorem exists_side {ξ₀ : Cover I M} (h : Cover.proj ξ₀ ∈ d.seam) :
    ∃ U ∈ 𝓝 (Cover.proj ξ₀), ∃ φ : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U ∧
      (∀ x ∈ U, φ x = 0 ↔ x ∈ d.seam) ∧ (∀ x ∈ U, ∀ hx : x ∈ d.seam,
        d.fringe x hx = {v | @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ, ℝ) φ x v)}) ∧
      ∃ t : Bool, ∀ᶠ ξ in 𝓝 ξ₀,
        ξ ∈ d.cutSet ↔ 0 ≤ if t then φ (Cover.proj ξ) else -φ (Cover.proj ξ) := by
  obtain ⟨U, hU, φ, hφ, hz, -, hfr, ⟨v, hv, s, hs⟩, -⟩ := d.exists_defining_function _ h
  obtain ⟨t, ht⟩ := Cover.exists_eventually_frame_iff ξ₀ hU hv
    ((hs _ (mem_of_mem_nhds hU)).imp fun _ h => h.1)
  refine ⟨U, hU, φ, hφ, hz, hfr, t == s, ?_⟩
  filter_upwards [ht, Cover.continuous_proj.continuousAt.eventually hU] with ξ hξ hξU
  by_cases hξs : Cover.proj ξ ∈ d.seam
  · refine iff_of_true (mem_cutSet_of_mem_seam hξs) ?_
    rw [(hz _ hξU).2 hξs]
    simp
  obtain ⟨b, hb, hbs⟩ := hs _ hξU
  have h1 : ξ ∈ d.cutSet ↔ (t = true ↔ (0 < φ (Cover.proj ξ) ↔ s = true)) :=
    Iff.trans ⟨fun h => h hξs, fun h _ => h⟩ (eq_iff_of_basis (E := E) b (hξ b hb) (hbs hξs))
  have h2 : φ (Cover.proj ξ) ≠ 0 := fun h => hξs ((hz _ hξU).1 h)
  rw [h1]
  rcases h2.lt_or_gt with h3 | h3 <;> cases t <;> cases s <;> simp [h3, h3.le, h3.not_gt, h3.not_ge]

end Khovanov.DisorientedManifold
