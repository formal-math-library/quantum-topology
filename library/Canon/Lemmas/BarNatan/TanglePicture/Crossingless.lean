/-
Crossingless tangle diagrams and their smoothings.
-/
import Canon.Lemmas.BarNatan.DiskCob3.JoinedEnds
import Canon.Lemmas.BarNatan.LoopIso
import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.BarNatan.RegionRadial
import Canon.Lemmas.BarNatan.TanglePicture.IsotopyClasses

/-!
# Crossingless tangle diagrams

A tangle diagram without crossings consists of arcs that join the ends in pairs and of closed
curves.  A smoothing `BarNatan.Smoothing` records which ends are joined, and it has as many loops
as there are closed curves.

## Main definitions

* `BarNatan.TanglePicture.components`, `BarNatan.TanglePicture.loops`: the components of a tangle
  diagram, and the closed curves among them.
* `BarNatan.TanglePicture.HasSmoothing`: a tangle diagram has no crossings, and a given smoothing
  records its strands.

## Main results

* `BarNatan.TanglePicture.HasSmoothing.of_isotopic`: isotopic diagrams have the same smoothings.
* `BarNatan.TangleDiagram.Drawing.hasSmoothing_picture_iff`: the smoothings of a drawn record.
-/

open Set Metric Topology
open scoped Real

noncomputable section

namespace BarNatan

variable {k : ℕ}

namespace TanglePicture

/-- The connected components of a tangle diagram.  If there are no crossings, these are the
strands. -/
def components (D : TanglePicture k) : Set (Set ℂ) := connectedComponentIn D.curve '' D.curve

/-- The closed curves of a tangle diagram that do not cross any strand. -/
def loops (D : TanglePicture k) : Set (Set ℂ) := {K ∈ D.components | Jordan.IsJordanCurve K}

/-- The tangle diagram `D` has no crossings and has the combinatorial type `O`: the ends, numbered
counterclockwise from the base point, are joined by the strands of `D` as in `O`, and the closed
curves of `D` correspond to the loops of `O`. -/
structure HasSmoothing (D : TanglePicture k) (O : Smoothing k) : Prop where
  crossings_eq : D.crossings = ∅
  exists_ends : ∃ θ : Fin k → ℝ, StrictMono θ ∧ (∀ q, θ q ∈ Ioo 0 (2 * π)) ∧ ∀ q,
    (Circle.exp (θ (O.pair q)) : ℂ) ∈ connectedComponentIn D.curve (Circle.exp (θ q))
  nonempty_loops : Nonempty (O.Loop ≃ D.loops)

variable {D D' : TanglePicture k} {O O' : Smoothing k}

/-- Isotopic tangle diagrams have the same smoothings. -/
theorem HasSmoothing.of_isotopic (hO : D.HasSmoothing O) (h : D.Isotopic D') :
    D'.HasSmoothing O := by
  obtain ⟨ψ, hψ, hd, h1, hc, hx, -⟩ := h
  obtain ⟨θ, hθ, hθm, hθc⟩ := hO.exists_ends
  obtain ⟨e⟩ := hO.nonempty_loops
  obtain ⟨g, hg0, hg1, hg⟩ := exists_orderIso_of_isotopicB hψ hd h1
  have hg1 : g (2 * π) = 2 * π := by simpa [hg0] using hg1 0
  have hcomp : ∀ x ∈ D.curve, ψ '' connectedComponentIn D.curve x =
      connectedComponentIn D'.curve (ψ x) := fun x hx => hc ▸ ψ.image_connectedComponentIn hx
  refine ⟨by rw [← hx, hO.crossings_eq, image_empty], ⟨g ∘ θ, g.strictMono.comp hθ,
    fun q => ⟨?_, ?_⟩, fun q => ?_⟩, ?_⟩
  · rw [← hg0]
    exact g.strictMono (hθm q).1
  · rw [← hg1]
    exact g.strictMono (hθm q).2
  · have h2 := hθc q
    have h3 : (Circle.exp (θ q) : ℂ) ∈ D.curve := connectedComponentIn_nonempty_iff.1 ⟨_, h2⟩
    simp only [Function.comp_apply]
    rw [← hg, ← hg, ← hcomp _ h3]
    exact mem_image_of_mem ψ h2
  · have h2 : D'.loops = (ψ '' ·) '' D.loops := by
      ext K
      constructor
      · rintro ⟨⟨_, hz', rfl⟩, hK⟩
        obtain ⟨z, hz, rfl⟩ := hc.ge hz'
        rw [← hcomp z hz] at hK ⊢
        refine ⟨_, ⟨⟨z, hz, rfl⟩, ?_⟩, rfl⟩
        simpa [← image_comp] using hK.image ψ.symm
      · rintro ⟨_, ⟨⟨z, hz, rfl⟩, hK⟩, rfl⟩
        exact ⟨⟨ψ z, hc.le ⟨z, hz, rfl⟩, (hcomp z hz).symm⟩, hK.image ψ⟩
    rw [h2]
    exact ⟨e.trans (Equiv.Set.image _ _ ψ.injective.image_injective)⟩

end TanglePicture

namespace TangleDiagram.Drawing

variable {T : TangleDiagram k} (P : T.Drawing) {O : Smoothing k}

/-- The ends of a drawn record are the standard points of the circle. -/
theorem mark_inl (q : Fin k) : P.mark (.inl q) = Circle.exp (markAngle k q) := by
  have h : P.angle (.inl q) = markAngle k q := P.isCollared.angle_eq none q
  simp [ArcPicture.mark, ArcDiagram.circle, h, HoledDisc.point, P.isCollared.start_none]

/-- Without crossings the strands are the arcs. -/
theorem curve_eq [IsEmpty T.Crossing] : P.curve = ⋃₀ P.arcs := by simp [curve]

/-- Arcs are closed and connected. -/
theorem isClosed_of_mem_arcs {A : Set ℂ} (hA : A ∈ P.arcs) : IsClosed A ∧ IsConnected A := by
  rcases P.closed_or_ends A hA with h | ⟨x, y, h, -⟩
  exacts [⟨h.1.isCompact.isClosed, h.1.nonempty, h.1.isPreconnected⟩,
    ⟨h.isCompact.isClosed, ⟨_, h.left_mem⟩, h.isPreconnected⟩]

/-- Without crossings the components are the arcs. -/
theorem components_picture [IsEmpty T.Crossing] : P.picture.components = P.arcs := by
  change connectedComponentIn P.curve '' P.curve = P.arcs
  rw [P.curve_eq]
  exact image_connectedComponentIn_sUnion P.finite_arcs (fun A hA => P.isClosed_of_mem_arcs hA)
    P.disjoint_arcs

/-- The closed curves of a drawn record. -/
theorem loops_picture [IsEmpty T.Crossing] :
    P.picture.loops = {A ∈ P.arcs | Jordan.IsJordanCurve A} := by
  rw [TanglePicture.loops, components_picture]

/-- The ends of a drawn tangle diagram are numbered in one way only. -/
theorem eq_markAngle {θ : Fin k → ℝ} (hθ : StrictMono θ) (hθm : ∀ q, θ q ∈ Ioo 0 (2 * π))
    (hθc : ∀ q, (Circle.exp (θ q) : ℂ) ∈ P.curve) (q : Fin k) : θ q = markAngle k q := by
  obtain ⟨δ, hδ⟩ := P.exists_hasCollar
  have h1 : ∀ q, ∃ p : Fin k, θ q = markAngle k p := fun q => by
    obtain ⟨p, hp⟩ : (Circle.exp (θ q) : ℂ) ∈ circlePoints k :=
      curve_inter_sphere hδ ▸ ⟨hθc q, by simp⟩
    exact ⟨p, (Circle.exp_injOn_Ioc (by simp) (Ioo_subset_Ioc_self (markAngle_mem p))
      (Ioo_subset_Ioc_self (hθm q)) (Circle.coe_injective hp)).symm⟩
  choose σ hσ using h1
  have hσm : StrictMono σ := fun p q hpq => by
    have h2 := hθ hpq
    rw [hσ, hσ] at h2
    exact (strictMono_markAngle k).lt_iff_lt.1 h2
  rw [hσ, le_antisymm hσm.apply_le hσm.le_apply]

/-- The smoothing that a drawn crossingless tangle diagram is. -/
theorem hasSmoothing_picture_iff : P.picture.HasSmoothing O ↔ T.numCrossings = 0 ∧
    (∀ q, T.arcs.pair (.inl q) = .inl (O.pair q)) ∧ Nonempty (O.Loop ≃ Fin T.arcs.loops) := by
  have h0 : P.picture.crossings = ∅ ↔ IsEmpty T.Crossing := range_eq_empty_iff
  have h0' : IsEmpty T.Crossing ↔ T.numCrossings = 0 := by
    rw [← Fintype.card_eq_zero_iff, Fintype.card_fin]
  obtain ⟨L, R, hLR⟩ := P.isRecord
  have hL := hLR.closed_arcs
  constructor
  · rintro ⟨hc, ⟨θ, hθ, hθm, hθc⟩, ⟨e⟩⟩
    have := h0.1 hc
    refine ⟨h0'.1 this, fun q => ?_, ?_⟩
    · have h1 : ∀ q, (Circle.exp (θ q) : ℂ) ∈ P.curve := fun q =>
        connectedComponentIn_nonempty_iff.1 ⟨_, hθc q⟩
      have h2 := hθc q
      rw [P.eq_markAngle hθ hθm h1, P.eq_markAngle hθ hθm h1, ← P.mark_inl, ← P.mark_inl] at h2
      change _ ∈ connectedComponentIn P.curve _ at h2
      rw [P.curve_eq, ArcPicture.IsRecord.mark_mem_connectedComponentIn P.isRecord] at h2
      exact (h2.resolve_left fun h => O.pair_ne q (Sum.inl_injective h)).symm
    · rw [loops_picture] at e
      exact ⟨e.trans ((Equiv.Set.univ _).symm.trans hL.equiv).symm⟩
  · rintro ⟨hc, hp, ⟨e⟩⟩
    have := h0'.2 hc
    refine ⟨h0.2 this, ⟨markAngle k, strictMono_markAngle k, markAngle_mem, fun q => ?_⟩, ?_⟩
    · rw [← P.mark_inl, ← P.mark_inl]
      change _ ∈ connectedComponentIn P.curve _
      rw [P.curve_eq, ArcPicture.IsRecord.mark_mem_connectedComponentIn P.isRecord]
      exact .inr (hp q).symm
    · rw [loops_picture]
      exact ⟨e.trans ((Equiv.Set.univ _).symm.trans hL.equiv)⟩

end TangleDiagram.Drawing

end BarNatan
