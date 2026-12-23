/-
The two zones beside the end of a trace.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceTraceRungs
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewZoneCells

/-!
# The zones at the end of a trace

The seat of a position at the end of a trace is between two edges of the fine rim with the label
of that position.  The zones of these edges lie before and after the segment of the trace at every
level, and neither meets the traces.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.joinZone_notMem_traceLifts`: zones are off traces.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_seat_zones`: **the zones beside a trace**.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Filter Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace Cut.Triangulation.Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp) [T2Space W] [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] (hX : IsTopologicalManifold 3 X)

/-- **The zone of an edge is off the traces.** -/
theorem joinZone_notMem_traceLifts {x : (liftedRegion τ S hb).fineRegion.Pos × Bool} {d : ℤ}
    (hd : (P.succ ^ d) (P.foot (coarse x)) = P.foot (coarse (τ.fineNext S hb x)))
    (he : P.height (τ.fineNext S hb x) + d = P.rise x) :
    let lab := τ.rimLabel S hb hrim hrv hp hbd hX
    let t := τ.fineLabel S hb hrim hrv hp hbd hX x
    ∀ w ∈ P.chart (P.foot (coarse x)) ''
      quad (P.rungEnds lab t x 0) (P.rungEnds lab t (τ.fineNext S hb x) d), w ∉ P.traceLifts := by
  intro lab t w hw hT
  obtain ⟨hshrink, -, hoff⟩ := P.zone_notMem hrim hrv hbd hX
    (fun t' x' n h' hn => P.joinZone_side hrim hrv hbd hX hd he h' hn) hw
  rcases hT with ⟨u, hu, e⟩ | hT
  · refine hshrink ?_
    rw [← e, ← P.base.image_pushMap P.collar]
    exact mem_image_of_mem _ (P.preimage_trace_subset_support hu)
  obtain ⟨y, hy, _, ⟨r, hr, rfl⟩, e⟩ := mem_iUnion₂.1 hT
  refine hoff (.inl (lab y)) (.inr ((liftedRegion τ S hb).faceBoundary
    (((y, false), false), false))) ((rimTouch_seat hrim hrv hbd hX y _).2 rfl) ?_
  rw [P.linkAt_rim, P.rung_eq]
  exact ⟨r, hr, (P.rungPoint_seat hrim hrv hbd hX hy r).trans e⟩

/-- **The zones beside the end of a trace**: those of the edges to and from its seat, both with the
label of the position, at every level just before and just after the segment. -/
theorem exists_seat_zones {y : G × Pos} (hy : ∃ s ∈ τ.T, b y.2 ∈ s) :
    let lab := τ.rimLabel S hb hrim hrv hp hbd hX
    let x₀ : (liftedRegion τ S hb).fineRegion.Pos × Bool := (((y, false), false), false)
    ∃ (z : (liftedRegion τ S hb).fineRegion.Pos × Bool) (n n' : ℤ),
      τ.fineNext S hb z = x₀ ∧
      τ.fineLabel S hb hrim hrv hp hbd hX z = lab y ∧
      τ.fineLabel S hb hrim hrv hp hbd hX x₀ = lab y ∧
      (P.succ ^ n) (P.foot (coarse z)) = P.foot y ∧ P.height x₀ + n = P.rise z ∧
      (P.succ ^ n') (P.foot y) = P.foot (coarse (τ.fineNext S hb x₀)) ∧
      P.height (τ.fineNext S hb x₀) + n' = P.rise x₀ ∧
      ∀ s ∈ Ioo (0 : ℝ) 1,
        (∀ᶠ r in 𝓝[<] (s * P.time y), P.chart (P.foot y) (r, s) ∈ P.chart (P.foot (coarse z)) ''
          quad (P.rungEnds lab (lab y) z 0) (P.rungEnds lab (lab y) x₀ n)) ∧
        ∀ᶠ r in 𝓝[>] (s * P.time y), P.chart (P.foot y) (r, s) ∈ P.chart (P.foot y) ''
          quad (P.rungEnds lab (lab y) x₀ 0) (P.rungEnds lab (lab y) (τ.fineNext S hb x₀) n') := by
  intro lab x₀
  obtain ⟨z, hz⟩ := (τ.fineNext S hb).surjective x₀
  have hlz : τ.fineLabel S hb hrim hrv hp hbd hX z = lab y :=
    (rimTouch_seat hrim hrv hbd hX y _).1 (by
      have h := (τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX z).2
      rwa [hz] at h)
  have hlx : τ.fineLabel S hb hrim hrv hp hbd hX x₀ = lab y :=
    (rimTouch_seat hrim hrv hbd hX y _).1 (τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX x₀).1
  obtain ⟨n, hn, hne, -, hlo, hhi⟩ := P.exists_joinZone hrim hrv hbd hX z
  obtain ⟨n', hn', hne', -, hlo', hhi'⟩ := P.exists_joinZone hrim hrv hbd hX x₀
  rw [hz] at hn hne hlo hhi
  rw [hlz] at hlo hhi
  rw [hlx] at hlo' hhi'
  refine ⟨z, n, n', hz, hlz, hlx, hn, hne, hn', hne', fun s hs => ?_⟩
  have hseat : ∀ k : ℤ, line (P.rungEnds lab (lab y) x₀ k) s = s * P.time y + k := fun k => by
    simp only [line, rungEnds, x₀, lab, P.lowEnd_seat hrim hrv hbd hX hy, P.height_seat]
    ring
  have mono : ∀ {e e' : ℝ × ℝ}, e.1 ≤ e'.1 → e.2 < e'.2 → line e s < line e' s := fun h h' =>
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h (sub_nonneg.2 hs.2.le))
      (mul_lt_mul_of_pos_left h' hs.1)
  constructor
  · have h := mono hlo hhi
    rw [hseat] at h
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_iff_lt_add.2 h)] with r hr
    refine ⟨(r + n, s), ⟨hs, ?_, ?_⟩, ?_⟩
    · show line _ s < r + n
      linarith [hr.1]
    · show r + n < line _ s
      rw [hseat]
      linarith [hr.2]
    · show P.base.bandChart P.collar _ _ = P.base.bandChart P.collar (P.foot (coarse x₀)) _
      rw [← hn, Drawing.bandChart_shift]
  · have h := mono hlo' hhi'
    rw [hseat, Int.cast_zero, add_zero] at h
    filter_upwards [Ioo_mem_nhdsGT h] with r hr
    refine mem_image_of_mem _ ⟨hs, ?_, hr.2⟩
    show line _ s < r
    rw [hseat, Int.cast_zero, add_zero]
    exact hr.1

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
