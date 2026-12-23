/-
The left sides beside the segment of a trace.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceSpare
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.SurfaceOrientation
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.TraceSeat

/-!
# Paths from the segment of a trace

The segment in the band at the end of a trace goes forward in one edge of the triangulation of the
surface, with the positive triangle of that edge before it and the other one after it.  So, where
the orientation reads the left sides from the minus ends, a horizontal path from its middle into
what lies before it is on the left as seen from a minus end, and one into what lies after it is on
the right.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation.exists_side_paths`: **the two paths**.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Filter Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation

attribute [local instance] Region.decEq Region.decEqColour Region.finite Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}
  {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  [Fintype Pos] {b : Pos → τ.Vertex} {next : Equiv.Perm Pos}
  {hb : IsBoundary (smallFaces τ.K) b next} {hp : Canon.IsUniversalCover p}
  {P : τ.Pushed S hb hp} {ι : Type} [Fintype ι] [DecidableEq ι] {L : AbstractSimplicialComplex ι}
  {e₀ : L.stdRealization ≃ₜ c.C.surface} {Re T : Set (Finset ι)} {O : ι → ι → ι → Prop}
  (or : P.Orientation e₀ Re T O)
  [T2Space X] [T2Space W] [LocallyPathConnectedSpace W] [LocallyCompactSpace W]
  [CompactSpace X] [ConnectedSpace X] [CompactSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] (w₀ : W) (hX : IsTopologicalManifold 3 X)
  (hO : FinePattern.IsOrientation L.faces O)
  (hrule : ∀ i j k, O i j k → ∀ (d : Canon.Piece (p w₀) c.C.surface) (side : Bool)
    (α : unitInterval → L.stdRealization) (a g : unitInterval → LiftedCut c.q p),
    Continuous a → Continuous g → (∀ t, (α t : ι → ℝ) ∈ closedFace {i, j}) →
    StrictMono (fun t => (α t : ι → ℝ) j) → (∀ t, p (a t).1.2 = (e₀ (α t) : X)) →
    (∀ t, (a t).1.2 ∈ hp.pieceSet w₀ d) →
    (∀ t, c.splitting.vertex hp w₀ c.isManifold (a t) =
      if side then c.C.minus d else c.C.plus d) →
    g 0 = a midTime → ({i, j} : Finset ι) ∈ T →
    (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε →
      (g t).1.2 ∈ hp.pieceSet w₀ d ∧ ∃ z : L.stdRealization, p (g t).1.2 = (e₀ z : X) ∧
        (z : ι → ℝ) ∈ closedFace {i, j, k} ∧ (z : ι → ℝ) k ≠ 0) →
    ((fun t => (a t).1.1, fun t => (g t).1.1) ∈ m'.left ↔ side) ∧
      ((fun t => (a (unitInterval.symm t)).1.1, fun t => (g t).1.1) ∈ m'.left ↔ side = false))

include or hX hO hrule in
omit [Fintype Pos] [T2Space W] [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X] in
/-- **The paths from the middle of the segment of a trace** into a set before it and into one
after it, off the traces, and their sides. -/
theorem exists_side_paths {y : G × Pos} (hy : ∃ s ∈ τ.T, b y.2 ∈ s)
    {v : Canon.Piece (p w₀) c.C.surfaceᶜ} {d : Canon.Piece (p w₀) c.C.surface} {side : Bool}
    (hvd : v = if side then c.C.minus d else c.C.plus d) {U₁ U₂ : Set W}
    (hv₁ : U₁ ⊆ c.C.region hp w₀ v) (hv₂ : U₂ ⊆ c.C.region hp w₀ v)
    (hT₁ : ∀ w ∈ U₁, p w ∉ boundary 3 X ∧ w ∉ P.traceLifts)
    (hT₂ : ∀ w ∈ U₂, p w ∉ boundary 3 X ∧ w ∉ P.traceLifts)
    (h₁ : ∀ᶠ r in 𝓝[<] (1 / 2 * P.time y), P.chart (P.foot y) (r, 1 / 2) ∈ U₁)
    (h₂ : ∀ᶠ r in 𝓝[>] (1 / 2 * P.time y), P.chart (P.foot y) (r, 1 / 2) ∈ U₂)
    {f : unitInterval → c.LiftedPiece hp w₀ v} (hf : Continuous f)
    (hft : ∀ t : unitInterval, (f t).1.1.2 = P.chart (P.foot y) ((t : ℝ) * P.time y, (t : ℝ)))
    (hfd : ∀ t, (f t).1.1.2 ∈ hp.pieceSet w₀ d) :
    (∃ γ : unitInterval → c.LiftedPiece hp w₀ v, Continuous γ ∧ γ 0 = f midTime ∧
      (∀ t, 0 < t → (γ t).1.1.2 ∈ U₁ ∧ (γ t).1.1.1 ∉ m'.traces) ∧
      ((fun t => (f t).1.1.1, fun t => (γ t).1.1.1) ∈ m'.left ↔ side) ∧
      ((fun t => (f (unitInterval.symm t)).1.1.1, fun t => (γ t).1.1.1) ∈ m'.left ↔
        side = false)) ∧
    ∃ γ : unitInterval → c.LiftedPiece hp w₀ v, Continuous γ ∧ γ 0 = f midTime ∧
      (∀ t, 0 < t → (γ t).1.1.2 ∈ U₂ ∧ (γ t).1.1.1 ∉ m'.traces) ∧
      ((fun t => (f t).1.1.1, fun t => (γ t).1.1.1) ∈ m'.left ↔ side = false) ∧
      ((fun t => (f (unitInterval.symm t)).1.1.1, fun t => (γ t).1.1.1) ∈ m'.left ↔ side) := by
  obtain ⟨s, hs, hys⟩ := hy
  obtain ⟨u, hu⟩ : ∃ u, s = {b y.2, u} := by
    obtain ⟨u, u', -, rfl⟩ := Finset.card_eq_two.1 (τ.mem_faces s (.inr hs)).2
    rcases Finset.mem_insert.1 hys with e | e
    · exact ⟨u', by rw [e]⟩
    · exact ⟨u, by rw [Finset.mem_singleton.1 e, Finset.pair_comm]⟩
  obtain ⟨i, j, hijT, -, -, ⟨k, hk, hbefore⟩, ⟨k', hk', hafter⟩, σ, hσ, hmono, -⟩ :=
    or.germ y u (hu ▸ hs)
  set C := P.foot y
  set a₀ := 1 / 2 * P.time y
  have half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v
  -- a horizontal path into a set
  have path : ∀ {U : Set W} {Q : W → Prop} {r₁ : ℝ}, U ⊆ c.C.region hp w₀ v →
      (∀ w ∈ U, p w ∉ boundary 3 X ∧ w ∉ P.traceLifts) →
      (∀ t ∈ Ioc (0 : ℝ) 1, P.chart C (a₀ + t * (r₁ - a₀), 1 / 2) ∈ U ∧
        Q (P.chart C (a₀ + t * (r₁ - a₀), 1 / 2))) →
      ∃ γ : unitInterval → c.LiftedPiece hp w₀ v, Continuous γ ∧ γ 0 = f midTime ∧
        (∀ t, 0 < t → (γ t).1.1.2 ∈ U ∧ (γ t).1.1.1 ∉ m'.traces) ∧
        ∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε →
          (γ t).1.1.2 ∈ hp.pieceSet w₀ d ∧ Q (γ t).1.1.2 := by
    intro U Q r₁ hUv hT h
    let w : ℝ → W := fun t => P.chart C (a₀ + t * (r₁ - a₀), 1 / 2)
    have hw : Continuous w :=
      (P.base.continuousOn_bandChart P.collar C).comp_continuous (by fun_prop)
        fun t => ⟨mem_univ _, Ioo_subset_Icc_self half⟩
    have hw0 : w 0 = (f midTime).1.1.2 := by
      rw [hft]
      simp [w, a₀, C, midTime]
    have hwd : ∀ t, w t ∈ hp.pieceSet w₀ d := fun t =>
      c.C.subset_pieceSet_of_isPreconnected hp w₀ (isPreconnected_univ.image _ hw.continuousOn)
        (by
          rintro _ ⟨t, -, rfl⟩
          exact P.support_base.subset (P.base.band_subset_support P.collar
            (P.base.bandChart_mem_band P.collar C (Ioo_subset_Icc_self half))))
        ⟨w 0, mem_image_of_mem _ (mem_univ _), hw0 ▸ hfd midTime⟩ (mem_image_of_mem _ (mem_univ t))
    have hwv : ∀ t : unitInterval, w t ∈ c.C.region hp w₀ v := fun t => by
      rcases t.2.1.eq_or_lt with ht | ht
      · exact ht ▸ hw0 ▸ c.mem_region hp w₀ hX (f midTime)
      · exact hUv (h t ⟨ht, t.2.2⟩).1
    let γ : unitInterval → c.LiftedPiece hp w₀ v := fun t => e.symm ⟨w t, hwv t⟩
    have hγ : ∀ t, (γ t).1.1.2 = w t := fun t => congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨γ, e.symm.continuous.comp ((hw.comp continuous_subtype_val).subtype_mk hwv),
      (e.symm_apply_eq).2 (Subtype.ext hw0), fun t ht => ?_, 1, zero_lt_one, fun t ht _ =>
        ⟨(hγ t).symm ▸ hwd t, (hγ t).symm ▸ (h t ⟨ht, t.2.2⟩).2⟩⟩
    have hU : (γ t).1.1.2 ∈ U := (hγ t).symm ▸ (h t ⟨ht, t.2.2⟩).1
    exact ⟨hU, P.notMem_traces (hT _ hU).1 (hT _ hU).2⟩
  -- the edge forward and back
  have hproj : ∀ t : unitInterval, p (f t).1.1.2 = (e₀ (σ t) : X) := fun t =>
    (congrArg p (hft t)).trans (hσ t t.2).2
  have hvert : ∀ t, c.splitting.vertex hp w₀ c.isManifold (f t).1 =
      if side then c.C.minus d else c.C.plus d := fun t => (f t).2.trans hvd
  constructor
  · obtain ⟨u₁, hu₁, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (h₁.and (hbefore _ half))
    obtain ⟨γ, hγ, hγ0, hγU, hnear⟩ := path (r₁ := (u₁ + a₀) / 2) hv₁ hT₁
      (Q := fun w => ∃ z : L.stdRealization, p w = (e₀ z : X) ∧
        (z : ι → ℝ) ∈ closedFace {i, j, k} ∧ (z : ι → ℝ) k ≠ 0)
      fun t ht => hsub ⟨by nlinarith [mem_Iio.1 hu₁, ht.1, ht.2],
        by nlinarith [mem_Iio.1 hu₁, ht.1]⟩
    exact ⟨γ, hγ, hγ0, hγU, hrule i j k hk d side (fun t => σ t) (fun t => (f t).1)
      (fun t => (γ t).1) (continuous_subtype_val.comp hf) (continuous_subtype_val.comp hγ)
      (fun t => (hσ t t.2).1) (fun t t' h => hmono t.2 t'.2 h) hproj hfd hvert
      (congrArg Subtype.val hγ0) hijT hnear⟩
  · obtain ⟨u₁, hu₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (h₂.and (hafter _ half))
    obtain ⟨γ, hγ, hγ0, hγU, hnear⟩ := path (r₁ := (u₁ + a₀) / 2) hv₂ hT₂
      (Q := fun w => ∃ z : L.stdRealization, p w = (e₀ z : X) ∧
        (z : ι → ℝ) ∈ closedFace {j, i, k'} ∧ (z : ι → ℝ) k' ≠ 0)
      fun t ht => hsub ⟨by nlinarith [mem_Ioi.1 hu₁, ht.1],
        by nlinarith [mem_Ioi.1 hu₁, ht.1, ht.2]⟩
    have hij : i ≠ j := (hO.mem hk).1
    have hsum : ∀ t : unitInterval, (σ t : ι → ℝ) i = 1 - (σ t : ι → ℝ) j := fun t => by
      have h := (hσ t t.2).1
      rw [eq_sub_iff_add_eq, ← Finset.sum_pair hij, ← h.1.2]
      exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => h.2 x hx
    obtain ⟨hl, hl'⟩ := hrule j i k' hk' d side (fun t => σ (unitInterval.symm t))
      (fun t => (f (unitInterval.symm t)).1) (fun t => (γ t).1)
      (continuous_subtype_val.comp (hf.comp unitInterval.continuous_symm))
      (continuous_subtype_val.comp hγ)
      (fun t => Finset.pair_comm i j ▸ (hσ _ (unitInterval.symm t).2).1)
      (fun t t' h => by
        simp only [hsum, sub_lt_sub_iff_left]
        exact hmono (unitInterval.symm t').2 (unitInterval.symm t).2
          (unitInterval.symm_lt_symm.2 h))
      (fun t => hproj _) (fun t => hfd _) (fun t => hvert _)
      (by
        show (γ 0).1 = (f (unitInterval.symm midTime)).1
        rw [hγ0, show unitInterval.symm midTime = midTime from
          Subtype.ext (show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num)])
      (Finset.pair_comm i j ▸ hijT) hnear
    simp only [unitInterval.symm_symm] at hl'
    exact ⟨γ, hγ, hγ0, hγU, hl', hl⟩

end Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation

end
