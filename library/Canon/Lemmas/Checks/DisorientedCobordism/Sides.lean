/-
The two sides of a seam in the surface cut open.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.CoverPiece
import Canon.Lemmas.Checks.DisorientedCobordism.Seams
import Canon.Lemmas.Checks.NeatPiece.Orientation

/-!
# The sides of a seam

The surface cut open along its seams is a neat piece of the orientation double cover.  Its edge lies
over the seams, with two points over each seam point, which belong to the two sides of the seam.

## Main definitions

* `ClarkMorrisonWalker.SmoothCobordism.piece`: the surface cut open.
* `ClarkMorrisonWalker.SmoothCobordism.IsSide`: the side of the seam at a point of the edge.
* `ClarkMorrisonWalker.SmoothCobordism.otherSide`: the exchange of the sides.
-/

open Set Filter Function Topology Module Manifold Sum Checks TwistedIBundle
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T : DisorientedSmoothing} (M : SmoothCobordism S T)

instance : CompactSpace (Cover (𝓡∂ 2) M.carrier) :=
  ⟨Cover.isCompact_preimage_proj isCompact_univ⟩

/-- The surface `M` cut open along its seams, as a subset of its orientation double cover. -/
def piece : NeatPiece (Cover (𝓡∂ 2) M.carrier) :=
  Khovanov.DisorientedManifold.IsNeat.piece (d := M.disorientation) fun _ h => exists_direction h

variable {M} {ξ : Cover (𝓡∂ 2) M.carrier}

theorem mem_piece_of_mem_seam (h : Cover.proj ξ ∈ M.seam) : ξ ∈ M.piece.carrier :=
  Khovanov.DisorientedManifold.mem_cutSet_of_mem_seam h

theorem mem_piece_iff (h : Cover.proj ξ ∉ M.seam) :
    ξ ∈ M.piece.carrier ↔ Cover.orient ξ = M.disorientation.orient (Cover.proj ξ) h :=
  ⟨fun h' => h' h, fun h' _ => h'⟩

/-- Over a point off the seams there is one point of the surface cut open. -/
theorem deck_mem_piece_iff (h : Cover.proj ξ ∉ M.seam) :
    Cover.deck ξ ∈ M.piece.carrier ↔ ξ ∉ M.piece.carrier := by
  have key : ∀ o o' : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))), -o = o' ↔ ¬o = o' := fun o o' => by
    rcases o.eq_or_eq_neg o' (Fintype.card_fin _) with rfl | rfl
    · exact iff_of_false (fun h => Module.Ray.ne_neg_self _ h.symm) fun h => h rfl
    · exact iff_of_true (_root_.Orientation.neg_neg_eq _) fun h => Module.Ray.ne_neg_self _ h.symm
  exact (mem_piece_iff (ξ := Cover.deck ξ) h).trans
    ((key _ _).trans (not_congr (mem_piece_iff h)).symm)

/-- The edge lies over the seams. -/
theorem mem_edge_piece_iff : ξ ∈ edge M.piece.carrier ↔ Cover.proj ξ ∈ M.seam := by
  constructor
  · refine fun h => by_contra fun h' => h.2 ?_
    exact (Khovanov.DisorientedManifold.eventually_mem_cutSet_iff h').mono fun η hη => hη.2 h.1
  · intro h
    obtain ⟨U, -, φ, -, h0, -, t, c, hc, hcU, hcφ⟩ :=
      Khovanov.DisorientedManifold.IsNeat.exists_chart (d := M.disorientation)
        (fun _ h => exists_direction h) h
    refine (NeatChart.mem_edge_iff hc).2 ?_
    rw [hcφ ξ hc, (h0 _ (hcU ξ hc)).2 h]
    simp

/-- Near the point `ξ` over a seam the surface cut open is the side `b` of the seam: that of the
fringe if `b` is true. -/
def IsSide (ξ : Cover (𝓡∂ 2) M.carrier) (b : Bool) : Prop :=
  ∃ φ, IsDefiningFunction M.disorientation φ (Cover.proj ξ) ∧ ∀ᶠ η in 𝓝 ξ,
    η ∈ M.piece.carrier ↔ 0 ≤ if b then φ (Cover.proj η) else -φ (Cover.proj η)

theorem IsSide.mem_seam {b : Bool} (h : M.IsSide ξ b) : Cover.proj ξ ∈ M.seam :=
  let ⟨_, hφ, _⟩ := h
  hφ.mem_seam

/-- Points over one seam which are close to each other are on the same side. -/
theorem exists_eventually_isSide (h : Cover.proj ξ ∈ M.seam) :
    ∃ b, ∀ᶠ η in 𝓝 ξ, Cover.proj η ∈ M.seam → M.IsSide η b := by
  obtain ⟨U, hU, φ, hφ, h0, hfr, b, hb⟩ := Khovanov.DisorientedManifold.exists_side h
  refine ⟨b, ?_⟩
  filter_upwards [eventually_eventually_nhds.2 hb,
    Cover.continuous_proj.continuousAt.eventually (eventually_mem_nhds_iff.2 hU)] with η hη hηU hηs
  exact ⟨φ, ⟨hηs, hφ.contMDiffAt hηU, eventually_of_mem hηU h0,
    hfr _ (mem_of_mem_nhds hηU) hηs⟩, hη⟩

/-- The function `φ` is positive on the side `true`. -/
theorem IsSide.eventually_pos_iff {b : Bool} (h : M.IsSide ξ b) {ψ : M.carrier → ℝ}
    (hψ : IsDefiningFunction M.disorientation ψ (Cover.proj ξ)) :
    ∀ᶠ η in 𝓝 ξ, η ∈ M.piece.carrier → Cover.proj η ∉ M.seam →
      (0 < ψ (Cover.proj η) ↔ b = true) := by
  obtain ⟨φ, hφ, hb⟩ := h
  filter_upwards [hb, Cover.continuous_proj.continuousAt.eventually (M.eventually_pos_iff hφ hψ),
    Cover.continuous_proj.continuousAt.eventually hφ.eq_zero_iff] with η h1 h2 h3 h4 h5
  rw [← h2]
  have h6 := h1.1 h4
  have h7 : φ (Cover.proj η) ≠ 0 := fun h => h5 (h3.1 h)
  cases b
  · exact iff_of_false (by simpa using h6) (by simp)
  · exact iff_of_true (lt_of_le_of_ne h6 h7.symm) rfl

/-- The two points over a seam point are on different sides. -/
theorem IsSide.deck {b : Bool} (h : M.IsSide ξ b) : M.IsSide (Cover.deck ξ) !b := by
  obtain ⟨φ, hφ, hb⟩ := h
  refine ⟨φ, hφ, ?_⟩
  have h1 : ∀ᶠ η in 𝓝 (Cover.deck ξ), Cover.deck η ∈ M.piece.carrier ↔
      0 ≤ if b then φ (Cover.proj η) else -φ (Cover.proj η) :=
    (Cover.continuous_deck (I := 𝓡∂ 2) (S := M.carrier)).continuousAt.eventually
      (by rwa [Cover.deck_deck])
  have h2 : ∀ᶠ η in 𝓝 (Cover.deck ξ), φ (Cover.proj η) = 0 ↔ Cover.proj η ∈ M.seam :=
    (Cover.continuous_proj.continuousAt (x := Cover.deck ξ)).eventually hφ.eq_zero_iff
  filter_upwards [h1, h2] with η h1 h2
  by_cases hs : Cover.proj η ∈ M.seam
  · refine iff_of_true (mem_piece_of_mem_seam hs) ?_
    rw [h2.2 hs]
    simp
  · have h3 : φ (Cover.proj η) ≠ 0 := fun h => hs (h2.1 h)
    rw [← not_iff_not, ← deck_mem_piece_iff hs, h1]
    rcases h3.lt_or_gt with h4 | h4 <;> cases b <;> simp [h4, h4.le]

/-- A point over a seam is on one side only. -/
theorem IsSide.unique {b b' : Bool} (h : M.IsSide ξ b) (h' : M.IsSide ξ b') : b = b' := by
  obtain ⟨φ, hφ⟩ := exists_isDefiningFunction h.mem_seam
  obtain ⟨η, ⟨h1, h2⟩, h3, h4⟩ := ((NeatPiece.frequently_notMem_edge
    (K := M.piece) ⟨ξ, mem_piece_of_mem_seam h.mem_seam⟩).and_eventually
      ((h.eventually_pos_iff hφ).and (h'.eventually_pos_iff hφ))).exists
  rw [mem_edge_piece_iff] at h2
  exact Bool.eq_iff_iff.2 ((h3 h1 h2).symm.trans (h4 h1 h2))

/-- The side does not change along a connected family of points over the seams. -/
theorem IsSide.of_continuous {P : Type*} [TopologicalSpace P] [PreconnectedSpace P]
    {γ : P → Cover (𝓡∂ 2) M.carrier} (hγ : Continuous γ) (hs : ∀ x, Cover.proj (γ x) ∈ M.seam)
    {b : Bool} {x : P} (h : M.IsSide (γ x) b) (y : P) : M.IsSide (γ y) b := by
  classical
  choose σ hσ using fun x => exists_eventually_isSide (hs x)
  have h1 : ∀ x, M.IsSide (γ x) (σ x) := fun x => (hσ x).self_of_nhds (hs x)
  have h2 : IsLocallyConstant σ := (IsLocallyConstant.iff_eventually_eq σ).2 fun x => by
    filter_upwards [hγ.continuousAt.eventually (hσ x)] with z hz
    exact (h1 z).unique (hz (hs z))
  rw [h.unique (h1 x), h2.apply_eq_of_preconnectedSpace x y]
  exact h1 y

/-- The exchange of the two sides of the seams. -/
def otherSide (z : M.piece.Edge) : M.piece.Edge :=
  ⟨Cover.deck (M.piece.edgeVal z), mem_edge_piece_iff.2
    (mem_edge_piece_iff (ξ := M.piece.edgeVal z) |>.1 z.2)⟩

theorem edgeVal_otherSide (z : M.piece.Edge) :
    M.piece.edgeVal (otherSide z) = Cover.deck (M.piece.edgeVal z) := rfl

theorem otherSide_otherSide (z : M.piece.Edge) : otherSide (otherSide z) = z :=
  NeatPiece.injective_edgeVal (Cover.deck_deck _)

theorem contMDiff_otherSide : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (otherSide (M := M)) := fun z =>
  NeatPiece.contMDiffAt_of_edgeVal ((Cover.contMDiff_deck (I := 𝓡∂ 2)).comp
    NeatPiece.contMDiff_edgeVal z)

/-- The exchange of the two sides is a diffeomorphism. -/
theorem isLocalDiffeomorph_otherSide :
    IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (otherSide (M := M)) :=
  Diffeomorph.isLocalDiffeomorph
    { toFun := otherSide
      invFun := otherSide
      left_inv := otherSide_otherSide
      right_inv := otherSide_otherSide
      contMDiff_toFun := contMDiff_otherSide
      contMDiff_invFun := contMDiff_otherSide }

end ClarkMorrisonWalker.SmoothCobordism
