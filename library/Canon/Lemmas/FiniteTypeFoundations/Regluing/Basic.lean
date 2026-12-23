import Canon.Knot.Tube
import Canon.Lemmas.Surface.AnnulusTwist
import Canon.Manifold3.OrientedRegluing
import Canon.Manifold3.OrientedSurgery

/-!
# Regluing data and twist models

A regluing of a split oriented 3-manifold is given by two embeddings of the pieces.  Following
the gluing map by a twist about a curve is surgery on the curve pushed into the collar of the
first piece; a twist model records the knot, its tube and the map of the first piece off the knot
which carries the one gluing to the other.

## Main definitions

* `IsBicollar`: a bicollar of the splitting surface;
* `IsRegluingData`: the two embeddings of a regluing;
* `IsTwistBand`: a band of the splitting surface and the twist along it;
* `TwistModel`: knot, tube and turn of a twist;
* `TwistModel.IsSpanned`: the knot spans a piece of a level surface of the bicollar.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

variable {M : Type} [TopologicalSpace M] {H₁ H₂ : Set M}

/-- An open embedding of the surface times the line which is the inclusion at level zero and has
the negative levels in the first piece and the positive levels in the second. -/
structure IsBicollar (H₁ H₂ : Set M) (c : ↥(H₁ ∩ H₂) × ℝ → M) : Prop where
  /-- The bicollar is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding c
  /-- Level zero is the surface. -/
  apply_zero : ∀ x : ↥(H₁ ∩ H₂), c (x, 0) = x
  /-- The levels in the first piece. -/
  mem_fst_iff : ∀ (x : ↥(H₁ ∩ H₂)) (t : ℝ), c (x, t) ∈ H₁ ↔ t ≤ 0
  /-- The levels in the second piece. -/
  mem_snd_iff : ∀ (x : ↥(H₁ ∩ H₂)) (t : ℝ), c (x, t) ∈ H₂ ↔ 0 ≤ t

/-- A two-sided splitting has a bicollar. -/
theorem exists_isBicollar (h : Manifold3.IsTwoSidedSplitting H₁ H₂) :
    ∃ c, IsBicollar H₁ H₂ c := by
  obtain ⟨-, -, -, -, c, hc, hc'⟩ := h
  exact ⟨c, hc, fun x => (hc' x).1, fun x t => ((hc' x).2 t).1, fun x t => ((hc' x).2 t).2⟩

/-- The map `τ` of the surface is the twist by `k` turns along the band `b`. -/
structure IsTwistBand (b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)) (k : ℤˣ)
    (τ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)) : Prop where
  /-- The band is embedded. -/
  isEmbedding : IsEmbedding b
  /-- The open band is open in the surface. -/
  isOpen_image : IsOpen (b '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1})
  /-- On the band the map is the twist. -/
  apply_band : ∀ p, τ (b p) = b (Surface.AnnulusTwist.twist ((k : ℤ) : ℝ) p)
  /-- Off the band nothing moves. -/
  apply_of_notMem : ∀ x, x ∉ range b → τ x = x

/-- The middle circle of a band. -/
def bandCore (b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)) : Set ↥(H₁ ∩ H₂) :=
  b '' {p | (p.2 : ℝ) = 1 / 2}

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The two maps of a regluing by `ψ`. -/
structure IsRegluingData (oM : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M)
    (ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)) (oN : Manifold.Orientation (𝓡 3) N) (j₁ j₂ : M → N) : Prop where
  /-- The first piece is embedded. -/
  isClosedEmbedding_fst : IsClosedEmbedding (H₁.domRestrict j₁)
  /-- The second piece is embedded. -/
  isClosedEmbedding_snd : IsClosedEmbedding (H₂.domRestrict j₂)
  /-- The pieces cover. -/
  cover : j₁ '' H₁ ∪ j₂ '' H₂ = univ
  /-- The pieces meet in the surface only. -/
  inter_eq : j₁ '' H₁ ∩ j₂ '' H₂ = j₁ '' (H₁ ∩ H₂)
  /-- A point of the first piece is glued to its image. -/
  glue : ∀ x : ↥(H₁ ∩ H₂), j₁ x = j₂ (ψ x)
  /-- The second map is smooth inside. -/
  smooth_snd : ∀ x ∈ interior H₂, ContMDiffAt (𝓡 3) (𝓡 3) ∞ j₂ x
  /-- The first map is smooth inside. -/
  smooth_fst : ∀ x ∈ interior H₁, ContMDiffAt (𝓡 3) (𝓡 3) ∞ j₁ x
  /-- The first map keeps orientation inside. -/
  preservesAt : ∀ x ∈ interior H₁, oM.PreservesAt oN j₁ x
  /-- The second map keeps orientation inside. -/
  preservesAt_snd : ∀ x ∈ interior H₂, oM.PreservesAt oN j₂ x

/-- An oriented regluing is a two-sided splitting, a homeomorphism and regluing data. -/
theorem isOrientedRegluing_iff {oM : Manifold.Orientation (𝓡 3) M}
    {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {oN : Manifold.Orientation (𝓡 3) N} :
    Manifold3.IsOrientedRegluing oM H₁ H₂ ψ oN ↔
      Manifold3.IsTwoSidedSplitting H₁ H₂ ∧ IsHomeomorph ψ ∧
        ∃ j₁ j₂, IsRegluingData oM H₁ H₂ ψ oN j₁ j₂ :=
  ⟨fun ⟨hs, hψ, j₁, j₂, h₁, h₂, hu, hi, hg, hr, hl⟩ =>
    ⟨hs, hψ, j₁, j₂, h₁, h₂, hu, hi, hg, fun x hx => (hr x hx).1, fun x hx => (hl x hx).1,
      fun x hx => (hl x hx).2, fun x hx => (hr x hx).2⟩,
   fun ⟨hs, hψ, j₁, j₂, h⟩ =>
    ⟨hs, hψ, j₁, j₂, h.isClosedEmbedding_fst, h.isClosedEmbedding_snd, h.cover, h.inter_eq,
      h.glue, fun x hx => ⟨h.smooth_snd x hx, h.preservesAt_snd x hx⟩,
      fun x hx => ⟨h.smooth_fst x hx, h.preservesAt x hx⟩⟩⟩

variable [T2Space M]

/-- A knot in the first piece with a tube and a coefficient `q = ±1`, and a self-map `turn` of
the first piece off the knot which is `τ` on the surface and in the tube adds `q` times the
meridian angle to the longitude. -/
structure TwistModel (oM : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M)
    (τ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)) where
  /-- The knot. -/
  knot : Knot.Link (𝓡 3) M 1
  /-- Its tube. -/
  tube : Knot.Tube knot
  /-- The coefficient. -/
  q : ℤ
  /-- The map off the knot. -/
  turn : M → M
  /-- The coefficient is a unit. -/
  q_eq : q = 1 ∨ q = -1
  /-- The tube is positive. -/
  preservesOrientation : tube.PreservesOrientation oM
  /-- The tube lies inside the first piece. -/
  range_subset : range (tube 0) ⊆ interior H₁
  /-- On the surface the map is `τ`. -/
  turn_surface : ∀ x : ↥(H₁ ∩ H₂), turn x = τ x
  /-- The map is continuous off the knot. -/
  continuousOn : ContinuousOn turn (H₁ \ knot.carrier)
  /-- The map is a bijection of the piece off the knot. -/
  bijOn : BijOn turn (H₁ \ knot.carrier) (H₁ \ knot.carrier)
  /-- The map is smooth inside, off the knot. -/
  smooth : ∀ x ∈ interior H₁ \ knot.carrier, ContMDiffAt (𝓡 3) (𝓡 3) ∞ turn x
  /-- The map keeps orientation inside, off the knot. -/
  preservesAt : ∀ x ∈ interior H₁ \ knot.carrier, oM.PreservesAt oM turn x
  /-- The map in the tube. -/
  turn_tube : ∀ t u θ : ℝ, turn (tube 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
    tube 0 (t + (q : ℝ) * θ, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))

/-- The knot is the frontier of the piece `B` of the surface pushed to level `-1/2`, and the
parallel of the tube lies between that level and `-1/4`. -/
structure TwistModel.IsSpanned {oM : Manifold.Orientation (𝓡 3) M}
    {τ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} (D : TwistModel oM H₁ H₂ τ) (c : ↥(H₁ ∩ H₂) × ℝ → M)
    (B : Set ↥(H₁ ∩ H₂)) : Prop where
  /-- The piece is open. -/
  isOpen : IsOpen B
  /-- The piece is connected. -/
  isPathConnected : IsPathConnected B
  /-- The piece is not dense. -/
  closure_ne_univ : closure B ≠ univ
  /-- The knot bounds the pushed piece. -/
  carrier_eq : D.knot.carrier = c '' (frontier B ×ˢ {(-1 / 2 : ℝ)})
  /-- The parallel is above the pushed piece. -/
  parallel_mem : ∀ t, D.tube 0 (t, 1) ∈ c '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (-1 / 4))

end FiniteTypeFoundations.Regluing

end
