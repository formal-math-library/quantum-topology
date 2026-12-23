import Canon.Knot.StateSurface.Proofs.Injective.Regions

/-!
# The discs at the ends of the bands

Each end of a band of a drawing is a corner segment, and a corner segment is on the rim of one
disc.

## Main results

* `SkeinStructure.StateSurface.Drawing.exists_isEndDisc`
-/

noncomputable section

open Set
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint)

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}

/-- The first band coordinate of an end of a band: the end `true` is between the slots `0` and
`1`, the end `false` between the slots `2` and `3`. -/
def endCoord (σ : Bool) : ℝ := if σ then 1 else -1

/-- A function that tells the disc at each end of each band. -/
def IsEndDisc (d : Drawing L F V) (e : Fin C.numCrossings → Bool → Fin d.numDiscs) : Prop :=
  ∀ c σ, ∀ u ∈ Icc (0 : ℝ) 1, d.bandPoint c (endCoord σ, u) ∈ range (d.disc (e c σ))

variable (d : Drawing L F V)

/-- The point of a band is continuous in its coordinates. -/
theorem continuous_bandPoint (c : Fin C.numCrossings) : Continuous (d.bandPoint c) := by
  have := d.continuous_box c
  have := d.continuous_hi c
  have := d.continuous_lo c
  unfold bandPoint bandBase
  fun_prop

/-- At an end a band is on the rim of a disc. -/
theorem exists_bandPoint_mem_disc (c : Fin C.numCrossings) (σ : Bool) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : ∃ j, d.bandPoint c (endCoord σ, u) ∈ range (d.disc j) := by
  have h0 : d.hi c (endCoord σ) = 0 ∧ d.lo c (-endCoord σ) = 0 := by
    cases σ <;> constructor <;> simp [endCoord, d.hi_end, d.lo_end]
  have hmem : d.bandPoint c (endCoord σ, u) ∈
      ⋃ j, d.disc j '' {z | ‖(z : ℂ)‖ = 1} := by
    refine d.rims.symm.subset ⟨d.box c (bandBase (endCoord σ) u), Or.inr (mem_iUnion.2
      ⟨c, _, ⟨endCoord σ, u, ?_, hu, rfl⟩, rfl⟩), ?_⟩
    · cases σ <;> simp [endCoord]
    · simp [bandPoint, h0]
  obtain ⟨j, z, -, hz⟩ := mem_iUnion.1 hmem
  exact ⟨j, z, hz⟩

/-- There is a function that tells the disc at each end of each band. -/
theorem exists_isEndDisc : ∃ e, d.IsEndDisc e := by
  choose e he using fun c σ =>
    d.exists_bandPoint_mem_disc c σ (u := 0) ⟨le_rfl, zero_le_one⟩
  refine ⟨e, fun c σ u hu => ?_⟩
  have hcont : Continuous fun v => d.bandPoint c (endCoord σ, v) :=
    (d.continuous_bandPoint c).comp (by fun_prop)
  -- the segment is connected and the discs are disjoint and closed
  have hclosed : ∀ j, IsClosed ((fun v => d.bandPoint c (endCoord σ, v)) ⁻¹' range (d.disc j)) :=
    fun j => (isCompact_range (d.isEmbedding_disc j).continuous).isClosed.preimage hcont
  by_contra hn
  obtain ⟨v, -, h1, h2⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    _ (⋃ j ∈ {j | j ≠ e c σ}, (fun v => d.bandPoint c (endCoord σ, v)) ⁻¹' range (d.disc j))
    (hclosed (e c σ)) ((toFinite _).isClosed_biUnion fun j _ => hclosed j)
    (fun v hv => by
      obtain ⟨j, hj⟩ := d.exists_bandPoint_mem_disc c σ hv
      by_cases hje : j = e c σ
      exacts [Or.inl (hje ▸ hj), Or.inr (mem_biUnion hje hj)])
    ⟨0, ⟨le_rfl, zero_le_one⟩, he c σ⟩ ⟨u, hu, by
      obtain ⟨j, hj⟩ := d.exists_bandPoint_mem_disc c σ hu
      exact mem_biUnion (show j ≠ e c σ from fun h => hn (h ▸ hj)) hj⟩
  obtain ⟨j, hj, hv⟩ := mem_iUnion₂.1 h2
  exact disjoint_left.1 (d.disjoint_disc hj) hv h1

end SkeinStructure.StateSurface.Drawing
