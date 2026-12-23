import Canon.CobordismLow.DimensionOne.Proofs.Open.Member
import Canon.CobordismLow.DimensionOne.Proofs.Open.Precedence

/-!
# The curve through a point of an open member

In a family without compact pieces the arc through a point of a member, parametrised by the line,
is a member curve: it contains every path of the framing through its points.

## Main results

* `CobordismLow.DimensionOne.IsFramingPath.mem_and_eq`: a path which meets an arc lies on it.
* `CobordismLow.DimensionOne.exists_isMemberCurve`: the curve through a point.
-/

open Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} {σ : BordismFamily 1 m k a.len}
  {φ : Framing σ.total} {s : Canon.TopologicalSimplex a.len}

/-- A path of the framing on a segment which meets an arc, on which compact parts of the member
come back to compact sets of times, lies on it with the same flow times up to translation. -/
theorem IsFramingPath.mem_and_eq {I : Set ℝ} {γ δ : ℝ → Canon.Bordism.Ambient 1} {c d : ℝ}
    (hI : IsOpen I) (hI' : IsPreconnected I) (hγ : IsFramingPath φ s γ I)
    (hprop : ∀ C ⊆ memberAt σ s, IsCompact C → IsCompact (I ∩ γ ⁻¹' C))
    (hδ : IsFramingPath φ s δ (Icc c d)) {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Icc c d) (hy₀ : y₀ ∈ I)
    (he : δ x₀ = γ y₀) {x : ℝ} (hx : x ∈ Icc c d) :
    x + (y₀ - x₀) ∈ I ∧ δ x = γ (x + (y₀ - x₀)) := by
  set e := y₀ - x₀ with he'
  set X := Icc c d ∩ (fun z => z + e) ⁻¹' I with hXdef
  have hshift : Continuous fun z : ℝ => z + e := continuous_id.add continuous_const
  have hXc : IsPreconnected X := by
    refine OrdConnected.isPreconnected (ordConnected_Icc.inter ⟨fun u hu v hv w hw => ?_⟩)
    exact hI'.ordConnected.out hu hv ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hx₀X : x₀ ∈ X := ⟨hx₀, by simpa [e] using hy₀⟩
  have heq : EqOn δ (fun z => γ (z + e)) X :=
    (hδ.mono inter_subset_left).eqOn ((hγ.comp_add e).mono inter_subset_right) hXc hx₀X
      (by simpa [e] using he)
  -- the flow times of the segment in the arc form a closed set
  have hC : IsCompact (δ '' Icc c d) := isCompact_Icc.image_of_continuousOn hδ.continuousOn
  have hCM : δ '' Icc c d ⊆ memberAt σ s := by
    rintro _ ⟨z, hz, rfl⟩
    exact hδ.mem hz
  have hXe : X = Icc c d ∩ (fun z => z + e) ⁻¹' (I ∩ γ ⁻¹' (δ '' Icc c d)) :=
    Subset.antisymm (fun z hz => ⟨hz.1, hz.2, z, hz.1, heq hz⟩) fun z hz => ⟨hz.1, hz.2.1⟩
  have hcl : IsClosed X := hXe ▸
    isClosed_Icc.inter ((hprop _ hCM hC).isClosed.preimage hshift)
  have hall : Icc c d ⊆ X := by
    have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Icc (a := c) (b := d))
    have huniv : (Subtype.val ⁻¹' X : Set (Icc c d)) = univ := by
      refine IsClopen.eq_univ ⟨hcl.preimage continuous_subtype_val, ?_⟩ ⟨⟨x₀, hx₀⟩, hx₀X⟩
      have h' : (Subtype.val ⁻¹' X : Set (Icc c d)) = Subtype.val ⁻¹' ((fun z => z + e) ⁻¹' I) :=
        Set.ext fun z => and_iff_right z.2
      rw [h']
      exact (hI.preimage hshift).preimage continuous_subtype_val
    exact fun z hz => (huniv.symm.subset (mem_univ (⟨z, hz⟩ : Icc c d)) :)
  exact ⟨(hall hx).2, heq (hall hx)⟩

/-- Through each point of a member of a family without compact pieces there is a member curve. -/
theorem exists_isMemberCurve (hσ : HasNoCompactPiece σ) {e : Canon.Bordism.Ambient 1}
    (he : (e, s) ∈ σ.total) : ∃ C x, IsMemberCurve σ φ s C ∧ C x = e := by
  obtain ⟨I, γ, hI, hI', h0, hγ0, hγ, -, -, hinj, hprop⟩ :=
      exists_arc φ hσ (show e ∈ memberAt σ s from he)
  obtain ⟨θ, hm, hc, hrange⟩ := exists_strictMono_range_eq hI hI' ⟨0, h0⟩
  obtain ⟨x₀, hx₀⟩ : (0 : ℝ) ∈ range θ := hrange.symm ▸ h0
  have hθ : ∀ y, θ y ∈ I := fun y => hrange ▸ mem_range_self y
  have hd : ∀ y (hy : y ∈ I),
      HasDerivAt (fun z => (γ z).2 0) ((φ.vec ⟨(γ y, s), hγ.mem hy⟩ 0).2 0) y :=
    fun y hy => (hγ.hasDerivWithinAt_time hy).hasDerivAt (hI.mem_nhds hy)
  -- a flow through a point of the arc is a translate of the arc
  have hflow : ∀ {δ : ℝ → Canon.Bordism.Ambient 1} {c d : ℝ}, IsFramingPath φ s δ (Icc c d) →
      ∀ {x₁ y₁}, x₁ ∈ Icc c d → δ x₁ = γ (θ y₁) → ∀ x ∈ Icc c d,
        ∃ y, θ y = x + (θ y₁ - x₁) ∧ γ (θ y) = δ x := by
    intro δ c d hδ x₁ y₁ hx₁ he x hx
    obtain ⟨h₁, h₂⟩ := hγ.mem_and_eq hI hI' hprop hδ hx₁ (hθ y₁) he hx
    obtain ⟨y, hy⟩ : x + (θ y₁ - x₁) ∈ range θ := hrange.symm ▸ h₁
    exact ⟨y, hy, by rw [hy, h₂]⟩
  refine ⟨fun y => γ (θ y), x₀, ⟨fun y z h => hm.injective (hinj (hθ y) (hθ z) h),
    fun y => hγ.mem (hθ y),
    isTimeCurve_arc σ φ s hm hc hrange (fun y hy => hγ.mem hy) hd hprop, fun y j hj => ?_,
    fun {y z} hyz => ⟨γ, θ y, θ z, hm hyz, hγ.mono (hI'.ordConnected.out (hθ y) (hθ z)), rfl, rfl⟩,
    ?_, ?_⟩, ?_⟩
  · exact increasesAt_arc_iff σ φ s hm hc (fun y hy => hγ.mem hy) hd (hθ y) hj
  · rintro y e' ⟨δ, c, d, hcd, hδ, hδc, rfl⟩
    obtain ⟨z, hz, hz'⟩ := hflow hδ (left_mem_Icc.2 hcd.le) hδc d (right_mem_Icc.2 hcd.le)
    exact ⟨z, hm.lt_iff_lt.1 (by rw [hz]; linarith), hz'⟩
  · rintro y e' ⟨δ, c, d, hcd, hδ, rfl, hδd⟩
    obtain ⟨z, hz, hz'⟩ := hflow hδ (right_mem_Icc.2 hcd.le) hδd c (left_mem_Icc.2 hcd.le)
    exact ⟨z, hm.lt_iff_lt.1 (by rw [hz]; linarith), hz'⟩
  · change γ (θ x₀) = e
    rw [hx₀, hγ0]

/-- In a family without compact pieces the crossings with their precedence form a precedence. -/
theorem HasNoCompactPiece.isPrecedence (hσ : HasNoCompactPiece σ) :
    Lists.IsPrecedence (crossingPts σ φ s) (crossingLab σ s) (Before σ φ s) :=
  isPrecedence_before fun _ hp => exists_isMemberCurve hσ hp.1

end CobordismLow.DimensionOne
