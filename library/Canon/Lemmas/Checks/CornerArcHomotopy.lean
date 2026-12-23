/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Skein.ReducedStated

/-!
# Corner arcs that are not homotopic into the boundary

Costantino and Lê (page 54) call an arc of a surface trivial when it is homotopic, with fixed end
points, into the boundary, and a corner arc is a non-trivial arc that cuts off a triangle with one
ideal vertex.  In `Skein.IsOrientedCorner` a corner arc is given by a chart at the ideal vertex, and
non-trivial means that the arc does not cut off a half-disc.  This file shows that the corner arcs
and the bad arcs of the page are corner arcs and bad arcs in this sense.  Conversely an arc that is
homotopic into the boundary cuts off a half-disc, by `Skein.isTrivialArc_of_homotopic_boundary`,
where the half-disc is the image of a topological chart.

## Main statements

* `Checks.exists_homotopic_boundary`: an arc that cuts off a half-disc is homotopic, with fixed end
  points, to a path in the boundary.
* `Checks.isOrientedCorner_of_not_homotopic`: the curve around an ideal vertex is a corner arc when
  it is not homotopic, with fixed end points, to a path in the boundary.
* `Checks.isBadArc_of_not_homotopic`: with the states `-`, `+` it is a bad arc.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S}

/-- **An arc that cuts off a half-disc can be pushed into the boundary.**  Let `ψ` be a chart of
the surface at a boundary point, and let the path `γ` run in the image of the standard curve from a
boundary point to a boundary point.  Then `γ` is homotopic, with fixed end points, to a path in the
boundary. -/
theorem exists_homotopic_boundary (hψ : IsOrientedHalfDisc o ψ) {x y : S}
    (hx : x ∈ I.boundary S) (hy : y ∈ I.boundary S) (γ : Path x y)
    (hγ : range γ ⊆ ψ '' cornerCurve) :
    ∃ ρ : Path x y, (∀ t, ρ t ∈ I.boundary S) ∧ γ.Homotopic ρ := by
  have hsub : cornerCurve ⊆ standardHalfDisc := by
    intro v hv k
    have hv' : 4 * v.1 0 = 1 - v.1 1 ^ 2 := hv
    have h0 : 0 ≤ v.1 0 := v.2
    fin_cases k
    · change |v.1 0| ≤ 3
      rw [abs_of_nonneg h0]
      nlinarith [sq_nonneg (v.1 1)]
    · change |v.1 1| ≤ 3
      exact abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  have hc : ∀ k : Fin 2, Continuous fun v : EuclideanHalfSpace 2 => v.1 k := fun k =>
    (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
  have hK : IsCompact cornerCurve := TwoPunctures.isCompact_standardHalfDisc.of_isClosed_subset
    (isClosed_eq (continuous_const.mul (hc 0)) (continuous_const.sub ((hc 1).pow 2))) hsub
  have : CompactSpace cornerCurve := isCompact_iff_compactSpace.1 hK
  have hemb : Topology.IsEmbedding fun v : cornerCurve => ψ v :=
    ((hψ.1.continuous.comp continuous_subtype_val).isClosedEmbedding fun v w h =>
      Subtype.ext (hψ.2.2.1 (hsub v.2) (hsub w.2) h)).isEmbedding
  -- the path, read in the half-plane
  have hmem : ∀ t, ∃ v : cornerCurve, ψ v = γ t := fun t => by
    obtain ⟨v, hv, e⟩ := hγ (mem_range_self t)
    exact ⟨⟨v, hv⟩, e⟩
  choose σ hσ using hmem
  have hσc : Continuous σ := by
    rw [hemb.continuous_iff]
    exact γ.continuous.congr fun t => (hσ t).symm
  have hzero : ∀ t, γ t ∈ I.boundary S → (σ t).1.1 0 = 0 := fun t ht =>
    (hψ.2.2.2 _).1 (by rwa [hσ t])
  -- the vertical push into the boundary line
  let F : unitInterval × unitInterval → EuclideanHalfSpace 2 := fun p =>
    ⟨!₂[(1 - (p.1 : ℝ)) * (σ p.2).1.1 0, (σ p.2).1.1 1],
      mul_nonneg (sub_nonneg.2 p.1.2.2) (σ p.2).1.2⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have h2 : ∀ k : Fin 2, Continuous fun p : unitInterval × unitInterval => (σ p.2).1.1 k :=
      fun k => (hc k).comp (continuous_subtype_val.comp (hσc.comp continuous_snd))
    fin_cases i
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (h2 0)
    · exact h2 1
  have hF0 : ∀ p, (1 - (p.1 : ℝ)) * (σ p.2).1.1 0 = (σ p.2).1.1 0 → F p = σ p.2 := fun p hp => by
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact hp
    · rfl
  have hend : ∀ s t, γ t ∈ I.boundary S → ψ (F (s, t)) = γ t := fun s t ht => by
    rw [hF0 (s, t) (by rw [hzero t ht, mul_zero]), hσ]
  let ρ : Path x y :=
    { toFun := fun t => ψ (F (1, t))
      continuous_toFun := hψ.1.continuous.comp (hF.comp (by fun_prop))
      source' := by rw [hend 1 0 (by rwa [γ.source]), γ.source]
      target' := by rw [hend 1 1 (by rwa [γ.target]), γ.target] }
  refine ⟨ρ, fun t => (hψ.2.2.2 _).2 ?_, ⟨{
    toFun := fun p => ψ (F p)
    continuous_toFun := hψ.1.continuous.comp hF
    map_zero_left := fun t => ?_
    map_one_left := fun t => rfl
    prop' := fun s t ht => ?_ }⟩⟩
  · show (1 - ((1 : unitInterval) : ℝ)) * (σ t).1.1 0 = 0
    simp
  · show ψ (F (0, t)) = γ t
    rw [hF0 (0, t) (by simp), hσ]
  · refine hend s t ?_
    rcases ht with rfl | rfl
    · rwa [γ.source]
    · rwa [γ.target]

/-- **The corner arcs of the page are corner arcs.**  Let `ψ` be an orientation-preserving chart of
the surface at an ideal vertex, the vertex being the image of the origin, and let the path `γ` run
once through the curve around this vertex, from a boundary point to a boundary point.  If `γ` is
not homotopic, with fixed end points, to a path in the boundary, the curve is a corner arc. -/
theorem isOrientedCorner_of_not_homotopic (h₁ : ContMDiffOn (𝓡∂ 2) I ∞ ψ {0}ᶜ)
    (h₂ : ∀ x ≠ 0, halfPlaneOrientation.PreservesAt o ψ x)
    (h₃ : Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict ψ))
    (h₄ : ∀ x ≠ 0, (ψ x ∈ I.boundary S ↔ x.1 0 = 0)) {x y : S} (hx : x ∈ I.boundary S)
    (hy : y ∈ I.boundary S) (γ : Path x y) (hγ : range γ = ψ '' cornerCurve)
    (hnt : ¬ ∃ ρ : Path x y, (∀ t, ρ t ∈ I.boundary S) ∧ γ.Homotopic ρ) : IsOrientedCorner o ψ := by
  refine ⟨h₁, h₂, h₃, h₄, ?_⟩
  rintro ⟨ψ', hψ', e⟩
  exact hnt (exists_homotopic_boundary hψ' hx hy γ (by rw [hγ, e]))

/-- **The bad arcs of the page are bad arcs.**  Let `γ` be the curve around an ideal vertex of the
surface, not homotopic with fixed end points into the boundary, as before.  A stated tangle with the
vertical ribbon over this curve as its only band is a bad arc when the state is `-` at the first
and `+` at the second end of the curve, run through counterclockwise around the vertex. -/
theorem isBadArc_of_not_homotopic [FiniteDimensional ℝ E] (h₁ : ContMDiffOn (𝓡∂ 2) I ∞ ψ {0}ᶜ)
    (h₂ : ∀ x ≠ 0, halfPlaneOrientation.PreservesAt o ψ x)
    (h₃ : Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict ψ))
    (h₄ : ∀ x ≠ 0, (ψ x ∈ I.boundary S ↔ x.1 0 = 0)) {x y : S} (hx : x ∈ I.boundary S)
    (hy : y ∈ I.boundary S) (γ : Path x y) (hγ : range γ = ψ '' cornerCurve)
    (hnt : ¬ ∃ ρ : Path x y, (∀ t, ρ t ∈ I.boundary S) ∧ γ.Homotopic ρ) {f : ℝ → ℝ}
    (hf : IsHeightChange f) {T : StatedTangle I (I.boundary S) ℤˣ}
    (hT : T.1.1 = Prod.map ψ f '' cornerArc)
    (hT' : T.1.2 = addEnds (fun _ => ∅) (Prod.map ψ f '' cornerStart) (Prod.map ψ f '' cornerEnd)
      (-1) 1) : T.IsBadArc o :=
  ⟨T, ⟨ψ, f, isOrientedCorner_of_not_homotopic h₁ h₂ h₃ h₄ hx hy γ hγ hnt, hf, hT, hT'⟩, rfl⟩

end Checks
