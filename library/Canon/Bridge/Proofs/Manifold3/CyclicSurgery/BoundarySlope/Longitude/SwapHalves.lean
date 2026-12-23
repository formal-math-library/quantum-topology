/-
The two halves seen from the second piece.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HandleAddition
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.SwapPosition

/-!
# The two halves seen from the second piece

With the pieces exchanged the two circles trade their numbers and the capped halves are the same
sets.  A half with the group of a piece gives a capped half injective in the stage of that piece.

## Main results

* `CyclicSurgery.Split.CircleHalves.swapped`, `capped_swap`
* `CyclicSurgery.Split.CircleHalves.injective_map_capped_stage_of_bijective`
-/

open Set Function Metric Topology Real FundamentalGroup
open scoped NNReal

noncomputable section

namespace CyclicSurgery.Split.CircleHalves

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
  {S : Split M} {Fa Fb : Set M} {a b : ℕ} (h : S.CircleHalves Fa Fb a b)

include h

theorem subset_pieceOne : Fa ⊆ S.pieceOne := h.subset_left.trans inter_subset_left

/-- The circles in the exchanged split. -/
theorem circle_swap : S.swap.circle b = S.circle a := by
  rcases h.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [S.swap_circle, show 2 + 1 = 1 + 2 * S.num by rw [h.num_eq], S.circle_add_two_mul_num]
  · exact S.swap_circle 1

/-- The halves in the exchanged split. -/
theorem swapped : S.swap.CircleHalves Fa Fb b a where
  num_eq := h.num_eq
  ends := h.ends.symm.imp And.symm And.symm
  union_eq := by rw [S.swap_surface]; exact h.union_eq
  disjoint := h.disjoint
  isClosed_left := h.isClosed_left
  isClosed_right := h.isClosed_right
  isPathConnected_left := h.isPathConnected_left
  isPathConnected_right := h.isPathConnected_right
  circle_left u := by rw [h.circle_swap]; exact h.circle_left u
  circle_right u := by rw [h.symm.circle_swap]; exact h.circle_right u

/-- The exchanged position gives the same capped half. -/
theorem capped_swap {P : TubedPosition W} (E : P.SolidParam) (hnum : P.num = S.num) {j : M → W} :
    capped (Fa := Fa) (a := b) E.swap (j := j) = capped (Fa := Fa) (a := a) E (j := j) := by
  have e : angle (a := b) (P := P.swap) * Circle.exp (π / P.num) = angle (a := a) (P := P) := by
    show Circle.exp (π * b / P.num) * _ = Circle.exp (π * a / P.num)
    rw [← Circle.exp_add, hnum, h.num_eq, Nat.cast_one, div_one, div_one, div_one]
    rcases h.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Circle.exp_eq_exp.2 ⟨1, ?_⟩
      push_cast
      ring
    · refine congrArg Circle.exp ?_
      push_cast
      ring
  rw [capped, capped, ← e]
  refine congrArg (j '' Fa ∪ ·) (ext fun y => ⟨?_, ?_⟩)
  · rintro ⟨⟨z, θ⟩, ⟨hz, rfl : θ = _⟩, rfl⟩
    exact ⟨(z, angle (a := b) (P := P.swap) * Circle.exp (π / P.num)),
      ⟨hz, mem_singleton _⟩, rfl⟩
  · rintro ⟨⟨z, θ⟩, ⟨hz, rfl : θ = _⟩, rfl⟩
    exact ⟨(z, angle (a := b) (P := P.swap)), ⟨hz, mem_singleton _⟩, rfl⟩

/-- **A half with the group of the piece.** Capped it is injective in the stage of the piece. -/
theorem injective_map_capped_stage_of_bijective [CompactSpace M] [T2Space W]
    [SecondCountableTopology W] {P : TubedPosition W}
    (E : P.SolidParam) (hnum : P.num = S.num) {j : M → W} (hj : IsEmbedding j)
    (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))
    (hsurf : P.surface = j '' S.surface) (hW : Canon.manifoldInterior 3 W = univ)
    (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
      ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
    (hone : P.pieceOne = j '' S.pieceOne) (h₁ : IsPathConnected S.pieceOne)
    (hbij : Bijective (FundamentalGroup.map
      (⟨Set.inclusion h.subset_pieceOne, continuous_inclusion _⟩ : C(Fa, S.pieceOne)) h.base))
    (i : C(capped (Fa := Fa) (a := a) E (j := j), E.stage (negAngles P.num)))
    (hi : ∀ y, (i y : W) = y) :
    Injective (FundamentalGroup.map i (toCapped (a := a) E hj h.base)) := by
  let f : C(Fa, S.pieceOne) := ⟨Set.inclusion h.subset_pieceOne, continuous_inclusion _⟩
  let k : C(S.pieceOne, E.stage (negAngles P.num)) :=
    ⟨fun z => ⟨j z, E.pieceOne_subset_stage (hone ▸ mem_image_of_mem j z.2)⟩,
      (hj.continuous.comp continuous_subtype_val).subtype_mk _⟩
  rw [injective_iff_map_eq_one]
  intro c hc
  obtain ⟨c, rfl⟩ := h.surjective_map_capped E hnum hj hpos hsurf hW hflat c
  have hik : i.comp (toCapped (a := a) E hj (Fa := Fa)) = k.comp f :=
    ContinuousMap.ext fun y => Subtype.ext (hi _)
  have hmem : FundamentalGroup.map f h.base c ∈ (FundamentalGroup.map k (f h.base)).ker := by
    rw [MonoidHom.mem_ker, ← FundamentalGroup.map_comp_apply]
    rw [← FundamentalGroup.map_comp_apply] at hc
    have key : ∀ g : C(Fa, _), g = k.comp f → FundamentalGroup.map g h.base c = 1 →
        FundamentalGroup.map (k.comp f) h.base c = 1 := by rintro _ rfl h'; exact h'
    exact key _ hik hc
  have hle := h.ker_map_fullStage_le E hnum hj hpos hone h₁ k (fun _ => rfl) hmem
  rw [← FundamentalGroup.map_comp_apply] at hle
  have hle' : FundamentalGroup.map f h.base c ∈
      (Subgroup.normalClosure {h.boundary}).map (FundamentalGroup.map f h.base) := by
    rw [Subgroup.map_normalClosure _ _ hbij.2, image_singleton]
    exact hle
  obtain ⟨c', hc', e⟩ := hle'
  rw [hbij.1 e] at hc'
  refine MonoidHom.mem_ker.1 (Subgroup.normalClosure_le_normal ?_ hc')
  rintro _ rfl
  exact h.map_toCapped_boundary E hnum hj hpos hsurf

end CyclicSurgery.Split.CircleHalves

end
