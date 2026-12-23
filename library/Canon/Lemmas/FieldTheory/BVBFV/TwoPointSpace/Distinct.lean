/-
The pairs of distinct points in the two-point space of a manifold with boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Normalise
import Canon.Lemmas.Manifold.CornerGluing.Maps
import Canon.Lemmas.Manifold.DiffeomorphOfInverse

/-!
# The pairs of distinct points in the two-point space

The points of the two-point space over the pairs of distinct points form a dense open part, and the
blow-down map is a diffeomorphism from it onto the pairs of distinct points.

## Main results

* `BVBFV.TwoPointPiece.glued_of_pair_eq`: two pieces are glued at the pairs of distinct points.
* `BVBFV.TwoPointSpace.dense_blowDown_preimage`: the dense part.
* `BVBFV.TwoPointSpace.exists_diffeomorph_blowDown`: the diffeomorphism.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace BVBFV

universe u

variable {n : ℕ}

/-- The coordinates of two points in a piece of distinct points. -/
def apartCoordinates (c : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    PairCoordinates n :=
  (WithLp.toLp 2 fun j => v.1 j.succ,
    WithLp.toLp 2 (Fin.cons (v.1 0) (Fin.cons (v.2 0) fun j => v.2 j.succ + c)))

theorem contDiff_apartCoordinates (c : ℝ) : ContDiff ℝ ∞ (apartCoordinates (n := n) c) := by
  refine ContDiff.prodMk (contDiff_euclidean.2 fun j => by fun_prop)
    (contDiff_euclidean.2 fun j => ?_)
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp only [Fin.cons_zero]
    fun_prop
  · simp only [Fin.cons_succ, Fin.cons_zero]
    fun_prop
  · simp only [Fin.cons_succ]
    fun_prop

theorem apartCoordinates_mem_range {c : ℝ}
    {v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hv : v ∈ range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))) (hc : ∀ j : Fin n, 0 < v.2 j.succ + c) :
    apartCoordinates c v ∈ range (twoPointModel n) := by
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace] at hv
  exact ⟨(_, ⟨_, Fin.cases hv.1 (Fin.cases hv.2 fun j => (hc j).le)⟩), rfl⟩

namespace TwoPointPiece

variable {M : Type u}

theorem coords_apartCoordinates (x₀ y₀ : M) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    (apart x₀ y₀ c).coords (apartCoordinates c v) = v := by
  refine Prod.ext (PiLp.ext fun j => ?_) (PiLp.ext fun j => ?_)
  · refine Fin.cases ?_ (fun j => ?_) j <;> simp [coords, apartCoordinates]
  · refine Fin.cases ?_ (fun j => ?_) j <;> simp [coords, apartCoordinates]

theorem apartCoordinates_coords (x₀ y₀ : M) (c : ℝ) (x : PairCoordinates n) :
    apartCoordinates c ((apart x₀ y₀ c).coords x) = x := by
  refine Prod.ext (PiLp.ext fun j => ?_) (PiLp.ext fun j => ?_)
  · simp [coords, apartCoordinates]
  · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
      simp [coords, apartCoordinates]

variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- Distinct points lie in a piece. -/
theorem exists_pair_eq {z : M × M} (hz : z.1 ≠ z.2) :
    ∃ (i : TwoPointPiece M n), ∃ x ∈ i.core, i.pair x = z := by
  set φ := extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z
  set c : ℝ := 1 + ‖(φ z).2‖ with hc
  have hpos (j : Fin n) : 0 < (φ z).2 j.succ + c := by
    have h1 := PiLp.norm_apply_le (φ z).2 j.succ
    rw [Real.norm_eq_abs, abs_le] at h1
    linarith [h1.1]
  obtain ⟨x, hx⟩ := apartCoordinates_mem_range (extChartAt_target_subset_range z
    (φ.map_source (mem_extChartAt_source z))) hpos
  have hxc : (apart z.1 z.2 c).coords (twoPointModel n x) = φ z := by
    rw [hx, coords_apartCoordinates]
  have hpair : (apart z.1 z.2 c).pair x = z := by
    show φ.symm ((apart z.1 z.2 c).coords (twoPointModel n x)) = z
    rw [hxc, φ.left_inv (mem_extChartAt_source z)]
  refine ⟨apart z.1 z.2 c, x, ⟨⟨fun j hj => ?_, ?_, ?_⟩, ?_⟩, hpair⟩
  · show 0 < (twoPointModel n x).2 j
    rw [hx]
    revert hj
    refine Fin.cases (fun h => ?_) (fun j => Fin.cases (fun h => ?_) (fun j _ => ?_) j) j
    · exact absurd (Or.inl rfl) h
    · exact absurd (Or.inr rfl) h
    · exact hpos j
  · have h1 := φ.map_source (mem_extChartAt_source z)
    rw [extChartAt_target] at h1
    show ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).symm
      ((apart z.1 z.2 c).coords (twoPointModel n x)) ∈ _
    rw [hxc]
    exact h1.1
  · show ((apart z.1 z.2 c).pair x).1 ≠ _
    rw [hpair]
    exact hz
  · rw [hpair]
    exact hz

variable [T2Space M] [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- A smooth inverse of the coordinates of two points gives one of the map of a piece to the pairs
of points. -/
theorem exists_inverse_of {i : TwoPointPiece M n} {x : TwoPointModel n} (hx : x ∈ i.domain)
    {S : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → PairCoordinates n}
    (hS : ∀ᶠ v in 𝓝[range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))] (i.coords (twoPointModel n x)),
      ContDiffAt ℝ ∞ S v ∧ S v ∈ range (twoPointModel n) ∧ i.coords (S v) = v)
    (hSx : S (i.coords (twoPointModel n x)) = twoPointModel n x) :
    ∃ σ : M × M → TwoPointModel n, ∀ᶠ y in 𝓝 (i.pair x),
      ContMDiffAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (twoPointModel n) ∞ σ y ∧
        σ y ∈ i.domain ∧ i.pair (σ y) = y := by
  set φ := extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) i.center with hφ
  have hxt : i.coords (twoPointModel n x) ∈ φ.target := by
    rw [hφ, extChartAt_target]
    exact ⟨hx.2.1, coords_mem_range hx⟩
  have hxy : φ (i.pair x) = i.coords (twoPointModel n x) := φ.right_inv hxt
  have hys : i.pair x ∈ φ.source := φ.map_target hxt
  have hφc : Tendsto φ (𝓝 (i.pair x))
      (𝓝[range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))] (i.coords (twoPointModel n x))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hxy ▸ continuousAt_extChartAt' hys, ?_⟩
    exact Eventually.of_forall fun y => mem_range_self _
  set σ : M × M → TwoPointModel n := fun y => (twoPointModel n).symm (S (φ y)) with hσ
  have hev := (hφc.eventually hS).and (extChartAt_source_mem_nhds' hys)
  have hsm : ∀ᶠ y in 𝓝 (i.pair x),
      ContMDiffAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (twoPointModel n) ∞ σ y := by
    filter_upwards [hev.eventually_nhds] with y hy
    obtain ⟨⟨h1, h2, -⟩, h3⟩ := hy.self_of_nhds
    rw [extChartAt_source] at h3
    exact (((twoPointModel n).contMDiffOn_symm _ h2).comp (t := range (twoPointModel n)) y
      (h1.contMDiffAt.comp y (contMDiffAt_extChartAt' h3)).contMDiffWithinAt
        (mapsTo_preimage _ _)).contMDiffAt (hy.mono fun _ h => h.1.2.1)
  have hσx : σ (i.pair x) = x := by
    show (twoPointModel n).symm (S (φ (i.pair x))) = x
    rw [hxy, hSx, (twoPointModel n).left_inv]
  have hdom : ∀ᶠ y in 𝓝 (i.pair x), σ y ∈ i.domain :=
    hsm.self_of_nhds.continuousAt.eventually (i.isOpen_domain.mem_nhds (by rw [hσx]; exact hx))
  refine ⟨σ, ?_⟩
  filter_upwards [hev, hsm, hdom] with y hy h1 h2
  refine ⟨h1, h2, ?_⟩
  show φ.symm (i.coords (twoPointModel n (σ y))) = y
  rw [show twoPointModel n (σ y) = S (φ y) from (twoPointModel n).right_inv hy.1.2.1, hy.1.2.2,
    φ.left_inv hy.2]

/-- **Near a pair of distinct points their coordinates in a piece depend smoothly on them.** -/
theorem exists_inverse (i : TwoPointPiece M n) {x : TwoPointModel n} (hx : x ∈ i.core) :
    ∃ σ : M × M → TwoPointModel n, ∀ᶠ y in 𝓝 (i.pair x),
      ContMDiffAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (twoPointModel n) ∞ σ y ∧
        σ y ∈ i.domain ∧ i.pair (σ y) = y := by
  by_cases hi : i.IsBlowUp
  · set c := i.toNearby (twoPointModel n x) with hc
    set q := i.coords (twoPointModel n x) with hq
    obtain ⟨hcs, hcn⟩ := toNearby_mem hi hx.1
    have hcq : nearbyPairMap c = q := i.nearbyPairMap_toNearby _
    have hqne : q.1 ≠ q.2 := (pair_fst_ne_snd_iff (by cases i <;> first | exact hi.elim | rfl)
      hx.1).1 hx.2
    have h0 : c.2.1 * c.2.2.2.1 ≠ 0 := fun h => hqne (by
      rw [← hcq]
      exact (nearbyPairMap_fst_eq_snd_iff hcs.2.2.1).2 h)
    have hpos : 0 < c.2.1 ∧ 0 < c.2.2.2.1 :=
      ⟨lt_of_le_of_ne hcs.1 (left_ne_zero_of_mul h0).symm,
        lt_of_le_of_ne hcs.2.1 (right_ne_zero_of_mul h0).symm⟩
    have hres : IsRescaled c (pairLift q) := isRescaled_of_nearbyPairMap_eq hpos.1 hpos.2 one_pos
      one_pos (by rw [nearbyPairMap_pairLift, hcq])
    obtain ⟨h1, h2⟩ := i.ofNearby_eq_of_isRescaled hres hcn
    have hl : ContDiff ℝ ∞ (pairLift (n := n)) :=
      ((horizontalProj n).contDiff.comp contDiff_fst).prodMk (contDiff_const.prodMk
        (ContDiff.prodMk (by fun_prop) (contDiff_const.prodMk (contDiff_snd.sub contDiff_fst))))
    refine exists_inverse_of hx.1 (S := fun v => i.ofNearby (pairLift v)) ?_
      (h2.trans (i.ofNearby_toNearby _))
    have hev : ∀ᶠ v in 𝓝 q, pairLift v ∈ i.nearbySet ∧ v.1 ≠ v.2 :=
      (hl.continuous.continuousAt.eventually (i.isOpen_nearbySet.mem_nhds h1)).and
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hqne)
    have hqt : q ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) i.center).target := by
      rw [extChartAt_target]
      exact ⟨hx.1.2.1, coords_mem_range hx.1⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin,
      extChartAt_target_mem_nhdsWithin_of_mem hqt] with v hv hvr hvt
    rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace] at hvr
    have hvs : pairLift v ∈ nearbyScales n := by
      refine ⟨zero_le_one, zero_le_one, sub_ne_zero.2 hv.2.symm, ?_, ?_, Or.inr one_pos⟩
      · simpa [pairLift] using hvr.1
      · simpa [pairLift] using hvr.2
    obtain ⟨y, -, hy, -⟩ := i.exists_mem_domain hv.1 hvs (by rwa [nearbyPairMap_pairLift])
      (Or.inl hi)
    refine ⟨?_, ⟨y, hy⟩, (i.coords_ofNearby hv.1.1).trans (nearbyPairMap_pairLift v)⟩
    exact (i.contDiffOn_ofNearby.contDiffAt (i.isOpen_normalSet.mem_nhds hv.1.1)).comp v
      hl.contDiffAt
  · cases i with
    | boundary => exact absurd trivial hi
    | diagonal => exact absurd trivial hi
    | apart x₀ y₀ c =>
      refine exists_inverse_of hx.1 (S := apartCoordinates c) ?_ (apartCoordinates_coords x₀ y₀ c _)
      have hev : ∀ᶠ v in 𝓝 ((apart x₀ y₀ c).coords (twoPointModel n x)),
          ∀ j : Fin n, 0 < v.2 j.succ + c := by
        refine eventually_all.2 fun j => ?_
        have hj : 0 < ((apart x₀ y₀ c).coords (twoPointModel n x)).2 j.succ + c := by
          have : 0 < (twoPointModel n x).2 j.succ.succ :=
            hx.1.1 _ (by simp [active, Fin.ext_iff])
          simpa [coords] using this
        exact (isOpen_lt continuous_const (by fun_prop)).mem_nhds hj
      filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with v hv hvr
      exact ⟨(contDiff_apartCoordinates c).contDiffAt, apartCoordinates_mem_range hvr hv,
        coords_apartCoordinates x₀ y₀ c v⟩

/-- **Two pieces are glued at the pairs of distinct points.** -/
theorem glued_of_pair_eq {i j : TwoPointPiece M n} {z : TwoPointModel n} (hz : z ∈ i.core)
    {w : TwoPointModel n} (hw : w ∈ j.domain) (h : i.pair z = j.pair w) :
    (twoPointPieces n M).Glued (twoPointModel n) ⟨i, z, hz.1⟩ ⟨j, w, hw⟩ :=
  Manifold.GluingPieces.glued_of_param_eq (P := twoPointPieces n M) (D := {z | z.1 ≠ z.2})
    (z := ⟨z, hz.1⟩) (w := ⟨w, hw⟩) contMDiffOn_pair
    (fun _ _ hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩) (fun i _ _ hx => i.exists_inverse hx) hz h

end TwoPointPiece

namespace TwoPointSpace

variable (n) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [T2Space M] [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- The points over the pairs of distinct points are dense. -/
theorem dense_blowDown_preimage : Dense (blowDown n M ⁻¹' {z | z.1 ≠ z.2}) :=
  Manifold.GluingPieces.dense_desc_preimage _ fun _ _ _ h => h.2

/-- Over a pair of distinct points there is one point. -/
theorem injOn_blowDown : InjOn (blowDown n M) (blowDown n M ⁻¹' {z | z.1 ≠ z.2}) := by
  intro x hx y _ hxy
  obtain ⟨i, z, rfl⟩ := Manifold.GluingPieces.exists_incl_eq x
  obtain ⟨j, w, rfl⟩ := Manifold.GluingPieces.exists_incl_eq y
  exact Manifold.GluingPieces.incl_eq_incl_iff.2
    (TwoPointPiece.glued_of_pair_eq ⟨z.2, hx⟩ w.2 hxy)

variable {n M}

/-- The blow-down map has smooth local inverses over the pairs of distinct points. -/
theorem exists_blowDown_inverse {z : M × M} (hz : z.1 ≠ z.2) :
    ∃ ℓ : M × M → TwoPointSpace n M, ∀ᶠ y in 𝓝 z,
      ContMDiffAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (twoPointModel n) ∞ ℓ y ∧
        blowDown n M (ℓ y) = y := by
  obtain ⟨i, x, hx, rfl⟩ := TwoPointPiece.exists_pair_eq (n := n) hz
  obtain ⟨σ, hσ⟩ := i.exists_inverse hx
  exact Manifold.GluingPieces.exists_desc_inverse _ (i := i) hσ

variable (n M)

/-- **Over the pairs of distinct points the blow-down map is a diffeomorphism.** -/
theorem exists_diffeomorph_blowDown {D : Opens (M × M)} (hD : ∀ z, z ∈ D ↔ z.1 ≠ z.2) :
    ∃ Φ : (⟨blowDown n M ⁻¹' D, D.isOpen.preimage (contMDiff_blowDown n M).continuous⟩ :
        Opens (TwoPointSpace n M)) ≃ₘ⟮twoPointModel n, (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))⟯ D,
      ∀ x, (Φ x : M × M) = blowDown n M x :=
  Manifold.exists_diffeomorph_of_inverse (contMDiff_blowDown n M)
    ((injOn_blowDown n M).mono fun _ hx => (hD _).1 hx)
    fun z hz => exists_blowDown_inverse ((hD z).1 hz)

end TwoPointSpace

end BVBFV
