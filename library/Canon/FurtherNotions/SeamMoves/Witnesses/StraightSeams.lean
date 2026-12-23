/-
Seams in the lower half of a pair of pants are straight up to isotopy.
-/
import Canon.Lemmas.FurtherTheory.PantsTriangle.Segments
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CirclePoints
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Change

/-!
# Seams in the lower half

A chart of a pair of pants of a marking by straight triangles may show the seams as any arcs in the
closed lower half.  An isotopy of the pair of pants makes them straight.

## Main result

* `FurtherNotions.SeamMoves.exists_isotopy_standardSeams`: the isotopy.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar FurtherTheory
open BordismPresentation (openHoledDisc_subset isOpen_openHoledDisc isCompact_holedDisc)
open BordismPresentation.PantsParity (range_corner range_edge triangle_subset)
open BordismPresentation.SeamOrientation (corner edge edge_subset)
open BordismPresentation.Markings (IsIsotopy exists_pushHomeo_of_isOpen mem_open_of_apply_mem
  eq_connectedComponentIn_of_mem isPantsSeams_subset)
open FurtherNotions.LegoGraph

noncomputable section

namespace FurtherNotions.SeamMoves

/-- A homeomorphism of the plane moves the closed lower half of the open pair of pants into the open
lower half.  It is isotopic to the identity through maps which fix everything off the open pair of
pants. -/
theorem exists_lowering : ∃ T : ℂ ≃ₜ ℂ,
    Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc 2 pantsHoles)ᶜ) T 1 ∧
      ∀ z ∈ openHoledDisc 2 pantsHoles, z.im ≤ 0 → (T z).im < 0 := by
  set O := openHoledDisc 2 pantsHoles
  have hO : (Oᶜ).Nonempty := ⟨2, fun h => by simpa [O] using h.1⟩
  let f : ℝ → ℂ → ℂ := fun t z => z - (t / 2 * infDist z Oᶜ : ℝ) * Complex.I
  have happ : ∀ t : unitInterval, ApproximatesLinearOn (f t)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ (1 / 2) := by
    intro t z _ w _
    have h : f t z - f t w - (z - w) =
        -((t / 2 * (infDist z Oᶜ - infDist w Oᶜ) : ℝ) * Complex.I) := by
      simp only [f]
      push_cast
      ring
    have hl := (lipschitz_infDist_pt Oᶜ).dist_le_mul z w
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at hl
    change ‖f t z - f t w - (z - w)‖ ≤ _
    rw [h, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by have := t.2.1; positivity)]
    simpa using mul_le_mul (show (t : ℝ) / 2 ≤ 1 / 2 by linarith [t.2.2]) hl (abs_nonneg _)
      (by norm_num)
  let T : unitInterval → ℂ ≃ₜ ℂ := fun t => (happ t).toHomeomorph _ (.inr (by
    have h : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 :=
      Subtype.ext ContinuousLinearMap.norm_id
    rw [h]
    exact (NNReal.half_lt_self one_ne_zero).trans_eq inv_one.symm))
  have hT : ∀ t z, T t z = f t z := fun t z => rfl
  refine ⟨T 1, (Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => f p.1 p.2, by fun_prop⟩, fun z => ?_,
    fun z => rfl, fun t => ⟨T t, fun z hz => ?_, fun z => rfl⟩⟩).symm, fun z hz hi => ?_⟩
  · simp [f]
  · rw [hT]
    simp [f, infDist_zero_of_mem hz]
  · have h0 : 0 < infDist z Oᶜ :=
      ((isOpen_openHoledDisc 2 pantsHoles).isClosed_compl.notMem_iff_infDist_pos hO).1
        (not_not.2 hz)
    rw [hT]
    simp [f]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M : Marking X IsStraightTriangle} {ψ : ℂ → S}

/-- **Seams in the lower half are straight up to isotopy.** -/
theorem exists_isotopy_standardSeams
    (hψ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles ψ)
    (hl : ∀ A ∈ M.edges, Disjoint A (ψ '' (openHoledDisc 2 pantsHoles ∩ {z | 0 < z.im}))) :
    ∃ h : homeoGroup X.orientation (∅ : Set S), IsIsotopy h ∧
      (∀ x ∉ ψ '' openHoledDisc 2 pantsHoles, (h : S ≃ₜ S) x = x) ∧
      (fun A => (h : S ≃ₜ S) '' A) '' seamsIn M.edges (ψ '' openHoledDisc 2 pantsHoles) =
        (fun s => ψ '' s) '' standardSeams := by
  have := X.t2Space
  have hC : FurtherTheorems.MaximalMarkings.IsCutSystem I M.curves M.points :=
    ⟨M.finite_curves, M.isSimpleClosedCurve, M.pairwise_disjoint, M.disjoint_boundary,
      M.points_subset, M.existsUnique_point⟩
  have hUo := hC.isOpen_piece Subset.rfl hψ.2.2.1
  have hcK : ∀ k, corner k ∈ holedDisc 2 pantsHoles := fun k =>
    leg_subset_holedDisc k (right_mem_segment ℝ _ _)
  have hcO : ∀ k, corner k ∉ openHoledDisc 2 pantsHoles := fun k h =>
    (PantsModel.vertices_subset (corner_mem_vertices k)).2 (PantsModel.inner_eq ▸ h)
  obtain ⟨x, hx, hU⟩ := hψ.2.2.1
  have hxU : x ∈ ψ '' openHoledDisc 2 pantsHoles := hU ▸ mem_connectedComponentIn hx
  -- the pair of pants is no closed sphere, so the marking draws its seams in some chart
  obtain ⟨R, a, G, D, χ, hG, hχ, hxχ, hs, -⟩ :=
    (M.exists_chart x hx).resolve_right fun h => by
      have hcl : IsClosed (ψ '' openHoledDisc 2 pantsHoles) :=
        hU ▸ (isCompact_iff_compactSpace.2 h.1.compactSpace).isClosed
      have h0 : corner 0 ∈ closure (openHoledDisc 2 pantsHoles) :=
        closure_mono inter_subset_right ((isPantsSeams_subset isPantsSeams_standardSeams
          (range_edge ▸ mem_range_self 1)).2.1
            (BordismPresentation.PantsParity.corner_mem_edge_iff.2 (by decide)))
      refine hcO 0 (mem_open_of_apply_mem hψ (hcK 0) (hcl.closure_subset
        (((hψ.1 _ (hcK 0)).mono (openHoledDisc_subset _ _)).mem_closure_image h0)))
  obtain ⟨rfl, rfl, -, rfl⟩ := isStraightTriangle_iff.1 hG
  change seamsIn M.edges (χ '' openHoledDisc 2 pantsHoles) =
    (fun s => χ '' s) '' standardSeams at hs
  have he : ψ '' openHoledDisc 2 pantsHoles = χ '' openHoledDisc 2 pantsHoles :=
    hU.trans (eq_connectedComponentIn_of_mem hχ.2.2.1 hxχ).symm
  -- the change of charts permutes the lowest points
  obtain ⟨g, g', hg, -, hgm, -, hgi, -, hgψ, hgo⟩ :=
    FurtherTheory.LegoGraph.exists_chartTransition hψ hχ he
  have hgc : ∀ k, ∃ l, corner l = g (corner k) := fun k => by
    have h := hC.mem_vertices zero_le_two hψ (hgm (hcK k)) (fun h => hcO k ((hgo _ (hcK k)).1 h))
      (show (ψ ∘ g) (corner k) ∈ _ from hgψ (hcK k) ▸ hχ.2.2.2.2.2 (corner_mem_vertices k))
    rwa [← range_corner] at h
  choose π hπ using hgc
  have hO : openHoledDisc 2 pantsHoles ∪ range corner ⊆ holedDisc 2 pantsHoles :=
    union_subset (openHoledDisc_subset 2 _) (range_subset_iff.2 hcK)
  have hπi : Function.Injective π := fun k l e => BordismPresentation.PantsParity.corner_injective
    (hgi.injOn (hcK k) (hcK l) (by rw [← hπ, ← hπ, e]))
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπi)
  -- the seams in the open lower half form a triangle
  obtain ⟨T, hT, hTl⟩ := exists_lowering
  have hTf : ∀ z ∉ openHoledDisc 2 pantsHoles, T z = z := hT.mem_left
  have hTo : ∀ z ∈ openHoledDisc 2 pantsHoles, T z ∈ openHoledDisc 2 pantsHoles := fun z hz => by
    by_contra h
    exact h ((T.injective (hTf _ h)).symm ▸ hz)
  have htri : IsTriangle fun i => (T ∘ g) '' edge (σ.symm i) := by
    refine isTriangle_edge.image_of_subset (T.continuous.comp_continuousOn (hg.mono hO))
      (T.injective.injOn.comp (hgi.injOn.mono hO) (mapsTo_univ _ _)) (fun k => ?_) fun i z hz => ?_
    · rw [Function.comp_apply, ← hπ, hTf _ (hcO _)]
      rfl
    · refine (triangle_subset (edge_subset i hz)).imp (fun h => ?_) id
      have hgz := (hgo z (openHoledDisc_subset _ _ h)).2 h
      refine ⟨hTo _ hgz, hTl _ hgz (not_lt.1 fun hi => ?_)⟩
      have hA : χ '' edge i ∈ M.edges :=
        (hs.symm.subset (mem_image_of_mem _ (range_edge ▸ mem_range_self i))).1
      exact disjoint_left.1 (hl _ hA) (mem_image_of_mem χ hz)
        ⟨g z, ⟨hgz, hi⟩, hgψ (openHoledDisc_subset _ _ h)⟩
  obtain ⟨u, hu, hu'⟩ := exists_homeomorph_triangle htri isTriangle_edge
  obtain ⟨h, hh, h0, h1⟩ := exists_pushHomeo_of_isOpen hUo hψ
    ((isotopicThrough_of_forall_notMem hu).mul_one hT)
  have key : ∀ k, (h : S ≃ₜ S) '' (χ '' edge k) = ψ '' edge (σ k) := fun k => by
    rw [← hu' (σ k), σ.symm_apply_apply, image_image, image_image, image_image]
    refine image_congr fun z hz => ?_
    have hz := triangle_subset_holedDisc (edge_subset k hz)
    exact (congrArg (h : S ≃ₜ S) (hgψ hz).symm).trans (h1 _ (hgm hz))
  refine ⟨h, hh, h0, ?_⟩
  rw [he, hs, ← range_edge, ← range_comp, ← range_comp, ← range_comp]
  exact (congrArg range (funext key)).trans (σ.surjective.range_comp fun k => ψ '' edge k)

end FurtherNotions.SeamMoves
