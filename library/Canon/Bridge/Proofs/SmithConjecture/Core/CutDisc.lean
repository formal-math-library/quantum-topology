/-
The data of a cut from an invariant compressing disc.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.CutLevel
import Canon.Bridge.Proofs.SmithConjecture.Core.DiscAxis
import Canon.Bridge.Proofs.SmithConjecture.Core.PushedDisc

/-!
# The disc of a cut

An invariant compressing disc of an invariant surface is pushed off itself to an invariant piece
of a level zero, which meets the axis in one point off its rim; with the band of that disc this
gives the data of a cut.

## Main results

* `SmithConjecture.IsPeriodicPolyhedron.finite_axis_zero`: a level zero has finitely many fixed
  points.
* `SmithConjecture.IsPeriodicPolyhedron.axis_eq_empty`: an invariant set of Euler characteristic
  zero with at most one fixed point has none.
* `SmithConjecture.IsInvariantSurface.exists_rim_side`: the rim of a disc is on one side.
* `SmithConjecture.IsInvariantSurface.exists_isCutData`: the data.
-/

open Set Function Topology Geometry
open scoped Classical

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {p : ℕ}

namespace IsPeriodicPolyhedron

variable (hper : IsPeriodicPolyhedron K g p)
include hper

omit [FiniteDimensional ℝ E] in
/-- The level zero of values none zero has finitely many fixed points. -/
theorem finite_axis_zero {L : SimplicialComplex ℝ E} (hLK : L.faces ⊆ K.faces) {f : E → ℝ}
    (hf : ∀ v, f v ≠ 0) :
    (axis {x | x ∈ L.space ∧ vertexMap L f x = 0} g).Finite := by
  have hL : L.faces.Finite := hper.finite.subset hLK
  refine (hL.biUnion (t := fun s ↦ {x | x ∈ openFace s ∧ vertexMap L f x = 0 ∧ g x = x})
    fun s hs ↦ Set.Subsingleton.finite fun x hx y hy ↦ ?_).subset fun x ⟨⟨hx, hx0⟩, hgx⟩ ↦ ?_
  · have hc : IsCrossed f s := isCrossed_of_mem_openFace hf hs hx.1 hx.2.1
    exact eq_of_mem_zeroCell hs (le_antisymm
      (hper.card_fixed s (hLK hs) ((hper.apply_eq_iff (hLK hs) hx.1).1 hx.2.2)) hc.two_le_card) hc
      ⟨openFace_subset_convexHull s hx.1, hx.2.1⟩ ⟨openFace_subset_convexHull s hy.1, hy.2.1⟩
  · obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace L hx
    exact mem_biUnion hs ⟨hxs, hx0, hgx⟩

/-- An invariant set of Euler characteristic zero with at most one fixed point has none: the
symmetry permutes the cells freely outside that point. -/
theorem axis_eq_empty {R : Set E} (hRK : R ⊆ K.space) (hR : HasPLEulerChar R 0)
    (hg : MapsTo g R R) (hsub : (axis R g).Subsingleton) : axis R g = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq ↦ ?_
  obtain ⟨M, hM, hMs, hMχ⟩ := id hR
  obtain ⟨K', hK', hsd, -, hfull⟩ := hper.exists_invariant_subdivision ∅ hM
  have hU : ⋃ t ∈ M.faces, convexHull ℝ (t : Set E) = R := hMs
  have hcell : IsCellUnion K' R := ⟨hsd.space_eq.symm ▸ hRK, fun s hs hne ↦ by
    have := hfull M.faces subset_rfl s hs
    rw [hU] at this
    exact this (.inr hne)⟩
  set F := hK'.finite.toFinset.filter fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ R
  have hF : ∀ {s}, s ∈ F ↔ s ∈ K'.faces ∧ convexHull ℝ (s : Set E) ⊆ R := fun {s} ↦ by
    simp [F]
  have himg : ∀ s ∈ F, s.image g ∈ F := fun s hs ↦ by
    refine hF.2 ⟨hK'.image_mem s (hF.1 hs).1, ?_⟩
    rw [Finset.coe_image]
    exact ((g.toLinearEquiv : E →ₗ[ℝ] E).image_convexHull (s : Set E)).superset.trans
      ((image_mono (hF.1 hs).2).trans hg.image_subset)
  have hiter : ∀ s : Finset E, (Finset.image g)^[p] s = s := fun s ↦ by
    rw [CellCount.iterate_image]
    exact (Finset.image_congr fun x _ ↦ hK'.iterate_eq x).trans Finset.image_id'
  -- the only fixed cell is the fixed point
  have hfix : F.filter (fun s ↦ s.image g = s) = {{q}} := by
    refine Finset.Subset.antisymm (fun s hs ↦ ?_) (Finset.singleton_subset_iff.2 ?_)
    · obtain ⟨hs, hgs⟩ := Finset.mem_filter.1 hs
      refine Finset.mem_singleton.2 (Finset.eq_singleton_iff_nonempty_unique_mem.2
        ⟨K'.nonempty_of_mem_faces (hF.1 hs).1, fun v hv ↦ hsub ⟨(hF.1 hs).2
          (subset_convexHull ℝ _ hv), hK'.apply_eq_of_mem (hF.1 hs).1 hv
            (hgs ▸ Finset.mem_image_of_mem g hv)⟩ hq⟩)
    · obtain ⟨s, hs, hqs⟩ := exists_face_mem_openFace K' (hcell.subset hq.1)
      have hall := (hK'.apply_eq_iff hs hqs).1 hq.2
      have hsR := hcell.convexHull_subset s hs ⟨q, hqs, hq.1⟩
      obtain rfl : s = {q} := Finset.eq_singleton_iff_nonempty_unique_mem.2
        ⟨K'.nonempty_of_mem_faces hs,
          fun v hv ↦ hsub ⟨hsR (subset_convexHull ℝ _ hv), hall v hv⟩ hq⟩
      exact Finset.mem_filter.2 ⟨hF.2 ⟨hs, hsR⟩, by simp [hq.2]⟩
  have hp := hK'.prime.one_lt
  have hmod : ∀ A ⊆ F, (∀ s ∈ A, s.image g ∈ A) →
      (p : ℤ) ∣ A.card - (A.filter fun s ↦ s.image g = s).card := fun A hA hAi ↦ by
    have e := congrArg (fun n : ℕ ↦ (n : ℤ))
      (CellCount.card_add_mul_fixed hK'.prime hAi fun s _ ↦ hiter s)
    push_cast [Nat.cast_sub hp.le] at e
    exact ⟨(A.image (CellCount.orbit (Finset.image g) p)).card -
      (A.filter fun s ↦ s.image g = s).card, by linarith⟩
  have hodd := hmod _ (Finset.filter_subset (fun s : Finset E ↦ Odd s.card) F) fun s hs ↦ by
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨himg s hs.1, by rw [Finset.card_image_of_injective _ g.injective]; exact hs.2⟩
  have heven := hmod _ (Finset.filter_subset (fun s : Finset E ↦ ¬Odd s.card) F) fun s hs ↦ by
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨himg s hs.1, by rw [Finset.card_image_of_injective _ g.injective]; exact hs.2⟩
  rw [Finset.filter_comm (p := fun s : Finset E ↦ Odd s.card), hfix,
    Finset.filter_singleton] at hodd
  rw [Finset.filter_comm (p := fun s : Finset E ↦ ¬Odd s.card), hfix,
    Finset.filter_singleton] at heven
  simp only [Finset.card_singleton, odd_one, if_true, if_false,
    not_true_eq_false, Finset.card_empty] at hodd heven
  have hsum : cellEulerSum hK'.finite R = ((F.filter fun s ↦ Odd s.card).card : ℤ) -
      (F.filter fun s ↦ ¬Odd s.card).card := by
    show ∑ s ∈ F, (-1 : ℤ) ^ (s.card - 1) = _
    rw [← Finset.sum_filter_add_sum_filter_not F (fun s ↦ Odd s.card),
      Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) fun s hs ↦ ?_,
      Finset.sum_congr rfl (s₁ := F.filter fun s ↦ ¬Odd s.card) (g := fun _ ↦ (-1 : ℤ))
        fun s hs ↦ ?_]
    · simp [sub_eq_add_neg]
    · obtain ⟨hsF, hsc⟩ := Finset.mem_filter.1 hs
      obtain ⟨n, hn⟩ := Nat.not_odd_iff_even.1 hsc
      have := (K'.nonempty_of_mem_faces (hF.1 hsF).1).card_pos
      exact Odd.neg_one_pow ⟨n - 1, by omega⟩
    · obtain ⟨n, hn⟩ := (Finset.mem_filter.1 hs).2
      exact Even.neg_one_pow ⟨n, by omega⟩
  rw [(hcell.hasPLEulerChar hK'.finite).unique hR] at hsum
  have h1 := Int.le_of_dvd one_pos (show (p : ℤ) ∣ 1 by
    have := heven.sub hodd
    push_cast at this
    rwa [show ((F.filter fun s ↦ ¬Odd s.card).card : ℤ) - 0 -
      ((F.filter fun s ↦ Odd s.card).card - 1) = 1 by omega] at this)
  omega

end IsPeriodicPolyhedron

namespace IsInvariantSurface

variable {P : E → ℝ} {S : Set E} {η r : ℝ}

/-- The rim of a disc in the complement of the band is in one rim of the band, and is essential
there when it is essential in both. -/
theorem exists_rim_side (hS : IsInvariantSurface K g p P S) (hr : 0 < r)
    (hWb : plBoundary 3 (outerPart K P η r S) =
      {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| = r} ∪
        plBoundary 3 K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r})
    {j : (Fin 2 → ℝ) → E}
    (hj : IsPLDiscIn (outerPart K P η r S) (plBoundary 3 (outerPart K P η r S)) j)
    (hess : IsEssential (plBoundary 3 (outerPart K P η r S)) (ContinuousMap.id _)
      (j '' plSphere 1)) :
    ∃ t, (t = r ∨ t = -r) ∧ IsPLDiscIn (outerPart K P η r S) (bandRim K P η t S) j ∧
      IsEssential (bandRim K P η t S) (ContinuousMap.id _) (j '' plSphere 1) := by
  set W := outerPart K P η r S
  have hb : plBoundary 3 W = {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| = r} := by
    rw [hWb, hS.polyhedron.boundary_eq, empty_sdiff, union_empty]
  obtain ⟨e⟩ := exists_homeomorph_circle hj.isPiecewiseAffineOn.1 hj.injOn
  have : ConnectedSpace ↥(j '' plSphere 1) := e.surjective.connectedSpace e.continuous
  have hrimc : IsPreconnected (j '' plSphere 1) :=
    isPreconnected_iff_preconnectedSpace.2 inferInstance
  have hkc : ContinuousOn (vertexMap K P) K.space :=
    (isPiecewiseAffineOn_vertexMap hS.polyhedron.finite P).1
  set t := vertexMap K P (e 1 : E) with htdef
  have hrim : ∀ x ∈ j '' plSphere 1, x ∈ levelBand K P η S ∧ |vertexMap K P x| = r :=
    fun x hx ↦ hb.subset (hj.rim_subset hx)
  have ht : t = r ∨ t = -r := (abs_eq hr.le).1 (hrim _ (e 1).2).2
  refine ⟨t, ht, ?_⟩
  have hside : j '' plSphere 1 ⊆ bandRim K P η t S := fun x hx ↦ by
    refine ⟨(hrim x hx).1, ?_⟩
    have hK : ∀ y ∈ j '' plSphere 1, y ∈ K.space := fun y hy ↦ (hrim y hy).1.1
    by_contra hne
    have hpre := (hrimc.image _ (hkc.mono hK)).ordConnected
    have h0 : (0 : ℝ) ∈ vertexMap K P '' (j '' plSphere 1) := by
      rcases (abs_eq hr.le).1 (hrim x hx).2 with hx' | hx' <;> rcases ht with ht' | ht'
      · exact absurd (hx'.trans ht'.symm) hne
      · exact hpre.out (mem_image_of_mem _ (e 1).2) (mem_image_of_mem _ hx)
          ⟨by rw [← htdef, ht']; linarith, by rw [hx']; linarith⟩
      · exact hpre.out (mem_image_of_mem _ hx) (mem_image_of_mem _ (e 1).2)
          ⟨by rw [hx']; linarith, by rw [← htdef, ht']; linarith⟩
      · exact absurd (hx'.trans ht'.symm) hne
    obtain ⟨y, hy, hy0⟩ := h0
    have := (hrim y hy).2
    rw [hy0, abs_zero] at this
    exact hr.ne this
  refine ⟨⟨hj.isPiecewiseAffineOn, hj.injOn, hj.mapsTo, hj.inter_plBoundary, hside⟩, ?_⟩
  obtain ⟨h', hne⟩ := hess
  refine ⟨hside, fun hnull ↦ hne ?_⟩
  have hsubset : bandRim K P η t S ⊆ plBoundary 3 W := fun x hx ↦ by
    rw [hb]; exact ⟨hx.1, hx.2 ▸ abs_rimLevel hr ht⟩
  exact hnull.comp_right (⟨Set.inclusion hsubset, continuous_inclusion hsubset⟩ : C(_, _))

/-- **The data of a cut.** An invariant compressing disc of a connected invariant surface which is
injective off the axis gives the data of a cut. -/
theorem exists_isCutData (hS : IsInvariantSurface K g p P S) (hSc : _root_.IsConnected S)
    (hinj : IsInjectiveOffAxis K.space g S) {t : ℝ} (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|)
    (hr : 0 < r) (hrη : r < η) (ht : t = r ∨ t = -r) {L : SimplicialComplex ℝ E}
    (hL : L.faces.Finite) (hW : IsCellUnion L (outerPart K P η r S))
    (hWm : IsPLManifoldSet 3 (outerPart K P η r S))
    (hWb : plBoundary 3 (outerPart K P η r S) =
      {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| = r} ∪
        plBoundary 3 K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r})
    {j : (Fin 2 → ℝ) → E} (hjR : IsPLDiscIn (outerPart K P η r S) (bandRim K P η t S) j)
    (hessR : IsEssential (bandRim K P η t S) (ContinuousMap.id _) (j '' plSphere 1))
    (hgD : g '' (j '' plBall 2) = j '' plBall 2) :
    ∃ K₂ L₂ h j' q η₂ r₂, IsCutData K g p P S η r t K₂ L₂ h j' q η₂ r₂ := by
  set W := outerPart K P η r S
  have hper := hS.polyhedron
  have hb : plBoundary 3 W = {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| = r} := by
    rw [hWb, hper.boundary_eq, empty_sdiff, union_empty]
  have hS0 : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0 := fun y hy ↦ by
    obtain ⟨U, -, hU⟩ := hS.exists_isOpen
    exact (hU.subset hy).2
  have hR : ∃ U, IsOpen U ∧ bandRim K P η t S = plBoundary 3 W ∩ U := by
    obtain ⟨U, hU, hUeq⟩ := exists_isOpen_bandLevel hr ht hWb hper.finite hP hS0 hS.isCompact hrη
      hper.boundary_eq
    exact ⟨U, hU, hUeq.trans (inter_comm _ _)⟩
  -- a symmetric subdivision with the complement as a union of cells
  obtain ⟨K₁, hK₁, hsub₁, -, hfull⟩ := hper.exists_invariant_subdivision ∅ hL
  have hW₁ : IsCellUnion K₁ W := ⟨hsub₁.space_eq.symm ▸ sdiff_subset, fun s hs hne ↦ by
    have := hfull {u ∈ L.faces | convexHull ℝ (u : Set E) ⊆ W} (sep_subset _ _) s hs
    rw [biUnion_cells hW] at this
    exact this (.inr hne)⟩
  have hgS : MapsTo g S S := mapsTo_iff_image_subset.2 hS.image_eq.subset
  have hgW : g '' W = W := hper.image_eq_of_mapsTo (mapsTo_exterior hper.image_mem hS.map_eq hgS
    hper.mapsTo (p := p - 1) fun x ↦ by
      rw [Nat.sub_add_cancel hper.prime.one_le]; exact hper.iterate_eq x)
  have hmeet : ∀ j', IsPLDiscIn W (bandRim K P η t S) j' →
      IsEssential (bandRim K P η t S) (ContinuousMap.id _) (j' '' plSphere 1) →
      (j' '' plBall 2 ∩ axis K₁.space g).Nonempty := fun j' hj' he' ↦ by
    rw [hsub₁.space_eq]
    exact hS.nonempty_inter_axis hinj hP hr hrη ht hj' he'
  obtain ⟨K₂, u, j', hK₂, hsub₂, hu, hug, hj', hess', hgD', V, hV, hD'⟩ :=
    hK₁.exists_pushed_disc hW₁ hgW hWm hR hjR hessR hgD hmeet
  have hsub02 : IsSubdivision K₂ K := ⟨hsub₂.space_eq.trans hsub₁.space_eq, fun s hs ↦ by
    obtain ⟨a, ha, hsa⟩ := hsub₂.exists_face s hs
    obtain ⟨b, hb', hab⟩ := hsub₁.exists_face a ha
    exact ⟨b, hb', hsa.trans (convexHull_min hab (convex_convexHull ℝ _))⟩⟩
  obtain ⟨L₂, hL₂, hL₂s, hL₂K, hL₂f⟩ := hK₂.exists_subcomplex (hW₁.of_isSubdivision hsub₂)
  have hL₂g : ∀ s ∈ L₂.faces, s.image g ∈ L₂.faces := fun s hs ↦ by
    refine (hL₂f _).2 ⟨hK₂.image_mem s (hL₂K hs), ?_⟩
    rw [Finset.coe_image]
    exact ((g.toLinearEquiv : E →ₗ[ℝ] E).image_convexHull (s : Set E)).superset.trans
      ((image_mono ((hL₂f s).1 hs).2).trans hgW.subset)
  -- the axis meets the pushed disc in one point off the rim
  set D := j' '' plBall 2
  have hDK₂ : D ⊆ K₂.space := fun x hx ↦ by
    rw [hsub02.space_eq]; exact (hj'.mapsTo.image_subset hx).1
  have hD₂ : D = V ∩ {x | x ∈ L₂.space ∧ vertexMap L₂ u x = 0} := by
    rw [hD', hL₂s]
    ext x
    refine and_congr_right fun _ ↦ and_congr_right fun hx ↦ ?_
    rw [vertexMap_eq_of_subset hL₂K (hL₂s.symm ▸ hx)]
  have hfin : (axis D g).Finite := (hK₂.finite_axis_zero hL₂K hu).subset
    fun x hx ↦ ⟨(hD₂.subset hx.1).2, hx.2⟩
  obtain ⟨q, hq⟩ := ncard_eq_one.1 (hK₂.ncard_axis_disc hj'.isPiecewiseAffineOn hj'.injOn
    hDK₂ hgD' hfin)
  have hinter : D ∩ axis K.space g = {q} := by
    rw [← hq, axis_eq_inter (X := K.space) fun x hx ↦ (hj'.mapsTo.image_subset hx).1]
  have hRg : MapsTo g (j' '' plSphere 1) (j' '' plSphere 1) := fun x hx ↦ by
    rw [← hj'.inter_plBoundary] at hx ⊢
    refine ⟨hgD'.subset (mem_image_of_mem g hx.1), ?_⟩
    rw [hb] at hx ⊢
    obtain ⟨h₁, h₂⟩ := mapsTo_levelBand hper.image_mem hS.map_eq hgS hper.mapsTo hx.2.1
    exact ⟨h₁, by rw [h₂]; exact hx.2.2⟩
  have hnot : q ∉ j' '' plSphere 1 := fun hqR ↦ by
    have := hK₂.axis_eq_empty (fun x hx ↦ hDK₂ (image_mono (plSphere_subset_plBall 1) hx))
      (hasPLEulerChar_disc hj'.isPiecewiseAffineOn hj'.injOn).2 hRg fun a ha b hb' ↦ by
        rw [show a = q from hq.subset ⟨image_mono (plSphere_subset_plBall 1) ha.1, ha.2⟩,
          show b = q from hq.subset ⟨image_mono (plSphere_subset_plBall 1) hb'.1, hb'.2⟩]
    exact this.subset ⟨hqR, (hq.superset rfl).2⟩
  -- the band of the disc
  obtain ⟨η₂, hη₂, hu₂⟩ : ∃ η₂, 0 < η₂ ∧ ∀ s ∈ L₂.faces, ∀ v ∈ s, η₂ ≤ |u v| := by
    rcases (hL₂.toFinset.biUnion id).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun s hs v hv ↦ absurd
        (Finset.mem_biUnion.2 ⟨s, hL₂.mem_toFinset.2 hs, hv⟩) (he ▸ Finset.notMem_empty v)⟩
    · obtain ⟨v₀, -, hmin⟩ := Finset.exists_min_image _ (fun v ↦ |u v|) hne
      exact ⟨|u v₀|, abs_pos.2 (hu v₀), fun s hs v hv ↦
        hmin v (Finset.mem_biUnion.2 ⟨s, hL₂.mem_toFinset.2 hs, hv⟩)⟩
  have hDc : IsCompact D := (isCompact_plBall 2).image_of_continuousOn hj'.isPiecewiseAffineOn.1
  obtain ⟨r₂, hr₂, hr₂η, L', hL', hsub', hlev, hQ, hW₂, hm₂, hb₂⟩ :=
    exists_band_complement hL₂ (hL₂s.symm ▸ hWm) hη₂ hu₂ hDc ⟨V, hV, hD₂⟩
  exact ⟨K₂, L₂, u, j', q, η₂, r₂, hS, hSc, hP, hr, hrη, ht, hK₂, hsub02, hL₂K, hL₂s, hL₂g,
    hL₂s.symm ▸ hWm, hb, fun v hv ↦ hug v (hL₂K hv), hu₂, hL₂s.symm ▸ hj', hess', hgD',
    ⟨V, hV, hD₂⟩, hinter, hnot, hr₂, hr₂η, hm₂, hb₂, L', hL', hsub', hlev, hQ, hW₂⟩

end IsInvariantSurface

end SmithConjecture
