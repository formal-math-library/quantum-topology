/-
Montesinos moves make the branch set connected.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.MoveCurves
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.Knot.Isotopy

/-!
# A connected branch set

Let finitely many standard slices with disjoint slabs be given, such that the branch set together
with the segments of the slices is connected.  If a segment is needed for the connectedness, its
two ends lie in different components, and the move in its slice joins the two: the branch set
with the remaining segments is connected again.  So some three-fold model on the same space has a
connected branch set of smooth curves.

## Main definitions

* `BranchedCover.sliceSegment θ`: the segment of the slice at the angle `θ`.

## Main results

* `BranchedCover.IsStandardSlice.isPreconnected_moveSet_union`: one move.
* `BranchedCover.exists_isConnected_branchSet`: all moves.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace BranchedCover

/-- The segment from `z = -2` to `z = 2` at the angle `θ`. -/
def sliceSegment (θ : ℝ) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  axisPoint '' ((Complex.ofReal '' Icc (-2 : ℝ) 2) ×ˢ {θ})

/-- The segment is preconnected. -/
theorem isPreconnected_sliceSegment (θ : ℝ) : IsPreconnected (sliceSegment θ) :=
  ((isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).prod
    isPreconnected_singleton).image _ continuous_axisPoint.continuousOn

/-- The segment is closed. -/
theorem isClosed_sliceSegment (θ : ℝ) : IsClosed (sliceSegment θ) :=
  (((isCompact_Icc.image Complex.continuous_ofReal).prod isCompact_singleton).image
    continuous_axisPoint).isClosed

/-- The segment lies in the open middle of its slab. -/
theorem sliceSegment_subset {θ δ : ℝ} (hδ : 0 < δ) :
    sliceSegment θ ⊆ axisPoint '' ((Metric.thickening δ (Complex.ofReal '' Icc (-2 : ℝ) 2)) ×ˢ
      Ioo (θ - δ / 2) (θ + δ / 2)) :=
  image_mono (prod_mono (Metric.self_subset_thickening hδ _)
    (singleton_subset_iff.2 ⟨by linarith, by linarith⟩))

/-- The middle of a slab lies in the slab. -/
theorem middle_subset_segmentSlab {θ δ : ℝ} (hδ : 0 < δ) :
    (Metric.thickening δ (Complex.ofReal '' Icc (-2 : ℝ) 2)) ×ˢ Ioo (θ - δ / 2) (θ + δ / 2) ⊆
      segmentSlab θ δ :=
  prod_mono le_rfl (Ioo_subset_Ioo (by linarith) (by linarith))

/-- The segment lies in its slab. -/
theorem sliceSegment_subset_slab {θ δ : ℝ} (hδ : 0 < δ) :
    sliceSegment θ ⊆ axisPoint '' segmentSlab θ δ :=
  (sliceSegment_subset hδ).trans (image_mono (middle_subset_segmentSlab hδ))

variable {η : ℝ} (hη : 0 < η) {M : Type*} [TopologicalSpace M]
  {p : M → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {θ δ : ℝ} (hηδ : 2 * (Real.exp η - 1) < δ)

/-- At the ends of the core the new line is at `2` below and at `-2` above. -/
theorem movePath_ends (hδ : 0 < δ) :
    movePath hη θ δ (θ - δ / 2) = 2 ∧ movePath hη θ δ (θ + δ / 2) = -2 := by
  constructor
  · show shrink _ (moveTime θ δ _) 2 = 2
    rw [show moveTime θ δ (θ - δ / 2) = 0 by simp [moveTime], shrink_zero]
  · show shrink _ (moveTime θ δ _) 2 = -2
    rw [show moveTime θ δ (θ + δ / 2) = 1 by
      rw [moveTime, show (θ + δ / 2 - (θ - δ / 2)) / δ = 1 by field_simp; ring]
      exact Real.smoothTransition.one, shrink_one]
    exact cosTwist_halfTurns_of_mem hη (k := 3) ⟨1, by norm_num⟩ (two_mem_focalDisc _).1

include hηδ in
/-- **One move.**  If a segment is needed for connectedness, the move makes it superfluous. -/
theorem IsStandardSlice.isPreconnected_moveSet_union (hs : IsStandardSlice p K θ δ)
    (hK : IsSmoothCurves (𝓡 3) K) {B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hB : IsClosed B)
    (hdis : Disjoint (axisPoint '' segmentSlab θ δ) B)
    (hT : IsPreconnected (K ∪ B ∪ sliceSegment θ)) (hZ : ¬ IsPreconnected (K ∪ B)) :
    IsPreconnected (moveSet hη K θ δ ∪ B) := by
  have hδ := hs.pos
  set thick := Metric.thickening δ (Complex.ofReal '' Icc (-2 : ℝ) 2)
  set O := axisPoint '' (thick ×ˢ Ioo (θ - δ / 2) (θ + δ / 2)) with hO
  have hOo : IsOpen O := isLocalDiffeomorph_axisPoint.isLocalHomeomorph.isOpenMap _
    (Metric.isOpen_thickening.prod isOpen_Ioo)
  have hOs : O ⊆ axisPoint '' segmentSlab θ δ := image_mono (middle_subset_segmentSlab hδ)
  have hinj := injOn_axisPoint_segmentSlab (θ := θ) hs.lt_pi
  have hpm : ∀ σ : ℂ, σ = 2 ∨ σ = -2 → σ ∈ thick := by
    intro σ hσ
    refine Metric.self_subset_thickening hδ _ ?_
    rcases hσ with rfl | rfl
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨-2, by norm_num, by norm_num⟩
  have hIoo : Icc (θ - δ / 2) (θ + δ / 2) ⊆ Ioo (θ - δ) (θ + δ) :=
    Icc_subset_Ioo (by linarith) (by linarith)
  have hline : ∀ σ : ℂ, σ = 2 ∨ σ = -2 → ∀ φ ∈ Icc (θ - δ / 2) (θ + δ / 2),
      (σ, φ) ∈ segmentSlab θ δ ∧ axisPoint (σ, φ) ∈ K := by
    intro σ hσ φ hφ
    have hmem : (σ, φ) ∈ segmentSlab θ δ := mem_prod.2 ⟨hpm σ hσ, hIoo hφ⟩
    exact ⟨hmem, (hs.branch.superset
      ⟨(axisPoint_mem_cubicBranch_iff (σ, φ)).2 hσ, mem_image_of_mem _ hmem⟩).1⟩
  have hKline : ∀ q ∈ segmentSlab θ δ, axisPoint q ∈ K → q.1 = 2 ∨ q.1 = -2 := fun q hq h =>
    (axisPoint_mem_cubicBranch_iff q).1 (hs.branch.subset ⟨h, mem_image_of_mem _ hq⟩).1
  have hends := movePath_ends hη (θ := θ) hδ
  -- off the middle of the slab the old and the new branch sets agree
  have hagree : ∀ z, z ∉ O → (z ∈ moveSet hη K θ δ ↔ z ∈ K) := by
    intro z hz
    by_cases hc : z ∈ axisPoint '' moveCore η θ δ
    · obtain ⟨⟨w, φ⟩, ⟨hw, hφ⟩, rfl⟩ := hc
      have hq : (w, φ) ∈ segmentSlab θ δ :=
        moveCore_subset_segmentSlab hη hδ hηδ ⟨hw, hφ⟩
      have hφ' : φ = θ - δ / 2 ∨ φ = θ + δ / 2 := by
        by_contra hne
        push Not at hne
        exact hz ⟨(w, φ), ⟨hq.1, hφ.1.lt_of_ne (Ne.symm hne.1), hφ.2.lt_of_ne hne.2⟩, rfl⟩
      rw [axisPoint_mem_moveSet_iff_movePath hη hηδ hs hq]
      constructor
      · intro h
        have hσ : w = 2 ∨ w = -2 := by
          rcases hφ' with rfl | rfl <;> simp only [hends.1, hends.2, neg_neg] at h
          · exact h
          · exact h.symm
        exact (hline w hσ φ hφ).2
      · intro h
        have hσ := hKline _ hq h
        rcases hφ' with rfl | rfl <;> simp only [hends.1, hends.2, neg_neg]
        · exact hσ
        · exact hσ.symm
    · exact mem_moveSet_iff_of_notMem hη hc
  have hBO : ∀ z ∈ B, z ∉ O := fun z hz h => disjoint_left.1 hdis (hOs h) hz
  -- the two strands are separated without the segment
  obtain ⟨u, v, hu, hv, huv, ⟨zu, hzu⟩, ⟨zv, hzv⟩, hempty⟩ : ∃ u v, IsClosed u ∧ IsClosed v ∧
      K ∪ B ⊆ u ∪ v ∧ ((K ∪ B) ∩ u).Nonempty ∧ ((K ∪ B) ∩ v).Nonempty ∧
        ¬ ((K ∪ B) ∩ (u ∩ v)).Nonempty := by
    rw [isPreconnected_closed_iff] at hZ
    push Not at hZ
    obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := hZ
    exact ⟨u, v, h1, h2, h3, h4, h5, by rw [h6]; simp⟩
  set a := axisPoint ((2 : ℂ), θ)
  set b := axisPoint ((-2 : ℂ), θ)
  have hθI : θ ∈ Icc (θ - δ / 2) (θ + δ / 2) := ⟨by linarith, by linarith⟩
  have hsegK : sliceSegment θ ∩ (K ∪ B) ⊆ {a, b} := by
    rintro z ⟨hz, hzK | hzB⟩
    · obtain ⟨⟨w, φ⟩, ⟨hw, hφ⟩, rfl⟩ := hz
      obtain rfl : φ = θ := hφ
      rcases hKline (w, φ) (mem_prod.2 ⟨Metric.self_subset_thickening hδ _ hw, hIoo hθI⟩)
        hzK with h | h <;> simp only at h <;> subst h
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact absurd (sliceSegment_subset hδ hz) (hBO z hzB)
  have hsep : (a ∈ u ∧ b ∈ v) ∨ (a ∈ v ∧ b ∈ u) := by
    have key : ∀ u v : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsClosed u → IsClosed v → K ∪ B ⊆ u ∪ v →
        ((K ∪ B) ∩ v).Nonempty → ¬ ((K ∪ B) ∩ (u ∩ v)).Nonempty → ¬ (a ∈ u ∧ b ∈ u) := by
      rintro u v hu hv huv ⟨x, hx⟩ hempty ⟨hau, hbu⟩
      have hua : a ∈ K ∪ B ∪ sliceSegment θ := Or.inl (Or.inl (hline 2 (Or.inl rfl) θ hθI).2)
      obtain ⟨z, hzT, hzu, hzv⟩ := isPreconnected_closed_iff.1 hT (u ∪ sliceSegment θ)
        (v ∩ (K ∪ B)) (hu.union (isClosed_sliceSegment θ))
        (hv.inter (hK.isCompact.isClosed.union hB))
        (by
          rintro z (hz | hz)
          · rcases huv hz with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr ⟨h, hz⟩
          · exact Or.inl (Or.inr hz))
        ⟨a, hua, Or.inl hau⟩ ⟨x, Or.inl hx.1, hx.2, hx.1⟩
      rcases hzu with h | h
      · exact hempty ⟨z, hzv.2, h, hzv.1⟩
      · rcases hsegK ⟨h, hzv.2⟩ with rfl | rfl
        · exact hempty ⟨a, hzv.2, hau, hzv.1⟩
        · exact hempty ⟨b, hzv.2, hbu, hzv.1⟩
    have haK : a ∈ K ∪ B := Or.inl (hline 2 (Or.inl rfl) θ hθI).2
    have hbK : b ∈ K ∪ B := Or.inl (hline (-2) (Or.inr rfl) θ hθI).2
    have h1 := key u v hu hv huv ⟨zv, hzv⟩ hempty
    have h2 := key v u hv hu (union_comm u v ▸ huv) ⟨zu, hzu⟩
      (by rwa [inter_comm v u])
    rcases huv haK with h | h
    · exact Or.inl ⟨h, (huv hbK).resolve_left fun h' => h1 ⟨h, h'⟩⟩
    · exact Or.inr ⟨h, (huv hbK).resolve_right fun h' => h2 ⟨h, h'⟩⟩
  set arc' := fun σ : ℂ =>
    axisPoint '' (({σ} : Set ℂ) ×ˢ Icc (θ - δ / 2) (θ + δ / 2)) with harc'
  -- no separation of the new set has the first end alone
  set Z' := moveSet hη K θ δ ∪ B
  suffices hfalse : ∀ u' v' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsClosed u' →
      IsClosed v' → Z' ⊆ u' ∪ v' →
      (∀ z ∈ Z', z ∈ u' → z ∉ v') → (Z' ∩ v').Nonempty →
      axisPoint ((2 : ℂ), θ - δ / 2) ∈ u' → False by
    rw [isPreconnected_closed_iff]
    intro u' v' hu' hv' huv' h1 h2
    by_contra hne
    have hd' : ∀ z ∈ Z', z ∈ u' → z ∉ v' := fun z hz h h' => hne ⟨z, hz, h, h'⟩
    have hlo : axisPoint ((2 : ℂ), θ - δ / 2) ∈ Z' := by
      refine Or.inl ((hagree _ ?_).2 (hline 2 (Or.inl rfl) _ ⟨le_rfl, by linarith⟩).2)
      rintro ⟨q, hq, he⟩
      have := congrArg Prod.snd (hinj (middle_subset_segmentSlab hδ hq)
        (hline 2 (Or.inl rfl) _ ⟨le_rfl, by linarith⟩).1 he)
      simp only at this
      linarith [hq.2.1]
    rcases huv' hlo with h | h
    · exact hfalse u' v' hu' hv' huv' hd' h2 h
    · exact hfalse v' u' hv' hu' (union_comm u' v' ▸ huv')
        (fun z hz a b => hd' z hz b a) h1 h
  intro u' v' hu' hv' huv' hd' hxv hA
  -- along each strand of the old set the two ends are on one side
  obtain ⟨m, L, hL⟩ := hK.exists_link
  have hstrand : ∀ σ : ℂ, σ = 2 ∨ σ = -2 →
      (axisPoint (σ, θ - δ / 2) ∈ u' ↔ axisPoint (σ, θ + δ / 2) ∈ u') := by
    intro σ hσ
    set c := axisPoint (σ, θ)
    have hcK : c ∈ L.carrier := hL.symm ▸ (hline σ hσ θ hθI).2
    obtain ⟨i, hci⟩ := mem_iUnion.1 hcK
    set C := range (L i)
    have hCK : C ⊆ K := fun z hz => hL ▸ mem_iUnion.2 ⟨i, hz⟩
    have hCconn : IsPreconnected C := (L.isConnected_range i).isPreconnected
    set arc := fun I : Set ℝ => axisPoint '' (({σ} : Set ℂ) ×ˢ I)
    have harcK : arc (Icc (θ - δ / 2) (θ + δ / 2)) ⊆ K := by
      rintro _ ⟨⟨w, φ⟩, ⟨rfl, hφ⟩, rfl⟩
      exact (hline w hσ φ hφ).2
    have hside : ∀ N, IsPreconnected N → N ⊆ K ∪ B → ∀ z ∈ N, z ∈ u → N ⊆ u := by
      intro N hN hNK z hz hzu x hx
      refine (huv (hNK hx)).resolve_right fun hxv => ?_
      obtain ⟨y, hy, hyuv⟩ := isPreconnected_closed_iff.1 hN u v hu hv (hNK.trans huv)
        ⟨z, hz, hzu⟩ ⟨x, hx, hxv⟩
      exact hempty ⟨y, hNK hy, hyuv⟩
    -- the component avoids the other strand
    have hother : ∀ φ ∈ Icc (θ - δ / 2) (θ + δ / 2), axisPoint (-σ, φ) ∉ C := by
      intro φ hφ hC
      have hσ' : -σ = 2 ∨ -σ = -2 := by rcases hσ with rfl | rfl <;> simp
      have hline' : arc' (-σ) ⊆ K := by
        rintro _ ⟨⟨w, ψ⟩, ⟨rfl, hψ⟩, rfl⟩
        exact (hline _ hσ' ψ hψ).2
      have hU : IsPreconnected (C ∪ arc' (-σ)) :=
        hCconn.union (axisPoint (-σ, φ)) hC ⟨(-σ, φ), ⟨rfl, hφ⟩, rfl⟩
          ((isPreconnected_singleton.prod isPreconnected_Icc).image _
            continuous_axisPoint.continuousOn)
      have hsub : C ∪ arc' (-σ) ⊆ K ∪ B :=
        union_subset (hCK.trans subset_union_left) (hline'.trans subset_union_left)
      have hcm : c ∈ C ∪ arc' (-σ) := Or.inl hci
      have hcm' : axisPoint (-σ, θ) ∈ C ∪ arc' (-σ) := Or.inr ⟨(-σ, θ), ⟨rfl, hθI⟩, rfl⟩
      have h1 : a ∈ C ∪ arc' (-σ) ∧ b ∈ C ∪ arc' (-σ) := by
        rcases hσ with rfl | rfl
        · exact ⟨hcm, hcm'⟩
        · simp only [neg_neg] at hcm hcm' ⊢
          exact ⟨hcm', hcm⟩
      rcases hsep with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact hempty ⟨b, hsub h1.2, hside _ hU hsub a h1.1 h h1.2, h'⟩
      · exact hempty ⟨a, hsub h1.1, hside _ hU hsub b h1.2 h' h1.1, h⟩
    set R := C \ O
    have hR : IsClosed R := (L.isCompact_range i).isClosed.sdiff hOo
    have hRZ : R ⊆ Z' := fun z hz => Or.inl ((hagree z hz.2).2 (hCK hz.1))
    have harcC : arc (Icc (θ - δ / 2) (θ + δ / 2)) ⊆ C := by
      have hpc : IsPreconnected (arc (Icc (θ - δ / 2) (θ + δ / 2))) :=
        (isPreconnected_singleton.prod isPreconnected_Icc).image _
          continuous_axisPoint.continuousOn
      obtain ⟨i', hi'⟩ := L.exists_subset_range_of_subset_carrier hpc
        ⟨c, (σ, θ), ⟨rfl, hθI⟩, rfl⟩ (harcK.trans hL.superset)
      obtain ⟨t, ht⟩ := hi' ⟨(σ, θ), ⟨rfl, hθI⟩, rfl⟩
      obtain ⟨s, hs'⟩ := hci
      obtain ⟨rfl, -⟩ := L.injective (hs'.trans ht.symm)
      exact hi'
    have hend : ∀ φ, (φ = θ - δ / 2 ∨ φ = θ + δ / 2) →
        axisPoint (σ, φ) ∈ R ∧ axisPoint (σ, φ) ≠ c ∧ φ ∈ Icc (θ - δ / 2) (θ + δ / 2) := by
      intro φ hφ
      have hφI : φ ∈ Icc (θ - δ / 2) (θ + δ / 2) := by
        rcases hφ with rfl | rfl <;> constructor <;> linarith
      refine ⟨⟨harcC ⟨(σ, φ), ⟨rfl, hφI⟩, rfl⟩, ?_⟩, fun he => ?_, hφI⟩
      · rintro ⟨q, hq, he⟩
        obtain rfl := hinj (middle_subset_segmentSlab hδ hq) (hline σ hσ φ hφI).1 he
        rcases hφ with rfl | rfl
        · exact lt_irrefl _ hq.2.1
        · exact lt_irrefl _ hq.2.2
      · have := congrArg Prod.snd (hinj (hline σ hσ φ hφI).1 (hline σ hσ θ hθI).1 he)
        rcases hφ with rfl | rfl <;> simp only at this <;> linarith
    have key : ∀ u' v' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsClosed u' →
        IsClosed v' → Z' ⊆ u' ∪ v' →
        (∀ z ∈ Z', z ∈ u' → z ∉ v') →
        axisPoint (σ, θ - δ / 2) ∈ u' → axisPoint (σ, θ + δ / 2) ∈ v' → False := by
      intro u' v' hu' hv' huv' hd hlo hhi
      obtain ⟨hloR, hlone, -⟩ := hend _ (Or.inl rfl)
      obtain ⟨hhiR, hhine, -⟩ := hend _ (Or.inr rfl)
      have hclosed : ∀ x y, IsClosed (arc (Icc x y)) := fun x y =>
        ((isCompact_singleton.prod isCompact_Icc).image continuous_axisPoint).isClosed
      obtain ⟨z, ⟨hzC, hzc⟩, hz1, hz2⟩ :=
        isPreconnected_closed_iff.1 (L.isPreconnected_range_diff_singleton i c)
          ((u' ∩ R) ∪ arc (Icc (θ - δ / 2) θ)) ((v' ∩ R) ∪ arc (Icc θ (θ + δ / 2)))
          ((hu'.inter hR).union (hclosed _ _)) ((hv'.inter hR).union (hclosed _ _)) (by
            rintro z ⟨hzC, -⟩
            by_cases hzO : z ∈ O
            · obtain ⟨⟨w, φ⟩, hq, rfl⟩ := hzO
              have hφI : φ ∈ Icc (θ - δ / 2) (θ + δ / 2) := Ioo_subset_Icc_self hq.2
              have hw : w = σ := by
                rcases hKline _ (middle_subset_segmentSlab hδ hq) (hCK hzC) with h | h <;>
                  simp only at h <;> subst h <;> rcases hσ with rfl | rfl <;>
                  first
                    | rfl
                    | exact absurd hzC (hother φ hφI)
                    | exact absurd hzC (by simpa only [neg_neg] using hother φ hφI)
              rcases le_total φ θ with h | h
              · exact Or.inl (Or.inr ⟨(w, φ), ⟨hw, hφI.1, h⟩, rfl⟩)
              · exact Or.inr (Or.inr ⟨(w, φ), ⟨hw, h, hφI.2⟩, rfl⟩)
            · rcases huv' (hRZ ⟨hzC, hzO⟩) with h | h
              · exact Or.inl (Or.inl ⟨h, hzC, hzO⟩)
              · exact Or.inr (Or.inl ⟨h, hzC, hzO⟩))
          ⟨_, ⟨hloR.1, hlone⟩, Or.inl ⟨hlo, hloR⟩⟩ ⟨_, ⟨hhiR.1, hhine⟩, Or.inl ⟨hhi, hhiR⟩⟩
      rcases hz1 with ⟨h1, h1R⟩ | h1 <;> rcases hz2 with ⟨h2, h2R⟩ | h2
      · exact hd z (hRZ h1R) h1 h2
      · obtain ⟨⟨w, φ⟩, ⟨rfl, hφ⟩, rfl⟩ := h2
        rcases hφ.2.lt_or_eq with h | rfl
        · exact h1R.2 ⟨(w, φ), ⟨hpm w hσ, by linarith [hφ.1], h⟩, rfl⟩
        · exact hd _ (hRZ h1R) h1 hhi
      · obtain ⟨⟨w, φ⟩, ⟨rfl, hφ⟩, rfl⟩ := h1
        rcases hφ.1.lt_or_eq with h | rfl
        · exact h2R.2 ⟨(w, φ), ⟨hpm w hσ, h, by linarith [hφ.2]⟩, rfl⟩
        · exact hd _ (hRZ h2R) hlo h2
      · obtain ⟨⟨w, φ⟩, ⟨rfl, hφ⟩, rfl⟩ := h1
        obtain ⟨⟨w', ψ⟩, ⟨rfl, hψ⟩, he⟩ := h2
        have h3 := hinj (hline w' hσ ψ ⟨by linarith [hψ.1], hψ.2⟩).1
          (hline w' hσ φ ⟨hφ.1, by linarith [hφ.2]⟩).1 he
        have hψφ := congrArg Prod.snd h3
        simp only at hψφ
        subst hψφ
        obtain rfl : ψ = θ := le_antisymm hφ.2 hψ.1
        exact hzc rfl
    have hloZ := hRZ (hend _ (Or.inl rfl)).1
    have hhiZ := hRZ (hend _ (Or.inr rfl)).1
    constructor
    · exact fun h => (huv' hhiZ).resolve_right fun h' => key u' v' hu' hv' huv' hd' h h'
    · exact fun h => (huv' hloZ).resolve_right fun h' => key v' u' hv' hu'
        (union_comm u' v' ▸ huv') (fun z hz h1 h2 => hd' z hz h2 h1) h' h
  -- the new lines
  set P := movePath hη θ δ with hP
  have hN : ∀ σ : ℂ, σ = 1 ∨ σ = -1 →
      ∀ φ ∈ Icc (θ - δ / 2) (θ + δ / 2), axisPoint (σ * P φ, φ) ∈ moveSet hη K θ δ := by
    intro σ hσ φ hφ
    refine (axisPoint_mem_moveSet_iff_movePath hη hηδ hs (mem_prod.2 ⟨?_, hIoo hφ⟩)).2 ?_
    · refine focalDisc_subset_thickening hη.le hηδ ?_
      rcases hσ with rfl | rfl
      · simpa using movePath_mem hη φ
      · have h := (moveHomeo_fst_mem_iff hη 3 (θ := θ) (δ := δ) (-2, φ)).2 (two_mem_focalDisc η).2
        rw [moveHomeo_neg_two] at h
        simpa using h
    · rcases hσ with rfl | rfl <;> simp [hP]
  have hNside : ∀ σ : ℂ, σ = 1 ∨ σ = -1 →
      (axisPoint (σ * 2, θ - δ / 2) ∈ u' ↔ axisPoint (σ * -2, θ + δ / 2) ∈ u') ∧
      ∀ φ ∈ Icc (θ - δ / 2) (θ + δ / 2),
        (axisPoint (σ * P φ, φ) ∈ u' ↔ axisPoint (σ * 2, θ - δ / 2) ∈ u') := by
    intro σ hσ
    have hcont : Continuous fun φ => axisPoint (σ * P φ, φ) :=
      continuous_axisPoint.comp ((continuous_const.mul
        (contDiff_movePath hη).continuous).prodMk continuous_id)
    have hpc := (isPreconnected_Icc (a := θ - δ / 2) (b := θ + δ / 2)).image _ hcont.continuousOn
    have hsub : (fun φ => axisPoint (σ * P φ, φ)) '' Icc (θ - δ / 2) (θ + δ / 2) ⊆ Z' := by
      rintro _ ⟨φ, hφ, rfl⟩
      exact Or.inl (hN σ hσ φ hφ)
    have hall : ∀ x ∈ Icc (θ - δ / 2) (θ + δ / 2), ∀ y ∈ Icc (θ - δ / 2) (θ + δ / 2),
        axisPoint (σ * P x, x) ∈ u' → axisPoint (σ * P y, y) ∈ u' := by
      intro x hx y hy hxu'
      refine (huv' (hsub ⟨y, hy, rfl⟩)).resolve_right fun hyv => ?_
      obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 hpc u' v' hu' hv'
        (hsub.trans huv') ⟨_, ⟨x, hx, rfl⟩, hxu'⟩ ⟨_, ⟨y, hy, rfl⟩, hyv⟩
      exact hd' z (hsub hz) hz1 hz2
    have hlo : θ - δ / 2 ∈ Icc (θ - δ / 2) (θ + δ / 2) := ⟨le_rfl, by linarith⟩
    have hhi : θ + δ / 2 ∈ Icc (θ - δ / 2) (θ + δ / 2) := ⟨by linarith, le_rfl⟩
    have h1 : σ * P (θ - δ / 2) = σ * 2 := by rw [hends.1]
    have h2 : σ * P (θ + δ / 2) = σ * -2 := by rw [hends.2]
    refine ⟨⟨fun h => h2 ▸ hall _ hlo _ hhi (h1 ▸ h), fun h => h1 ▸ hall _ hhi _ hlo (h2 ▸ h)⟩,
      fun φ hφ => ⟨fun h => h1 ▸ hall _ hφ _ hlo h, fun h => hall _ hlo _ hφ (h1 ▸ h)⟩⟩
  have e1 := (hNside 1 (Or.inl rfl)).1
  have e2 := (hNside (-1) (Or.inr rfl)).1
  simp only [one_mul, neg_one_mul, neg_neg] at e1 e2
  have s1 := hstrand 2 (Or.inl rfl)
  have s2 := hstrand (-2) (Or.inr rfl)
  -- so the old set with the segment is separated
  have hb_hi : axisPoint ((-2 : ℂ), θ + δ / 2) ∈ u' := e1.1 hA
  have ha_hi : axisPoint ((2 : ℂ), θ + δ / 2) ∈ u' := s1.1 hA
  have hb_lo : axisPoint ((-2 : ℂ), θ - δ / 2) ∈ u' := s2.2 hb_hi
  obtain ⟨xv, hxvZ, hxv⟩ := hxv
  have hxvO : xv ∉ O := by
    rintro hO'
    obtain ⟨q, hq, rfl⟩ := hO'
    have hqI : q.2 ∈ Icc (θ - δ / 2) (θ + δ / 2) := Ioo_subset_Icc_self hq.2
    have hq' := middle_subset_segmentSlab hδ hq
    rcases hxvZ with h | h
    · refine hd' _ (Or.inl h) ?_ hxv
      rcases (axisPoint_mem_moveSet_iff_movePath hη hηδ hs hq').1 h with h' | h'
      · have := ((hNside 1 (Or.inl rfl)).2 _ hqI).2 (by simpa using hA)
        rwa [one_mul, show P q.2 = q.1 from h'.symm] at this
      · have := ((hNside (-1) (Or.inr rfl)).2 _ hqI).2 (by simpa using hb_lo)
        rwa [neg_one_mul, show -P q.2 = q.1 from h'.symm] at this
    · exact hBO _ h (mem_image_of_mem _ hq)
  have hclosed : ∀ σ, IsClosed (arc' σ) := fun σ =>
    ((isCompact_singleton.prod isCompact_Icc).image continuous_axisPoint).isClosed
  obtain ⟨z, hzT, hz1, ⟨hzv, hzKB⟩, hzO⟩ := isPreconnected_closed_iff.1 hT
    ((u' \ O) ∪ arc' 2 ∪ arc' (-2) ∪ sliceSegment θ) ((v' ∩ (K ∪ B)) \ O)
    ((((hu'.sdiff hOo).union (hclosed _)).union (hclosed _)).union (isClosed_sliceSegment θ))
    ((hv'.inter (hK.isCompact.isClosed.union hB)).sdiff hOo) (by
      rintro z (hz | hz)
      · by_cases hzO : z ∈ O
        · obtain ⟨⟨w, φ⟩, hq, rfl⟩ := hzO
          rcases hz with hz | hz
          · rcases hKline _ (middle_subset_segmentSlab hδ hq) hz with h | h <;>
              simp only at h <;> subst h
            · exact Or.inl (Or.inl (Or.inl (Or.inr
                ⟨(2, φ), ⟨rfl, Ioo_subset_Icc_self hq.2⟩, rfl⟩)))
            · exact Or.inl (Or.inl (Or.inr ⟨(-2, φ), ⟨rfl, Ioo_subset_Icc_self hq.2⟩, rfl⟩))
          · exact absurd (mem_image_of_mem _ hq) (hBO _ hz)
        · have hzZ : z ∈ Z' := hz.imp_left (hagree z hzO).2
          rcases huv' hzZ with h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h, hzO⟩)))
          · exact Or.inr ⟨⟨h, hz⟩, hzO⟩
      · exact Or.inl (Or.inr hz))
    ⟨a, Or.inl (Or.inl (hline 2 (Or.inl rfl) θ hθI).2),
      Or.inl (Or.inl (Or.inr ⟨(2, θ), ⟨rfl, hθI⟩, rfl⟩))⟩
    ⟨xv, Or.inl (hxvZ.imp_left (hagree xv hxvO).1), ⟨hxv, hxvZ.imp_left (hagree xv hxvO).1⟩, hxvO⟩
  have hzZ : z ∈ Z' := hzKB.imp_left (hagree z hzO).2
  refine hd' z hzZ ?_ hzv
  rcases hz1 with ((h | h) | h) | h
  · exact h.1
  all_goals first
    | exact absurd (sliceSegment_subset hδ h) hzO
    | (obtain ⟨⟨w, φ⟩, ⟨rfl, hφ⟩, rfl⟩ := h
       have hφ' : φ = θ - δ / 2 ∨ φ = θ + δ / 2 := by
         by_contra hne
         push Not at hne
         exact hzO ⟨(_, φ), ⟨hpm _ (by simp), hφ.1.lt_of_ne (Ne.symm hne.1),
           hφ.2.lt_of_ne hne.2⟩, rfl⟩
       rcases hφ' with rfl | rfl <;> assumption)

omit hη hηδ

/-- A width for the twist of a slice. -/
theorem exists_twist_width (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ 2 * (Real.exp η - 1) < δ :=
  ⟨Real.log (1 + δ / 4), Real.log_pos (by linarith), by
    rw [Real.exp_log (by linarith)]
    linarith⟩

/-- **All moves.**  A model whose branch curves are joined by the segments of finitely many
standard slices with disjoint slabs gives a model on the same space with connected branch
curves. -/
theorem exists_isConnected_branchSet [T2Space M] (S : Finset (ℝ × ℝ))
    (hp : IsThreeFoldModel p K) (hK : IsSmoothCurves (𝓡 3) K)
    (hS : ∀ s ∈ S, IsStandardSlice p K s.1 s.2)
    (hdis : (S : Set (ℝ × ℝ)).Pairwise fun s t =>
      Disjoint (axisPoint '' segmentSlab s.1 s.2) (axisPoint '' segmentSlab t.1 t.2))
    (hconn : IsConnected (K ∪ ⋃ s ∈ S, sliceSegment s.1)) :
    ∃ (p' : M → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (K' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      IsThreeFoldModel p' K' ∧ IsSmoothCurves (𝓡 3) K' ∧ IsConnected K' := by
  induction S using Finset.induction_on generalizing p K with
  | empty => exact ⟨p, K, hp, hK, by simpa using hconn⟩
  | insert s S hsS ih =>
    have hs := hS s (Finset.mem_insert_self s S)
    have hdisS := hdis.mono (Finset.coe_subset.2 (Finset.subset_insert s S))
    set B := ⋃ t ∈ S, sliceSegment t.1 with hBdef
    have hB : IsClosed B :=
      S.finite_toSet.isClosed_biUnion fun t _ => isClosed_sliceSegment t.1
    have hBdis : Disjoint (axisPoint '' segmentSlab s.1 s.2) B := by
      refine disjoint_iUnion₂_right.2 fun t ht => ?_
      exact (hdis (Finset.mem_insert_self s S) (Finset.mem_insert_of_mem ht)
        fun h => hsS (h ▸ ht)).mono_right
          (sliceSegment_subset_slab (hS t (Finset.mem_insert_of_mem ht)).pos)
    have ha : axisPoint ((2 : ℂ), s.1) ∈ K := by
      have hmem : ((2 : ℂ), s.1) ∈ segmentSlab s.1 s.2 := mem_prod.2
        ⟨Metric.self_subset_thickening hs.pos _ ⟨2, by norm_num, by norm_num⟩,
          by constructor <;> linarith [hs.pos]⟩
      exact (hs.branch.superset ⟨(axisPoint_mem_cubicBranch_iff _).2 (Or.inl rfl),
        mem_image_of_mem _ hmem⟩).1
    have hT : IsPreconnected (K ∪ B ∪ sliceSegment s.1) := by
      have h := hconn.isPreconnected
      rwa [Finset.set_biUnion_insert, union_comm (sliceSegment s.1), ← union_assoc] at h
    by_cases hZ : IsPreconnected (K ∪ B)
    · exact ih hp hK (fun t ht => hS t (Finset.mem_insert_of_mem ht)) hdisS
        ⟨⟨_, Or.inl ha⟩, hZ⟩
    · obtain ⟨η, hη, hηδ⟩ := exists_twist_width hs.pos
      obtain ⟨p', hp', hkeep⟩ := hs.exists_move hη hηδ hp
      refine ih hp' (hK.moveSet hη hηδ hs) (fun t ht => ?_) hdisS ⟨?_,
        hs.isPreconnected_moveSet_union hη hηδ hK hB hBdis hT hZ⟩
      · exact hkeep _ _ (hS t (Finset.mem_insert_of_mem ht))
          (hdis (Finset.mem_insert_self s S) (Finset.mem_insert_of_mem ht) fun h => hsS (h ▸ ht))
      · refine ⟨axisPoint (movePath hη s.1 s.2 s.1, s.1), Or.inl ?_⟩
        refine (axisPoint_mem_moveSet_iff_movePath hη hηδ hs (mem_prod.2
          ⟨focalDisc_subset_thickening hη.le hηδ (movePath_mem hη s.1), ?_, ?_⟩)).2 (Or.inl rfl)
        · show s.1 - s.2 < s.1; linarith [hs.pos]
        · show s.1 < s.1 + s.2; linarith [hs.pos]

end BranchedCover
