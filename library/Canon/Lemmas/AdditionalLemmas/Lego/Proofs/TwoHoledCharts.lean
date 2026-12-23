/-
The charts of two pairs of pants which have two curves in common.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Gluing

/-!
# Two pairs of pants with two common curves

Let the holes of two pairs of pants lie crosswise over the two curves of a marking of a surface with
two boundary circles.  Then the closed pairs of pants cover the surface, and after a change of the
parameters of the holes the mirror matches them.  So a homeomorphism exchanges the pairs of pants.

## Main results

* `AdditionalLemmas.Lego.exists_gluing_of_twoHoled`: the charts.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Surface Surface.Planar
open BordismPresentation BordismPresentation.Markings BordismPresentation.GenusZero

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {φ ψ : ℂ → S} {g : ℕ}

/-- **Two pairs of pants with two common curves**, whose holes lie crosswise over the curves. -/
theorem exists_gluing_of_twoHoled (hS : IsOfType S g 2 0) (hφ : M.IsStandardChart φ)
    (hψ : M.IsStandardChart ψ)
    (hd : Disjoint (φ '' openHoledDisc 2 pantsHoles) (ψ '' openHoledDisc 2 pantsHoles))
    (hM : M.curves = {φ '' holeCircle 1, φ '' holeCircle (-1)})
    (hr : ψ '' holeCircle (-1) = φ '' holeCircle 1)
    (hl : ψ '' holeCircle 1 = φ '' holeCircle (-1)) :
    ∃ f : Bool → ℂ → S, (∀ i, M.IsStandardChart (f i)) ∧
      IsGluing X M.curves (M.points ∪ X.markedPoints) (!·) f ∧
        (∀ C ∈ circles 2 pantsHoles, f true '' C = φ '' C ∧ f false '' C = ψ '' C) ∧
          ∀ s ∈ standardSeams, EqOn (f true) φ s ∧ EqOn (f false) ψ s := by
  have := X.t2Space
  -- the parameters of the holes
  obtain ⟨ψ', hψ', ho, hC, hs, hm, hψr⟩ := exists_mirrorChart hφ hψ (Or.inr hd)
    (hM ▸ Or.inl rfl) rfl hr
  obtain ⟨φ', hφ', ho', hC', hs', hm', hφr⟩ := exists_mirrorChart hψ' hφ (Or.inr (ho ▸ hd.symm))
    (hM ▸ Or.inr rfl : φ '' holeCircle (-1) ∈ M.curves) ((hC _ right_mem_circles).trans hl) rfl
  let f : Bool → ℂ → S := fun i => if i then φ' else ψ'
  have hf : ∀ i, M.IsStandardChart (f i) := by rintro (_ | _); exacts [hψ', hφ']
  have hfd : ∀ i, Disjoint (f i '' openHoledDisc 2 pantsHoles)
      (f (!i) '' openHoledDisc 2 pantsHoles) := by
    rintro (_ | _)
    · show Disjoint (ψ' '' _) (φ' '' _)
      rw [ho, ho']
      exact hd.symm
    · show Disjoint (φ' '' _) (ψ' '' _)
      rwa [ho, ho']
  have hfm : ∀ i, ∀ u : ℂ, ‖u‖ = 1 / 2 → f (!i) (mirror (1 + u)) = f i (1 + u) := by
    rintro (_ | _) u hu
    · exact hm' u hu
    · exact (hm u hu).trans (hφr u hu).symm
  have hmir : ∀ i z, IsHole z → f (!i) (mirror z) = f i z := by
    have key : ∀ i z, ‖z - 1‖ = 1 / 2 → f (!i) (mirror z) = f i z := fun i z h => by
      have := hfm i (z - 1) h
      rwa [add_sub_cancel] at this
    rintro i z (h | h)
    · exact key i z h
    · have := key (!i) (mirror z) ((norm_mirror z).1.trans h)
      rwa [FusionWitness.mirror_mirror, Bool.not_not, eq_comm] at this
  -- the curves are those of the right holes
  have hcurve : ∀ c ∈ M.curves, ∃ i, f i '' holeCircle 1 = c := by
    intro c hc
    rw [hM] at hc
    rcases hc with rfl | rfl
    · exact ⟨true, hC' _ right_mem_circles⟩
    · exact ⟨false, (hC _ right_mem_circles).trans hl⟩
  have hcurve' : ∀ i, f i '' holeCircle 1 ∈ M.curves := by
    rw [hM]
    rintro (_ | _)
    · exact Or.inr ((hC _ right_mem_circles).trans hl)
    · exact Or.inl (hC' _ right_mem_circles)
  have hhole : ∀ i z, IsHole z → ∃ j, f i z ∈ f j '' holeCircle 1 := by
    rintro i z (h | h)
    · exact ⟨i, mem_image_of_mem _ (mem_sphere_iff_norm.2 h)⟩
    · exact ⟨!i, hmir i z (Or.inr h) ▸ mem_image_of_mem _ (mem_sphere_iff_norm.2
        ((norm_mirror z).1.trans h))⟩
  have hin : ∀ i z, IsHole z → f i z ∉ I.boundary S := fun i z hz => by
    obtain ⟨j, hj⟩ := hhole i z hz
    exact disjoint_left.1 (M.disjoint_boundary _ (hcurve' j)) hj
  have hside : ∀ i j w z, w ∈ holedDisc 2 pantsHoles → ‖z - 1‖ = 1 / 2 → f i w = f j z →
      ‖w - 1‖ ≤ 5 / 8 ∧ i = j ∨ ‖w + 1‖ ≤ 5 / 8 := by
    intro i j w z hw hz e
    rw [← add_sub_cancel 1 z] at e
    obtain rfl | rfl := Bool.eq_or_eq_not i j
    · exact Or.inl ⟨(norm_le_of_apply_eq (hf i).1 (hf !i).1 (hfd i) (hfm i) hz hw).1 e, rfl⟩
    · exact Or.inr ((norm_le_of_apply_eq (hf j).1 (hf !j).1 (hfd j) (hfm j) hz hw).2 e)
  have hout : ∀ i, IsBoundaryCircle I (f i '' sphere 0 2) := fun i => by
    refine ((hf i).1.2.2.2.2.1 _ outer_mem_circles).2.resolve_left fun h => ?_
    obtain ⟨j, hj⟩ := hcurve _ h
    have ho : outerPoint ∈ sphere (0 : ℂ) 2 := by simp [outerPoint]
    obtain ⟨z, hz, e⟩ := hj.symm.subset (mem_image_of_mem (f i) ho)
    have h2 := mem_sphere_zero_iff_norm.1 ho
    have h3 := norm_sub_norm_le outerPoint 1
    have h4 := norm_sub_norm_le outerPoint (-1)
    rw [norm_neg, norm_one, sub_neg_eq_add] at h4
    rw [norm_one] at h3
    rcases hside i j _ z (circle_subset outer_mem_circles ho) (mem_sphere_iff_norm.1 hz) e.symm
      with h | h
    · linarith [h.1]
    · linarith
  have hbd : ∀ i z, ‖z‖ = 2 → f i z ∈ I.boundary S := fun i z hz => by
    obtain ⟨y, -, hy⟩ := hout i
    exact connectedComponentIn_subset _ y
      (hy.subset (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)))
  -- the closed pairs of pants cover the surface
  have hcov : ∀ x, ∃ i, ∃ z ∈ holedDisc 2 pantsHoles, f i z = x := by
    let B : Set S := {x | ∃ i, ∃ z ∈ holedDisc 2 pantsHoles, ‖z‖ < 2 ∧ f i z = x}
    let A : Set S := ⋃ i, f i '' holedDisc 2 pantsHoles
    have hA : IsClosed A := isClosed_iUnion_of_finite fun i =>
      (isCompact_closedPants.image_of_continuousOn (hf i).1.1).isClosed
    have hB : IsOpen B := by
      have hneck : ∀ i z, ‖z - 1‖ = 1 / 2 → B ∈ 𝓝 (f i z) := fun i z hz => by
        obtain ⟨k, hk, hki, hku, hkm, -⟩ := exists_neckChart (hf i).1 (hf !i).1 (Or.inr (hfd i))
          (hfm i)
        rw [← add_sub_cancel 1 z, ← hku _ hz]
        refine mem_of_superset ((isOpen_image_planeMap I X.finrank_eq_two isOpen_neck hk
          hki).mem_nhds (mem_image_of_mem k (by constructor <;> rw [hz] <;> norm_num))) ?_
        rintro _ ⟨v, hv, rfl⟩
        rcases hkm v hv with ⟨y, hy, h, e⟩ | ⟨y, hy, h, e⟩
        · have := norm_add_le (y - 1) 1
          rw [sub_add_cancel, norm_one] at this
          exact ⟨i, y, hy, by linarith, e⟩
        · have := norm_sub_le (y + 1) 1
          rw [add_sub_cancel_right, norm_one] at this
          exact ⟨!i, y, hy, by linarith, e⟩
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨i, z, hz, hn, rfl⟩
      rcases open_or_outer_or_hole hz with h | h | h | h
      · refine mem_of_superset ((isOpen_image_planeMap I X.finrank_eq_two (isOpen_openHoledDisc 2 _)
          ((hf i).1.1.mono (openHoledDisc_subset 2 _)) (hf i).1.2.1).mem_nhds
            (mem_image_of_mem _ h)) ?_
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨i, w, openHoledDisc_subset 2 _ hw, (mem_openHoledDisc_pants.1 hw).1, rfl⟩
      · exact absurd h hn.ne
      · exact hneck i z h
      · rw [← hmir i z (Or.inr h)]
        exact hneck _ _ ((norm_mirror z).1.trans h)
    have hBA : B ⊆ A := fun x ⟨i, z, hz, _, h⟩ => mem_iUnion.2 ⟨i, z, hz, h⟩
    have h1 : I.interior S ⊆ B := by
      refine IsPreconnected.subset_left_of_subset_union hB hA.isOpen_compl
        (disjoint_compl_right.mono_left hBA) (fun x hx => ?_) ?_
        (isConnected_interior X hS).isPreconnected
      · by_cases hxA : x ∈ A
        · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hxA
          refine Or.inl ⟨i, z, hz, (mem_closedPants.1 hz).1.lt_of_ne fun h => ?_, rfl⟩
          exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 (hbd i z h) hx
        · exact Or.inr hxA
      · have h : IsHole (3 / 2) := Or.inl (by norm_num)
        obtain ⟨C, hC, hzC⟩ := h.exists_circle
        refine ⟨f true (3 / 2), ?_, true, 3 / 2, circle_subset hC hzC, by norm_num, rfl⟩
        exact not_not.1 fun h' => hin true _ h ((I.isBoundaryPoint_iff_not_isInteriorPoint _).2 h')
    have h2 : univ ⊆ A := (ModelWithCorners.dense_interior (I := I) (M := S)).closure_eq ▸
      closure_minimal (h1.trans hBA) hA
    exact fun x => mem_iUnion.1 (h2 (mem_univ x))
  refine ⟨f, hf, ⟨fun i => (hf i).1, fun i j hij => ?_, hcov, hbd, fun i j z w hz hw e => ?_, hin,
    fun i j z w hz hw e => ?_, hmir⟩, fun C h => ⟨hC' C h, hC C h⟩,
      fun s h => ⟨hs' s h, hs s h⟩⟩
  · obtain rfl := Bool.eq_not_iff.2 hij.symm
    exact hfd i
  · -- otherwise there is only one boundary circle
    by_contra hij
    obtain ⟨γ, -, -, -, hγ, -, hγm⟩ := exists_marked_circles X hS
    have hzw : f i '' sphere 0 2 = f j '' sphere 0 2 := by
      have hz' := mem_image_of_mem (f i) (mem_sphere_zero_iff_norm.2 hz)
      have hw' := mem_image_of_mem (f j) (mem_sphere_zero_iff_norm.2 hw)
      obtain ⟨x, -, hx⟩ := hout i
      obtain ⟨y, -, hy⟩ := hout j
      rw [hx] at hz' ⊢
      rw [hy, ← e] at hw'
      rw [hy, connectedComponentIn_eq hz', connectedComponentIn_eq hw']
    have hp : ∀ p ∈ X.markedPoints, p = f i outerPoint := fun p hp => by
      have hpb := X.markedPoints_subset hp
      refine FurtherTheory.DistinguishedCircle.eq_vertex_of_mem (hf i).1 outer_mem_circles
        (by simp [PantsModel.vertices_eq]) (by simp [outerPoint]) (Or.inr hp) ?_
      obtain ⟨k, y, hy, rfl⟩ := hcov p
      rcases open_or_outer_or_hole hy with h | h | h
      · exact absurd hpb (mem_region.1 (subset_region (hf k).1.2.2.1 (mem_image_of_mem _ h))).1
      · have h' := mem_image_of_mem (f k) (mem_sphere_zero_iff_norm.2 h)
        obtain rfl | rfl := Bool.eq_or_eq_not k i
        exacts [h', hzw ▸ Bool.eq_not_iff.2 (Ne.symm hij) ▸ h']
      · exact absurd hpb (hin k y h)
    have h01 : γ 0 1 = γ 1 1 :=
      (hp _ (hγm ▸ mem_range_self 0)).trans (hp _ (hγm ▸ mem_range_self 1)).symm
    exact disjoint_left.1 (hγ zero_ne_one) (mem_range_self 1) (h01 ▸ mem_range_self 1)
  · refine ((hside i j z w ?_ hw e).resolve_right fun h => ?_).2
    · exact circle_subset right_mem_circles (mem_sphere_iff_norm.2 hz)
    · have := norm_sub_le (z + 1) (z - 1)
      rw [show z + 1 - (z - 1) = 2 by ring, Complex.norm_ofNat] at this
      linarith

end AdditionalLemmas.Lego
