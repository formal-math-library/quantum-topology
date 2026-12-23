/-
Two balls glued along discs of their boundary spheres.
-/
import Canon.Bridge.Proofs.KneserMilnor.DiscGlue

/-!
# Two balls glued along discs

Two balls glued along discs of their boundary spheres make a ball: each goes onto a half of the
ball with its disc on the equator.  On its sphere lies what is left of the spheres of both.

## Main results

* `Canon.ShadowRow.exists_ballGlue`: two balls.
-/

open Set Metric Function KneserMilnor

noncomputable section

namespace Canon.ShadowRow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev B3 : Set E3 := closedBall 0 1

/-- The ball goes onto its upper half with a given disc of the sphere on the equator. -/
theorem exists_halfBallMap {d : ℂ → TwoSphere} (hd : IsDiscMap d) :
    ∃ e : E3 → E3, ContinuousOn e B3 ∧ BijOn e B3 halfBall ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, e (d w) = face w) ∧
      ∀ x ∈ B3, (e x ∈ frontier halfBall ↔ ‖x‖ = 1) := by
  classical
  obtain ⟨φ, hφ⟩ := Canon.exists_homeomorph_closedBall_of_convex (C := halfBall)
    ((convex_closedBall _ _).inter
      (convex_halfSpace_ge (EuclideanSpace.proj (2 : Fin 3)).isLinear 0))
    isClosed_halfBall
    ⟨EuclideanSpace.single 2 (1 / 2 : ℝ), by
      rw [interior_halfBall]
      constructor <;> simp; norm_num⟩
    (isBounded_closedBall.subset inter_subset_left)
  have hface : ∀ w ∈ closedBall (0 : ℂ) 1, face w ∈ frontier halfBall := fun w hw => by
    rw [frontier_halfBall]
    exact ⟨(norm_face w).trans_le (mem_closedBall_zero_iff.1 hw), (face_two w).ge,
      .inr (face_two w)⟩
  let d' : ℂ → TwoSphere := fun w =>
    if h : w ∈ closedBall (0 : ℂ) 1 then
      ⟨φ ⟨face w, isClosed_halfBall.frontier_subset (hface w h)⟩,
        mem_sphere_zero_iff_norm.2 ((hφ _).2 (hface w h))⟩
    else d 0
  have hd' : ∀ w (h : w ∈ closedBall (0 : ℂ) 1),
      (d' w : E3) = φ ⟨face w, isClosed_halfBall.frontier_subset (hface w h)⟩ := fun w h => by
    simp only [d', dif_pos h]
  have hdd' : IsDiscMap d' := by
    refine ⟨Topology.IsEmbedding.subtypeVal.continuousOn_iff.2
      (continuousOn_iff_continuous_domRestrict.2 ?_), fun w hw v hv e => ?_⟩
    · exact (continuous_subtype_val.comp (φ.continuous.comp ((continuous_face.comp
        continuous_subtype_val).subtype_mk fun w : closedBall (0 : ℂ) 1 =>
          isClosed_halfBall.frontier_subset (hface w w.2)))).congr fun w => (hd' w w.2).symm
    · have h := congrArg Subtype.val e
      rw [hd' w hw, hd' v hv] at h
      exact injective_face (congrArg Subtype.val (φ.injective (Subtype.ext h)))
  obtain ⟨θ, hθ⟩ := exists_homeomorph_sphere_of_disc hd hdd'
  let T := radialHomeomorph θ
  have hT : ∀ x ∈ B3, T x ∈ B3 := fun x hx => by
    rwa [mem_closedBall_zero_iff, norm_radialHomeomorph, ← mem_closedBall_zero_iff]
  let e : E3 → E3 := fun x => if h : x ∈ B3 then φ.symm ⟨T x, hT x h⟩ else 0
  have he : ∀ x (h : x ∈ B3), e x = φ.symm ⟨T x, hT x h⟩ := fun x h => dif_pos h
  refine ⟨e, continuousOn_iff_continuous_domRestrict.2 ?_, ⟨fun x hx => ?_, fun x hx y hy h => ?_,
    fun z hz => ?_⟩, fun w hw => ?_, fun x hx => ?_⟩
  · exact (continuous_subtype_val.comp (φ.symm.continuous.comp ((T.continuous.comp
      continuous_subtype_val).subtype_mk fun x : B3 => hT x x.2))).congr fun x => (he x x.2).symm
  · rw [he x hx]
    exact (φ.symm _).2
  · rw [he x hx, he y hy] at h
    exact T.injective (congrArg Subtype.val (φ.symm.injective (Subtype.ext h)))
  · have h : T.symm (φ ⟨z, hz⟩ : E3) ∈ B3 := by
      rw [mem_closedBall_zero_iff, ← norm_radialHomeomorph θ, T.apply_symm_apply,
        ← mem_closedBall_zero_iff]
      exact (φ ⟨z, hz⟩).2
    refine ⟨_, h, ?_⟩
    simp [he _ h]
  · rw [he _ (sphere_subset_closedBall (d w).2)]
    have h : (⟨T (d w : E3), hT _ (sphere_subset_closedBall (d w).2)⟩ : B3) =
        φ ⟨face w, isClosed_halfBall.frontier_subset (hface w hw)⟩ := by
      refine Subtype.ext ?_
      show T (d w : E3) = _
      rw [radialHomeomorph_coe, hθ w hw, hd' w hw]
    rw [h, φ.symm_apply_apply]
  · rw [he x hx, ← hφ, φ.apply_symm_apply]
    exact iff_of_eq (congrArg (· = 1) (norm_radialHomeomorph θ x))

/-- A point of the sphere keeps norm one exactly off the open disc. -/
theorem norm_eq_one_iff_of_halfBallMap {d : ℂ → TwoSphere} {e : E3 → E3}
    (hb : BijOn e B3 halfBall) (hd : ∀ w ∈ closedBall (0 : ℂ) 1, e (d w) = face w)
    (hf : ∀ x ∈ B3, (e x ∈ frontier halfBall ↔ ‖x‖ = 1)) {x : E3} (hx : x ∈ B3) :
    ‖e x‖ = 1 ↔ ‖x‖ = 1 ∧ ∀ w ∈ ball (0 : ℂ) 1, x ≠ d w := by
  constructor
  · intro h
    refine ⟨(hf x hx).1 ?_, fun w hw e' => ?_⟩
    · obtain ⟨-, h2⟩ := hb.mapsTo hx
      rw [frontier_halfBall]
      exact ⟨h.le, h2, .inl h⟩
    · rw [e', hd w (ball_subset_closedBall hw), norm_face] at h
      exact (mem_ball_zero_iff.1 hw).ne h
  · rintro ⟨h, hne⟩
    have hfr := (hf x hx).2 h
    rw [frontier_halfBall] at hfr
    obtain ⟨h1, -, h3 | h3⟩ := hfr
    · exact h3
    obtain ⟨w, hw⟩ := exists_eq_face h3
    have hw1 : w ∈ closedBall (0 : ℂ) 1 := by rwa [mem_closedBall_zero_iff, ← norm_face, hw]
    rw [← hw, norm_face]
    refine le_antisymm (mem_closedBall_zero_iff.1 hw1) (not_lt.1 fun hlt => ?_)
    exact hne w (mem_ball_zero_iff.2 hlt)
      (hb.injOn hx (sphere_subset_closedBall (d w).2) ((hd w hw1).trans hw).symm)

/-- **Two balls glued along discs of their spheres** make a ball: they meet in the common disc,
and its sphere is what is left of theirs. -/
theorem exists_ballGlue {d d' : ℂ → TwoSphere} (hd : IsDiscMap d) (hd' : IsDiscMap d') :
    ∃ e : Bool → E3 → E3, (∀ s, ContinuousOn (e s) B3 ∧ InjOn (e s) B3) ∧
      e false '' B3 ∪ e true '' B3 = B3 ∧
      (∀ x ∈ B3, ∀ y ∈ B3, (e false x = e true y ↔
        ∃ w ∈ closedBall (0 : ℂ) 1, x = d w ∧ y = d' w)) ∧
      ∀ s, ∀ x ∈ B3, (‖e s x‖ = 1 ↔ ‖x‖ = 1 ∧ ∀ w ∈ ball (0 : ℂ) 1, x ≠ cond s d' d w) := by
  have hd'' : IsDiscMap fun w => d' (-w) :=
    ⟨hd'.continuousOn.comp continuous_neg.continuousOn fun w hw => by simpa using hw,
      hd'.injOn.comp neg_injective.injOn fun w hw => by simpa using hw⟩
  obtain ⟨e, hc, hb, he, hf⟩ := exists_halfBallMap hd
  obtain ⟨e', hc', hb', he', hf'⟩ := exists_halfBallMap hd''
  have he'' : ∀ w ∈ closedBall (0 : ℂ) 1, -e' (d' w) = face w := fun w hw => by
    have h := he' (-w) (by simpa using hw)
    rw [neg_neg, face_neg] at h
    rw [h, neg_neg]
  refine ⟨fun s => cond s (fun x => -e' x) e, fun s => ?_, ?_, fun x hx y hy => ⟨fun h => ?_, ?_⟩,
    fun s x hx => ?_⟩
  · cases s
    · exact ⟨hc, hb.injOn⟩
    · exact ⟨hc'.neg, neg_injective.comp_injOn hb'.injOn⟩
  · show e '' B3 ∪ (Neg.neg ∘ e') '' B3 = B3
    rw [image_comp, hb.image_eq, hb'.image_eq]
    ext z
    simp only [halfBall, mem_union, image_neg_eq_neg, mem_neg, mem_inter_iff,
      mem_closedBall_zero_iff, mem_ofPred_eq, norm_neg, PiLp.neg_apply, neg_nonneg]
    refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
    rcases le_total 0 (z 2) with h2 | h2
    exacts [.inl ⟨h, h2⟩, .inr ⟨h, h2⟩]
  · change e x = -e' y at h
    obtain ⟨h1, h2⟩ := hb.mapsTo hx
    have h2' : 0 ≤ e' y 2 := (hb'.mapsTo hy).2
    have h0 : e x 2 = 0 := le_antisymm (by rw [h]; simpa using h2') h2
    obtain ⟨w, hw⟩ := exists_eq_face h0
    have hw1 : w ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, ← norm_face, hw]
      exact mem_closedBall_zero_iff.1 h1
    refine ⟨w, hw1, hb.injOn hx (sphere_subset_closedBall (d w).2) ((he w hw1).trans hw).symm,
      hb'.injOn hy (sphere_subset_closedBall (d' w).2) (neg_injective ?_)⟩
    rw [he'' w hw1, hw, h]
  · rintro ⟨w, hw, rfl, rfl⟩
    exact (he w hw).trans (he'' w hw).symm
  · cases s
    · exact norm_eq_one_iff_of_halfBallMap hb he hf hx
    · show ‖-e' x‖ = 1 ↔ _
      rw [norm_neg, norm_eq_one_iff_of_halfBallMap hb' he' hf' hx]
      refine and_congr_right fun _ => ⟨fun h w hw => ?_, fun h w hw => h (-w) (by simpa using hw)⟩
      simpa using h (-w) (by simpa using hw)

end Canon.ShadowRow

end
