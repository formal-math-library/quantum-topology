/-
A twist and a braiding of a star in the pair of pants.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsTwist
import Canon.Lemmas.BordismPresentation.GenusZero.TwistShift
import Canon.Lemmas.FurtherTheory.GraphMarking.Image
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.CyclicOrder
import Canon.Lemmas.Surface.PantsType
import Canon.FurtherNotions.SeamMoves.Witnesses.Braiding

/-!
# A twist and a braiding of a star

The standard marking of the pair of pants by a star has a leg to each boundary circle.  A twist
about a curve parallel to the outer circle turns the leg to this circle once about the holes, and
no isotopy which fixes the boundary undoes it.  A braiding changes the cyclic order of the legs.

## Main results

* `FurtherNotions.SeamMoves.exists_isDehnTwistMove_star`, `exists_isBraidingMove_star`
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.PantsModel FurtherTheory
open BordismPresentation.TwistShift
open FurtherTheorems.MaximalMarkings (image_edges_ne isCutComponent_empty_iff lowerHalf
  seamsIn_interior)

noncomputable section

namespace FurtherNotions.SeamMoves

/-- A homeomorphism which fixes the boundary and keeps a star has no shift. -/
theorem shift_eq_zero_of_star {G D : Set (Set ℂ)} (hG : IsStandardGraph 2 pantsHoles G D)
    {k : Pants ≃ₜ Pants} (hk : k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants))
    (h : (fun A => k '' A) '' ((fun s => lift '' s) '' G) = (fun s => lift '' s) '' G) {w : ℝ}
    (hw : IsShift k w) : w = 0 := by
  obtain ⟨ha, -, v, hv, hv', rfl, rfl⟩ := id hG
  have hsub : ∀ {p}, p ∈ vertices 2 pantsHoles → segment ℝ v p ⊆ pants.carrier := fun hp =>
    carrier_eq ▸ (hG.edge (mem_image_of_mem _ hp)).1
  have hl : leftPoint ∈ vertices 2 pantsHoles := by simp [vertices_eq]
  have ho : outerPoint ∈ vertices 2 pantsHoles := by simp [vertices_eq]
  -- each leg is kept
  have hleg : ∀ p ∈ vertices 2 pantsHoles,
      k '' (lift '' segment ℝ v p) = lift '' segment ℝ v p := by
    intro p hp
    obtain ⟨_, ⟨q, hq, rfl⟩, hqp⟩ := h.subset
      (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ hp)))
    obtain ⟨z, hz, hzp⟩ := hqp.superset
      ⟨lift p, mem_image_of_mem _ (right_mem_segment ℝ v p), hk _ (lift_vertex_mem_boundary hp)⟩
    rw [injOn_lift (hsub hq hz) (vertices_subset hp).1 hzp] at hz
    by_cases hpq : p = q
    · exact hpq ▸ hqp.symm
    · exact absurd (inner_eq ▸ segment_sdiff_subset ha hv hv' hq ⟨hz, hpq⟩) (vertices_subset hp).2
  set A : Set Pants := lift '' segment ℝ v leftPoint ∪ lift '' segment ℝ v outerPoint
  have hA : IsPreconnected A := IsPreconnected.union (lift v)
    (mem_image_of_mem _ (left_mem_segment ℝ _ _)) (mem_image_of_mem _ (left_mem_segment ℝ _ _))
    ((convex_segment _ _).isPreconnected.image lift (continuousOn_lift.mono (hsub hl)))
    ((convex_segment _ _).isPreconnected.image lift (continuousOn_lift.mono (hsub ho)))
  have hkA : MapsTo k A A := fun x hx => hx.imp
    (fun hx => (hleg _ hl).subset (mem_image_of_mem k hx))
    fun hx => (hleg _ ho).subset (mem_image_of_mem k hx)
  have hlow : ∀ x ∈ A, ((x : ℂ) + 1).im < 0 := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · rw [val_lift (hsub hl hz)]
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      simp [leftPoint]
      nlinarith
    · rw [val_lift (hsub ho hz)]
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      simp [outerPoint]
      nlinarith
  have hslit : ∀ x ∈ A, (x : ℂ) + 1 ∈ Complex.slitPlane := fun x hx =>
    Complex.mem_slitPlane_iff.2 (Or.inr (hlow x hx).ne)
  have harg : ∀ x ∈ A, ContinuousAt (fun y : Pants => Complex.arg ((y : ℂ) + 1)) x :=
    fun x hx => ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hslit x hx))
      (continuous_subtype_val.add continuous_const).continuousAt
  set Φ : Pants → ℝ := fun x => Complex.arg ((k x : ℂ) + 1) - Complex.arg ((x : ℂ) + 1)
  have hΦ : ContinuousOn Φ A := fun x hx =>
    (((harg _ (hkA hx)).comp k.continuous.continuousAt).sub (harg x hx)).continuousWithinAt
  rw [hw.eq_of_continuousOn hA (.inl (mem_image_of_mem _ (right_mem_segment ℝ _ _)))
    (.inr (mem_image_of_mem _ (right_mem_segment ℝ _ _))) hΦ fun x _ => by
      rw [Circle.exp_sub, exp_arg (add_one_ne_zero _), exp_arg (add_one_ne_zero _)]]
  simp [Φ, hk _ (lift_vertex_mem_boundary hl), hk _ (lift_vertex_mem_boundary ho)]

/-- From a marking of the pair of pants by a star a twist move leads to a marking which is not
isotopic to it. -/
theorem exists_isDehnTwistMove_star : ∃ M M' : FurtherTheory.Marking eSurface,
    M.curves = ∅ ∧ IsDehnTwistMove M M' ∧ ¬ M ≈ M' := by
  obtain ⟨M, G, D, hG, hM, hE, -⟩ := exists_star
  obtain ⟨t, ht, hform⟩ := TwistMoveWitness.exists_twist_turn
  obtain ⟨M', hM'⟩ := Marking.exists_isImage (X := eSurface) t M
  refine ⟨M, M', hM, ⟨_, t, .inr ⟨lift '' sphere 0 2, isBoundaryCircle_lift (mem_insert _ _),
    TwistMoveWitness.coboundAnnulus_core⟩, ht, hM'⟩, ?_⟩
  rintro ⟨k, hk, hkM⟩
  obtain ⟨htf, hts⟩ := isShift_of_turn hform
  have hk0 : IsShift (k : Pants ≃ₜ Pants) 0 :=
    isShift_one.of_isotopic le_rfl (Homeomorph.mem_isotopicToOne.1 hk).symm
  have := shift_eq_zero_of_star hG (mul_mem (inv_mem k.2) htf)
    (hE ▸ (hM'.trans hkM.symm).2.2.1.symm) ((hk0.inv k.2).mul hts htf)
  linarith [Real.pi_pos]

/-- From a marking of the pair of pants by a star a braiding leads to its preimage under the half
twist.  No homeomorphism which keeps the orientation and fixes the boundary matches the edges. -/
theorem exists_isBraidingMove_star : ∃ (M M' : FurtherTheory.Marking eSurface) (G D : Set (Set ℂ)),
    IsStandardGraph 2 pantsHoles G D ∧ M.curves = ∅ ∧ M'.curves = ∅ ∧
      M.edges = (fun s => lift '' s) '' G ∧ M.distinguished = (fun s => lift '' s) '' D ∧
      M'.edges = (fun s => lift '' (halfTwist ⁻¹' s)) '' G ∧
      M'.distinguished = (fun s => lift '' (halfTwist ⁻¹' s)) '' D ∧ IsBraidingMove M M' ∧
      ∀ k : homeoGroup eSurface.orientation (∅ : Set Pants),
        (fun A => (k : Pants ≃ₜ Pants) '' A) '' M.edges ≠ M'.edges := by
  obtain ⟨M, G, D, hG, hM, hE, hD⟩ := exists_star
  have hpts : ∀ N : FurtherTheory.Marking eSurface, N.curves = ∅ → N.points = ∅ := fun N hN =>
    subset_empty_iff.1 (N.points_subset.trans (by simp [hN]))
  have hs : ∀ {φ : ℂ → Pants}, IsCutComponent (𝓡∂ 2) ∅ (φ '' openHoledDisc 2 pantsHoles) →
      ∀ N : FurtherTheory.Marking eSurface, ∀ T ⊆ N.edges,
        seamsIn T (φ '' openHoledDisc 2 pantsHoles) = T := fun hU N _ hT =>
    (isCutComponent_empty_iff eSurface isOfType_pantsSurface).1 hU ▸ seamsIn_interior N hT
  have hU := isPieceChart_lift.2.2.1
  obtain ⟨M', hb, hc, -, he, hd⟩ := exists_braiding_star hG (M := M) (φ := lift)
    ⟨by simpa [hM, hpts M hM] using isPieceChart_lift, by rw [hs hU M _ subset_rfl, hE],
      by rw [hs hU M _ M.distinguished_subset, hD]⟩
  have hM' := hc.trans hM
  rw [hs hU M' _ subset_rfl, image_image] at he
  rw [hs hU M' _ M'.distinguished_subset, image_image] at hd
  refine ⟨M, M', G, D, hG, hM, hM', hE, hD, he, hd, hb, fun k => ?_⟩
  obtain ⟨-, -, G', D', φ, hG', ⟨hφ, h', -⟩, ⟨hψ, h, -⟩, -⟩ := isBraidingMove_iff_chart.1 hb
  rw [hM', hpts M' hM', empty_union] at hφ
  rw [hM, hpts M hM, empty_union] at hψ
  have hlow : ∀ A ∈ G', A ⊆ lowerHalf 2 pantsHoles := by
    refine fun A hA z hz => ⟨(hG'.edge hA).1 hz, ?_⟩
    obtain ⟨-, -, v, -, hv, rfl, -⟩ := hG'
    obtain ⟨p, hp, rfl⟩ := hA
    refine (convex_halfSpace_im_le 0).segment_subset (x := v) (y := p) ?_ ?_ hz
    · exact hv.le.trans (by norm_num)
    · rw [vertices_eq] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num [leftPoint, rightPoint, outerPoint]
  refine image_edges_ne isOfType_pantsSurface hM' hφ ?_ ?_ k
  · rw [← hs hψ.2.2.1 M _ subset_rfl, h]
    exact forall_mem_image.2 fun A hA => image_mono (hlow A hA)
  · rw [← hs hφ.2.2.1 M' _ subset_rfl, h']
    exact forall_mem_image.2 fun A hA => image_mono (hlow A hA)

end FurtherNotions.SeamMoves
