/-
Pictures moved by motions of space.
-/
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Halves
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.UsedPicture
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Star

/-!
# Moved pictures

A motion that keeps the used cones and carries the used tubes, fibre by fibre, onto those of other
arcs carries a picture of the one used part to one of the other, the angles moved in the fibres.

## Main results

* `Canon.CraneYetter.UsedPicture.exists_moved`: the moved picture.
-/

open Set Function Metric

noncomputable section

namespace Canon.CraneYetter

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- **The moved picture.** -/
theorem UsedPicture.exists_moved {B B' : BlockArcs} {K : Set (Fin 5)} {J : Set (Fin 10)}
    {X : Type*} [TopologicalSpace X] {R : Set X} {face : Fin 5 → Set X}
    {faceCoord faceCoord' : Fin 5 → X → ℂ × ℝ} {rim : Fin 10 → Set X}
    {angle angle' : Fin 10 → X → Circle} (P : UsedPicture B K J R face faceCoord rim angle)
    (G : E ≃ₜ E)
    (hcone : ∀ k ∈ K,
      G '' modelCone k = modelCone k ∧ G '' modelConeBoundary k = modelConeBoundary k)
    (g : Fin 10 → ℝ → ℂ → ℂ)
    (hg : ∀ j ∈ J, ∀ s, BijOn (g j s) (closedBall 0 1) (closedBall 0 1) ∧
      BijOn (g j s) (sphere 0 1) (sphere 0 1))
    (htube : ∀ j ∈ J, ∃ σ : ℝ → ℝ, Surjective σ ∧ ∀ s e, ‖e‖ ≤ 1 →
      ribbonTube (B'.arc j) (σ s, g j s e) 1 = ribbonTube (B.arc j) (s, e) 1 ∧
        (ribbonTube (B.arc j) (s, e) 1 ≤ 383 / 16 →
          G (ribbonTube (B.arc j) (s, e)) = ribbonTube (B'.arc j) (σ s, g j s e)))
    (hcoord : ∀ k ∈ K, ∀ y ∈ R ∩ face k, fingerPoint k (faceCoord k y) ∈ modelConeBoundary k →
      G (fingerPoint k (faceCoord k y)) = fingerPoint k (faceCoord' k y))
    (hangle : ∀ j ∈ J, ∀ y ∈ R ∩ rim j, ∀ s,
      P.picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle j y : ℂ))) →
        (angle' j y : ℂ) = g j s (angle j y : ℂ)) :
    ∃ (P' : UsedPicture B' K J R face faceCoord' rim angle') (T : SphereThree ≃ₜ SphereThree),
      (∀ y, P'.picture y = T (P.picture y)) ∧ T northPole = northPole ∧
        ∀ q, T (toSphereThree q) = toSphereThree (G q) := by
  obtain ⟨T, hT⟩ := exists_sphereHomeomorph G
  have hTn : T northPole = northPole := by
    by_contra h
    obtain ⟨q, hq⟩ := (eq_northPole_or_exists _).resolve_left h
    rw [← G.apply_symm_apply q, ← hT] at hq
    exact toSphereThree_ne_northPole _ (T.injective hq)
  have himage : ∀ U : Set E, T '' (toSphereThree '' U) = toSphereThree '' (G '' U) := fun U => by
    simp only [image_image, hT]
  have e24 : (24 : ℝ) - 1 / 16 = 383 / 16 := by norm_num
  have hball : ∀ j ∈ J, ∀ s, BijOn (g j s) (ball 0 1) (ball 0 1) := fun j hj s => by
    obtain ⟨h1, h2⟩ := hg j hj s
    have h := (h1.injOn.mono sdiff_subset).bijOn_image (s := closedBall (0 : ℂ) 1 \ sphere 0 1)
    rw [h1.injOn.image_sdiff_subset sphere_subset_closedBall, h1.image_eq, h2.image_eq,
      closedBall_sdiff_sphere] at h
    exact h
  have hused : G '' B.usedTubes J = B'.usedTubes J := by
    ext v
    constructor
    · rintro ⟨_, ⟨hle, j, hj, ⟨s, e⟩, he, rfl⟩, rfl⟩
      obtain ⟨σ, -, hσ⟩ := htube j hj
      obtain ⟨hy, hG⟩ := hσ s e he.le
      rw [e24] at hle
      rw [hG hle]
      exact ⟨by rw [hy, e24]; exact hle, j, hj, (σ s, g j s e),
        mem_ball_zero_iff.1 ((hball j hj s).mapsTo (mem_ball_zero_iff.2 he)), rfl⟩
    · rintro ⟨hle, j, hj, ⟨s', e'⟩, he, rfl⟩
      obtain ⟨σ, hσs, hσ⟩ := htube j hj
      obtain ⟨s, rfl⟩ := hσs s'
      obtain ⟨e, he', rfl⟩ := (hball j hj s).surjOn (mem_ball_zero_iff.2 he)
      rw [mem_ball_zero_iff] at he'
      obtain ⟨hy, hG⟩ := hσ s e he'.le
      rw [hy, e24] at hle
      exact ⟨_, ⟨by rw [e24]; exact hle, j, hj, (s, e), he', rfl⟩, hG hle⟩
  refine ⟨
    { picture := fun y => T (P.picture y)
      continuousOn_picture := T.continuous.comp_continuousOn P.continuousOn_picture
      injOn_picture := fun y hy y' hy' e => P.injOn_picture hy hy' (T.injective e)
      image_picture := ?_
      mem_face_iff := ?_
      picture_face := ?_
      mem_rim_iff := ?_
      picture_rim := ?_ }, T, fun _ => rfl, hTn, hT⟩
  · rw [← image_image T P.picture, P.image_picture, image_compl_eq T.bijective, himage,
      image_union, hused, image_iUnion₂, iUnion₂_congr fun k hk => (hcone k hk).1]
  · intro k hk y hy
    rw [P.mem_face_iff k hk y hy, ← T.injective.mem_set_image, himage, (hcone k hk).2]
  · intro k hk y hy
    have e := P.picture_face k hk y hy
    have hm := (P.mem_face_iff k hk y hy.1).1 hy.2
    rw [e, toSphereThree_injective.mem_set_image] at hm
    rw [e, hT, hcoord k hk y hy hm]
  · intro j hj y hy
    rw [P.mem_rim_iff j hj y hy]
    obtain ⟨σ, hσs, hσ⟩ := htube j hj
    constructor
    · rintro ⟨⟨s, e⟩, he, hle, hp'⟩
      obtain ⟨hy', hG⟩ := hσ s e he.le
      exact ⟨(σ s, g j s e), mem_sphere_zero_iff_norm.1 ((hg j hj s).2.mapsTo
        (mem_sphere_zero_iff_norm.2 he)), hy'.trans_le hle, by rw [hp', hT, hG (e24 ▸ hle)]⟩
    · rintro ⟨⟨s', e'⟩, he, hle, hp'⟩
      obtain ⟨s, rfl⟩ := hσs s'
      obtain ⟨e, he', rfl⟩ := (hg j hj s).2.surjOn (mem_sphere_zero_iff_norm.2 he)
      rw [mem_sphere_zero_iff_norm] at he'
      obtain ⟨hy', hG⟩ := hσ s e he'.le
      rw [hy'] at hle
      rw [← hG (e24 ▸ hle), ← hT] at hp'
      exact ⟨(s, e), he', hle, T.injective hp'⟩
  · intro j hj y hy
    obtain ⟨s, hs⟩ := P.picture_rim j hj y hy
    obtain ⟨q, -, hle, hq⟩ := (P.mem_rim_iff j hj y hy.1).1 hy.2
    rw [← toSphereThree_injective (hs.symm.trans hq), e24] at hle
    obtain ⟨σ, -, hσ⟩ := htube j hj
    exact ⟨σ s, by rw [hs, hT, (hσ s _ (Circle.norm_coe _).le).2 hle, hangle j hj y hy s hs]⟩

end Canon.CraneYetter

end
