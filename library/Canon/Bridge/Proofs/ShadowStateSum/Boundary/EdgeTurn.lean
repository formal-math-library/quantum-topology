import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeMatch
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeTurn.Flip

/-!
# Matching two pictures along a face

Two pictures in used parts of blocks that preserve orientation and share a face differ there by a
symmetry of the boundary of the cone keeping the slots.  One of them turns, by an isotopy, to a
picture whose coordinates on the face are exactly the mirrored coordinates of the other.

Route: `exists_slotIsotopy` ends at the symmetry or at the symmetry after the common reflection
of the slots; in the second case the turned picture would differ from the other by the mirror and
the reflection, which `UsedPicture.not_mirror_coneFlip` excludes.

## Main results

* `Canon.CraneYetter.UsedPicture.exists_edgeTurn`: the turned picture.
-/

open Set Function Filter Topology
open scoped Manifold

noncomputable section

namespace Canon.CraneYetter

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A homeomorphism of the sphere that fixes the points of low height preserves orientation. -/
theorem isTopologicallyOrientationPreserving_of_fixed_low (T : SphereThree ≃ₜ SphereThree)
    (hT : ∀ q : E, q 1 ≤ 239 / 10 → T (toSphereThree q) = toSphereThree q) :
    IsTopologicallyOrientationPreserving (ManifoldOrientation.sphere 3)
      (ManifoldOrientation.sphere 3) T := by
  have : PreconnectedSpace SphereThree := (Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)).toPreconnectedSpace
  have hid : IsTopologicallyOrientationPreserving (ManifoldOrientation.sphere 3)
      (ManifoldOrientation.sphere 3) id :=
    isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
      (isOrientationPreserving_id _)
  refine isTopologicallyOrientationPreserving_of_at T.continuous T.injective
    ((hid.at (toSphereThree 0)).congr ?_)
  have hmem : ({northPole}ᶜ ∩ ofSphereThree ⁻¹' {q : E | q 1 < 239 / 10} : Set SphereThree) ∈
      𝓝 (toSphereThree 0) :=
    (continuousOn_ofSphereThree.isOpen_inter_preimage isOpen_compl_singleton
      (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
      ⟨toSphereThree_ne_northPole 0, by
        show ofSphereThree (toSphereThree 0) 1 < 239 / 10
        rw [ofSphereThree_toSphereThree]
        norm_num⟩
  filter_upwards [hmem] with q hq
  have h := hT (ofSphereThree q) (le_of_lt hq.2)
  rw [toSphereThree_ofSphereThree hq.1] at h
  exact h.symm

variable {Y : ClosedOrientedManifold 3} {B B' : BlockArcs} {K K' : Set (Fin 5)}
  {J J' : Set (Fin 10)} {A A' : Set Y.carrier} {face face' : Fin 5 → Set Y.carrier}
  {coord coord' : Fin 5 → Y.carrier → ℂ × ℝ} {rim rim' : Fin 10 → Set Y.carrier}
  {angle angle' : Fin 10 → Y.carrier → Circle} {k l : Fin 5}

/-- **Matching along a face.** The first picture turns, by an isotopy at the finger, to one whose
coordinates on the face are the mirrored coordinates of the second; it still preserves
orientation. -/
theorem UsedPicture.exists_edgeTurn (P : UsedPicture B K J A face coord rim angle)
    (P' : UsedPicture B' K' J' A' face' coord' rim' angle') (hA : IsCompact A) (hA' : IsCompact A')
    (hk : k ∈ K) (hl : l ∈ K') (hface : face k = face' l) (hsub : face k ⊆ A ∩ A')
    (hinter : ∀ y ∈ A ∩ A', ∃ k' ∈ K, y ∈ face k')
    (hnear : ∀ y ∈ face k, (∀ j ∈ J, y ∉ rim j) → A ∪ A' ∈ 𝓝 y)
    (hpos : ∀ y ∈ interior A, IsTopologicallyOrientationPreservingAt Y.orientation
      orientedSphereThree.orientation P.picture y)
    (hpos' : ∀ y ∈ interior A', IsTopologicallyOrientationPreservingAt Y.orientation
      orientedSphereThree.orientation P'.picture y)
    {S : Finset (Fin 4)} (hS : S.card = 2 ∨ S.card = 3) {g g' : ℂ × ℝ → ℂ × ℝ}
    (hg : IsSlotSymmetry S g g')
    (hslots : ∀ j ∈ J, ∀ e, (B.endAt j e).1 = k → (B.endAt j e).2 ∈ S)
    (hdiff : ∀ y ∈ face k, fingerMirror (coord' l y) = g (coord k y)) :
    ∃ H H' : ℝ → ℂ × ℝ → ℂ × ℝ, (∀ t, IsSlotSymmetry S (H t) (H' t)) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      (∀ x ∈ coneBoundaryModel false, H 0 x = x) ∧
      (∀ y ∈ face k, H 1 (coord k y) = fingerMirror (coord' l y)) ∧
      ∃ (angle₁ : Fin 10 → Y.carrier → Circle)
        (P₁ : UsedPicture B K J A face (Function.update coord k fun y => H 1 (coord k y)) rim
          angle₁) (T : SphereThree ≃ₜ SphereThree),
        (∀ y, P₁.picture y = T (P.picture y)) ∧ T northPole = northPole ∧
        (∀ q : E, 1 / 10 ≤ |q 0 - 16 * (k : ℕ)| ∨ 1 / 10 ≤ |q 2| ∨ q 1 ≤ 239 / 10 ∨ 24 ≤ q 1 →
          T (toSphereThree q) = toSphereThree q) ∧
        (∀ j ∈ J, ∀ y ∈ A ∩ rim j, ∀ s,
          P.picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle j y : ℂ))) →
            (angle₁ j y : ℂ) = faceTurn B k H j s (angle j y : ℂ) ∧
              P₁.picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle₁ j y : ℂ)))) ∧
        ∀ y ∈ interior A, IsTopologicallyOrientationPreservingAt Y.orientation
          orientedSphereThree.orientation P₁.picture y := by
  have hmem : ∀ y ∈ face k, coord k y ∈ coneBoundaryModel false := fun y hy => by
    have h := (P.mem_face_iff k hk y (hsub hy).1).1 hy
    rw [P.picture_face k hk y ⟨(hsub hy).1, hy⟩, toSphereThree_injective.mem_set_image] at h
    obtain ⟨x, hx, e⟩ := h
    exact fingerPoint_injective k e ▸ hx
  have turn : ∀ H H' : ℝ → ℂ × ℝ → ℂ × ℝ, (∀ t, IsSlotSymmetry S (H t) (H' t)) →
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false) →
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false) →
      (∀ x ∈ coneBoundaryModel false, H 0 x = x) →
      ∃ (angle₁ : Fin 10 → Y.carrier → Circle)
        (P₁ : UsedPicture B K J A face (Function.update coord k fun y => H 1 (coord k y)) rim
          angle₁) (T : SphereThree ≃ₜ SphereThree),
        (∀ y, P₁.picture y = T (P.picture y)) ∧ T northPole = northPole ∧
        (∀ q : E, 1 / 10 ≤ |q 0 - 16 * (k : ℕ)| ∨ 1 / 10 ≤ |q 2| ∨ q 1 ≤ 239 / 10 ∨ 24 ≤ q 1 →
          T (toSphereThree q) = toSphereThree q) ∧
        (∀ j ∈ J, ∀ y ∈ A ∩ rim j, ∀ s,
          P.picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle j y : ℂ))) →
            (angle₁ j y : ℂ) = faceTurn B k H j s (angle j y : ℂ) ∧
              P₁.picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle₁ j y : ℂ)))) ∧
        ∀ y ∈ interior A, IsTopologicallyOrientationPreservingAt Y.orientation
          orientedSphereThree.orientation P₁.picture y := by
    intro H H' hsym hc hc' h0
    obtain ⟨angle₁, P₁, T, hP, hn, hT, hang⟩ := P.exists_turn (fun t => (hsym t).mapsTo)
      (fun t => (hsym t).mapsTo_inv) (fun t => (hsym t).leftInvOn)
      (fun t => (hsym t).rightInvOn) hc hc' h0
      fun j hj e he t => (hsym t).keeps _ (hslots j hj e he)
    refine ⟨angle₁, P₁, T, hP, hn, hT, hang, fun y hy => ?_⟩
    have hTor := isTopologicallyOrientationPreserving_of_fixed_low T
      fun q hq => hT q (.inr (.inr (.inl hq)))
    have hy' : IsTopologicallyOrientationPreservingAt Y.orientation
        (ManifoldOrientation.sphere 3) P.picture y := hpos y hy
    rw [show P₁.picture = T ∘ P.picture from funext hP]
    exact (isTopologicallyOrientationPreservingAt_comp_iff isOpen_interior hy
      (P.continuousOn_picture.mono interior_subset) (P.injOn_picture.mono interior_subset)
      isOpen_univ (mem_univ _) T.continuous.continuousOn T.injective.injOn hy').2 (hTor.at _)
  obtain ⟨H, H', hsym, hc, hc', h0, hend | hend⟩ := exists_slotIsotopy hS hg
  · exact ⟨H, H', hsym, hc, hc', h0, fun y hy => by rw [hend (hmem y hy), hdiff y hy],
      turn H H' hsym hc hc' h0⟩
  -- conjugated by the reflection, the isotopy would glue the two pictures by the reflection
  exfalso
  have hf : MapsTo coneFlip (coneBoundaryModel false) (coneBoundaryModel false) :=
    fun _ hx => coneFlip_mem hx
  have hp : MapsTo (fun p : ℝ × ℂ × ℝ => (p.1, coneFlip p.2))
      (univ ×ˢ coneBoundaryModel false) (univ ×ˢ coneBoundaryModel false) :=
    fun p hx => ⟨trivial, hf hx.2⟩
  have hpc : ContinuousOn (fun p : ℝ × ℂ × ℝ => (p.1, coneFlip p.2))
      (univ ×ˢ coneBoundaryModel false) :=
    continuous_fst.continuousOn.prodMk
      (continuousOn_coneFlip.comp continuous_snd.continuousOn fun p hx => hx.2)
  obtain ⟨angle₁, P₁, T, -, -, -, -, hpos₁⟩ := turn
    (fun t => coneFlip ∘ H t ∘ coneFlip) (fun t => coneFlip ∘ H' t ∘ coneFlip)
    (fun t => (hsym t).comp_coneFlip.symm.comp_coneFlip.symm)
    (continuousOn_coneFlip.comp (hc.comp hpc hp) fun p hx => (hsym p.1).mapsTo (hf hx.2))
    (continuousOn_coneFlip.comp (hc'.comp hpc hp) fun p hx => (hsym p.1).mapsTo_inv (hf hx.2))
    (fun x hx => by simp only [comp_apply]; rw [h0 _ (hf hx), coneFlip_coneFlip hx])
  refine P₁.not_mirror_coneFlip P' hA hA' hk hl hface hsub hinter hnear hpos₁ hpos' fun y hy => ?_
  simp only [Function.update_self, comp_apply]
  rw [hend (hf (hmem y hy))]
  simp only [comp_apply]
  rw [coneFlip_coneFlip (hmem y hy), coneFlip_coneFlip (hg.mapsTo (hmem y hy))]
  exact hdiff y hy

end Canon.CraneYetter

end
