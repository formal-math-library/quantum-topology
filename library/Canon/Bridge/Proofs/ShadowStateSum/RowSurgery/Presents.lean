import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Assembly
import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Surgery
import Canon.Trisection.Proofs.ChainMail.Picture.Strands
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence

/-!
# The turned link of the used part of a row presents the manifold and flat unknots

When a closed oriented manifold is pictured in the used part of a row, the chosen components,
framed by their turned tubes, are Kirby equivalent to a link of the manifold with one split flat
unknot for each block but one.

## Main results

* `Canon.CraneYetter.StarLayout.exists_isKirbyEquivalent`
-/

open Set Metric Function Topology Filter
open scoped Manifold ContDiff
open HandleCalculus.ChainMail (tubeLink framingNumber_tubeLink)

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- If a homeomorphism of space keeps the orientation at a point, so does the homeomorphism that it
induces on the sphere. -/
theorem isTopologicallyOrientationPreservingAt_sphereMap {G : E ≃ₜ E}
    {Ĝ : SphereThree ≃ₜ SphereThree} (hĜ : ∀ v, Ĝ (toSphereThree v) = toSphereThree (G v)) {z : E}
    (h : IsTopologicallyOrientationPreservingAt (standardOrientation 3) (standardOrientation 3)
      G z) :
    IsTopologicallyOrientationPreservingAt (ManifoldOrientation.sphere 3)
      (ManifoldOrientation.sphere 3) Ĝ (toSphereThree z) := by
  have : ConnectedSpace (UnitSphere 3) := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have : ConnectedSpace orientedSphereThree.carrier := ‹_›
  have emb := isOpenEmbedding_toSphereThree
  obtain ⟨θ, hθ, hpres⟩ : ∃ θ : ManifoldOrientation (𝓡 3) E,
      (θ = standardOrientation 3 ∨ θ = -standardOrientation 3) ∧
      IsTopologicallyOrientationPreserving θ (ManifoldOrientation.sphere 3) toSphereThree := by
    rcases isTopologicallyOrientationPreserving_or_neg orientedSphereThree.orientation emb
      with h | h
    exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr rfl, h⟩]
  have hG : IsTopologicallyOrientationPreservingAt θ θ G z := by
    rcases hθ with rfl | rfl
    exacts [h, h.neg]
  exact (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ z)
    emb.continuous.continuousOn emb.injective.injOn isOpen_univ (mem_univ _)
    Ĝ.continuous.continuousOn Ĝ.injective.injOn (hpres.at z)).1
    (((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ z)
      G.continuous.continuousOn G.injective.injOn isOpen_univ (mem_univ _)
      emb.continuous.continuousOn emb.injective.injOn hG).2 (hpres.at _)).congr
      (Eventually.of_forall fun v => (hĜ v).symm))

namespace StarLayout

variable {L : SpatialFramedLink} {κ κ₁ ν τ : Type} [Finite κ₁] [Finite ν] [Finite τ]
  {A : ArchSystem L.toLink κ} {S : SubArches A κ₁} {hA : L.toLink.IsOpenTubeFamily A.tube}
  {B : ν → BlockArcs} {U : ν → Set (Fin 5)} {J : ν → Set (Fin 10)} (Λ : StarLayout S hA B U J)
  {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {region : ν → Set M.carrier}
  {face : κ₁ → Set M.carrier} {H : κ₁ → M.carrier → ℂ × ℝ} {rim : ν → Fin 10 → Set M.carrier}
  {angle : ν → Fin 10 → M.carrier → Circle} {torus : τ → Circle × ℂ → M.carrier}
  {tri : ν → Fin 10 → τ}

/-- **The used part of a row presents the manifold and flat unknots.** If one picture keeps the
orientation at a point outside the star and so does the push of its block, the chosen components
framed by their turned tubes are Kirby equivalent to a link of the manifold with one split flat
unknot for each block but one. -/
theorem exists_isKirbyEquivalent
    (P : ∀ ξ, UsedPicture (B ξ) (U ξ) (J ξ) (region ξ) (fun k => face (Λ.finger ξ k).1)
      (fun k => faceChart H (Λ.finger ξ k)) (rim ξ) (angle ξ))
    (hS : IsUsedSpace B U J Λ.finger (fun ξ => (P ξ).picture) Λ.turnAlong region face rim angle
      torus tri)
    {strand : τ → Fin S.numComponents} (hinj : Injective strand)
    (hrange : range strand = (range S.ring)ᶜ)
    (htri : ∀ ξ, ∀ a ∈ J ξ, strand (tri ξ a) = Λ.strand ξ a)
    {ξ₀ : ν} {y₀ : M.carrier} (hy₀ : region ξ₀ ∈ 𝓝 y₀) {z₀ : E}
    (hz₀ : (P ξ₀).picture y₀ = toSphereThree z₀) (hz₀' : z₀ ∉ starOuter)
    (hor : IsTopologicallyOrientationPreservingAt M.orientation orientedSphereThree.orientation
      (P ξ₀).picture y₀)
    (hpush : IsTopologicallyOrientationPreservingAt (standardOrientation 3)
      (standardOrientation 3) (Λ.push ξ₀) z₀)
    {f : Fin S.link.numComponents → ℤ} (hf : S.link.toLink.HasTubeFramings S.tube f)
    {Q₀ : SpatialFramedLink} (hQ₀ : Q₀.IsSurgeryPresentation M.orientation) :
    ∃ Q : ℕ → SpatialFramedLink, Q 0 = Q₀ ∧
      (∀ i < Nat.card ν - 1, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) ∧
      (tubeLink hf.1).IsKirbyEquivalent (Q (Nat.card ν - 1)) := by
  obtain ⟨P', hregion, -, -, -, hstar, hpic⟩ := Λ.exists_starPicture P hS hinj hrange htri
  obtain ⟨N, ψ, σ, g⟩ := hf.1.exists_isSurgeryGluing
  obtain ⟨Ĝ, hĜ⟩ := exists_sphereHomeomorph (Λ.push ξ₀)
  have hpres : IsTopologicallyOrientationPreservingAt M.orientation
      orientedSphereThree.orientation (P'.picture ξ₀) y₀ := by
    set W : Set M.carrier := interior (region ξ₀)
    have hyW : y₀ ∈ W := mem_interior_iff_mem_nhds.2 hy₀
    have hc : ContinuousOn (P ξ₀).picture W := (P ξ₀).continuousOn_picture.mono interior_subset
    refine ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_interior hyW hc
      ((P ξ₀).injOn_picture.mono interior_subset) isOpen_univ (mem_univ _)
      Ĝ.continuous.continuousOn Ĝ.injective.injOn (o' := ManifoldOrientation.sphere 3) (o'' := ManifoldOrientation.sphere 3) hor).2
        ?_).congr ?_
    · rw [hz₀]
      exact isTopologicallyOrientationPreservingAt_sphereMap hĜ hpush
    · have hr : range toSphereThree ∈ 𝓝 ((P ξ₀).picture y₀) :=
        isOpenEmbedding_toSphereThree.isOpen_range.mem_nhds (hz₀ ▸ mem_range_self z₀)
      filter_upwards [(hc.continuousAt (isOpen_interior.mem_nhds hyW)).preimage_mem_nhds hr]
        with y ⟨z, hz⟩
      rw [comp_apply, ← hz, hĜ, hpic ξ₀ y z hz.symm]
  have hpole : ∀ s : Set E, SphereThree.northPole ∉ toSphereThree '' s := fun s ⟨v, _, e⟩ =>
    (range_toSphereThree ▸ mem_range_self v :) e
  obtain ⟨Q, hQ0, hQ, hall⟩ := P'.exists_presents_surgery g
    (hregion.symm ▸ mem_of_mem_nhds hy₀)
    (fun h => by
      obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hstar ξ₀ h
      rw [hpic ξ₀ y₀ z₀ hz₀] at e
      exact hz₀' ((Λ.push ξ₀).injective (toSphereThree_injective e) ▸ hx))
    hpres (q₀ := SphereThree.northPole) (fun i h => hpole _ (hstar i h))
    (fun t ⟨x, _, e⟩ => (range_toSphereThree ▸ mem_range_self _ :) e) hQ₀
  exact ⟨Q, hQ0, hQ, hall _ ⟨tubeLink hf.1, SpatialFramedLink.isIsotopicUnoriented_refl _,
    S.tube, ψ, σ, ⟨hf.1, fun i => ⟨(hf.2 i).1, (hf.2 i).2.trans
      (framingNumber_tubeLink hf i).symm⟩⟩, g⟩⟩

end StarLayout

end Canon.CraneYetter

end
