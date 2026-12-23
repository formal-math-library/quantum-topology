/-
A cut list carried to a small model.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ScarCut
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn

/-!
# The cut carried to a small model

A list of what the open bands about flat discs leave, together with a homeomorphism onto a second
list that has boundedly many pieces backwards and takes the scars onto faces, gives the second list
the structure of a cut: its space is carried with as many pieces onto what is left, and the faces
that go to the ends of the bands and to the old scars are its scars.

## Main results

* `LowDimensionalTopology.Tower.exists_isScarring_image`: scars go along a homeomorphism.
* `LowDimensionalTopology.Tower.exists_transfer`: the cut carried to the small model.
-/

open Set Function Topology
open Canon Manifold3 NormalSurface NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d d' d₂ : ℕ × List (List ℕ)}

/-- **Scars go along a homeomorphism** onto the points of sets of labels. -/
theorem exists_isScarring_image {G' : Finset (Finset (Fin (d'.1 + 1)))}
    (hM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d')) (hG' : IsScarring d' G')
    (h : tetrahedraSpace d' ≃ₜ tetrahedraSpace d₂) (F : Finset (Finset (Fin (d₂.1 + 1))))
    (hF : h '' scarSet d' G' = scarSet d₂ F) :
    ∃ G₂, IsScarring d₂ G₂ ∧ ∀ u, u ∈ scarSet d₂ G₂ ↔ h.symm u ∈ scarSet d' G' := by
  classical
  have hM₂ := hM.of_homeomorph h
  have hbd : ∀ u, u ∈ manifoldBoundary 3 (tetrahedraSpace d₂) ↔
      h.symm u ∈ manifoldBoundary 3 (tetrahedraSpace d') := fun u =>
    (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) h.symm.isOpenEmbedding u).symm
  have hmem : ∀ u, u ∈ scarSet d₂ F ↔ h.symm u ∈ scarSet d' G' := fun u => by
    rw [← hF, h.image_eq_preimage_symm, mem_preimage]
  let G₂ : Finset (Finset (Fin (d₂.1 + 1))) := Finset.univ.filter fun s =>
    s.card ≤ 3 ∧ (∃ l ∈ d₂.2, ∀ v ∈ s, (v : ℕ) ∈ l) ∧ ∃ f ∈ F, s ⊆ f
  have hset : ∀ u, u ∈ scarSet d₂ G₂ ↔ h.symm u ∈ scarSet d' G' := fun u => by
    refine Iff.trans ⟨?_, fun hu => ?_⟩ (hmem u)
    · rintro ⟨s, hs, hus⟩
      obtain ⟨-, -, f, hf, hsf⟩ := (Finset.mem_filter.1 hs).2
      exact ⟨f, hf, fun i hi => hsf (hus i hi)⟩
    · obtain ⟨s₃, hs₃, hus₃⟩ := exists_three_of_mem_boundary hM₂
        ((hbd u).2 (hG'.subset_boundary ((hmem u).1 hu)))
      obtain ⟨f, hf, huf⟩ := hu
      let s : Finset (Fin (d₂.1 + 1)) :=
        Finset.univ.filter fun v => (u : Fin (d₂.1 + 1) → ℝ) v ≠ 0
      obtain ⟨l, hl, -, hl0⟩ := mem_iUnion₂.1 u.2
      exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s,
        (Finset.card_le_card fun v hv => hus₃ v (Finset.mem_filter.1 hv).2).trans hs₃,
        ⟨l, hl, fun v hv =>
          (Finset.mem_filter.1 (by_contra fun hvl => (Finset.mem_filter.1 hv).2 (hl0 v hvl))).2⟩,
        f, hf, fun v hv => huf v (Finset.mem_filter.1 hv).2⟩,
        fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩
  refine ⟨G₂, ⟨fun s hs => (Finset.mem_filter.1 hs).2.1,
    fun s hs => (Finset.mem_filter.1 hs).2.2.1,
    fun u hu => (hbd u).2 (hG'.subset_boundary ((hset u).1 hu)), ?_⟩, hset⟩
  obtain ⟨n, P, hPc, hPd, hPp, hPU⟩ := hG'.exists_parts
  let b : manifoldBoundary 3 (tetrahedraSpace d₂) ≃ₜ manifoldBoundary 3 (tetrahedraSpace d') :=
    h.symm.subtype fun u => hbd u
  refine ⟨n, fun k => b ⁻¹' P k, fun k => (hPc k).preimage b.continuous,
    fun k k' hkk' => (hPd hkk').preimage b,
    fun k => (hPp k).preimage b.isOpenEmbedding fun p _ => b.surjective p, ?_⟩
  ext u
  rw [mem_preimage, hset, ← preimage_iUnion, ← hPU]
  rfl

variable {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ}

/-- Off the open bands the closed bands are their ends. -/
theorem mem_band_le_iff (hy : IsLabelledNumbers V y) {z : Fin (d.1 + 1) → ℝ}
    (hz : z ∈ cutComplement V y) :
    z ∈ placedBand V y {r | |r| ≤ 1 / 4} ↔ z ∈ placedBand V y {r | |r| = 1 / 4} := by
  obtain ⟨hneg, hsmall, -, -⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  constructor
  · intro hb
    obtain ⟨t, v, ⟨k, i, hi, hr⟩, hv⟩ := mem_iUnion.1 hb
    refine mem_iUnion.2 ⟨t, v, ⟨k, i, hi, le_antisymm hr (not_lt.1 fun hlt => ?_)⟩, hv⟩
    obtain ⟨u, v', hv', he⟩ := mem_iUnion.1 hz
    exact hv' ((hy.mem_flatBand_iff hneg hsmall (he.trans hv.symm)).1
      (show v ∈ flatBand y t {r | |r| < 1 / 4} from ⟨k, i, hi, hlt⟩))
  · intro hb
    obtain ⟨t, v, ⟨k, i, hi, hr⟩, hv⟩ := mem_iUnion.1 hb
    exact mem_iUnion.2 ⟨t, v, ⟨k, i, hi, (show |_| = (1 / 4 : ℝ) from hr).le⟩, hv⟩

/-- **A cut carried to a small model.** -/
theorem exists_transfer {G : Finset (Finset (Fin (d.1 + 1)))} (hy : IsLabelledNumbers V y)
    {φ : tetrahedraSpace d' ≃ₜ cutComplement V y}
    {L q : (Fin (d'.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
    (hφ : ∀ p, (φ p : Fin (d.1 + 1) → ℝ) = L p)
    (hor : IsOrientableManifold 3 (tetrahedraSpace d'))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace d'))
    {G' : Finset (Finset (Fin (d'.1 + 1)))} (hG' : IsScarring d' G')
    (hscar : ∀ p, p ∈ scarSet d' G' ↔ q p ∈ placedBand V y {0} ∨
      (φ p : Fin (d.1 + 1) → ℝ) ∈ Subtype.val '' scarSet d G)
    (hq : ∀ p : tetrahedraSpace d', q p ∈ placedBand V y {0} ↔
      (φ p : Fin (d.1 + 1) → ℝ) ∈ placedBand V y {r | |r| ≤ 1 / 4})
    (h : tetrahedraSpace d' ≃ₜ tetrahedraSpace d₂)
    {g : (Fin (d₂.1 + 1) → ℝ) → Fin (d'.1 + 1) → ℝ} (hg : ∀ u : tetrahedraSpace d₂, g u = h.symm u)
    {K : ℕ} (hK : HasPiecesOn K g (tetrahedraSpace d₂))
    (F : Finset (Finset (Fin (d₂.1 + 1)))) (hF : h '' scarSet d' G' = scarSet d₂ F) :
    ∃ G₂ : Finset (Finset (Fin (d₂.1 + 1))),
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d₂) ∧
      Manifold3.IsIrreducible (tetrahedraSpace d₂) ∧ IsScarring d₂ G₂ ∧
      ContinuousOn (L ∘ g) (tetrahedraSpace d₂) ∧ InjOn (L ∘ g) (tetrahedraSpace d₂) ∧
      HasPiecesOn K (L ∘ g) (tetrahedraSpace d₂) ∧
      (L ∘ g) '' tetrahedraSpace d₂ = cutComplement V y ∧
      ∀ u : tetrahedraSpace d₂, u ∈ scarSet d₂ G₂ ↔
        L (g u) ∈ placedBand V y {r | |r| = 1 / 4} ∪ Subtype.val '' scarSet d G := by
  obtain ⟨G₂, hG₂, hset⟩ := exists_isScarring_image hor.1 hG' h F hF
  have hread : ∀ u : tetrahedraSpace d₂,
      L (g u) = (φ (h.symm u) : Fin (d.1 + 1) → ℝ) := fun u => by rw [hg, hφ]
  refine ⟨G₂, TopManifold.IsTopologicalManifold.ofOther (hor.1.of_homeomorph h),
    hirr.of_isOpenEmbedding_of_isClosed_range h.symm.isOpenEmbedding
      (by rw [h.symm.surjective.range_eq]; exact isClosed_univ),
    hG₂, ?_, ?_, ?_, ?_, fun u => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (φ.continuous.comp h.symm.continuous)).congr
      fun u => (hread u).symm
  · intro a ha b hb hab
    have := (hread ⟨a, ha⟩).symm.trans (hab.trans (hread ⟨b, hb⟩))
    exact congrArg Subtype.val (h.symm.injective (φ.injective (Subtype.ext this)))
  · simpa using (hasPiecesOn_affine L.toAffineMap univ).comp hK (mapsTo_univ _ _)
  · ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (show L (g u) ∈ cutComplement V y from (hread ⟨u, hu⟩) ▸ (φ _).2)
    · intro hz
      refine ⟨h (φ.symm ⟨z, hz⟩), (h _).2, ?_⟩
      show L (g _) = z
      rw [hread, h.symm_apply_apply, φ.apply_symm_apply]
  · rw [hset, hscar, hq, mem_band_le_iff hy (φ _).2, ← hread]
    rfl

end LowDimensionalTopology.Tower
