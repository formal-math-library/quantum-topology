import Canon.DefectTQFT.Orbifold.Proofs.Invariance.BordismUniqueness
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.CollaredUniqueness
import Canon.DefectTQFT.Proofs.PL.BoundaryFan
import Canon.DefectTQFT.Proofs.PL.Collar

/-!
# Triangulations with a full boundary

A triangulation of class `C¹` whose boundary carries a triangulation as a full subcomplex has
half-space fans there, and its amalgam with the prism over the boundary is a collared complex.

Everything here serves the proof that an orbifold does not depend on the triangulation.

## Main results

* `DefectTQFT.hasBoundaryFan_range`: the fans at a full boundary.
* `DefectTQFT.isCollared_of_isAmalgam`: the collared complex.
* `DefectTQFT.FullEndsTriangulation.image_endsVertex_mem_iff`: both ends together are full.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold AbstractSimplicialComplex TriangulationB
open Canon.Stellar (baseFaces)

noncomputable section

namespace DefectTQFT

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

open Classical in
/-- A full boundary is the set of the boundary points. -/
theorem isBoundaryVertexSet_range {c : EuclideanHalfSpace 1 × Y → W}
    (hbd : (𝓡∂ (m + 1)).boundary W = c '' {p | halfLineCoord p.1 = 0})
    {S : TriangulationB Y} {T : TriangulationB W} {ι : Fin S.numVertices → Fin T.numVertices}
    (hι : Injective ι) (hfull : ∀ s, s.image ι ∈ T.faces ↔ s ∈ S.faces)
    (happly : ∀ (y : S.complex.stdRealization) (z : T.complex.stdRealization),
      (∀ v, (z : Fin T.numVertices → ℝ) (ι v) = (y : Fin S.numVertices → ℝ) v) →
        T.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph y)) :
    IsBoundaryVertexSet (m := m) T (Finset.univ.image ι) := by
  intro y
  constructor
  · intro hy
    obtain ⟨⟨t, p⟩, ht, he⟩ := hbd.subset (hy : T.toHomeomorph y ∈ (𝓡∂ (m + 1)).boundary W)
    obtain ⟨w, rfl⟩ := S.toHomeomorph.surjective p
    obtain ⟨s, hs, hw⟩ := mem_iUnion₂.1 w.2
    let z : T.complex.stdRealization :=
      ⟨_, mem_iUnion₂.2 ⟨_, (hfull s).2 hs, extend_mem_closedFace hι hw⟩⟩
    have ht0 : halfLineMk 0 = t := by
      have h0 : halfLineCoord t = 0 := ht
      rw [← h0]
      exact halfLineMk_coord t
    have hz : z = y := T.toHomeomorph.injective
      ((happly w z fun v => hι.extend_apply _ _ v).trans (by rw [ht0]; exact he))
    intro i hi
    refine by_contra fun hn => hi ?_
    rw [← hz]
    exact Function.extend_apply' _ _ _ fun ⟨u, hu⟩ =>
      hn (Finset.mem_image.2 ⟨u, Finset.mem_univ u, hu⟩)
  · intro hy
    obtain ⟨w, hw, hwy⟩ := exists_eq_extend (S := S.complex) (U := T.complex) hι hfull y.2
      fun v hv => let ⟨u, _, hu⟩ := Finset.mem_image.1 (hy v hv); ⟨u, hu⟩
    have e := happly ⟨w, hw⟩ y fun v => by rw [← hwy]; exact hι.extend_apply _ _ v
    show T.toHomeomorph y ∈ (𝓡∂ (m + 1)).boundary W
    rw [e, hbd]
    exact ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

variable {V : Type*} [DecidableEq V]

open Classical in
/-- A triangulation of class `C¹` has half-space fans at the vertices of a full boundary. -/
theorem hasBoundaryFan_range [IsManifold (𝓡∂ (m + 1)) 1 W] {c : EuclideanHalfSpace 1 × Y → W}
    (hbd : (𝓡∂ (m + 1)).boundary W = c '' {p | halfLineCoord p.1 = 0})
    {S : TriangulationB Y} {T : TriangulationB W} (hT : T.IsOfClass (𝓡∂ (m + 1)) 1)
    {ι : Fin S.numVertices → Fin T.numVertices}
    (hι : Injective ι) (hfull : ∀ s, s.image ι ∈ T.faces ↔ s ∈ S.faces)
    (happly : ∀ (y : S.complex.stdRealization) (z : T.complex.stdRealization),
      (∀ v, (z : Fin T.numVertices → ℝ) (ι v) = (y : Fin S.numVertices → ℝ) v) →
        T.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph y))
    (φ : Fin T.numVertices ↪ V) (u : Fin S.numVertices) :
    HasBoundaryFan (EuclideanSpace ℝ (Fin (m + 1))) (Finset.univ.image (φ ∘ ι)) T.complex φ
      (ι u) := by
  obtain ⟨a, hinj, hsurj, hsign⟩ := exists_halfSpaceFan hT
    (isBoundaryVertexSet_range hbd hι hfull happly)
    (Finset.mem_image_of_mem ι (Finset.mem_univ u))
  let l : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).toLinearMap
  refine ⟨a, l, fun h => ?_, ⟨fun z hz => (hsign z hz).1, hinj, hsurj⟩, fun z hz => ?_⟩
  · simpa [l] using LinearMap.congr_fun h (EuclideanSpace.single 0 1)
  · refine (hsign z hz).2.trans (forall₂_congr fun i _ => ?_)
    rw [show Finset.univ.image (φ ∘ ι) = (Finset.univ.image ι).image φ from Finset.image_image.symm]
    exact ⟨Finset.mem_image_of_mem φ, fun h =>
      let ⟨j, hj, e⟩ := Finset.mem_image.1 h; φ.injective e ▸ hj⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]

omit [ChartedSpace (EuclideanHalfSpace (m + 1)) W] in
open Classical in
/-- An amalgam with the prism over a full boundary is a collared complex. -/
theorem isCollared_of_isAmalgam {S : TriangulationB Y} {T U : TriangulationB W}
    {j : PrismSpace m Y → W} {σ : W → W} {ι : Fin S.numVertices → Fin T.numVertices}
    {π : Equiv.Perm (Fin T.numVertices)}
    {g₀ : Fin (S.numVertices + S.numVertices) → Fin U.numVertices}
    {g₁ : Fin T.numVertices → Fin U.numVertices}
    (hA : IsAmalgam (T₀ := prismCylinder (m := m) S) (T₁ := T.reindex π) U j σ
      (Fin.natAdd S.numVertices) (fun u => π (ι u)) g₀ g₁)
    (hι : Injective ι) (hfull : ∀ s, s.image ι ∈ T.faces ↔ s ∈ S.faces) :
    IsCollared S.complex T.complex U.complex ι g₀ (g₁ ∘ π) where
  injective := hι
  injective₀ := hA.strictMono₀.injective
  injective₁ := hA.strictMono₁.injective.comp π.injective
  comm := hA.comm
  cover v := (hA.cover v).imp id fun ⟨b, hb⟩ => ⟨π.symm b,
    (congrArg g₁ (π.apply_symm_apply b)).trans hb⟩
  inter a b h := (hA.inter a (π b) h).imp fun _ hu => ⟨hu.1, π.injective hu.2⟩
  mem_iff s := by
    constructor
    · intro hs
      have key : ∀ t : Finset (Fin T.numVertices), t.map π.symm.toEmbedding ∈ T.faces →
          t.image g₁ = s → ∃ t' ∈ T.faces, t'.image (g₁ ∘ π) = s := fun t ht e => by
        refine ⟨t.image π.symm, by rwa [Finset.map_eq_image] at ht, ?_⟩
        rw [Finset.image_image, ← e]
        exact Finset.image_congr fun x _ => congrArg g₁ (π.apply_symm_apply x)
      exact (hA.exists_mem s hs).imp (fun ⟨t, ht, e⟩ => ⟨t, ht, e⟩)
        fun ⟨t, ht, e⟩ => key t ht e
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact hA.mem₀ t ht
      · rw [← Finset.image_image]
        exact hA.mem₁ _ (image_mem_reindex π ht)
  full := hfull

namespace FullEndsTriangulation

variable {M N : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
  {T₀ : TriangulationB M.carrier} {T₁ : TriangulationB N.carrier}

open Classical in
/-- The two ends together are a full subcomplex. -/
theorem image_endsVertex_mem_iff (A : FullEndsTriangulation W T₀ T₁)
    (s : Finset (Fin (T₀.sum T₁).numVertices)) :
    s.image A.endsVertex ∈ A.T.faces ↔ s ∈ (T₀.sum T₁).faces := by
  refine ⟨fun hs => ?_, A.image_endsVertex_mem⟩
  by_cases h : ∃ a, Fin.castAdd T₁.numVertices a ∈ s
  · obtain ⟨a, ha⟩ := h
    have hb : ∀ b, Fin.natAdd T₀.numVertices b ∉ s := fun b hb => A.notMem a b <| by
      refine A.T.down_closed _ hs _ (Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 ?_))
        (Finset.insert_nonempty _ _)
      · exact A.endsVertex_castAdd a ▸ Finset.mem_image_of_mem _ ha
      · exact A.endsVertex_natAdd b ▸ Finset.mem_image_of_mem _ hb
    let t := Finset.univ.filter fun a => Fin.castAdd T₁.numVertices a ∈ s
    have ht : t.image (Fin.castAdd T₁.numVertices) = s := by
      ext x
      induction x using Fin.addCases with
      | left a =>
        simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hc, e⟩ => e ▸ hc, fun hx => ⟨a, hx, rfl⟩⟩
      | right b =>
        simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hc, e⟩ => e ▸ hc, fun hx => absurd hx (hb b)⟩
    refine (T₀.mem_sum_faces T₁).2 (Or.inl ⟨t, (A.mem_iff₀ t).1 ?_, ht⟩)
    rwa [← show A.endsVertex ∘ Fin.castAdd T₁.numVertices = A.ι₀ from
      funext A.endsVertex_castAdd, ← Finset.image_image, ht]
  · let t := Finset.univ.filter fun b => Fin.natAdd T₀.numVertices b ∈ s
    have ht : t.image (Fin.natAdd T₀.numVertices) = s := by
      ext x
      induction x using Fin.addCases with
      | left a =>
        simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hc, e⟩ => e ▸ hc, fun hx => absurd ⟨a, hx⟩ h⟩
      | right b =>
        simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hc, e⟩ => e ▸ hc, fun hx => ⟨b, hx, rfl⟩⟩
    refine (T₀.mem_sum_faces T₁).2 (Or.inr ⟨t, (A.mem_iff₁ t).1 ?_, ht⟩)
    rwa [← show A.endsVertex ∘ Fin.natAdd T₀.numVertices = A.ι₁ from
      funext A.endsVertex_natAdd, ← Finset.image_image, ht]

end FullEndsTriangulation

end DefectTQFT

end
