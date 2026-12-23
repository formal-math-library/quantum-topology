/-
Twice the framings of a row and its halves, as turns along the edges.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.ChartSense
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.EdgePath
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.Triangle
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowTori
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.SettingRow
import Canon.Bridge.Proofs.ShadowStateSum.Value.RegionCount

/-!
# The framings against the turns along the edges

In the charts of a setting the fibre of a triangle is read by the normal direction at a corner.
The isotopies of the edges carry halves to halves, so twice the framing of a triangle and the
halves of its bands are the turns of the planes along its three sides.  Summed over the triangles
of a region, they are the turns along the sides of the region.

Route: `two_mul_add_rowHalves` for `edgePath`, with the sense `exists_eq_direction_mul` of the
bases.

## Main results

* `Canon.ShadowRow.IsSetting.two_mul_add_rowHalves`: the turns along the sides of a triangle.
* `Canon.ShadowRow.IsSetting.exists_listedFrame`: frames to take the turns in.
* `Canon.ShadowRow.IsSetting.sum_two_mul_add_rowHalves`: summed over a region.
-/

open Set Metric Function Geometry Geometry.SimplicialComplex Topology
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter HandleCalculus.LineField
open Geometry.SimplicialComplex.Orientation (simplexPoint)
open scoped Manifold Real

noncomputable section

namespace Canon.ShadowRow

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {W T K : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {g : E → (Fin 4 → ℝ) → E} [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame}
  [Fintype (RowBlock ε F)] {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2}
  {reg : RowBlock ε F → Set E} {face : RowJoint ε F → Set E}
  {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ} {rim : RowBlock ε F → Fin 10 → Set E}
  {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}
  {φ : Triangle (restrict K X) → Circle → E}
  {H H' : RowBlock ε F → Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ}
  {chart : Triangle (restrict K X) → ℂ × Circle → E} {lo hi : RowBlock ε F → Fin 10 → ℝ}
  {place turn : RowBlock ε F → Fin 10 → ℝ → ℝ} {base : RowBlock ε F → Fin 10 → E → Circle}
  {n : Triangle (restrict K X) → ℤ} {coord₁ : RowJoint ε F → E → ℂ × ℝ}
  {angle₁ : RowBlock ε F → Fin 10 → E → Circle}
  {Ang : Triangle (restrict K X) → Circle × Circle → Circle}
  {Y : ClosedOrientedManifold 3} {Φ : levelSet K X ≃ₜ Y.carrier}

omit [FiniteDimensional ℝ E] [Nonempty (Triangle (restrict K X))] [Fintype (RowBlock ε F)] in
/-- The turned coordinates at the two ends of an edge are mirror images. -/
theorem mirror_of_faceChart
    (hcoord : ∀ ξ, ∀ k ∈ blockFingers ε F ξ, ∀ z ∈ face (blockSide ε F ξ k).1,
      faceChart coord₁ (blockSide ε F ξ k) z = H ξ k 1 (coord ξ k z))
    (ξ η : RowBlock ε F) (k : Fin 5) (hk : k ∈ blockFingers ε F ξ) (l : Fin 5)
    (hl : l ∈ blockFingers ε F η)
    (hs : blockSide ε F η l = ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2))
    (z : E) (hz : z ∈ face (blockSide ε F ξ k).1) :
    H ξ k 1 (coord ξ k z) = fingerMirror (H η l 1 (coord η l z)) := by
  rw [← hcoord ξ k hk z hz, ← hcoord η l hl z (by rw [hs]; exact hz), hs]
  cases h : (blockSide ε F ξ k).2 <;> simp [faceChart, h, fingerMirror_fingerMirror]

/-- **The turns along the sides of a triangle.**  For a positive listing and the normal direction
in a frame at its first corner they are twice the framing and the halves. -/
theorem IsSetting.two_mul_add_rowHalves (hset : IsSetting oW X T K g)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hK : IsSpineComplex (restrict K X))
    (hKfin : K.faces.Finite)
    (h : IsCornerPictures K X ε F (chartHalf g) ends reg face coord rim angle P)
    (hends : ∀ v t, (ends v t false : Finset E) ∪ ends v t true = t)
    (hflat : ∀ σ ∈ K.faces, ∀ (q : Fin 5 → E) (c : ℝ), (∀ i, q i ∈ convexHull ℝ (σ : Set E)) →
        oW.HasSignedVolume q c → 0 < c → (∀ i : Fin 4, q i.succ ∈ levelSet K X) →
        1 / 2 < weightIn K X (q 0) → ∀ f : R3 → Y.carrier,
          (∀ v ∈ openCoords, ∀ z : levelSet K X,
            (z : E) = simplexPoint (fun i : Fin 4 => q i.succ) v → f v = Φ z) →
          ∀ v ∈ openCoords,
            IsTopologicallyOrientationPreservingAt (standardOrientation 3) Y.orientation f v)
    (hpos : ∀ ξ, ∀ y ∈ interior ((fun y => (Φ.symm y : E)) ⁻¹' reg ξ),
      IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
        ((P ξ).picture ∘ fun y => (Φ.symm y : E)) y)
    (hφ : ∀ Δ, Continuous (φ Δ)) (hφ' : ∀ Δ, BijOn (φ Δ) univ (levelFibre K X Δ.1))
    (hiso : ∀ ξ k, IsFaceIsotopy (blockPattern ε F ξ).arcs (blockArcSet ε F ξ) k (H ξ k) (H' ξ k))
    (hsym : ∀ ξ k t, IsSlotSymmetry (trueSlots K X ε F ξ k) (H ξ k t) (H' ξ k t))
    (hid : ∀ ξ k, (∀ v y, k ∈ blockFingers ε F ξ → fingerKey ε F ξ k = .inr (v, y) →
      ¬WellOrderingRel v y) → H ξ k = fun _ => id)
    (hcoord : ∀ ξ, ∀ k ∈ blockFingers ε F ξ, ∀ z ∈ face (blockSide ε F ξ k).1,
      faceChart coord₁ (blockSide ε F ξ k) z = H ξ k 1 (coord ξ k z))
    (hC : IsRowCharts P (chartHalf g) φ chart lo hi place turn base)
    {pic : RowBlock ε F → E → SphereThree}
    (htor : (rowData ε F hK n).IsTorusBoundary pic reg rim angle₁ chart lo hi place Ang)
    (hAng : ∀ ξ, ∀ a ∈ blockArcSet ε F ξ, ∀ t ∈ Icc (lo ξ a) (hi ξ a), ∀ w : Circle,
      (Ang (arcStrand ε F ξ a).1 (Circle.exp (2 * π * t), w) : ℂ) =
        blockTurn (blockPattern ε F ξ).arcs (H ξ) a (place ξ a t)
          ((Circle.exp (2 * π * turn ξ a t) * base ξ a (φ (arcStrand ε F ξ a).1 w) : Circle) : ℂ))
    {Δ : Triangle (restrict K X)} {p : Fin 3 → E} (hp : Finset.univ.image p = Δ.1)
    (hεp : ε.toFun p = 1) {κ : Fin 3} {L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ}
    (hA : IsCornerFrame X (g (p 0)) κ L p) :
    2 * (n Δ : ℝ) + (rowHalves ε F Δ : ℝ) =
      edgeTurns K X (chartHalf g) (cornerDirection L (g (p 0))) (edgePath coord H') (p 0) (p 1)
          Δ.1 +
        edgeTurns K X (chartHalf g) (cornerDirection L (g (p 0))) (edgePath coord H') (p 1) (p 2)
          Δ.1 +
        edgeTurns K X (chartHalf g) (cornerDirection L (g (p 0))) (edgePath coord H') (p 2) (p 0)
          Δ.1 := by
  have hlist : p = ![p 0, p 1, p 2] := by funext i; fin_cases i <;> rfl
  have hord : (restrict K X).IsOrderedFace p :=
    hlist ▸ isOrderedFace_of_eq_one ε (a := p 0) (b := p 1) (c := p 2) (hlist ▸ hεp)
  have hν := hset.continuousOn_cornerDirection hA hord ⟨0, rfl⟩
  have hν' := hset.bijOn_cornerDirection hA hord ⟨0, rfl⟩
  rw [hp] at hν hν'
  refine hC.two_mul_add_rowHalves h hK hKfin hiso hsym hid hAng
    (fun v w hf hlt => h.isEdgeIsotopy_edgePath hK hiso hsym hid
      (fun ξ η k hk l hl hs => mirror_of_faceChart hcoord ξ η k hk l hl hs) hf hlt)
    (hφ Δ) (hφ' Δ) (fun u hu b x hx => ?_) (htor.continuous_angle Δ) (n := n Δ) (htor.turning Δ)
    hν hν' (fun ξ j hj hΔ => hC.exists_eq_direction_mul h hK hends hφ hφ' hset hW hflat hpos hA
      ⟨0, rfl⟩ hp hεp hj hΔ) ?_ (hlist ▸ hεp)
  · exact fibrePoint_mem_iff (hset.fullSet_chartHalf u (Δ.2.1.2 hu) b) Δ.2.1.2
      (K.nonempty_of_mem_faces Δ.2.1.1) hx
  · rw [← hp]
    ext z
    simp [Fin.exists_fin_succ, eq_comm]

omit [Nonempty (Triangle (restrict K X))] in
/-- The inside of a triangle is in a region exactly when the triangle goes to it. -/
theorem openFace_subset_iff_region_eq {S : SimplicialComplex ℝ E} (hS : S.faces.Finite)
    (hSX : S.space = X) (hX : IsClosedPLSimplePolyhedron X) {region : Finset E → Regions X}
    (hreg : ∀ t ∈ S.faces, t.card = 3 → (region t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))
    (Δ : Triangle S) (D : Regions X) : openFace Δ.1 ⊆ D.1 ↔ region Δ.1 = D := by
  subst hSX
  refine (openFace_subset_region_iff hS hX hreg Δ.2.1 D).trans ⟨fun ⟨_, Δ', hle, he⟩ => ?_,
    fun he => ⟨fun z hz => notMem_singularSet_of_mem_triangle (isSpineComplex hS hX) Δ.2.1 Δ.2.2
      hz, Δ, Finset.Subset.refl _, he⟩⟩
  rwa [Finset.eq_of_subset_of_card_le hle (Δ'.2.2.trans Δ.2.2.symm).le]

omit [FiniteDimensional ℝ E] [Nonempty (Triangle (restrict K X))] [Fintype (RowBlock ε F)] in
/-- Each triangle has a positive listing with a frame at its first corner. -/
theorem IsSetting.exists_listedFrame (hset : IsSetting oW X T K g)
    (Δ : Triangle (restrict K X)) : ∃ (p : Fin 3 → E) (κ : Fin 3)
      (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ),
      Finset.univ.image p = Δ.1 ∧ ε.toFun p = 1 ∧ IsCornerFrame X (g (p 0)) κ L p := by
  obtain ⟨a, b, c, hab, hac, hbc, hΔ⟩ := Finset.card_eq_three.1 Δ.2.2
  have hord : (restrict K X).IsOrderedFace ![a, b, c] :=
    isOrderedFace_triple.2 ⟨hab, hac, hbc, hΔ ▸ Δ.2.1⟩
  obtain ⟨q, hq, hqΔ, hqε⟩ : ∃ q, (restrict K X).IsOrderedFace q ∧
      Finset.univ.image q = Δ.1 ∧ ε.toFun q = 1 := by
    have him : Finset.univ.image ![a, b, c] = Δ.1 := by
      rw [hΔ]
      ext z
      simp [Fin.exists_fin_succ, eq_comm]
    rcases ε.toFun_eq_one_or _ hord with h1 | h1
    · exact ⟨_, hord, him, h1⟩
    · have he : Finset.univ.image (![a, b, c] ∘ Equiv.swap 0 1) = Δ.1 := by
        rw [← Finset.image_image, Finset.image_univ_equiv, him]
      refine ⟨![a, b, c] ∘ Equiv.swap 0 1, ⟨hord.1.comp (Equiv.swap 0 1).injective, ?_⟩, he, ?_⟩
      · convert Δ.2.1
      · rw [ε.toFun_comp_perm, h1, Equiv.Perm.sign_swap (by decide)]
        rfl
  obtain ⟨κ, L, hL⟩ := hset.exists_cornerFrame hq 0
  exact ⟨q, κ, L, hqΔ, hqε, hL⟩

open Classical in
/-- **Summed over a region.**  Here each triangle has a positive listing with a frame at its first
corner, and the triangles of a region are those whose insides are in it. -/
theorem IsSetting.sum_two_mul_add_rowHalves [Fintype (Triangle (restrict K X))]
    (hset : IsSetting oW X T K g)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hK : IsSpineComplex (restrict K X))
    (hKfin : K.faces.Finite)
    (h : IsCornerPictures K X ε F (chartHalf g) ends reg face coord rim angle P)
    (hends : ∀ v t, (ends v t false : Finset E) ∪ ends v t true = t)
    (hflat : ∀ σ ∈ K.faces, ∀ (q : Fin 5 → E) (c : ℝ), (∀ i, q i ∈ convexHull ℝ (σ : Set E)) →
        oW.HasSignedVolume q c → 0 < c → (∀ i : Fin 4, q i.succ ∈ levelSet K X) →
        1 / 2 < weightIn K X (q 0) → ∀ f : R3 → Y.carrier,
          (∀ v ∈ openCoords, ∀ z : levelSet K X,
            (z : E) = simplexPoint (fun i : Fin 4 => q i.succ) v → f v = Φ z) →
          ∀ v ∈ openCoords,
            IsTopologicallyOrientationPreservingAt (standardOrientation 3) Y.orientation f v)
    (hpos : ∀ ξ, ∀ y ∈ interior ((fun y => (Φ.symm y : E)) ⁻¹' reg ξ),
      IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
        ((P ξ).picture ∘ fun y => (Φ.symm y : E)) y)
    (hφ : ∀ Δ, Continuous (φ Δ)) (hφ' : ∀ Δ, BijOn (φ Δ) univ (levelFibre K X Δ.1))
    (hiso : ∀ ξ k, IsFaceIsotopy (blockPattern ε F ξ).arcs (blockArcSet ε F ξ) k (H ξ k) (H' ξ k))
    (hsym : ∀ ξ k t, IsSlotSymmetry (trueSlots K X ε F ξ k) (H ξ k t) (H' ξ k t))
    (hid : ∀ ξ k, (∀ v y, k ∈ blockFingers ε F ξ → fingerKey ε F ξ k = .inr (v, y) →
      ¬WellOrderingRel v y) → H ξ k = fun _ => id)
    (hcoord : ∀ ξ, ∀ k ∈ blockFingers ε F ξ, ∀ z ∈ face (blockSide ε F ξ k).1,
      faceChart coord₁ (blockSide ε F ξ k) z = H ξ k 1 (coord ξ k z))
    (hC : IsRowCharts P (chartHalf g) φ chart lo hi place turn base)
    {pic : RowBlock ε F → E → SphereThree}
    (htor : (rowData ε F hK n).IsTorusBoundary pic reg rim angle₁ chart lo hi place Ang)
    (hAng : ∀ ξ, ∀ a ∈ blockArcSet ε F ξ, ∀ t ∈ Icc (lo ξ a) (hi ξ a), ∀ w : Circle,
      (Ang (arcStrand ε F ξ a).1 (Circle.exp (2 * π * t), w) : ℂ) =
        blockTurn (blockPattern ε F ξ).arcs (H ξ) a (place ξ a t)
          ((Circle.exp (2 * π * turn ξ a t) * base ξ a (φ (arcStrand ε F ξ a).1 w) : Circle) : ℂ))
    (hX : IsClosedPLSimplePolyhedron X) {region : Finset E → Regions X}
    (hreg : ∀ t ∈ (restrict K X).faces, t.card = 3 →
      (region t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))
    {p : Triangle (restrict K X) → Fin 3 → E} (hp : ∀ Δ, Finset.univ.image (p Δ) = Δ.1)
    (hεp : ∀ Δ, ε.toFun (p Δ) = 1) {κ : Triangle (restrict K X) → Fin 3}
    {L : Triangle (restrict K X) → (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ}
    (hA : ∀ Δ, IsCornerFrame X (g (p Δ 0)) (κ Δ) (L Δ) (p Δ)) (D : Regions X) :
    ((∑ Δ with region Δ.1 = D, (2 * n Δ + rowHalves ε F Δ) : ℤ) : ℝ) =
      ∑ Δ : Triangle (restrict K X) with openFace Δ.1 ⊆ D.1,
        (edgeTurns K X (chartHalf g) (cornerDirection (L Δ) (g (p Δ 0))) (edgePath coord H')
            (p Δ 0) (p Δ 1) Δ.1 +
          edgeTurns K X (chartHalf g) (cornerDirection (L Δ) (g (p Δ 0))) (edgePath coord H')
            (p Δ 1) (p Δ 2) Δ.1 +
          edgeTurns K X (chartHalf g) (cornerDirection (L Δ) (g (p Δ 0))) (edgePath coord H')
            (p Δ 2) (p Δ 0) Δ.1) := by
  have hsp : (restrict K X).space = X :=
    hset.space_restrict_eq
  have hfin : (restrict K X).faces.Finite := hKfin.subset fun _ hs => hs.1
  push_cast
  refine Finset.sum_congr (Finset.ext fun Δ => ?_) fun Δ _ =>
    hset.two_mul_add_rowHalves hW hK hKfin h hends hflat hpos hφ hφ' hiso hsym hid hcoord hC htor
      hAng (hp Δ) (hεp Δ) (hA Δ)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (openFace_subset_iff_region_eq hfin hsp hX hreg Δ D).symm

end Canon.ShadowRow

end
