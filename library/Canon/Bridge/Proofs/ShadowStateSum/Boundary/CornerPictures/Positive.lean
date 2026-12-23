/-
Pictures in the corners that preserve orientation.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Cut
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Exchange
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Orientation
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Pictures

/-!
# Positive pictures in the corners

The corners are cut into blocks and pictured.  At the vertices where the pictures reverse the
orientation of the manifold the two sides of all blocks are exchanged, and the pictures of the cuts
so changed preserve it everywhere.

## Main results

* `Canon.ShadowRow.exists_positiveCornerPictures`: the pictures.
-/

open Set Function Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter
open scoped Manifold

noncomputable section

namespace Canon.ShadowRow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {X : Set E}
  [Nonempty (Triangle (restrict K X))] {ε : (restrict K X).RegionOrientation}
  {F : (restrict K X).GermFrame}

/-- **The pictures in the corners, preserving orientation.**  Each has besides a point inside
that goes high over the plane of the blocks. -/
theorem exists_positiveCornerPictures (hK : IsSpineComplex (restrict K X))
    (hKfin : K.faces.Finite) {A : E → Bool → Set E}
    (hA : ∀ v, {v} ∈ (restrict K X).faces → IsVertexCut K X v (A v))
    {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2}
    {θ : ∀ v, facesAt K X v 3 → Bool → E → ℝ}
    (hθ : ∀ v, {v} ∈ (restrict K X).faces → IsVertexAngles (A v) (ends v) (θ v))
    (U : RowUntwist ε F) {Y : ClosedOrientedManifold 3} {e : Y.carrier → E} (he : Continuous e)
    (hei : Injective e) (her : range e = levelSet K X) :
    ∃ (reg : RowBlock ε F → Set E) (face : RowJoint ε F → Set E)
      (coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ) (rim : RowBlock ε F → Fin 10 → Set E)
      (angle : RowBlock ε F → Fin 10 → E → Circle)
      (P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
        (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)),
      IsCornerPictures K X ε F A ends reg face coord rim angle P ∧
      ∀ ξ, (∀ y ∈ interior (e ⁻¹' reg ξ), IsTopologicallyOrientationPreservingAt Y.orientation
          orientedSphereThree.orientation ((P ξ).picture ∘ e) y) ∧
        ∃ y ∈ interior (e ⁻¹' reg ξ),
          (P ξ).picture (e y) = toSphereThree (!₂[0, 26, 0] : E3) := by
  classical
  have hmem : ∀ ξ : RowBlock ε F, ({blockVertex ε F ξ} : Finset E) ∈ (restrict K X).faces :=
    fun ξ => singleton_mem_of_isNode (exists_isNode_blockVertex ε F ξ).choose_spec
  -- the cuts
  have hcut : ∀ v, ∃ (ex : VertexBlock ε F v → Bool)
      (Q : ∀ i : VertexBlock ε F v, BallPair E (BlockNode ε F i.1) (BlockBand ε F i.1)),
      {v} ∈ (restrict K X).faces → IsCornerCut K X ε F (A v) (ends v) (θ v) U.g ex Q := fun v => by
    by_cases hv : {v} ∈ (restrict K X).faces
    · obtain ⟨ex, Q, hQ⟩ := exists_cornerCut hK (hA v hv) (hθ v hv)
        fun ξ k hk => ⟨_, _, _, U.isUntwist ξ k hk⟩
      exact ⟨ex, Q, fun _ => hQ⟩
    · exact ⟨fun _ => false, fun i => absurd (i.2 ▸ hmem i.1) hv, fun h => absurd h hv⟩
  choose ex Q hQ using hcut
  obtain ⟨reg, face, coord, rim, angle, P, hP, hS⟩ := exists_cornerPictures hK hA hθ U hQ
  let side : RowBlock ε F → Bool → Set E := fun ξ => (Q (blockVertex ε F ξ) ⟨ξ, rfl⟩).side
  let ball : RowBlock ε F → Bool → E → E3 := fun ξ => (Q (blockVertex ε F ξ) ⟨ξ, rfl⟩).toBall
  have hhalf : ∀ ξ, IsHalvedPicture (P ξ).picture (reg ξ) (side ξ) (ball ξ) false := fun ξ => by
    obtain ⟨hreg, S, hpic, hn, hfix⟩ := hS ξ
    exact ⟨hreg, (Q _ _).isCompact_side, (Q _ _).continuousOn_toBall, (Q _ _).bijOn_toBall,
      S, hn, hfix, fun b y hy => by rw [Bool.xor_false]; exact hpic b y hy⟩
  obtain ⟨c, hc⟩ := hP.exists_exchange hK hKfin he hei her hhalf
  -- exchanged where the pictures reverse
  have hnew : ∀ v, ∃ (ex' : VertexBlock ε F v → Bool)
      (Q' : ∀ i : VertexBlock ε F v, BallPair E (BlockNode ε F i.1) (BlockBand ε F i.1)),
      ({v} ∈ (restrict K X).faces → IsCornerCut K X ε F (A v) (ends v) (θ v) U.g ex' Q') ∧
        ({v} ∈ (restrict K X).faces → ∀ i b, (Q' i).side b = (Q v i).side (xor b (c v)) ∧
          (Q' i).toBall b = (Q v i).toBall (xor b (c v))) := fun v => by
    by_cases h : {v} ∈ (restrict K X).faces ∧ c v = true
    · obtain ⟨Q', hQ', hs⟩ := (hQ v h.1).exists_exchange
      exact ⟨_, Q', fun _ => hQ', fun _ i b => by simpa [h.2] using hs i b⟩
    · refine ⟨ex v, Q v, hQ v, fun hv i b => ?_⟩
      obtain hcv : c v = false := by
        cases hcv : c v
        exacts [rfl, absurd ⟨hv, hcv⟩ h]
      simp [hcv]
  choose ex' Q' hQ' hside using hnew
  obtain ⟨reg', face', coord', rim', angle', P', hP', hS'⟩ := exists_cornerPictures hK hA hθ U hQ'
  refine ⟨reg', face', coord', rim', angle', P', hP', fun ξ => ?_⟩
  obtain ⟨hreg, S, hpic, hn, hfix⟩ := hS' ξ
  set Qi := Q' (blockVertex ε F ξ) ⟨ξ, rfl⟩
  have h' : IsHalvedPicture (P' ξ).picture (reg' ξ) Qi.side Qi.toBall false :=
    ⟨hreg, Qi.isCompact_side, Qi.continuousOn_toBall, Qi.bijOn_toBall,
      S, hn, hfix, fun b y hy => by rw [Bool.xor_false]; exact hpic b y hy⟩
  have hs := hside _ (hmem ξ) ⟨ξ, rfl⟩
  rw [show Qi.side = fun b => side ξ (xor b (c (blockVertex ε F ξ))) from funext fun b => (hs b).1,
    show Qi.toBall = fun b => ball ξ (xor b (c (blockVertex ε F ξ))) from funext fun b => (hs b).2]
    at h'
  have hh : IsHalvedPicture (P' ξ).picture (reg' ξ) (side ξ) (ball ξ)
      (xor false (c (blockVertex ε F ξ))) := by
    cases hcv : c (blockVertex ε F ξ)
    · simpa [hcv] using h'
    · simp only [hcv, Bool.xor_true] at h'
      simpa using h'.exchange
  have hregeq : reg' ξ = reg ξ := hh.eq_union.trans (hhalf ξ).eq_union.symm
  refine ⟨fun y hy => ?_, ?_⟩
  · have key : ∀ (pic : E → SphereThree) (R : Set E), R = reg ξ →
        IsHalvedPicture pic R (side ξ) (ball ξ) (xor false (c (blockVertex ε F ξ))) →
        ContinuousOn pic R → InjOn pic R → ∀ y ∈ interior (e ⁻¹' R),
          IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
            (pic ∘ e) y := by
      rintro pic R rfl
      exact hc ξ pic
    exact key _ _ hregeq hh (P' ξ).continuousOn_picture (P' ξ).injOn_picture y hy
  · have hsub : reg' ξ ⊆ range e := fun y hy =>
      her ▸ cornerPiece_subset_levelSet _ (hP'.reg_subset ξ hy)
    obtain ⟨y, hy, hye, -⟩ := (hh.comap he hei hsub).exists_mem_interior_high
      ((P' ξ).continuousOn_picture.comp he.continuousOn fun _ h => h)
      ((P' ξ).injOn_picture.comp hei.injOn fun _ h => h)
    exact ⟨y, hy, hye⟩

end Canon.ShadowRow

end
