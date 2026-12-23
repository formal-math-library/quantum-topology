/-
The boundary of a shadowed manifold pictured in its row.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Labels
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeSymmetry
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.SmoothingUnique
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Tori
import Canon.Bridge.Proofs.ShadowStateSum.Value.RowInvariant
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain

/-!
# The level set in the row

The turned pictures in the corners and the solid tori over the triangles cover the level set
around a shadow, so they picture every manifold that a homeomorphism identifies with it in the row
of the triangulated shadow.  Coordinates that are mirror images at the two sides of each pair come
from one chart of the pair, and a point pictured high above a block is inside its region.

## Main results

* `Canon.CraneYetter.UsedPicture.exists_highPoint`: a point well inside a region;
* `Canon.ShadowRow.RowData.exists_jointPictures`: one chart for both sides of each pair;
* `Canon.ShadowRow.RowData.isPicturedIn_of_isTorusBoundary`: transport to a manifold;
* `Canon.ShadowRow.IsCornerPictures.isPicturedIn`: the level set in the row;
* `Canon.ShadowRow.areOrientedHomeomorphic_of_smoothings`: two smoothings of the boundary.
-/

open Set Metric Filter Function Topology Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter
open scoped Manifold ContDiff

noncomputable section

namespace Canon.CraneYetter

variable {B : BlockArcs} {K : Set (Fin 5)} {J : Set (Fin 10)} {X : Type*} [TopologicalSpace X]
  {A : Set X} {face : Fin 5 → Set X} {coord : Fin 5 → X → ℂ × ℝ} {rim : Fin 10 → Set X}
  {angle : Fin 10 → X → Circle}

/-- The same picture with coordinates that agree on the faces and the same arcs. -/
def UsedPicture.recoord (P : UsedPicture B K J A face coord rim angle)
    {coord' : Fin 5 → X → ℂ × ℝ} {J' : Set (Fin 10)} (hJ : J' = J)
    (hc : ∀ k ∈ K, ∀ y ∈ A ∩ face k, coord' k y = coord k y) :
    UsedPicture B K J' A face coord' rim angle where
  picture := P.picture
  continuousOn_picture := P.continuousOn_picture
  injOn_picture := P.injOn_picture
  image_picture := hJ ▸ P.image_picture
  mem_face_iff := P.mem_face_iff
  picture_face k hk y hy := (hc k hk y hy).symm ▸ P.picture_face k hk y hy
  mem_rim_iff j hj := P.mem_rim_iff j (hJ ▸ hj)
  picture_rim j hj := P.picture_rim j (hJ ▸ hj)

/-- A point pictured high above a block has the region as a neighbourhood. -/
theorem UsedPicture.exists_highPoint [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (P : UsedPicture B K J A face coord rim angle) (hA : IsCompact A) :
    ∃ y z, A ∈ 𝓝 y ∧ P.picture y = toSphereThree z ∧ z ∉ starOuter := by
  classical
  set U : Set (EuclideanSpace ℝ (Fin 3)) := {x | 24 < x 1} with hU
  have hUo : IsOpen U :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have hsub : toSphereThree '' U ⊆ P.picture '' A := by
    rw [P.image_picture]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    rw [toSphereThree_injective e] at hx'
    have hx : (24 : ℝ) < x 1 := hx
    rcases hx' with h | ⟨h, -⟩
    · obtain ⟨k, -, u, hu, rfl⟩ := mem_iUnion₂.1 h
      have h2 := (coneModel_bounds (.inl hu)).2.2
      simp [fingerPoint] at hx
      linarith
    · linarith
  obtain ⟨a, ha⟩ : ∃ a, P.picture a ∈ toSphereThree '' U := by
    obtain ⟨a, -, e⟩ := hsub ⟨!₂[0, 100, 0], by norm_num [hU], rfl⟩
    exact ⟨a, e ▸ ⟨_, by norm_num [hU], rfl⟩⟩
  have : Nonempty X := ⟨a⟩
  set G : EuclideanSpace ℝ (Fin 3) → X := fun x => invFunOn P.picture A (toSphereThree x)
  have hGA : ∀ x ∈ U, G x ∈ A ∧ P.picture (G x) = toSphereThree x := fun x hx =>
    invFunOn_pos (hsub (mem_image_of_mem _ hx))
  have hGc : ContinuousOn G U := by
    refine (continuousOn_image_of_isCompact hA P.continuousOn_picture
      (g := invFunOn P.picture A) (continuousOn_id.congr fun y hy => ?_)).comp
      continuous_toSphereThree.continuousOn fun x hx => hsub (mem_image_of_mem _ hx)
    exact P.injOn_picture (invFunOn_pos ⟨y, hy, rfl⟩).1 hy (invFunOn_pos ⟨y, hy, rfl⟩).2
  have hGi : InjOn G U := fun x hx x' hx' e =>
    toSphereThree_injective ((hGA x hx).2.symm.trans (e ▸ (hGA x' hx').2))
  have hopen : IsOpen (G '' U) :=
    Canon.isOpen_image_of_injOn_of_chartedSpace (n := 3) (by simp) hUo hGc hGi
  have hz : (!₂[(0 : ℝ), 100, 0] : EuclideanSpace ℝ (Fin 3)) ∈ U := by norm_num [hU]
  refine ⟨G _, _, mem_of_superset (hopen.mem_nhds (mem_image_of_mem G hz)) ?_, (hGA _ hz).2, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hGA x hx).1
  · rintro (⟨-, h, -⟩ | ⟨k, -, -, h⟩) <;> norm_num [mem_Icc] at h

end Canon.CraneYetter

namespace Canon.ShadowRow

namespace RowData

variable {ν σ τ : Type} (R : RowData ν σ τ) {Z : Type} [TopologicalSpace Z] {region : ν → Set Z}
  {face : σ → Set Z} {rim : ν → Fin 10 → Set Z} {angle : ν → Fin 10 → Z → Circle}

/-- **One chart for both sides of each pair.** Coordinates that are mirror images at the two sides
of each pair are read in one chart of the pair. -/
theorem exists_jointPictures {J : ν → Finset (Fin 10)} (hJ : ∀ ξ, R.usedArcs ξ = J ξ)
    {coord : ν → Fin 5 → Z → ℂ × ℝ}
    (P : ∀ ξ, UsedPicture (R.pattern ξ).arcs (R.fingers ξ) (J ξ) (region ξ)
      (fun k => face (R.side ξ k).1) (coord ξ) (rim ξ) (angle ξ))
    (hmirror : ∀ ξ η, ∀ k ∈ R.fingers ξ, ∀ l ∈ R.fingers η, ∀ c b, R.side ξ k = (c, b) →
      R.side η l = (c, !b) → ∀ z ∈ face c, coord ξ k z = fingerMirror (coord η l z)) :
    ∃ (H : σ → Z → ℂ × ℝ) (Q : ∀ ξ, UsedPicture (R.pattern ξ).arcs (R.fingers ξ) (R.usedArcs ξ)
        (region ξ) (fun k => face (R.side ξ k).1) (fun k => faceChart H (R.side ξ k)) (rim ξ)
        (angle ξ)), ∀ ξ, (Q ξ).picture = (P ξ).picture := by
  choose pos hpos using fun c : σ => (R.existsUnique_side (c, true)).exists
  refine ⟨fun c => coord (pos c).1 (pos c).2,
    fun ξ => (P ξ).recoord (by rw [hJ]) fun k hk y hy => ?_, fun ξ => rfl⟩
  generalize hs : R.side ξ k = s at hy
  obtain ⟨c, b⟩ := s
  cases b
  · have hy : y ∈ face c := by
      have := hy.2
      simpa [hs] using this
    rw [faceChart, if_neg Bool.false_ne_true]
    exact (hmirror ξ _ k hk _ (hpos c).1 c false hs (hpos c).2 y hy).symm
  · have e : (ξ, k) = pos c := (R.existsUnique_side (c, true)).unique ⟨hk, hs⟩ (hpos c)
    rw [faceChart, if_pos rfl, ← e]

variable {S : Set Z} {H : σ → Z → ℂ × ℝ}
  {chart : τ → ℂ × Circle → Z} {lo hi : ν → Fin 10 → ℝ} {place : ν → Fin 10 → ℝ → ℝ}
  {A : τ → Circle × Circle → Circle}

/-- **Transport to a manifold.** Regions in a set and solid tori that cover it picture every
oriented manifold homeomorphic to the set, if the pictures read there preserve orientation. -/
theorem isPicturedIn_of_isTorusBoundary [T2Space Z] [Fintype ν] [DecidableEq ν] [Nonempty ν]
    (P : ∀ ξ, UsedPicture (R.pattern ξ).arcs (R.fingers ξ) (R.usedArcs ξ) (region ξ)
      (fun k => face (R.side ξ k).1) (fun k => faceChart H (R.side ξ k)) (rim ξ) (angle ξ))
    (hcpt : ∀ ξ, IsCompact (region ξ)) (hS : ∀ ξ, region ξ ⊆ S)
    (hface : ∀ ξ, ∀ k ∈ R.fingers ξ, face (R.side ξ k).1 ⊆ region ξ)
    (hinter : ∀ ξ η, ξ ≠ η → ∀ y ∈ region ξ ∩ region η, ∃ c, y ∈ face c ∧
      (∃ k ∈ R.fingers ξ, (R.side ξ k).1 = c) ∧ ∃ k ∈ R.fingers η, (R.side η k).1 = c)
    (htor : R.IsTorusBoundary (fun ξ => (P ξ).picture) region rim angle chart lo hi place A)
    (hchart : ∀ Δ, chart Δ '' (closedBall 0 1 ×ˢ univ) ⊆ S)
    (hcover : ∀ y ∈ S, (∃ ξ, y ∈ region ξ) ∨ ∃ Δ, y ∈ chart Δ '' (closedBall 0 1 ×ˢ univ))
    (hconn : IsConnected S) {Y : ClosedOrientedManifold 3} (e : Y.carrier ≃ₜ S)
    (hpos : ∀ ξ, ∀ y ∈ interior ((fun y => (e y : Z)) ⁻¹' region ξ),
      IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
        (fun y => (P ξ).picture (e y)) y)
    {turn : τ → ℝ → ℝ} (hturn : ∀ Δ, Continuous (turn Δ) ∧ (∀ x ≤ 1 / 4, turn Δ x = 0) ∧
      ∀ x, 3 / 4 ≤ x → turn Δ x = R.framing Δ)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hom : AreOrientedHomeomorphic o.toOther Y.orientation) : IsPicturedIn R turn o := by
  classical
  obtain ⟨torus, hTc, hTinj, hTreg, hTpic, hTim⟩ := R.exists_torus htor hturn
  have := isConnected_iff_connectedSpace.1 hconn
  have hYc : ConnectedSpace Y.carrier :=
    e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨y₁⟩ := hYc.toNonempty
  let f : Y.carrier → Z := fun y => e y
  have hf : Continuous f := continuous_subtype_val.comp e.continuous
  have hfi : Injective f := Subtype.val_injective.comp e.injective
  have hr : ∀ ξ, region ξ ⊆ range f := fun ξ x hx =>
    ⟨e.symm ⟨x, hS ξ hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hTS : ∀ Δ p, ‖(p : Circle × ℂ).2‖ ≤ 1 → torus Δ p ∈ S := fun Δ p hp =>
    hchart Δ (hTim Δ ▸ mem_image_of_mem (torus Δ) hp)
  let t : τ → Circle × ℂ → Y.carrier := fun Δ p =>
    if hp : torus Δ p ∈ S then e.symm ⟨_, hp⟩ else y₁
  have ht : ∀ Δ p, ‖(p : Circle × ℂ).2‖ ≤ 1 → f (t Δ p) = torus Δ p := fun Δ p hp => by
    simp [t, f, hTS Δ p hp]
  let Q := fun ξ => (P ξ).comap hf hfi (hr ξ)
  refine ⟨Y, fun ξ => f ⁻¹' region ξ, fun c => f ⁻¹' face c, fun c y => H c (f y),
    fun ξ j => f ⁻¹' rim ξ j, fun ξ j y => angle ξ j (f y), t,
    fun ξ => (Q ξ).recoord rfl fun k _ y _ => ?_, hYc, ?_, ?_, hom⟩
  · unfold faceChart
    split_ifs <;> rfl
  · exact
    { isCompact_region := fun ξ => ((hcpt ξ).isClosed.preimage hf).isCompact
      face_subset := fun ξ k hk => preimage_mono (hface ξ k hk)
      mem_face_of_mem_inter := fun ξ η hne y hy => hinter ξ η hne (f y) hy
      continuousOn_torus := fun Δ => by
        have : Continuous fun p : {p : Circle × ℂ | ‖p.2‖ ≤ 1} =>
            e.symm ⟨torus Δ p, hTS Δ p p.2⟩ :=
          e.symm.continuous.comp
            ((continuousOn_iff_continuous_domRestrict.1 (hTc Δ)).subtype_mk _)
        refine continuousOn_iff_continuous_domRestrict.2 (this.congr fun p => ?_)
        simp [t, Set.domRestrict, hTS Δ p p.2]
      torus_eq_imp := fun Δ Δ' p hp p' hp' h => hTinj Δ Δ' p hp p' hp' (by
        rw [← ht Δ p hp, ← ht Δ' p' hp', h])
      exists_region := fun Δ p hp => by
        obtain ⟨ξ, h⟩ := hTreg Δ p hp
        exact ⟨ξ, by rw [mem_preimage, ht Δ p hp.le]; exact h⟩
      torus_region := fun ξ Δ p hp h => by
        rw [mem_preimage, ht Δ p hp] at h
        obtain ⟨h1, a, ha, hl, hrim, hang⟩ := hTpic ξ Δ p hp h
        refine ⟨h1, a, ha, hl, by rw [mem_preimage, ht Δ p hp]; exact hrim, fun s hs => ?_⟩
        simp only [UsedPicture.recoord, UsedPicture.comap, Q, comp_apply, ht Δ p hp] at hs ⊢
        exact hang s hs
      cover := fun y => by
        rcases hcover (f y) (e y).2 with ⟨ξ, h⟩ | ⟨Δ, h⟩
        · exact .inl ⟨ξ, h⟩
        · rw [← hTim Δ] at h
          obtain ⟨p, hp, hpy⟩ := h
          exact .inr ⟨Δ, p, hp, hfi ((ht Δ p hp).trans hpy)⟩ }
  · obtain ⟨ξ⟩ := ‹Nonempty ν›
    obtain ⟨y, z, hy, hz, hz'⟩ := (Q ξ).exists_highPoint ((hcpt ξ).isClosed.preimage hf).isCompact
    exact ⟨ξ, y, z, hy, hz, hz', hpos ξ y (mem_interior_iff_mem_nhds.2 hy)⟩

end RowData

section Shadow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame}
  {A : E → Bool → Set E} {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2}
  {reg : RowBlock ε F → Set E} {face : RowJoint ε F → Set E}
  {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ} {rim : RowBlock ε F → Fin 10 → Set E}
  {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}
  (h : IsCornerPictures K X ε F A ends reg face coord rim angle P)
  (hK : IsSpineComplex (restrict K X))
include h hK

/-- A block with a point on the fibre of an edge at its vertex has the finger of the edge. -/
theorem IsCornerPictures.exists_edgeFinger {ξ : RowBlock ε F} {y : E}
    (hn : IsNode (restrict K X) (blockVertex ε F ξ) y) {z : E} (hz : z ∈ reg ξ)
    (hzf : z ∈ levelFibre K X {blockVertex ε F ξ, y}) :
    ∃ k ∈ blockFingers ε F ξ, fingerKey ε F ξ k = .inr (blockVertex ε F ξ, y) := by
  obtain ⟨⟨η, l⟩, ⟨hl, e⟩, -⟩ := existsUnique_fingerKey_node ε F hK hn
  by_cases hne : η = ξ
  · subst hne
    exact ⟨l, hl, e⟩
  have hv := fst_eq_blockVertex ε F hl e
  rw [← h.face_eq_levelFibre hl e] at hzf
  have hzη := h.face_subset η l hl hzf
  obtain ⟨c, hzc, ⟨i, hi, hic⟩, i', hi', hic'⟩ := h.meet η ξ hne hv.symm z ⟨hzη, hz⟩
  have hil := (P η).eq_of_mem_faces hl hi hzη hzf (show z ∈ face (blockSide ε F η i).1 from
    hic ▸ hzc)
  subst hil
  have hu := fun x => existsUnique_blockSide ε F hK x
  by_cases hb : (blockSide ε F ξ i').2 = (blockSide ε F η l).2
  · exact absurd (congrArg Prod.fst ((hu (blockSide ε F η l)).unique (y₁ := (η, l))
      (y₂ := (ξ, i')) ⟨hl, rfl⟩ ⟨hi', Prod.ext (hic'.trans hic.symm) hb⟩)) hne
  obtain ⟨hvy, η', l', hl', -, hy, -, hs⟩ := exists_edge_opposite ε F hK hl e
  have : (η', l') = (ξ, i') := (hu _).unique ⟨hl', hs⟩ ⟨hi', Prod.ext (hic'.trans hic.symm)
    (by cases h1 : (blockSide ε F η l).2 <;> cases h2 : (blockSide ε F ξ i').2 <;> simp_all)⟩
  exact absurd ((congrArg (fun p => blockVertex ε F p.1) this).symm.trans hy) hvy

/-- Two regions meet in faces of both. -/
theorem IsCornerPictures.exists_face_of_mem_inter {ξ η : RowBlock ε F} (hne : ξ ≠ η) {z : E}
    (hz : z ∈ reg ξ ∩ reg η) :
    ∃ c, z ∈ face c ∧ (∃ k ∈ blockFingers ε F ξ, (blockSide ε F ξ k).1 = c) ∧
      ∃ k ∈ blockFingers ε F η, (blockSide ε F η k).1 = c := by
  by_cases hv : blockVertex ε F ξ = blockVertex ε F η
  · exact h.meet ξ η hne hv z hz
  have hvf : ∀ ζ : RowBlock ε F, {blockVertex ε F ζ} ∈ (restrict K X).faces := fun ζ => by
    obtain ⟨j⟩ : Nonempty (BlockBand ε F ζ) := inferInstance
    obtain ⟨x, hx⟩ := exists_isNode_blockVertex ε F ζ
    obtain ⟨tree⟩ := exists_vertexTree ε F hK hx
    exact (restrict K X).down_closed (bandTriangle ε F ζ j).2.1 (Finset.singleton_subset_iff.2
      (tree.mem_bandTriangle hK ⟨ζ, rfl⟩ j)) (Finset.singleton_nonempty _)
  obtain ⟨he, hzf⟩ := mem_facesAt_of_mem_inter hK.card_le (hvf ξ) (hvf η) hv
    ⟨h.reg_subset ξ hz.1, h.reg_subset η hz.2⟩
  obtain ⟨y, hy, hn⟩ := exists_isNode_of_facesAt he
  obtain rfl : y = blockVertex ε F η := by
    have : blockVertex ε F η ∈ ({blockVertex ε F ξ, y} : Finset E) := hy ▸ by simp
    simpa [Ne.symm hv, eq_comm] using this
  have hn' : IsNode (restrict K X) (blockVertex ε F η) (blockVertex ε F ξ) :=
    hn.elim (fun h => .inl (isSingularEdge_swap h)) fun h => .inr h.swap
  obtain ⟨k, hk, e⟩ := h.exists_edgeFinger hK hn hz.1 hzf
  obtain ⟨l, hl, e'⟩ := h.exists_edgeFinger hK hn' hz.2 (by rwa [Finset.pair_comm])
  refine ⟨_, by rw [h.face_eq_levelFibre hk e]; exact hzf, ⟨k, hk, rfl⟩, l, hl, ?_⟩
  obtain ⟨-, η', l', hl', e'', -, -, hs⟩ := exists_edge_opposite ε F hK hk e
  have : (η', l') = (η, l) :=
    (existsUnique_fingerKey_node ε F hK hn').unique ⟨hl', e''⟩ ⟨hl, e'⟩
  rw [Prod.mk.injEq] at this
  rw [← this.1, ← this.2, hs]

/-- **The level set in the row.** Turned pictures in the corners with one chart at each pair, with
tori over the triangles filling their pieces, picture every manifold homeomorphic to the level
set, if the pictures read there preserve orientation. -/
theorem IsCornerPictures.isPicturedIn [FiniteDimensional ℝ E] [Fintype (RowBlock ε F)]
    [DecidableEq (RowBlock ε F)]
    (hconn : IsConnected (levelSet K X)) (n : Triangle (restrict K X) → ℤ)
    {H : RowJoint ε F → E → ℂ × ℝ} {angle₁ : RowBlock ε F → Fin 10 → E → Circle}
    (Q : ∀ ξ, UsedPicture ((rowData ε F hK n).pattern ξ).arcs ((rowData ε F hK n).fingers ξ)
      ((rowData ε F hK n).usedArcs ξ) (reg ξ) (fun k => face ((rowData ε F hK n).side ξ k).1)
      (fun k => faceChart H ((rowData ε F hK n).side ξ k)) (rim ξ) (angle₁ ξ))
    {chart : Triangle (restrict K X) → ℂ × Circle → E} {lo hi : RowBlock ε F → Fin 10 → ℝ}
    {place : RowBlock ε F → Fin 10 → ℝ → ℝ}
    {Ang : Triangle (restrict K X) → Circle × Circle → Circle}
    (hchart : ∀ Δ, chart Δ '' (closedBall 0 1 ×ˢ univ) = levelPiece K X Δ.1)
    (htor : (rowData ε F hK n).IsTorusBoundary (fun ξ => (Q ξ).picture) reg rim angle₁ chart lo hi
      place Ang)
    {Y : ClosedOrientedManifold 3} (e : Y.carrier ≃ₜ levelSet K X)
    (hpos : ∀ ξ, ∀ y ∈ interior ((fun y => (e y : E)) ⁻¹' reg ξ),
      IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
        (fun y => (Q ξ).picture (e y)) y)
    {turn : Triangle (restrict K X) → ℝ → ℝ}
    (hturn : ∀ Δ, Continuous (turn Δ) ∧ (∀ x ≤ 1 / 4, turn Δ x = 0) ∧
      ∀ x, 3 / 4 ≤ x → turn Δ x = n Δ)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hom : AreOrientedHomeomorphic o.toOther Y.orientation) :
    IsPicturedIn (rowData ε F hK n) turn o := by
  classical
  have : Nonempty (RowBlock ε F) :=
    ⟨((existsUnique_blockSide ε F hK ((exists_jointStrand ε F hK
      (Classical.arbitrary _)).choose.1, true)).exists.choose).1⟩
  refine (rowData ε F hK n).isPicturedIn_of_isTorusBoundary Q h.isCompact_reg
    (fun ξ x hx => cornerPiece_subset_levelSet _ (h.reg_subset ξ hx)) h.face_subset
    (fun ξ η hne y hy => h.exists_face_of_mem_inter hK hne hy) htor
    (fun Δ => (hchart Δ).trans_subset fun x hx => hx.1) (fun y hy => ?_) hconn e hpos hturn hom
  rw [levelSet_eq_corners hK.card_le] at hy
  rcases hy with hy | hy
  · obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hy
    obtain ⟨ξ, -, hξ⟩ := h.cover v hv y hyv
    exact .inl ⟨ξ, hξ⟩
  · obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    exact .inr ⟨⟨t, ht⟩, by rw [hchart]; exact hyt⟩

end Shadow

/-- Two oriented smoothings of one boundary are orientedly homeomorphic. -/
theorem areOrientedHomeomorphic_of_smoothings {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {W : SimplicialComplex ℝ E} {oW : W.Orientation 4}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {h : (W.boundary 4).space ≃ₜ M} (hs : oW.IsBoundarySmoothing h o)
    {Y : ClosedOrientedManifold 3}
    (hY : ∃ (o' : Manifold.Orientation (𝓡 3) Y.carrier) (h' : (W.boundary 4).space ≃ₜ Y.carrier),
      oW.IsBoundarySmoothing h' o' ∧ Y.orientation = o'.toOther) :
    AreOrientedHomeomorphic o.toOther Y.orientation := by
  obtain ⟨o', h', hs', hY⟩ := hY
  exact ⟨h.symm.trans h', hY ▸ (o.homeomorphPreserves_toOther_iff o' _).2
    (hs.homeomorphPreserves hs')⟩

end Canon.ShadowRow

end
