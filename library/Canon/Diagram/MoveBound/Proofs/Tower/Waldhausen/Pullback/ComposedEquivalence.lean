/-
The equivalence of edge paths from the list of a pulled cut to the list of the cut of its target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.PieceEquivalence
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CutPiece
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.RimFaces
import Canon.Lemmas.LowDimensionalTopology.Tower.ImageSquares

/-!
# The composed equivalence

The list of a pulled cut maps by flat walks to the target off the surface, and the faces off the
surface map to the list of the cut of the target.  When both maps are equivalences of edge paths,
so is their composition.  A label of the cut is joined to one on the frontier of the placed list,
which is over the surface, with a twin across a crossed edge, or over the old frontier, where its
image is a side label.

## Main results

* `LowDimensionalTopology.Tower.IsPulledCut.isBandCollapse`: the list of a pulled cut closes the bands.
* `LowDimensionalTopology.Tower.IsPulledCut.map_mem_flatten`: labels go to labels.
* `LowDimensionalTopology.Tower.exists_composed_equivalence`: **the composed equivalence.**
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Conjugacy (mem_tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s j w : ℕ} {dY d d₁ : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}

/-- The list of a pulled cut closes the bands. -/
theorem IsPulledCut.isBandCollapse (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁) :
    IsBandCollapse d Vd x d₁ L q :=
  ⟨hU.injOn_place, hU.image_place, hU.mapsTo_collapse, hU.surjOn_collapse, hU.injOn_collapse,
    hU.two_collapse, hU.supp_collapse, fun u hu => (hU.band_collapse u hu).1⟩

/-- **A label of a pulled cut goes to a label of the target.** -/
theorem IsPulledCut.map_mem_flatten (hY : IsTetrahedronList dY) (hy : IsTargetCut s j dY V y)
    (hp : IsMatchedPiece s dY X g d P f π)
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁) {a : Fin (d₁.1 + 1)}
    (ha : (a : ℕ) ∈ d₁.2.flatten) : (f₁ a : ℕ) ∈ dY.2.flatten := by
  have hc := hU.isBandCollapse
  have hmark := hy.isMarking hY
  obtain ⟨-, -, -, -, hfr, -⟩ := exists_cut_piece hp.isList hU.label hU.numbers hU.two_sided
    hp.injOn hp.image_eq hp.subset_closure_interior hp.frontier_faces hp.isManifold
    hp.isIrreducible hU.meets_frontier hU.isList hU.card_tetraList_le hc
  have hinj : InjOn (P.comp L) (tetrahedraSpace d₁) := hp.injOn.comp hU.injOn_place fun u hu =>
    cutComplement_subset_space hp.isList hU.label x (hU.image_place ▸ mem_image_of_mem L hu)
  obtain ⟨B, v, u, i, hv, hu, huX, hi⟩ :=
    exists_track_to_frontier_of_injOn hinj rfl ha
  rw [LinearMap.coe_comp, hfr] at huX
  obtain ⟨u', ⟨hu', hcase⟩, he⟩ := huX
  obtain rfl : u = u' := (hinj hu' hu he).symm
  -- the last label
  have hfi : listFace dY (f₁ i) (f₁ i) (f₁ i) := by
    rcases hcase with hband | hold
    · obtain ⟨m, hm, -, hm0⟩ := mem_tetrahedraSpace.1 hu
      have him : (i : ℕ) ∈ m := by_contra fun h => hi (hm0 i h)
      obtain ⟨m', hm', htw⟩ := hU.twin_face m hm
      obtain ⟨i', hi', hne, htwin⟩ := htw i him (((hU.band_collapse u hu).2.1 hband) i hi)
      obtain ⟨t, b, b', hb, -, -⟩ := (hU.twin i i' (List.mem_flatten.2 ⟨m, hm, him⟩)
        (List.mem_flatten.2 ⟨m', hm', hi'⟩) hne.symm htwin).1
      exact (listFace_iff_exists hY hy.label).2 ⟨t, ⟨b, hb⟩, ⟨b, hb⟩, b, hb⟩
    · have hqu := hU.mapsTo_collapse hu
      obtain ⟨hz, -, -⟩ := hp.map_spec hqu hold
      obtain ⟨m, hm, -, hm0⟩ := mem_tetrahedraSpace.1 hz
      have := not_not.1 fun h =>
        (hU.frontier_sideLabel hY hy hp hu hold hi).1 (hm0 (f₁ i) h)
      exact ⟨m, hm, this, this, this⟩
  -- along the track
  have himg := hU.isWalkMap.isTrack_walkImage hmark.isFaceRel_offFaces hv.head hv.last
    (hv.edges isFaceRel_listFace) hv.length_le
  obtain ⟨t, ht⟩ := exists_eq_cons himg.head
  refine listFace_self_iff.1 ?_
  cases t with
  | nil =>
    have := himg.last
    rw [ht] at this
    rwa [show f₁ a = f₁ i by simpa using this]
  | cons z t =>
    have := himg.chain
    rw [ht] at this
    exact isFaceRel_listFace.dup
      (isFaceRel_listFace.rot (List.isChain_cons_cons.1 this).1.1.1)

/-- **The composed equivalence.**  The map of a pulled cut followed by that of the cut of the
target takes labels to labels and is an equivalence of edge paths. -/
theorem exists_composed_equivalence {s w j Bc : ℕ} {dY d d₁ dZ : ℕ × List (List ℕ)} {X g P f π}
    {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
    {y : Fin (tetraList dY).length × Fin 10 → ℕ} {Vd x L q f₁ π₁}
    {ζ : Fin (dY.1 + 1) → Fin (dZ.1 + 1)}
    {ρ : Fin (dY.1 + 1) → Fin (dY.1 + 1) → List (Fin (dZ.1 + 1))}
    (hY : IsTetrahedronList dY) (hy : IsTargetCut s j dY V y)
    (hp : IsMatchedPiece s dY X g d P f π)
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    (hζ : IsWalkMap (offFaces (listFace dY) (IsCrossed V y)) (listFace dZ) Bc Bc ζ ρ)
    (hvert : ∀ i : Fin (dY.1 + 1), (i : ℕ) ∈ dY.2.flatten → (ζ i : ℕ) ∈ dZ.2.flatten)
    (hζnull : ∀ (a : Fin (dY.1 + 1)) (l : List (Fin (dY.1 + 1))),
      (a :: l).IsChain (fun u v => offFaces (listFace dY) (IsCrossed V y) u u v) →
      (a :: l).getLast? = some a → IsNullPath dZ (walkImage ζ ρ (a :: l)) →
      ∃ n, MovesWithin (offFaces (listFace dY) (IsCrossed V y)) n (a :: l) [a])
    (hζlift : ∀ (a b : Fin (dY.1 + 1)) (v : List (Fin (dZ.1 + 1))),
      (a : ℕ) ∈ dY.2.flatten → (b : ℕ) ∈ dY.2.flatten →
      (ζ a :: v).IsChain (fun u w => listFace dZ u u w) → (ζ a :: v).getLast? = some (ζ b) →
      ∃ l, (a :: l).IsChain (fun u w => offFaces (listFace dY) (IsCrossed V y) u u w) ∧
        (a :: l).getLast? = some b ∧
        ∃ n, MovesWithin (listFace dZ) n (walkImage ζ ρ (a :: l)) (ζ a :: v))
    (hζto : ∀ c : Fin (dZ.1 + 1), (c : ℕ) ∈ dZ.2.flatten →
      ∃ (a : Fin (dY.1 + 1)) (v : List (Fin (dZ.1 + 1))), (a : ℕ) ∈ dY.2.flatten ∧
        (ζ a :: v).IsChain (fun u w => listFace dZ u u w) ∧ (ζ a :: v).getLast? = some c)
    (hnull : ∀ (a : Fin (d₁.1 + 1)) (l : List (Fin (d₁.1 + 1))),
      (a :: l).IsChain (fun u v => listFace d₁ u u v) → (a :: l).getLast? = some a →
      (∃ n, MovesWithin (offFaces (listFace dY) (IsCrossed V y)) n
        (walkImage f₁ π₁ (a :: l)) [f₁ a]) → IsNullPath d₁ (a :: l))
    (hlift : ∀ (a b : Fin (d₁.1 + 1)) (v : List (Fin (dY.1 + 1))),
      (a : ℕ) ∈ d₁.2.flatten → (b : ℕ) ∈ d₁.2.flatten →
      (f₁ a :: v).IsChain (FlatStep (listFace dY) (IsCrossed V y)) →
      (f₁ a :: v).getLast? = some (f₁ b) →
      ∃ l, (a :: l).IsChain (fun u z => listFace d₁ u u z) ∧ (a :: l).getLast? = some b ∧
        ∃ n, MovesWithin (offFaces (listFace dY) (IsCrossed V y)) n
          (walkImage f₁ π₁ (a :: l)) (f₁ a :: v))
    (hto : ∀ z : Fin (dY.1 + 1), (z : ℕ) ∈ dY.2.flatten →
      ∃ (a : Fin (d₁.1 + 1)) (v : List (Fin (dY.1 + 1))), (a : ℕ) ∈ d₁.2.flatten ∧
        (f₁ a :: v).IsChain (FlatStep (listFace dY) (IsCrossed V y)) ∧
        (f₁ a :: v).getLast? = some z) :
    (∀ a : Fin (d₁.1 + 1), (a : ℕ) ∈ d₁.2.flatten → (f₁ a : ℕ) ∈ dY.2.flatten) ∧
    IsWalkMap (listFace d₁) (listFace dZ) (Bc * w) (w * Bc) (ζ ∘ f₁)
      (fun a b => walkImage ζ ρ (π₁ a b)) ∧
    (∀ (a : Fin (d₁.1 + 1)) (l : List (Fin (d₁.1 + 1))),
      (a :: l).IsChain (fun x y => listFace d₁ x x y) → (a :: l).getLast? = some a →
      IsNullPath dZ (walkImage (ζ ∘ f₁) (fun a b => walkImage ζ ρ (π₁ a b)) (a :: l)) →
      IsNullPath d₁ (a :: l)) ∧
    (∀ (a b : Fin (d₁.1 + 1)) (v : List (Fin (dZ.1 + 1))),
      (a : ℕ) ∈ d₁.2.flatten → (b : ℕ) ∈ d₁.2.flatten →
      (ζ (f₁ a) :: v).IsChain (fun x y => listFace dZ x x y) →
      (ζ (f₁ a) :: v).getLast? = some (ζ (f₁ b)) →
      ∃ l, (a :: l).IsChain (fun x y => listFace d₁ x x y) ∧ (a :: l).getLast? = some b ∧
        ∃ n, MovesWithin (listFace dZ) n
          (walkImage (ζ ∘ f₁) (fun a b => walkImage ζ ρ (π₁ a b)) (a :: l)) (ζ (f₁ a) :: v)) ∧
    ∀ z : Fin (dZ.1 + 1), (z : ℕ) ∈ dZ.2.flatten →
      ∃ (a : Fin (d₁.1 + 1)) (v : List (Fin (dZ.1 + 1))), (a : ℕ) ∈ d₁.2.flatten ∧
        (ζ (f₁ a) :: v).IsChain (fun x y => listFace dZ x x y) ∧
        (ζ (f₁ a) :: v).getLast? = some z := by
  have hmark := hy.isMarking hY
  have hH := hmark.isFaceRel_offFaces
  have hflat : ∀ {v : List (Fin (dY.1 + 1))},
      v.IsChain (FlatStep (listFace dY) (IsCrossed V y)) →
      v.IsChain fun a b => offFaces (listFace dY) (IsCrossed V y) a a b :=
    fun h => h.imp fun _ _ e => ⟨e.1, hmark.irrefl _, e.2⟩
  have hmaps : ∀ a : Fin (d₁.1 + 1), (a : ℕ) ∈ d₁.2.flatten → (f₁ a : ℕ) ∈ dY.2.flatten :=
    fun a ha => hU.map_mem_flatten hY hy hp ha
  have hoff : ∀ {a : Fin (dY.1 + 1)}, (a : ℕ) ∈ dY.2.flatten ↔
      offFaces (listFace dY) (IsCrossed V y) a a a := fun {a} =>
    ⟨fun h => ⟨listFace_self_iff.2 h, hmark.irrefl _, hmark.irrefl _⟩,
      fun h => listFace_self_iff.1 h.1⟩
  have e₁ : IsPathEquivalence (listFace d₁) (offFaces (listFace dY) (IsCrossed V y)) f₁ π₁ := by
    refine ⟨fun a ha => hoff.1 (hmaps a (listFace_self_iff.1 ha)), fun a B v hv hn => ?_,
      fun a b B v ha hb hv => ?_, fun z hz => ?_⟩
    · obtain ⟨v, rfl⟩ := exists_eq_cons hv.head
      obtain ⟨c, hc, hk⟩ := hnull a v (hv.edges isFaceRel_listFace) hv.last hn
      obtain rfl : a = c := by simpa using hc
      exact hk
    · obtain ⟨v, rfl⟩ := exists_eq_cons hv.head
      obtain ⟨l, hl, hlast, hn⟩ := hlift a b v (listFace_self_iff.1 ha) (listFace_self_iff.1 hb)
        ((hv.edges hH).imp fun _ _ e => ⟨e.1, e.2.2⟩) hv.last
      exact ⟨_, _, isTrack_of_isChain rfl hlast hl, hn⟩
    · obtain ⟨a, v, ha, hv, hlast⟩ := hto z (hoff.2 hz)
      exact ⟨a, _, _, listFace_self_iff.2 ha, IsTrack.of_edges hH rfl hlast (hflat hv)⟩
  have e₂ : IsPathEquivalence (offFaces (listFace dY) (IsCrossed V y)) (listFace dZ) ζ ρ := by
    refine ⟨fun a ha => listFace_self_iff.2 (hvert a (hoff.2 ha)), fun a B v hv hn => ?_,
      fun a b B v ha hb hv => ?_, fun z hz => ?_⟩
    · obtain ⟨v, rfl⟩ := exists_eq_cons hv.head
      exact hζnull a v (hv.edges hH) hv.last ⟨ζ a, hζ.head?_walkImage a v, hn⟩
    · obtain ⟨v, rfl⟩ := exists_eq_cons hv.head
      obtain ⟨l, hl, hlast, hn⟩ := hζlift a b v (hoff.2 ha) (hoff.2 hb)
        (hv.edges isFaceRel_listFace) hv.last
      exact ⟨_, _, IsTrack.of_edges hH rfl hlast hl, hn⟩
    · obtain ⟨a, v, ha, hv, hlast⟩ := hζto z (listFace_self_iff.1 hz)
      exact ⟨a, _, _, hoff.1 ha, isTrack_of_isChain rfl hlast hv⟩
  have hmap := hU.isWalkMap.comp hζ
  obtain ⟨-, h₁, h₂, h₃⟩ := (isPathEquivalence_iff hmap).1
    (e₁.comp isFaceRel_listFace hH isFaceRel_listFace hU.isWalkMap e₂ hζ)
  exact ⟨hmaps, hmap, h₁, h₂, h₃⟩

end LowDimensionalTopology.Tower
