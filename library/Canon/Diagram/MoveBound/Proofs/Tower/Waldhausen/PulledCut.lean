/-
The preimage of the surface of a target in a piece, and its straightened map.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Matched
import Canon.Lemmas.LowDimensionalTopology.Tower.ImageSquares
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitMap
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers

/-!
# Pulled cuts

A matched piece is cut along a preimage of the surface of its target.  The list of the cut maps by
flat walks to the target, twins go across crossed edges, and with twins identified this is an
equivalence of edge path groupoids.  A straightened map carries the surface homeomorphically onto
that of the target and is joined to the walks by short slide walks.

## Main definitions

* `LowDimensionalTopology.Tower.IsTwin`, `LowDimensionalTopology.Tower.twinFace`: the identifications of a cut.
* `LowDimensionalTopology.Tower.IsPulledCut`: the cut of a piece over the cut of its target.
* `LowDimensionalTopology.Tower.IsStraightenedCut`: the map of the surface.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Two labels of a cut list over one point. -/
def IsTwin {N M : ℕ} (q : (Fin M → ℝ) →ₗ[ℝ] Fin N → ℝ) (a b : Fin M) : Prop :=
  q (Pi.single a 1) = q (Pi.single b 1)

/-- The faces of a cut list with twins identified. -/
def twinFace {N : ℕ} (d : ℕ × List (List ℕ)) (q : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Fin N → ℝ)
    (a b c : Fin (d.1 + 1)) : Prop :=
  ∃ a' b' c', IsTwin q a a' ∧ IsTwin q b b' ∧ IsTwin q c c' ∧ listFace d a' b' c'

/-- The preimage of the surface of a target: numbers `x` of a two-sided incompressible surface
that meets the frontier in every component and there is the preimage, and on the list of its cut
a map by flat walks that takes twins across crossed edges and, with twins identified, is an
equivalence of edge path groupoids. -/
structure IsPulledCut (w : ℕ) (dY : ℕ × List (List ℕ))
    (V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1))
    (y : Fin (tetraList dY).length × Fin 10 → ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (d : ℕ × List (List ℕ)) (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : Fin (d.1 + 1) → Fin (dY.1 + 1))
    (Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
    (x : Fin (tetraList d).length × Fin 10 → ℕ) (d₁ : ℕ × List (List ℕ))
    (L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ)
    (f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1))
    (π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))) : Prop where
  label : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = Vd t b
  numbers : IsLabelledNumbers Vd x
  weight_le : ∀ t, ∑ k : Fin 10, x (t, k) ≤ w
  frontier_gaps : ∀ t i j,
    P ((1 / 2 : ℝ) • Pi.single (Vd t i) 1 + (1 / 2 : ℝ) • Pi.single (Vd t j) 1) ∈ frontier X →
      edgeGaps x t i j ≤ 2 ∧
        (edgeGaps x t i j = 2 ↔ IsCrossed V y (f (Vd t i)) (f (Vd t j)))
  meets_frontier : ∀ z ∈ placedBand Vd x {0},
    (connectedComponentIn (placedBand Vd x {0}) z ∩ P ⁻¹' frontier X).Nonempty
  discsRetreat : DiscsRetreat (tetrahedraSpace d) (placedBand Vd x {0})
  /-- The surface has sides. -/
  two_sided : ∃ ν, NormalSurfaces.Haken.Hierarchy.IsEdgeSideChoice Vd x ν
  isList : IsTetrahedronList d₁
  card_tetraList_le : (tetraList d₁).length ≤ w
  card_label_le : d₁.1 ≤ w
  injOn_place : InjOn L (tetrahedraSpace d₁)
  image_place : L '' tetrahedraSpace d₁ = cutComplement Vd x
  mapsTo_collapse : MapsTo q (tetrahedraSpace d₁) (tetrahedraSpace d)
  surjOn_collapse : SurjOn q (tetrahedraSpace d₁) (tetrahedraSpace d)
  injOn_collapse : InjOn q (tetrahedraSpace d₁ \ q ⁻¹' placedBand Vd x {0})
  two_collapse : ∀ z ∈ placedBand Vd x {0}, (tetrahedraSpace d₁ ∩ q ⁻¹' {z}).ncard = 2
  supp_collapse : ∀ u ∈ tetrahedraSpace d₁, ∀ i, q u i = 0 ↔ L u i = 0
  band_collapse : ∀ u ∈ tetrahedraSpace d₁, (q u ∈ placedBand Vd x {0} ↔
    L u ∈ placedBand Vd x {r | |r| ≤ 1 / 4}) ∧
      (q u ∈ placedBand Vd x {0} ↔ ∀ v, u v ≠ 0 → q (Pi.single v 1) ∈ placedBand Vd x {0})
  isWalkMap : IsWalkMap (listFace d₁) (offFaces (listFace dY) (IsCrossed V y)) w w f₁ π₁
  twin : ∀ a b : Fin (d₁.1 + 1), (a : ℕ) ∈ d₁.2.flatten → (b : ℕ) ∈ d₁.2.flatten → a ≠ b →
    IsTwin q a b → IsCrossed V y (f₁ a) (f₁ b) ∧ π₁ a b = [f₁ a, f₁ b]
  /-- The twins of the band vertices of a face are vertices of one face. -/
  twin_face : ∀ m ∈ d₁.2, ∃ m' ∈ d₁.2, ∀ b : Fin (d₁.1 + 1), (b : ℕ) ∈ m →
    q (Pi.single b 1) ∈ placedBand Vd x {0} →
      ∃ b' : Fin (d₁.1 + 1), (b' : ℕ) ∈ m' ∧ b' ≠ b ∧ IsTwin q b b'
  slide : ∀ a a' b b' : Fin (d₁.1 + 1), a ≠ a' → IsTwin q a a' → IsTwin q b b' → b ≠ b' →
    listFace d₁ a a b → listFace d₁ a' a' b' →
    ∃ k ≤ w, ∃ l r, SlideWalk (listFace dY) (IsCrossed V y) (f₁ a, f₁ a') (f₁ b, f₁ b') k l r ∧
      MovesWithin (offFaces (listFace dY) (IsCrossed V y)) w (π₁ a b) l ∧
      MovesWithin (offFaces (listFace dY) (IsCrossed V y)) w (π₁ a' b') r
  approximates : ∀ a : Fin (d₁.1 + 1), (a : ℕ) ∈ d₁.2.flatten →
    P (L (Pi.single a 1)) ∈ frontier X → ∃ i, L (Pi.single a 1) i ≠ 0 ∧ f₁ a = f i
  walk_frontier : ∀ u ∈ tetrahedraSpace d₁, P (L u) ∈ frontier X → ∀ a b, u a ≠ 0 → u b ≠ 0 →
    a ≠ b → π₁ a b = [f₁ a, f₁ b]
  null_of_image : ∀ (a : Fin (d₁.1 + 1)) (l : List (Fin (d₁.1 + 1))),
    (a :: l).IsChain (fun u v => listFace d₁ u u v ∨ IsTwin q u v ∧ (v : ℕ) ∈ d₁.2.flatten) →
    (a :: l).getLast? = some a → IsNullPath dY (walkImage f₁ π₁ (a :: l)) →
    ∃ n, MovesWithin (twinFace d₁ q) n (a :: l) [a]
  exists_preimage : ∀ (a b : Fin (d₁.1 + 1)) (v : List (Fin (dY.1 + 1))),
    (a : ℕ) ∈ d₁.2.flatten → (b : ℕ) ∈ d₁.2.flatten →
    (f₁ a :: v).IsChain (fun u z => listFace dY u u z) → (f₁ a :: v).getLast? = some (f₁ b) →
    ∃ l, (a :: l).IsChain (fun u z => listFace d₁ u u z ∨
        IsTwin q u z ∧ (z : ℕ) ∈ d₁.2.flatten) ∧
      (a :: l).getLast? = some b ∧
      ∃ n, MovesWithin (listFace dY) n (walkImage f₁ π₁ (a :: l)) (f₁ a :: v)
  exists_path_to : ∀ z : Fin (dY.1 + 1), (z : ℕ) ∈ dY.2.flatten →
    ∃ (a : Fin (d₁.1 + 1)) (v : List (Fin (dY.1 + 1))), (a : ℕ) ∈ d₁.2.flatten ∧
      (f₁ a :: v).IsChain (fun u t => listFace dY u u t) ∧ (f₁ a :: v).getLast? = some z

/-- The straightened surface map and its tie to the walks on the band ends. -/
structure IsStraightenedCut (w : ℕ) (dY : ℕ × List (List ℕ))
    (V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1))
    (y : Fin (tetraList dY).length × Fin 10 → ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ) (d : ℕ × List (List ℕ))
    (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (U : Set (Fin (d.1 + 1) → ℝ)) (d₁ : ℕ × List (List ℕ))
    (q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ)
    (f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1))
    (π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1)))
    (G : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ) : Prop where
  continuousOn : ContinuousOn G (frontier X ∪ P '' U)
  pieces : HasPiecesOn w G (frontier X ∪ P '' U)
  eqOn : EqOn G g (frontier X)
  bijOn : BijOn G (frontier X ∪ P '' U) (edgeSet (tetrahedraSpace dY) ∪ placedBand V y {0})
  mem_edgeSet_iff : ∀ z ∈ frontier X ∪ P '' U,
    G z ∈ edgeSet (tetrahedraSpace dY) ↔ z ∈ frontier X
  /-- On a triangulation of the surface every vertex has a crossed edge of the carrier of its
  image and a short slide walk to it from a twin pair over its carrier, with equal classes on
  every triangle and trivial ones on the frontier. -/
  certificate : ∃ (T : Finset (Finset (Fin (d.1 + 1) → ℝ)))
      (κ : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) × Fin (dY.1 + 1))
      (a a' : (Fin (d.1 + 1) → ℝ) → Fin (d₁.1 + 1))
      (l r : (Fin (d.1 + 1) → ℝ) → List (Fin (dY.1 + 1))),
    T.card ≤ w ∧ (⋃ t ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) = U ∧
    (∀ t ∈ T, t.card ≤ 3 ∧ AffineIndependent ℝ ((↑) : t → Fin (d.1 + 1) → ℝ) ∧
      ∃ m ∈ d₁.2, ∀ z ∈ t, ∃ c : Fin (d₁.1 + 1) → ℝ, c ∈ stdSimplex ℝ (Fin (d₁.1 + 1)) ∧
        (∀ b : Fin (d₁.1 + 1), (b : ℕ) ∉ m → c b = 0) ∧ q c = z ∧ c (a z) ≠ 0) ∧
    (∀ t ∈ T, ∀ t' ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)) ∩ convexHull ℝ (t' : Set _) ⊆
      convexHull ℝ ((t : Set (Fin (d.1 + 1) → ℝ)) ∩ t')) ∧
    (∀ t ∈ T, ∃ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] (Fin (dY.1 + 1) → ℝ),
      EqOn G A (P '' convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ)))) ∧
    (∀ t ∈ T, ∃ e : Fin (tetraList dY).length, ∀ z ∈ t, ∀ i, G (P z) i ≠ 0 → i ∈ range (V e)) ∧
    (∀ t ∈ T, ∀ z ∈ t, G (P z) (κ z).1 ≠ 0 ∧ G (P z) (κ z).2 ≠ 0 ∧ a z ≠ a' z ∧
      IsTwin q (a z) (a' z) ∧ (a' z : ℕ) ∈ d₁.2.flatten ∧
      ∃ k ≤ w, SlideWalk (listFace dY) (IsCrossed V y) (f₁ (a z), f₁ (a' z)) (κ z) k (l z) (r z)) ∧
    (∀ t ∈ T, ∀ z ∈ t, ∀ z' ∈ t, ∃ n, MovesWithin (listFace dY) n
      ((l z).reverse ++ (π₁ (a z) (a z')).tail ++ (l z').tail) [(κ z).1, (κ z').1]) ∧
    ∀ t ∈ T, ∀ z ∈ t, P z ∈ frontier X →
      ∃ n, MovesWithin (listFace dY) n (l z) [f₁ (a z), (κ z).1]
  /-- Slide walks between the images of twin pairs lift. -/
  slide_lift : ∀ (a a' b b' : Fin (d₁.1 + 1)) (k : ℕ) (l r : List (Fin (dY.1 + 1))),
    a ≠ a' → b ≠ b' → IsTwin q a a' → IsTwin q b b' →
    (a : ℕ) ∈ d₁.2.flatten → (a' : ℕ) ∈ d₁.2.flatten → (b : ℕ) ∈ d₁.2.flatten →
    (b' : ℕ) ∈ d₁.2.flatten →
    SlideWalk (listFace dY) (IsCrossed V y) (f₁ a, f₁ a') (f₁ b, f₁ b') k l r →
    ∃ m, (a :: m).IsChain (fun u v => listFace d₁ u u v) ∧ (a :: m).getLast? = some b ∧
      ∃ n, MovesWithin (listFace dY) n (walkImage f₁ π₁ (a :: m)) l
  /-- Every crossed edge is reached from the image of a twin pair. -/
  exists_twin : ∀ i i', IsCrossed V y i i' → ∃ (a a' : Fin (d₁.1 + 1)) (k : ℕ)
    (l r : List (Fin (dY.1 + 1))), a ≠ a' ∧ IsTwin q a a' ∧ (a : ℕ) ∈ d₁.2.flatten ∧
      (a' : ℕ) ∈ d₁.2.flatten ∧
      SlideWalk (listFace dY) (IsCrossed V y) (f₁ a, f₁ a') (i, i') k l r

/-- A pulled cut of given numbers is one of larger numbers. -/
theorem IsPulledCut.mono {w w' : ℕ} {dY d : ℕ × List (List ℕ)} {V y X P f Vd x d₁ L q f₁ π₁}
    (h : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁) (hw : w ≤ w') :
    IsPulledCut w' dY V y X d P f Vd x d₁ L q f₁ π₁ :=
  { h with
    weight_le := fun t => (h.weight_le t).trans hw
    card_tetraList_le := h.card_tetraList_le.trans hw
    card_label_le := h.card_label_le.trans hw
    isWalkMap := h.isWalkMap.mono hw hw
    slide := fun a a' b b' h₁ h₂ h₃ h₄ h₅ h₆ =>
      have ⟨k, hk, l, r, hs, hl, hr⟩ := h.slide a a' b b' h₁ h₂ h₃ h₄ h₅ h₆
      ⟨k, hk.trans hw, l, r, hs, hl.mono hw, hr.mono hw⟩ }

end LowDimensionalTopology.Tower
