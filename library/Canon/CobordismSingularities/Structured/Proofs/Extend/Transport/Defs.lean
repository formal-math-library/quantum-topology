import Canon.CobordismSingularities.Structured.Proofs.Extend.BandVectors
import Canon.CobordismSingularities.Structured.Proofs.Extend.Straight
import Canon.CobordismSingularities.Structured.Proofs.Extend.StratumImage

/-!
# Moving the strata in the band of a wall

For a bordism over the structured shape of a framed one with straight walls below the codimension
`i + 1`, maps of the vectors of the strata that move only the coordinates of the link of this
codimension carry the strata and the identifications of the walls of this and of the deeper
codimensions along; the values stay.

## Main definitions

* `CobordismSingularities.Extend.IsTransport X i w w₀ p f`: the maps that may be used.
* `CobordismSingularities.Extend.transportStrata X i p f`: the moved strata.
* `CobordismSingularities.Extend.transportWalls X i p f`: the moved identifications.
-/

open HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} (X : SingularityShape n k) {K : Fin n → ℕ} (i : Fin k)

/-- The maps `f` move only the coordinates of the link of codimension `i + 1` within those of the
strata, are constant in the band of width `w₀`, commute with the deeper radial coordinates less
than `w`, are products at the corners, and on the doubles are given by a map of positions that is
smooth, injective, immersive and symmetric. -/
structure IsTransport (w w₀ : ℝ) (p : X.toStructured.Tuple m K l)
    (f : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → FamilyVector n l) : Prop where
  pos : 0 < w₀
  lt : w₀ < w
  keep : ∀ (j : Fin ((i : ℕ) + 1)) (β : Fin m),
    ∀ z ∈ p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β,
    ((f j β z.1).1.2 = z.1.1.2 ∧ (f j β z.1).2.2 = z.1.2.2) ∧
      (∀ c ∉ range (linkCoord k i), (f j β z.1).1.1 c = z.1.1.1 c ∧
        (f j β z.1).2.1 c = z.1.2.1 c) ∧
      ∀ c ∉ stratumCoords k (j : ℕ), (f j β z.1).1.1 c = 0 ∧ (f j β z.1).2.1 c = 0
  const : ∀ j β, ∀ q ∈ wallSource p i j β, ∀ a b : ℝ, 0 ≤ a → a < w₀ →
    f j β (bandVector p i j β q a b) =
      setCoord (radialCoord k i) a b (f j β (wallImage p i j β q))
  slide : ∀ i' : Fin k, i < i' → ∀ (j : Fin ((i : ℕ) + 1)) (β : Fin m),
    ∀ z ∈ p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β,
      z.1.1.1 (radialCoord k i') < w → ∀ a b : ℝ, 0 ≤ a → a < w →
        f j β (setCoord (radialCoord k i') a b z.1) =
          setCoord (radialCoord k i') a b (f j β z.1)
  band : ∀ (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) (β : Fin m),
    ∀ zS ∈ p.strata (i'.castLE i.isLt.le).succ β, ∀ e : PointVector,
      (zS.1, e) ∈ wallSource p (i'.castLE i.isLt.le) j β → ∀ a b : ℝ, 0 ≤ a → a < w₀ →
        f (j.castLE (Nat.succ_le_succ i'.isLt.le)) β
            (setCoord (radialCoord k i') a b (productVector k i' zS.1 e)) =
          setCoord (radialCoord k i') a b (productVector k i' (f i'.succ β zS.1) e)
  radial_pos : ∀ (i' : Fin (i : ℕ)) (j : Fin ((i : ℕ) + 1)) (β : Fin m), (j : ℕ) ≤ i' →
    ∀ z ∈ p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β,
      w₀ ≤ z.1.1.1 (radialCoord k i') → 0 < (f j β z.1).1.1 (radialCoord k i')
  move : ∀ j : Fin ((i : ℕ) + 1), ∃ (r R : ℕ)
    (σ : Fin m → PBordSimplex r (n - (j : ℕ)) n K l) (O : Set (Ambient r n l))
    (F : Ambient r n l → Fin R → ℝ),
    Pairwise (Function.onFun Disjoint fun β => (σ β).M) ∧
    (∀ β, (σ β).I = p.intervals ∧ IsBundleGraph (σ β) (k - (j : ℕ))
      (p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)) ∧
    IsOpen O ∧ (∀ β, ∀ x ∈ (σ β).M, x.toAmbient ∈ O) ∧ ContDiffOn ℝ (⊤ : ℕ∞) F O ∧
    Set.InjOn (movePoint F) (⋃ β, (σ β).M) ∧
    (∀ β, ∀ x ∈ (σ β).M, Set.InjOn (moveVec F x) (verticalSpace (σ β).M x)) ∧
    (∀ β, Bornology.IsBounded (Prod.fst '' (movePoint F '' (σ β).M))) ∧
    (∀ β, IsWallSymmetric (movePoint F '' (σ β).M) (k - (j : ℕ))) ∧
    (∀ β, ∀ x ∈ (σ β).M, (∀ c : Fin R, (c : ℕ) < k - (j : ℕ) → 0 ≤ F x.toAmbient c) ↔
      ∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → 0 ≤ x.1 c) ∧
    ∀ β, ∀ z ∈ p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β,
      f j β z.1 = (moveGraph F z).1

variable (p : X.toStructured.Tuple m K l)
  (f : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → FamilyVector n l)

/-- The strata moved by the maps, with their values. -/
def transportStrata (j : Fin (k + 1)) (β : Fin m) : Set (X.toStructured.Graph j l) :=
  if h : (j : ℕ) ≤ i then (fun z => (f ⟨j, Nat.lt_succ_of_le h⟩ β z.1, z.2)) '' p.strata j β
  else p.strata j β

/-- The identifications of the walls moved along: products below the codimension `i + 1`. -/
def transportWalls (i' : Fin k) (j : Fin ((i' : ℕ) + 1)) (β : Fin m) : Set (WallGraph n l) :=
  if i' < i then X.productWalls (transportStrata X i p f) i' j β
  else if h : (j : ℕ) ≤ i then
    (fun w => (w.1,
      ((f ⟨j, Nat.lt_succ_of_le h⟩ β ((w.2.1, w.1.1.1.2), (w.2.2, w.1.1.2.2))).1.1,
        (f ⟨j, Nat.lt_succ_of_le h⟩ β ((w.2.1, w.1.1.1.2), (w.2.2, w.1.1.2.2))).2.1))) ''
      p.walls i' j β
  else p.walls i' j β

end CobordismSingularities.Extend
