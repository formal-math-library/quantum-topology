/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Starred

/-!
# Carried complexes

A complex is carried by another when every vertex has a carrier in it and the stratum of a
simplex is that of the union of the carriers of its vertices.  Its orientation is that of the
other when, for every placing of the vertices in their carriers, the signed simplices over a top
simplex cover each general point of it once.

## Main definitions

* `DefectTQFT.StratifiedComplex.IsCarried W K car`: the complex `K` is carried by `W`;
* `DefectTQFT.StratifiedComplex.IsOrientedBy W K car`: with this orientation, and connected over
  each top simplex;
* `DefectTQFT.NetEnds.pullback`: the data of the ends on a carried complex;
* `DefectTQFT.IsCarriedNet`: a carried complex with choices of a given value.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

namespace StratifiedComplex

variable {n : ℕ} {L : Fin (n + 1) → Type u}

/-- The vertices of `K` have carriers in `W` that give the strata of its simplices. -/
structure IsCarried (W K : StratifiedComplex L 0) (car : ℕ → Finset ℕ) : Prop where
  /-- The carriers of the vertices of a simplex span a simplex. -/
  biUnion_mem : ∀ s ∈ K.faces, s.biUnion car ∈ W.faces
  /-- A simplex lies in the stratum of its carrier. -/
  label_eq : ∀ s ∈ K.faces, K.label s = W.label (s.biUnion car)
  /-- A simplex has no more vertices than its carrier. -/
  card_le_biUnion : ∀ s ∈ K.faces, s.card ≤ (s.biUnion car).card

/-- The sign with which `k` vectors cover the point `y` of the simplex `t`, zero if they do
not. -/
def hitSign {k : ℕ} (t : Finset ℕ) (ht : t.card = k) (y : ℕ → ℝ) (p : Fin k → ℕ → ℝ) : ℤ :=
  open Classical in
  if ∃ a : Fin k → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i • p i = y then
    (SignType.sign (frameDet t ht p) : ℤ)
  else 0

/-- The point `y` lies in no span of fewer than `k` of the vectors in `P`. -/
def IsGeneralPoint (y : ℕ → ℝ) (P : Set (ℕ → ℝ)) (k : ℕ) : Prop :=
  ∀ T : Finset (ℕ → ℝ), ↑T ⊆ P → T.card < k → y ∉ Submodule.span ℝ (T : Set (ℕ → ℝ))

/-- Two simplices over `t` share a face of codimension one over `t`. -/
def IsAdjacentOver (K : StratifiedComplex L 0) (car : ℕ → Finset ℕ) (t s s' : Finset ℕ) : Prop :=
  s ∈ K.faces ∧ s' ∈ K.faces ∧ s.biUnion car = t ∧ s'.biUnion car = t ∧ s.card = t.card ∧
    s'.card = t.card ∧ (s ∩ s').card + 1 = t.card ∧ (s ∩ s').biUnion car = t

open Classical in
/-- The orientation of the carried complex `K` is that of `W`. -/
structure IsOrientedBy (W K : StratifiedComplex L 0) (car : ℕ → Finset ℕ) : Prop where
  /-- Over a general point the signed simplices count once. -/
  sum_hitSign : ∀ t, W.IsTop t → ∀ q : ℕ → ℕ → ℝ,
    (∀ x ∈ K.vertices, ∑ v ∈ car x, q x v = 1 ∧ ∀ v ∉ car x, q x v = 0) →
    ∀ y : ℕ → ℝ, (∀ v, y v ≠ 0 ↔ v ∈ t) → (∀ v, 0 ≤ y v) → ∑ v ∈ t, y v = 1 →
      IsGeneralPoint y (q '' K.vertices) t.card →
      ∑ s ∈ K.finite_faces.toFinset.filter fun s => s.biUnion car = t,
        (if hs : s.card = t.card then
          (K.orient s : ℤ) * hitSign t rfl y fun i => q (s.orderEmbOfFin hs i)
        else 0) = (W.orient t : ℤ)
  /-- The simplices over a top simplex are connected through faces of codimension one. -/
  connected : ∀ t, W.IsTop t → ∀ s ∈ K.faces, ∀ s' ∈ K.faces, s.biUnion car = t →
    s.card = t.card → s'.biUnion car = t → s'.card = t.card →
      Relation.ReflTransGen (K.IsAdjacentOver car t) s s'

end StratifiedComplex

variable {k : Type u} [Field k]

/-- The data of the ends on a carried complex: the element of an end edge stands on the segment
that `g` chooses. -/
def NetEnds.pullback (E : NetEnds k) (K : StratifiedComplex (trivialRTLabel k) 0)
    (car : ℕ → Finset ℕ) (g : Finset ℕ → Finset ℕ) : NetEnds k where
  faces := (faceFinset K).filter fun s => s.biUnion car ∈ E.faces
  letter σ s := if g (s.biUnion car) = s then E.letter σ (s.biUnion car) else 1
  point x := E.point ((car x).sum id)
  number x s := E.number ((car x).sum id) (s.biUnion car)

/-- The segments that `g` chooses in `K` for the edges at the ends of the carrier. -/
def IsSegmentChoice (E : NetEnds k) (K : StratifiedComplex (trivialRTLabel k) 0)
    (car : ℕ → Finset ℕ) (g : Finset ℕ → Finset ℕ) : Prop :=
  ∀ ε ∈ E.faces, ε.card = 2 → g ε ∈ K.faces ∧ (g ε).card = 2 ∧ (g ε).biUnion car = ε

/-- The complex `K` is carried by `W` with the ends of `E`, and some choices on it fit together
and have the value `v`, for all anchors and all segments of the ends. -/
structure IsCarriedNet (W : StratifiedComplex (trivialRTLabel k) 0) (E : NetEnds k)
    (car : ℕ → Finset ℕ) (v : k) (K : StratifiedComplex (trivialRTLabel k) 0) : Prop where
  /-- The complex is carried. -/
  isCarried : W.IsCarried K car
  /-- It is oriented by `W`. -/
  isOrientedBy : W.IsOrientedBy K car
  /-- It is a manifold with these ends. -/
  hasFacets : K.HasFacets (E.pullback K car id).faces
  /-- Every edge at the ends has a segment. -/
  exists_segments : ∃ g, IsSegmentChoice E K car g
  /-- Fitting choices with the value. -/
  exists_value : ∃ c : GraphChoices K, c.IsFitting (E.pullback K car id) ∧
    ∀ a : SurfaceVertex K → SurfaceCell K,
      (∀ z, z.1.1 ∈ (a z).cell ∧ (a z).label = z.1.2) →
      ∀ g, IsSegmentChoice E K car g →
        GraphChoices.netValue (c.1, c.2.1, a, c.2.2.2) (E.pullback K car g) = v

end DefectTQFT
