/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Expansion

/-!
# The state sum on a complex with subdivided ends

When the edges of the ends of a decorated complex are subdivided, an index of a colouring turns
into one element of the algebra on each segment.  The value of such a complex is a contraction
over one index on each flag of a surface, each vertex inside a line and each pair of a point and
a point of its sphere, of one factor for each simplex.

## Main definitions

* `DefectTQFT.NetEnds k`: the data that the ends give to the simplices in them;
* `DefectTQFT.GraphChoices.IsFitting`: choices that fit together and with the ends;
* `DefectTQFT.GraphChoices.netValue`: the value.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k]

variable (k) in
/-- What the ends give to the simplices in them: an element of the algebra on a segment, an index
at a point, and the number of a segment at a point. -/
structure NetEnds where
  /-- The simplices in the ends. -/
  faces : Finset (Finset ℕ)
  /-- The element on a segment. -/
  letter : ∀ σ : SurfaceLabel k, Finset ℕ → σ.carrier
  /-- The index at a point. -/
  point : ℕ → ℕ
  /-- The number of a segment at a point. -/
  number : ℕ → Finset ℕ → ℕ

/-- The weight of a simplex in the symmetric Euler characteristic: one at the ends, two
elsewhere. -/
def NetEnds.weight (E : NetEnds k) (s : Finset ℕ) : ℤ :=
  if s ∈ E.faces then 1 else 2

variable (K : StratifiedComplex (trivialRTLabel k) 0)

/-- The simplices as a finite set. -/
def faceFinset : Finset (Finset ℕ) :=
  K.finite_faces.toFinset

variable {K} in
theorem mem_faceFinset {s : Finset ℕ} : s ∈ faceFinset K ↔ s ∈ K.faces :=
  K.finite_faces.mem_toFinset

/-- A value read from the label of a simplex of a surface, one at other simplices. -/
def surfaceAt (s : Finset ℕ) (f : SurfaceLabel k → k) : k :=
  match K.label s with
  | some ⟨2, σ⟩ => f σ
  | _ => 1

open Classical in
/-- The triangles of surfaces with the edge `e`. -/
def edgeTriangles (e : Finset ℕ) : Finset (Finset ℕ) :=
  (faceFinset K).filter fun s => e ⊆ s ∧ s.card = 3 ∧ ∃ σ, K.label s = some ⟨2, σ⟩

/-- The factor of an edge inside a surface, or at an end: the copairing between its triangles and
the element of the ends. -/
def edgeAt (E : NetEnds k) (α : Slot → ℕ) (e : Finset ℕ) : k :=
  if e.card = 2 then surfaceAt K e fun σ =>
    (∏ q ∈ (edgeTriangles K e ×ˢ edgeTriangles K e).filter
        fun q => (q.1 \ e).sum id < (q.2 \ e).sum id,
      σ.coord (α (.inl (q.2, e)))
        (GraphChoices.eulerPow σ (-E.weight e) * σ.copairingVec (α (.inl (q.1, e))))) *
    if e ∈ E.faces then ∏ s ∈ edgeTriangles K e,
      σ.coord (α (.inl (s, e))) (GraphChoices.eulerPow σ (-1) * E.letter σ e)
    else 1
  else 1

/-- The factor of a simplex of a region. -/
def regionAt (E : NetEnds k) (s : Finset ℕ) : k :=
  match K.label s with
  | some ⟨3, φ⟩ => (((φ.down : kˣ) ^ ((-1) ^ s.card * E.weight s) : kˣ) : k)
  | _ => 1

namespace GraphChoices

variable {K} (c : GraphChoices K) (E : NetEnds k) (α : Slot → ℕ)

open Classical in
/-- The exponent of `ψ` at a triangle: that of the triangle and of the vertices anchored at it. -/
def netExponent (s : Finset ℕ) : ℤ :=
  2 + ∑ᶠ z : SurfaceVertex K, if (c.anchor z).cell = s then E.weight {z.1.1} else 0

/-- The factor of a triangle of a surface. -/
def triangleAt (s : Finset ℕ) : k :=
  if h : s.card = 3 then surfaceAt K s fun σ =>
    let u (i : Fin 3) : σ.carrier := σ.vec (α (.inl (s, s.erase (s.orderEmbOfFin h i))))
    σ.frobenius.counit (eulerPow σ (c.netExponent E s) *
      if K.orient s = 1 then u 0 * u 1 * u 2 else u 0 * u 2 * u 1)
  else 1

/-- The factor of a simplex that is not an edge of a line. -/
def faceAt (s : Finset ℕ) : k :=
  c.triangleAt E α s * edgeAt K E α s * regionAt K E s

open Classical in
/-- The point of the sphere that the edge `e` of a line meets at its vertex `v`, empty if `v` is
not a point. -/
def siteKey (e : LineCell K) (v : ℕ) : Finset ℕ :=
  if h : ∃ q : Σ z : PointVertex K, LineCell z.1.2.sphere,
      q.1.1.1 = v ∧ (c.pointIso q.1).MapsTo (e.cell.erase v) q.2.cell
    then h.choose.2.cell else ∅

/-- The index at the vertex `v` of the edge `e` of a line. -/
def siteIndexAt (e : LineCell K) (v : ℕ) : ℕ :=
  if {v} ∈ E.faces then E.point v else α (.inr (c.siteKey e v, v))

open Classical in
/-- The automorphism of a rotation, zero unless it keeps the list. -/
def rotationMap (x : LineMultimodule k) (r : ℕ) : Module.End k x.carrier :=
  if h : x.IsSymmetry r then (x.rotation r h).toLinearMap else 0

/-- The map of an edge of a line between the numberings at its tail and at its head. -/
def edgeMap (e : LineCell K) : Module.End k e.label.carrier :=
  rotationMap e.label (c.turn e (head e)) *
    (List.ofFn fun i => e.label.act i ((e.label.sheet i).surface.copairingVec
      (α (.inl (((c.marking e).number.symm i).1.cell, e.cell))))).prod *
    rotationMap e.label ((e.label.size - 1) * c.turn e (tail e))

/-- The factor of an edge of a line. -/
def lineAt (e : LineCell K) : k :=
  e.label.coord (c.siteIndexAt E α e (head e))
    (c.edgeMap α e (e.label.vec (c.siteIndexAt E α e (tail e))))

open Classical in
/-- The factor of a point: the entry of the element of its label. -/
def pointAt (z : PointVertex K) : k :=
  if h : ∀ p : LineCell z.1.2.sphere, α (.inr (p.cell, z.1.1)) < p.label.rank then
    z.1.2.element (K.orient {z.1.1}) fun p => ⟨α (.inr (p.cell, z.1.1)), h p⟩
  else 0

/-- The summand of the value. -/
def netSummand : k :=
  (∏ s ∈ faceFinset K, c.faceAt E α s) * (∏ᶠ e : LineCell K, c.lineAt E α e) *
    ∏ᶠ z : PointVertex K, pointAt α z

end GraphChoices

/-- The number of indices at a place of the value. -/
def netRank : Slot → ℕ
  | .inl (s, _) => slotRank K (.inl (s, s))
  | .inr (p, v) =>
    match K.label {v} with
    | some ⟨1, x⟩ => LineMultimodule.rank x
    | some ⟨0, x⟩ =>
      match (PointLabel.sphere x).label p with
      | some ⟨1, y⟩ => LineMultimodule.rank y
      | _ => 0
    | _ => 0

open Classical in
/-- The places of the indices of the value. -/
def netSlots (E : NetEnds k) : Finset Slot :=
  ((faceFinset K ×ˢ faceFinset K).filter fun q =>
      q.2.card = 2 ∧ q.1 ∈ edgeTriangles K q.2).image .inl ∪
    ((K.vertexFinset.filter fun v => (∃ x, K.label {v} = some ⟨1, x⟩) ∧ {v} ∉ E.faces).image
        fun v => .inr (∅, v)) ∪
      K.vertexFinset.biUnion fun v =>
        match K.label {v} with
        | some ⟨0, x⟩ =>
          ((PointLabel.sphere x).finite_faces.toFinset.filter fun p =>
            ∃ y, (PointLabel.sphere x).label p = some ⟨1, y⟩ ∧ p.card + 1 = 2).image
              fun p => .inr (p, v)
        | _ => ∅

namespace GraphChoices

variable {K} (c : GraphChoices K) (E : NetEnds k)

/-- The value of a decorated complex with subdivided ends. -/
def netValue : k :=
  indexSum (netSlots K E) (netRank K) (c.netSummand E) fun _ => 0

/-- Choices that fit together and with the ends. -/
structure IsFitting : Prop where
  /-- The rotations keep the lists of the sheets. -/
  isSymmetry : ∀ e : LineCell K, ∀ v ∈ e.cell, e.label.IsSymmetry (c.turn e v)
  /-- A triangle at a vertex inside a surface lies at it. -/
  anchor_mem : ∀ z : SurfaceVertex K, z.1.1 ∈ (c.anchor z).cell ∧ (c.anchor z).label = z.1.2
  /-- The edges at a vertex inside a line lead to one numbering. -/
  turn_line : ∀ (v : ℕ) (x : LineMultimodule k), K.label {v} = some ⟨1, x⟩ → {v} ∉ E.faces →
    ∀ (e e' : LineCell K) (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
      (t' : {t : SurfaceCell K // e'.cell ⊆ t.cell}),
      v ∈ e.cell → v ∈ e'.cell → SurfaceJoined K {v} t.1 t'.1 →
      (((finRotate _ ^ c.turn e v) ((c.marking e).number t)) : ℕ) =
        ((finRotate _ ^ c.turn e' v) ((c.marking e').number t'))
  /-- An edge at an end leads to the numbers of the segments there. -/
  turn_end : ∀ (e : LineCell K) (v : ℕ) (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
    (t₁ : SurfaceCell K) (s : Finset ℕ), v ∈ e.cell → {v} ∈ E.faces →
      SurfaceJoined K {v} t.1 t₁ → s ∈ E.faces → s.card = 2 → v ∈ s → s ⊆ t₁.cell →
      (((finRotate _ ^ c.turn e v) ((c.marking e).number t)) : ℕ) = E.number v s
  /-- An edge at a point leads to the numbering of its sphere. -/
  turn_point : ∀ (z : PointVertex K) (e : LineCell K) (p : LineCell z.1.2.sphere)
    (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
    (t₀ : {t : SurfaceCell z.1.2.sphere // p.cell ⊆ t.cell}) (u : ℕ),
      e.cell = {z.1.1, u} → (c.pointIso z).MapsTo {u} p.cell →
      (c.pointIso z).GermMapsTo u (t.1.cell.erase z.1.1) t₀.1.cell →
      (((finRotate _ ^ c.turn e z.1.1) ((c.marking e).number t)) : ℕ) =
        (z.1.2.marking p).number t₀

end GraphChoices

end DefectTQFT
