import Canon.DefectTQFT.TrivialRT.Data

/-!
# The state sum of the trivial Reshetikhin–Turaev defect theory

The value of a decorated complex with two ends as a matrix between the colourings of the ends.
Each triangle of a surface carries the counit of a product, each edge inside a surface the
copairing, each edge of a line the actions of its sheets, each point the element of its label;
Euler defects enter through the symmetric Euler characteristics, written as sums over simplices.

## Main definitions

* `DefectTQFT.ObjectColouring M`, `DefectTQFT.ObjectMarking M`: the data on an end.
* `DefectTQFT.GraphChoices`: the choices on a complex from which the matrix is computed.
* `DefectTQFT.Decoration`: such choices that fit together and with marked ends.
* `DefectTQFT.GraphChoices.stateSum`: the matrix.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k]

/-- A colouring of a decorated surface: at every edge in an arc where a sheet meets it a basis
index of the algebra of the sheet, at every point where a line meets it one of the space of the
line. -/
abbrev ObjectColouring (M : StratifiedComplex (trivialRTLabel k) 1) :=
  (∀ s : SurfaceCell M, Fin s.label.rank) × ∀ p : LineCell M, Fin p.label.rank

/-- A marking of a surface: a numbering of the sheets at every point. -/
abbrev ObjectMarking (M : StratifiedComplex (trivialRTLabel k) 1) :=
  ∀ p : LineCell M, Marking p

/-- The sphere that a point with label `x` and sign `ε` has as its link, the point being outside
of the sphere. -/
def PointLabel.linkModel (x : PointLabel k) (ε : ℤˣ) :
    StratifiedComplex (trivialRTLabel k) 1 :=
  if ε = 1 then (x.sphere.mapLabel higherLabel).reverse else x.sphere.mapLabel higherLabel

variable (K : StratifiedComplex (trivialRTLabel k) 0)
  {M N : StratifiedComplex (trivialRTLabel k) 1} (fi fo : ℕ → ℕ)
  (μ : ObjectMarking M) (ν : ObjectMarking N)

/-- A vertex inside a surface. -/
abbrev SurfaceVertex := {p : ℕ × SurfaceLabel k // K.label {p.1} = some ⟨2, p.2⟩}

/-- A point. -/
abbrev PointVertex := {p : ℕ × PointLabel k // K.label {p.1} = some ⟨0, p.2⟩}

/-- The choices from which the state sum of a complex is computed: numberings of the sheets at
the edges of lines, at every end of such an edge a rotation, for a vertex inside a surface a
triangle at it, and at a point an identification of its link with the sphere of its label. -/
def GraphChoices : Type (u + 1) :=
  (∀ e : LineCell K, Marking e) × (LineCell K → ℕ → ℕ) × (SurfaceVertex K → SurfaceCell K) ×
    ∀ z : PointVertex K, (K.link z.1.1).Iso (z.1.2.linkModel (K.orient {z.1.1}))

/-- Choices that fit together: the rotation at an end of an edge of a line leads to the numbering
there, the one of the end of the complex, of the point, or a common one of the two edges at a
vertex inside a line, and the triangle of a vertex inside a surface lies at it. -/
def Decoration : Type (u + 1) :=
  {c : GraphChoices K //
    (∀ (e : LineCell K), ∀ v ∈ e.cell, e.label.IsSymmetry (c.2.1 e v)) ∧
    (∀ z : SurfaceVertex K, z.1.1 ∈ (c.2.2.1 z).cell ∧ (c.2.2.1 z).label = z.1.2) ∧
    (∀ (v : ℕ) (x : LineMultimodule k), K.label {v} = some ⟨1, x⟩ →
      {v} ∉ (·.image fi) '' M.faces → {v} ∉ (·.image fo) '' N.faces →
      ∀ (e e' : LineCell K) (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
        (t' : {t : SurfaceCell K // e'.cell ⊆ t.cell}),
        v ∈ e.cell → v ∈ e'.cell → SurfaceJoined K {v} t.1 t'.1 →
        (((finRotate _ ^ c.2.1 e v) ((c.1 e).number t)) : ℕ) =
          ((finRotate _ ^ c.2.1 e' v) ((c.1 e').number t'))) ∧
    (∀ (e : LineCell K) (p : LineCell M) (v : ℕ) (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
      (t₀ : {t : SurfaceCell M // p.cell ⊆ t.cell}) (t₁ : SurfaceCell K),
        p.cell.image fi = {v} → v ∈ e.cell → SurfaceJoined K {v} t.1 t₁ →
        t₀.1.cell.image fi ⊆ t₁.cell →
        (((finRotate _ ^ c.2.1 e v) ((c.1 e).number t)) : ℕ) = (μ p).number t₀) ∧
    (∀ (e : LineCell K) (p : LineCell N) (v : ℕ) (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
      (t₀ : {t : SurfaceCell N // p.cell ⊆ t.cell}) (t₁ : SurfaceCell K),
        p.cell.image fo = {v} → v ∈ e.cell → SurfaceJoined K {v} t.1 t₁ →
        t₀.1.cell.image fo ⊆ t₁.cell →
        (((finRotate _ ^ c.2.1 e v) ((c.1 e).number t)) : ℕ) = (ν p).number t₀) ∧
    ∀ (z : PointVertex K) (e : LineCell K) (p : LineCell z.1.2.sphere)
      (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
      (t₀ : {t : SurfaceCell z.1.2.sphere // p.cell ⊆ t.cell}) (u : ℕ),
        e.cell = {z.1.1, u} → (c.2.2.2 z).MapsTo {u} p.cell →
        (c.2.2.2 z).GermMapsTo u (t.1.cell.erase z.1.1) t₀.1.cell →
        (((finRotate _ ^ c.2.1 e z.1.1) ((c.1 e).number t)) : ℕ) =
          (z.1.2.marking p).number t₀}

namespace GraphChoices

variable {K} (c : GraphChoices K)

/-- The numberings along the lines. -/
def marking : ∀ e : LineCell K, Marking e := c.1

/-- The rotation of the edge `e` at its vertex `v`. -/
def turn : LineCell K → ℕ → ℕ := c.2.1

/-- A triangle at a vertex inside a surface. -/
def anchor : SurfaceVertex K → SurfaceCell K := c.2.2.1

/-- The link of a point is the sphere of its label. -/
def pointIso : ∀ z : PointVertex K, (K.link z.1.1).Iso (z.1.2.linkModel (K.orient {z.1.1})) :=
  c.2.2.2

end GraphChoices

namespace Decoration

variable {K} {fi fo} {μ ν} (d : Decoration K fi fo μ ν)

/-- The numberings along the lines. -/
abbrev marking : ∀ e : LineCell K, Marking e := d.1.marking

/-- The rotation of the edge `e` at its vertex `v`. -/
abbrev turn : LineCell K → ℕ → ℕ := d.1.turn

/-- A triangle at a vertex inside a surface. -/
abbrev anchor : SurfaceVertex K → SurfaceCell K := d.1.anchor

/-- The link of a point is the sphere of its label. -/
abbrev pointIso : ∀ z : PointVertex K, (K.link z.1.1).Iso (z.1.2.linkModel (K.orient {z.1.1})) :=
  d.1.pointIso

theorem turn_isSymmetry (e : LineCell K) : ∀ v ∈ e.cell, e.label.IsSymmetry (d.turn e v) :=
  d.2.1 e

theorem anchor_mem (z : SurfaceVertex K) :
    z.1.1 ∈ (d.anchor z).cell ∧ (d.anchor z).label = z.1.2 :=
  d.2.2.1 z

theorem turn_line {v : ℕ} {x : LineMultimodule k} (hv : K.label {v} = some ⟨1, x⟩)
    (hi : {v} ∉ (·.image fi) '' M.faces) (ho : {v} ∉ (·.image fo) '' N.faces)
    (e e' : LineCell K) (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
    (t' : {t : SurfaceCell K // e'.cell ⊆ t.cell}) (he : v ∈ e.cell) (he' : v ∈ e'.cell)
    (ht : SurfaceJoined K {v} t.1 t'.1) :
    (((finRotate _ ^ d.turn e v) ((d.marking e).number t)) : ℕ) =
      ((finRotate _ ^ d.turn e' v) ((d.marking e').number t')) :=
  d.2.2.2.1 v x hv hi ho e e' t t' he he' ht

theorem turn_in (e : LineCell K) (p : LineCell M) {v : ℕ}
    (t : {t : SurfaceCell K // e.cell ⊆ t.cell}) (t₀ : {t : SurfaceCell M // p.cell ⊆ t.cell})
    (t₁ : SurfaceCell K) (hp : p.cell.image fi = {v}) (he : v ∈ e.cell)
    (ht : SurfaceJoined K {v} t.1 t₁) (ht₀ : t₀.1.cell.image fi ⊆ t₁.cell) :
    (((finRotate _ ^ d.turn e v) ((d.marking e).number t)) : ℕ) = (μ p).number t₀ :=
  d.2.2.2.2.1 e p v t t₀ t₁ hp he ht ht₀

theorem turn_out (e : LineCell K) (p : LineCell N) {v : ℕ}
    (t : {t : SurfaceCell K // e.cell ⊆ t.cell}) (t₀ : {t : SurfaceCell N // p.cell ⊆ t.cell})
    (t₁ : SurfaceCell K) (hp : p.cell.image fo = {v}) (he : v ∈ e.cell)
    (ht : SurfaceJoined K {v} t.1 t₁) (ht₀ : t₀.1.cell.image fo ⊆ t₁.cell) :
    (((finRotate _ ^ d.turn e v) ((d.marking e).number t)) : ℕ) = (ν p).number t₀ :=
  d.2.2.2.2.2.1 e p v t t₀ t₁ hp he ht ht₀

theorem turn_point (z : PointVertex K) (e : LineCell K) (p : LineCell z.1.2.sphere)
    (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
    (t₀ : {t : SurfaceCell z.1.2.sphere // p.cell ⊆ t.cell}) {u : ℕ}
    (he : e.cell = {z.1.1, u}) (hu : (d.pointIso z).MapsTo {u} p.cell)
    (ht : (d.pointIso z).GermMapsTo u (t.1.cell.erase z.1.1) t₀.1.cell) :
    (((finRotate _ ^ d.turn e z.1.1) ((d.marking e).number t)) : ℕ) =
      (z.1.2.marking p).number t₀ :=
  d.2.2.2.2.2.2 z e p t t₀ u he hu ht

end Decoration

/-- A flag: a triangle of a surface and one of its edges. -/
abbrev Flag := Σ t : SurfaceCell K, {e : Finset ℕ // e ⊆ t.cell ∧ e.card = 2}

/-- An edge of a line and one of its vertices. -/
abbrev Incidence := Σ e : LineCell K, {v : ℕ // v ∈ e.cell}

variable {K}

open Classical in
/-- The weight of a simplex in the symmetric Euler characteristic of its stratum: `1` at the
ends, `2` elsewhere. -/
def simplexWeight (M N : StratifiedComplex (trivialRTLabel k) 1) (fi fo : ℕ → ℕ)
    (s : Finset ℕ) : ℤ :=
  if s ∈ (·.image fi) '' M.faces ∨ s ∈ (·.image fo) '' N.faces then 1
  else 2

namespace GraphChoices

variable (c : GraphChoices K) (M N : StratifiedComplex (trivialRTLabel k) 1) (fi fo : ℕ → ℕ)
  (a : ∀ f : Flag K, Fin f.1.label.rank) (x : ∀ i : Incidence K, Fin i.1.label.rank)

/-- The index on the flag of `t` and `e`. -/
def flagIndex (t : SurfaceCell K) (e : Finset ℕ) : ℕ :=
  if h : e ⊆ t.cell ∧ e.card = 2 then a ⟨t, e, h⟩ else t.label.rank

/-- The index on the edge `e` at its vertex `v`. -/
def endIndex (e : LineCell K) (v : ℕ) : ℕ :=
  if h : v ∈ e.cell then x ⟨e, v, h⟩ else e.label.rank

/-- The power `ψ ^ n` of the insertion of a surface. -/
def eulerPow (σ : SurfaceLabel k) (n : ℤ) : σ.carrier :=
  ((σ.euler ^ n : (Subalgebra.center k σ.carrier)ˣ) : Subalgebra.center k σ.carrier)

open Classical in
/-- The exponent of `ψ` at a triangle: that of the triangle and of the vertices anchored at it. -/
def triangleExponent (t : SurfaceCell K) : ℤ :=
  2 + ∑ᶠ z : SurfaceVertex K, if c.anchor z = t then simplexWeight M N fi fo {z.1.1} else 0

/-- The weight of a triangle of a surface: the counit of the product around it, in the direction of
its boundary with the outward direction first. -/
def triangleWeight (t : SurfaceCell K) : k :=
  let u (i : Fin 3) : t.label.carrier :=
    t.label.vec (flagIndex a t (t.cell.erase (t.cell.orderEmbOfFin t.card_eq i)))
  t.label.frobenius.counit (eulerPow t.label (c.triangleExponent M N fi fo t) *
    if K.orient t.cell = 1 then u 0 * u 1 * u 2 else u 0 * u 2 * u 1)

/-- The weight of two triangles with a common edge inside a surface: an entry of the copairing. -/
def edgeWeight (t t' : SurfaceCell K) (e : Finset ℕ) : k :=
  t.label.coord (flagIndex a t' e)
    (eulerPow t.label (-simplexWeight M N fi fo e) *
      t.label.copairingVec (flagIndex a t e))

/-- The element with which a sheet acts on an edge of its line. -/
def sheetVec (e : LineCell K) (i : Fin e.label.size) : (e.label.sheet i).surface.carrier :=
  (e.label.sheet i).surface.copairingVec
    (flagIndex a ((c.marking e).number.symm i).1 e.cell)

/-- The vertex `v` is the head of the edge `e` of a line. -/
def IsHead (e : LineCell K) (v : ℕ) : Prop :=
  v ∈ e.cell ∧ ((∀ w ∈ e.cell, w ≤ v) ↔ K.orient e.cell = 1)

open Classical in
/-- The weight of an edge of a line: the actions of its sheets, from its tail to its head. -/
def lineWeight (e : LineCell K) : k :=
  ∑ v ∈ e.cell, ∑ w ∈ e.cell, if IsHead e v ∧ w ≠ v then
    e.label.coord (endIndex x e v)
      ((List.ofFn fun i => e.label.act i (c.sheetVec a e i)).prod
        (e.label.vec (endIndex x e w)))
    else 0

open Classical in
/-- The entry between the index of `e` at `v` and an index `y` in the numbering at `v`. -/
def endEntry (e : LineCell K) (v y : ℕ) : k :=
  if IsHead e v then e.label.rotationEntry (c.turn e v) y (endIndex x e v)
  else e.label.rotationEntry ((e.label.size - 1) * c.turn e v) (endIndex x e v) y

/-- A vertex inside a line. -/
abbrev LineVertex (K : StratifiedComplex (trivialRTLabel k) 0)
    (M N : StratifiedComplex (trivialRTLabel k) 1) (fi fo : ℕ → ℕ) :=
  {p : ℕ × LineMultimodule k // K.label {p.1} = some ⟨1, p.2⟩ ∧
    {p.1} ∉ (·.image fi) '' M.faces ∧ {p.1} ∉ (·.image fo) '' N.faces}

/-- The contraction at a vertex inside a line. -/
def lineVertexWeight (z : LineVertex K M N fi fo) : k :=
  ∑ y : Fin z.1.2.rank, ∏ᶠ e : {e : LineCell K // z.1.1 ∈ e.cell}, c.endEntry x e.1 z.1.1 y

/-- The contraction at a point with the element of its label. -/
def pointWeight (z : PointVertex K) : k :=
  ∑ᶠ y : PointColouring z.1.2.sphere, z.1.2.element (K.orient {z.1.1}) y *
    ∏ᶠ q : {q : LineCell K × LineCell z.1.2.sphere //
      z.1.1 ∈ q.1.cell ∧ (c.pointIso z).MapsTo (q.1.cell.erase z.1.1) q.2.cell},
      c.endEntry x q.1.1 z.1.1 (y q.1.2)

/-- The contraction with the colouring of an end at its edges: a vector comes in and a coordinate
goes out. -/
def surfaceEndWeight (f : ℕ → ℕ) (incoming : Prop) [Decidable incoming]
    {O : StratifiedComplex (trivialRTLabel k) 1} (col : ObjectColouring O) : k :=
  ∏ᶠ q : {q : SurfaceCell O × SurfaceCell K // q.1.cell.image f ⊆ q.2.cell},
    if incoming then
      q.1.2.label.coord (flagIndex a q.1.2 (q.1.1.cell.image f))
        (eulerPow q.1.2.label (-1) * q.1.2.label.vec (col.1 q.1.1))
    else
      q.1.2.label.coord (col.1 q.1.1)
        (eulerPow q.1.2.label (-1) *
          q.1.2.label.copairingVec (flagIndex a q.1.2 (q.1.1.cell.image f)))

/-- The contraction with the colouring of an end at its points. -/
def lineEndWeight (f : ℕ → ℕ) {O : StratifiedComplex (trivialRTLabel k) 1}
    (col : ObjectColouring O) : k :=
  ∏ᶠ q : {q : LineCell O × (Σ e : LineCell K, {v : ℕ // v ∈ e.cell}) //
      q.1.cell.image f = {q.2.2.1}},
    c.endEntry x q.1.2.1 q.1.2.2.1 (col.2 q.1.1)

/-- The factor of the insertions `φ`: each to the symmetric Euler characteristic of its region. -/
def regionWeight (_c : GraphChoices K) : k :=
  ∏ᶠ s : {p : Finset ℕ × kˣ // K.label p.1 = some (regionLabel p.2)},
    (((s.1.2) ^ ((-1) ^ s.1.1.card * simplexWeight M N fi fo s.1.1) : kˣ) : k)

open Classical in
/-- **The state sum** of the Euler-completed trivial Reshetikhin–Turaev theory, as a matrix: the
entry between a colouring `cin` of the incoming and `cout` of the outgoing end, that is the
contraction over all indices on flags and on ends of edges of lines.  On a triangulated decorated
bordism, with choices that form a `Decoration`, it is the value of the ribbon graphs that are
dual to the triangulations of its surfaces and joined to its lines and points, and it does not
depend on the decoration.  The theory is the limit of these maps over the triangulations of the
ends, which `IsTrivialRTTheory` takes as the images of cylinders.

See more: crs-orbifolds-reshetikhin-turaev p.13
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.33
Convention: an extension to any complex, ends and choices; only on a decorated bordism with a decoration is it the source's value, there independent of it, before the limit over end triangulations; ribbon graphs contract tensors; insertions enter to the powers `2χ - χ(∂)` of their strata. -/
def stateSum {M N : StratifiedComplex (trivialRTLabel k) 1} (fi fo : ℕ → ℕ)
    (cin : ObjectColouring M) (cout : ObjectColouring N) : k :=
  c.regionWeight M N fi fo * ∑ᶠ (a : ∀ f : Flag K, Fin f.1.label.rank)
    (x : ∀ i : Incidence K, Fin i.1.label.rank),
    (∏ᶠ t : SurfaceCell K, c.triangleWeight M N fi fo a t) *
      (∏ᶠ q : {q : SurfaceCell K × SurfaceCell K × Finset ℕ //
          q.2.2.card = 2 ∧ q.2.2 ⊆ q.1.cell ∧ q.2.2 ⊆ q.2.1.cell ∧
          (∃ σ, K.label q.2.2 = some ⟨2, σ⟩) ∧
          (q.1.cell \ q.2.2).sum id < (q.2.1.cell \ q.2.2).sum id},
        edgeWeight M N fi fo a q.1.1 q.1.2.1 q.1.2.2) *
      (∏ᶠ e : LineCell K, c.lineWeight a x e) *
      (∏ᶠ z : LineVertex K M N fi fo, c.lineVertexWeight M N fi fo x z) *
      (∏ᶠ z : PointVertex K, c.pointWeight x z) *
      surfaceEndWeight a fi True cin * c.lineEndWeight x fi cin *
      surfaceEndWeight a fo False cout * c.lineEndWeight x fo cout

end GraphChoices

namespace Decoration

variable {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ} {μ : ObjectMarking M}
  {ν : ObjectMarking N} (d : Decoration K fi fo μ ν)

/-- The state sum as a linear map between the functions on the colourings of the ends. -/
def stateSumMap : (ObjectColouring M → k) →ₗ[k] (ObjectColouring N → k) where
  toFun g y := ∑ᶠ x, d.1.stateSum fi fo x y * g x
  map_add' g g' := funext fun y => by
    simp only [Pi.add_apply, mul_add]
    exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
  map_smul' r g := funext fun y => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ r]
    exact (mul_finsum _ _).symm

end Decoration

end DefectTQFT
