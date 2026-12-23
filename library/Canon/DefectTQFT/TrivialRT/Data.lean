import Canon.DefectTQFT.TrivialRT.Coordinates
import Canon.DefectTQFT.TrivialRT.Spheres
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Point labels of the trivial Reshetikhin–Turaev theory

A point is labelled by a decorated sphere and multimodule maps between the lines that pass
through it: an element of the tensor product of their spaces that is balanced along every arc and
invariant under the symmetries of the sphere.

## Main definitions

* `DefectTQFT.PointLabel k`: such labels.
* `DefectTQFT.trivialRTLabelAdjacency k`: the adjacency maps of all labels, with their spheres.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

variable (k : Type u) [Field k]

/-- The adjacency maps on the labels of index `1` to `3`. -/
abbrev higherAdjacency := trivialRTAdjacency (k := k) (P := PEmpty.{u + 2}) fun x => x.elim

variable {k}

section Sphere

variable {S : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1}

/-- A colouring of the points of a sphere: a basis index of the space of every line. -/
abbrev PointColouring (S : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1) :=
  ∀ p : LineCell S, Fin p.label.rank

/-- At the point `p` the line leaves the centre, in the sphere with the sign `ε`. -/
def IsEmitting (ε : ℤˣ) (p : LineCell S) : Prop :=
  ε * S.orient p.cell = 1

open Classical in
/-- The entry `y` of a tensor `f` after the basis vector `b` of the algebra of a sheet `s` acted
on its factor at the point `p`: on a space where the line leaves, on a dual space where it
arrives. -/
def actAt (ε : ℤˣ) (f : PointColouring S → k) (p : LineCell S) (s : Fin p.label.size) (b : ℕ)
    (y : PointColouring S) : k :=
  ∑ j : Fin p.label.rank, f (Function.update y p j) *
    if IsEmitting ε p then p.label.actEntry s b (y p) j else p.label.actEntry s b j (y p)

/-- A tensor on the points of the sphere with the sign `ε` is balanced: along every arc an
element of the algebra acts equally at the two ends. -/
def IsBalanced (μ : ∀ p : LineCell S, Marking p) (ε : ℤˣ) (f : PointColouring S → k) : Prop :=
  ∀ (p q : LineCell S) (t : {t : SurfaceCell S // p.cell ⊆ t.cell})
    (t' : {t : SurfaceCell S // q.cell ⊆ t.cell}),
    SurfaceJoined S ∅ t.1 t'.1 → (t.1 ≠ t'.1 ∨ p ≠ q) → ∀ b < t.1.label.rank, ∀ y,
      actAt ε f p ((μ p).number t) b y = actAt ε f q ((μ q).number t') b y

end Sphere

/-- The homeomorphism `Φ` maps the open simplex `s` into the open simplex `t`. -/
def StratifiedComplex.Iso.MapsTo {n c : ℕ} {L : Fin (n + 1) → Type*}
    {A B : StratifiedComplex L c} (Φ : A.Iso B) (s t : Finset ℕ) : Prop :=
  ∀ x, A.support x.1 = s → B.support (Φ.toHomeomorph x).1 = t

/-- The homeomorphism `Φ` maps the part of the simplex `s` near its vertex `u` into the open
simplex `t`. -/
def StratifiedComplex.Iso.GermMapsTo {n c : ℕ} {L : Fin (n + 1) → Type*}
    {A B : StratifiedComplex L c} (Φ : A.Iso B) (u : ℕ) (s t : Finset ℕ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ x, A.support x.1 = s → 1 - δ < x.1 u →
    B.support (Φ.toHomeomorph x).1 = t

/-- A tensor on the points of the sphere with the sign `ε` is invariant: a symmetry of the sphere,
with the rotations by which it moves the sheets at the points, fixes it. -/
def IsSphereInvariant {S : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1}
    (μ : ∀ p : LineCell S, Marking p) (ε : ℤˣ) (f : PointColouring S → k) : Prop :=
  ∀ (Φ : S.Iso S) (π : LineCell S ≃ LineCell S) (r : LineCell S → ℕ),
    (∀ p : LineCell S, Φ.MapsTo p.cell (π p).cell) →
    (∀ p : LineCell S, p.label.IsSymmetry (r p)) →
    (∀ (p : LineCell S) (t : {t : SurfaceCell S // p.cell ⊆ t.cell})
      (t' : {t : SurfaceCell S // (π p).cell ⊆ t.cell}),
      (∃ u, p.cell = {u} ∧ Φ.GermMapsTo u t.1.cell t'.1.cell) →
        ((μ (π p)).number t' : ℕ) = ((finRotate _ ^ r p) ((μ p).number t) : ℕ)) →
    ∀ x, f x = ∑ᶠ y, f y * ∏ᶠ p, open Classical in
      if IsEmitting ε p then p.label.rotationEntry (r p) (x (π p)) (y p)
        else p.label.rotationEntry ((p.label.size - 1) * r p) (y p) (x (π p))

variable (k)

/-- A label of a point of the Euler-completed trivial Reshetikhin–Turaev defect theory: a
decorated sphere, a numbering of the sheets at each of its points, and multimodule maps, that is
for either sign of the point an element of the tensor product of the spaces of the lines that
leave the point and the duals of those that arrive, in coordinates, which is balanced along every
arc and invariant under the symmetries of the sphere.  Every arc of the sphere ends at a point.

See more: crs-orbifolds-reshetikhin-turaev p.12
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.27
Convention: any sphere stands for its class's representative; one element per sign of the point, the source's one for `+` and one of the reversed sphere for `-`; spheres with a point-free circle of surface are left out (their states would also carry central elements); lines carry no insertions. -/
structure PointLabel where
  /-- The sphere around a positive point. -/
  sphere : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1
  isDefectSphere : StratifiedComplex.IsDefectSphere (higherAdjacency k) (i := 0) sphere
  /-- No arc is a circle free of points. -/
  exists_joined_point : ∀ t : SurfaceCell sphere, ∃ (p : LineCell sphere)
    (t' : SurfaceCell sphere), p.cell ⊆ t'.cell ∧ SurfaceJoined sphere ∅ t t'
  /-- The numbering of the sheets at the points. -/
  marking : ∀ p : LineCell sphere, Marking p
  /-- The elements, in coordinates, for the two signs of the point. -/
  element : ℤˣ → PointColouring sphere → k
  isBalanced : ∀ ε, IsBalanced marking ε (element ε)
  isInvariant : ∀ ε, IsSphereInvariant marking ε (element ε)

/-- The labels of every dimension of the Euler-completed trivial Reshetikhin–Turaev theory. -/
abbrev trivialRTLabel : Fin 4 → Type (u + 1) :=
  trivialRTLabels k (PointLabel k)

variable {k}

/-- The labels above dimension zero, as labels of the theory. -/
def higherLabel : ∀ i, trivialRTLabels k PEmpty.{u + 2} i → trivialRTLabel k i
  | 0, x => x.elim
  | 1, x => x
  | 2, x => x
  | 3, x => x

/-- The adjacency maps of the Euler-completed trivial Reshetikhin–Turaev theory. -/
abbrev trivialRTLabelAdjacency (k : Type u) [Field k] :=
  trivialRTAdjacency (k := k) (P := PointLabel k) fun x ε =>
    if ε = 1 then .mk (x.sphere.mapLabel higherLabel)
    else .mk (x.sphere.mapLabel higherLabel).reverse

end DefectTQFT
