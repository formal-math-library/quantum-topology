import Canon.DefectTQFT.Bord.Category
import Canon.DefectTQFT.TrivialRT.Coordinates
import Canon.DefectTQFT.TrivialRT.EulerData
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.BinaryRec
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Ribbonisation in the trivial Reshetikhin–Turaev theory

A decorated bordism between triangulated surfaces becomes a ribbon graph when each of its surfaces
is replaced by the graph dual to its triangulation, with strands labelled by the algebra of the
surface.  The strands end on the lines, where the algebras act, and leave through the ends.  In the
modular category of vector spaces the value of a ribbon graph is the contraction of the tensors at
its vertices.

## Main definitions

* `DefectTQFT.Ribbonisation.value`: the value of the ribbonisation of a decorated bordism.
* `DefectTQFT.Ribbonisation.value.contraction`: the same for any decorated complex with two ends.
-/

universe u

open Finset CategoryTheory
open scoped TensorProduct

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {P : Type (u + 1)}

namespace Ribbonisation

section End

variable (M : StratifiedComplex (trivialRTLabels k P) 1)

/-- The framings of the lines at an end: a numbering of the sheets at each of its points. -/
abbrev EndFraming : Type (u + 1) := ∀ p : LineCell M, Marking p

/-- The basis indices of the space of an end, the tensor product of the algebras at its edges and of
the multimodules at its points. -/
abbrev EndColouring : Type (u + 1) :=
  (∀ s : SurfaceCell M, Fin s.label.rank) × ∀ p : LineCell M, Fin p.label.rank

theorem finite_endColouring : Finite (EndColouring M) := inferInstance

end End

variable {K : StratifiedComplex (trivialRTLabels k P) 0}
  {M N : StratifiedComplex (trivialRTLabels k P) 1}

variable (K) in
/-- A triangle of a surface with one of its edges: a strand of the dual graph. -/
abbrev Strand : Type (u + 1) :=
  Σ t : SurfaceCell K, {e : Finset ℕ // e ⊆ t.cell ∧ e.card = 2}

/-- The tail (`0`) and the head (`1`) of an edge of a line. -/
def vertex (e : LineCell K) (s : Fin 2) : ℕ :=
  e.cell.orderEmbOfFin e.card_eq (if K.orient e.cell = 1 then s else s.rev)

variable (K) in
/-- Framings of the lines: at every edge a numbering of the sheets around it, and the rotation of
this numbering from the tail to the head. -/
abbrev LineFraming : Type (u + 1) := ∀ e : LineCell K, Marking e × ℕ

/-- The number of a sheet at the tail or head of an edge of a line. -/
def LineFraming.number (d : LineFraming K) {e : LineCell K} (s : Fin 2)
    (t : {t : SurfaceCell K // e.cell ⊆ t.cell}) : ℕ :=
  (finRotate _ ^ (s * (d e).2 : ℕ)) ((d e).1.number t)

/-- The framings continue those of an end, which `f` embeds. -/
def LineFraming.Continues (d : LineFraming K) (f : ℕ → ℕ) (μ : EndFraming M) : Prop :=
  ∀ (e : LineCell K) (s : Fin 2) (t : {t : SurfaceCell K // e.cell ⊆ t.cell}) (t' : SurfaceCell K)
    (p : LineCell M) (t₀ : {t : SurfaceCell M // p.cell ⊆ t.cell}),
    p.cell.image f = {vertex e s} → SurfaceJoined K {vertex e s} t.1 t' →
      t₀.1.cell.image f ⊆ t'.cell → d.number s t = (μ p).number t₀

variable (f g : ℕ → ℕ)

variable (M N) in
/-- The simplices in the ends of a bordism, which `f` and `g` embed. -/
def ends : Set (Finset ℕ) :=
  (·.image f) '' M.faces ∪ (·.image g) '' N.faces

variable (K) in
/-- The framings of the lines of a complex without points, with ends that `f` and `g` embed: the
rotations keep the lists of the multimodules, and the numberings agree where two edges of a line
meet and continue those of the ends. -/
abbrev Framing (μ : EndFraming M) (ν : EndFraming N) : Type (u + 1) :=
  {d : LineFraming K // (∀ e : LineCell K, e.label.IsSymmetry (d e).2) ∧
    (∀ (e e' : LineCell K) (s s' : Fin 2) (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
      (t' : {t : SurfaceCell K // e'.cell ⊆ t.cell}), vertex e s = vertex e' s' →
        {vertex e s} ∉ ends M N f g → SurfaceJoined K {vertex e s} t.1 t'.1 →
          d.number s t = d.number s' t') ∧
    d.Continues f μ ∧ d.Continues g ν ∧ ∀ s x, K.label s ≠ some ⟨0, x⟩}

open Classical in
/-- What a simplex contributes to the symmetric Euler characteristic `2 χ - χ(∂)` of its stratum, if
that has dimension `m`: a sign for its codimension, times `1` in the ends `E` and `2` elsewhere. -/
def eulerTerm (E : Set (Finset ℕ)) (m : ℕ) (s : Finset ℕ) : ℤ :=
  (-1) ^ (m + 1 - s.card) * if s ∈ E then 1 else 2

open Classical in
/-- The insertion at a triangle: at the first triangle of each surface that of the surface, to the
power of its symmetric Euler characteristic, and the unit at the others. -/
def insertion (E : Set (Finset ℕ)) (t : SurfaceCell K) : Subalgebra.center k t.label.carrier :=
  if IsMinOn (fun t' : SurfaceCell K => toColex t'.cell) {t' | SurfaceJoined K ∅ t t'} t then
    ((t.label.euler ^ ∑ᶠ s : {s // (∃ σ, K.label s = some ⟨2, σ⟩) ∧
      ∃ t' : SurfaceCell K, SurfaceJoined K ∅ t t' ∧ s ⊆ t'.cell}, eulerTerm E 2 s :
        (Subalgebra.center k t.label.carrier)ˣ) : Subalgebra.center k t.label.carrier)
  else 1

/-- Basis indices on the strands and along the lines that fit together and continue those of the
ends: `a` enters on both, `b` leaves on lines. -/
abbrev Colouring (K : StratifiedComplex (trivialRTLabels k P) 0) (f g : ℕ → ℕ)
    (a : EndColouring M) (b : EndColouring N) : Type (u + 1) :=
  {c : (∀ q : Strand K, Fin q.1.label.rank) × (∀ e : LineCell K, Fin 2 → Fin e.label.rank) //
    (∀ (s : SurfaceCell M) (q : Strand K), s.cell.image f = q.2.1 → (c.1 q : ℕ) = a.1 s) ∧
    (∀ e s (p : LineCell M), p.cell.image f = {vertex e s} → (c.2 e s : ℕ) = a.2 p) ∧
    (∀ e s (p : LineCell N), p.cell.image g = {vertex e s} → (c.2 e s : ℕ) = b.2 p) ∧
    ∀ e e' s s', vertex e s = vertex e' s' → (c.2 e s : ℕ) = c.2 e' s'}

variable (K) in
/-- The factor of the regions: every region has its insertion, to the power of its symmetric Euler
characteristic. -/
def regionFactor (E : Set (Finset ℕ)) : k :=
  ∏ᶠ s : {p : Finset ℕ × kˣ // K.label p.1 = some (regionLabel p.2)},
    ((s.1.2 ^ eulerTerm E 3 s.1.1 : kˣ) : k)

/-- The coupon at a triangle of a surface: the counit of the product of the vectors on its three
strands, taken around the triangle, and at the first one of a surface also of its insertion. -/
def triangleCoupon (E : Set (Finset ℕ)) (c : ∀ q : Strand K, Fin q.1.label.rank)
    (t : SurfaceCell K) : k :=
  let u := List.ofFn fun i : Fin 3 => t.label.vec (c ⟨t, t.cell.erase
    (t.cell.orderEmbOfFin t.card_eq i), erase_subset _ _, (card_erase_of_mem
      (orderEmbOfFin_mem _ _ _)).trans (congrArg (· - 1) t.card_eq)⟩)
  t.label.frobenius.counit (insertion E t * (if K.orient t.cell = 1 then u else u.reverse).prod)

/-- The coupon that joins two strands labelled `A`: the copairing of `A`. -/
def strandCoupon (A : SurfaceLabel k) (i j : ℕ) : k :=
  A.coord j (A.copairingVec i)

/-- The coupon at an edge of a line: the strands of its sheets act on the multimodule, and the
framing rotates it. -/
def lineCoupon {f g : ℕ → ℕ} {μ : EndFraming M} {ν : EndFraming N} (d : Framing K f g μ ν)
    (c : ∀ q : Strand K, Fin q.1.label.rank) (e : LineCell K) (i j : ℕ) : k :=
  e.label.coord j (e.label.rotation (d.1 e).2 (d.2.1 e)
    ((List.ofFn fun i => e.label.act i ((e.label.sheet i).surface.copairingVec (c
      ⟨((d.1 e).1.number.symm i).1, e.cell, ((d.1 e).1.number.symm i).2, e.card_eq⟩))).prod
        (e.label.vec i)))

/-- The value of the ribbon graph dual to a decorated complex with two ends: the contraction of its
coupons, a linear map between the functions on the basis indices of the ends.  Its entries are the
factor of the regions times the sum, over the basis indices on the strands and lines, of the product
of the coupons at the triangles, at the edges inside surfaces and in the outgoing end, where two
strands are joined, and along the lines. -/
def value.contraction {f g : ℕ → ℕ} {μ : EndFraming M} {ν : EndFraming N} (d : Framing K f g μ ν) :
    (EndColouring M → k) →ₗ[k] (EndColouring N → k) :=
  have := finite_endColouring M
  let _ := Fintype.ofFinite (EndColouring M)
  Matrix.mulVecLin fun b a => regionFactor K (ends M N f g) * ∑ᶠ c : Colouring K f g a b,
    (∏ᶠ t : SurfaceCell K, triangleCoupon (ends M N f g) c.1.1 t) *
    (∏ᶠ q : {q : Strand K × Strand K // q.1.2.1 = q.2.2.1 ∧
      (∃ σ, K.label q.1.2.1 = some ⟨2, σ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell},
        strandCoupon q.1.1.1.label (c.1.1 q.1.1) (c.1.1 q.1.2)) *
    (∏ᶠ q : {q : SurfaceCell N × Strand K // q.1.cell.image g = q.2.2.1},
      strandCoupon q.1.2.1.label (c.1.1 q.1.2) (b.1 q.1.1)) *
    ∏ᶠ e : LineCell K, lineCoupon d c.1.1 e (c.1.2 e 0) (c.1.2 e 1)

/-- The value of the ribbonisation of a decorated bordism `W` in the trivial Reshetikhin–Turaev
theory, that of the modular category of vector spaces, with Euler weights: the ribbon graph in `W`
dual to the triangulations of its surfaces is evaluated to a linear map between the spaces of the
ends.  These are the tensor products of the algebras at their edges and the multimodules at their
points, whose vectors are functions on the basis indices.  The labels carry cyclic structures; all
sums are finite and all indices in range.  By the theorem
`DefectTQFT.Ribbonisation.exists_value_eq_eval` the functor `RibbonDiagramB.eval` of vector spaces
takes the ribbon graph to this value, up to the factor of the regions.

See more: cmrss-reshetikhin-turaev-tqfts p.17
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.34
See more: crs-orbifolds-reshetikhin-turaev p.13 ; crs-orbifolds-reshetikhin-turaev p.69
Convention: `C = vect`, where `Z_RT` of a ribbon graph is the contraction of its coupons; the map `Z_RT(R(M, t))` of p.17 in coordinates, `t` dual to a triangulation; Euler completed: `ψ`, `φ` enter to the powers `2χ(s) - χ(∂s)` (where one: the source's map); labels carry cyclic structures; no points yet. -/
def value {X Y : DefectObj (eulerRTData k)} {W : DefectBordism X Y} {μ : EndFraming X.complex}
    {ν : EndFraming Y.complex} (d : Framing W.complex W.inMap W.outMap μ ν) :
    (EndColouring X.complex → k) →ₗ[k] (EndColouring Y.complex → k) :=
  value.contraction d

end Ribbonisation

end DefectTQFT
