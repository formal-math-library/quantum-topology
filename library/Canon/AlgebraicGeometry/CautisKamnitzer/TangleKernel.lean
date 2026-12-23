/-
The Cautis–Kamnitzer kernels of tangles in the bounded derived categories of coherent sheaves.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.KernelSheaves
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels
import Canon.AlgebraicGeometry.EquivariantSheaf.KernelTransform
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelSheavesCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Width

/-!
# The kernels of tangles

The varieties `Y_n` with `n ≤ N` are taken in one space with two blocks of `N` vectors.  The torus
acts with the weight `w b - 2 s j` on the vector `j` of the block `b`, counted from zero, and `{k}`
stands for `twist (s * k)`.  So `s = 1` and `w = ![-2, -2]` give the action and the twists of the
source, and the opposite sign of `s` turns the torus round.

A cap, a cup or a crossing gets its sheaf, shifted and twisted, and a tangle diagram the
convolution of these from the top down.  The kernel of a diagram without ends lives on the point
`Y_0 × Y_0`, and its cohomology is the bigraded space of the link.

## Main definitions

* `FurtherTheory.TangleKernel.capKernel`, `cupKernel`, `crossingKernel`: the elementary kernels.
* `FurtherTheory.TangleKernel.tangleKernel`: the kernel of a tangle diagram.
* `FurtherTheory.TangleKernel.cohomology`: the bigraded cohomology of an object on the point.
-/

open CategoryTheory AlgebraicGeometry CautisKamnitzer

open CautisKamnitzer.TangleDiagram (width)

noncomputable section

namespace FurtherTheory.TangleKernel

open EquivariantSheaf Diagram.Layered

variable {N a b : ℕ} (s : ℤ) (w : Fin 2 → ℤ)

/-- **The kernel of the identity** of `Y_n`: the structure sheaf of the diagonal.

See more: cautis-kamnitzer-knot-homology-derived p.10
Convention: the source's action is that of `s = 1`, `w = ![-2, -2]`. -/
def diagonalKernel {n : ℕ} (hn : n ≤ N) :
    BoundedDerived ((chartDiagram hn (-2 * s) w).prod (chartDiagram hn (-2 * s) w)) :=
  ofSheaf (diagonalSheaf hn (-2 * s) w) (isCoherent_diagonalSheaf hn (-2 * s) w) 0 0

/-- **The kernel of a cap**, `𝒪_X ⊗ E'_i {-i + 1}` on `Y_a × Y_b` with `b = a + 2`.

See more: cautis-kamnitzer-knot-homology-derived p.16
Convention: `i` is counted from zero, so this twist is `{-i}`; `{k}` is `twist (s * k)`, and the source's action and twist are those of `s = 1`, `w = ![-2, -2]`. -/
def capKernel (ha : a ≤ N) (hb : b ≤ N) (h : b = a + 2) (i : Fin (a + 1)) :
    BoundedDerived ((chartDiagram ha (-2 * s) w).prod (chartDiagram hb (-2 * s) w)) :=
  match b, h with
  | _, rfl =>
    ofSheaf (capSheaf ha (-2 * s) w hb i) (isCoherent_capSheaf ha (-2 * s) w hb i) 0 (s * -i)

/-- **The kernel of a cup**, `𝒪_X ⊗ E_{i+1}^∨ {i}` on `Y_a × Y_b` with `a = b + 2`.

See more: cautis-kamnitzer-knot-homology-derived p.16
Convention: `i` is counted from zero, so this twist is `{i + 1}`; `{k}` is `twist (s * k)`, and the source's action and twist are those of `s = 1`, `w = ![-2, -2]`. -/
def cupKernel (ha : a ≤ N) (hb : b ≤ N) (h : a = b + 2) (i : Fin (b + 1)) :
    BoundedDerived ((chartDiagram ha (-2 * s) w).prod (chartDiagram hb (-2 * s) w)) :=
  match a, h with
  | _, rfl =>
    ofSheaf (cupSheaf hb (-2 * s) w ha i) (isCoherent_cupSheaf hb (-2 * s) w ha i) 0 (s * (i + 1))

/-- **The kernel of a crossing** on `Y_{n+2} × Y_{n+2}`: for the types 1 to 4 it is `𝒪_Z[1]{-1}`,
`𝒪_Z ⊗ E_{i+1}^∨ ⊗ E'_i[-1]{3}`, `𝒪_Z[-1]{2}` and `𝒪_Z ⊗ E_{i+1}^∨ ⊗ E'_i[1]`.

See more: cautis-kamnitzer-knot-homology-derived p.17
Convention: the type `l` and `i` are counted from zero; `{k}` is `twist (s * k)`, and the source's action and twist are those of `s = 1`, `w = ![-2, -2]`. -/
def crossingKernel {n : ℕ} (ha : a ≤ N) (hb : b ≤ N) (h : a = n + 2) (h' : b = n + 2) (l : Fin 4)
    (i : Fin (n + 1)) :
    BoundedDerived ((chartDiagram ha (-2 * s) w).prod (chartDiagram hb (-2 * s) w)) :=
  match a, b, h, h' with
  | _, _, rfl, rfl =>
    let Z := ofSheaf (crossingSheaf (-2 * s) w ha i) (isCoherent_crossingSheaf (-2 * s) w ha i)
    let Z' := ofSheaf (twistedCrossingSheaf (-2 * s) w ha i)
      (isCoherent_twistedCrossingSheaf (-2 * s) w ha i)
    match l with
    | 0 => Z (-1) (s * -1)
    | 1 => Z' 1 (s * 3)
    | 2 => Z 1 (s * 2)
    | 3 => Z' (-1) 0

/-- The kernel of a layer, from its top ends to its bottom ends: that of its cap, cup or crossing,
whose first strand has `p` strands before it. -/
def layerKernel : ∀ (l : TangleLayer) (hc : (l.cod opposite PEmpty.elim).length ≤ N)
    (hd : (l.dom opposite PEmpty.elim).length ≤ N),
    BoundedDerived ((chartDiagram hc (-2 * s) w).prod (chartDiagram hd (-2 * s) w))
  | (_, .inl f, _), _, _ => f.elim
  | (p, .inr (.inl _), q), hc, hd =>
    capKernel s w hc hd (by simp [Layer.cod, Layer.dom, Piece.cod, Piece.dom]; omega)
      ⟨p.length, by simp [Layer.cod, Piece.cod]⟩
  | (p, .inr (.inr (.inl _)), q), hc, hd =>
    cupKernel s w hc hd (by simp [Layer.cod, Layer.dom, Piece.cod, Piece.dom]; omega)
      ⟨p.length, by simp [Layer.dom, Piece.dom]⟩
  | (p, .inr (.inr (.inr (x, y, o))), q), hc, hd =>
    crossingKernel s w hc hd (n := p.length + q.length) (by simp [Layer.cod, Piece.cod]; omega)
      (by simp [Layer.dom, Piece.dom]; omega) (crossingType x y o) ⟨p.length, by omega⟩

/-- The convolution of the kernels of a sequence of layers, from the top down. -/
def pathKernel : ∀ {u : List Bool} (ls : List TangleLayer) {v : List Bool}, IsTanglePath u ls v →
    (∀ l ∈ ls, (l.cod opposite PEmpty.elim).length ≤ N) → ∀ (hv : v.length ≤ N) (hu : u.length ≤ N),
      BoundedDerived ((chartDiagram hv (-2 * s) w).prod (chartDiagram hu (-2 * s) w))
  | u, [], v, h, _, hv, _ => match v, (h : u = v), hv with
    | _, rfl, hv => diagonalKernel s w hv
  | u, l :: ls, v, h, hN, hv, hu => match u, h.1, hu with
    | _, rfl, hu =>
      (convolve (layerKernel s w l (hN l (by simp)) hu)).obj
        (pathKernel ls h.2 (fun l hl => hN l (by simp [hl])) hv (hN l (by simp)))

/-- **The kernel `Ψ` of a tangle diagram** with `v` on top and `u` at the bottom, on
`Y_{|v|} × Y_{|u|}`: the convolution `K_r * (… * (K_1 * 𝒪_Δ))` of the kernels of its pieces, listed
from the top down.

See more: cautis-kamnitzer-knot-homology-derived p.17
See more: cautis-kamnitzer-knot-homology-derived p.16
Convention: the value is the kernel of the source's functor; all varieties lie in one space with two blocks of `N` vectors, at least the width of the diagram; the source's action and twist are those of `s = 1`, `w = ![-2, -2]`. -/
def tangleKernel {u v : List Bool} (D : TangleDiagram u v) (hN : D.width ≤ N) :
    BoundedDerived ((chartDiagram ((TangleDiagram.length_le_width D).2.trans hN) (-2 * s) w).prod
      (chartDiagram ((TangleDiagram.length_le_width D).1.trans hN) (-2 * s) w)) :=
  pathKernel s w D.1 D.2 (TangleDiagram.width_le_iff.1 hN).2 _ _

/-- **The bigraded cohomology** of an object on the point `Y_0 × Y_0`: the part of weight `j` of
its cohomology in the degree `i`.  At the kernel of a diagram of a link it is the bigraded space of
the link.

See more: cautis-kamnitzer-knot-homology-derived p.17
Convention: the value of the functor of a kernel at `ℂ` in `D(Y_0)` is the kernel itself; the source's action is that of `s = 1`, `w = ![-2, -2]`. -/
def cohomology (K : BoundedDerived ((chartDiagram (Nat.zero_le N) (-2 * s) w).prod
    (chartDiagram (Nat.zero_le N) (-2 * s) w))) (i j : ℤ) : ModuleCat.{0} ℂ :=
  ((DerivedCategory.homologyFunctor _ i).obj ((toModules _).obj K)).obj.obj
    ⟨(⟨Finset.univ, Finset.univ_nonempty⟩, ⟨Finset.univ, Finset.univ_nonempty⟩), j⟩

end FurtherTheory.TangleKernel

end
