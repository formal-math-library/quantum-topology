/-
The kernels of tangle diagrams and the bigraded space of a link.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.KernelSheaves
import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Diagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelSheavesCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherent

/-!
# Kernels of tangle diagrams

All the varieties `Y_k` with `k ≤ N` are taken in one ambient space with two blocks of `N` vectors.
A step of the shift `z` has weight `2`, and `w` holds the weights of the first vectors of the two
blocks.  A cap, a cup or a crossing gets its sheaf, shifted and twisted, and a diagram the
convolution of these from the top down.  The bigraded space of a diagram without ends is the
cohomology of its kernel.

The kernels are objects of the bounded derived category of coherent sheaves on the product of two
of the varieties.  They are then regarded as complexes of modules, where convolution is defined.

The source lets `t` act by `t ^ (-2 j)` on the `j`-th vector of either block and lets a twist `{k}`
lower weights by `k`; with both signs reversed this is `w = ![2, 2]`.  Other values of `w` differ
from it by a torus commuting with `z`.

## Main definitions

* `CautisKamnitzer.capKernel`, `cupKernel`, `crossingKernel`: the elementary kernels.
* `CautisKamnitzer.TangleDiagram.width`: the number of points on the widest line of a diagram.
* `CautisKamnitzer.composedKernel`: the convolution along a diagram, given kernels for crossings.
* `CautisKamnitzer.tangleKernel`: the kernel of a diagram.
* `CautisKamnitzer.bigradedCohomology`: the bigraded cohomology of an object on the point.
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram Limits

open ZeroObject

noncomputable section

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N a b c : ℕ}

/-- The order of the charts by the numbers that the words spell in base two; it only serves to
write alternating complexes down. -/
abbrev wordOrder (n : ℕ) : LinearOrder (Fin n → Fin 2) :=
  LinearOrder.lift' finFunctionFinEquiv finFunctionFinEquiv.injective

/-- A sheaf put in cohomological degree `m` and twisted by `{k}`: it is `M[-m]{k}`. -/
abbrev shiftedSheaf {P : Type} [Preorder P] {X : GradedRingDiagram P} (M : X.Modules) (m k : ℤ) :
    DerivedCategory X.Modules :=
  (X.derivedTwist k).obj ((DerivedCategory.singleFunctor X.Modules m).obj M)

/-- For a coherent sheaf `M[-m]{k}` is an object of the bounded derived category of coherent
sheaves. -/
abbrev coherentObject {P : Type} [Preorder P] {X : GradedRingDiagram P} (M : X.Modules)
    (hM : IsCoherent M) (m k : ℤ) : BoundedCoherentDerived X :=
  ⟨shiftedSheaf M m k, isBoundedCoherent_derivedTwist (isBoundedCoherent_singleFunctor hM m) k⟩

/-- **The kernel of a cap**, `O_X ⊗ E'_i {-i+1}`, from `Y_a` to `Y_{a+2}`.

See more: cautis-kamnitzer-knot-homology-derived p.16
Convention: this is the source's 𝒢_n^i, n = a + 2; i counts from zero, so this twist is {-i}; z has weight 2 and w gives the weights of e₁ and f₁; the twist {k} raises weights by k. The source's action and twist, both signs reversed, are w = ![2, 2]. -/
def capKernel (ha : a ≤ N) (ha₂ : a + 2 ≤ N) (i : Fin (a + 1)) :
    DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram ha₂ 2 w)).Modules :=
  (coherentObject (capSheaf ha 2 w ha₂ i) (isCoherent_capSheaf _ _ _ _ _) 0 (-(i.val : ℤ))).obj

/-- **The kernel of a cup**, `O_X ⊗ E_{i+1}^∨ {i}`, from `Y_{a+2}` to `Y_a`.

See more: cautis-kamnitzer-knot-homology-derived p.16
Convention: this is the source's ℱ_n^i, n = a + 2, its kernel for the cup f_n^i; i counts from zero, so this twist is {i+1}; z has weight 2 and w gives the weights of e₁ and f₁; the twist {k} raises weights by k. The source's action and twist, both signs reversed, are w = ![2, 2]. -/
def cupKernel (ha₂ : a + 2 ≤ N) (ha : a ≤ N) (i : Fin (a + 1)) :
    DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha 2 w)).Modules :=
  (coherentObject (cupSheaf ha 2 w ha₂ i) (isCoherent_cupSheaf _ _ _ _ _) 0 (i.val + 1)).obj

/-- **The kernel of a crossing** of the type `l + 1`: `O_Z[1]{-1}`, `O_Z ⊗ E_{i+1}^∨ ⊗ E'_i[-1]{3}`,
`O_Z[-1]{2}` and `O_Z ⊗ E_{i+1}^∨ ⊗ E'_i[1]` for the types 1 to 4.

See more: cautis-kamnitzer-knot-homology-derived p.17
Convention: [1] puts a sheaf in degree -1; l : Fin 4 and i count from zero; z has weight 2 and w gives the weights of e₁ and f₁; the twist {k} raises weights by k. The source's action and twist, both signs reversed, are w = ![2, 2]. -/
def crossingKernel (ha₂ : a + 2 ≤ N) (l : Fin 4) (i : Fin (a + 1)) :
    DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules :=
  let Z := coherentObject (crossingSheaf 2 w ha₂ i) (isCoherent_crossingSheaf _ _ _ _)
  let Z' := coherentObject (twistedCrossingSheaf 2 w ha₂ i)
    (isCoherent_twistedCrossingSheaf _ _ _ _)
  match l with
  | 0 => (Z (-1) (-1)).obj
  | 1 => (Z' 1 3).obj
  | 2 => (Z 1 2).obj
  | 3 => (Z' (-1) 0).obj

namespace TangleDiagram

variable {u v : List Bool}

/-- **The width of a tangle diagram**: the number of points on the widest of the lines between its
pieces, the two ends included.  The varieties of all these lines fit into blocks of length `N`
exactly when the width is at most `N`.

See more: standard textbooks -/
def width (D : TangleDiagram u v) : ℕ :=
  max u.length ((D.1.map fun l => (l.cod Bool.not PEmpty.elim).length).foldr max 0)

end TangleDiagram

variable {u v : List Bool}

/-- **The composite kernel of a tangle diagram** with `v` on top and `u` at the bottom, on
`Y_{|v|} × Y_{|u|}`: the convolution of the kernels of the pieces from the top down, ending with
the diagonal.  The crossings get the kernels `T`, those of `crossingKernel` unless others are given.

See more: cautis-kamnitzer-knot-homology-derived p.16
See more: cautis-kamnitzer-knot-homology-derived p.17
Convention: T l is the kernel of type l+1, by default crossingKernel; the straight diagram gives the diagonal; all Y_k sit in one space with blocks of length N, at least the width of the diagram (else the value is zero); w as for capKernel. If all T l are bounded and coherent, so is the value. -/
def composedKernel
    (T : ∀ (_ : Fin 4) (a : ℕ) (ha₂ : a + 2 ≤ N) (_ : Fin (a + 1)),
      DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules :=
        fun l _ ha₂ i => crossingKernel w ha₂ l i)
    (D : TangleDiagram u v) (hv : v.length ≤ N) (hu : u.length ≤ N) :
    DerivedCategory ((chartDiagram hv 2 w).prod (chartDiagram hu 2 w)).Modules :=
  D.evaluate (K := fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules)
    (fun _ ha _ => (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha 2 w))
    (fun {_ b _} Q P ha hc =>
      if hb : b ≤ N then
        letI := wordOrder b
        ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj
          (Q hb hc)).obj (P ha hb)
      else 0)
    (fun _ i ha ha₂ => capKernel w ha ha₂ i)
    (fun _ i ha₂ ha => cupKernel w ha₂ ha i)
    (fun l a i ha₂ _ => T l a ha₂ i) hv hu

/-- **The kernel `Ψ` of a tangle diagram** with `v` on top and `u` at the bottom, on
`Y_{|v|} × Y_{|u|}`: the composite with the kernels of the four types of crossings.

See more: cautis-kamnitzer-knot-homology-derived p.17
See more: cautis-kamnitzer-knot-homology-derived p.16
Convention: the value is the kernel, a bounded complex of coherent sheaves, not its functor; blocks of length N, at least the width of the diagram (else the value is zero); z has weight 2, e₁ and f₁ have weights w; {k} raises weights by k. The source's action and twist, both signs reversed, are w = ![2, 2]. -/
def tangleKernel (D : TangleDiagram u v) (N : ℕ) (hv : v.length ≤ N) (hu : u.length ≤ N) :
    DerivedCategory ((chartDiagram hv 2 w).prod (chartDiagram hu 2 w)).Modules :=
  composedKernel w (D := D) (hv := hv) (hu := hu)

/-- **The bigraded cohomology of an object on the point `Y_0 × Y_0`**: the part of weight `j` of
its cohomology in degree `i`.  At the kernel of a diagram of a link it is the bigraded space
`H^{i,j}` of that link.

Any action on the ambient space is allowed.  For the source's own action, `d = -2` and
`w = ![-2, -2]`, this is the source's part `(i, j)`.  The kernels above have the signs of weights
and twists reversed, so at the kernel of a diagram for `w = ![2, 2]` it is the source's part
`(i, -j)`.

See more: cautis-kamnitzer-knot-homology-derived p.17
Convention: the functor's value at C in D(Y_0) is the kernel itself, an object on the point Y_0 × Y_0; for the source's action, d = -2 and w = ![-2, -2], this is its part (i, j); tangleKernel has weights and twists with reversed signs, so at w = ![2, 2] the part (i, j) here is the source's part (i, -j). -/
def bigradedCohomology {d : ℤ}
    (K : DerivedCategory
      ((chartDiagram (Nat.zero_le N) d w).prod (chartDiagram (Nat.zero_le N) d w)).Modules)
    (i j : ℤ) : ModuleCat.{0} ℂ :=
  ((DerivedCategory.homologyFunctor
      ((chartDiagram (Nat.zero_le N) d w).prod (chartDiagram (Nat.zero_le N) d w)).Modules i).obj
    K).obj.obj ⟨(⟨Finset.univ, Finset.univ_nonempty⟩, ⟨Finset.univ, Finset.univ_nonempty⟩), j⟩

end CautisKamnitzer

end
