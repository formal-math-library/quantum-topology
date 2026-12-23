import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The cup product of cochains on a simplicial set

For a simplicial set `S` and a module `A` over a commutative ring `R`, an `n`-cochain of `S`
with values in `A` is a function `S _⦋n⦌ → A` on the `n`-simplices.  No new type is introduced
for cochains: they are functions, with the pointwise module structure.  The singular cochains of
a topological space `X` are the cochains of its singular simplicial set
`TopCat.toSSet.obj (TopCat.of X)`.

## Main definition

* `AlgebraicTopology.cochainCup m p q`: the cup product of a `p`-cochain and a `q`-cochain with
  respect to a bilinear pairing `m` of the coefficient modules, by the front face and back face
  formula of Alexander and Whitney.

The induced product on singular cohomology is `AlgebraicTopology.cupProductB`, in
`Canon.AlgebraicTopology.CupProduct`.
-/

universe u v v' v'' w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

/-- The inclusion of the front `p`-face into the `n`-simplex, as a morphism `⦋p⦌ ⟶ ⦋n⦌` of the
simplex category: the vertex `i` goes to the vertex `i` (to the last vertex `n` if `i > n`, which
does not happen when `p ≤ n`). -/
def frontFace (p n : ℕ) : ⦋p⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    ⟨fun i => ⟨min i.val n, Nat.lt_succ_of_le (min_le_right _ _)⟩, fun _ _ hij =>
      min_le_min_right n hij⟩

/-- The inclusion of the back `q`-face into the `n`-simplex, as a morphism `⦋q⦌ ⟶ ⦋n⦌` of the
simplex category: the vertex `i` goes to the vertex `n - (q - i)`, so that the last vertex goes
to the last vertex and, when `q ≤ n`, the vertex `i` goes to `n - q + i`. -/
def backFace (q n : ℕ) : ⦋q⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    ⟨fun i => ⟨n - (q - i.val), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, fun _ _ hij =>
      Nat.sub_le_sub_left (Nat.sub_le_sub_left hij _) _⟩

variable {R : Type w} [CommRing R] {S : SSet.{u}}
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-- The **cup product of cochains** on a simplicial set, with respect to a bilinear pairing
`m : A →ₗ[R] B →ₗ[R] C` of the coefficient modules: for a `p`-cochain `φ`, a `q`-cochain `ψ` and
a `(p + q)`-simplex `s`, the value `(φ ⌣ ψ)(s)` is `m` applied to the value of `φ` on the front
`p`-face of `s` (its first `p + 1` vertices) and the value of `ψ` on the back `q`-face of `s`
(its last `q + 1` vertices).  For a ring of coefficients take `m = LinearMap.mul R R`.  The
singular cochains of a space `X` are the case `S = TopCat.toSSet.obj (TopCat.of X)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.78.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §81.2, Definition; Rognes, Lecture Notes on
Algebraic Topology II (2012), 4.3; Pizzi–Salvatore, On the multisimplicial cup product,
arXiv:2012.02060
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.77.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §81.2, Definition; Rognes, Lecture Notes on
Algebraic Topology II (2012), 4.3; Pizzi–Salvatore, On the multisimplicial cup product,
arXiv:2012.02060
Convention: stated for the cochains of any simplicial set, singular cochains being the case of the singular simplicial set; coefficients in three modules with a bilinear pairing, a ring being the case of its multiplication. -/
def cochainCup (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ) :
    (S _⦋p⦌ → A) →ₗ[R] (S _⦋q⦌ → B) →ₗ[R] (S _⦋p + q⦌ → C) :=
  LinearMap.mk₂ R
    (fun φ ψ s => m (φ (S.map (frontFace p (p + q)).op s)) (ψ (S.map (backFace q (p + q)).op s)))
    (fun φ φ' ψ => by funext s; simp)
    (fun r φ ψ => by funext s; simp)
    (fun φ ψ ψ' => by funext s; simp)
    (fun r φ ψ => by funext s; simp)

end AlgebraicTopology
