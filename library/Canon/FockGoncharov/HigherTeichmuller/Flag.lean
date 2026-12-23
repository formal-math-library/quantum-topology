/-
Complete flags, generic triples of flags, and their vertex and edge functions.
-/
import Canon.Skein.Teichmuller.Higher.Coordinates

/-!
# Flags and their coordinates

The complete flags of `K^m` are the cosets of the upper triangular subgroup of `GL_m(K)`, the
class of `g` being the flag spanned successively by the columns of `g`.  Scalars act trivially, so
`PGL_m(K)` acts on them.  The minors `Δ_{a,b,c}` of representing frames give, in ratios that do
not depend on the frames, the invariants of three and of four flags.

## Main definitions

* `FockGoncharov.Flag K m`: the complete flags of `K^m`, with the action of `PGL_m(K)`.
* `FockGoncharov.IsGenericTriple F`: three flags are in generic position.
* `FockGoncharov.vertexCoordinate F a`: the vertex function of three flags.
* `FockGoncharov.edgeCoordinate F a`: the edge function of four flags.
-/

open scoped MatrixGroups
open Matrix HigherTeichmuller

namespace FockGoncharov

/-- The **space of complete flags** of `K^m`, as the quotient of `GL_m(K)` by the upper triangular
matrices: the class of `g` is the flag spanned successively by the columns of `g`.

See more: fock-goncharov-moduli-local-systems p.8
Convention: a flag is the left coset of a matrix whose leading columns span its subspaces; this is the flag variety of PGL_m on K-points. -/
abbrev Flag (K : Type*) [Field K] (m : ℕ) : Type _ :=
  GL (Fin m) K ⧸ borelUpper m K

variable {K : Type*} [Field K] {m : ℕ}

/-- Scalar matrices fix every flag, so the action on flags is one of `PGL_m(K)`. -/
instance instMulActionFlag : MulAction (ProjGenLinGroup (Fin m) K) (Flag K m) :=
  ProjGenLinGroup.mulActionOfGL fun u F => by
    induction F using QuotientGroup.induction_on with
    | H g =>
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      have hc : GeneralLinearGroup.scalar (Fin m) u * g = g * GeneralLinearGroup.scalar (Fin m) u :=
        (Subgroup.mem_center_iff.1
          (GeneralLinearGroup.center_eq_range_scalar (n := Fin m) (R := K) ▸ ⟨u, rfl⟩) g).symm
      rw [smul_eq_mul, hc, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      refine (borelUpper m K).inv_mem ?_
      show (GeneralLinearGroup.scalar (Fin m) u : Matrix (Fin m) (Fin m) K).BlockTriangular id
      exact blockTriangular_diagonal _

/-- A frame of a flag: vectors whose first `a` span its `a`-dimensional member. -/
noncomputable def flagFrame (F : Flag K m) : Fin m → Fin m → K :=
  ((Quotient.out F : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ

/-- Three flags `X, Y, Z` are in **generic position** when, for all `a + b + c = m`, the first `a`
vectors of a frame of `X`, the first `b` of one of `Y` and the first `c` of one of `Z` form a
basis: `Δ_{a,b,c}(X, Y, Z) ≠ 0`.

See more: fock-goncharov-moduli-local-systems p.133
Convention: a, b, c may vanish, so that any two of the flags are opposite; it is the locus where the vertex and edge functions have neither zero nor pole; for m = 3 the triples of p. 136, with triple ratio other than -1, are those among them whose lines are not concurrent. -/
def IsGenericTriple (F : Fin 3 → Flag K m) : Prop :=
  ∀ a : Fin 3 → ℕ, ∑ i, a i = m → wedgeMinor (fun i => flagFrame (F i)) a ≠ 0

/-- The **vertex function** `X_{a,b,c}(X, Y, Z)` of three flags: the product of the minors
`Δ_{a-1,b+1,c} Δ_{a,b-1,c+1} Δ_{a+1,b,c-1}` over that of `Δ_{a+1,b-1,c} Δ_{a,b+1,c-1}
Δ_{a-1,b,c+1}`, computed on frames.  For `m = 3` it is the triple ratio.

See more: fock-goncharov-moduli-local-systems p.133
Convention: it is meant for a + b + c = m with a, b, c positive and flags in generic position; a zero denominator gives 0. -/
noncomputable def vertexCoordinate (F : Fin 3 → Flag K m) (a : Fin 3 → ℕ) : K :=
  vertexXRatio (fun i => flagFrame (F i)) a

/-- The **edge function** `X_{a,b}(X, Y, Z, T)` with `b = m - a` of four flags at the corners of
two triangles `XYZ` and `XZT`, met along `XZ`:
`Δ_{a,b-1,1}(X,Z,T) Δ_{a-1,1,b}(X,Y,Z)` over `Δ_{a-1,b,1}(X,Z,T) Δ_{a,1,b-1}(X,Y,Z)`, computed on
frames.  For `m = 2` it is the cross-ratio of four lines.

See more: fock-goncharov-moduli-local-systems p.134
Convention: it is meant for 0 < a < m and two generic triples; a zero denominator gives 0. -/
noncomputable def edgeCoordinate (F : Fin 4 → Flag K m) (a : ℕ) : K :=
  edgeXRatio (fun i => flagFrame (F i)) a (m - a)

end FockGoncharov
