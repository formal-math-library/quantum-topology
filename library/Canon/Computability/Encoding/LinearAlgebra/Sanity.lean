import Canon.Computability.Encoding.LinearAlgebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tests for the encodings of vector spaces, vectors and linear maps

The field of the examples is the prime field `ZMod 3`, its elements written in binary
(`zmod`). A space of dimension `n` is the unary word of length `n`; a vector is the list of its
`n` coordinates; a linear map is the list of the `m * n` entries of its matrix, row after row.
-/

namespace Computability.Encoding.Sanity

open Computability Module

/-- The binary encoding of `ZMod p` for `p ≠ 0`: a residue is written as its least nonnegative
representative, in binary with the lowest digit first. -/
def zmod (p : ℕ) [NeZero p] : Encoding (ZMod p) Bool where
  encode x := encodingNatBool.encode x.val
  decode s := (encodingNatBool.decode s).map Nat.cast
  decode_encode x := by
    simp only [Encoding.decode_encode, Option.map_some, ZMod.natCast_zmod_val]

/-- The encoding of `ZMod p` for `p ≠ 0` by sequences of nonnegative integers: a residue is the
one-term sequence of its least nonnegative representative. -/
def zmodNat (p : ℕ) [NeZero p] : Encoding (ZMod p) ℕ where
  encode x := [x.val]
  decode s := match s with
    | [k] => some (k : ZMod p)
    | _ => none
  decode_encode x := by
    simp only [ZMod.natCast_zmod_val]

/-- In `ZMod 3`, zero is the empty word. -/
theorem zmod_encode_zero : (zmod 3).encode 0 = [] := by decide

/-- In `ZMod 3`, one is the word `1`. -/
theorem zmod_encode_one : (zmod 3).encode 1 = [true] := by decide

/-- In `ZMod 3`, two is the word `01`, lowest digit first. -/
theorem zmod_encode_two : (zmod 3).encode 2 = [false, true] := by decide

section General

variable {F V W Γ : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  [Module F W] {m n : ℕ}

/-! ### The space itself: its dimension in unary -/

/-- A space with a basis of `n` vectors is written as `n` ones. -/
theorem encodeSpace_eq_replicate (b : Basis (Fin n) F V) :
    b.encodeSpace = List.replicate n true := by
  have h : ∀ k : ℕ, unaryEncodeNat k = List.replicate k true := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [unaryEncodeNat, ih, List.replicate_succ]
  exact h n

/-- The unary word of a space has length its dimension. -/
theorem encodeSpace_length (b : Basis (Fin n) F V) : b.encodeSpace.length = n := by
  rw [encodeSpace_eq_replicate, List.length_replicate]

/-! ### Vectors -/

/-- The code of a vector is the list of the codes of its `n` coordinates in the basis, in their
order, each closed by the separator `none`. -/
theorem encoding_encode (eF : Encoding F Γ) (b : Basis (Fin n) F V) (v : V) :
    (b.encoding eF).encode v =
      (List.ofFn fun i => (eF.encode (b.repr v i)).map some ++ [none]).flatten := by
  simp [Basis.encoding, Encoding.congr, Encoding.finVec, Encoding.listOf, List.flatMap_def,
    List.map_ofFn, Function.comp_def]

/-- The code of a vector of a space of dimension `n` holds exactly `n` separators: it is a
sequence of `n` field elements. -/
theorem encoding_count_none [DecidableEq Γ] (eF : Encoding F Γ) (b : Basis (Fin n) F V)
    (v : V) : ((b.encoding eF).encode v).count none = n := by
  rw [encoding_encode]
  simp [List.count_flatten, Function.comp_def, List.map_ofFn, List.count_eq_zero_of_not_mem]

/-- The code of a vector is at least as long as the dimension. -/
theorem encoding_length_ge [DecidableEq Γ] (eF : Encoding F Γ) (b : Basis (Fin n) F V)
    (v : V) : n ≤ ((b.encoding eF).encode v).length := by
  conv_lhs => rw [← encoding_count_none eF b v]
  exact List.count_le_length

/-- The code of the `i`-th basis vector lists the codes of `0` and, at the place `i`, of `1`. -/
theorem encoding_encode_basis (eF : Encoding F Γ) (b : Basis (Fin n) F V) (i : Fin n) :
    (b.encoding eF).encode (b i) =
      (List.ofFn fun j => (eF.encode (if j = i then 1 else 0)).map some ++ [none]).flatten := by
  rw [encoding_encode]
  congr 2
  funext j
  rw [Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

/-- A word decodes to the vector whose coordinates are the decoded entries. -/
theorem encoding_decode_encode (eF : Encoding F Γ) (b : Basis (Fin n) F V) (v : V) :
    (b.encoding eF).decode
      (List.ofFn fun i => (eF.encode (b.repr v i)).map some ++ [none]).flatten = some v := by
  rw [← encoding_encode, Encoding.decode_encode]

/-! ### Linear maps -/

/-- The code of a linear map from a space of dimension `n` to one of dimension `m` is the list
of the `m * n` entries of its matrix in the two bases, row after row: the place `i * n + j`
holds the `c i`-coordinate of the image of `b j`. -/
theorem linearMapEncoding_encode (eF : Encoding F Γ) (b : Basis (Fin n) F V)
    (c : Basis (Fin m) F W) (f : V →ₗ[F] W) :
    (b.linearMapEncoding eF c).encode f =
      (List.ofFn fun k : Fin (m * n) =>
        (eF.encode (c.repr (f (b (finProdFinEquiv.symm k).2)) (finProdFinEquiv.symm k).1)).map
          some ++ [none]).flatten := by
  simp [Basis.linearMapEncoding, Encoding.matrix, Encoding.congr, Encoding.finVec,
    Encoding.listOf, List.flatMap_def, List.map_ofFn, Function.comp_def, LinearMap.toMatrix_apply]

/-- The code of a linear map holds exactly `m * n` separators: it is a matrix of `m * n`
entries. -/
theorem linearMapEncoding_count_none [DecidableEq Γ] (eF : Encoding F Γ)
    (b : Basis (Fin n) F V) (c : Basis (Fin m) F W) (f : V →ₗ[F] W) :
    ((b.linearMapEncoding eF c).encode f).count none = m * n := by
  rw [linearMapEncoding_encode]
  simp [List.count_flatten, Function.comp_def, List.map_ofFn, List.count_eq_zero_of_not_mem]

end General

/-! ### Values over `ZMod 3` -/

/-- The plane over `ZMod 3` is written `11`. -/
theorem encodeSpace_plane : (Pi.basisFun (ZMod 3) (Fin 2)).encodeSpace = [true, true] := by
  rw [encodeSpace_eq_replicate]
  rfl

/-- The vector `(1, 2)` of the plane over `ZMod 3` is written `1 | 01 |`. -/
theorem encoding_encode_one_two :
    ((Pi.basisFun (ZMod 3) (Fin 2)).encoding (zmod 3)).encode ![1, 2] =
      [some true, none, some false, some true, none] := by
  rw [encoding_encode]
  simp [List.ofFn_succ]
  decide

/-- The vector `(2, 1)` has another code than `(1, 2)`: the coordinates come in their order. -/
theorem encoding_encode_two_one :
    ((Pi.basisFun (ZMod 3) (Fin 2)).encoding (zmod 3)).encode ![2, 1] =
      [some false, some true, none, some true, none] := by
  rw [encoding_encode]
  simp [List.ofFn_succ]
  decide

/-- The word `1 | 01 |` decodes to the vector `(1, 2)`. -/
theorem encoding_decode_one_two :
    ((Pi.basisFun (ZMod 3) (Fin 2)).encoding (zmod 3)).decode
      [some true, none, some false, some true, none] = some ![1, 2] := by
  rw [← encoding_encode_one_two, Encoding.decode_encode]

/-- With the elements of `ZMod 3` written as nonnegative integers, the vector `(1, 2)` of the
plane is the sequence `1, 2`, each term closed by a separator. -/
theorem encoding_encode_one_two_nat :
    ((Pi.basisFun (ZMod 3) (Fin 2)).encoding (zmodNat 3)).encode ![1, 2] =
      [some 1, none, some 2, none] := by
  rw [encoding_encode]
  simp [List.ofFn_succ]
  decide

/-- A word with a single entry is the code of no vector of the plane. -/
theorem encoding_decode_short :
    ((Pi.basisFun (ZMod 3) (Fin 2)).encoding (zmod 3)).decode [some true, none] = none := by
  decide

/-- A word with three entries is the code of no vector of the plane: a list longer than the
dimension is rejected, not cut. -/
theorem encoding_decode_long :
    ((Pi.basisFun (ZMod 3) (Fin 2)).encoding (zmod 3)).decode
      [some true, none, some true, none, some true, none] = none := by
  decide

/-- A word whose last entry is not closed by the separator is the code of no vector: `1 | 01 | 1`
is not read as `1 | 01 |`. -/
theorem encoding_decode_unclosed :
    ((Pi.basisFun (ZMod 3) (Fin 2)).encoding (zmod 3)).decode
      [some true, none, some false, some true, none, some true] = none := by
  decide

/-- The linear map `(x, y) ↦ x + 2 y` from the plane to the line over `ZMod 3` has the matrix
with the single row `(1, 2)`, written `1 | 01 |`. -/
theorem linearMapEncoding_encode_row :
    ((Pi.basisFun (ZMod 3) (Fin 2)).linearMapEncoding (zmod 3)
        (Pi.basisFun (ZMod 3) (Fin 1))).encode
      (Matrix.mulVecLin !![1, 2]) = [some true, none, some false, some true, none] := by
  rw [linearMapEncoding_encode]
  simp [List.ofFn_succ, finProdFinEquiv, Fin.divNat, Fin.modNat]
  decide

/-- The linear map `(x, y) ↦ (y, 0)` of the plane over `ZMod 3` has the matrix with rows `(0, 1)`
and `(0, 0)`; its code `| 1 | | |` lists the first row first. The transposed matrix would give
`| | 1 | |`. -/
theorem linearMapEncoding_encode_shift :
    ((Pi.basisFun (ZMod 3) (Fin 2)).linearMapEncoding (zmod 3)
        (Pi.basisFun (ZMod 3) (Fin 2))).encode
      (Matrix.mulVecLin !![0, 1; 0, 0]) = [none, some true, none, none, none] := by
  rw [linearMapEncoding_encode]
  simp [List.ofFn_succ, finProdFinEquiv, Fin.divNat, Fin.modNat]
  decide

/-- With the elements of `ZMod 3` written as nonnegative integers, the linear map
`(x, y) ↦ (x + 2 y, y)` of the plane is the sequence `1, 2, 0, 1` of the entries of its matrix,
the first row first. -/
theorem linearMapEncoding_encode_shear_nat :
    ((Pi.basisFun (ZMod 3) (Fin 2)).linearMapEncoding (zmodNat 3)
        (Pi.basisFun (ZMod 3) (Fin 2))).encode
      (Matrix.mulVecLin !![1, 2; 0, 1]) =
        [some 1, none, some 2, none, some 0, none, some 1, none] := by
  rw [linearMapEncoding_encode]
  simp [List.ofFn_succ, finProdFinEquiv, Fin.divNat, Fin.modNat]
  decide

/-- The identity of the plane over `ZMod 3` is written as the identity matrix `1 | | | 1 |`. -/
theorem linearMapEncoding_encode_id :
    ((Pi.basisFun (ZMod 3) (Fin 2)).linearMapEncoding (zmod 3)
        (Pi.basisFun (ZMod 3) (Fin 2))).encode LinearMap.id =
      [some true, none, none, none, some true, none] := by
  rw [linearMapEncoding_encode]
  simp [List.ofFn_succ, finProdFinEquiv, Fin.divNat, Fin.modNat, Pi.single_apply]
  decide

end Computability.Encoding.Sanity
