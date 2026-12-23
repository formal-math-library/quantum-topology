import Mathlib.Computability.Encoding
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Nat


namespace Computability.Encoding

variable {α β Γ : Type*}

/-- The decoder of `listOf`: it reads a word over `Option Γ` letter by letter, keeping the
letters of the entry being read (in reverse) and decoding that entry at each separator `none`. A
word that does not end with a separator, or holds an entry that `e` does not decode, gives
`none`. -/
def listDecodeAux (e : Encoding α Γ) : List Γ → List (Option Γ) → Option (List α)
  | [], [] => some []
  | _ :: _, [] => none
  | acc, some g :: s => listDecodeAux e (g :: acc) s
  | acc, none :: s => do
      let x ← e.decode acc.reverse
      let l ← listDecodeAux e [] s
      pure (x :: l)

/-- The encoding of lists from an encoding `e` of their entries: the codes of the entries in
their order, each closed by the separator `none`. -/
def listOf (e : Encoding α Γ) : Encoding (List α) (Option Γ) where
  encode l := l.flatMap fun x => (e.encode x).map some ++ [none]
  decode := listDecodeAux e []
  decode_encode l := by
    have aux : ∀ (w acc : List Γ) (r : List (Option Γ)),
        listDecodeAux e acc (w.map some ++ r) = listDecodeAux e (w.reverse ++ acc) r := by
      intro w
      induction w with
      | nil => intro acc r; rfl
      | cons g w ih =>
        intro acc r
        simp only [List.map_cons, List.cons_append, listDecodeAux, ih, List.reverse_cons,
          List.append_assoc, List.nil_append]
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, List.append_assoc, aux, List.singleton_append]
      simp only [List.append_nil, listDecodeAux, List.reverse_reverse, decode_encode, ih,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some]

/-- The encoding carried along a bijection `f : α ≃ β`: `y` is written as `f.symm y`. -/
def congr (e : Encoding α Γ) (f : α ≃ β) : Encoding β Γ where
  encode y := e.encode (f.symm y)
  decode s := (e.decode s).map f
  decode_encode y := by simp only [decode_encode, Option.map_some, Equiv.apply_symm_apply]

/-- The encoding of the sequences of length `n`: the list of the `n` terms, by `listOf`. A
word that codes a list of another length decodes to `none`. -/
def finVec (e : Encoding α Γ) (n : ℕ) : Encoding (Fin n → α) (Option Γ) where
  encode v := e.listOf.encode (List.ofFn v)
  decode s := (e.listOf.decode s).bind fun l =>
    if h : l.length = n then some fun i => l.get (i.cast h.symm) else none
  decode_encode v := by
    simp only [decode_encode, List.get_eq_getElem, Fin.val_cast, Option.bind_some,
      List.length_ofFn, ↓reduceDIte, List.getElem_ofFn, Fin.eta]

/-- The encoding of the `m × n` matrices: the sequence of the `m * n` entries, row after row,
the entry `(i, j)` at the place `i * n + j`. -/
def matrix (e : Encoding α Γ) (m n : ℕ) : Encoding (Matrix (Fin m) (Fin n) α) (Option Γ) :=
  (e.finVec (m * n)).congr <|
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl α)).trans
      ((Equiv.curry _ _ _).trans Matrix.of)

end Computability.Encoding

open Computability

namespace Module.Basis

variable {F V W Γ : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  [Module F W] {m n : ℕ}

/-- The code of a space with a basis of `n` vectors: its dimension `n` in unary, the word of
`n` letters `true`. -/
def encodeSpace (_b : Basis (Fin n) F V) : List Bool :=
  unaryEncodingNat.encode n

/-- The encoding of the vectors of a space `V` with a basis `b` of `n` vectors, from an
encoding `eF` of the field: a vector is written as the sequence of its `n` coordinates in `b`, in
the order of `b`, each coordinate in the code `eF`.

See more: lenstra-algorithms-ant-bams p.7
Convention: the space is given with a basis, and the sequence of coordinates is one word over the alphabet enlarged by a letter `none`, which closes each coordinate. -/
noncomputable def encoding (eF : Encoding F Γ) (b : Basis (Fin n) F V) : Encoding V (Option Γ) :=
  (eF.finVec n).congr b.equivFun.symm.toEquiv

/-- The encoding of the linear maps from a space `V` with a basis `b` of `n` vectors to a
space `W` with a basis `c` of `m` vectors: a map is written as its `m × n` matrix in these bases
(the column `j` holds the coordinates of the image of `b j`), each entry in the code `eF`.

See more: lenstra-algorithms-ant-bams p.7
Convention: the spaces are given with bases, and the matrix is one word, its entries row after row, each closed by the added letter `none`. -/
noncomputable def linearMapEncoding (eF : Encoding F Γ) (b : Basis (Fin n) F V)
    (c : Basis (Fin m) F W) : Encoding (V →ₗ[F] W) (Option Γ) :=
  (eF.matrix m n).congr (LinearMap.toMatrix b c).symm.toEquiv

end Module.Basis

namespace Submodule

variable {F V Γ : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

noncomputable def ofSpanningCode (eF : Encoding F Γ) (b : Module.Basis (Fin n) F V)
    (s : List (Option (Option Γ))) : Option (Submodule F V) :=
  ((b.encoding eF).listOf.decode s).map fun l => span F {x | x ∈ l}

open scoped Classical in
noncomputable def ofBasisCode (eF : Encoding F Γ) (b : Module.Basis (Fin n) F V)
    (s : List (Option (Option Γ))) : Option (Submodule F V) :=
  ((b.encoding eF).listOf.decode s).bind fun l =>
    if LinearIndependent F l.get then some (span F {x | x ∈ l}) else none

noncomputable def ofKernelCode (eF : Encoding F Γ) (b : Module.Basis (Fin n) F V)
    (s : List (Option (Option Γ))) : Option (Submodule F V) :=
  ((eF.finVec n).listOf.decode s).map fun rows =>
    LinearMap.ker ((Matrix.of fun i => rows.get i).mulVecLin ∘ₗ b.equivFun.toLinearMap)

end Submodule

abbrev ZModPi (d : List ℕ) : Type := (i : Fin d.length) → ZMod (d.get i)

def Computability.encodingIntBool : Encoding ℤ Bool :=
  encodingNatBool.congr Equiv.intEquivNat.symm

def Computability.encodingFGAddCommGroup : Encoding (List ℕ) (Option Bool) :=
  encodingNatBool.listOf

namespace ZModPi

def ofInts (d : List ℕ) : (Fin d.length → ℤ) →+ ZModPi d :=
  AddMonoidHom.mk' (fun a i => (a i : ZMod (d.get i))) fun a b => by
    funext i; simp only [List.get_eq_getElem, Pi.add_apply, Int.cast_add]

def ofCode (d : List ℕ) (s : List (Option Bool)) : Option (ZModPi d) :=
  ((encodingIntBool.finVec d.length).decode s).map (ofInts d)

end ZModPi
