import Canon.Cluster.Scattering.ClassicalConsistent
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Sum

/-!
# Fixed data with principal coefficients

Gross, Hacking, Keel and Kontsevich attach to fixed data `Γ` and a seed the fixed data `Γ_prin`
with the lattice `Ñ = N ⊕ M°`, for which the Injectivity Assumption always holds: the scattering
diagram of `A_prin` is that of `Γ_prin`.

## Main definition

* `Cluster.principalCoefficientMatrix`: the matrix of `Γ_prin` in the coordinates of
  `Cluster.Wall`.
-/

namespace Cluster

variable {ι : Type*} {ex : Finset ι}

/-- The exchangeable indices of `Γ_prin`, in the first copy of `ι`, have an underlying index in
`ex`. -/
theorem elim_mem_of_mem_map_inl (j : (ex.map Function.Embedding.inl : Finset (ι ⊕ ι))) :
    Sum.elim id id (j : ι ⊕ ι) ∈ ex := by
  obtain ⟨i, hi, hij⟩ := Finset.mem_map.1 j.2
  rw [← hij]
  exact hi

variable [Fintype ι] [DecidableEq ι]

/-- The matrix of the **fixed data with principal coefficients** `Γ_prin` of fixed data `Γ` with
the matrix `B` and the multipliers `d`, for the seed `((e i, 0), (0, f i))`. Its indices are two
copies of those of `Γ`, with the multipliers `d` on both, and its exchangeable ones are those of
`Γ` in the first copy. The form of `Ñ = N ⊕ M°` pairs `(e j, 0)` with `(e i, 0)` to `{e j, e i}`
and with `(0, f i)` to `⟨e j, f i⟩`, which is `1 / d j` for `i = j` and `0` otherwise. So in the
first copy the rows are those of `B`, and the row of `i` in the second copy is `D / d i` times
the `i`-th row of the identity, where `D` is the lcm of the multipliers.

See more: ghkk-canonical-bases-cluster p.113
Convention: the coordinates of `Cluster.Wall`, so an entry is `D` times a value of the form; `D` is the same for `d` and for its two copies; only the columns of exchangeable indices are recorded. -/
def principalCoefficientMatrix (B : Matrix ι ex ℤ) (d : ι → ℕ+) :
    Matrix (ι ⊕ ι) (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) ℤ :=
  Matrix.of fun i j => Sum.elim
    (fun a => B a ⟨Sum.elim id id (j : ι ⊕ ι), elim_mem_of_mem_map_inl j⟩)
    (fun a => if a = Sum.elim id id (j : ι ⊕ ι) then ((multiplierLcm d / d a : ℕ) : ℤ) else 0) i

end Cluster
