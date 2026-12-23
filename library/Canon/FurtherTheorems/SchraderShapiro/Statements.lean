/-
Explicit formulas for the cluster realisation of the quantum group of `sl_(n+1)`: statements.
-/
import Canon.FurtherTheorems.SchraderShapiro
import Canon.QuantumGroup.BorelDouble
import Canon.QuantumGroup.ClusterRealisation.UniversalRMatrix

/-!
# Explicit formulas for the cluster realisation: statements

* `FurtherTheorems.SchraderShapiro.exists_embedding_eq_path_products`: the embedding of the Drinfeld
  double in the quantum torus `D_n` by products along the paths of the `D_n`-quiver, which are
  cluster variables.
* `FurtherTheorems.SchraderShapiro.quasiRMatrix_eq_prod_path_products`: the quasi R-matrix as an
  ordered product of quantum dilogarithms of such products.
-/

open QuantumGroup QuantumGroup.ClusterRealisation TensorProduct

namespace FurtherTheorems.SchraderShapiro

/-- **The Schrader–Shapiro embedding by explicit formulas.**  Let `k` be a field with an element `I`
of square `-1`, let `v ∈ k` be no root of unity and `q = v ^ 2`.  Let `D_n` be the quantum torus of
the `D_n`-quiver, the amalgamation of the quivers of the two triangles of the once punctured disc
with two marked points on its boundary.  Its vertices are the `V_(i, r)` and `Λ_(i, r)` with
`1 ≤ i ≤ n` and `-i ≤ r ≤ i`, and `θ i = n + 1 - i`.  There is an injective algebra homomorphism `ι`
from the Drinfeld double `D_q(𝔟)` of `sl_(n+1)` to `D_n` with these values for `i = 1, …, n`:

* `ι (E i) = I ∑_r q ^ (i + r) V_(i, -i) V_(i, 1-i) ⋯ V_(i, r)`, the sum over `-i ≤ r ≤ i - 1`;
* `ι (K i) = q ^ (2 i) V_(i, -i) ⋯ V_(i, i)`;
* `ι (F (θ i)) = I ∑_r q ^ (i + r) Λ_(i, -i) Λ_(i, 1-i) ⋯ Λ_(i, r)`, the sum over `-i ≤ r ≤ i - 1`;
* `ι (K' (θ i)) = q ^ (2 i) Λ_(i, -i) ⋯ Λ_(i, i)`.

Equivalently, `ι (E i)` is `I` times the cluster `X`-variable at `V_(i, -i)` after the mutations at
`V_(i, i-1), …, V_(i, 1-i)`, and `ι (F (θ i))` is `I` times the one at `Λ_(i, -i)` after the
mutations at `Λ_(i, i-1), …, Λ_(i, 1-i)`, made in the order of these lists.

Below, `i` is counted from `0`, the lists `V i` and `Λ i` consist of the vertices `V_(i, r)` and
`Λ_(i, r)` with `r` from `-i` to `i`, and `X l` is the product of the variables of the vertices in
the list `l`, from left to right.

Catalogue: qt-thm-w-part-schrader-shapiro-cluster-uq-1
See more: schrader-shapiro-cluster-realization-u p.13
Convention: `E i`, `F i` are the generators of p.9, `[E i, F i] = (q - q⁻¹) (K i - K' i)`, which p.13 prints with and without hats; `k` is any field with a `√(-1)` and `q` any square in `k` that is no root of unity, where p.9 has a formal `q`. -/
theorem exists_embedding_eq_path_products {k : Type*} [Field k] (v : kˣ) (hv : ¬ IsOfFinOrder v)
    (I : k) (hI : I * I = -1) (n : ℕ) :
    let q : k := ((v ^ 2 : kˣ) : k)
    let V (i : Fin n) : List (DiscVertex n) := List.ofFn (pathVertex false i)
    let Λ (i : Fin n) : List (DiscVertex n) := List.ofFn (pathVertex true i)
    let X (l : List (DiscVertex n)) : DiscTorus k v n :=
      (l.map fun a => DiscTorus.monomial v (Pi.single a 1)).prod
    ∃ ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n, Function.Injective ι ∧
      (∀ i : Fin n,
        ι (BorelDouble.E k _ n i) =
          I • ∑ j ∈ Finset.range (2 * (i + 1)), q ^ j • X ((V i).take (j + 1)) ∧
        ι (BorelDouble.K k _ n i) = q ^ (2 * ((i : ℕ) + 1)) • X (V i) ∧
        ι (BorelDouble.F k _ n i.rev) =
          I • ∑ j ∈ Finset.range (2 * (i + 1)), q ^ j • X ((Λ i).take (j + 1)) ∧
        ι (BorelDouble.K' k _ n i.rev) = q ^ (2 * ((i : ℕ) + 1)) • X (Λ i)) ∧
      ∀ i : Fin n,
        ι (BorelDouble.E k _ n i) /ₒ 1 =
          I • clusterVariable v (V i).tail.dropLast.reverse (pathVertex false i 0) ∧
        ι (BorelDouble.F k _ n i.rev) /ₒ 1 =
          I • clusterVariable v (Λ i).tail.dropLast.reverse (pathVertex true i 0) := sorry

/-- **The quasi R-matrix as an ordered product of quantum dilogarithms.**  Let `k` be a field with
an element `I` of square `-1`, let `v ∈ k` be no root of unity, `q = v ^ 2` and `θ j = n + 1 - j`.
For `1 ≤ j ≤ n` and `-j ≤ i < j` put `w_j^i = I q ^ (j + i) V_(j, -j) ⋯ V_(j, i)` and
`m_j^i = I q ^ (j + i) Λ_(j, -j) ⋯ Λ_(j, i)` in the quantum torus `D_n` of the `D_n`-quiver.  Under
`ι ⊗ ι`, for the Schrader–Shapiro embedding `ι` of `D_q(𝔟)` in `D_n`, the quasi R-matrix of
`U_q(sl_(n+1))` becomes the product

`∏_(k=1)^n ∏_(j=1)^(θ k) ∏_(i=-j)^(j-1) ψ(w_j^i ⊗ m_(θ j)^(k - θ j - 1)) ·`
`∏_(k=1)^n ∏_(j=θ k)^n ∏_(i=-θ j)^(θ j - 1) ψ(w_(θ j)^i ⊗ m_j^(j - θ k))`

of quantum dilogarithms `ψ(x) = Ψ^q(-x)`, where all indices ascend and the factors are ordered by
`k`, then by `j`, then by `i`.

Below, `j` and `k`, the latter with the name `t`, are counted from `0`, and `w j r` and `m j r` are
the `w_j^i` and `m_j^i` with `r = j + i`, the exponent of `q`.

Catalogue: qt-thm-w-part-schrader-shapiro-cluster-uq-2
See more: schrader-shapiro-cluster-realization-u p.25; schrader-shapiro-cluster-realization-u p.27; schrader-shapiro-cluster-realization-u p.14
Convention: `ψ(x) = Ψ^q(-x)` for the quantum dilogarithm `Ψ^q`, as the source defines `ψ` on p.25; `quasiRMatrix v` is the image of the quasi R-matrix under `ι ⊗ ι`, as a series over `D_n ⊗ D_n`, and does not depend on the choice of `√(-1)`, whose square alone enters. -/
theorem quasiRMatrix_eq_prod_path_products {k : Type*} [Field k] (v : kˣ) (hv : ¬ IsOfFinOrder v)
    (I : k) (hI : I * I = -1) (n : ℕ) :
    let q : k := ((v ^ 2 : kˣ) : k)
    let X (l : List (DiscVertex n)) : DiscTorus k v n :=
      (l.map fun a => DiscTorus.monomial v (Pi.single a 1)).prod
    let w (j : Fin n) (r : ℕ) : DiscTorus k v n :=
      (I * q ^ r) • X ((List.ofFn (pathVertex false j)).take (r + 1))
    let m (j : Fin n) (r : ℕ) : DiscTorus k v n :=
      (I * q ^ r) • X ((List.ofFn (pathVertex true j)).take (r + 1))
    let ψ (x y : DiscTorus k v n) : Completion k v n :=
      dilogSeries v (v ^ 2) (toCompletion v (-tensorEmbedding v (AlgHom.id k _) (x ⊗ₜ[k] y)))
    quasiRMatrix v =
      ((List.finRange n).flatMap fun t : Fin n =>
        ((List.finRange n).filter (· ≤ t.rev)).flatMap fun j : Fin n =>
          (List.range (2 * ((j : ℕ) + 1))).map fun r => ψ (w j r) (m j.rev t)).prod *
      ((List.finRange n).flatMap fun t : Fin n =>
        ((List.finRange n).filter (t.rev ≤ ·)).flatMap fun j : Fin n =>
          (List.range (2 * ((j.rev : ℕ) + 1))).map fun r =>
            ψ (w j.rev r) (m j (2 * j + 1 - t.rev))).prod := sorry

end FurtherTheorems.SchraderShapiro
