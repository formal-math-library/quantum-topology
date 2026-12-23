import Canon.KashiwaraVergne.FreeLie

/-!
# Tangential automorphisms

A tangential derivation `u` of the algebra of noncommutative formal series in `n` variables
raises degrees, so that the series `exp u = 1 + u + u ^ 2 / 2 + ⋯` of operators can be summed.
For tangential derivations of Lie series the operators `exp u` are the tangential
automorphisms of Alekseev and Torossian, the actions of the elements of their group `TAut_n`.

## Main definitions

* `KV.tanExp a`: the tangential automorphism `exp u` for the tangential derivation `u` of the
  tuple `a`.
* `KV.Ass.opEval Φ N`: the value `Φ(N)` of a noncommutative series at operators on series,
  summed degree by degree and series by series.
* `KV.ins s a`: the image of a tuple under the simplicial, coproduct and permutation maps
  between tangential derivations in different numbers of variables.
* `KV.infBraid K n i j`: the tuple `t^{i,j}`, an infinitesimal braid.
-/

namespace KV

variable {K : Type*} [Field K]

/-- The tangential automorphism `exp u = 1 + u + u ^ 2 / 2! + u ^ 3 / 3! + ⋯` of the algebra of
noncommutative formal series in `n` variables, where `u = tupleDer a` is the tangential derivation
of the tuple `a = (a_1, …, a_n)`, so that `u(x_k) = [x_k, a_k]`. As `u` raises degrees, only
the terms `u ^ k f / k!` with `k ≤ e` contribute to the part of degree `e` of `exp u (f)`. In
the source `u` is a tangential derivation of Lie series, and this operator is the action of
the element `exp u` of its group `TAut_n`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.17, alekseev-torossian-kashiwara-vergne-drinfeld-associators p.16
Convention: the terms are `u ^ k / k!`, the exponential series that the group law of the source requires (its display prints the sum of the `u ^ k`); the formula is used for every tuple of series, beyond `tder_n`, and on all series, beyond the Lie series; in characteristic `p` terms with `k ≥ p` drop. -/
noncomputable def tanExp {n : ℕ} (a : Fin n → Ass K (Fin n)) : Module.End K (Ass K (Fin n)) :=
  Ass.sum ∘ₗ LinearMap.pi fun k => (k.factorial : K)⁻¹ • tupleDer a ^ k

/-- The pointwise sum of a family of linear maps: the linear map `x ↦ ∑ i, T i x`, when at
every `x` only finitely many of the `T i x` are not zero, and the zero map otherwise. -/
noncomputable def pointwiseSum {ι M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (T : ι → M →ₗ[K] N) : M →ₗ[K] N :=
  open Classical in
  if h : ∀ x, (Function.support fun i => T i x).Finite then
    { toFun := fun x => ∑ᶠ i, T i x
      map_add' := fun x y => by
        simp only [map_add]
        exact finsum_add_distrib (h x) (h y)
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply]
        exact (smul_finsum' c (h x)).symm }
  else 0

/-- The value `Φ(N)` of a noncommutative formal series `Φ` in the letters `Y` at a family `N`,
indexed by the letters, of operators on noncommutative formal series: the sum, over the degrees
`d`, of the values at `N` of the homogeneous parts `Φ_d`, which are noncommutative polynomials
evaluated in the algebra of operators, so that a word `y₁ y₂ ⋯ y_k` goes to the composite
`N y₁ ∘ N y₂ ∘ ⋯ ∘ N y_k`. The sum is taken degree by degree and series by series: it
converges in the degree `e` when, for each series `f`, all but finitely many of the series
`Φ_d(N) f` have no term of degree `e`; how many may depend on `f`. This is so for every series
`Φ` when the operators raise degrees, as tangential derivations do, since then only the `d ≤ e`
contribute, and for a polynomial `Φ` at any operators, the value then being the usual one in
the algebra of operators.

See more: standard textbooks
Convention: the domain consists of the pairs `(Φ, N)` for which, in every degree and at every series, only finitely many parts `Φ_d(N)` contribute; in a degree in which this fails at some series the part of every value is `0`, a default. -/
noncomputable def Ass.opEval {X Y : Type*} (Φ : Ass K Y) (N : Y → Module.End K (Ass K X)) :
    Module.End K (Ass K X) :=
  Ass.mkLinear fun e => pointwiseSum fun d =>
    GradedCompletion.component (FreeAlgebra.gradedPart K X) e ∘ₗ
      FreeAlgebra.lift K N (GradedCompletion.component (FreeAlgebra.gradedPart K Y) d Φ)

/-- The image of a tuple `a = (a_1, …, a_m)` of series in `m` variables under the map of tuples
attached to a partial map `s` from the `n` new strands to the `m` old ones: in each series the
old variable `x_j` is replaced by the sum of the new variables `x_i` with `s i = j`, and the new
tuple has the series so obtained from `a_(s i)` at the place `i`, and zero at the places where
`s` is not defined. These are the simplicial maps (`s` forgets a strand), the coproduct maps
(`s` sends two strands to one) and the action of permutations of the source: for instance
`u^{1,2} = ins ![some 0, some 1, none] u`, `u^{12,3} = ins ![some 0, some 0, some 1] u` and
`u^{2,1} = ins ![some 1, some 0] u`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.9, alekseev-torossian-kashiwara-vergne-drinfeld-associators p.10, alekseev-torossian-kashiwara-vergne-drinfeld-associators p.11
Convention: a tangential derivation is given by its tuple in `tder`, as in the source's Remark 3.1, and on `tder` these are the source's maps of derivations; the same formula is used for every tuple of series and every partial map `s` of strands, and outside `tder` it is a map of tuples only. -/
noncomputable def ins {m n : ℕ} :
    (Fin n → Option (Fin m)) → (Fin m → Ass K (Fin m)) → Fin n → Ass K (Fin n) :=
  fun s a i => (s i).elim 0 fun j =>
    Ass.subst (fun l => ∑ i' ∈ Finset.univ.filter fun i' => s i' = some l, Ass.gen i') (a j)

variable (K) in
/-- The tuple `t^{i,j}` in `n` variables: it has the variable `x_j` at the place `i`, the
variable `x_i` at the place `j` and zero elsewhere. Its tangential derivation sends `x_i` to
`[x_i, x_j]`, `x_j` to `[x_j, x_i]` and the other variables to zero.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.9
Convention: the source takes `i ≠ j`; for `i = j` the tuple has `x_i` at the place `i`, and its tangential derivation is zero. -/
noncomputable def infBraid (n : ℕ) (i j : Fin n) : Fin n → Ass K (Fin n) :=
  fun k => if k = i then Ass.gen j else if k = j then Ass.gen i else 0

end KV
