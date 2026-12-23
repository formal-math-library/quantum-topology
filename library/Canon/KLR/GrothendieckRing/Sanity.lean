import Canon.KLR.GrothendieckRing
import Canon.Lemmas.Algebra.TwistedBialgebra
import Canon.Lemmas.KLR.BarProduct
import Canon.Lemmas.KLR.DividedPowerFactorial
import Canon.Lemmas.KLR.Duality
import Canon.Lemmas.KLR.FlipJuxtaposition
import Canon.Lemmas.KLR.Gamma.ComulWord
import Canon.Lemmas.KLR.Gamma.TwistedBialgebra
import Canon.Lemmas.KLR.GradedDimensionPairing
import Canon.Lemmas.KLR.K0.PairingDivided
import Canon.Lemmas.KLR.NilHeckeClass
import Canon.Lemmas.KLR.NilHeckeDual
import Canon.Lemmas.KLR.RestrictionExists
import Canon.Lemmas.KLR.RestrictionMarking
import Canon.Lemmas.KLR.RestrictionOuter
import Canon.Lemmas.KLR.RestrictionSameColour
import Canon.Lemmas.KLR.RestrictionTwoStrands
import Canon.Lemmas.KLR.RestrictionUnit
import Canon.Lemmas.KLR.SerreRelation
import Canon.Lemmas.KLR.WeightGrading

/-!
# Tests for the Grothendieck ring of the algebras `R(ν)`

* `KLRAlgebra.K0.gring`: the product of two summands is `[Ind]`, the unit is `[R(0)]` and the
  scalars are its multiples; `[P_i{a}] [P_j{b}] = [P_{ij}{a + b}]` for sequences `i`, `j`; the
  graded rank on `K₀(R(0))` is multiplicative; the ring is not zero, and `q` is not `1`; the
  summands `K₀(R(ν))`, for `ν` in `ℕ[I]`, make `K₀(R)` a graded algebra over `ℤ[q, q⁻¹]`, in
  which the classes `[P_i]` are homogeneous.
* `KLRAlgebra.K0.divClass`: values of `⟨i⟩` and of the content; the empty sequence gives `1`
  and a vertex `i` gives `[R(i)]`; the grading is shifted down by `⟨i⟩`; the relation
  `[P_i] [P_j] = [P_j] [P_i]` for `i · j = 0`, as for two vertices of a graph that are not
  joined by an edge, and `[P_i] [P_j] ≠ [P_j] [P_i]` for two vertices joined by an edge; the
  relation `[P_i] [P_i] = (q + q⁻¹) [P_{i^(2)}]` of the divided power; the classes
  `q ^ a [P_{i^(2)}]` are pairwise different; the quantum Serre relation
  `[P_i] [P_j] [P_i] = [P_{i^(2)}] [P_j] + [P_j] [P_{i^(2)}]` for `i · j = -1`, as for two
  vertices of a graph joined by an edge; the class of a concatenation is the product,
  `[P_{ij}] = [P_i] [P_j]`, so that `[P_i]` is the product of the classes of its divided powers,
  and `[P_{ii}] = (q + q⁻¹) [P_{i^(2)}]`; the sequences of `Seqd(2i + j)` are `iij`, `iji`, `jii`,
  `i^(2)j`, `ji^(2)`, with `[P_{iij}] = (q + q⁻¹) [P_{i^(2)j}]`,
  `[P_{jii}] = (q + q⁻¹) [P_{ji^(2)}]` and, for `i · j = -1`,
  `[P_{iji}] = [P_{i^(2)j}] + [P_{ji^(2)}]`; for a graph, inside any divided power sequence,
  `[P_{…ij…}] = [P_{…ji…}]` for two vertices not joined by an edge and
  `[P_{…iji…}] = [P_{…i^(2)j…}] + [P_{…ji^(2)…}]` for two vertices joined by an edge; the class
  of `i^(2) j^(4)` is `q⁻⁷ [R(ν) ψ(1_i)]`, as `⟨i⟩ = 1 + 6`, and
  `[n]! [P_{i^(n)}] = [P_i]^n` for every `n`.
* `KLRAlgebra.K0.bar`: the values on classes of matrices, `bar [P_i{a}] = [P_i{-a}]`,
  `bar 1 = 1`; the classes `[P_i]` of a vertex and `[P_{i^(2)}]` of a divided power are
  fixed; the map is antilinear and an involution; it is the only additive map with
  these values, so the choice in its definition is harmless, and the class of every finitely
  generated graded projective module is the class of a matrix; the map is multiplicative,
  `bar (x y) = bar x · bar y`, and fixes the class `[P_{i^(n)}]` of a divided power for every
  `n`, so that it fixes the class `[P_i]` of every divided power sequence, as `[P_{ii}]`, also
  for the algebras of a graph; the class of a finitely generated graded projective module `P`
  goes to the class of its dual `Hom(P, R(ν))^ψ`.
* `KLRAlgebra.K0.IsComul`: there is at most one map induced by restriction on a summand, and
  at most one comultiplication `[Res]`; its components on a summand; its existence contains
  Proposition 2.19 in every weight, the restriction of every projective module being then a sum
  of outer tensor products of projective modules; there is one as soon as
  restriction induces a map on every summand, as for a graph without vertices; over a field
  there is a map induced by restriction for `ν' = ν'' = 0`, and `[Res] 1 = 1 ⊗ 1`; for every
  `ν` there are maps induced by the restrictions `Res_{ν,0}` and `Res_{0,ν}`, the maps
  `x ↦ x ⊗ 1` and `x ↦ 1 ⊗ x`, so that there is a comultiplication as soon as restriction
  induces a map for every two non-zero `ν'`, `ν''`; for
  `x ∈ K₀(R(ν))` the parts of `[Res] x` in `K₀(R(ν)) ⊗ K₀(R(0))` and in
  `K₀(R(0)) ⊗ K₀(R(ν))` are `x ⊗ 1` and `1 ⊗ x`; `[Res] x = x ⊗ 1 + 1 ⊗ x` on `K₀(R(i))`, so
  `[Res] [P_i] = [P_i] ⊗ 1 + 1 ⊗ [P_i]` for a vertex `i`, also for the algebras of a graph; the
  zero map is not `[Res]`; Proposition 2.19 of Khovanov and Lauda for the sequence `i j` of two
  vertices `i ≠ j`: `Res_{i,j} P_{ij} = R(i) ⊠ R(j)` and
  `Res_{j,i} P_{ij} = R(j){-(i · j)} ⊠ R(i)`, so that
  `[Res] ([P_i] [P_j]) = [P_i] [P_j] ⊗ 1 + [P_i] ⊗ [P_j] + q ^ (-(i · j)) [P_j] ⊗ [P_i] +
  1 ⊗ [P_i] [P_j]`, with the term `q [P_j] ⊗ [P_i]` for two vertices of a graph joined by an
  edge; `[Res]` is not cocommutative: exchanging the two tensor factors changes
  `[Res] ([P_i] [P_j])` for an edge, so the map with the factors exchanged is not `[Res]`;
  restriction induces a map for every decomposition of a weight with at most one vertex, and
  it is the part of `[Res]` there; for a vertex `i` the sum of the maps induced by `Res_{i,0}`
  and `Res_{0,i}` sends `[P_i]` to `[P_i] ⊗ 1 + 1 ⊗ [P_i]` and is `[Res] [P_i]`; the restrictions
  of `P_{ij}` are the outer tensor products `R(i) ⊠ R(j)` and `R(j){-(i · j)} ⊠ R(i)` of free
  modules of rank one; the counit law `(ε ⊗ id) ∘ [Res] = id = (id ⊗ ε) ∘ [Res]` for the
  graded dimension `ε` of the component in `K₀(R(0))`, a homomorphism of algebras; `[Res]`
  respects the grading by `ℕ[I]`, so that it makes `K₀(R)` a twisted bialgebra as soon as it is
  coassociative and multiplicative for the twisted product; it is multiplicative on the classes
  of two vertices, `[Res] ([P_i] [P_j]) = [Res] [P_i] · [Res] [P_j]` for the twisted product
  (Proposition 3.2), also for a graph, and coassociative on `[P_i]` and on `[P_i] [P_j]`; for a
  vertex `i` with `i · i > 0` restriction induces a map `K₀(R(2i)) → K₀(R(i)) ⊗ K₀(R(i))`, as
  `R(2i)` is free of rank two over `R(i) ⊗ R(i)`, the polynomials in the two dots: it sends
  `[R(2i){m}]` to `(q ^ m + q ^ (m - i · i)) [R(i)] ⊗ [R(i)]` and is the part of `[Res]` there,
  so that the three maps of which `[Res]` is the sum on `K₀(R(2i))` all exist; hence there is a
  map with the defining property of `[Res]` on the summands `K₀(R(0))`, `K₀(R(i))` and
  `K₀(R(2i))`, built without any hypothesis on restriction, and every comultiplication agrees
  with it there, a map being `[Res]` exactly when it has the property up to every `μ`; such a
  map `Δ` has `Δ 1 = 1 ⊗ 1`, `Δ [P_i] = [P_i] ⊗ 1 + 1 ⊗ [P_i]`,
  `Δ ([P_i] [P_i]) = [P_i] [P_i] ⊗ 1 + (1 + q⁻²) [P_i] ⊗ [P_i] + 1 ⊗ [P_i] [P_i]`, the twisted
  square of `Δ [P_i]` (Proposition 3.2), on which it is coassociative, and
  `Δ [P_{i^(2)}] = [P_{i^(2)}] ⊗ 1 + q⁻¹ [P_i] ⊗ [P_i] + 1 ⊗ [P_{i^(2)}]` for the divided power;
  these are the values of `[Res]`.
  For every graph and every field there is exactly one comultiplication `[Res]`, with no
  hypothesis on restriction left: Proposition 2.19 for every graph, the restriction of every
  finitely generated graded projective module `X` being a finite direct sum of outer tensor
  products `M a ⊠ N a` of such modules, with `∑ₐ [M a] ⊗ [N a]` the component of `[Res] [X]`;
  `[Res]` is induced by the restriction functor: an isomorphism of the restriction of `X` with
  a direct sum of outer tensor products `M a ⊠ N a` gives the component `∑ₐ [M a] ⊗ [N a]`;
  the formula `[Res] [P_i] = ∑_s q ^ (-e_s) [P_{i|s}] ⊗ [P_{i|sᶜ}]` on a word `i` of vertices,
  over the subsets `s` of its positions, as for Lusztig's map `r` on a monomial, with
  `[Res] [P_{ij}] = [P_{ij}] ⊗ 1 + [P_i] ⊗ [P_j] + q ^ (-(i · j)) [P_j] ⊗ [P_i] + 1 ⊗ [P_{ij}]`
  for two vertices, equal or not, and `[Res] [P_{iii}] = [P_{iii}] ⊗ 1 +
  (1 + q⁻² + q⁻⁴) ([P_{ii}] ⊗ [P_i] + [P_i] ⊗ [P_{ii}]) + 1 ⊗ [P_{iii}]`; the comultiplication
  of a graph with an edge exists and is not cocommutative; with it `K₀(R)` is a twisted
  bialgebra for every graph (Proposition 3.2): `[Res]` is coassociative, has a counit and is
  multiplicative for the twisted product.
* `KLRAlgebra.K0.IsGdimPairing`: there is at most one graded dimension pairing on a summand,
  and there is one when the components of `R(ν)` are finite-dimensional and vanish in low
  degrees, as for `ν = 0`; there is none for a vertex `i` with `i · i = 0`, where the
  components of `R(i)` are not finite-dimensional; there is at most one pairing on `K₀(R)`,
  and there is one as soon as every summand has a graded dimension pairing, hence for every
  symmetric form with `i · i > 0` for all vertices `i`, and for every graph;
  `([R(ν){a}], [R(ν){b}]) = q ^ (a + b) gdim R(ν)`,
  `([R(0){a}], [R(0){b}]) = q ^ (a + b)`, `(1, 1) = 1`,
  `([R(ν) 1_i], [R(ν) 1_j]) = gdim (1_i R(ν) 1_j)` for sequences `i`, `j`,
  `([P_i], [P_i]) = 1 / (1 - q ^ 2)` and `([P_i], [P_j]) = 0` for vertices `i ≠ j`, also for
  the algebras of a graph; the pairing is bilinear over `ℤ[q, q⁻¹]` and symmetric, and
  `x ⊗ y ↦ (u, x) (v, y)` is defined on `K₀(R) ⊗ K₀(R)`; the zero map is not the pairing, and
  there is no pairing when some vertex `i` has `i · i = 0`; for a graph,
  `([P_{i^(2)}], [P_{i^(2)}]) = 1 / ((1 - q ^ 2) (1 - q ^ 4))`, a value at an idempotent that
  `ψ` does not fix.
-/


namespace KLRAlgebra.GrothendieckRingSanity

universe u v

open scoped TensorProduct DirectSum

open KTheory.GradedK0 IdemModule LaurentPolynomial

section Ring

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]

/-- Value. The product of `x ∈ K₀(R(ν))` and `y ∈ K₀(R(ν'))` is the class `[Ind] (x ⊗ y)` in
`K₀(R(ν + ν'))`. -/
theorem of_mul_of {ν ν' : Multiset I} (x : K₀ c Q ν) (y : K₀ c Q ν') :
    DirectSum.of (K₀ c Q) ν x * DirectSum.of (K₀ c Q) ν' y =
      DirectSum.of (K₀ c Q) (ν + ν') (K0.ind c Q ν ν' x y) :=
  DirectSum.of_mul_of x y

/-- Value. The unit of the ring is the class of `R(0)`. -/
theorem one_eq : (1 : ⨁ ν, K₀ c Q ν) = DirectSum.of (K₀ c Q) 0 (K0.one c Q) :=
  rfl

/-- Value. The scalar `r ∈ ℤ[q, q⁻¹]` is `r [R(0)]`; so `q ^ a` is the class of `R(0){a}`. -/
theorem algebraMap_eq (r : ℤ[T;T⁻¹]) :
    algebraMap ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν) r = DirectSum.of (K₀ c Q) 0 (r • K0.one c Q) :=
  rfl

/-- Value. The component in `K₀(R(0))` of the unit has graded rank `1`. -/
theorem rankZero_one : K0.rankZero c Q ((1 : ⨁ ν, K₀ c Q ν) 0) = 1 := by
  rw [one_eq, DirectSum.of_eq_same, K0.rankZero_one]

/-- Value. The component in `K₀(R(0))` of the scalar `q ^ a` has graded rank `q ^ a`. -/
theorem rankZero_algebraMap_T (a : ℤ) :
    K0.rankZero c Q ((algebraMap ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν) (T a)) 0) = T a := by
  rw [algebraMap_eq, DirectSum.of_eq_same, K0.rankZero_T_smul, K0.rankZero_one, mul_one]

/-- Value. In `K₀(R(0))` the graded rank is multiplicative for the product of the ring. -/
theorem rankZero_of_mul_of (x y : K₀ c Q 0) :
    K0.rankZero c Q ((DirectSum.of (K₀ c Q) 0 x * DirectSum.of (K₀ c Q) 0 y) 0) =
      K0.rankZero c Q x * K0.rankZero c Q y := by
  have h : DirectSum.of (K₀ c Q) (0 + 0) (K0.ind c Q 0 0 x y) =
      DirectSum.of (K₀ c Q) 0
        (castHom (fun ν : Multiset I => grading c Q ν) (zero_add 0) (K0.ind c Q 0 0 x y)) :=
    DirectSum.of_eq_of_gradedMonoid_eq
      (mk_castHom (fun ν : Multiset I => grading c Q ν) (zero_add 0) _).symm
  rw [of_mul_of, h]
  exact (congrArg (K0.rankZero c Q) (DirectSum.of_eq_same (0 : Multiset I) _)).trans
    (K0.rankZero_ind c Q x y)

/-- Example. The ring is not the zero ring. -/
theorem one_ne_zero [Nontrivial k] : (1 : ⨁ ν, K₀ c Q ν) ≠ 0 := by
  intro h
  have h2 := rankZero_one c Q
  rw [h, DirectSum.zero_apply, map_zero] at h2
  exact zero_ne_one h2

/-- Non-example. The scalar `q` does not act as the identity: the shift of the grading is not
forgotten. -/
theorem algebraMap_T_ne_one [Nontrivial k] :
    algebraMap ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν) (T 1) ≠ 1 := by
  intro h
  have h2 := rankZero_algebraMap_T c Q 1
  rw [h, rankZero_one] at h2
  have h3 := congrArg LaurentPolynomial.degree h2
  rw [degree_T, ← T_zero, degree_T] at h3
  exact absurd (WithBot.coe_injective h3) (by decide)

/-- Value. `[P_i{a}] [P_j{b}] = [P_{ij}{a + b}]` for sequences `i` and `j`, where
`P_i = R(ν) 1_i` is cut out by the matrix of size one with entry the idempotent `1_i`, of
degree `0`. -/
theorem idem_mul_idem {ν ν' : Multiset I} (s : Seq ν) (s' : Seq ν') (a b : ℤ) :
    DirectSum.of (K₀ c Q) ν
          (ofMatrix (fun _ : Unit => a) (Matrix.of fun _ _ : Unit => idem Q s)
            (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
            (IsHomog.single (idem_mem_grading c Q ν s) a)) *
        DirectSum.of (K₀ c Q) ν'
          (ofMatrix (fun _ : Unit => b) (Matrix.of fun _ _ : Unit => idem Q s')
            (single_mul_single (KLRAlgebra.idem_mul_idem Q s'))
            (IsHomog.single (idem_mem_grading c Q ν' s') b)) =
      DirectSum.of (K₀ c Q) (ν + ν')
        (ofMatrix (fun _ : Unit => a + b) (Matrix.of fun _ _ : Unit => idem Q (s.append s'))
          (single_mul_single (KLRAlgebra.idem_mul_idem Q (s.append s')))
          (IsHomog.single (idem_mem_grading c Q (ν + ν') (s.append s')) (a + b))) := by
  have h : juxt Q ν ν' (idem Q s ⊗ₜ[k] idem Q s') = idem Q (s.append s') :=
    juxt_idem_tmul_idem Q s s'
  refine (of_mul_of c Q (ν := ν) (ν' := ν') _ _).trans (congrArg _ ?_)
  have h₁ := single_mul_single (KLRAlgebra.idem_mul_idem Q (s.append s'))
  have h₂ := IsHomog.single (idem_mem_grading c Q (ν + ν') (s.append s')) (a + b)
  rw [← h] at h₁ h₂
  refine (K0.ind_ofMatrix_unit c Q a b (idem Q s) (idem Q s') _ _ _ _ h₁ h₂).trans ?_
  exact ofMatrix_congr rfl (by rw [h]) _ _ _ _

end Ring

section Sequence

variable {I : Type u}

/-- Value. `⟨i⟩ = 0` for a sequence `i` without repetitions. -/
theorem divShift_one (i j : I) : divShift [(i, 1), (j, 1)] = 0 := by
  simp [divShift]

/-- Value. `⟨i^(2)⟩ = 1`. -/
theorem divShift_two (i : I) : divShift [(i, 2)] = 1 := by
  simp [divShift]

/-- Value. `⟨i^(3)⟩ = 3`. -/
theorem divShift_three (i : I) : divShift [(i, 3)] = 3 := by
  simp [divShift]

/-- Value. `⟨i^(2) j^(4)⟩ = 1 + 6`. -/
theorem divShift_two_four (i j : I) : divShift [(i, 2), (j, 4)] = 7 := by
  simp [divShift]

/-- Value. The content of `i^(2) j` is `2 i + j`. -/
theorem divContent_two_one (i j : I) : divContent [(i, 2), (j, 1)] = {i, i, j} := by
  simp [divContent, two_nsmul]

/-- Value. The content of the sequence of a single vertex `i` is `i`. -/
theorem divContent_single (i : I) : divContent [(i, 1)] = {i} := by
  simp [divContent]

end Sequence

section Divided

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]
  [hc : Fact (∀ i j, c i j = c j i)] [hd : Fact (∀ i, c i i = 2)]

/-- Value. The class of the empty sequence is the unit `[R(0)]`. -/
theorem divClass_nil : K0.divClass c Q ([] : List (I × ℕ)) = 1 := by
  rw [one_eq]
  exact congrArg (DirectSum.of (K₀ c Q) 0)
    (ofMatrix_congr (funext fun _ => neg_zero) (by
      ext
      exact psi_one Q) _ _ _ _)

omit [Fact (IsHomogeneous c Q)] [DecidableEq I] hc hd in
/-- `1_i = 1` for the sequence `i` of a single vertex. -/
theorem divIdem_single (i : I) : divIdem Q [(i, 1)] = 1 := by
  have h := juxt_tmul_one Q (ν := (1 : ℕ) • ({i} : Multiset I)) 1
  change juxt Q _ _ (nilIdem Q i 1 ⊗ₜ[k] (1 : KLRAlgebra Q 0)) = 1
  rw [nilIdem_one]
  exact (congr Q (add_zero _)).injective (h.trans (map_one _).symm)

/-- Value. For a single vertex `i` the class `[P_i]` is the class of `R(i)`, free of rank one
without shift. -/
theorem divClass_single (i : I) :
    K0.divClass c Q [(i, 1)] = DirectSum.of (K₀ c Q) (divContent [(i, 1)])
      (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => 1)
        (single_mul_single (mul_one 1))
        (IsHomog.single (one_mem_grading c Q (divContent [(i, 1)])) 0)) := by
  refine congrArg (DirectSum.of (K₀ c Q) (divContent [(i, 1)])) (ofMatrix_congr ?_ ?_ _ _ _ _)
  · funext _
    simp [divShift]
  · ext
    rw [Matrix.of_apply, Matrix.of_apply, divIdem_single, psi_one]

/-- Value. The class `[P_i]` of a divided power sequence `i` is `q ^ (-⟨i⟩)` times the class
of `R(ν) ψ(1_i)`: the grading is shifted down by `⟨i⟩`. -/
theorem divClass_eq_T_smul (w : List (I × ℕ)) :
    K0.divClass c Q w = DirectSum.of (K₀ c Q) (divContent w)
      ((T (-divShift w) : ℤ[T;T⁻¹]) • ofMatrix (fun _ : Unit => 0)
        (Matrix.of fun _ _ : Unit => psi Q (divContent w) (divIdem Q w))
        (divMatrix_mul_self Q w) (divMatrix_isHomog c Q w 0)) := by
  refine congrArg (DirectSum.of (K₀ c Q) (divContent w)) ?_
  refine Eq.trans ?_ (T_smul_ofIdem (-divShift w)
    ⟨_, _, divMatrix_mul_self Q w, divMatrix_isHomog c Q w 0⟩).symm
  rw [ofIdem_eq_ofMatrix]
  exact ofMatrix_congr (funext fun _ => (zero_add _).symm) rfl _ _ _ _

/-- Value. The class of `P_{i^(2)}` is `q⁻¹` times the class of `R(2i) ψ(e_{i,2})`. -/
theorem divClass_two (i : I) :
    K0.divClass c Q [(i, 2)] = DirectSum.of (K₀ c Q) (divContent [(i, 2)])
      ((T (-1) : ℤ[T;T⁻¹]) • ofMatrix (fun _ : Unit => 0)
        (Matrix.of fun _ _ : Unit => psi Q (divContent [(i, 2)]) (divIdem Q [(i, 2)]))
        (divMatrix_mul_self Q [(i, 2)]) (divMatrix_isHomog c Q [(i, 2)] 0)) := by
  rw [divClass_eq_T_smul c Q [(i, 2)], divShift_two]

/-- Value. `⟨i⟩ = 1 + 6` for the sequence `i^(2) j^(4)`: its class is `q⁻⁷` times the class of
`R(ν) ψ(1_i)`. -/
theorem divClass_two_four (i j : I) :
    K0.divClass c Q [(i, 2), (j, 4)] = DirectSum.of (K₀ c Q) (divContent [(i, 2), (j, 4)])
      ((T (-7) : ℤ[T;T⁻¹]) • ofMatrix (fun _ : Unit => 0)
        (Matrix.of fun _ _ : Unit => psi Q (divContent [(i, 2), (j, 4)])
          (divIdem Q [(i, 2), (j, 4)]))
        (divMatrix_mul_self Q [(i, 2), (j, 4)]) (divMatrix_isHomog c Q [(i, 2), (j, 4)] 0)) := by
  rw [divClass_eq_T_smul c Q [(i, 2), (j, 4)], divShift_two_four]

/-- For a single vertex `i` the class `[P_i]` is the class of `R(i) 1_s` for a sequence `s`
with the only entry `i`. -/
theorem exists_divClass_single_eq (l : I) :
    ∃ s : Seq (divContent [(l, 1)]), (∀ a, s a = l) ∧
      K0.divClass c Q [(l, 1)] = DirectSum.of (K₀ c Q) (divContent [(l, 1)])
        (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s)
          (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
          (IsHomog.single (idem_mem_grading c Q (divContent [(l, 1)]) s) 0)) := by
  obtain ⟨s⟩ := Seq.nonempty (divContent [(l, 1)])
  have hmem : ∀ x ∈ divContent [(l, 1)], x = l := fun x hx => by
    rw [divContent_single] at hx
    exact Multiset.mem_singleton.1 hx
  refine ⟨s, fun a => hmem _ (s.mem a), ?_⟩
  rw [divClass_single]
  exact congrArg _ (ofMatrix_congr rfl (by
    rw [idem_eq_one_of_forall_eq Q (fun x hx y hy => (hmem x hx).trans (hmem y hy).symm) s])
    _ _ _ _)

omit [DecidableEq I] in
theorem card_divContent_single (l : I) : Multiset.card (divContent [(l, 1)]) = 1 := by
  rw [divContent_single, Multiset.card_singleton]

/-- Value. `[P_i] [P_j] = [P_j] [P_i]` for vertices `i ≠ j` with `i · j = 0` and
`Q_{ij} = Q_{ji} = 1`: the relation `θ_i θ_j = θ_j θ_i` of Lusztig's algebra holds for the
classes `[P_i]` in the ring `K₀(R)`, the modules `P_{ij}` and `P_{ji}` being isomorphic. -/
theorem divClass_single_mul_comm {i j : I} (hij : i ≠ j) (hQ : Q i j = 1) (hQ' : Q j i = 1)
    (h0 : c i j = 0) :
    K0.divClass c Q [(i, 1)] * K0.divClass c Q [(j, 1)] =
      K0.divClass c Q [(j, 1)] * K0.divClass c Q [(i, 1)] := by
  have h0' : c j i = 0 := (hc.out j i).trans h0
  obtain ⟨s, hs, e⟩ := exists_divClass_single_eq c Q i
  obtain ⟨s', hs', e'⟩ := exists_divClass_single_eq c Q j
  rw [e, e', idem_mul_idem c Q s s' 0 0, idem_mul_idem c Q s' s 0 0]
  refine DirectSum.of_eq_of_gradedMonoid_eq ?_
  rw [← K0.castHom_ofMatrix_idem_append_comm c Q (card_divContent_single i)
    (card_divContent_single j) s s' hs hs' hij hQ hQ' h0 h0' (0 + 0)]
  exact mk_castHom (fun ν : Multiset I => grading c Q ν) _ _

/-- Non-example. `[P_i] [P_j] ≠ [P_j] [P_i]` for vertices `i ≠ j` whose polynomial `Q_{ij}` has
no constant term: the modules `P_{ij}` and `P_{ji}` are not isomorphic, and the ring `K₀(R)` is
not commutative. -/
theorem divClass_single_mul_ne [Nontrivial k] {i j : I} (hij : i ≠ j)
    (hQ : (Q i j).coeff 0 = 0) :
    K0.divClass c Q [(i, 1)] * K0.divClass c Q [(j, 1)] ≠
      K0.divClass c Q [(j, 1)] * K0.divClass c Q [(i, 1)] := by
  obtain ⟨s, hs, e⟩ := exists_divClass_single_eq c Q i
  obtain ⟨s', hs', e'⟩ := exists_divClass_single_eq c Q j
  rw [e, e', idem_mul_idem c Q s s' 0 0, idem_mul_idem c Q s' s 0 0]
  intro h
  have h1 := DirectSum.of_eq_of_gradedMonoid_eq (mk_castHom (fun ν : Multiset I => grading c Q ν)
    (add_comm (divContent [(j, 1)]) (divContent [(i, 1)]))
    (ofMatrix (fun _ : Unit => (0 : ℤ) + 0) (Matrix.of fun _ _ : Unit => idem Q (s'.append s))
      (single_mul_single (KLRAlgebra.idem_mul_idem Q (s'.append s)))
      (IsHomog.single (idem_mem_grading c Q _ (s'.append s)) (0 + 0))))
  exact K0.castHom_ofMatrix_idem_append_ne c Q (card_divContent_single i)
    (card_divContent_single j) s s' hs hs' hij hQ (0 + 0) (0 + 0)
    (DirectSum.of_injective (β := K₀ c Q) _ (h1.trans h.symm))

omit [Fact (IsHomogeneous c Q)] [DecidableEq I] hc hd in
/-- `1_i = e_{i,2}` for the sequence `i^(2)`, under the identification of `R(2i + 0)` with
`R(2i)`. -/
theorem divIdem_two (i : I) :
    divIdem Q [(i, 2)] = congr Q (add_zero ((2 : ℕ) • ({i} : Multiset I))).symm
      (nilIdem Q i 2) := by
  have h := juxt_tmul_one Q (ν := (2 : ℕ) • ({i} : Multiset I)) (nilIdem Q i 2)
  change juxt Q _ _ (nilIdem Q i 2 ⊗ₜ[k] (1 : KLRAlgebra Q 0)) = _
  rw [← congr_symm_apply Q (add_zero ((2 : ℕ) • ({i} : Multiset I)))]
  exact (AlgEquiv.eq_symm_apply _).2 h

omit [DecidableEq I] in
theorem forall_mem_divContent_two (i : I) : ∀ x ∈ divContent [(i, 2)], x = i := fun x hx => by
  have h : divContent [(i, 2)] = {i, i} := by simp [divContent, two_nsmul]
  rw [h] at hx
  simpa using hx

omit [DecidableEq I] in
theorem card_divContent_two (i : I) : Multiset.card (divContent [(i, 2)]) = 2 := by
  simp [divContent]

/-- Value. `[P_i] [P_i] = (q + q⁻¹) [P_{i^(2)}]`: the relation `θ_i θ_i = (q + q⁻¹) θ_i^(2)` of
the divided power holds for the classes in the ring `K₀(R)`, by the decomposition
`P_{ii} ≅ P_{i^(2)}{1} ⊕ P_{i^(2)}{-1}`. -/
theorem divClass_single_mul_self (i : I) :
    K0.divClass c Q [(i, 1)] * K0.divClass c Q [(i, 1)] =
      (T 1 + T (-1) : ℤ[T;T⁻¹]) • K0.divClass c Q [(i, 2)] := by
  obtain ⟨s, -, e⟩ := exists_divClass_single_eq c Q i
  have hμ : divContent [(i, 1)] + divContent [(i, 1)] = divContent [(i, 2)] := by
    simp [divContent, two_nsmul]
  have hi := forall_mem_divContent_two i
  have hi' : ∀ x ∈ divContent [(i, 2)], ∀ y ∈ divContent [(i, 2)], x = y :=
    fun x hx y hy => (hi x hx).trans (hi y hy).symm
  let a : Fin (Multiset.card (divContent [(i, 2)]) - 1) :=
    ⟨0, by rw [card_divContent_two]; decide⟩
  have hψ : psi Q (divContent [(i, 2)]) (divIdem Q [(i, 2)]) =
      crossSum Q a * dotSum Q (lo a) := by
    rw [divIdem_two]
    exact psi_congr_nilIdem_two Q i _ a
  have hone : idem Q ((s.append s).cast hμ) = 1 := idem_eq_one_of_forall_eq Q hi' _
  have key := K0.ofMatrix_one_eq_add c Q hi a 0
  rw [hd.out i] at key
  rw [e, idem_mul_idem c Q s s 0 0, divClass_two, ← DirectSum.of_smul]
  refine DirectSum.of_eq_of_gradedMonoid_eq ?_
  refine (mk_castHom (fun ν : Multiset I => grading c Q ν) hμ _).symm.trans (congrArg _ ?_)
  rw [K0.castHom_ofMatrix_single c Q hμ (KLRAlgebra.idem_mul_idem Q (s.append s))
    (idem_mem_grading c Q _ (s.append s)) (0 + 0)]
  refine Eq.trans (ofMatrix_congr (funext fun _ => add_zero 0) (by rw [congr_idem, hone])
    _ _ _ _) (key.trans ?_)
  rw [smul_smul, add_mul, ← T_add, ← T_add, add_smul]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [show (1 : ℤ) + -1 = 0 from rfl, T_zero, one_smul]
    exact ofMatrix_congr rfl (by rw [hψ]) _ _ _ _
  · refine Eq.trans ?_ (T_smul_ofIdem (-1 + -1)
      ⟨_, _, divMatrix_mul_self Q [(i, 2)], divMatrix_isHomog c Q [(i, 2)] 0⟩).symm
    rw [ofIdem_eq_ofMatrix]
    exact ofMatrix_congr (funext fun _ => rfl) (congrArg (fun x => Matrix.of fun _ _ : Unit => x)
      hψ.symm) _ _ _ _

/-- Example. The classes `q ^ a [P_{i^(2)}]`, `a ∈ ℤ`, are pairwise different: the shifts of
`P_{i^(2)}` are not isomorphic to each other, as the graded trace of the representation of
`R(2i)` on `k²` shows. -/
theorem T_smul_divClass_two_injective [Nontrivial k] (i : I) :
    Function.Injective fun a : ℤ => (T a : ℤ[T;T⁻¹]) • K0.divClass c Q [(i, 2)] := by
  intro a b hab
  have hμ : divContent [(i, 2)] = {i, i} := by simp [divContent, two_nsmul]
  let a₀ : Fin (Multiset.card (divContent [(i, 2)]) - 1) :=
    ⟨0, by rw [card_divContent_two]; decide⟩
  have hψ : psi Q (divContent [(i, 2)]) (divIdem Q [(i, 2)]) =
      crossSum Q a₀ * dotSum Q (lo a₀) := by
    rw [divIdem_two]
    exact psi_congr_nilIdem_two Q i _ a₀
  have h1 : ∀ n : ℤ, K0.nilTrace c Q i hμ ((T n : ℤ[T;T⁻¹]) •
      ofMatrix (fun _ : Unit => -divShift [(i, 2)])
        (Matrix.of fun _ _ : Unit => psi Q (divContent [(i, 2)]) (divIdem Q [(i, 2)]))
        (divMatrix_mul_self Q [(i, 2)]) (divMatrix_isHomog c Q [(i, 2)] (-divShift [(i, 2)]))) =
      T (n + -1) := by
    intro n
    have h5 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k) 0 0 = 1 := rfl
    have h6 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k) 1 1 = 0 := rfl
    rw [K0.nilTrace_T_smul, K0.nilTrace_ofMatrix_single, hψ,
      nilRep_congr_crossSum_mul_dotSum, T_add, h5, h6, divShift_two, map_one, map_zero,
      one_mul, zero_mul, add_zero]
  simp only at hab
  unfold K0.divClass at hab
  rw [← DirectSum.of_smul, ← DirectSum.of_smul] at hab
  have h2 := congrArg (K0.nilTrace c Q i hμ) (DirectSum.of_injective (β := K₀ c Q) _ hab)
  rw [h1, h1] at h2
  have h3 := congrArg LaurentPolynomial.degree h2
  rw [degree_T, degree_T] at h3
  have h4 := WithBot.coe_injective h3
  omega

/-- Value. The quantum Serre relation `[P_i] [P_j] [P_i] = [P_{i^(2)}] [P_j] + [P_j] [P_{i^(2)}]`
for vertices `i ≠ j` with `i · j = -1` and `Q_{ij} = Q_{ji} = u + v`: the relation
`θ_i θ_j θ_i = θ_i^(2) θ_j + θ_j θ_i^(2)` of Lusztig's algebra holds for the classes in the ring
`K₀(R)`, by the decomposition `P_{iji} ≅ P_{i^(2)j} ⊕ P_{ji^(2)}` of Khovanov and Lauda. -/
theorem divClass_single_mul_single_mul_single {i j : I} (hij : i ≠ j)
    (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1)
    (hQ' : Q j i = MvPolynomial.X 0 + MvPolynomial.X 1) (h1 : c i j = -1) :
    K0.divClass c Q [(i, 1)] * K0.divClass c Q [(j, 1)] * K0.divClass c Q [(i, 1)] =
      K0.divClass c Q [(i, 2)] * K0.divClass c Q [(j, 1)] +
        K0.divClass c Q [(j, 1)] * K0.divClass c Q [(i, 2)] := by
  have h1' : c j i = -1 := (hc.out j i).trans h1
  have hcc : c i i = -(c i j + c j i) := by rw [hd.out i, h1, h1']; norm_num
  obtain ⟨s₁, -, e₁⟩ := exists_divClass_single_eq c Q i
  obtain ⟨s₂, -, e₂⟩ := exists_divClass_single_eq c Q j
  have hi := forall_mem_divContent_two i
  let a₀ : Fin (Multiset.card (divContent [(i, 2)]) - 1) :=
    ⟨0, by rw [card_divContent_two]; decide⟩
  have hψ : psi Q (divContent [(i, 2)]) (divIdem Q [(i, 2)]) =
      crossSum Q a₀ * dotSum Q (lo a₀) := by
    rw [divIdem_two]
    exact psi_congr_nilIdem_two Q i _ a₀
  have e₃ : K0.divClass c Q [(i, 2)] = DirectSum.of (K₀ c Q) (divContent [(i, 2)])
      (ofMatrix (fun _ : Unit => -1)
        (Matrix.of fun _ _ : Unit => crossSum Q a₀ * dotSum Q (lo a₀))
        (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
          (fun x hx y hy => (hi x hx).trans (hi y hy).symm) a₀))
        (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c hi a₀) (-1))) :=
    congrArg (DirectSum.of (K₀ c Q) (divContent [(i, 2)]))
      (ofMatrix_congr (funext fun _ => by rw [divShift_two]) (by rw [hψ]) _ _ _ _)
  have hν₃ : divContent [(i, 2)] = {i, i} := by simp [divContent, two_nsmul]
  have h₁ : divContent [(i, 2)] + divContent [(j, 1)] =
      divContent [(i, 1)] + divContent [(j, 1)] + divContent [(i, 1)] := by
    rw [hν₃, divContent_single, divContent_single]
    exact add_right_comm ({i} : Multiset I) {i} {j}
  have h₂ : divContent [(j, 1)] + divContent [(i, 2)] =
      divContent [(i, 1)] + divContent [(j, 1)] + divContent [(i, 1)] := by
    rw [hν₃, divContent_single, divContent_single]
    exact (add_comm ({j} : Multiset I) ({i} + {i})).trans (add_right_comm {i} {i} {j})
  have key := K0.ofMatrix_idem_append_append_eq_add Q c hij hQ hQ' hcc (divContent_single i)
    (divContent_single j) hν₃ s₁ s₂ a₀ 0 h₁ h₂ hi
  have eA : ∀ r : ℤ, r = -1 → (ofMatrix (fun _ : Unit => 0 + r)
      (Matrix.of fun _ _ : Unit => crossSum Q a₀ * dotSum Q (lo a₀))
      (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
        (fun x hx y hy => (hi x hx).trans (hi y hy).symm) a₀))
      (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c hi a₀) (0 + r)) :
      K₀ c Q (divContent [(i, 2)])) =
      ofMatrix (fun _ : Unit => -1)
        (Matrix.of fun _ _ : Unit => crossSum Q a₀ * dotSum Q (lo a₀))
        (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
          (fun x hx y hy => (hi x hx).trans (hi y hy).symm) a₀))
        (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c hi a₀) (-1)) := fun r hr =>
    ofMatrix_congr (funext fun _ => by rw [hr, zero_add]) rfl _ _ _ _
  rw [eA _ h1, eA _ h1'] at key
  rw [e₁, e₂, e₃, idem_mul_idem c Q s₁ s₂ 0 0, idem_mul_idem c Q (s₁.append s₂) s₁ (0 + 0) 0,
    of_mul_of, of_mul_of,
    ← DirectSum.of_eq_of_gradedMonoid_eq (mk_castHom (fun ν : Multiset I => grading c Q ν) h₁ _),
    ← DirectSum.of_eq_of_gradedMonoid_eq (mk_castHom (fun ν : Multiset I => grading c Q ν) h₂ _),
    ← map_add]
  exact congrArg _ ((ofMatrix_congr (funext fun _ => by norm_num) rfl _ _ _ _).trans key)

omit [Fact (IsHomogeneous c Q)] [DecidableEq I] hc hd in
/-- `1_i = e_{i,n}` for the sequence `i^(n)`, under the identification of `R(n i + 0)` with
`R(n i)`. -/
theorem divIdem_singleton (p : I × ℕ) :
    divIdem Q [p] = congr Q (add_zero (p.2 • ({p.1} : Multiset I))).symm
      (nilIdem Q p.1 p.2) := by
  have h := juxt_tmul_one Q (ν := p.2 • ({p.1} : Multiset I)) (nilIdem Q p.1 p.2)
  change juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] (1 : KLRAlgebra Q 0)) = _
  rw [← congr_symm_apply Q (add_zero (p.2 • ({p.1} : Multiset I)))]
  exact (AlgEquiv.eq_symm_apply _).2 h

/-- Property. `[P_{i^(n) j}] = [P_{i^(n)}] [P_j]` for a vertex `i` and a divided power sequence
`j`: the idempotent of `i^(n) j` is `e_{i,n} ⊗ 1_j`, the flip `ψ` of two diagrams side by side is
made of their flips, and the shifts add up. -/
theorem divClass_cons (p : I × ℕ) (w : List (I × ℕ)) :
    K0.divClass c Q (p :: w) = K0.divClass c Q [p] * K0.divClass c Q w := by
  have hμ : divContent [p] + divContent w = divContent (p :: w) := by
    simp [divContent]
  have he : juxt Q (divContent [p]) (divContent w)
      (psi Q _ (divIdem Q [p]) ⊗ₜ[k] psi Q _ (divIdem Q w)) *
      juxt Q (divContent [p]) (divContent w)
        (psi Q _ (divIdem Q [p]) ⊗ₜ[k] psi Q _ (divIdem Q w)) =
      juxt Q (divContent [p]) (divContent w)
        (psi Q _ (divIdem Q [p]) ⊗ₜ[k] psi Q _ (divIdem Q w)) := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ← psi_mul, ← psi_mul, divIdem_mul_self,
      divIdem_mul_self]
  have hdeg : juxt Q (divContent [p]) (divContent w)
      (psi Q _ (divIdem Q [p]) ⊗ₜ[k] psi Q _ (divIdem Q w)) ∈
      grading c Q (divContent [p] + divContent w) 0 := by
    have h := juxt_mem_grading Q c (psi_mem_grading Q c hc.out (divIdem_mem_grading c Q [p]))
      (psi_mem_grading Q c hc.out (divIdem_mem_grading c Q w))
    rwa [add_zero] at h
  unfold K0.divClass
  rw [of_mul_of]
  refine (DirectSum.of_eq_of_gradedMonoid_eq ?_).symm
  refine (mk_castHom (fun ν : Multiset I => grading c Q ν) hμ _).symm.trans (congrArg _ ?_)
  rw [K0.ind_ofMatrix_unit c Q _ _ _ _ _ _ _ _ (single_mul_single he)
    (IsHomog.single hdeg _)]
  rw [K0.castHom_ofMatrix_single c Q hμ he hdeg]
  refine ofMatrix_congr ?_ ?_ _ _ _ _
  · funext _
    simp [divShift]
    ring
  · ext
    rw [Matrix.of_apply, Matrix.of_apply]
    have key : psi Q (divContent [p]) (divIdem Q [p]) =
        congr Q (add_zero (p.2 • ({p.1} : Multiset I))).symm (psi Q _ (nilIdem Q p.1 p.2)) :=
      (congrArg (psi Q _) (divIdem_singleton Q p)).trans (psi_congr Q _ _)
    refine (congrArg (fun z => congr Q hμ (juxt Q (divContent [p]) (divContent w)
      (z ⊗ₜ[k] psi Q _ (divIdem Q w)))) key).trans ?_
    refine (congrArg (congr Q hμ) (juxt_congr_left Q
      (add_zero (p.2 • ({p.1} : Multiset I))).symm (psi Q _ (nilIdem Q p.1 p.2))
      (psi Q _ (divIdem Q w)))).trans ?_
    refine (congr_congr Q _ _ _).trans ?_
    exact (congr_self Q _ _).trans (psi_juxt Q (nilIdem Q p.1 p.2) (divIdem Q w)).symm

/-- Property. `[P_{ij}] = [P_i] [P_j]` for divided power sequences `i`, `j` and their
concatenation `ij`: the module `P_{ij}` is induced from the outer tensor product of `P_i` and
`P_j`. -/
theorem divClass_append (w w' : List (I × ℕ)) :
    K0.divClass c Q (w ++ w') = K0.divClass c Q w * K0.divClass c Q w' := by
  induction w with
  | nil => rw [List.nil_append, divClass_nil, one_mul]
  | cons p w ih => rw [List.cons_append, divClass_cons, ih, ← mul_assoc, ← divClass_cons]

/-- Property. `[P_i] = [P_{i₁^(n₁)}] ⋯ [P_{i_r^(n_r)}]` for `i = i₁^(n₁) ⋯ i_r^(n_r)`: the class of
a divided power sequence is the product in `K₀(R)` of the classes of its divided powers, as
`θ_{i₁}^(n₁) ⋯ θ_{i_r}^(n_r)` is in Lusztig's algebra. -/
theorem divClass_eq_prod (w : List (I × ℕ)) :
    K0.divClass c Q w = (w.map fun p => K0.divClass c Q [p]).prod := by
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, divClass_nil]
  | cons p w ih => rw [List.map_cons, List.prod_cons, divClass_cons, ih]

/-- Value. `[P_{ii}] = (q + q⁻¹) [P_{i^(2)}]` for the sequence `ii` of a vertex taken twice, by
the decomposition `P_{ii} ≅ P_{i^(2)}{1} ⊕ P_{i^(2)}{-1}` of Khovanov and Lauda. -/
theorem divClass_single_single (i : I) :
    K0.divClass c Q [(i, 1), (i, 1)] = (T 1 + T (-1) : ℤ[T;T⁻¹]) • K0.divClass c Q [(i, 2)] := by
  rw [divClass_cons, divClass_single_mul_self]

/-- Value. `[P_{iij}] = (q + q⁻¹) [P_{i^(2)j}]` for a vertex `i` and a divided power sequence
`j`. -/
theorem divClass_single_single_cons (i : I) (w : List (I × ℕ)) :
    K0.divClass c Q ((i, 1) :: (i, 1) :: w) =
      (T 1 + T (-1) : ℤ[T;T⁻¹]) • K0.divClass c Q ((i, 2) :: w) := by
  rw [divClass_cons, divClass_cons c Q (i, 1) w, ← mul_assoc, divClass_single_mul_self,
    smul_mul_assoc, ← divClass_cons]

omit [Fact (IsHomogeneous c Q)] hc hd in
/-- Example. `Seqd(2i + j) = {iij, iji, jii, i^(2)j, ji^(2)}` for vertices `i ≠ j`: these five
are the divided power sequences of content `2i + j` with positive exponents. -/
theorem divContent_eq_two_one_iff {i j : I} (hij : i ≠ j) (w : List (I × ℕ))
    (hw : ∀ p ∈ w, 0 < p.2) :
    divContent w = {i, i, j} ↔ w = [(i, 1), (i, 1), (j, 1)] ∨ w = [(i, 1), (j, 1), (i, 1)] ∨
      w = [(j, 1), (i, 1), (i, 1)] ∨ w = [(i, 2), (j, 1)] ∨ w = [(j, 1), (i, 2)] := by
  constructor
  · intro h
    have hcard := congrArg Multiset.card h
    have hi := congrArg (Multiset.count i) h
    have hj := congrArg (Multiset.count j) h
    have hji : j ≠ i := hij.symm
    rcases w with _ | ⟨⟨a, n⟩, _ | ⟨⟨b, m⟩, _ | ⟨⟨e, l⟩, _ | ⟨⟨f, r⟩, w⟩⟩⟩⟩
    · simp [divContent] at hcard
    · have hn := hw (a, n) (by simp)
      simp [divContent, Multiset.count_nsmul, Multiset.count_singleton, hij, hji] at hcard hi hj
      split_ifs at hi hj
      omega
    · have hn : 0 < n := hw (a, n) (by simp)
      have hm : 0 < m := hw (b, m) (by simp)
      simp [divContent, Multiset.count_nsmul, Multiset.count_singleton, hij, hji] at hcard hi hj
      split_ifs at hi hj <;> first
        | omega
        | (subst_vars
           first
             | exact absurd rfl hij
             | exact absurd rfl hji
             | (simp [hij, hji]; omega))
    · have hn : 0 < n := hw (a, n) (by simp)
      have hm : 0 < m := hw (b, m) (by simp)
      have hl : 0 < l := hw (e, l) (by simp)
      simp [divContent] at hcard
      obtain ⟨rfl, rfl, rfl⟩ : n = 1 ∧ m = 1 ∧ l = 1 := by omega
      simp [divContent, Multiset.count_cons, Multiset.count_singleton, hij, hji] at hi hj
      split_ifs at hi hj <;> first
        | omega
        | (subst_vars
           first
             | exact absurd rfl hij
             | exact absurd rfl hji
             | simp [hij, hji])
    · have hn : 0 < n := hw (a, n) (by simp)
      have hm : 0 < m := hw (b, m) (by simp)
      have hl : 0 < l := hw (e, l) (by simp)
      have hr : 0 < r := hw (f, r) (by simp)
      simp [divContent] at hcard
      omega
  · rintro (rfl | rfl | rfl | rfl | rfl) <;>
      simp [divContent, two_nsmul, Multiset.insert_eq_cons, ← Multiset.singleton_add] <;> abel

/-- Example. `Seqd(2i + j) = {iij, iji, jii, i^(2)j, ji^(2)}` for vertices `i ≠ j`: the classes
`[P_w]` of the divided power sequences `w` of content `2i + j`, with positive exponents, are the
classes of these five sequences. -/
theorem divClass_image_two_one {i j : I} (hij : i ≠ j) :
    (fun w => K0.divClass c Q w) '' {w | (∀ p ∈ w, 0 < p.2) ∧ divContent w = {i, i, j}} =
      {K0.divClass c Q [(i, 1), (i, 1), (j, 1)], K0.divClass c Q [(i, 1), (j, 1), (i, 1)],
        K0.divClass c Q [(j, 1), (i, 1), (i, 1)], K0.divClass c Q [(i, 2), (j, 1)],
        K0.divClass c Q [(j, 1), (i, 2)]} := by
  ext x
  constructor
  · rintro ⟨w, ⟨hw, h⟩, rfl⟩
    rcases (divContent_eq_two_one_iff hij w hw).1 h with rfl | rfl | rfl | rfl | rfl <;> simp
  · have key : ∀ w : List (I × ℕ), (w = [(i, 1), (i, 1), (j, 1)] ∨ w = [(i, 1), (j, 1), (i, 1)] ∨
        w = [(j, 1), (i, 1), (i, 1)] ∨ w = [(i, 2), (j, 1)] ∨ w = [(j, 1), (i, 2)]) →
        K0.divClass c Q w ∈ (fun w => K0.divClass c Q w) ''
          {w | (∀ p ∈ w, 0 < p.2) ∧ divContent w = {i, i, j}} := fun w h => by
      have hw : ∀ p ∈ w, 0 < p.2 := by
        rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
      exact ⟨w, ⟨hw, (divContent_eq_two_one_iff hij w hw).2 h⟩, rfl⟩
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact key _ (Or.inl rfl)
    · exact key _ (Or.inr (Or.inl rfl))
    · exact key _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact key _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact key _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- Value. In `K₀(R(2i + j))`, `[P_{iij}] = (q + q⁻¹) [P_{i^(2)j}]` and
`[P_{jii}] = (q + q⁻¹) [P_{ji^(2)}]`. -/
theorem divClass_single_single_single (i j : I) :
    K0.divClass c Q [(i, 1), (i, 1), (j, 1)] =
        (T 1 + T (-1) : ℤ[T;T⁻¹]) • K0.divClass c Q [(i, 2), (j, 1)] ∧
      K0.divClass c Q [(j, 1), (i, 1), (i, 1)] =
        (T 1 + T (-1) : ℤ[T;T⁻¹]) • K0.divClass c Q [(j, 1), (i, 2)] := by
  refine ⟨divClass_single_single_cons c Q i [(j, 1)], ?_⟩
  rw [divClass_cons, divClass_single_single, mul_smul_comm, ← divClass_cons]

/-- Value. `[P_{iji}] = [P_{i^(2)j}] + [P_{ji^(2)}]` in `K₀(R(2i + j))` for vertices `i ≠ j`
with `i · j = -1` and `Q_{ij} = Q_{ji} = u + v`. -/
theorem divClass_single_single_single_of_neg_one {i j : I} (hij : i ≠ j)
    (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1)
    (hQ' : Q j i = MvPolynomial.X 0 + MvPolynomial.X 1) (h1 : c i j = -1) :
    K0.divClass c Q [(i, 1), (j, 1), (i, 1)] =
      K0.divClass c Q [(i, 2), (j, 1)] + K0.divClass c Q [(j, 1), (i, 2)] := by
  rw [divClass_cons, divClass_cons c Q (j, 1), ← mul_assoc,
    divClass_single_mul_single_mul_single c Q hij hQ hQ' h1, ← divClass_cons, ← divClass_cons]

/-- Example. For two different vertices `i`, `j` of a graph that are not joined by an edge, the
classes `[P_i]` and `[P_j]` commute in the ring `K₀(R)` of the graph. -/
theorem divClass_single_mul_comm_graph (G : SimpleGraph I) {i j : I} (hij : i ≠ j)
    (hadj : ¬ G.Adj i j) :
    K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(j, 1)] =
      K0.divClass (graphForm G) (graphDatum G) [(j, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(i, 1)] := by
  refine divClass_single_mul_comm (graphForm G) (graphDatum G) hij ?_ ?_ ?_
  · unfold graphDatum
    rw [if_neg hij, if_neg hadj]
  · unfold graphDatum
    rw [if_neg hij.symm, if_neg fun h => hadj h.symm]
  · unfold graphForm
    rw [if_neg hij, if_neg hadj]

/-- Example. For two vertices `i`, `j` of a graph that are joined by an edge, the classes
`[P_i]` and `[P_j]` do not commute in the ring `K₀(R)` of the graph. -/
theorem divClass_single_mul_ne_graph [Nontrivial k] (G : SimpleGraph I) {i j : I}
    (hadj : G.Adj i j) :
    K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(j, 1)] ≠
      K0.divClass (graphForm G) (graphDatum G) [(j, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(i, 1)] := by
  refine divClass_single_mul_ne (graphForm G) (graphDatum G) hadj.ne ?_
  unfold graphDatum
  rw [if_neg hadj.ne, if_pos hadj, MvPolynomial.coeff_add, MvPolynomial.coeff_zero_X,
    MvPolynomial.coeff_zero_X, add_zero]

/-- Example. For two vertices `i`, `j` of a graph that are joined by an edge, the classes
satisfy the quantum Serre relation `[P_i] [P_j] [P_i] = [P_{i^(2)}] [P_j] + [P_j] [P_{i^(2)}]`
in the ring `K₀(R)` of the graph. -/
theorem divClass_single_mul_single_mul_single_graph (G : SimpleGraph I) {i j : I}
    (hadj : G.Adj i j) :
    K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(j, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(i, 1)] =
      K0.divClass (graphForm G) (graphDatum G) [(i, 2)] *
          K0.divClass (graphForm G) (graphDatum G) [(j, 1)] +
        K0.divClass (graphForm G) (graphDatum G) [(j, 1)] *
          K0.divClass (graphForm G) (graphDatum G) [(i, 2)] := by
  refine divClass_single_mul_single_mul_single (graphForm G) (graphDatum G) hadj.ne ?_ ?_ ?_
  · unfold graphDatum
    rw [if_neg hadj.ne, if_pos hadj]
  · unfold graphDatum
    rw [if_neg hadj.ne.symm, if_pos hadj.symm]
  · unfold graphForm
    rw [if_neg hadj.ne, if_pos hadj]

/-- Example. For two vertices `i`, `j` of a graph joined by an edge, the classes `[P_w]` of the
sequences `w` of `Seqd(2i + j)` lie in the span over `ℤ[q, q⁻¹]` of `[P_{i^(2)j}]` and
`[P_{ji^(2)}]`. -/
theorem divClass_mem_span_graph (G : SimpleGraph I) {i j : I} (hadj : G.Adj i j)
    {w : List (I × ℕ)} (hw : ∀ p ∈ w, 0 < p.2) (h : divContent w = {i, i, j}) :
    K0.divClass (graphForm G) (graphDatum (k := k) G) w ∈ Submodule.span ℤ[T;T⁻¹]
      {K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2), (j, 1)],
        K0.divClass (graphForm G) (graphDatum (k := k) G) [(j, 1), (i, 2)]} := by
  have h₁ : K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2), (j, 1)] ∈
      Submodule.span ℤ[T;T⁻¹] {K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2), (j, 1)],
        K0.divClass (graphForm G) (graphDatum (k := k) G) [(j, 1), (i, 2)]} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have h₂ : K0.divClass (graphForm G) (graphDatum (k := k) G) [(j, 1), (i, 2)] ∈
      Submodule.span ℤ[T;T⁻¹] {K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2), (j, 1)],
        K0.divClass (graphForm G) (graphDatum (k := k) G) [(j, 1), (i, 2)]} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  rcases (divContent_eq_two_one_iff hadj.ne w hw).1 h with rfl | rfl | rfl | rfl | rfl
  · rw [(divClass_single_single_single (graphForm G) (graphDatum G) i j).1]
    exact Submodule.smul_mem _ _ h₁
  · rw [divClass_single_single_single_of_neg_one (graphForm G) (graphDatum G) hadj.ne
      (by unfold graphDatum; rw [if_neg hadj.ne, if_pos hadj])
      (by unfold graphDatum; rw [if_neg hadj.ne.symm, if_pos hadj.symm])
      (by unfold graphForm; rw [if_neg hadj.ne, if_pos hadj])]
    exact add_mem h₁ h₂
  · rw [(divClass_single_single_single (graphForm G) (graphDatum G) i j).2]
    exact Submodule.smul_mem _ _ h₂
  · exact h₁
  · exact h₂

/-- Example. `[P_{…ij…}] = [P_{…ji…}]` for two different vertices `i`, `j` of a graph that are
not joined by an edge, inside any divided power sequence: the isomorphism
`P_{…ij…} ≅ P_{…ji…}` of Khovanov and Lauda for `i · j = 0`. -/
theorem divClass_append_swap_graph (G : SimpleGraph I) {i j : I} (hij : i ≠ j)
    (hadj : ¬ G.Adj i j) (w w' : List (I × ℕ)) :
    K0.divClass (graphForm G) (graphDatum (k := k) G) (w ++ (i, 1) :: (j, 1) :: w') =
      K0.divClass (graphForm G) (graphDatum G) (w ++ (j, 1) :: (i, 1) :: w') := by
  rw [divClass_append, divClass_append]
  congr 1
  rw [divClass_cons _ _ (i, 1), divClass_cons _ _ (j, 1) w',
    divClass_cons _ _ (j, 1) ((i, 1) :: w'), divClass_cons _ _ (i, 1) w', ← mul_assoc,
    ← mul_assoc, divClass_single_mul_comm_graph G hij hadj]

/-- Example. `[P_{…iji…}] = [P_{…i^(2)j…}] + [P_{…ji^(2)…}]` for two vertices `i`, `j` of a graph
joined by an edge, inside any divided power sequence: the isomorphism
`P_{…iji…} ≅ P_{…i^(2)j…} ⊕ P_{…ji^(2)…}` of Khovanov and Lauda for `i · j = -1`. -/
theorem divClass_append_serre_graph (G : SimpleGraph I) {i j : I} (hadj : G.Adj i j)
    (w w' : List (I × ℕ)) :
    K0.divClass (graphForm G) (graphDatum (k := k) G)
        (w ++ (i, 1) :: (j, 1) :: (i, 1) :: w') =
      K0.divClass (graphForm G) (graphDatum G) (w ++ (i, 2) :: (j, 1) :: w') +
        K0.divClass (graphForm G) (graphDatum G) (w ++ (j, 1) :: (i, 2) :: w') := by
  rw [divClass_append, divClass_append, divClass_append, ← mul_add]
  congr 1
  rw [divClass_cons _ _ (i, 1), divClass_cons _ _ (j, 1) ((i, 1) :: w'),
    divClass_cons _ _ (i, 1) w', divClass_cons _ _ (i, 2) ((j, 1) :: w'),
    divClass_cons _ _ (j, 1) w', divClass_cons _ _ (j, 1) ((i, 2) :: w'),
    divClass_cons _ _ (i, 2) w', ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    divClass_single_mul_single_mul_single_graph G hadj, add_mul]

/-- Value. `[n]! [P_{i^(n)}] = [P_i]^n` for every `n`, with the balanced quantum factorial
`[n]!` in `q`: the module `P_{i ⋯ i}` is the direct sum of `n!` shifted copies of
`P_{i^(n)}`. -/
theorem qFactorial_smul_divClass (i : I) (n : ℕ) :
    (QuantumGroup.qFactorial (isUnit_T (R := ℤ) 1).unit n : ℤ[T;T⁻¹]) •
        K0.divClass c Q [(i, n)] = K0.divClass c Q [(i, 1)] ^ n :=
  K0.qFactorial_smul_divClass c Q i n

/-- Example. The summands `K₀(R(ν))`, for `ν` in `ℕ[I]`, make `K₀(R)` a graded algebra over
`ℤ[q, q⁻¹]`, in which the class `[P_i]` of a divided power sequence `i` is homogeneous, of
degree the content of `i`. -/
theorem nonempty_gradedAlgebra_and_divClass_mem (w : List (I × ℕ)) :
    Nonempty (GradedAlgebra fun ν : I →₀ ℕ => LinearMap.range
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))) ∧
    K0.divClass c Q w ∈ LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
      (Finsupp.toMultiset (Multiset.toFinsupp (divContent w)))) :=
  ⟨⟨K0.gradedAlgebra c Q⟩,
    K0.lof_mem_range c Q (Multiset.toFinsupp_toMultiset (divContent w)).symm _⟩

end Divided

section Bar

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [hc : Fact (∀ i j, c i j = c j i)]

omit hc in
/-- An additive map with the values that define the bar involution on `K₀(R(ν))` is the map
induced by the duality. -/
theorem IsBar.eq_dualHom {ν : Multiset I} {β : K₀ c Q ν →+ K₀ c Q ν} (h : K0.IsBar c Q ν β)
    (hψ : ∀ a b, (psi Q ν).toAddMonoidHom (a * b) =
      (psi Q ν).toAddMonoidHom b * (psi Q ν).toAddMonoidHom a)
    (hdeg : ∀ (m : ℤ) (a : KLRAlgebra Q ν), a ∈ grading c Q ν m →
      (psi Q ν).toAddMonoidHom a ∈ grading c Q ν m) :
    β = dualHom (𝒜 := grading c Q ν) (psi Q ν).toAddMonoidHom hψ hdeg := by
  refine hom_ext_ofMatrix fun n d p hp hd => ?_
  have h1 := h (Fin n) d p hp hd (IdemModule.dual (psi Q ν).toAddMonoidHom p)
    (Datum.idem (Datum.dual (psi Q ν).toAddMonoidHom hψ hdeg ⟨d, p, hp, hd⟩))
    (Datum.homog (Datum.dual (psi Q ν).toAddMonoidHom hψ hdeg ⟨d, p, hp, hd⟩))
    (fun _ _ => rfl)
  exact h1.trans (dualHom_ofIdem (psi Q ν).toAddMonoidHom hψ hdeg (P := ⟨d, p, hp, hd⟩)).symm

/-- Property. There is only one additive map of `K₀(R(ν))` with the values that define the
bar involution. -/
theorem isBar_unique {ν : Multiset I} {β β' : K₀ c Q ν →+ K₀ c Q ν} (h : K0.IsBar c Q ν β)
    (h' : K0.IsBar c Q ν β') : β = β' :=
  (IsBar.eq_dualHom c Q h (psi_mul Q) (fun _ _ hx => psi_mem_grading Q c hc.out hx)).trans
    (IsBar.eq_dualHom c Q h' (psi_mul Q) (fun _ _ hx => psi_mem_grading Q c hc.out hx)).symm

theorem IsBar.map_T_smul {ν : Multiset I} {β : K₀ c Q ν →+ K₀ c Q ν} (h : K0.IsBar c Q ν β)
    (a : ℤ) (y : K₀ c Q ν) : β ((T a : ℤ[T;T⁻¹]) • y) = (T (-a) : ℤ[T;T⁻¹]) • β y := by
  have hψ : ∀ a b, (psi Q ν).toAddMonoidHom (a * b) =
      (psi Q ν).toAddMonoidHom b * (psi Q ν).toAddMonoidHom a := psi_mul Q
  have hdeg : ∀ (m : ℤ) (a : KLRAlgebra Q ν), a ∈ grading c Q ν m →
      (psi Q ν).toAddMonoidHom a ∈ grading c Q ν m := fun _ _ hx => psi_mem_grading Q c hc.out hx
  obtain rfl := IsBar.eq_dualHom c Q h hψ hdeg
  exact dualHom_T_smul _ hψ hdeg a y

theorem IsBar.apply_apply {ν : Multiset I} {β : K₀ c Q ν →+ K₀ c Q ν} (h : K0.IsBar c Q ν β)
    (y : K₀ c Q ν) : β (β y) = y := by
  have hψ : ∀ a b, (psi Q ν).toAddMonoidHom (a * b) =
      (psi Q ν).toAddMonoidHom b * (psi Q ν).toAddMonoidHom a := psi_mul Q
  have hdeg : ∀ (m : ℤ) (a : KLRAlgebra Q ν), a ∈ grading c Q ν m →
      (psi Q ν).toAddMonoidHom a ∈ grading c Q ν m := fun _ _ hx => psi_mem_grading Q c hc.out hx
  obtain rfl := IsBar.eq_dualHom c Q h hψ hdeg
  have h2 : (dualHom (𝒜 := grading c Q ν) (psi Q ν).toAddMonoidHom hψ hdeg).comp
      (dualHom (psi Q ν).toAddMonoidHom hψ hdeg) = AddMonoidHom.id _ := by
    refine hom_ext_ofIdem fun n P => ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, dualHom_ofIdem, dualHom_ofIdem]
    refine congrArg ofIdem (Datum.ext' ?_ ?_)
    · funext i
      simp [Datum.dual]
    · ext i j
      simp [Datum.dual, IdemModule.dual, psi_psi]
  exact DFunLike.congr_fun h2 y

variable [DecidableEq I]

/-- The bar involution on the summand `K₀(R(ν))` is the additive map with the values that
define it. -/
theorem bar_of (ν : Multiset I) (x : K₀ c Q ν) :
    K0.bar c Q (DirectSum.of (K₀ c Q) ν x) =
      DirectSum.of (K₀ c Q) ν ((K0.exists_isBar c Q ν).choose x) :=
  DirectSum.map_of _ ν x

/-- Value. The bar involution sends the class of a finitely generated graded projective module
`P` to the class of its dual `Hom(P, R(ν))^ψ`. -/
theorem bar_of_projectiveDual {ν : Multiset I} {P : GradedModuleCatB (grading c Q ν)}
    (hP : GradedModuleCatB.isFGProjective (grading c Q ν) P) :
    K0.bar c Q (DirectSum.of (K₀ c Q) ν (KTheory.GradedK0.of P hP)) =
      DirectSum.of (K₀ c Q) ν (KTheory.GradedK0.of (projectiveDual c Q ν P)
        (isFGProjective_dual c Q ν hP)) :=
  K0.bar_of_of c Q ν hP

omit [Fact (IsHomogeneous c Q)] hc [DecidableEq I] in
/-- The transpose of `ψ(p)` is idempotent when `p` is. -/
theorem psiTranspose_mul_self {ν : Multiset I} {ι : Type} [Fintype ι]
    {p : Matrix ι ι (KLRAlgebra Q ν)} (hp : p * p = p) :
    (Matrix.of fun i j => psi Q ν (p j i)) * (Matrix.of fun i j => psi Q ν (p j i)) =
      Matrix.of fun i j => psi Q ν (p j i) := by
  have h := dual_mul (psi Q ν).toAddMonoidHom (psi_mul Q) p p
  rw [hp] at h
  exact h.symm

omit [Fact (IsHomogeneous c Q)] [DecidableEq I] in
/-- The transpose of `ψ(p)` is homogeneous for the negated shifts, `ψ` preserving degrees. -/
theorem psiTranspose_isHomog {ν : Multiset I} {ι : Type} {d : ι → ℤ}
    {p : Matrix ι ι (KLRAlgebra Q ν)} (hd : IsHomog (grading c Q ν) d d p) :
    IsHomog (grading c Q ν) (fun i : ι => -d i) (fun i : ι => -d i)
      (Matrix.of fun i j => psi Q ν (p j i)) :=
  IsHomog.dual (ψ := (psi Q ν).toAddMonoidHom) (fun _ _ hx => psi_mem_grading Q c hc.out hx) hd

/-- Value. The bar involution sends the class of the module cut out by `p` with shifts `d` to
the class of the module cut out by the transpose of `ψ(p)` with shifts `-d`. -/
theorem bar_of_ofMatrix {ν : Multiset I} {ι : Type} [Fintype ι] (d : ι → ℤ)
    (p : Matrix ι ι (KLRAlgebra Q ν)) (hp : p * p = p) (hd : IsHomog (grading c Q ν) d d p) :
    K0.bar c Q (DirectSum.of (K₀ c Q) ν (ofMatrix d p hp hd)) =
      DirectSum.of (K₀ c Q) ν (ofMatrix (fun i : ι => -d i)
        (Matrix.of fun i j => psi Q ν (p j i)) (psiTranspose_mul_self Q hp)
        (psiTranspose_isHomog c Q hd)) :=
  (bar_of c Q ν _).trans (congrArg (DirectSum.of (K₀ c Q) ν)
    ((K0.exists_isBar c Q ν).choose_spec ι d p hp hd _ _ _ fun _ _ => rfl))

/-- Value. The bar involution sends the class of `P_i{a}` to the class of `P_i{-a}`, for a
sequence `i` and `P_i = R(ν) 1_i`: the modules `P_i` are self-dual. -/
theorem bar_idem {ν : Multiset I} (s : Seq ν) (a : ℤ) :
    K0.bar c Q (DirectSum.of (K₀ c Q) ν
        (ofMatrix (fun _ : Unit => a) (Matrix.of fun _ _ : Unit => idem Q s)
          (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
          (IsHomog.single (idem_mem_grading c Q ν s) a))) =
      DirectSum.of (K₀ c Q) ν
        (ofMatrix (fun _ : Unit => -a) (Matrix.of fun _ _ : Unit => idem Q s)
          (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
          (IsHomog.single (idem_mem_grading c Q ν s) (-a))) :=
  (bar_of_ofMatrix c Q _ _ _ _).trans (congrArg (DirectSum.of (K₀ c Q) ν)
    (ofMatrix_congr rfl (Matrix.ext fun _ _ => psi_idem Q s) _ _ _ _))

/-- Value. The bar involution fixes the unit `[R(0)]`. -/
theorem bar_one : K0.bar c Q 1 = 1 := by
  rw [one_eq]
  refine (bar_of_ofMatrix c Q (ν := 0) (fun _ : Unit => (0 : ℤ)) (Matrix.of fun _ _ => 1)
    _ _).trans ?_
  exact congrArg (DirectSum.of (K₀ c Q) 0) (ofMatrix_congr (funext fun _ => neg_zero)
    (Matrix.ext fun _ _ => psi_one Q) _ _ _ _)

/-- Property. The choice in the bar involution is harmless: on the summand `K₀(R(ν))` it is
every additive map with the values that define it. -/
theorem bar_of_eq_of_isBar {ν : Multiset I} {β : K₀ c Q ν →+ K₀ c Q ν} (h : K0.IsBar c Q ν β)
    (x : K₀ c Q ν) :
    K0.bar c Q (DirectSum.of (K₀ c Q) ν x) = DirectSum.of (K₀ c Q) ν (β x) := by
  rw [bar_of, isBar_unique c Q (K0.exists_isBar c Q ν).choose_spec h]

/-- Property. The bar involution is the only additive map of `K₀(R)` with the values of
`bar_of_ofMatrix` on the classes of the modules cut out by homogeneous idempotent matrices:
these classes generate `K₀(R)`. -/
theorem bar_unique (β : (⨁ ν, K₀ c Q ν) →+ ⨁ ν, K₀ c Q ν)
    (h : ∀ (ν : Multiset I) (n : ℕ) (d : Fin n → ℤ)
      (p : Matrix (Fin n) (Fin n) (KLRAlgebra Q ν)) (hp : p * p = p)
      (hd : IsHomog (grading c Q ν) d d p),
      β (DirectSum.of (K₀ c Q) ν (ofMatrix d p hp hd)) =
        DirectSum.of (K₀ c Q) ν (ofMatrix (fun i => -d i)
          (Matrix.of fun i j => psi Q ν (p j i)) (psiTranspose_mul_self Q hp)
          (psiTranspose_isHomog c Q hd))) :
    β = K0.bar c Q :=
  DirectSum.addHom_ext' fun ν => hom_ext_ofMatrix fun n d p hp hd =>
    (h ν n d p hp hd).trans (bar_of_ofMatrix c Q d p hp hd).symm

/-- Property. The bar involution is given on the class of every finitely generated graded
projective `R(ν)`-module `M`: the class of `M` is the class of a module cut out by a
homogeneous idempotent matrix `p` with shifts `d`, and `bar [M]` is the class of the module cut
out by the transpose of `ψ(p)` with shifts `-d`. -/
theorem exists_bar_of_eq {ν : Multiset I} (M : GradedModuleCatB (grading c Q ν))
    (hM : GradedModuleCatB.isFGProjective (grading c Q ν) M) :
    ∃ (n : ℕ) (d : Fin n → ℤ) (p : Matrix (Fin n) (Fin n) (KLRAlgebra Q ν)) (hp : p * p = p)
      (hd : IsHomog (grading c Q ν) d d p),
      (KTheory.GradedK0.of M hM : K₀ c Q ν) = ofMatrix d p hp hd ∧
      K0.bar c Q (DirectSum.of (K₀ c Q) ν (KTheory.GradedK0.of M hM)) =
        DirectSum.of (K₀ c Q) ν (ofMatrix (fun i => -d i)
          (Matrix.of fun i j => psi Q ν (p j i)) (psiTranspose_mul_self Q hp)
          (psiTranspose_isHomog c Q hd)) := by
  obtain ⟨n, P, hP⟩ := exists_of_eq_ofIdem (𝒜 := grading c Q ν) ⟨M, hM⟩
  have hP' : (KTheory.GradedK0.of M hM : K₀ c Q ν) =
      ofMatrix P.shift P.matrix P.idem P.homog := hP
  refine ⟨n, P.shift, P.matrix, P.idem, P.homog, hP', ?_⟩
  rw [hP']
  exact bar_of_ofMatrix c Q _ _ _ _

/-- Property. The bar involution is antilinear: `bar (q ^ a x) = q ^ (-a) bar x`. -/
theorem bar_T_smul (a : ℤ) (x : ⨁ ν, K₀ c Q ν) :
    K0.bar c Q ((T a : ℤ[T;T⁻¹]) • x) = (T (-a) : ℤ[T;T⁻¹]) • K0.bar c Q x := by
  have h : (K0.bar c Q).comp (DistribSMul.toAddMonoidHom _ (T a : ℤ[T;T⁻¹])) =
      (DistribSMul.toAddMonoidHom _ (T (-a) : ℤ[T;T⁻¹])).comp (K0.bar c Q) := by
    refine DirectSum.addHom_ext fun ν y => ?_
    simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
    rw [← DirectSum.of_smul, bar_of, bar_of]
    exact (congrArg (DirectSum.of (K₀ c Q) ν)
      (IsBar.map_T_smul c Q (K0.exists_isBar c Q ν).choose_spec a y)).trans
      (DirectSum.of_smul _ _ _ _)
  exact DFunLike.congr_fun h x

/-- Property. The bar involution is an involution. -/
theorem bar_bar (x : ⨁ ν, K₀ c Q ν) : K0.bar c Q (K0.bar c Q x) = x := by
  have h : (K0.bar c Q).comp (K0.bar c Q) = AddMonoidHom.id _ := by
    refine DirectSum.addHom_ext fun ν y => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    rw [bar_of, bar_of]
    exact congrArg _ (IsBar.apply_apply c Q (K0.exists_isBar c Q ν).choose_spec y)
  exact DFunLike.congr_fun h x

/-- Value. The class `[P_i]` of a vertex `i` is fixed by the bar involution. -/
theorem bar_divClass_single [Fact (∀ i, c i i = 2)] (i : I) :
    K0.bar c Q (K0.divClass c Q [(i, 1)]) = K0.divClass c Q [(i, 1)] := by
  rw [divClass_single]
  refine (bar_of_ofMatrix c Q _ _ _ _).trans (congrArg (DirectSum.of (K₀ c Q) _) ?_)
  exact ofMatrix_congr (funext fun _ => neg_zero) (Matrix.ext fun _ _ => psi_one Q) _ _ _ _

/-- Value. The class `[P_{i^(2)}]` is fixed by the bar involution: the dual of
`P_{i^(2)} = R(2i) ψ(e_{i,2}) {-1}` is `R(2i) e_{i,2} {1}`, and right multiplication by `x_1`
and by `τ_1` are inverse isomorphisms between `R(2i) e_{i,2} {1}` and `P_{i^(2)}`. -/
theorem bar_divClass_two [hd : Fact (∀ i, c i i = 2)] (i : I) :
    K0.bar c Q (K0.divClass c Q [(i, 2)]) = K0.divClass c Q [(i, 2)] := by
  have hi := forall_mem_divContent_two i
  let a : Fin (Multiset.card (divContent [(i, 2)]) - 1) :=
    ⟨0, by rw [card_divContent_two]; decide⟩
  have he : divIdem Q [(i, 2)] = dotSum Q (lo a) * crossSum Q a := by
    rw [divIdem_two]
    exact congr_nilIdem_two Q i _ a
  have hψ : psi Q (divContent [(i, 2)]) (divIdem Q [(i, 2)]) =
      crossSum Q a * dotSum Q (lo a) := by
    rw [he, psi_mul, psi_dotSum, psi_crossSum]
  have key := K0.ofMatrix_dotSum_mul_crossSum c Q hi a (-1)
  rw [hd.out i] at key
  unfold K0.divClass
  refine (bar_of_ofMatrix c Q _ _ _ _).trans (congrArg (DirectSum.of (K₀ c Q) _) ?_)
  refine Eq.trans (ofMatrix_congr (funext fun _ => ?_) (Matrix.ext fun _ _ => ?_) _ _ _ _)
    (key.trans (ofMatrix_congr (funext fun _ => ?_)
      (congrArg (fun x => Matrix.of fun _ _ : Unit => x) hψ.symm) _ _ _ _))
  · rw [divShift_two]
    rfl
  · rw [Matrix.of_apply, Matrix.of_apply, psi_psi, he, Matrix.of_apply]
  · rw [divShift_two]

/-- Property. The bar involution is multiplicative, `bar (x y) = bar x · bar y`: the dual of an
induced module `Ind (M ⊠ N)` is induced from the duals of `M` and `N`. -/
theorem bar_mul (x y : ⨁ ν, K₀ c Q ν) :
    K0.bar c Q (x * y) = K0.bar c Q x * K0.bar c Q y := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
  | of ν a =>
    induction y using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
    | of ν' b =>
      rw [of_mul_of, bar_of, bar_of, bar_of, of_mul_of]
      refine congrArg _ ?_
      rw [IsBar.eq_dualHom c Q (K0.exists_isBar c Q (ν + ν')).choose_spec (psi_mul Q)
          (fun _ _ hx => psi_mem_grading Q c hc.out hx),
        IsBar.eq_dualHom c Q (K0.exists_isBar c Q ν).choose_spec (psi_mul Q)
          (fun _ _ hx => psi_mem_grading Q c hc.out hx),
        IsBar.eq_dualHom c Q (K0.exists_isBar c Q ν').choose_spec (psi_mul Q)
          (fun _ _ hx => psi_mem_grading Q c hc.out hx)]
      exact K0.dualHom_ind c Q hc.out a b

omit [Fact (IsHomogeneous c Q)] hc [DecidableEq I] in
theorem forall_mem_divContent_singleton (i : I) (n : ℕ) :
    ∀ x ∈ divContent [(i, n)], x = i := fun x hx => by
  have h : divContent [(i, n)] = Multiset.replicate n i := by
    simp [divContent, Multiset.nsmul_singleton]
  rw [h] at hx
  exact Multiset.eq_of_mem_replicate hx

omit [Fact (IsHomogeneous c Q)] hc [DecidableEq I] in
theorem card_divContent_singleton (i : I) (n : ℕ) :
    Multiset.card (divContent [(i, n)]) = n := by
  simp [divContent]

/-- Value. The class `[P_{i^(n)}]` of a divided power is fixed by the bar involution, for every
`n`: the dual of `P_{i^(n)} = R(n i) ψ(e_{i,n}) {-n(n-1)/2}` is `R(n i) e_{i,n} {n(n-1)/2}`, and
right multiplication by `x_1^{n-1} ⋯ x_{n-1}` and by `τ_{w_0}` are inverse isomorphisms
between `R(n i) e_{i,n} {n(n-1)/2}` and `P_{i^(n)}`. -/
theorem bar_divClass_singleton [hd : Fact (∀ i, c i i = 2)] (i : I) (n : ℕ) :
    K0.bar c Q (K0.divClass c Q [(i, n)]) = K0.divClass c Q [(i, n)] := by
  have hi := forall_mem_divContent_singleton i n
  have hi' : ∀ x ∈ divContent [(i, n)], ∀ y ∈ divContent [(i, n)], x = y :=
    fun x hx y hy => (hi x hx).trans (hi y hy).symm
  have he : divIdem Q [(i, n)] =
      stairDots Q (divContent [(i, n)]) * longCross Q (divContent [(i, n)]) := by
    rw [divIdem_singleton]
    change congr Q _ (stairDots Q _ * longCross Q _) = _
    rw [map_mul, congr_stairDots, congr_longCross]
    rfl
  have hψ : psi Q (divContent [(i, n)]) (divIdem Q [(i, n)]) =
      longCross Q (divContent [(i, n)]) * stairDots Q (divContent [(i, n)]) := by
    rw [he, psi_stairDots_mul_longCross Q hi']
  have key := K0.ofMatrix_stairDots_mul_longCross Q c hi (divShift [(i, n)])
  rw [hd.out i] at key
  unfold K0.divClass
  refine (bar_of_ofMatrix c Q _ _ _ _).trans (congrArg (DirectSum.of (K₀ c Q) _) ?_)
  refine Eq.trans (ofMatrix_congr (funext fun _ => ?_) (Matrix.ext fun _ _ => ?_) _ _ _ _)
    (key.trans (ofMatrix_congr (funext fun _ => ?_)
      (congrArg (fun x => Matrix.of fun _ _ : Unit => x) hψ.symm) _ _ _ _))
  · exact neg_neg _
  · rw [Matrix.of_apply, Matrix.of_apply, psi_psi, he, Matrix.of_apply]
  · rw [card_divContent_singleton, ← Nat.cast_sum, Finset.sum_range_id]
    simp only [divShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring

/-- Value. The class `[P_i]` of every divided power sequence `i = i₁^(n₁) ⋯ i_r^(n_r)` is fixed by
the bar involution, as the product `θ_{i₁}^(n₁) ⋯ θ_{i_r}^(n_r)` of divided powers is fixed by
the bar involution of Lusztig's algebra. -/
theorem bar_divClass [hd : Fact (∀ i, c i i = 2)] (w : List (I × ℕ)) :
    K0.bar c Q (K0.divClass c Q w) = K0.divClass c Q w := by
  induction w with
  | nil => rw [divClass_nil, bar_one]
  | cons p w ih => rw [divClass_cons, bar_mul, ih, bar_divClass_singleton]

/-- Value. The class `[P_{ii}]` of the sequence `ii` is fixed by the bar involution. -/
theorem bar_divClass_single_single [hd : Fact (∀ i, c i i = 2)] (i : I) :
    K0.bar c Q (K0.divClass c Q [(i, 1), (i, 1)]) = K0.divClass c Q [(i, 1), (i, 1)] :=
  bar_divClass c Q _

/-- Example. For a graph `G`, the case of Khovanov and Lauda, the bar involution of `K₀(R)`
fixes the class `[P_i]` of every divided power sequence `i`. -/
theorem bar_divClass_graph (G : SimpleGraph I) (w : List (I × ℕ)) :
    K0.bar (graphForm G) (graphDatum (k := k) G)
        (K0.divClass (graphForm G) (graphDatum G) w) =
      K0.divClass (graphForm G) (graphDatum G) w :=
  bar_divClass _ _ w

end Bar

section Comul

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- Property. There is at most one linear map `K₀(R(ν' + ν'')) → K₀(R(ν')) ⊗ K₀(R(ν''))`
induced by restriction. -/
theorem isRestriction_unique {ν' ν'' : Multiset I}
    {Δ Δ' : K₀ c Q (ν' + ν'') →ₗ[ℤ[T;T⁻¹]] K₀ c Q ν' ⊗[ℤ[T;T⁻¹]] K₀ c Q ν''}
    (h : IsRestriction c Q ν' ν'' Δ) (h' : IsRestriction c Q ν' ν'' Δ') : Δ = Δ' := by
  have key : Δ.toAddMonoidHom = Δ'.toAddMonoidHom := by
    refine KTheory.GradedK0.hom_ext fun M => ?_
    obtain ⟨n, M', N', hM, hN, hdec⟩ := h.1 M.obj M.property
    exact (h.2 M.obj M.property n M' N' hM hN hdec).trans
      (h'.2 M.obj M.property n M' N' hM hN hdec).symm
  exact LinearMap.toAddMonoidHom_injective key

variable [DecidableEq I]

/-- Property. There is at most one comultiplication `[Res]` on `K₀(R)`. -/
theorem isComul_unique {Δ Δ' : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (h : K0.IsComul c Q Δ) (h' : K0.IsComul c Q Δ') : Δ = Δ' := by
  obtain ⟨res, hres, hΔ⟩ := h
  obtain ⟨res', hres', hΔ'⟩ := h'
  refine DirectSum.linearMap_ext _ fun ν => LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hΔ, hΔ']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [isRestriction_unique c Q (hres p.1 p.2) (hres' p.1 p.2)]

/-- Property. There is a comultiplication `[Res]` on `K₀(R)` as soon as restriction induces a
linear map on every summand. -/
theorem exists_isComul (h : ∀ ν' ν'' : Multiset I, ∃ res, IsRestriction c Q ν' ν'' res) :
    ∃ Δ, K0.IsComul c Q Δ := by
  choose res hres using h
  refine ⟨DirectSum.toModule ℤ[T;T⁻¹] (Multiset I) _ fun ν =>
    ∑ p ∈ (Multiset.antidiagonal ν).toFinset,
      TensorProduct.map (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) p.1)
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) p.2) ∘ₗ
        res p.1 p.2 ∘ₗ DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (p.1 + p.2) ∘ₗ
          DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν, res, hres, fun ν x => ?_⟩
  rw [DirectSum.toModule_lof]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]

/-- The component in `K₀(R(μ')) ⊗ K₀(R(μ''))` of an element of `K₀(R(ν')) ⊗ K₀(R(ν''))` is
`0` unless `μ' = ν'` and `μ'' = ν''`. -/
theorem map_component_map_lof {ν' ν'' μ' μ'' : Multiset I} (h : ¬(ν' = μ' ∧ ν'' = μ''))
    (t : K₀ c Q ν' ⊗[ℤ[T;T⁻¹]] K₀ c Q ν'') :
    TensorProduct.map (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ')
        (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ'')
        (TensorProduct.map (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν')
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν'') t) = 0 := by
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  by_cases h1 : ν' = μ'
  · have h2 : ν'' ≠ μ'' := fun h2 => h ⟨h1, h2⟩
    rw [DirectSum.component_comp_lof ℤ[T;T⁻¹] μ'' ν'', dif_neg h2, TensorProduct.map_zero_right,
      LinearMap.zero_apply]
  · rw [DirectSum.component_comp_lof ℤ[T;T⁻¹] μ' ν', dif_neg h1, TensorProduct.map_zero_left,
      LinearMap.zero_apply]

/-- Value. For `x ∈ K₀(R(ν' + ν''))` the component of `[Res] x` in `K₀(R(ν')) ⊗ K₀(R(ν''))`
is the value at `x` of a linear map induced by the restriction `Res_{ν',ν''}`. -/
theorem IsComul.component_of {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ)
    (ν' ν'' : Multiset I) :
    ∃ res, IsRestriction c Q ν' ν'' res ∧ ∀ x : K₀ c Q (ν' + ν''),
      TensorProduct.map (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν')
        (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν'')
        (Δ (DirectSum.of (K₀ c Q) (ν' + ν'') x)) = res x := by
  obtain ⟨res, hres, hΔ⟩ := h
  refine ⟨res ν' ν'', hres ν' ν'', fun x => ?_⟩
  rw [← DirectSum.lof_eq_of ℤ[T;T⁻¹], hΔ, map_sum, Finset.sum_eq_single (ν', ν'')]
  · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, DirectSum.component_comp_lof_same,
      DirectSum.component_comp_lof_same, TensorProduct.map_id, LinearMap.id_apply,
      DirectSum.component.lof_self]
  · intro p _ hp
    exact map_component_map_lof c Q (fun h => hp (Prod.ext h.1 h.2)) _
  · intro h
    exact absurd (Multiset.mem_toFinset.2 (Multiset.mem_antidiagonal.2 rfl)) h

/-- Value. For `x ∈ K₀(R(ν))` the component of `[Res] x` in `K₀(R(μ')) ⊗ K₀(R(μ''))` is `0`
unless `μ' + μ'' = ν`. -/
theorem IsComul.component_of_ne {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ)
    {ν μ' μ'' : Multiset I} (hne : μ' + μ'' ≠ ν) (x : K₀ c Q ν) :
    TensorProduct.map (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ')
        (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ'')
        (Δ (DirectSum.of (K₀ c Q) ν x)) = 0 := by
  obtain ⟨res, hres, hΔ⟩ := h
  rw [← DirectSum.lof_eq_of ℤ[T;T⁻¹], hΔ, map_sum]
  refine Finset.sum_eq_zero fun p hp => map_component_map_lof c Q (fun h' => hne ?_) _
  rw [← h'.1, ← h'.2]
  exact Multiset.mem_antidiagonal.1 (Multiset.mem_toFinset.1 hp)

/-- Property. The existence of a comultiplication `[Res]` contains Proposition 2.19 of Khovanov
and Lauda in every weight: if there is one, then the restriction of every finitely generated
graded projective `R(ν' + ν'')`-module is a finite direct sum of outer tensor products
`M a ⊠ N a` of finitely generated graded projective modules. -/
theorem IsComul.exists_isRestrictionDecomposition {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ)
    (ν' ν'' : Multiset I) (X : GradedModuleCatB (grading c Q (ν' + ν'')))
    (hX : GradedModuleCatB.isFGProjective (grading c Q (ν' + ν'')) X) :
    ∃ (n : ℕ) (M : Fin n → GradedModuleCatB (grading c Q ν'))
      (N : Fin n → GradedModuleCatB (grading c Q ν'')),
      (∀ a, GradedModuleCatB.isFGProjective (grading c Q ν') (M a)) ∧
      (∀ a, GradedModuleCatB.isFGProjective (grading c Q ν'') (N a)) ∧
      IsRestrictionDecomposition c Q X M N := by
  obtain ⟨res, hres, -⟩ := h
  exact (hres ν' ν'').1 X hX

end Comul

section ComulZero

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- Example. For `ν' = ν'' = 0`, where `R(0) = k`, there is a map induced by restriction: it
sends a class `x` to `gdim x • ([R(0)] ⊗ [R(0)])`. -/
theorem isRestriction_resZero : IsRestriction c Q (0 : Multiset I) 0 (K0.resZero c Q) := by
  refine ⟨fun X hX => ⟨1, fun _ => X, fun _ => GradedModuleCatB.regular (grading c Q 0),
    fun _ => hX, fun _ => GradedModuleCatB.isFGProjective_regular,
    exists_restriction_decomposition_right c Q 0 X X (AddMonoidHom.id _) Function.bijective_id
      (fun r m => (congrArg (· • m) ((juxt_zero_zero Q r 1).trans (mul_one r))).symm)
      fun _ _ h => h⟩, fun X hX n M N hM hN h => ?_⟩
  obtain ⟨φ, -, h2, h3, h4⟩ := h
  exact K0.resZero_of c Q X hX M N hM hN φ h2 h3 h4

/-- Value. A map induced by restriction for `ν' = ν'' = 0` sends `[R(0)]` to
`[R(0)] ⊗ [R(0)]`. -/
theorem IsRestriction.apply_one
    {Δ : K₀ c Q ((0 : Multiset I) + 0) →ₗ[ℤ[T;T⁻¹]] K₀ c Q 0 ⊗[ℤ[T;T⁻¹]] K₀ c Q 0}
    (h : IsRestriction c Q (0 : Multiset I) 0 Δ) :
    Δ (K0.one c Q) = K0.one c Q ⊗ₜ[ℤ[T;T⁻¹]] K0.one c Q := by
  rw [isRestriction_unique c Q h (isRestriction_resZero c Q)]
  exact K0.resZero_one c Q

/-- Example. For `ν' = ν'' = 0` there is a map induced by restriction, and it sends `[R(0)]` to
`[R(0)] ⊗ [R(0)]`. -/
theorem exists_isRestriction_zero :
    ∃ Δ, IsRestriction c Q (0 : Multiset I) 0 Δ ∧
      Δ (K0.one c Q) = K0.one c Q ⊗ₜ[ℤ[T;T⁻¹]] K0.one c Q :=
  ⟨K0.resZero c Q, isRestriction_resZero c Q, K0.resZero_one c Q⟩

/-- Value. A map induced by the restriction `Res_{ν,0}` sends a class `x` to `x ⊗ [R(0)]`,
where `R(ν + 0) = R(ν)`. -/
theorem IsRestriction.apply_add_zero {ν : Multiset I}
    {Δ : K₀ c Q (ν + 0) →ₗ[ℤ[T;T⁻¹]] K₀ c Q ν ⊗[ℤ[T;T⁻¹]] K₀ c Q 0}
    (h : IsRestriction c Q ν 0 Δ) (x : K₀ c Q (ν + 0)) :
    Δ x = castHom (fun ν : Multiset I => grading c Q ν) (add_zero ν) x ⊗ₜ[ℤ[T;T⁻¹]]
      K0.one c Q := by
  have key : Δ.toAddMonoidHom =
      ((TensorProduct.mk ℤ[T;T⁻¹] (K₀ c Q ν) (K₀ c Q 0)).flip (K0.one c Q)).toAddMonoidHom.comp
        (castHom (fun ν : Multiset I => grading c Q ν) (add_zero ν)) := by
    refine KTheory.GradedK0.hom_ext fun X => ?_
    obtain ⟨M, hM, e, he, hsmul, hdeg, hcast⟩ :=
      exists_cast_module c Q (add_zero ν) X.obj X.property
    have h1 := h.2 X.obj X.property 1 (fun _ => M)
      (fun _ => GradedModuleCatB.regular (grading c Q (0 : Multiset I))) (fun _ => hM)
      (fun _ => GradedModuleCatB.isFGProjective_regular)
      (exists_restriction_decomposition_right c Q ν X.obj M e he (fun r m => by
        rw [hsmul, ← juxt_tmul_one Q r, AlgEquiv.symm_apply_apply, juxt_tmul_one]) hdeg)
    rw [Fin.sum_univ_one, ← K0.one_eq_of_regular] at h1
    refine h1.trans ?_
    change _ = castHom (fun ν : Multiset I => grading c Q ν) (add_zero ν)
      (KTheory.GradedK0.of X.obj X.property) ⊗ₜ[ℤ[T;T⁻¹]] K0.one c Q
    rw [hcast]
  exact DFunLike.congr_fun key x

/-- Value. A map induced by the restriction `Res_{0,ν}` sends a class `x` to `[R(0)] ⊗ x`,
where `R(0 + ν) = R(ν)`. -/
theorem IsRestriction.apply_zero_add {ν : Multiset I}
    {Δ : K₀ c Q (0 + ν) →ₗ[ℤ[T;T⁻¹]] K₀ c Q 0 ⊗[ℤ[T;T⁻¹]] K₀ c Q ν}
    (h : IsRestriction c Q 0 ν Δ) (x : K₀ c Q (0 + ν)) :
    Δ x = K0.one c Q ⊗ₜ[ℤ[T;T⁻¹]]
      castHom (fun ν : Multiset I => grading c Q ν) (zero_add ν) x := by
  have key : Δ.toAddMonoidHom =
      (TensorProduct.mk ℤ[T;T⁻¹] (K₀ c Q 0) (K₀ c Q ν) (K0.one c Q)).toAddMonoidHom.comp
        (castHom (fun ν : Multiset I => grading c Q ν) (zero_add ν)) := by
    refine KTheory.GradedK0.hom_ext fun X => ?_
    obtain ⟨N, hN, e, he, hsmul, hdeg, hcast⟩ :=
      exists_cast_module c Q (zero_add ν) X.obj X.property
    have h1 := h.2 X.obj X.property 1
      (fun _ => GradedModuleCatB.regular (grading c Q (0 : Multiset I))) (fun _ => N)
      (fun _ => GradedModuleCatB.isFGProjective_regular) (fun _ => hN)
      (exists_restriction_decomposition_left c Q ν X.obj N e he (fun r m => by
        rw [hsmul, ← juxt_one_tmul Q r, AlgEquiv.symm_apply_apply, juxt_one_tmul]) hdeg)
    rw [Fin.sum_univ_one, ← K0.one_eq_of_regular] at h1
    refine h1.trans ?_
    change _ = K0.one c Q ⊗ₜ[ℤ[T;T⁻¹]] castHom (fun ν : Multiset I => grading c Q ν)
      (zero_add ν) (KTheory.GradedK0.of X.obj X.property)
    rw [hcast]
  exact DFunLike.congr_fun key x

/-- Example. For every `ν` there is a map induced by the restriction `Res_{ν,0}`, the map
`x ↦ x ⊗ [R(0)]`, where `R(ν + 0) = R(ν)`: every decomposition of the restriction of a module
`X` into outer tensor products `M a ⊠ N a` gives the class `∑ₐ [M a] ⊗ [N a] = [X] ⊗ [R(0)]`,
as `[N a] = gdim (N a) [R(0)]` for a module `N a` over `R(0) = k`. -/
theorem exists_isRestriction_add_zero (ν : Multiset I) :
    ∃ Δ, IsRestriction c Q ν 0 Δ ∧ ∀ x : K₀ c Q (ν + 0),
      Δ x = castHom (fun ν : Multiset I => grading c Q ν) (add_zero ν) x ⊗ₜ[ℤ[T;T⁻¹]]
        K0.one c Q := by
  refine ⟨K0.resRight c Q ν, ⟨fun X hX => ?_, fun X hX n M N hM hN h => ?_⟩,
    K0.resRight_apply c Q ν⟩
  · obtain ⟨M, hM, e, he, hsmul, hdeg, -⟩ := exists_cast_module c Q (add_zero ν) X hX
    exact ⟨1, fun _ => M, fun _ => GradedModuleCatB.regular (grading c Q (0 : Multiset I)),
      fun _ => hM, fun _ => GradedModuleCatB.isFGProjective_regular,
      exists_restriction_decomposition_right c Q ν X M e he (fun r m => by
        rw [hsmul, ← juxt_tmul_one Q r, AlgEquiv.symm_apply_apply, juxt_tmul_one]) hdeg⟩
  · obtain ⟨φ, h1, h2, h3, h4⟩ := h
    exact K0.resRight_of c Q X hX M N hM hN φ h1 h2 h3 h4

/-- Example. For every `ν` there is a map induced by the restriction `Res_{0,ν}`, the map
`x ↦ [R(0)] ⊗ x`, where `R(0 + ν) = R(ν)`: every decomposition of the restriction of a module
`X` into outer tensor products `M a ⊠ N a` gives the class `∑ₐ [M a] ⊗ [N a] = [R(0)] ⊗ [X]`. -/
theorem exists_isRestriction_zero_add (ν : Multiset I) :
    ∃ Δ, IsRestriction c Q 0 ν Δ ∧ ∀ x : K₀ c Q (0 + ν),
      Δ x = K0.one c Q ⊗ₜ[ℤ[T;T⁻¹]]
        castHom (fun ν : Multiset I => grading c Q ν) (zero_add ν) x := by
  refine ⟨K0.resLeft c Q ν, ⟨fun X hX => ?_, fun X hX n M N hM hN h => ?_⟩,
    K0.resLeft_apply c Q ν⟩
  · obtain ⟨N, hN, e, he, hsmul, hdeg, -⟩ := exists_cast_module c Q (zero_add ν) X hX
    exact ⟨1, fun _ => GradedModuleCatB.regular (grading c Q (0 : Multiset I)), fun _ => N,
      fun _ => GradedModuleCatB.isFGProjective_regular, fun _ => hN,
      exists_restriction_decomposition_left c Q ν X N e he (fun r m => by
        rw [hsmul, ← juxt_one_tmul Q r, AlgEquiv.symm_apply_apply, juxt_one_tmul]) hdeg⟩
  · obtain ⟨φ, h1, h2, h3, h4⟩ := h
    exact K0.resLeft_of c Q X hX M N hM hN φ h1 h2 h3 h4

variable [DecidableEq I]

/-- The component in `K₀(R(μ))` of an element `x` of the summand `K₀(R(ν))` is `x`, for
`μ = ν`. -/
theorem castHom_component_lof {μ ν : Multiset I} (hμ : μ = ν) (x : K₀ c Q ν) :
    castHom (fun ν : Multiset I => grading c Q ν) hμ
      (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν x)) = x := by
  subst hμ
  exact DirectSum.component.lof_self ℤ[T;T⁻¹] _ x

/-- Example. Restriction induces a map `K₀(R(ν' + ν'')) → K₀(R(ν')) ⊗ K₀(R(ν''))` for every
decomposition `ν' + ν''` of a weight with at most one vertex, and the part of `[Res]` in
`K₀(R(ν')) ⊗ K₀(R(ν''))` is this map, for every comultiplication `[Res]`: the maps of which
`[Res]` is the sum on `K₀(R(0))` and on `K₀(R(i))`, for every vertex `i`, all exist. -/
theorem exists_isRestriction_of_card_le_one {ν' ν'' : Multiset I}
    (h : Multiset.card (ν' + ν'') ≤ 1) :
    ∃ res, IsRestriction c Q ν' ν'' res ∧
      ∀ Δ, K0.IsComul c Q Δ → ∀ x : K₀ c Q (ν' + ν''),
        TensorProduct.map (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν')
          (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν'')
          (Δ (DirectSum.of (K₀ c Q) (ν' + ν'') x)) = res x := by
  have hex : ∃ res, IsRestriction c Q ν' ν'' res := by
    by_cases h' : ν' = 0
    · subst h'
      obtain ⟨Δ, hΔ, -⟩ := exists_isRestriction_zero_add c Q ν''
      exact ⟨Δ, hΔ⟩
    · have h'' : ν'' = 0 := by
        rw [Multiset.card_add] at h
        have h1 : 0 < Multiset.card ν' := Multiset.card_pos.2 h'
        exact Multiset.card_eq_zero.1 (by omega)
      subst h''
      obtain ⟨Δ, hΔ, -⟩ := exists_isRestriction_add_zero c Q ν'
      exact ⟨Δ, hΔ⟩
  obtain ⟨res, hres⟩ := hex
  refine ⟨res, hres, fun Δ hΔ x => ?_⟩
  obtain ⟨res', hres', h'⟩ := IsComul.component_of c Q hΔ ν' ν''
  rw [h', isRestriction_unique c Q hres' hres]

/-- Value. For `x ∈ K₀(R(ν))` the part of `[Res] x` in `K₀(R(ν)) ⊗ K₀(R(0))` is `x ⊗ 1`:
restricting to `R(0)` on the right is the counit. -/
theorem IsComul.proj_add_zero {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ) {ν : Multiset I}
    (x : K₀ c Q ν) :
    TensorProduct.map
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν ∘ₗ
          DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν)
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 ∘ₗ
          DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0)
        (Δ (DirectSum.of (K₀ c Q) ν x)) = DirectSum.of (K₀ c Q) ν x ⊗ₜ[ℤ[T;T⁻¹]] 1 := by
  obtain ⟨res, hres, hΔ⟩ := h
  rw [← DirectSum.lof_eq_of ℤ[T;T⁻¹], hΔ, map_sum, Finset.sum_eq_single (ν, 0)]
  · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_assoc,
      LinearMap.comp_assoc, DirectSum.component_comp_lof_same,
      DirectSum.component_comp_lof_same, LinearMap.comp_id, LinearMap.comp_id,
      IsRestriction.apply_add_zero c Q (hres ν 0), castHom_component_lof, TensorProduct.map_tmul]
    rfl
  · intro p _ hp
    rw [TensorProduct.map_comp, LinearMap.comp_apply,
      map_component_map_lof c Q (fun h => hp (Prod.ext h.1 h.2)), map_zero]
  · intro h
    exact absurd (Multiset.mem_toFinset.2 (Multiset.mem_antidiagonal.2 (add_zero ν))) h

/-- Value. For `x ∈ K₀(R(ν))` the part of `[Res] x` in `K₀(R(0)) ⊗ K₀(R(ν))` is `1 ⊗ x`:
restricting to `R(0)` on the left is the counit. -/
theorem IsComul.proj_zero_add {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ) {ν : Multiset I}
    (x : K₀ c Q ν) :
    TensorProduct.map
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 ∘ₗ
          DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0)
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν ∘ₗ
          DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν)
        (Δ (DirectSum.of (K₀ c Q) ν x)) = 1 ⊗ₜ[ℤ[T;T⁻¹]] DirectSum.of (K₀ c Q) ν x := by
  obtain ⟨res, hres, hΔ⟩ := h
  rw [← DirectSum.lof_eq_of ℤ[T;T⁻¹], hΔ, map_sum, Finset.sum_eq_single (0, ν)]
  · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_assoc,
      LinearMap.comp_assoc, DirectSum.component_comp_lof_same,
      DirectSum.component_comp_lof_same, LinearMap.comp_id, LinearMap.comp_id,
      IsRestriction.apply_zero_add c Q (hres 0 ν), castHom_component_lof, TensorProduct.map_tmul]
    rfl
  · intro p _ hp
    rw [TensorProduct.map_comp, LinearMap.comp_apply,
      map_component_map_lof c Q (fun h => hp (Prod.ext h.1 h.2)), map_zero]
  · intro h
    exact absurd (Multiset.mem_toFinset.2 (Multiset.mem_antidiagonal.2 (zero_add ν))) h

/-- Value. `[Res] x = x ⊗ 1 + 1 ⊗ x` for `x` in the summand `K₀(R(i))` of a vertex `i`: the
restrictions of a module over `R(i)` are the module itself over `R(i) ⊗ R(0)` and over
`R(0) ⊗ R(i)`. -/
theorem IsComul.map_of_singleton {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ) {ν : Multiset I}
    (i : I) (hν : ν = {i}) (x : K₀ c Q ν) :
    Δ (DirectSum.of (K₀ c Q) ν x) = DirectSum.of (K₀ c Q) ν x ⊗ₜ[ℤ[T;T⁻¹]] 1 +
      1 ⊗ₜ[ℤ[T;T⁻¹]] DirectSum.of (K₀ c Q) ν x := by
  subst hν
  obtain ⟨res, hres, hΔ⟩ := h
  have hanti : (Multiset.antidiagonal ({i} : Multiset I)).toFinset =
      {(({i} : Multiset I), (0 : Multiset I)), (0, {i})} := by
    rw [← Multiset.cons_zero i, Multiset.antidiagonal_cons, Multiset.antidiagonal_zero]
    ext p
    simp [or_comm]
  have hne : ((({i} : Multiset I), (0 : Multiset I)) : Multiset I × Multiset I) ≠ (0, {i}) :=
    fun h => Multiset.singleton_ne_zero i (congrArg Prod.fst h)
  rw [← DirectSum.lof_eq_of ℤ[T;T⁻¹], hΔ, hanti, Finset.sum_pair hne]
  dsimp only
  rw [IsRestriction.apply_add_zero c Q (hres {i} 0),
    IsRestriction.apply_zero_add c Q (hres 0 {i}), castHom_component_lof,
    castHom_component_lof, TensorProduct.map_tmul, TensorProduct.map_tmul]
  rfl

/-- Value. `[Res] 1 = 1 ⊗ 1`. -/
theorem IsComul.map_one {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ) :
    Δ 1 = 1 ⊗ₜ[ℤ[T;T⁻¹]] 1 := by
  obtain ⟨res, hres, hΔ⟩ := h
  have h1 : DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ((0 : Multiset I) + 0)
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 (K0.one c Q)) = K0.one c Q :=
    DirectSum.component.lof_self ..
  have h2 : (1 : ⨁ ν, K₀ c Q ν) =
      DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 (K0.one c Q) := rfl
  rw [h2, hΔ, Multiset.antidiagonal_zero, Multiset.toFinset_singleton, Finset.sum_singleton, h1,
    IsRestriction.apply_one c Q (hres 0 0), TensorProduct.map_tmul]

/-- Non-example. The zero map is not the comultiplication `[Res]`. -/
theorem not_isComul_zero : ¬ K0.IsComul c Q
    (0 : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)) := by
  intro h
  have h1 := IsComul.map_one c Q h
  rw [LinearMap.zero_apply] at h1
  exact K0.lof_one_tmul_lof_one_ne_zero c Q h1.symm

/-- Example. For a graph without vertices, where `K₀(R) = K₀(R(0))`, there is a
comultiplication `[Res]`. -/
theorem exists_isComul_of_isEmpty [IsEmpty I] : ∃ Δ, K0.IsComul c Q Δ := by
  refine exists_isComul c Q fun ν' ν'' => ?_
  obtain rfl : ν' = 0 := Subsingleton.elim _ _
  obtain rfl : ν'' = 0 := Subsingleton.elim _ _
  exact ⟨K0.resZero c Q, isRestriction_resZero c Q⟩

/-- Example. For a graph without vertices the comultiplication `[Res]` sends `1` to `1 ⊗ 1`. -/
theorem exists_isComul_map_one [IsEmpty I] :
    ∃ Δ, K0.IsComul c Q Δ ∧ Δ 1 = 1 ⊗ₜ[ℤ[T;T⁻¹]] 1 := by
  obtain ⟨Δ, hΔ⟩ := exists_isComul_of_isEmpty c Q
  exact ⟨Δ, hΔ, IsComul.map_one c Q hΔ⟩

/-- Property. There is a comultiplication `[Res]` on `K₀(R)` as soon as restriction induces a
linear map `K₀(R(ν' + ν'')) → K₀(R(ν')) ⊗ K₀(R(ν''))` for every two non-zero `ν'`, `ν''`: for
`ν' = 0` or `ν'' = 0` it does. -/
theorem exists_isComul_of_ne_zero
    (h : ∀ ν' ν'' : Multiset I, ν' ≠ 0 → ν'' ≠ 0 → ∃ res, IsRestriction c Q ν' ν'' res) :
    ∃ Δ, K0.IsComul c Q Δ := by
  refine exists_isComul c Q fun ν' ν'' => ?_
  by_cases h' : ν' = 0
  · subst h'
    obtain ⟨Δ, hΔ, -⟩ := exists_isRestriction_zero_add c Q ν''
    exact ⟨Δ, hΔ⟩
  by_cases h'' : ν'' = 0
  · subst h''
    obtain ⟨Δ, hΔ, -⟩ := exists_isRestriction_add_zero c Q ν'
    exact ⟨Δ, hΔ⟩
  exact h ν' ν'' h' h''

variable [hc : Fact (∀ i j, c i j = c j i)]

/-- Value. `[Res] [P_i] = [P_i] ⊗ 1 + 1 ⊗ [P_i]` for a vertex `i`. -/
theorem IsComul.map_divClass_single [Fact (∀ i, c i i = 2)]
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (h : K0.IsComul c Q Δ) (i : I) :
    Δ (K0.divClass c Q [(i, 1)]) = K0.divClass c Q [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]] 1 +
      1 ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass c Q [(i, 1)] :=
  IsComul.map_of_singleton c Q h i (divContent_single i) _

/-- Example. Restriction on `K₀(R(i))` for a vertex `i`: the maps induced by the restrictions
`Res_{i,0}` and `Res_{0,i}` exist, and their sum over the two decompositions
`i = i + 0 = 0 + i` sends `[P_i]` to `[P_i] ⊗ 1 + 1 ⊗ [P_i]`, the value of `[Res] [P_i]` for
every comultiplication `[Res]` (`IsComul.map_divClass_single`). -/
theorem exists_isRestriction_divClass_single [Fact (∀ i, c i i = 2)] (i : I) :
    ∃ (r : K₀ c Q (({i} : Multiset I) + 0) →ₗ[ℤ[T;T⁻¹]]
        K₀ c Q ({i} : Multiset I) ⊗[ℤ[T;T⁻¹]] K₀ c Q (0 : Multiset I))
      (r' : K₀ c Q ((0 : Multiset I) + ({i} : Multiset I)) →ₗ[ℤ[T;T⁻¹]]
        K₀ c Q (0 : Multiset I) ⊗[ℤ[T;T⁻¹]] K₀ c Q ({i} : Multiset I)),
      IsRestriction c Q ({i} : Multiset I) (0 : Multiset I) r ∧
      IsRestriction c Q (0 : Multiset I) ({i} : Multiset I) r' ∧
      TensorProduct.map (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) {i})
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0)
          (r (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (({i} : Multiset I) + 0)
            (K0.divClass c Q [(i, 1)]))) +
        TensorProduct.map (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0)
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) {i})
          (r' (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
            ((0 : Multiset I) + ({i} : Multiset I)) (K0.divClass c Q [(i, 1)]))) =
        K0.divClass c Q [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]] 1 + 1 ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass c Q [(i, 1)] := by
  obtain ⟨r, hr, hr'⟩ := exists_isRestriction_add_zero c Q ({i} : Multiset I)
  obtain ⟨r2, hr2, hr2'⟩ := exists_isRestriction_zero_add c Q ({i} : Multiset I)
  refine ⟨r, r2, hr, hr2, ?_⟩
  have key : ∀ {μ ν' ν : Multiset I} (h : μ = ν') (hν : ν = μ) (z : K₀ c Q ν),
      DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν'
        (castHom (fun ν : Multiset I => grading c Q ν) h
          (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ
            (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν z))) =
      DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν z := by
    intro μ ν' ν h hν z
    subst hν
    subst h
    rw [castHom_component_lof c Q rfl]
  obtain ⟨z, hz⟩ : ∃ z : K₀ c Q (divContent [(i, 1)]), K0.divClass c Q [(i, 1)] =
      DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (divContent [(i, 1)]) z := ⟨_, rfl⟩
  rw [hr', hr2', TensorProduct.map_tmul, TensorProduct.map_tmul, hz,
    key (add_zero _) ((divContent_single i).trans (add_zero _).symm) z,
    key (zero_add _) ((divContent_single i).trans (zero_add _).symm) z]
  rfl

/-- Example. For a graph `G` and a field `k`, the case of Khovanov and Lauda: a comultiplication
`[Res]` on the Grothendieck ring of the algebras `R(ν)` of the graph has
`[Res] [P_i] = [P_i] ⊗ 1 + 1 ⊗ [P_i]` for every vertex `i`. -/
theorem IsComul.map_divClass_single_graph (G : SimpleGraph I)
    {Δ : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →ₗ[ℤ[T;T⁻¹]]
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) ⊗[ℤ[T;T⁻¹]]
        (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)}
    (h : K0.IsComul (graphForm G) (graphDatum G) Δ) (i : I) :
    Δ (K0.divClass (graphForm G) (graphDatum G) [(i, 1)]) =
      K0.divClass (graphForm G) (graphDatum G) [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]] 1 +
        1 ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass (graphForm G) (graphDatum G) [(i, 1)] :=
  IsComul.map_divClass_single (graphForm G) (graphDatum G) h i

end ComulZero

section ComulPair

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- Example. Proposition 2.19 of Khovanov and Lauda for the sequence `ij`: for vertices `i ≠ j`
with `Q j i (u, v) = Q i j (v, u)`, the restriction to `R(i) ⊗ R(j)` of
`P_{ij}{m} = R(i + j) 1_{ij}{m}` is the outer tensor product `R(i){m} ⊠ R(j)` of free modules
of rank one. -/
theorem isRestrictionDecomposition_idem_append {i j : I} (hij : i ≠ j)
    (hQ : Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j))
    (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I)) (m : ℤ) :
    IsRestrictionDecomposition c Q
      (cutModule c Q (idem Q (s.append s')) (idem_mem_grading c Q _ (s.append s')) m)
      (fun _ : Fin 1 => unitModule c Q ({i} : Multiset I) m)
      (fun _ : Fin 1 => unitModule c Q ({j} : Multiset I) 0) :=
  exists_restriction_decomposition_of_generator c Q (idem_mem_grading c Q _ _) m m 0 0
    (by ring) (KLRAlgebra.idem_mul_idem Q _) (idem_mem_grading c Q _ _)
    (juxt_pair_mul_idem_injective Q hij hQ s s') (exists_juxt_mul_idem_eq Q hij s s')

/-- Example. Proposition 2.19 of Khovanov and Lauda for the sequence `ij`: for vertices `i ≠ j`
with `Q j i (u, v) = Q i j (v, u)`, the restriction to `R(j) ⊗ R(i)` of
`P_{ij}{m} = R(j + i) 1_{ij}{m}` is the outer tensor product `R(j){m - i · j} ⊠ R(i)` of free
modules of rank one, the crossing of the two strands having degree `-(i · j)`. -/
theorem isRestrictionDecomposition_idem_swap_append {i j : I} (hij : i ≠ j)
    (hQ : Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j))
    (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I))
    (a : Fin (Multiset.card (({j} : Multiset I) + ({i} : Multiset I)) - 1)) (m : ℤ) :
    IsRestrictionDecomposition c Q
      (cutModule c Q (idem Q ((s'.append s).swap a))
        (idem_mem_grading c Q _ ((s'.append s).swap a)) m)
      (fun _ : Fin 1 => unitModule c Q ({j} : Multiset I) (m - c i j))
      (fun _ : Fin 1 => unitModule c Q ({i} : Multiset I) 0) := by
  have hQ' : Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i) := by
    rw [hQ, MvPolynomial.rename_rename]
    have h2 : (⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = id := by
      funext x
      simp
    rw [h2, MvPolynomial.rename_id_apply]
  exact exists_restriction_decomposition_of_generator c Q (idem_mem_grading c Q _ _) m
    (m - c i j) 0 (-c i j) (by ring) (cross_mul_idem Q a _)
    (cross_pair_swap_mem_grading Q c s' s a)
    (juxt_pair_mul_cross_injective Q hij.symm hQ' s' s a)
    (exists_juxt_mul_cross_eq Q hij.symm s' s a)

/-- Value. For vertices `i ≠ j` with `Q j i (u, v) = Q i j (v, u)`, a map induced by the
restriction `Res_{i,j}` sends the class of `P_{ij}{m} = R(i + j) 1_{ij}{m}` to
`[R(i){m}] ⊗ [R(j)]`: the module `1_{ij} R(i + j) 1_{ij}` is free of rank one over
`R(i) ⊗ R(j)`, generated by `1_{ij}`. -/
theorem IsRestriction.apply_idem_append {i j : I} (hij : i ≠ j)
    (hQ : Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j))
    {Δ : K₀ c Q (({i} : Multiset I) + ({j} : Multiset I)) →ₗ[ℤ[T;T⁻¹]]
      K₀ c Q ({i} : Multiset I) ⊗[ℤ[T;T⁻¹]] K₀ c Q ({j} : Multiset I)}
    (h : IsRestriction c Q ({i} : Multiset I) ({j} : Multiset I) Δ)
    (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I)) (m : ℤ) :
    Δ (ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => idem Q (s.append s'))
        (single_mul_single (KLRAlgebra.idem_mul_idem Q (s.append s')))
        (IsHomog.single (idem_mem_grading c Q _ (s.append s')) m)) =
      ofMatrix (fun _ : Unit => m)
          (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
          (single_mul_single (mul_one 1))
          (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) m) ⊗ₜ[ℤ[T;T⁻¹]]
        ofMatrix (fun _ : Unit => 0)
          (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({j} : Multiset I)))
          (single_mul_single (mul_one 1))
          (IsHomog.single (one_mem_grading c Q ({j} : Multiset I)) 0) := by
  have h1 := h.2 (cutModule c Q (idem Q (s.append s')) (idem_mem_grading c Q _ _) m)
    ⟨IdemModule.finite (single_mul_single (KLRAlgebra.idem_mul_idem Q _)),
      IdemModule.projective (single_mul_single (KLRAlgebra.idem_mul_idem Q _))⟩ 1
    (fun _ => unitModule c Q ({i} : Multiset I) m) (fun _ => unitModule c Q ({j} : Multiset I) 0)
    (fun _ => ⟨IdemModule.finite (single_mul_single (mul_one 1)),
      IdemModule.projective (single_mul_single (mul_one 1))⟩)
    (fun _ => ⟨IdemModule.finite (single_mul_single (mul_one 1)),
      IdemModule.projective (single_mul_single (mul_one 1))⟩)
    (exists_restriction_decomposition_of_generator c Q (idem_mem_grading c Q _ _) m m 0 0
      (by ring) (KLRAlgebra.idem_mul_idem Q _) (idem_mem_grading c Q _ _)
      (juxt_pair_mul_idem_injective Q hij hQ s s') (exists_juxt_mul_idem_eq Q hij s s'))
  rw [Fin.sum_univ_one] at h1
  exact h1

/-- Value. For vertices `i ≠ j` with `Q j i (u, v) = Q i j (v, u)`, a map induced by the
restriction `Res_{j,i}` sends the class of `P_{ij}{m} = R(j + i) 1_{ij}{m}` to
`[R(j){m - i · j}] ⊗ [R(i)]`: the module `1_{ji} R(j + i) 1_{ij}` is free of rank one over
`R(j) ⊗ R(i)`, generated by the crossing of the two strands, of degree `-(i · j)`. -/
theorem IsRestriction.apply_idem_swap_append {i j : I} (hij : i ≠ j)
    (hQ : Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j))
    {Δ : K₀ c Q (({j} : Multiset I) + ({i} : Multiset I)) →ₗ[ℤ[T;T⁻¹]]
      K₀ c Q ({j} : Multiset I) ⊗[ℤ[T;T⁻¹]] K₀ c Q ({i} : Multiset I)}
    (h : IsRestriction c Q ({j} : Multiset I) ({i} : Multiset I) Δ)
    (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I))
    (a : Fin (Multiset.card (({j} : Multiset I) + ({i} : Multiset I)) - 1)) (m : ℤ) :
    Δ (ofMatrix (fun _ : Unit => m)
        (Matrix.of fun _ _ : Unit => idem Q ((s'.append s).swap a))
        (single_mul_single (KLRAlgebra.idem_mul_idem Q ((s'.append s).swap a)))
        (IsHomog.single (idem_mem_grading c Q _ ((s'.append s).swap a)) m)) =
      ofMatrix (fun _ : Unit => m - c i j)
          (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({j} : Multiset I)))
          (single_mul_single (mul_one 1))
          (IsHomog.single (one_mem_grading c Q ({j} : Multiset I)) (m - c i j)) ⊗ₜ[ℤ[T;T⁻¹]]
        ofMatrix (fun _ : Unit => 0)
          (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
          (single_mul_single (mul_one 1))
          (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0) := by
  have hQ' : Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i) := by
    rw [hQ, MvPolynomial.rename_rename]
    have h2 : (⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = id := by
      funext x
      simp
    rw [h2, MvPolynomial.rename_id_apply]
  have h1 := h.2 (cutModule c Q (idem Q ((s'.append s).swap a)) (idem_mem_grading c Q _ _) m)
    ⟨IdemModule.finite (single_mul_single (KLRAlgebra.idem_mul_idem Q _)),
      IdemModule.projective (single_mul_single (KLRAlgebra.idem_mul_idem Q _))⟩ 1
    (fun _ => unitModule c Q ({j} : Multiset I) (m - c i j))
    (fun _ => unitModule c Q ({i} : Multiset I) 0)
    (fun _ => ⟨IdemModule.finite (single_mul_single (mul_one 1)),
      IdemModule.projective (single_mul_single (mul_one 1))⟩)
    (fun _ => ⟨IdemModule.finite (single_mul_single (mul_one 1)),
      IdemModule.projective (single_mul_single (mul_one 1))⟩)
    (exists_restriction_decomposition_of_generator c Q (idem_mem_grading c Q _ _) m (m - c i j) 0
      (-c i j) (by ring) (cross_mul_idem Q a _) (cross_pair_swap_mem_grading Q c s' s a)
      (juxt_pair_mul_cross_injective Q hij.symm hQ' s' s a)
      (exists_juxt_mul_cross_eq Q hij.symm s' s a))
  rw [Fin.sum_univ_one] at h1
  exact h1

variable [DecidableEq I]

/-- The component in `K₀(R(μ))` of an element `x` of the summand `K₀(R(ν))` is `x`, for
`ν = μ`. -/
theorem component_lof_eq_castHom {ν μ : Multiset I} (hμ : ν = μ) (x : K₀ c Q ν) :
    DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν x) =
      castHom (fun ν : Multiset I => grading c Q ν) hμ x := by
  subst hμ
  exact DirectSum.component.lof_self ℤ[T;T⁻¹] _ x

/-- The pairs of elements of `ℕ[I]` with sum `i + j`. -/
theorem antidiagonal_pair (i j : I) :
    (Multiset.antidiagonal (({i} : Multiset I) + ({j} : Multiset I))).toFinset =
      {((({i} : Multiset I) + ({j} : Multiset I), (0 : Multiset I)) :
        Multiset I × Multiset I), (({i} : Multiset I), ({j} : Multiset I)),
        (({j} : Multiset I), ({i} : Multiset I)),
        ((0 : Multiset I), ({i} : Multiset I) + ({j} : Multiset I))} := by
  have e : (({i} : Multiset I) + ({j} : Multiset I)) = i ::ₘ j ::ₘ 0 := rfl
  rw [e, Multiset.antidiagonal_cons, Multiset.antidiagonal_cons, Multiset.antidiagonal_zero]
  ext p
  simp only [Multiset.map_singleton, Multiset.map_add, Prod.map_apply, id_eq, Multiset.cons_zero,
    Multiset.toFinset_add, Multiset.toFinset_singleton, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert]
  tauto

/-- The class `[R(ν){a}]` in `K₀(R)` of the free module of rank one over `R(ν)` with the
grading shifted by `a`, cut out by the matrix of size one with entry `1`. -/
noncomputable def freeClass (ν : Multiset I) (a : ℤ) : ⨁ ν, K₀ c Q ν :=
  DirectSum.of (K₀ c Q) ν
    (ofMatrix (fun _ : Unit => a) (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ν))
      (single_mul_single (mul_one 1)) (IsHomog.single (one_mem_grading c Q ν) a))

/-- The class `[P_i{a}]` in `K₀(R)` of the module `R(ν) 1_i {a}` of a sequence `i` of content
`ν`, cut out by the matrix of size one with entry the idempotent `1_i`. -/
noncomputable def seqClass {ν : Multiset I} (s : Seq ν) (a : ℤ) : ⨁ ν, K₀ c Q ν :=
  DirectSum.of (K₀ c Q) ν
    (ofMatrix (fun _ : Unit => a) (Matrix.of fun _ _ : Unit => idem Q s)
      (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
      (IsHomog.single (idem_mem_grading c Q ν s) a))

/-- Khovanov–Lauda, Proposition 2.19 for the sequence `i j` of two vertices `i ≠ j` with
`Q j i (u, v) = Q i j (v, u)`: the sum over the pairs `(ν', ν'')` with `ν' + ν'' = i + j` of the
classes of the restrictions `Res_{ν',ν''} P_{ij}` is
`[P_{ij}] ⊗ 1 + [R(i)] ⊗ [R(j)] + q ^ (-(i · j)) [R(j)] ⊗ [R(i)] + 1 ⊗ [P_{ij}]`; the shuffle
that exchanges the two strands contributes the shifted term. The classes are written with
`seqClass` and `freeClass`. -/
theorem sum_res_idem_append
    (res : ∀ ν' ν'' : Multiset I, K₀ c Q (ν' + ν'') →ₗ[ℤ[T;T⁻¹]]
      K₀ c Q ν' ⊗[ℤ[T;T⁻¹]] K₀ c Q ν'')
    (hres : ∀ ν' ν'', IsRestriction c Q ν' ν'' (res ν' ν'')) {i j : I} (hij : i ≠ j)
    (hQ : Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j))
    (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I)) :
    ∑ p ∈ (Multiset.antidiagonal (({i} : Multiset I) + ({j} : Multiset I))).toFinset,
        TensorProduct.map (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) p.1)
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) p.2)
          (res p.1 p.2 (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (p.1 + p.2)
            (seqClass c Q (s.append s') 0))) =
      seqClass c Q (s.append s') 0 ⊗ₜ[ℤ[T;T⁻¹]] 1 +
        freeClass c Q {i} 0 ⊗ₜ[ℤ[T;T⁻¹]] freeClass c Q {j} 0 +
        (T (-c i j) : ℤ[T;T⁻¹]) • (freeClass c Q {j} 0 ⊗ₜ[ℤ[T;T⁻¹]] freeClass c Q {i} 0) +
        1 ⊗ₜ[ℤ[T;T⁻¹]] seqClass c Q (s.append s') 0 := by
  unfold seqClass freeClass
  simp only [← DirectSum.lof_eq_of ℤ[T;T⁻¹]]
  obtain ⟨a⟩ : Nonempty (Fin (Multiset.card (({j} : Multiset I) + ({i} : Multiset I)) - 1)) :=
    ⟨⟨0, by have := card_pairSum j i; omega⟩⟩
  have hne1 : (((({i} : Multiset I) + ({j} : Multiset I), (0 : Multiset I)) :
      Multiset I × Multiset I)) ∉ ({(({i} : Multiset I), ({j} : Multiset I)),
        (({j} : Multiset I), ({i} : Multiset I)),
        ((0 : Multiset I), ({i} : Multiset I) + ({j} : Multiset I))} :
          Finset (Multiset I × Multiset I)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    refine ⟨fun _ h => Multiset.singleton_ne_zero j h.symm,
      fun _ h => Multiset.singleton_ne_zero i h.symm, fun h _ => ?_⟩
    have := congrArg Multiset.card h
    simp at this
  have hne2 : ((({i} : Multiset I), ({j} : Multiset I)) : Multiset I × Multiset I) ∉
      ({(({j} : Multiset I), ({i} : Multiset I)),
        ((0 : Multiset I), ({i} : Multiset I) + ({j} : Multiset I))} :
          Finset (Multiset I × Multiset I)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h _ => hij (Multiset.singleton_inj.1 h),
      fun h _ => Multiset.singleton_ne_zero i h⟩
  have hne3 : ((({j} : Multiset I), ({i} : Multiset I)) : Multiset I × Multiset I) ≠
      ((0 : Multiset I), ({i} : Multiset I) + ({j} : Multiset I)) :=
    fun h => Multiset.singleton_ne_zero j (congrArg Prod.fst h)
  rw [antidiagonal_pair, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3]
  dsimp only
  have e1 : res (({i} : Multiset I) + ({j} : Multiset I)) 0
      (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
        ((({i} : Multiset I) + ({j} : Multiset I)) + 0)
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (({i} : Multiset I) + ({j} : Multiset I))
          (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q (s.append s'))
            (single_mul_single (KLRAlgebra.idem_mul_idem Q (s.append s')))
            (IsHomog.single (idem_mem_grading c Q _ (s.append s')) 0)))) =
      (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q (s.append s'))
            (single_mul_single (KLRAlgebra.idem_mul_idem Q (s.append s')))
            (IsHomog.single (idem_mem_grading c Q _ (s.append s')) 0)) ⊗ₜ[ℤ[T;T⁻¹]]
        K0.one c Q := by
    rw [IsRestriction.apply_add_zero c Q (hres _ 0), castHom_component_lof]
  have e4 : res 0 (({i} : Multiset I) + ({j} : Multiset I))
      (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
        (0 + (({i} : Multiset I) + ({j} : Multiset I)))
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (({i} : Multiset I) + ({j} : Multiset I))
          (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q (s.append s'))
            (single_mul_single (KLRAlgebra.idem_mul_idem Q (s.append s')))
            (IsHomog.single (idem_mem_grading c Q _ (s.append s')) 0)))) =
      K0.one c Q ⊗ₜ[ℤ[T;T⁻¹]]
        (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q (s.append s'))
            (single_mul_single (KLRAlgebra.idem_mul_idem Q (s.append s')))
            (IsHomog.single (idem_mem_grading c Q _ (s.append s')) 0)) := by
    rw [IsRestriction.apply_zero_add c Q (hres 0 _), castHom_component_lof]
  have e2 : res ({i} : Multiset I) ({j} : Multiset I)
      (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
        (({i} : Multiset I) + ({j} : Multiset I))
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (({i} : Multiset I) + ({j} : Multiset I))
          (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q (s.append s'))
            (single_mul_single (KLRAlgebra.idem_mul_idem Q (s.append s')))
            (IsHomog.single (idem_mem_grading c Q _ (s.append s')) 0)))) =
      ofMatrix (fun _ : Unit => 0)
          (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
          (single_mul_single (mul_one 1))
          (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0) ⊗ₜ[ℤ[T;T⁻¹]]
        ofMatrix (fun _ : Unit => 0)
          (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({j} : Multiset I)))
          (single_mul_single (mul_one 1))
          (IsHomog.single (one_mem_grading c Q ({j} : Multiset I)) 0) := by
    rw [DirectSum.component.lof_self]
    exact IsRestriction.apply_idem_append c Q hij hQ (hres _ _) s s' 0
  have e3 : res ({j} : Multiset I) ({i} : Multiset I)
      (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
        (({j} : Multiset I) + ({i} : Multiset I))
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (({i} : Multiset I) + ({j} : Multiset I))
          (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q (s.append s'))
            (single_mul_single (KLRAlgebra.idem_mul_idem Q (s.append s')))
            (IsHomog.single (idem_mem_grading c Q _ (s.append s')) 0)))) =
      (T (-c i j) : ℤ[T;T⁻¹]) •
        (ofMatrix (fun _ : Unit => 0)
          (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({j} : Multiset I)))
          (single_mul_single (mul_one 1))
          (IsHomog.single (one_mem_grading c Q ({j} : Multiset I)) 0) ⊗ₜ[ℤ[T;T⁻¹]]
        ofMatrix (fun _ : Unit => 0)
          (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
          (single_mul_single (mul_one 1))
          (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0)) := by
    rw [component_lof_eq_castHom c Q (add_comm ({i} : Multiset I) ({j} : Multiset I)),
      K0.castHom_ofMatrix_single c Q (add_comm ({i} : Multiset I) ({j} : Multiset I))
        (KLRAlgebra.idem_mul_idem Q (s.append s')) (idem_mem_grading c Q _ (s.append s')) 0,
      ofMatrix_congr rfl (show (Matrix.of fun _ _ : Unit =>
        congr Q (add_comm ({i} : Multiset I) ({j} : Multiset I)) (idem Q (s.append s'))) =
        Matrix.of fun _ _ : Unit => idem Q ((s'.append s).swap a) by
          rw [congr_idem, pairSeq_cast_append s s' a]) _ _
        (single_mul_single (KLRAlgebra.idem_mul_idem Q _))
        (IsHomog.single (idem_mem_grading c Q _ _) 0),
      IsRestriction.apply_idem_swap_append c Q hij hQ (hres _ _) s s' a 0,
      TensorProduct.smul_tmul']
    refine congrArg (· ⊗ₜ[ℤ[T;T⁻¹]] _) ?_
    refine Eq.trans ?_ (T_smul_ofIdem (-c i j)
      ⟨_, _, single_mul_single (mul_one 1),
        IsHomog.single (one_mem_grading c Q ({j} : Multiset I)) 0⟩).symm
    rw [ofIdem_eq_ofMatrix]
    exact ofMatrix_congr (funext fun _ => by simp [Datum.shiftBy]) rfl _ _ _ _
  rw [e1, e2, e3, e4, TensorProduct.map_tmul, TensorProduct.map_tmul, map_smul,
    TensorProduct.map_tmul, TensorProduct.map_tmul, ← add_assoc, ← add_assoc]
  rfl

/-- The class of `R(ν){m}` in the summand of `ν` depends only on `ν` as an element of `ℕ[I]`. -/
theorem of_ofMatrix_one_congr {ν μ : Multiset I} (h : ν = μ) (m : ℤ) :
    DirectSum.of (K₀ c Q) ν
        (ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ν))
          (single_mul_single (mul_one 1)) (IsHomog.single (one_mem_grading c Q ν) m)) =
      DirectSum.of (K₀ c Q) μ
        (ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q μ))
          (single_mul_single (mul_one 1)) (IsHomog.single (one_mem_grading c Q μ) m)) := by
  subst h
  rfl

variable [hc : Fact (∀ i j, c i j = c j i)]

/-- Value. Khovanov–Lauda, Proposition 2.19 and the twisted bialgebra structure in the smallest
case: for vertices `i ≠ j` with `Q j i (u, v) = Q i j (v, u)`,
`[Res] ([P_i] [P_j]) = [P_i] [P_j] ⊗ 1 + [P_i] ⊗ [P_j] + q ^ (-(i · j)) [P_j] ⊗ [P_i] +
1 ⊗ [P_i] [P_j]`, the product of `[Res] [P_i] = [P_i] ⊗ 1 + 1 ⊗ [P_i]` and
`[Res] [P_j] = [P_j] ⊗ 1 + 1 ⊗ [P_j]` for the twisted multiplication
`(x₁ ⊗ x₂) (y₁ ⊗ y₂) = q ^ (-(|x₂| · |y₁|)) x₁ y₁ ⊗ x₂ y₂`. The two middle terms are not
exchanged: the term with `[P_j]` on the left carries the shift. -/
theorem IsComul.map_divClass_single_mul_single [Fact (∀ i, c i i = 2)]
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (h : K0.IsComul c Q Δ) {i j : I} (hij : i ≠ j)
    (hQ : Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j)) :
    Δ (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(j, 1)]) =
      (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(j, 1)]) ⊗ₜ[ℤ[T;T⁻¹]] 1 +
        K0.divClass c Q [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass c Q [(j, 1)] +
        (T (-c i j) : ℤ[T;T⁻¹]) •
          (K0.divClass c Q [(j, 1)] ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass c Q [(i, 1)]) +
        1 ⊗ₜ[ℤ[T;T⁻¹]] (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(j, 1)]) := by
  obtain ⟨s⟩ := Seq.nonempty ({i} : Multiset I)
  obtain ⟨s'⟩ := Seq.nonempty ({j} : Multiset I)
  have hi : K0.divClass c Q [(i, 1)] = DirectSum.of (K₀ c Q) ({i} : Multiset I)
      (ofMatrix (fun _ : Unit => 0)
        (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
        (single_mul_single (mul_one 1))
        (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0)) :=
    (divClass_single c Q i).trans (of_ofMatrix_one_congr c Q (divContent_single i) 0)
  have hj : K0.divClass c Q [(j, 1)] = DirectSum.of (K₀ c Q) ({j} : Multiset I)
      (ofMatrix (fun _ : Unit => 0)
        (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({j} : Multiset I)))
        (single_mul_single (mul_one 1))
        (IsHomog.single (one_mem_grading c Q ({j} : Multiset I)) 0)) :=
    (divClass_single c Q j).trans (of_ofMatrix_one_congr c Q (divContent_single j) 0)
  have hprod : K0.divClass c Q [(i, 1)] * K0.divClass c Q [(j, 1)] =
      DirectSum.of (K₀ c Q) (({i} : Multiset I) + ({j} : Multiset I))
        (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q (s.append s'))
          (single_mul_single (KLRAlgebra.idem_mul_idem Q (s.append s')))
          (IsHomog.single (idem_mem_grading c Q _ (s.append s')) 0)) := by
    have hi' : (ofMatrix (fun _ : Unit => 0)
        (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
        (single_mul_single (mul_one 1))
        (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0) : K₀ c Q {i}) =
        ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s)
          (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
          (IsHomog.single (idem_mem_grading c Q _ s) 0) :=
      ofMatrix_congr rfl (by rw [idem_eq_one_of_forall_eq Q (forall_eq_singleton i) s]) _ _ _ _
    have hj' : (ofMatrix (fun _ : Unit => 0)
        (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({j} : Multiset I)))
        (single_mul_single (mul_one 1))
        (IsHomog.single (one_mem_grading c Q ({j} : Multiset I)) 0) : K₀ c Q {j}) =
        ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s')
          (single_mul_single (KLRAlgebra.idem_mul_idem Q s'))
          (IsHomog.single (idem_mem_grading c Q _ s') 0) :=
      ofMatrix_congr rfl (by rw [idem_eq_one_of_forall_eq Q (forall_eq_singleton j) s']) _ _ _ _
    rw [hi, hj, hi', hj', idem_mul_idem c Q s s' 0 0]
    exact congrArg _ (ofMatrix_congr (funext fun _ => add_zero 0) rfl _ _ _ _)
  obtain ⟨res, hres, hΔ⟩ := h
  rw [hprod]
  refine ((hΔ _ _).trans (sum_res_idem_append c Q res hres hij hQ s s')).trans ?_
  rw [hi, hj]
  rfl

/-- Example. For two vertices `i`, `j` of a graph joined by an edge, the case `i · j = -1` of
Khovanov and Lauda: a comultiplication `[Res]` on the Grothendieck ring of the algebras `R(ν)`
of the graph has
`[Res] ([P_i] [P_j]) = [P_i] [P_j] ⊗ 1 + [P_i] ⊗ [P_j] + q [P_j] ⊗ [P_i] + 1 ⊗ [P_i] [P_j]`. -/
theorem IsComul.map_divClass_single_mul_single_graph (G : SimpleGraph I)
    {Δ : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →ₗ[ℤ[T;T⁻¹]]
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) ⊗[ℤ[T;T⁻¹]]
        (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)}
    (h : K0.IsComul (graphForm G) (graphDatum G) Δ) {i j : I} (hadj : G.Adj i j) :
    Δ (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(j, 1)]) =
      (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
          K0.divClass (graphForm G) (graphDatum G) [(j, 1)]) ⊗ₜ[ℤ[T;T⁻¹]] 1 +
        K0.divClass (graphForm G) (graphDatum G) [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]]
          K0.divClass (graphForm G) (graphDatum G) [(j, 1)] +
        (T 1 : ℤ[T;T⁻¹]) •
          (K0.divClass (graphForm G) (graphDatum G) [(j, 1)] ⊗ₜ[ℤ[T;T⁻¹]]
            K0.divClass (graphForm G) (graphDatum G) [(i, 1)]) +
        1 ⊗ₜ[ℤ[T;T⁻¹]] (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
          K0.divClass (graphForm G) (graphDatum G) [(j, 1)]) := by
  have hQ : graphDatum (k := k) G j i =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (graphDatum G i j) := by
    unfold graphDatum
    rw [if_neg hadj.ne, if_pos hadj, if_neg hadj.ne.symm, if_pos hadj.symm, map_add,
      MvPolynomial.rename_X, MvPolynomial.rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right, add_comm]
  have hc : -graphForm G i j = 1 := by
    unfold graphForm
    rw [if_neg hadj.ne, if_pos hadj, neg_neg]
  have h1 := IsComul.map_divClass_single_mul_single (graphForm G) (graphDatum G) h hadj.ne hQ
  rwa [hc] at h1

end ComulPair

section ComulTwisted

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]

/-- Property. The counit law `(ε ⊗ id) ∘ [Res] = id`: the counit `ε : K₀(R) → ℤ[q, q⁻¹]` takes
the graded dimension of the component in `K₀(R(0))`, where `R(0) = k`, and
`ℤ[q, q⁻¹] ⊗ K₀(R) = K₀(R)`. -/
theorem IsComul.counit_left {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ) (x : ⨁ ν, K₀ c Q ν) :
    TensorProduct.lid ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν)
      (TensorProduct.map
        (K0.gdim c Q ∘ₗ DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0) LinearMap.id
        (Δ x)) = x := by
  obtain ⟨res, hres, hΔ⟩ := h
  have key : (TensorProduct.lid ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν)).toLinearMap ∘ₗ
      TensorProduct.map
        (K0.gdim c Q ∘ₗ DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0) LinearMap.id ∘ₗ
      Δ = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun ν => LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
    rw [hΔ, map_sum, map_sum, Finset.sum_eq_single (0, ν)]
    · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp,
        IsRestriction.apply_zero_add c Q (hres 0 ν), castHom_component_lof,
        TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.comp_apply,
        LinearMap.comp_apply]
      have h1 : DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 (K0.one c Q)) = K0.one c Q :=
        DirectSum.component.lof_self ..
      rw [h1, K0.gdim_one, one_smul]
    · intro p hp hne
      have hp1 : p.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by
        have := Multiset.mem_antidiagonal.1 (Multiset.mem_toFinset.1 hp)
        rw [h0, zero_add] at this
        exact this))
      rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
        LinearMap.comp_assoc, DirectSum.component_comp_lof ℤ[T;T⁻¹] 0 p.1, dif_neg hp1,
        LinearMap.comp_zero, TensorProduct.map_zero_left, LinearMap.zero_apply, map_zero]
    · intro h
      exact absurd (Multiset.mem_toFinset.2 (Multiset.mem_antidiagonal.2 (zero_add ν))) h
  exact DFunLike.congr_fun key x

/-- Property. The counit law `(id ⊗ ε) ∘ [Res] = id`, for the counit `ε : K₀(R) → ℤ[q, q⁻¹]`,
the graded dimension of the component in `K₀(R(0))`, and `K₀(R) ⊗ ℤ[q, q⁻¹] = K₀(R)`. -/
theorem IsComul.counit_right {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ) (x : ⨁ ν, K₀ c Q ν) :
    TensorProduct.rid ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν)
      (TensorProduct.map LinearMap.id
        (K0.gdim c Q ∘ₗ DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0)
        (Δ x)) = x := by
  obtain ⟨res, hres, hΔ⟩ := h
  have key : (TensorProduct.rid ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id
        (K0.gdim c Q ∘ₗ DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0) ∘ₗ
      Δ = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun ν => LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
    rw [hΔ, map_sum, map_sum, Finset.sum_eq_single (ν, 0)]
    · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp,
        IsRestriction.apply_add_zero c Q (hres ν 0), castHom_component_lof,
        TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.comp_apply,
        LinearMap.comp_apply]
      have h1 : DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 (K0.one c Q)) = K0.one c Q :=
        DirectSum.component.lof_self ..
      rw [h1, K0.gdim_one, one_smul]
    · intro p hp hne
      have hp2 : p.2 ≠ 0 := fun h0 => hne (Prod.ext (by
        have := Multiset.mem_antidiagonal.1 (Multiset.mem_toFinset.1 hp)
        rw [h0, add_zero] at this
        exact this) h0)
      rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
        LinearMap.comp_assoc, DirectSum.component_comp_lof ℤ[T;T⁻¹] 0 p.2, dif_neg hp2,
        LinearMap.comp_zero, TensorProduct.map_zero_right, LinearMap.zero_apply, map_zero]
    · intro h
      exact absurd (Multiset.mem_toFinset.2 (Multiset.mem_antidiagonal.2 (add_zero ν))) h
  exact DFunLike.congr_fun key x

/-- Property. `[Res]` has a counit, as a twisted bialgebra must: a homomorphism of algebras
`ε : K₀(R) → ℤ[q, q⁻¹]` that vanishes on the summands `K₀(R(ν))` with `ν ≠ 0` and has
`(ε ⊗ id) ∘ [Res] = id = (id ⊗ ε) ∘ [Res]`. -/
theorem IsComul.exists_counit {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ) :
    ∃ ε : (⨁ ν, K₀ c Q ν) →ₐ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹],
      (∀ (ν : I →₀ ℕ) (x : ⨁ ν, K₀ c Q ν), ν ≠ 0 →
        x ∈ LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
          (Finsupp.toMultiset ν)) → ε x = 0) ∧
      ε.toLinearMap.rTensor (⨁ ν, K₀ c Q ν) ∘ₗ Δ =
        TensorProduct.mk ℤ[T;T⁻¹] ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν) 1 ∧
      ε.toLinearMap.lTensor (⨁ ν, K₀ c Q ν) ∘ₗ Δ =
        (TensorProduct.mk ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν) ℤ[T;T⁻¹]).flip 1 := by
  refine ⟨K0.counit c Q, ?_, LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
  · rintro ν _ hν ⟨x, rfl⟩
    exact K0.counit_lof_of_ne c Q (fun h0 => hν (by
      rw [← Finsupp.toMultiset_toFinsupp ν, h0, map_zero])) x
  · have h1 := IsComul.counit_left c Q h x
    rw [LinearMap.comp_apply, TensorProduct.mk_apply, ← h1, ← TensorProduct.lid_symm_apply,
      LinearEquiv.symm_apply_apply, h1]
    rfl
  · have h1 := IsComul.counit_right c Q h x
    rw [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, ← h1,
      ← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply, h1]
    rfl

/-- Property. `[Res]` respects the grading by `ℕ[I]`, as a twisted bialgebra must: it sends
the summand `K₀(R(ν))` into the sum of the `K₀(R(ν')) ⊗ K₀(R(ν''))` with `ν' + ν'' = ν`. -/
theorem IsComul.map_mem {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ) (ν : I →₀ ℕ)
    (x : ⨁ ν, K₀ c Q ν)
    (hx : x ∈ LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
      (Finsupp.toMultiset ν))) :
    Δ x ∈ ⨆ p : {p : (I →₀ ℕ) × (I →₀ ℕ) // p.1 + p.2 = ν},
      LinearMap.range (TensorProduct.map
        (LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
          (Finsupp.toMultiset p.1.1))).subtype
        (LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
          (Finsupp.toMultiset p.1.2))).subtype) := by
  obtain ⟨res, -, hΔ⟩ := h
  obtain ⟨a, rfl⟩ := hx
  rw [hΔ]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hp' : Multiset.toFinsupp p.1 + Multiset.toFinsupp p.2 = ν := by
    rw [← map_add, Multiset.mem_antidiagonal.1 (Multiset.mem_toFinset.1 hp),
      Finsupp.toMultiset_toFinsupp]
  generalize res p.1 p.2 _ = t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul y z =>
    rw [TensorProduct.map_tmul]
    exact TwistedBialgebra.tmul_mem_iSup_range
      (ℬ := fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
        (Finsupp.toMultiset ν))) hp'
      (K0.lof_mem_range c Q (Multiset.toFinsupp_toMultiset p.1).symm y)
      (K0.lof_mem_range c Q (Multiset.toFinsupp_toMultiset p.2).symm z)
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

/-- Property. Of the laws of a twisted bialgebra, `[Res]` has the grading, the unit and the
counit: with the grading of `K₀(R)` by the summands `K₀(R(ν))`, it makes `K₀(R)` a twisted
bialgebra, for the unit `q` and any pairing `b` of degrees, as soon as it is coassociative and
multiplicative for the twisted product `(x₁ ⊗ x₂) (x₁' ⊗ x₂') = q ^ (-b |x₂| |x₁'|) x₁ x₁' ⊗ x₂ x₂'`
(Proposition 3.2 of Khovanov and Lauda, for `b` the form of the graph). -/
theorem IsComul.isTwistedBialgebra
    [GradedAlgebra fun ν : I →₀ ℕ => LinearMap.range
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))]
    (b : (I →₀ ℕ) →+ (I →₀ ℕ) →+ ℤ)
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (h : K0.IsComul c Q Δ)
    (hassoc : (TensorProduct.assoc ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν) (⨁ ν, K₀ c Q ν)
      (⨁ ν, K₀ c Q ν)).toLinearMap ∘ₗ Δ.rTensor (⨁ ν, K₀ c Q ν) ∘ₗ Δ =
        Δ.lTensor (⨁ ν, K₀ c Q ν) ∘ₗ Δ)
    (hmul : ∀ x y : ⨁ ν, K₀ c Q ν, Δ (x * y) = TwistedBialgebra.mul (isUnit_T 1).unit b
      (fun ν : I →₀ ℕ => LinearMap.range
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))) (Δ x) (Δ y)) :
    IsTwistedBialgebra (isUnit_T 1).unit b
      (fun ν : I →₀ ℕ => LinearMap.range
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))) Δ :=
  ⟨hassoc, IsComul.map_mem c Q h, IsComul.map_one c Q h, hmul, IsComul.exists_counit c Q h⟩

variable [hc : Fact (∀ i j, c i j = c j i)]

/-- Value. Proposition 3.2 of Khovanov and Lauda on the classes of two vertices `i ≠ j`:
`[Res] ([P_i] [P_j]) = [Res] [P_i] · [Res] [P_j]` for the twisted product
`(x₁ ⊗ x₂) (x₁' ⊗ x₂') = q ^ (-(|x₂| · |x₁'|)) x₁ x₁' ⊗ x₂ x₂'` of `K₀(R) ⊗ K₀(R)`, where the
degrees are taken in the grading of `K₀(R)` by the summands `K₀(R(ν))` and `ν · ν'` is the
bilinear form on `ℕ[I]` with the values `i · j` on the vertices. -/
theorem IsComul.map_mul_divClass_single [Fact (∀ i, c i i = 2)]
    [GradedAlgebra fun ν : I →₀ ℕ => LinearMap.range
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))]
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (h : K0.IsComul c Q Δ) {i j : I} (hij : i ≠ j)
    (hQ : Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j)) :
    Δ (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(j, 1)]) =
      TwistedBialgebra.mul (isUnit_T 1).unit
        (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
          (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (c i j)))
        (fun ν : I →₀ ℕ => LinearMap.range
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν)))
        (Δ (K0.divClass c Q [(i, 1)])) (Δ (K0.divClass c Q [(j, 1)])) := by
  have hmem : ∀ l : I, K0.divClass c Q [(l, 1)] ∈ LinearMap.range
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset (Finsupp.single l 1))) :=
    fun l => K0.lof_mem_range c Q (by
      rw [Finsupp.toMultiset_single, one_nsmul, divContent_single]) _
  have hone : (1 : ⨁ ν, K₀ c Q ν) ∈ LinearMap.range
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset (0 : I →₀ ℕ))) :=
    SetLike.GradedOne.one_mem (A := fun ν : I →₀ ℕ => LinearMap.range
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν)))
  have hT : ∀ n : ℤ, (((isUnit_T 1).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := fun n => by
    have key : ∀ m : ℕ, (((isUnit_T 1).unit ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T m := fun m => by
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_one]
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, key]
    · rw [zpow_neg, zpow_natCast]
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [key, ← T_add, add_neg_cancel, T_zero]
  have hmul := @TwistedBialgebra.mul_tmul_of_mem ℤ[T;T⁻¹] _ (isUnit_T 1).unit (I →₀ ℕ) _ _
    (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
      (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (c i j))) (⨁ ν, K₀ c Q ν) _ _
    (fun ν : I →₀ ℕ => LinearMap.range
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))) _
  rw [IsComul.map_divClass_single_mul_single c Q h hij hQ, IsComul.map_divClass_single c Q h i,
    IsComul.map_divClass_single c Q h j]
  simp only [map_add, LinearMap.add_apply]
  rw [hmul _ _ hone (hmem j), hmul _ _ hone hone, hmul _ _ (hmem i) (hmem j),
    hmul _ _ (hmem i) hone, hT, hT, hT, hT]
  simp only [map_zero, AddMonoidHom.zero_apply, neg_zero, T_zero, one_smul, mul_one, one_mul,
    Finsupp.liftAddHom_apply_single, multiplesHom_apply, one_smul]
  abel

/-- Example. For a graph `G` and a field `k`, the case of Khovanov and Lauda, and the grading
of `K₀(R)` by the summands `K₀(R(ν))`: a comultiplication `[Res]` is multiplicative on the
classes of two different vertices, `[Res] ([P_i] [P_j]) = [Res] [P_i] · [Res] [P_j]`, for the
twisted product with `q ^ (-(ν · ν'))` and the form of the graph. -/
theorem IsComul.map_mul_divClass_single_graph (G : SimpleGraph I)
    [GradedAlgebra fun ν : I →₀ ℕ => LinearMap.range
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ (graphForm G) (graphDatum (k := k) G))
        (Finsupp.toMultiset ν))]
    {Δ : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →ₗ[ℤ[T;T⁻¹]]
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) ⊗[ℤ[T;T⁻¹]]
        (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)}
    (h : K0.IsComul (graphForm G) (graphDatum G) Δ) {i j : I} (hij : i ≠ j) :
    Δ (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(j, 1)]) =
      TwistedBialgebra.mul (isUnit_T 1).unit
        (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
          (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (graphForm G i j)))
        (fun ν : I →₀ ℕ => LinearMap.range
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ (graphForm G) (graphDatum (k := k) G))
            (Finsupp.toMultiset ν)))
        (Δ (K0.divClass (graphForm G) (graphDatum G) [(i, 1)]))
        (Δ (K0.divClass (graphForm G) (graphDatum G) [(j, 1)])) := by
  refine IsComul.map_mul_divClass_single (graphForm G) (graphDatum G) h hij ?_
  unfold graphDatum
  by_cases hadj : G.Adj i j
  · rw [if_neg hij, if_pos hadj, if_neg hij.symm, if_pos hadj.symm, map_add,
      MvPolynomial.rename_X, MvPolynomial.rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right, add_comm]
  · rw [if_neg hij, if_neg hadj, if_neg hij.symm, if_neg fun h' => hadj h'.symm]
    exact (_root_.map_one (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1))).symm

/-- Value. `[Res]` is coassociative on the class of a vertex `i`:
`([Res] ⊗ id) ([Res] [P_i]) = (id ⊗ [Res]) ([Res] [P_i])`, both being
`[P_i] ⊗ 1 ⊗ 1 + 1 ⊗ [P_i] ⊗ 1 + 1 ⊗ 1 ⊗ [P_i]`. -/
theorem IsComul.coassoc_divClass_single [Fact (∀ i, c i i = 2)]
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (h : K0.IsComul c Q Δ) (i : I) :
    TensorProduct.assoc ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν) (⨁ ν, K₀ c Q ν) (⨁ ν, K₀ c Q ν)
        (Δ.rTensor (⨁ ν, K₀ c Q ν) (Δ (K0.divClass c Q [(i, 1)]))) =
      Δ.lTensor (⨁ ν, K₀ c Q ν) (Δ (K0.divClass c Q [(i, 1)])) := by
  simp only [IsComul.map_divClass_single c Q h, IsComul.map_one c Q h, map_add,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_add, TensorProduct.assoc_tmul]
  abel

/-- Value. `[Res]` is coassociative on the product of the classes of two vertices `i ≠ j`:
`([Res] ⊗ id) ([Res] ([P_i] [P_j])) = (id ⊗ [Res]) ([Res] ([P_i] [P_j]))`. -/
theorem IsComul.coassoc_divClass_single_mul_single [Fact (∀ i, c i i = 2)]
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (h : K0.IsComul c Q Δ) {i j : I} (hij : i ≠ j)
    (hQ : Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j)) :
    TensorProduct.assoc ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν) (⨁ ν, K₀ c Q ν) (⨁ ν, K₀ c Q ν)
        (Δ.rTensor (⨁ ν, K₀ c Q ν)
          (Δ (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(j, 1)]))) =
      Δ.lTensor (⨁ ν, K₀ c Q ν)
        (Δ (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(j, 1)])) := by
  simp only [IsComul.map_divClass_single_mul_single c Q h hij hQ,
    IsComul.map_divClass_single c Q h, IsComul.map_one c Q h, map_add, map_smul,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_add, TensorProduct.assoc_tmul, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', smul_add]
  abel

end ComulTwisted

section ComulSameColour

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- Example. For a vertex `i` with `i · i > 0` there is a map induced by the restriction
`Res_{i,i}`, the first restriction across a crossing of two strands of the same colour: as
`R(2i)` is free of rank two over `R(i) ⊗ R(i)`, the polynomials in the two dots, every finitely
generated graded projective module `X` over `R(2i)` is free over `R(i) ⊗ R(i)` on homogeneous
elements, and the map sends `[X]` to the sum of `q ^ d [R(i)] ⊗ [R(i)]` over the degrees `d` of
a basis. -/
theorem isRestriction_resPair (i : I) (hi : 0 < c i i) :
    IsRestriction c Q ({i} : Multiset I) ({i} : Multiset I) (K0.resPair c Q i hi) := by
  refine ⟨fun X hX => ?_, fun X hX n M N hM hN h => ?_⟩
  · obtain ⟨n, δ, φ, h1, h2, h3, h4⟩ := exists_restriction_decomposition_pair c Q i hi X hX
    exact ⟨n, fun a => unitModule c Q {i} (δ a), fun _ => unitModule c Q {i} 0,
      fun a => isFGProjective_unitModule c Q {i} (δ a),
      fun _ => isFGProjective_unitModule c Q {i} 0, φ, h1, h2, h3, h4⟩
  · obtain ⟨φ, h1, h2, h3, h4⟩ := h
    exact K0.resPair_of c Q i hi X hX M N hM hN φ h1 h2 h3 h4

/-- Value. For a vertex `i` with `i · i > 0`, a map induced by the restriction `Res_{i,i}`
sends the class of `R(2i){m}` to `(q ^ m + q ^ (m - i · i)) [R(i)] ⊗ [R(i)]`: the module `R(2i)`
is free over `R(i) ⊗ R(i)` with the basis `1`, `τ`, where the crossing `τ` of the two strands
has degree `-(i · i)`. -/
theorem IsRestriction.apply_unit_pair {i : I} (hi : 0 < c i i)
    {Δ : K₀ c Q (({i} : Multiset I) + ({i} : Multiset I)) →ₗ[ℤ[T;T⁻¹]]
      K₀ c Q ({i} : Multiset I) ⊗[ℤ[T;T⁻¹]] K₀ c Q ({i} : Multiset I)}
    (h : IsRestriction c Q ({i} : Multiset I) ({i} : Multiset I) Δ) (m : ℤ) :
    Δ (ofMatrix (fun _ : Unit => m)
        (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q (({i} : Multiset I) + ({i} : Multiset I))))
        (single_mul_single (mul_one 1)) (IsHomog.single (one_mem_grading c Q _) m)) =
      (T m + T (m - c i i) : ℤ[T;T⁻¹]) •
        (ofMatrix (fun _ : Unit => 0)
            (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
            (single_mul_single (mul_one 1))
            (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0) ⊗ₜ[ℤ[T;T⁻¹]]
          ofMatrix (fun _ : Unit => 0)
            (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
            (single_mul_single (mul_one 1))
            (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0)) := by
  rw [isRestriction_unique c Q h (isRestriction_resPair c Q i hi)]
  exact K0.resPair_unit c Q i hi m

variable [DecidableEq I]

/-- The pairs of elements of `ℕ[I]` with sum `2i`. -/
theorem antidiagonal_pair_self (i : I) :
    (Multiset.antidiagonal (({i} : Multiset I) + ({i} : Multiset I))).toFinset =
      {((({i} : Multiset I) + ({i} : Multiset I), (0 : Multiset I)) :
        Multiset I × Multiset I), (({i} : Multiset I), ({i} : Multiset I)),
        ((0 : Multiset I), ({i} : Multiset I) + ({i} : Multiset I))} := by
  rw [antidiagonal_pair]
  ext p
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Example. Restriction induces a map `K₀(R(2i)) → K₀(R(i)) ⊗ K₀(R(i))` for a vertex `i` with
`i · i > 0`, as for every vertex of a graph: it sends `[R(2i){m}]` to
`(q ^ m + q ^ (m - i · i)) [R(i)] ⊗ [R(i)]`, and the part of `[Res]` in `K₀(R(i)) ⊗ K₀(R(i))` is
this map, for every comultiplication `[Res]`. -/
theorem exists_isRestriction_single_single (i : I) (hi : 0 < c i i) :
    ∃ res, IsRestriction c Q ({i} : Multiset I) ({i} : Multiset I) res ∧
      (∀ m : ℤ, res (ofMatrix (fun _ : Unit => m)
          (Matrix.of fun _ _ : Unit =>
            (1 : KLRAlgebra Q (({i} : Multiset I) + ({i} : Multiset I))))
          (single_mul_single (mul_one 1)) (IsHomog.single (one_mem_grading c Q _) m)) =
        (T m + T (m - c i i) : ℤ[T;T⁻¹]) •
          (ofMatrix (fun _ : Unit => 0)
              (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
              (single_mul_single (mul_one 1))
              (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0) ⊗ₜ[ℤ[T;T⁻¹]]
            ofMatrix (fun _ : Unit => 0)
              (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
              (single_mul_single (mul_one 1))
              (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0))) ∧
      ∀ Δ, K0.IsComul c Q Δ → ∀ x : K₀ c Q (({i} : Multiset I) + ({i} : Multiset I)),
        TensorProduct.map (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) {i})
          (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) {i})
          (Δ (DirectSum.of (K₀ c Q) (({i} : Multiset I) + ({i} : Multiset I)) x)) = res x := by
  refine ⟨K0.resPair c Q i hi, isRestriction_resPair c Q i hi,
    fun m => K0.resPair_unit c Q i hi m, fun Δ hΔ x => ?_⟩
  obtain ⟨res', hres', h'⟩ := IsComul.component_of c Q hΔ {i} {i}
  rw [h', isRestriction_unique c Q hres' (isRestriction_resPair c Q i hi)]

/-- Example. Restriction induces a map `K₀(R(ν' + ν'')) → K₀(R(ν')) ⊗ K₀(R(ν''))` for every
decomposition `ν' + ν'' = 2i` of twice a vertex `i` with `i · i > 0`, and the part of `[Res]`
in `K₀(R(ν')) ⊗ K₀(R(ν''))` is this map, for every comultiplication `[Res]`: the three maps of
which `[Res]` is the sum on `K₀(R(2i))` all exist. -/
theorem exists_isRestriction_of_add_eq_pair_self {i : I} (hi : 0 < c i i) {ν' ν'' : Multiset I}
    (h : ν' + ν'' = ({i} : Multiset I) + ({i} : Multiset I)) :
    ∃ res, IsRestriction c Q ν' ν'' res ∧
      ∀ Δ, K0.IsComul c Q Δ → ∀ x : K₀ c Q (ν' + ν''),
        TensorProduct.map (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν')
          (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν'')
          (Δ (DirectSum.of (K₀ c Q) (ν' + ν'') x)) = res x := by
  have hex : ∃ res, IsRestriction c Q ν' ν'' res := by
    have hmem : (ν', ν'') ∈
        (Multiset.antidiagonal (({i} : Multiset I) + ({i} : Multiset I))).toFinset :=
      Multiset.mem_toFinset.2 (Multiset.mem_antidiagonal.2 h)
    rw [antidiagonal_pair_self, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hmem
    · obtain ⟨Δ, hΔ, -⟩ :=
        exists_isRestriction_add_zero c Q (({i} : Multiset I) + ({i} : Multiset I))
      exact ⟨Δ, hΔ⟩
    · exact ⟨_, isRestriction_resPair c Q i hi⟩
    · obtain ⟨Δ, hΔ, -⟩ :=
        exists_isRestriction_zero_add c Q (({i} : Multiset I) + ({i} : Multiset I))
      exact ⟨Δ, hΔ⟩
  obtain ⟨res, hres⟩ := hex
  refine ⟨res, hres, fun Δ hΔ x => ?_⟩
  obtain ⟨res', hres', h'⟩ := IsComul.component_of c Q hΔ ν' ν''
  rw [h', isRestriction_unique c Q hres' hres]

/-- Value. For a vertex `i` with `i · i > 0`, the part in `K₀(R(i)) ⊗ K₀(R(i))` of
`[Res] [R(2i){m}]` is `(q ^ m + q ^ (m - i · i)) [R(i)] ⊗ [R(i)]`; for `i · i = 2` and `m = 0`
this is the term `(1 + q⁻²) [P_i] ⊗ [P_i]` of `[Res] ([P_i] [P_i])`, the sum of `[P_i] ⊗ [P_i]`
and of its twist `q ^ (-(i · i)) [P_i] ⊗ [P_i]`. -/
theorem IsComul.proj_unit_pair {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ) {i : I}
    (hi : 0 < c i i) (m : ℤ) :
    TensorProduct.map (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) {i})
        (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) {i})
        (Δ (DirectSum.of (K₀ c Q) (({i} : Multiset I) + ({i} : Multiset I))
          (ofMatrix (fun _ : Unit => m)
            (Matrix.of fun _ _ : Unit =>
              (1 : KLRAlgebra Q (({i} : Multiset I) + ({i} : Multiset I))))
            (single_mul_single (mul_one 1)) (IsHomog.single (one_mem_grading c Q _) m)))) =
      (T m + T (m - c i i) : ℤ[T;T⁻¹]) •
        (ofMatrix (fun _ : Unit => 0)
            (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
            (single_mul_single (mul_one 1))
            (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0) ⊗ₜ[ℤ[T;T⁻¹]]
          ofMatrix (fun _ : Unit => 0)
            (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
            (single_mul_single (mul_one 1))
            (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0)) := by
  obtain ⟨res, hres, h'⟩ := IsComul.component_of c Q h {i} {i}
  rw [h']
  exact IsRestriction.apply_unit_pair c Q hi hres m


/-- The sum over the pairs `(ν', ν'')` with `ν' + ν'' = 2i` of the classes of the restrictions
`Res_{ν',ν''}` of an element `x` of `K₀(R(2i))` is `x ⊗ 1 + Res_{i,i} x + 1 ⊗ x`. -/
theorem sum_res_pair_self
    (res : ∀ ν' ν'' : Multiset I, K₀ c Q (ν' + ν'') →ₗ[ℤ[T;T⁻¹]]
      K₀ c Q ν' ⊗[ℤ[T;T⁻¹]] K₀ c Q ν'')
    (i : I) (hres : ∀ ν' ν'', ν' + ν'' = ({i} : Multiset I) + ({i} : Multiset I) →
      IsRestriction c Q ν' ν'' (res ν' ν''))
    (x : K₀ c Q (({i} : Multiset I) + ({i} : Multiset I))) :
    ∑ p ∈ (Multiset.antidiagonal (({i} : Multiset I) + ({i} : Multiset I))).toFinset,
        TensorProduct.map (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) p.1)
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) p.2)
          (res p.1 p.2 (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (p.1 + p.2)
            (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
              (({i} : Multiset I) + ({i} : Multiset I)) x))) =
      DirectSum.of (K₀ c Q) (({i} : Multiset I) + ({i} : Multiset I)) x ⊗ₜ[ℤ[T;T⁻¹]] 1 +
        TensorProduct.map (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) {i})
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) {i})
          (res ({i} : Multiset I) ({i} : Multiset I) x) +
        1 ⊗ₜ[ℤ[T;T⁻¹]] DirectSum.of (K₀ c Q) (({i} : Multiset I) + ({i} : Multiset I)) x := by
  have hne1 : (((({i} : Multiset I) + ({i} : Multiset I), (0 : Multiset I)) :
      Multiset I × Multiset I)) ∉ ({(({i} : Multiset I), ({i} : Multiset I)),
        ((0 : Multiset I), ({i} : Multiset I) + ({i} : Multiset I))} :
          Finset (Multiset I × Multiset I)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    refine ⟨fun _ h => Multiset.singleton_ne_zero i h.symm, fun h _ => ?_⟩
    have := congrArg Multiset.card h
    simp at this
  have hne2 : ((({i} : Multiset I), ({i} : Multiset I)) : Multiset I × Multiset I) ≠
      ((0 : Multiset I), ({i} : Multiset I) + ({i} : Multiset I)) :=
    fun h => Multiset.singleton_ne_zero i (congrArg Prod.fst h)
  rw [antidiagonal_pair_self, Finset.sum_insert hne1, Finset.sum_pair hne2]
  dsimp only
  rw [IsRestriction.apply_add_zero c Q (hres _ 0 (add_zero _)), castHom_component_lof,
    IsRestriction.apply_zero_add c Q (hres 0 _ (zero_add _)), castHom_component_lof,
    DirectSum.component.lof_self, TensorProduct.map_tmul, TensorProduct.map_tmul, ← add_assoc]
  rfl

/-- The defining property of the comultiplication `[Res]` on the summands `K₀(R(ν))` with
`ν ≤ μ`: there are linear maps `res ν' ν''`, induced by the restriction functors for
`ν' + ν'' ≤ μ`, and on the summand `K₀(R(ν))`, for `ν ≤ μ`, the map `Δ` is the sum of the maps
`res ν' ν''` over the pairs `(ν', ν'')` with `ν' + ν'' = ν`. A map is the comultiplication
`[Res]` when it has this property for every `μ`. -/
def IsComulUpTo (μ : Multiset I) (Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)) : Prop :=
  ∃ res : ∀ ν' ν'' : Multiset I, K₀ c Q (ν' + ν'') →ₗ[ℤ[T;T⁻¹]]
      K₀ c Q ν' ⊗[ℤ[T;T⁻¹]] K₀ c Q ν'',
    (∀ ν' ν'', ν' + ν'' ≤ μ → IsRestriction c Q ν' ν'' (res ν' ν'')) ∧
    ∀ ν ≤ μ, ∀ x : K₀ c Q ν,
      Δ (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν x) =
        ∑ p ∈ (Multiset.antidiagonal ν).toFinset,
          TensorProduct.map (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) p.1)
            (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) p.2)
            (res p.1 p.2 (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
              (p.1 + p.2) (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν x)))

/-- Property. A map is the comultiplication `[Res]` exactly when it has the defining property
of `[Res]` on the summands `K₀(R(ν))` with `ν ≤ μ`, for every `μ`. -/
theorem isComul_iff_forall_isComulUpTo {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} :
    K0.IsComul c Q Δ ↔ ∀ μ : Multiset I, IsComulUpTo c Q μ Δ := by
  constructor
  · rintro ⟨res, hres, hΔ⟩ μ
    exact ⟨res, fun ν' ν'' _ => hres ν' ν'', fun ν _ x => hΔ ν x⟩
  · intro h
    choose res hres hΔ using h
    refine ⟨fun ν' ν'' => res (ν' + ν'') ν' ν'', fun ν' ν'' => hres _ ν' ν'' le_rfl,
      fun ν x => ?_⟩
    rw [hΔ ν ν le_rfl x]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = ν := Multiset.mem_antidiagonal.1 (Multiset.mem_toFinset.1 hp)
    rw [isRestriction_unique c Q (hres ν p.1 p.2 hp'.le) (hres (p.1 + p.2) p.1 p.2 le_rfl)]

/-- Property. Two maps with the defining property of `[Res]` on the summands `K₀(R(ν))` with
`ν ≤ μ` agree on these summands. -/
theorem IsComulUpTo.apply_eq {μ : Multiset I} {Δ Δ' : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : IsComulUpTo c Q μ Δ)
    (h' : IsComulUpTo c Q μ Δ') {ν : Multiset I} (hν : ν ≤ μ) (x : K₀ c Q ν) :
    Δ (DirectSum.of (K₀ c Q) ν x) = Δ' (DirectSum.of (K₀ c Q) ν x) := by
  obtain ⟨res, hres, hΔ⟩ := h
  obtain ⟨res', hres', hΔ'⟩ := h'
  rw [← DirectSum.lof_eq_of ℤ[T;T⁻¹], hΔ ν hν, hΔ' ν hν]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = ν := Multiset.mem_antidiagonal.1 (Multiset.mem_toFinset.1 hp)
  rw [isRestriction_unique c Q (hres p.1 p.2 (hp'.le.trans hν))
    (hres' p.1 p.2 (hp'.le.trans hν))]

/-- Example. For a vertex `i` with `i · i > 0` there is a linear map `K₀(R) → K₀(R) ⊗ K₀(R)`
with the defining property of `[Res]` on the summands `K₀(R(0))`, `K₀(R(i))` and `K₀(R(2i))`,
built from the maps induced by the restrictions `Res_{ν',ν''}` with `ν' + ν'' ≤ 2i`, which all
exist; every comultiplication `[Res]` agrees with it on these summands. The values of `[Res]`
on `1`, `[P_i]`, `[P_i] [P_i]` and `[P_{i^(2)}]` are the values of this map. -/
theorem exists_isComulUpTo_pair_self (i : I) (hi : 0 < c i i) :
    ∃ Δ, IsComulUpTo c Q (({i} : Multiset I) + ({i} : Multiset I)) Δ ∧
      ∀ Δ', K0.IsComul c Q Δ' → ∀ ν ≤ ({i} : Multiset I) + ({i} : Multiset I),
        ∀ x : K₀ c Q ν, Δ' (DirectSum.of (K₀ c Q) ν x) = Δ (DirectSum.of (K₀ c Q) ν x) := by
  classical
  have hex : ∀ ν' ν'' : Multiset I, ν' + ν'' ≤ ({i} : Multiset I) + ({i} : Multiset I) →
      ∃ res, IsRestriction c Q ν' ν'' res := by
    intro ν' ν'' hle
    by_cases hcard : Multiset.card (ν' + ν'') ≤ 1
    · obtain ⟨res, hres, -⟩ := exists_isRestriction_of_card_le_one c Q hcard
      exact ⟨res, hres⟩
    · have heq : ν' + ν'' = ({i} : Multiset I) + ({i} : Multiset I) :=
        Multiset.eq_of_le_of_card_le hle (by rw [card_pairSum]; omega)
      obtain ⟨res, hres, -⟩ := exists_isRestriction_of_add_eq_pair_self c Q hi heq
      exact ⟨res, hres⟩
  let res : ∀ ν' ν'' : Multiset I, K₀ c Q (ν' + ν'') →ₗ[ℤ[T;T⁻¹]]
      K₀ c Q ν' ⊗[ℤ[T;T⁻¹]] K₀ c Q ν'' := fun ν' ν'' =>
    if h : ν' + ν'' ≤ ({i} : Multiset I) + ({i} : Multiset I) then (hex ν' ν'' h).choose else 0
  have hΔ : IsComulUpTo c Q (({i} : Multiset I) + ({i} : Multiset I))
      (DirectSum.toModule ℤ[T;T⁻¹] (Multiset I) _ fun ν =>
        ∑ p ∈ (Multiset.antidiagonal ν).toFinset,
          TensorProduct.map (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) p.1)
              (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) p.2) ∘ₗ
            res p.1 p.2 ∘ₗ DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (p.1 + p.2) ∘ₗ
              DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν) := by
    refine ⟨res, fun ν' ν'' h => ?_, fun ν _ x => ?_⟩
    · simp only [res, dif_pos h]
      exact (hex ν' ν'' h).choose_spec
    · rw [DirectSum.toModule_lof]
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
  exact ⟨_, hΔ, fun Δ' hΔ' ν hν x =>
    IsComulUpTo.apply_eq c Q ((isComul_iff_forall_isComulUpTo c Q).1 hΔ' _) hΔ hν x⟩

/-- Value. A map `Δ` with the defining property of `[Res]` up to `μ` has `Δ 1 = 1 ⊗ 1`. -/
theorem IsComulUpTo.map_one {μ : Multiset I} {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : IsComulUpTo c Q μ Δ) :
    Δ 1 = 1 ⊗ₜ[ℤ[T;T⁻¹]] 1 := by
  obtain ⟨res, hres, hΔ⟩ := h
  have h1 : DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ((0 : Multiset I) + 0)
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 (K0.one c Q)) = K0.one c Q :=
    DirectSum.component.lof_self ..
  have h2 : (1 : ⨁ ν, K₀ c Q ν) =
      DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 (K0.one c Q) := rfl
  rw [h2, hΔ 0 (Multiset.zero_le μ), Multiset.antidiagonal_zero, Multiset.toFinset_singleton,
    Finset.sum_singleton, h1, IsRestriction.apply_one c Q
      (hres 0 0 ((add_zero (0 : Multiset I)).le.trans (Multiset.zero_le μ))),
    TensorProduct.map_tmul]

/-- Value. A map `Δ` with the defining property of `[Res]` up to `μ` has
`Δ x = x ⊗ 1 + 1 ⊗ x` for `x` in the summand `K₀(R(i))` of a vertex `i ≤ μ`. -/
theorem IsComulUpTo.map_of_singleton {μ : Multiset I} {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : IsComulUpTo c Q μ Δ) {ν : Multiset I}
    (i : I) (hν : ν = {i}) (hμ : ν ≤ μ) (x : K₀ c Q ν) :
    Δ (DirectSum.of (K₀ c Q) ν x) = DirectSum.of (K₀ c Q) ν x ⊗ₜ[ℤ[T;T⁻¹]] 1 +
      1 ⊗ₜ[ℤ[T;T⁻¹]] DirectSum.of (K₀ c Q) ν x := by
  subst hν
  obtain ⟨res, hres, hΔ⟩ := h
  have hanti : (Multiset.antidiagonal ({i} : Multiset I)).toFinset =
      {(({i} : Multiset I), (0 : Multiset I)), (0, {i})} := by
    rw [← Multiset.cons_zero i, Multiset.antidiagonal_cons, Multiset.antidiagonal_zero]
    ext p
    simp [or_comm]
  have hne : ((({i} : Multiset I), (0 : Multiset I)) : Multiset I × Multiset I) ≠ (0, {i}) :=
    fun h => Multiset.singleton_ne_zero i (congrArg Prod.fst h)
  rw [← DirectSum.lof_eq_of ℤ[T;T⁻¹], hΔ _ hμ, hanti, Finset.sum_pair hne]
  dsimp only
  rw [IsRestriction.apply_add_zero c Q (hres {i} 0 ((add_zero _).le.trans hμ)),
    IsRestriction.apply_zero_add c Q (hres 0 {i} ((zero_add _).le.trans hμ)),
    castHom_component_lof, castHom_component_lof, TensorProduct.map_tmul,
    TensorProduct.map_tmul]
  rfl

variable [hc : Fact (∀ i j, c i j = c j i)]

/-- Value. A map `Δ` with the defining property of `[Res]` up to `2i` has
`Δ [P_i] = [P_i] ⊗ 1 + 1 ⊗ [P_i]`. -/
theorem IsComulUpTo.map_divClass_single [Fact (∀ i, c i i = 2)] {i : I}
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (h : IsComulUpTo c Q (({i} : Multiset I) + ({i} : Multiset I)) Δ) :
    Δ (K0.divClass c Q [(i, 1)]) = K0.divClass c Q [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]] 1 +
      1 ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass c Q [(i, 1)] :=
  IsComulUpTo.map_of_singleton c Q h i (divContent_single i)
    ((divContent_single i).le.trans (Multiset.le_add_right _ _)) _

/-- `[P_i] [P_i]` is the class of the free module `R(2i)` of rank one. -/
theorem divClass_single_mul_self_eq [Fact (∀ i, c i i = 2)] (i : I) :
    K0.divClass c Q [(i, 1)] * K0.divClass c Q [(i, 1)] =
      DirectSum.of (K₀ c Q) (({i} : Multiset I) + ({i} : Multiset I))
        (ofMatrix (fun _ : Unit => 0)
          (Matrix.of fun _ _ : Unit =>
            (1 : KLRAlgebra Q (({i} : Multiset I) + ({i} : Multiset I))))
          (single_mul_single (mul_one 1))
          (IsHomog.single (one_mem_grading c Q _) 0)) := by
  obtain ⟨s⟩ := Seq.nonempty ({i} : Multiset I)
  have hi : K0.divClass c Q [(i, 1)] = DirectSum.of (K₀ c Q) ({i} : Multiset I)
      (ofMatrix (fun _ : Unit => 0)
        (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
        (single_mul_single (mul_one 1))
        (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0)) :=
    (divClass_single c Q i).trans (of_ofMatrix_one_congr c Q (divContent_single i) 0)
  have hi' : (ofMatrix (fun _ : Unit => 0)
      (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
      (single_mul_single (mul_one 1))
      (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0) : K₀ c Q {i}) =
      ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s)
        (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
        (IsHomog.single (idem_mem_grading c Q _ s) 0) :=
    ofMatrix_congr rfl (by rw [idem_eq_one_of_forall_eq Q (forall_eq_singleton i) s]) _ _ _ _
  rw [hi, hi', idem_mul_idem c Q s s 0 0]
  exact congrArg _ (ofMatrix_congr (funext fun _ => add_zero 0)
    (by rw [idem_eq_one_of_forall_eq Q (forall_eq_pairSum i) (s.append s)]) _ _ _ _)

/-- Value. Khovanov–Lauda, Proposition 2.19 and the twisted bialgebra structure for two strands
of one colour: a map `Δ` with the defining property of `[Res]` up to `2i` has
`Δ ([P_i] [P_i]) = [P_i] [P_i] ⊗ 1 + (1 + q ^ (-(i · i))) [P_i] ⊗ [P_i] + 1 ⊗ [P_i] [P_i]`,
the square of `Δ [P_i] = [P_i] ⊗ 1 + 1 ⊗ [P_i]` for the twisted multiplication
`(x₁ ⊗ x₂) (y₁ ⊗ y₂) = q ^ (-(|x₂| · |y₁|)) x₁ y₁ ⊗ x₂ y₂`; here `i · i = 2`, and the middle
coefficient is `1 + q⁻²`, not `2`. -/
theorem IsComulUpTo.map_divClass_single_mul_self [hd : Fact (∀ i, c i i = 2)] {i : I}
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (h : IsComulUpTo c Q (({i} : Multiset I) + ({i} : Multiset I)) Δ) :
    Δ (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(i, 1)]) =
      (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(i, 1)]) ⊗ₜ[ℤ[T;T⁻¹]] 1 +
        (1 + T (-2) : ℤ[T;T⁻¹]) •
          (K0.divClass c Q [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass c Q [(i, 1)]) +
        1 ⊗ₜ[ℤ[T;T⁻¹]] (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(i, 1)]) := by
  have hi : K0.divClass c Q [(i, 1)] = DirectSum.of (K₀ c Q) ({i} : Multiset I)
      (ofMatrix (fun _ : Unit => 0)
        (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
        (single_mul_single (mul_one 1))
        (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0)) :=
    (divClass_single c Q i).trans (of_ofMatrix_one_congr c Q (divContent_single i) 0)
  have hprod := divClass_single_mul_self_eq c Q i
  have hpos : 0 < c i i := by
    rw [hd.out i]
    exact two_pos
  obtain ⟨res, hres, hΔ⟩ := h
  rw [hprod]
  refine ((hΔ _ le_rfl _).trans
    (sum_res_pair_self c Q res i (fun ν' ν'' he => hres ν' ν'' he.le) _)).trans ?_
  rw [IsRestriction.apply_unit_pair c Q hpos (hres _ _ le_rfl) 0, hi, hd.out i, map_smul,
    TensorProduct.map_tmul, T_zero]
  rfl

/-- Value. The comultiplication of the divided power: a map `Δ` with the defining property of
`[Res]` up to `2i` has `Δ [P_{i^(2)}] = [P_{i^(2)}] ⊗ 1 + q⁻¹ [P_i] ⊗ [P_i] + 1 ⊗ [P_{i^(2)}]`,
the formula `Δ θ_i^(2) = θ_i^(2) ⊗ 1 + q⁻¹ θ_i ⊗ θ_i + 1 ⊗ θ_i^(2)` of the twisted bialgebra
`f`: the graded rank of `P_{i^(2)}` over the polynomials in the two dots is `q⁻¹`, as
`P_{ii} ≅ P_{i^(2)}{1} ⊕ P_{i^(2)}{-1}` has the rank `1 + q⁻²`, with the basis `1`, `τ` of the
degrees `0`, `-2`. The coefficient is `q⁻¹`, not `q` and not `1`. -/
theorem IsComulUpTo.map_divClass_two [hd : Fact (∀ i, c i i = 2)] {i : I}
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (h : IsComulUpTo c Q (({i} : Multiset I) + ({i} : Multiset I)) Δ) :
    Δ (K0.divClass c Q [(i, 2)]) =
      K0.divClass c Q [(i, 2)] ⊗ₜ[ℤ[T;T⁻¹]] 1 +
        (T (-1) : ℤ[T;T⁻¹]) •
          (K0.divClass c Q [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass c Q [(i, 1)]) +
        1 ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass c Q [(i, 2)] := by
  have hi : K0.divClass c Q [(i, 1)] = DirectSum.of (K₀ c Q) ({i} : Multiset I)
      (ofMatrix (fun _ : Unit => 0)
        (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ({i} : Multiset I)))
        (single_mul_single (mul_one 1))
        (IsHomog.single (one_mem_grading c Q ({i} : Multiset I)) 0)) :=
    (divClass_single c Q i).trans (of_ofMatrix_one_congr c Q (divContent_single i) 0)
  have hμ : divContent [(i, 2)] = ({i} : Multiset I) + ({i} : Multiset I) := by
    simp [divContent, two_nsmul]
  obtain ⟨x, hx⟩ : ∃ x : K₀ c Q (({i} : Multiset I) + ({i} : Multiset I)),
      K0.divClass c Q [(i, 2)] = DirectSum.of (K₀ c Q) _ x := by
    rw [divClass_two]
    generalize (T (-1) : ℤ[T;T⁻¹]) • ofMatrix (fun _ : Unit => 0)
      (Matrix.of fun _ _ : Unit => psi Q (divContent [(i, 2)]) (divIdem Q [(i, 2)]))
      (divMatrix_mul_self Q [(i, 2)]) (divMatrix_isHomog c Q [(i, 2)] 0) = y
    revert y
    rw [hμ]
    exact fun y => ⟨y, rfl⟩
  have hpos : 0 < c i i := by
    rw [hd.out i]
    exact two_pos
  have hsq : (T 1 + T (-1) : ℤ[T;T⁻¹]) • x = ofMatrix (fun _ : Unit => 0)
      (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q (({i} : Multiset I) + ({i} : Multiset I))))
      (single_mul_single (mul_one 1)) (IsHomog.single (one_mem_grading c Q _) 0) := by
    refine DirectSum.of_injective (β := K₀ c Q) (({i} : Multiset I) + ({i} : Multiset I)) ?_
    rw [DirectSum.of_smul, ← hx, ← divClass_single_mul_self c Q i]
    exact divClass_single_mul_self_eq c Q i
  have hp : (T 1 + T (-1) : ℤ[T;T⁻¹]) ≠ 0 := fun h0 => by
    have h1 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 1) h0
    simp at h1
  have hpr : (T 1 + T (-1) : ℤ[T;T⁻¹]) * T (-1) = 1 + T (-c i i) := by
    rw [add_mul, ← T_add, ← T_add, hd.out i]
    rfl
  obtain ⟨res, hres, hΔ⟩ := h
  rw [hx]
  refine ((hΔ _ le_rfl _).trans
    (sum_res_pair_self c Q res i (fun ν' ν'' he => hres ν' ν'' he.le) x)).trans ?_
  rw [isRestriction_unique c Q (hres _ _ le_rfl) (isRestriction_resPair c Q i hpos),
    K0.resPair_eq_of_smul_eq c Q i hpos x hp hsq hpr, hi, map_smul, TensorProduct.map_tmul]
  rfl

/-- Value. Proposition 3.2 of Khovanov and Lauda on the square of the class of a vertex `i`: a
map `Δ` with the defining property of `[Res]` up to `2i` has
`Δ ([P_i] [P_i]) = Δ [P_i] · Δ [P_i]` for the twisted product
`(x₁ ⊗ x₂) (x₁' ⊗ x₂') = q ^ (-(|x₂| · |x₁'|)) x₁ x₁' ⊗ x₂ x₂'` of `K₀(R) ⊗ K₀(R)`, where the
degrees are taken in the grading of `K₀(R)` by the summands `K₀(R(ν))` and `ν · ν'` is the
bilinear form on `ℕ[I]` with the values `i · j` on the vertices. -/
theorem IsComulUpTo.map_mul_divClass_single_self [hd : Fact (∀ i, c i i = 2)] {i : I}
    [GradedAlgebra fun ν : I →₀ ℕ => LinearMap.range
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))]
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (h : IsComulUpTo c Q (({i} : Multiset I) + ({i} : Multiset I)) Δ) :
    Δ (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(i, 1)]) =
      TwistedBialgebra.mul (isUnit_T 1).unit
        (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
          (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (c i j)))
        (fun ν : I →₀ ℕ => LinearMap.range
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν)))
        (Δ (K0.divClass c Q [(i, 1)])) (Δ (K0.divClass c Q [(i, 1)])) := by
  have hmem : ∀ l : I, K0.divClass c Q [(l, 1)] ∈ LinearMap.range
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset (Finsupp.single l 1))) :=
    fun l => K0.lof_mem_range c Q (by
      rw [Finsupp.toMultiset_single, one_nsmul, divContent_single]) _
  have hone : (1 : ⨁ ν, K₀ c Q ν) ∈ LinearMap.range
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset (0 : I →₀ ℕ))) :=
    SetLike.GradedOne.one_mem (A := fun ν : I →₀ ℕ => LinearMap.range
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν)))
  have hT : ∀ n : ℤ, (((isUnit_T 1).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := fun n => by
    have key : ∀ m : ℕ, (((isUnit_T 1).unit ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T m := fun m => by
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_one]
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, key]
    · rw [zpow_neg, zpow_natCast]
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [key, ← T_add, add_neg_cancel, T_zero]
  have hmul := @TwistedBialgebra.mul_tmul_of_mem ℤ[T;T⁻¹] _ (isUnit_T 1).unit (I →₀ ℕ) _ _
    (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
      (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (c i j))) (⨁ ν, K₀ c Q ν) _ _
    (fun ν : I →₀ ℕ => LinearMap.range
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))) _
  rw [IsComulUpTo.map_divClass_single_mul_self c Q h, IsComulUpTo.map_divClass_single c Q h]
  simp only [map_add, LinearMap.add_apply]
  rw [hmul _ _ hone (hmem i), hmul _ _ hone hone, hmul _ _ (hmem i) (hmem i),
    hmul _ _ (hmem i) hone, hT, hT, hT, hT]
  simp only [map_zero, AddMonoidHom.zero_apply, neg_zero, T_zero, one_smul, mul_one, one_mul,
    Finsupp.liftAddHom_apply_single, multiplesHom_apply, one_smul, hd.out i, add_smul]
  abel

/-- Value. A map `Δ` with the defining property of `[Res]` up to `2i` is coassociative on the
square of the class of the vertex `i`:
`(Δ ⊗ id) (Δ ([P_i] [P_i])) = (id ⊗ Δ) (Δ ([P_i] [P_i]))`. -/
theorem IsComulUpTo.coassoc_divClass_single_mul_self [Fact (∀ i, c i i = 2)] {i : I}
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (h : IsComulUpTo c Q (({i} : Multiset I) + ({i} : Multiset I)) Δ) :
    TensorProduct.assoc ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν) (⨁ ν, K₀ c Q ν) (⨁ ν, K₀ c Q ν)
        (Δ.rTensor (⨁ ν, K₀ c Q ν)
          (Δ (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(i, 1)]))) =
      Δ.lTensor (⨁ ν, K₀ c Q ν)
        (Δ (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(i, 1)])) := by
  simp only [IsComulUpTo.map_divClass_single_mul_self c Q h,
    IsComulUpTo.map_divClass_single c Q h, IsComulUpTo.map_one c Q h, map_add, map_smul,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_add, TensorProduct.assoc_tmul, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', smul_add, add_smul, one_smul]
  abel

/-- Value. Khovanov–Lauda, Proposition 2.19 and the twisted bialgebra structure for two strands
of one colour: `[Res] ([P_i] [P_i]) = [P_i] [P_i] ⊗ 1 + (1 + q⁻²) [P_i] ⊗ [P_i] + 1 ⊗ [P_i] [P_i]`
for a vertex `i`, the twisted square of `[Res] [P_i] = [P_i] ⊗ 1 + 1 ⊗ [P_i]`; the middle
coefficient is `1 + q⁻²`, not `2`. -/
theorem IsComul.map_divClass_single_mul_self [Fact (∀ i, c i i = 2)]
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (h : K0.IsComul c Q Δ) (i : I) :
    Δ (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(i, 1)]) =
      (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(i, 1)]) ⊗ₜ[ℤ[T;T⁻¹]] 1 +
        (1 + T (-2) : ℤ[T;T⁻¹]) •
          (K0.divClass c Q [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass c Q [(i, 1)]) +
        1 ⊗ₜ[ℤ[T;T⁻¹]] (K0.divClass c Q [(i, 1)] * K0.divClass c Q [(i, 1)]) :=
  IsComulUpTo.map_divClass_single_mul_self c Q ((isComul_iff_forall_isComulUpTo c Q).1 h _)

/-- Example. For a vertex `i` of a graph, the case `i · i = 2` of Khovanov and Lauda: a
comultiplication `[Res]` on the Grothendieck ring of the algebras `R(ν)` of the graph has
`[Res] ([P_i] [P_i]) = [P_i] [P_i] ⊗ 1 + (1 + q⁻²) [P_i] ⊗ [P_i] + 1 ⊗ [P_i] [P_i]`. -/
theorem IsComul.map_divClass_single_mul_self_graph (G : SimpleGraph I)
    {Δ : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →ₗ[ℤ[T;T⁻¹]]
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) ⊗[ℤ[T;T⁻¹]]
        (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)}
    (h : K0.IsComul (graphForm G) (graphDatum G) Δ) (i : I) :
    Δ (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(i, 1)]) =
      (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
          K0.divClass (graphForm G) (graphDatum G) [(i, 1)]) ⊗ₜ[ℤ[T;T⁻¹]] 1 +
        (1 + T (-2) : ℤ[T;T⁻¹]) •
          (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]]
            K0.divClass (graphForm G) (graphDatum G) [(i, 1)]) +
        1 ⊗ₜ[ℤ[T;T⁻¹]] (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
          K0.divClass (graphForm G) (graphDatum G) [(i, 1)]) :=
  IsComul.map_divClass_single_mul_self (graphForm G) (graphDatum G) h i

/-- Value. The comultiplication of the divided power:
`[Res] [P_{i^(2)}] = [P_{i^(2)}] ⊗ 1 + q⁻¹ [P_i] ⊗ [P_i] + 1 ⊗ [P_{i^(2)}]` for a vertex `i`, the
formula `Δ θ_i^(2) = θ_i^(2) ⊗ 1 + q⁻¹ θ_i ⊗ θ_i + 1 ⊗ θ_i^(2)` of the twisted bialgebra `f`. -/
theorem IsComul.map_divClass_two [Fact (∀ i, c i i = 2)]
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (h : K0.IsComul c Q Δ) (i : I) :
    Δ (K0.divClass c Q [(i, 2)]) =
      K0.divClass c Q [(i, 2)] ⊗ₜ[ℤ[T;T⁻¹]] 1 +
        (T (-1) : ℤ[T;T⁻¹]) •
          (K0.divClass c Q [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass c Q [(i, 1)]) +
        1 ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass c Q [(i, 2)] :=
  IsComulUpTo.map_divClass_two c Q ((isComul_iff_forall_isComulUpTo c Q).1 h _)

end ComulSameColour

section Pairing

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- Property. At most one biadditive map on `K₀(R(ν))` has the graded dimensions of the spaces
`P^ψ ⊗_{R(ν)} P'` as values. -/
theorem isPairing_unique {ν : Multiset I} {B B' : K₀ c Q ν →+ K₀ c Q ν →+ LaurentSeries ℤ}
    (h : K0.IsPairing c Q ν B) (h' : K0.IsPairing c Q ν B') : B = B' := by
  refine hom_ext_ofMatrix fun n d p hp hd => hom_ext_ofMatrix fun n' d' p' hp' hd' => ?_
  refine HahnSeries.ext ?_
  funext N
  exact (h (Fin n) (Fin n') d p hp hd d' p' hp' hd' N).2.trans
    (h' (Fin n) (Fin n') d p hp hd d' p' hp' hd' N).2.symm

/-- Property. There is a graded dimension pairing on `K₀(R(ν))` when the flip `ψ` preserves
degrees and the homogeneous components of `R(ν)` are finite-dimensional and vanish in low
degrees. -/
theorem exists_isPairing (ν : Multiset I)
    (hψ : ∀ (m : ℤ) (a : KLRAlgebra Q ν), a ∈ grading c Q ν m → psi Q ν a ∈ grading c Q ν m)
    (hfin : ∀ m, Module.Finite k (grading c Q ν m)) {m₀ : ℤ}
    (hbdd : ∀ m < m₀, grading c Q ν m = ⊥) : ∃ B, K0.IsPairing c Q ν B :=
  K0.exists_isPairing c Q ν hψ hfin hbdd


/-- Value. The component of degree `N` of `P^ψ ⊗ P'` for `P = R(0){a}` and `P' = R(0){b}` has
dimension `1` for `N = a + b`, and `0` otherwise. -/
theorem finrank_pairSpace_zero (a b N : ℤ) :
    Module.finrank k (pairSpace c Q (0 : Multiset I) (fun _ : Unit => a)
      (Matrix.of fun _ _ => 1) (fun _ : Unit => b) (Matrix.of fun _ _ => 1) N) =
      if N = a + b then 1 else 0 :=
  KLRAlgebra.finrank_pairSpace_zero c Q a b N

/-- Value. A graded dimension pairing on `K₀(R(ν))` has the value `q ^ (a + b) gdim R(ν)` on
the classes of `R(ν){a}` and `R(ν){b}`: the coefficient of `q ^ N` is the dimension of the
component of `R(ν)` of degree `N - a - b`. -/
theorem IsPairing.coeff_apply_free {ν : Multiset I}
    {B : K₀ c Q ν →+ K₀ c Q ν →+ LaurentSeries ℤ} (hB : K0.IsPairing c Q ν B) (a b N : ℤ) :
    (B (ofMatrix (fun _ : Unit => a) (Matrix.of fun _ _ : Unit => 1)
        (single_mul_single (mul_one 1)) (IsHomog.single (one_mem_grading c Q ν) a))
      (ofMatrix (fun _ : Unit => b) (Matrix.of fun _ _ : Unit => 1)
        (single_mul_single (mul_one 1)) (IsHomog.single (one_mem_grading c Q ν) b))).coeff N =
      Module.finrank k (grading c Q ν (N - a - b)) :=
  (hB Unit Unit _ _ _ _ _ _ _ _ N).2.trans
    (congrArg Nat.cast (finrank_pairSpace_free c Q a b N))

/-- Property. When `K₀(R(ν))` has a graded dimension pairing, the homogeneous components of
`R(ν)` are finite-dimensional. -/
theorem IsPairing.finite_grading {ν : Multiset I}
    {B : K₀ c Q ν →+ K₀ c Q ν →+ LaurentSeries ℤ} (hB : K0.IsPairing c Q ν B) (m : ℤ) :
    Module.Finite k (grading c Q ν m) := by
  have h₁ : (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ν)) * (Matrix.of fun _ _ : Unit => 1) =
      Matrix.of fun _ _ : Unit => 1 := Matrix.ext fun _ _ => by simp [Matrix.mul_apply]
  have h₂ : IsHomog (grading c Q ν) (fun _ : Unit => 0) (fun _ : Unit => 0)
      (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ν)) :=
    fun _ _ => by simpa using SetLike.GradedOne.one_mem
  have := (hB Unit Unit _ _ h₁ h₂ _ _ h₁ h₂ m).1
  have h3 := Module.Finite.equiv (nonempty_pairSpace_free_equiv c Q (ν := ν) 0 0 m).some
  rwa [sub_zero, sub_zero] at h3

/-- Non-example. For a vertex `i` with `i · i = 0`, where `R(i) = k[x]` with `x` of degree `0`,
there is no graded dimension pairing on `K₀(R(i))`: the component of degree `0` of `R(i)` is
not finite-dimensional. -/
theorem not_exists_isPairing_singleton (i : I) (hi : c i i = 0) :
    ¬ ∃ B, K0.IsPairing c Q ({i} : Multiset I) B := fun ⟨_, hB⟩ =>
  not_finite_grading_singleton c Q i hi (IsPairing.finite_grading c Q hB 0)

/-- Value. `([P_i], [P_j]) = gdim (1_i R(ν) 1_j)` for sequences `i`, `j` and `P_i = R(ν) 1_i`:
the coefficient of `q ^ N` is the dimension of the image of the component of `R(ν)` of degree
`N` under `a ↦ 1_i a 1_j`. -/
theorem IsPairing.coeff_apply_idem {ν : Multiset I}
    {B : K₀ c Q ν →+ K₀ c Q ν →+ LaurentSeries ℤ} (hB : K0.IsPairing c Q ν B) (i j : Seq ν)
    (N : ℤ) :
    (B (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q i)
        (single_mul_single (KLRAlgebra.idem_mul_idem Q i))
        (IsHomog.single (idem_mem_grading c Q ν i) 0))
      (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q j)
        (single_mul_single (KLRAlgebra.idem_mul_idem Q j))
        (IsHomog.single (idem_mem_grading c Q ν j) 0))).coeff N =
      Module.finrank k ((grading c Q ν N).map
        ((LinearMap.mulLeft k (idem Q i)).comp (LinearMap.mulRight k (idem Q j)))) :=
  (hB Unit Unit _ _ _ _ _ _ _ _ N).2.trans
    (congrArg Nat.cast (finrank_pairSpace_idem c Q i j N))

variable [DecidableEq I]

/-- Property. There is at most one pairing `( , )` on `K₀(R)`. -/
theorem isGdimPairing_unique {B B' : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (h : K0.IsGdimPairing c Q B) (h' : K0.IsGdimPairing c Q B') : B = B' := by
  refine DirectSum.addHom_ext fun ν x => DirectSum.addHom_ext fun ν' y => ?_
  by_cases hν : ν = ν'
  · subst hν
    exact DFunLike.congr_fun
      (DFunLike.congr_fun (isPairing_unique c Q (h.2.2 ν) (h'.2.2 ν)) x) y
  · exact (h.2.1 ν ν' x y hν).trans (h'.2.1 ν ν' x y hν).symm

/-- Property. There is a pairing `( , )` on `K₀(R)` as soon as every summand `K₀(R(ν))` has a
graded dimension pairing. -/
theorem exists_isGdimPairing (h : ∀ ν : Multiset I, ∃ B, K0.IsPairing c Q ν B) :
    ∃ B, K0.IsGdimPairing c Q B := by
  choose Bs hBs using h
  let B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ :=
    DirectSum.toAddMonoid fun ν => (AddMonoidHom.compHom'
      (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν).toAddMonoidHom).comp (Bs ν)
  have hB : ∀ (ν : Multiset I) (x : K₀ c Q ν) (z : ⨁ ν, K₀ c Q ν),
      B (DirectSum.of (K₀ c Q) ν x) z =
        Bs ν x (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν z) := fun ν x z => by
    have h4 : B (DirectSum.of (K₀ c Q) ν x) = ((AddMonoidHom.compHom'
        (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν).toAddMonoidHom).comp (Bs ν)) x :=
      DirectSum.toAddMonoid_of _ ν x
    rw [h4]
    rfl
  have hl : B.comp (DistribSMul.toAddMonoidHom (⨁ ν, K₀ c Q ν) (T 1 : ℤ[T;T⁻¹])) =
      (AddMonoidHom.compHom (AddMonoidHom.mulLeft (HahnSeries.single 1 (1 : ℤ)))).comp B := by
    refine DirectSum.addHom_ext fun ν x => AddMonoidHom.ext fun z => ?_
    change B ((T 1 : ℤ[T;T⁻¹]) • DirectSum.of (K₀ c Q) ν x) z =
      HahnSeries.single 1 (1 : ℤ) * B (DirectSum.of (K₀ c Q) ν x) z
    rw [← DirectSum.of_smul, hB, hB, K0.IsPairing.map_T_smul_left c Q (hBs ν)]
  have hr : (AddMonoidHom.compHom' (DistribSMul.toAddMonoidHom (⨁ ν, K₀ c Q ν)
      (T 1 : ℤ[T;T⁻¹]))).comp B =
      (AddMonoidHom.compHom (AddMonoidHom.mulLeft (HahnSeries.single 1 (1 : ℤ)))).comp B := by
    refine DirectSum.addHom_ext fun ν x => AddMonoidHom.ext fun z => ?_
    change B (DirectSum.of (K₀ c Q) ν x) ((T 1 : ℤ[T;T⁻¹]) • z) =
      HahnSeries.single 1 (1 : ℤ) * B (DirectSum.of (K₀ c Q) ν x) z
    rw [hB, hB, map_smul, K0.IsPairing.map_T_smul_right c Q (hBs ν)]
  refine ⟨B, fun x y => ⟨DFunLike.congr_fun (DFunLike.congr_fun hl x) y,
    DFunLike.congr_fun (DFunLike.congr_fun hr x) y⟩, fun ν ν' x y hν => ?_,
    fun ν ι ι' _ _ d p hp hd d' p' hp' hd' N => ?_⟩
  · have h2 : DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν
        (DirectSum.of (K₀ c Q) ν' y) = 0 := DirectSum.of_eq_of_ne ν' ν y hν
    rw [hB, h2, map_zero]
  · refine ⟨(hBs ν ι ι' d p hp hd d' p' hp' hd' N).1,
      Eq.trans ?_ (hBs ν ι ι' d p hp hd d' p' hp' hd' N).2⟩
    have h3 : DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν
        (DirectSum.of (K₀ c Q) ν (ofMatrix d' p' hp' hd')) = ofMatrix d' p' hp' hd' :=
      DirectSum.of_eq_same ν _
    exact congrArg (fun s : LaurentSeries ℤ => s.coeff N) ((hB ν _ _).trans (by rw [h3]))

/-- Example. For a graph without vertices, where `K₀(R) = K₀(R(0))`, there is a pairing
`( , )` on `K₀(R)`. -/
theorem exists_isGdimPairing_of_isEmpty [IsEmpty I] : ∃ B, K0.IsGdimPairing c Q B := by
  refine exists_isGdimPairing c Q fun ν => ?_
  obtain rfl : ν = 0 := Subsingleton.elim _ _
  exact K0.exists_isPairing_zero c Q

/-- A graded dimension pairing on `K₀(R(0))` has the value `q ^ (a + b)` on the classes of
`R(0){a}` and `R(0){b}`. -/
theorem IsPairing.apply_T_smul_one {B : K₀ c Q 0 →+ K₀ c Q 0 →+ LaurentSeries ℤ}
    (hB : K0.IsPairing c Q (0 : Multiset I) B) (a b : ℤ) :
    B ((T a : ℤ[T;T⁻¹]) • K0.one c Q) ((T b : ℤ[T;T⁻¹]) • K0.one c Q) =
      HahnSeries.single (a + b) 1 := by
  have hone : (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q (0 : Multiset I))) *
      (Matrix.of fun _ _ : Unit => 1) = Matrix.of fun _ _ : Unit => 1 :=
    Matrix.ext fun _ _ => by simp [Matrix.mul_apply]
  have hh : ∀ a : ℤ, IsHomog (grading c Q 0) (fun _ : Unit => 0 + a) (fun _ : Unit => 0 + a)
      (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q (0 : Multiset I))) :=
    fun a _ _ => by simpa using SetLike.GradedOne.one_mem
  have h1 : ∀ a : ℤ, (T a : ℤ[T;T⁻¹]) • K0.one c Q = ofMatrix (fun _ : Unit => 0 + a)
      (Matrix.of fun _ _ : Unit => 1) hone (hh a) := fun a =>
    T_smul_ofIdem a ⟨fun _ : Unit => 0, Matrix.of fun _ _ => 1, hone,
      fun _ _ => by simpa using SetLike.GradedOne.one_mem⟩
  rw [h1 a, h1 b]
  refine HahnSeries.ext ?_
  funext N
  refine (hB Unit Unit _ _ hone (hh a) _ _ hone (hh b) N).2.trans ?_
  rw [finrank_pairSpace_zero, HahnSeries.coeff_single]
  have h2 : N = 0 + a + (0 + b) ↔ N = a + b := by rw [zero_add, zero_add]
  by_cases h3 : N = a + b
  · rw [if_pos (h2.2 h3), if_pos h3, Nat.cast_one]
  · rw [if_neg fun h => h3 (h2.1 h), if_neg h3, Nat.cast_zero]

/-- Example. There is a graded dimension pairing on `K₀(R(0))`, and its value on `[R(0)]` and
`[R(0)]` is `1`. -/
theorem exists_isPairing_zero :
    ∃ B, K0.IsPairing c Q (0 : Multiset I) B ∧ B (K0.one c Q) (K0.one c Q) = 1 := by
  obtain ⟨B, hB⟩ := K0.exists_isPairing_zero c Q (I := I)
  refine ⟨B, hB, ?_⟩
  have h := IsPairing.apply_T_smul_one c Q hB 0 0
  rw [T_zero, one_smul, add_zero] at h
  exact h

/-- Value. `([R(0){a}], [R(0){b}]) = q ^ (a + b)`. -/
theorem IsGdimPairing.apply_T_T {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (a b : ℤ) :
    B (algebraMap ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν) (T a))
      (algebraMap ℤ[T;T⁻¹] (⨁ ν, K₀ c Q ν) (T b)) = HahnSeries.single (a + b) 1 := by
  rw [algebraMap_eq, algebraMap_eq]
  exact IsPairing.apply_T_smul_one c Q (hB.2.2 0) a b

/-- Value. `([R(0)], [R(0)]) = 1`. -/
theorem IsGdimPairing.apply_one_one
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) : B 1 1 = 1 := by
  have h := IsGdimPairing.apply_T_T c Q hB 0 0
  rw [T_zero, map_one, add_zero] at h
  exact h

/-- Property. The pairing `( , )` is linear over `ℤ[q, q⁻¹]` in the first variable:
`(q ^ a x, y) = q ^ a (x, y)` for every integer `a`. -/
theorem IsGdimPairing.map_T_smul_left
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (a : ℤ) (x y : ⨁ ν, K₀ c Q ν) :
    B ((T a : ℤ[T;T⁻¹]) • x) y = HahnSeries.single a (1 : ℤ) * B x y := by
  have hq : HahnSeries.single (-1 : ℤ) (1 : ℤ) * HahnSeries.single (1 : ℤ) (1 : ℤ) = 1 := by
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
    rfl
  induction a using Int.induction_on generalizing x with
  | zero => rw [T_zero, one_smul, HahnSeries.single_zero_one, one_mul]
  | succ n ih =>
    rw [add_comm, T_add, mul_smul, (hB.1 _ y).1, ih, ← mul_assoc, HahnSeries.single_mul_single,
      mul_one]
  | pred n ih =>
    have h1 := (hB.1 ((T (-(n : ℤ) - 1) : ℤ[T;T⁻¹]) • x) y).1
    rw [← mul_smul, ← T_add, add_sub_cancel, ih] at h1
    rw [← one_mul (B ((T (-(n : ℤ) - 1) : ℤ[T;T⁻¹]) • x) y), ← hq, mul_assoc, ← h1, ← mul_assoc,
      HahnSeries.single_mul_single, mul_one, neg_add_eq_sub]

/-- Property. The pairing `( , )` is linear over `ℤ[q, q⁻¹]` in the second variable:
`(x, q ^ a y) = q ^ a (x, y)` for every integer `a`. -/
theorem IsGdimPairing.map_T_smul_right
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (a : ℤ) (x y : ⨁ ν, K₀ c Q ν) :
    B x ((T a : ℤ[T;T⁻¹]) • y) = HahnSeries.single a (1 : ℤ) * B x y := by
  have hq : HahnSeries.single (-1 : ℤ) (1 : ℤ) * HahnSeries.single (1 : ℤ) (1 : ℤ) = 1 := by
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
    rfl
  induction a using Int.induction_on generalizing y with
  | zero => rw [T_zero, one_smul, HahnSeries.single_zero_one, one_mul]
  | succ n ih =>
    rw [add_comm, T_add, mul_smul, (hB.1 x _).2, ih, ← mul_assoc, HahnSeries.single_mul_single,
      mul_one]
  | pred n ih =>
    have h1 := (hB.1 x ((T (-(n : ℤ) - 1) : ℤ[T;T⁻¹]) • y)).2
    rw [← mul_smul, ← T_add, add_sub_cancel, ih] at h1
    rw [← one_mul (B x ((T (-(n : ℤ) - 1) : ℤ[T;T⁻¹]) • y)), ← hq, mul_assoc, ← h1, ← mul_assoc,
      HahnSeries.single_mul_single, mul_one, neg_add_eq_sub]

/-- Non-example. The zero map is not the pairing `( , )`. -/
theorem not_isGdimPairing_zero : ¬ K0.IsGdimPairing c Q
    (0 : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ) := fun h => by
  have h1 := IsGdimPairing.apply_one_one c Q h
  rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply] at h1
  exact zero_ne_one h1

/-- Non-example. There is no pairing `( , )` on `K₀(R)` when some vertex `i` has `i · i = 0`:
the component of degree `0` of `R(i) = k[x]`, with `x` of degree `0`, is not
finite-dimensional. -/
theorem not_exists_isGdimPairing_of_eq_zero (i : I) (hi : c i i = 0) :
    ¬ ∃ B, K0.IsGdimPairing c Q B := fun ⟨_, hB⟩ =>
  not_exists_isPairing_singleton c Q i hi ⟨_, hB.2.2 {i}⟩

/-- Example. For a graph without vertices the pairing `( , )` has the value `(1, 1) = 1`. -/
theorem exists_isGdimPairing_apply_one_one [IsEmpty I] :
    ∃ B, K0.IsGdimPairing c Q B ∧ B 1 1 = 1 := by
  obtain ⟨B, hB⟩ := exists_isGdimPairing_of_isEmpty c Q
  exact ⟨B, hB, IsGdimPairing.apply_one_one c Q hB⟩

/-- Value. `([P_i], [P_j]) = gdim (1_i R(ν) 1_j)` for the pairing `( , )` on `K₀(R)`, sequences
`i`, `j` of content `ν` and `P_i = R(ν) 1_i`: the coefficient of `q ^ N` is the dimension of the
image of the component of `R(ν)` of degree `N` under `a ↦ 1_i a 1_j`. -/
theorem IsGdimPairing.coeff_apply_idem
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) {ν : Multiset I} (i j : Seq ν) (N : ℤ) :
    (B (DirectSum.of (K₀ c Q) ν (ofMatrix (fun _ : Unit => 0)
          (Matrix.of fun _ _ : Unit => idem Q i)
          (single_mul_single (KLRAlgebra.idem_mul_idem Q i))
          (IsHomog.single (idem_mem_grading c Q ν i) 0)))
        (DirectSum.of (K₀ c Q) ν (ofMatrix (fun _ : Unit => 0)
          (Matrix.of fun _ _ : Unit => idem Q j)
          (single_mul_single (KLRAlgebra.idem_mul_idem Q j))
          (IsHomog.single (idem_mem_grading c Q ν j) 0)))).coeff N =
      Module.finrank k ((grading c Q ν N).map
        ((LinearMap.mulLeft k (idem Q i)).comp (LinearMap.mulRight k (idem Q j)))) :=
  IsPairing.coeff_apply_idem c Q (hB.2.2 ν) i j N

variable [hc : Fact (∀ i j, c i j = c j i)]

/-- Value. `([P_i], [P_i]) = 1 / (1 - q ^ 2)` for a vertex `i`: the coefficient of `q ^ N` is
`1` when `N ≥ 0` is even and `0` otherwise, the graded dimension of `R(i) = k[x]` with `x` of
degree `2`. -/
theorem IsGdimPairing.coeff_apply_divClass_single [hd : Fact (∀ i, c i i = 2)]
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (i : I) (N : ℤ) :
    (B (K0.divClass c Q [(i, 1)]) (K0.divClass c Q [(i, 1)])).coeff N =
      if 2 ∣ N ∧ 0 ≤ N then 1 else 0 := by
  have hi : 0 < c i i := by rw [hd.out i]; exact two_pos
  rw [divClass_single c Q i]
  refine (IsPairing.coeff_apply_free c Q (hB.2.2 (divContent [(i, 1)])) 0 0 N).trans ?_
  rw [sub_zero, sub_zero, finrank_grading_of_eq_singleton c Q i (divContent_single i) hi,
    hd.out i]
  split_ifs <;> simp

/-- Value. `([P_i], [P_j]) = 0` for vertices `i ≠ j`. -/
theorem IsGdimPairing.apply_divClass_single_of_ne [Fact (∀ i, c i i = 2)]
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) {i j : I} (hij : i ≠ j) :
    B (K0.divClass c Q [(i, 1)]) (K0.divClass c Q [(j, 1)]) = 0 :=
  hB.2.1 _ _ _ _ (by
    rw [divContent_single, divContent_single]
    exact fun h => hij (Multiset.singleton_inj.1 h))

omit hc in
/-- Example. For a graph `G` and a field `k`, the case of Khovanov and Lauda: a pairing `( , )`
on the Grothendieck ring of the algebras `R(ν)` of the graph has
`([P_i], [P_i]) = 1 / (1 - q ^ 2)` for every vertex `i`, and `([P_i], [P_j]) = 0` for vertices
`i ≠ j`. -/
theorem IsGdimPairing.apply_divClass_single_graph (G : SimpleGraph I)
    {B : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing (graphForm G) (graphDatum G) B) (i j : I) :
    (∀ N : ℤ, (B (K0.divClass (graphForm G) (graphDatum G) [(i, 1)])
        (K0.divClass (graphForm G) (graphDatum G) [(i, 1)])).coeff N =
        if 2 ∣ N ∧ 0 ≤ N then 1 else 0) ∧
      (i ≠ j → B (K0.divClass (graphForm G) (graphDatum G) [(i, 1)])
        (K0.divClass (graphForm G) (graphDatum G) [(j, 1)]) = 0) :=
  ⟨IsGdimPairing.coeff_apply_divClass_single (graphForm G) (graphDatum G) hB i,
    IsGdimPairing.apply_divClass_single_of_ne (graphForm G) (graphDatum G) hB⟩

omit [DecidableEq I] in
/-- Property. A graded dimension pairing on `K₀(R(ν))` is symmetric: `P^ψ ⊗ P'` and
`P'^ψ ⊗ P` have the same graded dimension. -/
theorem IsPairing.symm {ν : Multiset I} {B : K₀ c Q ν →+ K₀ c Q ν →+ LaurentSeries ℤ}
    (hB : K0.IsPairing c Q ν B) (x y : K₀ c Q ν) : B x y = B y x := by
  have key : B = B.flip := by
    refine hom_ext_ofMatrix fun n d p hp hd => hom_ext_ofMatrix fun n' d' p' hp' hd' => ?_
    refine HahnSeries.ext ?_
    funext N
    exact (hB (Fin n) (Fin n') d p hp hd d' p' hp' hd' N).2.trans
      ((congrArg Nat.cast (finrank_pairSpace_symm c Q
        (fun _ _ h => psi_mem_grading Q c hc.out h) d p d' p' N)).trans
        (hB (Fin n') (Fin n) d' p' hp' hd' d p hp hd N).2.symm)
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

/-- Property. The pairing `( , )` on `K₀(R)` is symmetric. -/
theorem IsGdimPairing.symm {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (x y : ⨁ ν, K₀ c Q ν) : B x y = B y x := by
  have key : B = B.flip := by
    refine DirectSum.addHom_ext fun ν x => DirectSum.addHom_ext fun ν' y => ?_
    by_cases hν : ν = ν'
    · subst hν
      exact IsPairing.symm c Q (hB.2.2 ν) x y
    · exact (hB.2.1 ν ν' x y hν).trans (hB.2.1 ν' ν y x (Ne.symm hν)).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

/-- Example. For a symmetric form with `i · i > 0` for every vertex `i` there is a pairing
`( , )` on `K₀(R)`: every ring `R(ν)` is spanned by the products of finitely many products of
crossings with the monomials in the dots, so that its homogeneous components are
finite-dimensional and vanish in low degrees. -/
theorem exists_isGdimPairing_of_pos (hpos : ∀ i, 0 < c i i) : ∃ B, K0.IsGdimPairing c Q B :=
  exists_isGdimPairing c Q fun ν => K0.exists_isPairing_of_pos c Q ν hc.out fun i _ => hpos i

omit hc in
/-- Example. For every graph `G` and every field `k`, the case of Khovanov and Lauda, there is
a pairing `( , )` on the Grothendieck ring of the algebras `R(ν)` of the graph. It has
`(1, 1) = 1`, `([P_i], [P_i]) = 1 / (1 - q ^ 2)` for every vertex `i`, and
`([P_i], [P_j]) = 0` for vertices `i ≠ j`. -/
theorem exists_isGdimPairing_graph (G : SimpleGraph I) :
    ∃ B, K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B ∧ B 1 1 = 1 ∧
      ∀ i j : I,
        (∀ N : ℤ, (B (K0.divClass (graphForm G) (graphDatum G) [(i, 1)])
          (K0.divClass (graphForm G) (graphDatum G) [(i, 1)])).coeff N =
          if 2 ∣ N ∧ 0 ≤ N then 1 else 0) ∧
        (i ≠ j → B (K0.divClass (graphForm G) (graphDatum G) [(i, 1)])
          (K0.divClass (graphForm G) (graphDatum G) [(j, 1)]) = 0) := by
  obtain ⟨B, hB⟩ := exists_isGdimPairing_of_pos (graphForm G) (graphDatum (k := k) G)
    fun i => by rw [(instFactGraphFormDiag G).out i]; exact two_pos
  exact ⟨B, hB, IsGdimPairing.apply_one_one _ _ hB,
    fun i j => IsGdimPairing.apply_divClass_single_graph G hB i j⟩

/-- Value. For every graph `G`, field `k` and vertex `i` there is a pairing `( , )` with
`([P_{i^(2)}], [P_{i^(2)}]) = 1 / ((1 - q ^ 2) (1 - q ^ 4))`, the graded dimension of the
symmetric polynomials in two variables of degree `2`. The module `P_{i^(2)}` is cut out by
`ψ(e_{i,2})`, an idempotent that `ψ` does not fix. -/
theorem exists_isGdimPairing_divClass_two_graph (G : SimpleGraph I) (i : I) :
    ∃ B, K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B ∧
      (1 - HahnSeries.single 2 (1 : ℤ)) * (1 - HahnSeries.single 4 1) *
        B (K0.divClass (graphForm G) (graphDatum G) [(i, 2)])
          (K0.divClass (graphForm G) (graphDatum G) [(i, 2)]) = 1 := by
  obtain ⟨B, hB⟩ := K0.exists_isGdimPairing_graph G k
  exact ⟨B, hB, hB.apply_divClass_two_graph G i⟩

end Pairing

section ComulPairing

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]

/-- Property. The pairing `( , )` is balanced over `ℤ[q, q⁻¹]`: for classes `u`, `v` there is
an additive map on `K₀(R) ⊗ K₀(R)` with `x ⊗ y ↦ (u, x) (v, y)`. -/
theorem IsGdimPairing.exists_tensor_apply
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (u v : ⨁ ν, K₀ c Q ν) :
    ∃ φ : (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ,
      ∀ x y, φ (x ⊗ₜ[ℤ[T;T⁻¹]] y) = B u x * B v y := by
  refine ⟨TensorProduct.liftAddHom ((AddMonoidHom.mul.comp (B u)).compl₂ (B v)) ?_,
    fun x y => rfl⟩
  intro r x y
  change B u (r • x) * B v y = B u x * B v (r • y)
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, add_smul, map_add, map_add, add_mul, mul_add, hp, hq]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, smul_assoc, smul_assoc, map_zsmul, map_zsmul,
      IsGdimPairing.map_T_smul_right c Q hB, IsGdimPairing.map_T_smul_right c Q hB,
      smul_mul_assoc, mul_smul_comm, mul_assoc, mul_left_comm]

/-- Non-example. A comultiplication `[Res]` is not cocommutative: for two vertices `i`, `j` of
a graph joined by an edge, exchanging the two tensor factors of `[Res] ([P_i] [P_j])` gives a
different element, because `[P_i] ⊗ [P_j]` has the coefficient `1` and `[P_j] ⊗ [P_i]` the
coefficient `q`. So the map with the two tensor factors exchanged is not `[Res]`. -/
theorem IsComul.comm_map_divClass_single_mul_single_ne_graph (G : SimpleGraph I)
    {Δ : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →ₗ[ℤ[T;T⁻¹]]
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) ⊗[ℤ[T;T⁻¹]]
        (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)}
    (h : K0.IsComul (graphForm G) (graphDatum G) Δ) {i j : I} (hadj : G.Adj i j) :
    TensorProduct.comm ℤ[T;T⁻¹] (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)
        (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)
        (Δ (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
          K0.divClass (graphForm G) (graphDatum G) [(j, 1)])) ≠
      Δ (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(j, 1)]) := by
  obtain ⟨B, hB, -, hval⟩ := exists_isGdimPairing_graph (k := k) G
  obtain ⟨φ, hφ⟩ := IsGdimPairing.exists_tensor_apply (graphForm G) (graphDatum G) hB
    (K0.divClass (graphForm G) (graphDatum G) [(i, 1)])
    (K0.divClass (graphForm G) (graphDatum G) [(j, 1)])
  have hi1 : B (K0.divClass (graphForm G) (graphDatum G) [(i, 1)]) 1 = 0 :=
    hB.2.1 (divContent [(i, 1)]) 0 _ (K0.one (graphForm G) (graphDatum G)) (by
      rw [divContent_single]
      exact Multiset.singleton_ne_zero i)
  have hj1 : B (K0.divClass (graphForm G) (graphDatum G) [(j, 1)]) 1 = 0 :=
    hB.2.1 (divContent [(j, 1)]) 0 _ (K0.one (graphForm G) (graphDatum G)) (by
      rw [divContent_single]
      exact Multiset.singleton_ne_zero j)
  have hij : B (K0.divClass (graphForm G) (graphDatum G) [(i, 1)])
      (K0.divClass (graphForm G) (graphDatum G) [(j, 1)]) = 0 := (hval i j).2 hadj.ne
  have hji : B (K0.divClass (graphForm G) (graphDatum G) [(j, 1)])
      (K0.divClass (graphForm G) (graphDatum G) [(i, 1)]) = 0 := (hval j i).2 hadj.ne.symm
  intro heq
  rw [IsComul.map_divClass_single_mul_single_graph G h hadj] at heq
  have h2 := congrArg φ heq
  simp only [map_add, TensorProduct.comm_tmul, TensorProduct.smul_tmul', hφ, hi1, hj1,
    hij, hji, mul_zero, zero_mul, add_zero, zero_add,
    IsGdimPairing.map_T_smul_right _ _ hB] at h2
  have hbi : B (K0.divClass (graphForm G) (graphDatum G) [(i, 1)])
      (K0.divClass (graphForm G) (graphDatum G) [(i, 1)]) ≠ 0 := fun h0 => by
    have h3 := (hval i i).1 0
    rw [h0, HahnSeries.coeff_zero, if_pos ⟨dvd_zero 2, le_refl 0⟩] at h3
    exact zero_ne_one h3
  have hbj : B (K0.divClass (graphForm G) (graphDatum G) [(j, 1)])
      (K0.divClass (graphForm G) (graphDatum G) [(j, 1)]) ≠ 0 := fun h0 => by
    have h3 := (hval j j).1 0
    rw [h0, HahnSeries.coeff_zero, if_pos ⟨dvd_zero 2, le_refl 0⟩] at h3
    exact zero_ne_one h3
  have h4 : (HahnSeries.single (1 : ℤ) (1 : ℤ) : LaurentSeries ℤ) = 1 :=
    mul_right_cancel₀ hbj ((mul_left_cancel₀ hbi h2).trans (one_mul _).symm)
  have h5 := congrArg (fun x : LaurentSeries ℤ => x.coeff 1) h4
  rw [HahnSeries.coeff_single_same, HahnSeries.coeff_one, if_neg _root_.one_ne_zero] at h5
  exact _root_.one_ne_zero h5

end ComulPairing

section ComulGraph

variable {I : Type u} {k : Type v} [Field k] [DecidableEq I] (G : SimpleGraph I)

/-- Example. For every graph and every field there is a comultiplication `[Res]` on the
Grothendieck ring of the algebras `R(ν)` of the graph, with no hypothesis on restriction left:
by Proposition 2.19 of Khovanov and Lauda, proved for every graph, restriction induces a map on
every summand. -/
theorem exists_isComul_graph : ∃ Δ, K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ :=
  exists_isComul _ _ fun ν' ν'' => K0.exists_isRestriction_graph G k ν' ν''

/-- Value. The formula of Khovanov and Lauda for `[Res]` on the class of a word
`i = i₁ ⋯ i_m` of vertices of a graph, the one of Lusztig's map `r` on the monomial
`θ_{i₁} ⋯ θ_{i_m}`: there is a comultiplication `[Res]`, and
`[Res] [P_i] = ∑_s q ^ (-e_s) [P_{i|s}] ⊗ [P_{i|sᶜ}]` for every word, the sum over the subsets
`s` of the positions, given by their indicator functions, where `i|s` and `i|sᶜ` are the
subwords at the positions in `s` and outside `s`, and `e_s` is the sum of the `i_a · i_b` over
the positions `a < b` with `a` outside `s` and `b` in `s`: the strands that the shuffle
crosses. -/
theorem exists_isComul_graph_map_divClass_ofFn :
    ∃ Δ, K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ ∧ ∀ (m : ℕ) (i : Fin m → I),
      Δ (K0.divClass (graphForm G) (graphDatum G) ((List.ofFn i).map fun l => (l, 1))) =
        ∑ s : Fin m → Bool,
          (T (-∑ a : Fin m, ∑ b : Fin m,
            if a < b ∧ s a = false ∧ s b = true then graphForm G (i a) (i b) else 0) :
              ℤ[T;T⁻¹]) •
            (K0.divClass (graphForm G) (graphDatum G)
                ((((List.finRange m).filter fun a => s a).map i).map fun l => (l, 1))
              ⊗ₜ[ℤ[T;T⁻¹]]
              K0.divClass (graphForm G) (graphDatum G)
                ((((List.finRange m).filter fun a => !s a).map i).map fun l => (l, 1))) := by
  obtain ⟨Δ, h⟩ := exists_isComul_graph (k := k) G
  refine ⟨Δ, h, fun m i => ?_⟩
  have e1 : ∀ s : Fin m → Bool, (fun a : Fin m => s a == true) = fun a => s a := fun s =>
    funext fun a => by cases s a <;> rfl
  have e2 : ∀ s : Fin m → Bool, (fun a : Fin m => s a == false) = fun a => !s a := fun s =>
    funext fun a => by cases s a <;> rfl
  refine (K0.IsComul.map_divClass_simpleWord G k h i).trans
    (Finset.sum_congr rfl fun s _ => ?_)
  rw [splitPairing_graphCartanDatum]
  unfold QuantumGroup.LusztigFree.subword simpleWord
  rw [e1, e2]

/-- Value. For every graph there is a comultiplication `[Res]`, and on the word `i i i` of a
vertex taken three times it has `[Res] [P_{iii}] = [P_{iii}] ⊗ 1 +
(1 + q⁻² + q⁻⁴) ([P_{ii}] ⊗ [P_i] + [P_i] ⊗ [P_{ii}]) + 1 ⊗ [P_{iii}]`, as Lusztig's
`r (θ_i³)`: the three subsets with two positions have `0`, `1` and `2` crossings of strands, each
of degree `-2`, and so have the three subsets with one position. -/
theorem exists_isComul_graph_map_divClass_triple_self (i : I) :
    ∃ Δ, K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ ∧
      Δ (K0.divClass (graphForm G) (graphDatum G) [(i, 1), (i, 1), (i, 1)]) =
        K0.divClass (graphForm G) (graphDatum G) [(i, 1), (i, 1), (i, 1)] ⊗ₜ[ℤ[T;T⁻¹]] 1 +
          (1 + T (-2) + T (-4) : ℤ[T;T⁻¹]) •
            (K0.divClass (graphForm G) (graphDatum G) [(i, 1), (i, 1)] ⊗ₜ[ℤ[T;T⁻¹]]
                K0.divClass (graphForm G) (graphDatum G) [(i, 1)] +
              K0.divClass (graphForm G) (graphDatum G) [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]]
                K0.divClass (graphForm G) (graphDatum G) [(i, 1), (i, 1)]) +
          1 ⊗ₜ[ℤ[T;T⁻¹]]
            K0.divClass (graphForm G) (graphDatum G) [(i, 1), (i, 1), (i, 1)] := by
  obtain ⟨Δ, h, hword⟩ := exists_isComul_graph_map_divClass_ofFn (k := k) G
  refine ⟨Δ, h, ?_⟩
  have h1 := hword 3 ![i, i, i]
  have hc : graphForm G i i = 2 := (instFactGraphFormDiag G).out i
  rw [← (Fin.consEquiv fun _ : Fin 3 => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← (finTwoArrowEquiv Bool).symm.sum_comp,
    ← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool] at h1
  simp only [Nat.succ_eq_add_one, zero_add, Nat.reduceAdd, List.ofFn_succ, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
    List.ofFn_zero, List.map_cons, List.map_nil, finTwoArrowEquiv_symm_apply,
    Fin.consEquiv_apply, Matrix.Fin.cons_vecCons, Fin.sum_univ_three, not_lt_zero, and_true,
    false_and, ↓reduceIte, Fin.lt_one_iff, Matrix.cons_val_one, Matrix.cons_val,
    Bool.true_eq_false, and_false, Fin.reduceLT, add_zero, _root_.one_ne_zero, and_self,
    Fin.reduceEq, lt_self_iff_false, neg_zero, T_zero, List.finRange_succ, List.finRange_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, List.filter_cons, List.filter_nil, Bool.not_true,
    Bool.false_eq_true, divClass_nil, one_smul, Bool.not_false, hc, Int.reduceNeg,
    Finset.sum_const_zero, Int.reduceAdd] at h1
  rw [h1, smul_add, add_smul, add_smul, add_smul, add_smul, one_smul, one_smul]
  abel

/-- Value. For every graph there is a comultiplication `[Res]`, and on a word `i j` of two
vertices, equal or not, it has `[Res] [P_{ij}] = [P_{ij}] ⊗ 1 + [P_i] ⊗ [P_j] +
q ^ (-(i · j)) [P_j] ⊗ [P_i] + 1 ⊗ [P_{ij}]`: of the four subsets of the two positions only the
one with the second position alone makes the two strands cross. -/
theorem exists_isComul_graph_map_divClass_pair (i j : I) :
    ∃ Δ, K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ ∧
      Δ (K0.divClass (graphForm G) (graphDatum G) [(i, 1), (j, 1)]) =
        K0.divClass (graphForm G) (graphDatum G) [(i, 1), (j, 1)] ⊗ₜ[ℤ[T;T⁻¹]] 1 +
          K0.divClass (graphForm G) (graphDatum G) [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]]
            K0.divClass (graphForm G) (graphDatum G) [(j, 1)] +
          (T (-graphForm G i j) : ℤ[T;T⁻¹]) •
            (K0.divClass (graphForm G) (graphDatum G) [(j, 1)] ⊗ₜ[ℤ[T;T⁻¹]]
              K0.divClass (graphForm G) (graphDatum G) [(i, 1)]) +
          1 ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass (graphForm G) (graphDatum G) [(i, 1), (j, 1)] := by
  obtain ⟨Δ, h, hword⟩ := exists_isComul_graph_map_divClass_ofFn (k := k) G
  refine ⟨Δ, h, ?_⟩
  have h1 := hword 2 ![i, j]
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool] at h1
  simp only [zero_add, Nat.reduceAdd, List.ofFn_succ, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
    List.ofFn_zero, List.map_cons, List.map_nil, finTwoArrowEquiv_symm_apply, Fin.sum_univ_two,
    not_lt_zero, and_true, false_and, ↓reduceIte, Fin.lt_one_iff, Matrix.cons_val_one,
    Bool.true_eq_false, and_false, _root_.one_ne_zero, and_self, add_zero, neg_zero, T_zero,
    List.finRange_succ, List.finRange_zero, Fin.succ_zero_eq_one, List.filter_cons,
    List.filter_nil, Bool.not_true, Bool.false_eq_true, divClass_nil, one_smul,
    Finset.sum_const_zero, Bool.not_false] at h1
  rw [h1, ← add_assoc]

/-- Property. Proposition 2.19 of Khovanov and Lauda for every graph, with no hypothesis left:
there is a comultiplication `[Res]`, and for every finitely generated graded projective module
`X` over `R(ν' + ν'')` there are finitely generated graded projective modules `M a` over
`R(ν')` and `N a` over `R(ν'')`, finitely many, such that the restriction of `X` to
`R(ν') ⊗ R(ν'')` is the direct sum of the outer tensor products `M a ⊠ N a` and the component of
`[Res] [X]` in `K₀(R(ν')) ⊗ K₀(R(ν''))` is `∑ₐ [M a] ⊗ [N a]`. -/
theorem exists_isComul_graph_component_of (ν' ν'' : Multiset I)
    (X : GradedModuleCatB (grading (graphForm G) (graphDatum (k := k) G) (ν' + ν'')))
    (hX : GradedModuleCatB.isFGProjective
      (grading (graphForm G) (graphDatum (k := k) G) (ν' + ν'')) X) :
    ∃ Δ, K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ ∧
      ∃ (n : ℕ) (M : Fin n → GradedModuleCatB (grading (graphForm G) (graphDatum (k := k) G) ν'))
        (N : Fin n → GradedModuleCatB (grading (graphForm G) (graphDatum (k := k) G) ν''))
        (hM : ∀ a, GradedModuleCatB.isFGProjective (grading (graphForm G) (graphDatum G) ν')
          (M a))
        (hN : ∀ a, GradedModuleCatB.isFGProjective (grading (graphForm G) (graphDatum G) ν'')
          (N a)),
        IsRestrictionDecomposition (graphForm G) (graphDatum G) X M N ∧
        TensorProduct.map
            (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ (graphForm G) (graphDatum G)) ν')
            (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ (graphForm G) (graphDatum G)) ν'')
            (Δ (DirectSum.of (K₀ (graphForm G) (graphDatum G)) (ν' + ν'') (of X hX))) =
          ∑ a, (of (M a) (hM a) : K₀ (graphForm G) (graphDatum G) ν') ⊗ₜ[ℤ[T;T⁻¹]]
            (of (N a) (hN a) : K₀ (graphForm G) (graphDatum G) ν'') := by
  obtain ⟨Δ, h⟩ := exists_isComul_graph (k := k) G
  obtain ⟨res, hres, hcomp⟩ := IsComul.component_of _ _ h ν' ν''
  obtain ⟨n, M, N, hM, hN, hdec⟩ := hres.1 X hX
  exact ⟨Δ, h, n, M, N, hM, hN, hdec, (hcomp _).trans (hres.2 X hX n M N hM hN hdec)⟩

open CategoryTheory CategoryTheory.Limits in
/-- Property. `[Res]` is induced by the restriction functor `Res_{ν',ν''}`: if the restriction
of a finitely generated graded projective module `X` over `R(ν' + ν'')` is isomorphic, as a
graded module over `R(ν') ⊗ R(ν'')`, to a direct sum of outer tensor products `M a ⊠ N a` of
finitely generated graded projective modules, then the component of `[Res] [X]` in
`K₀(R(ν')) ⊗ K₀(R(ν''))` is `∑ₐ [M a] ⊗ [N a]`. -/
theorem IsComul.component_of_iso (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
    [Fact (IsHomogeneous c Q)] {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
      (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ)
    {ν' ν'' : Multiset I} {X : GradedModuleCatB (grading c Q (ν' + ν''))}
    (hX : GradedModuleCatB.isFGProjective (grading c Q (ν' + ν'')) X) {n : ℕ}
    {M : Fin n → GradedModuleCatB (grading c Q ν')}
    {N : Fin n → GradedModuleCatB (grading c Q ν'')}
    (hM : ∀ a, GradedModuleCatB.isFGProjective (grading c Q ν') (M a))
    (hN : ∀ a, GradedModuleCatB.isFGProjective (grading c Q ν'') (N a))
    (e : (parabolicRes c Q ν' ν'').obj X ≅ ⨁ fun a => GradedModuleCatB.outer (M a) (N a)) :
    TensorProduct.map (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν')
        (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν'')
        (Δ (DirectSum.of (K₀ c Q) (ν' + ν'') (of X hX))) =
      ∑ a, (of (M a) (hM a) : K₀ c Q ν') ⊗ₜ[ℤ[T;T⁻¹]] (of (N a) (hN a) : K₀ c Q ν'') := by
  obtain ⟨res, hres, hcomp⟩ := IsComul.component_of c Q h ν' ν''
  exact (hcomp _).trans (hres.2 X hX n M N hM hN
    ((isRestrictionDecomposition_iff_nonempty_iso c Q X M N).2 ⟨e⟩))

/-- Property. For every graph and every field there is exactly one comultiplication `[Res]`. -/
theorem existsUnique_isComul_graph :
    ∃! Δ, K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ := by
  obtain ⟨Δ, h⟩ := exists_isComul_graph (k := k) G
  exact ⟨Δ, h, fun Δ' h' => isComul_unique _ _ h' h⟩

/-- Non-example. The comultiplication of a graph with an edge is not cocommutative: for two
vertices `i`, `j` joined by an edge there is a comultiplication `[Res]`, and the element
`[Res] ([P_i] [P_j])` changes when the two tensor factors are exchanged. -/
theorem exists_isComul_graph_comm_ne {i j : I} (hadj : G.Adj i j) :
    ∃ Δ, K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ ∧
      TensorProduct.comm ℤ[T;T⁻¹] (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)
          (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)
          (Δ (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
            K0.divClass (graphForm G) (graphDatum G) [(j, 1)])) ≠
        Δ (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
          K0.divClass (graphForm G) (graphDatum G) [(j, 1)]) := by
  obtain ⟨Δ, h⟩ := exists_isComul_graph (k := k) G
  exact ⟨Δ, h, IsComul.comm_map_divClass_single_mul_single_ne_graph G h hadj⟩

/-- Property. Proposition 3.2 of Khovanov and Lauda for every graph, with no hypothesis left:
there is a comultiplication `[Res]`, and with it and the grading by the summands `K₀(R(ν))` the
ring `K₀(R)` is a twisted bialgebra, for the unit `q` and the bilinear form of the graph on
`ℕ[I]`: `[Res]` is coassociative, respects the grading, has a counit and is multiplicative for
the twisted product `(x₁ ⊗ x₂) (x₁' ⊗ x₂') = q ^ (-(|x₂| · |x₁'|)) x₁ x₁' ⊗ x₂ x₂'`. -/
theorem exists_isComul_graph_isTwistedBialgebra :
    ∃ Δ, K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ ∧
      ∃ _ : GradedAlgebra fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof ℤ[T;T⁻¹]
          (Multiset I) (K₀ (graphForm G) (graphDatum (k := k) G)) (Finsupp.toMultiset ν)),
        IsTwistedBialgebra (isUnit_T 1).unit
          (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
            (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (graphForm G i j)))
          (fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I)
            (K₀ (graphForm G) (graphDatum (k := k) G)) (Finsupp.toMultiset ν))) Δ := by
  obtain ⟨Δ, h⟩ := exists_isComul_graph (k := k) G
  exact ⟨Δ, h, K0.exists_gradedAlgebra_isTwistedBialgebra G k h⟩

end ComulGraph

end KLRAlgebra.GrothendieckRingSanity
