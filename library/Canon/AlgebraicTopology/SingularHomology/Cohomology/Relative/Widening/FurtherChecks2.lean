import Canon.AlgebraicTopology.SingularHomology.Cohomology.Relative

universe u

noncomputable section

namespace TopPair.RelativeCohomologyFurtherChecks2

open CategoryTheory Limits

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R) (P : TopPair.{u})

/-- The four fields of a pair: `P` is the pair `TopPair.of P.map h` on its own map `P.map`,
with `h = P.prop` the proof that `P.map` is an embedding.
See more: none printed on p. 199; plumbing for `TopPair.singularCohomology`.
Catalogue: ht-def-relative-cohomology-group. -/
theorem eq_of_map : P = TopPair.of P.map P.prop :=
  rfl

/-- The hypothesis on the map of a pair: `P.map : P.snd ⟶ P.fst` is a topological embedding
(the field `P.prop`).
See more: none printed on p. 199.
Catalogue: ht-def-relative-cohomology-group. -/
theorem isEmbedding_map : Topology.IsEmbedding P.map :=
  P.prop

/-- The spaces and the map of `TopPair.of f h`, for an embedding `f : A ⟶ X`, are `X`, `A`
and `f`.
See more: none printed on p. 199; plumbing for `TopPair.singularCohomology`.
Catalogue: ht-def-relative-cohomology-group. -/
theorem of_fst_snd_map {A X : TopCat.{u}} (f : A ⟶ X) (h : Topology.IsEmbedding f) :
    (TopPair.of f h).fst = X ∧ (TopPair.of f h).snd = A ∧ (TopPair.of f h).map = f :=
  ⟨rfl, rfl, rfl⟩

/-- For a subspace `A ⊆ X`, the map of `TopPair.ofSubset A` is the inclusion `x ↦ x`.
See more: none printed; library encoding of Hatcher's ⸢pair (X, A)⸣ (§3.1, p. 199).
Catalogue: ht-def-relative-cohomology-group. -/
theorem ofSubset_map_apply {X : TopCat.{u}} (A : Set X) (x : A) :
    (TopPair.ofSubset A).map x = (x : X) :=
  rfl

/-- The body of `TopPair.singularCochainComplex`: `Hom_R(−, M)` applied to the opposite of
`S_*(X, A; R) = coker (S_*(A; R) → S_*(X; R))`.
See more: Friedl, Algebraic Topology I–VI, §73.4, first Definition; Anschütz, Lecture notes on étale
cohomology, Definition 2.14.
Catalogue: ht-def-relative-cohomology-group. -/
theorem singularCochainComplex_eq :
    TopPair.singularCochainComplex R M P =
      (((linearYoneda R (ModuleCat.{u} R)).obj M).mapHomologicalComplex _).obj
        (cokernel ((TopCat.singularChainComplex R).map P.map)).op :=
  rfl

/-- In degree `n` the relative cochains are the module of maps `S_n(X, A; R) ⟶ M`.
See more: Friedl, Algebraic Topology I–VI, §73.4, first Definition; Anschütz, Lecture notes on étale
cohomology, Definition 2.14.
Catalogue: ht-def-relative-cohomology-group. -/
theorem singularCochainComplex_X (n : ℕ) :
    (TopPair.singularCochainComplex R M P).X n =
      ModuleCat.of R ((cokernel ((TopCat.singularChainComplex R).map P.map)).X n ⟶ M) :=
  rfl

/-- The relative coboundary is unsigned: `δφ = ∂ ≫ φ` for `φ : S_n(X, A; R) ⟶ M`.
See more: Friedl, Algebraic Topology I–VI, §73.4, first Definition; Anschütz, Lecture notes on étale
cohomology, Definition 2.14.
Catalogue: ht-def-relative-cohomology-group. -/
theorem singularCochainComplex_d_apply (n : ℕ)
    (φ : (cokernel ((TopCat.singularChainComplex R).map P.map)).X n ⟶ M) :
    ((TopPair.singularCochainComplex R M P).d n (n + 1)).hom φ =
      (cokernel ((TopCat.singularChainComplex R).map P.map)).d (n + 1) n ≫ φ :=
  rfl

/-- The boundary of `S_*(X, A; R)` is the one induced by the quotient map
`S_*(X; R) → S_*(X, A; R)`: `π ∘ ∂ = ∂ ∘ π`.
See more: none printed on p. 199; plumbing for `TopPair.singularCohomology`.
Catalogue: ht-def-relative-cohomology-group. -/
theorem cokernel_π_comm_d (n : ℕ) :
    (cokernel.π ((TopCat.singularChainComplex R).map P.map)).f (n + 1) ≫
        (cokernel ((TopCat.singularChainComplex R).map P.map)).d (n + 1) n =
      ((TopCat.singularChainComplex R).obj P.fst).d (n + 1) n ≫
        (cokernel.π ((TopCat.singularChainComplex R).map P.map)).f n :=
  (cokernel.π ((TopCat.singularChainComplex R).map P.map)).comm (n + 1) n

/-- The body of `TopPair.singularCohomology`: the cohomology in degree `n` of the relative
cochain complex.
See more: Friedl, Algebraic Topology I–VI, §73.4, first Definition; Anschütz, Lecture notes on étale
cohomology, Definition 2.14.
Catalogue: ht-def-relative-cohomology-group. -/
theorem singularCohomology_eq (n : ℕ) :
    TopPair.singularCohomology R M P n = (TopPair.singularCochainComplex R M P).homology n :=
  rfl

end TopPair.RelativeCohomologyFurtherChecks2
