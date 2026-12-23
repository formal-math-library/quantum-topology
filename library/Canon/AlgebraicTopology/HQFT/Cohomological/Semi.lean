import Canon.AlgebraicTopology.HQFT.Cohomological

open CategoryTheory TopCat
open scoped DirectSum TensorProduct

universe u

noncomputable section

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {x : X} {K : Type u} [CommRing K]

namespace ComplementaryLemmas

variable {π : Type*} [Group π] {G : Subgroup π} {E : Type u} [TopologicalSpace E]

open scoped Classical in
/-- The generator `⟨a⟩` of the summand `A^θ_{(M, q g̃)}` of `A^{π,G,θ}_M`, for a lift `g̃` of the
characteristic map of `M` to the covering and a fundamental cycle `a` of `M`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.6, Definition.
Catalogue: qt-con-cohomological-hqft-associated-with-a-subgroup-and-a-cohomolo. -/
def cohomologicalGen (Φ : HQFT.FundamentalClasses.{u} n) (T : HQFT.SubgroupCovering X x π G E)
    (θ : (TopCat.of E).singularCocycles (Additive Kˣ) (n + 1)) {M : HQFT.XManifold.{u} X x n}
    (g : T.Lifts M.charMap) (a : Φ.cycles M.toPointedClosedManifold) :
    (HQFT.cohomological K Φ T θ).space M :=
  DirectSum.lof K (T.Lifts M.charMap) (fun g => HQFT.primitiveSpace K Φ θ (T.liftManifold M g)) g
    (HQFT.primitiveGen K Φ θ (M := T.liftManifold M g) a)

/-- An isomorphism of the HQFT `H` with the `k^ρ`-rescaling of the cohomological HQFT
`(A^{π,G,θ}, τ^{π,G,θ})`: isomorphisms of the modules that respect the `f_#` and the `τ(W)` and
carry the identifications of `H` to those of the cohomological HQFT. The latter sends, for a
disjoint union `L = M ⊔ N` and a lift on `L`, the generator `⟨a + b⟩` of its summand to
`⟨a⟩ ⊗ ⟨b⟩`, in the summands of the restricted lifts (`a`, `b` fundamental cycles of `M` and `N`),
and the generator for `M = ∅` to `1`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.6, Definition.
Catalogue: qt-def-semi-cohomological-1-1-dimensional-hqft. -/
structure RescaledCohomologicalIso (H : HQFT.{u} X x n K) (Φ : HQFT.FundamentalClasses.{u} n)
    (T : HQFT.SubgroupCovering X x π G E)
    (θ : (TopCat.of E).singularCocycles (Additive Kˣ) (n + 1)) (k : Kˣ)
    (ρ : HQFT.XCobordism.{u} X x n → ℤ) where
  /-- The isomorphism `H_M ≅ A^{π,G,θ}_M`. -/
  iso : ∀ M, H.space M ≃ₗ[K] (HQFT.cohomological K Φ T θ).space M
  iso_act : ∀ {M N : HQFT.XManifold.{u} X x n} (f : M.XHomeomorph N) (v : H.space M),
    iso N (H.act f v) = (HQFT.cohomological K Φ T θ).act f (iso M v)
  iso_τ : ∀ (W : HQFT.XCobordism.{u} X x n) (v : H.space W.xBase₀), iso W.xBase₁ (H.τ W v) =
    (HQFT.Data.rescale k ρ (HQFT.cohomological K Φ T θ)).τ W (iso W.xBase₀ v)
  iso_tensor : ∀ {M N L : HQFT.XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (gM : T.Lifts M.charMap) (gN : T.Lifts N.charMap) (gL : T.Lifts L.charMap),
    (∀ m, gL.1 (D.i m) = gM.1 m) → (∀ m, gL.1 (D.j m) = gN.1 m) →
    ∀ (a : Φ.cycles M.toPointedClosedManifold) (b : Φ.cycles N.toPointedClosedManifold)
      (c : Φ.cycles L.toPointedClosedManifold),
    c.1 = pushChain (ofHom ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩) n a.1 +
      pushChain (ofHom ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩) n b.1 →
    H.tensorIso D ((iso L).symm (cohomologicalGen Φ T θ gL c)) =
      (iso M).symm (cohomologicalGen Φ T θ gM a) ⊗ₜ[K] (iso N).symm (cohomologicalGen Φ T θ gN b)
  iso_unit : ∀ (M : HQFT.XManifold.{u} X x n) (hM : IsEmpty M.M) (g : T.Lifts M.charMap)
    (a : Φ.cycles M.toPointedClosedManifold),
    H.unitIso M hM ((iso M).symm (cohomologicalGen Φ T θ g a)) = 1

end ComplementaryLemmas

namespace HQFT

variable (K) in
/-- A semi-cohomological `(1+1)`-dimensional HQFT with target `X = K(π, 1)`: one that splits as a
finite direct sum `⊕ᵢ Hᵢ`, each `Hᵢ` isomorphic to the `kᵢ^{ρ₀}`-rescaling of a cohomological HQFT
`(A^{π,Gᵢ,θᵢ}, τ^{π,Gᵢ,θᵢ})`, with `Gᵢ ⊂ π` of finite index, `θᵢ ∈ H²(Gᵢ; K*)`, `kᵢ ∈ K*` and `ρ₀`
the semi-characteristic (1.4.a). The isomorphisms respect the splittings
`A_{M ⊔ N} ≅ A_M ⊗ A_N`. That `X` is a `K(π, 1)` is part of the definition, also for the empty sum.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.6, Definition.
Catalogue: qt-def-semi-cohomological-1-1-dimensional-hqft. -/
def IsSemiCohomological (π : Type*) [Group π] (Φ : FundamentalClasses.{u} 1)
    (H : HQFT.{u} X x 1 K) : Prop :=
  IsEilenbergMacLaneOne π X ∧
    ∃ (m : ℕ) (Hs : Fin m → HQFT.{u} X x 1 K), Nonempty (DirectSumSplitting H Hs) ∧
      ∀ i, ∃ (k : Kˣ) (G : Subgroup π) (E : Type u) (_ : TopologicalSpace E)
        (T : SubgroupCovering X x π G E)
        (θ : (TopCat.of E).singularCocycles (Additive Kˣ) (1 + 1)),
        Nonempty (ComplementaryLemmas.RescaledCohomologicalIso (Hs i) Φ T θ k
          fun W => W.semiCharacteristic)

end HQFT

end
