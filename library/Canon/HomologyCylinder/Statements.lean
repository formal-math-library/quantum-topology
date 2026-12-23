/-
Johnson homomorphisms of homology cylinders: the theorems of Habiro and Garoufalidis–Levine.
-/
import Canon.Algebra.Lie.BracketKernel
import Canon.HomologyCylinder.Closure
import Canon.HomologyCylinder.Equivalence
import Canon.HomologyCylinder.NilpotentAut
import Canon.TopManifold.Closed

/-!
# Johnson homomorphisms of homology cylinders

The monoid of homology cylinders over `Σ_{g,1}` carries a Johnson filtration extending that of
the mapping class group; the Johnson homomorphisms on it are onto `D_k(H)`, and they determine
the Massey products of the closures.
-/

open Function TopManifold AlgebraicTopology
open scoped TensorProduct

namespace HomologyCylinder

/-- **The Johnson filtration and Johnson homomorphisms extend to homology cylinders.** For
`Σ = Σ_{g,1}`: the embeddings of a homology cylinder induce isomorphisms of all nilpotent
quotients of the fundamental groups.  The classes form a monoid under the product, with the
trivial cylinder as unit, and the mapping cylinder is a monoid homomorphism `c` from the mapping
class group.  For every `k`, `ρ_k = σ_{k+1} = (i₋)_*⁻¹ ∘ (i₊)_*` is a monoid homomorphism into the
automorphisms of `π ⧸ Γ_{k+1} π` which sends `c(φ)` to `φ_*`; the sets `C[k] = H[k+1]` where it is
trivial are submonoids, decreasing from the whole monoid, and pull back to the Johnson
filtration.  For
`k ≥ 1` the formula `x ↦ ρ_{k+1}(M)(x) x⁻¹` gives a well defined monoid homomorphism `τ_k` on
`C[k]` with kernel `C[k+1]`, equal to the classical Johnson homomorphism on `Mod[k]`.

Catalogue: qt-thm-w-johnson-filtration-and-johnson-homomorphisms-ext
Convention: topological cylinders and mapping classes of homeomorphisms; π/Γ_{k+1} is the quotient by Mathlib's lower central series of index k, and π has Mathlib's multiplication of loops.
First proved or stated (we believe): Garoufalidis, Levine (1999), Tree-level invariants of three-manifolds, Massey products and the Johnson homomorphism. -/
theorem exists_monoid_johnsonFiltration {g : ℕ} (S : Surface.OneBoundary g) :
    (∀ (M : HomologyCylinder S) (k : ℕ), Bijective (QuotientGroup.map _ _ M.piPlus
        (Group.lowerCentralSeries_le_comap _ k)) ∧
      Bijective (QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ k))) ∧
    ∃ inst : Monoid (Classes S),
      letI := inst
      ∃ (c : S.MappingClassGroup →* Classes S)
        (ρ : ∀ k : ℕ, Classes S →* MulAut (FundamentalGroup S.carrier S.basepoint ⧸
          (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k))
        (C : ℕ → Submonoid (Classes S)),
      (∀ M N : HomologyCylinder S, ∃ P, IsProduct M N P) ∧
      (∀ M N P : HomologyCylinder S, IsProduct N M P →
        (⟦M⟧ : Classes S) * ⟦N⟧ = (⟦P⟧ : Classes S)) ∧
      (∀ φ : S.homeoGroup, ∃ M, IsMappingCylinder φ M) ∧
      (∀ M : HomologyCylinder S, IsMappingCylinder 1 M → (⟦M⟧ : Classes S) = 1) ∧
      (∀ (φ : S.homeoGroup) (M : HomologyCylinder S), IsMappingCylinder φ M →
        c (QuotientGroup.mk φ) = (⟦M⟧ : Classes S)) ∧
      (∀ (M : HomologyCylinder S) (k : ℕ), ρ k ⟦M⟧ = M.nilpotentAut (k + 1)) ∧
      (∀ (φ : S.homeoGroup) (k : ℕ) (x : FundamentalGroup S.carrier S.basepoint ⧸
          (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k),
        ρ k (c (QuotientGroup.mk φ)) x =
          QuotientGroup.map _ _ (S.piMap (QuotientGroup.mk φ)).1.toMonoidHom
              (Group.lowerCentralSeries_le_comap _ k) x) ∧
      (∀ (M : HomologyCylinder S) (k : ℕ),
        (⟦M⟧ ∈ C k ↔ M.InJohnsonTerm (k + 1)) ∧ (⟦M⟧ ∈ C k ↔ ρ k ⟦M⟧ = 1)) ∧
      C 0 = ⊤ ∧ Antitone C ∧
      (∀ (φ : S.homeoGroup) (k : ℕ), c (QuotientGroup.mk φ) ∈ C k ↔ S.InJohnsonTerm k φ) ∧
      ∀ k, 1 ≤ k →
        ∃ τ : C k → (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
          Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k),
        (∀ (M : HomologyCylinder S) (h : ⟦M⟧ ∈ C k),
          S.IsJohnsonHom k (M.nilpotentAut (k + 2)) (τ ⟨⟦M⟧, h⟩) ∧
          ∀ τ', S.IsJohnsonHom k (M.nilpotentAut (k + 2)) τ' → τ' = τ ⟨⟦M⟧, h⟩) ∧
        (∀ (a b : C k) (x : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)),
          (τ (a * b) x).toMul = (τ a x).toMul * (τ b x).toMul) ∧
        (∀ a : C k, τ a = 0 ↔ (a : Classes S) ∈ C (k + 1)) ∧
        ∀ (φ : S.homeoGroup) (h : c (QuotientGroup.mk φ) ∈ C k),
          S.IsJohnsonHom k (ρ (k + 1) (c (QuotientGroup.mk φ)))
            (τ ⟨c (QuotientGroup.mk φ), h⟩) :=
  sorry

/-- **The Johnson homomorphisms of homology cylinders are surjective.** For `g ≥ 1` and `k ≥ 1`,
with `σ = (i₊)_*⁻¹ ∘ (i₋)_*`, the inverse of `σ_{k+2}(M)`, the homomorphism `x ↦ σ(x) x⁻¹` of a
cylinder `M` in the `k`-th term `H[k+1]` gives, by the intersection form and
`Γ_{k+1} π / Γ_{k+2} π ≅ L_{k+1}(H)`, an element of the kernel `D_k(H)` of the bracket
`H ⊗ L_{k+1}(H) → L_{k+2}(H)`, and every element of `D_k(H)` arises.

Catalogue: qt-thm-w-johnson-homomorphisms-of-homology-cylinders-are
Convention: L(H) is the free Lie ring on the classes of a basis of π, for every such basis; D_k(H) is FreeLieAlgebra.bracketKernelB at degree k + 1.
First proved or stated (we believe): Garoufalidis, Levine (1999), Tree-level invariants of three-manifolds, Massey products and the Johnson homomorphism; Habegger (2000), Milnor, Johnson, and tree level perturbative invariants. -/
theorem exists_johnsonHom_surjective_bracketKernel {g : ℕ} (hg : 1 ≤ g)
    (S : Surface.OneBoundary g) :
    (∀ (M : HomologyCylinder S) (k : ℕ), Bijective (QuotientGroup.map _ _ M.piPlus
        (Group.lowerCentralSeries_le_comap _ k)) ∧
      Bijective (QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ k))) ∧
    Nonempty (FreeGroupBasis (Fin (2 * g)) (FundamentalGroup S.carrier S.basepoint)) ∧
    (∃ ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)),
      S.IsIntersectionForm ω) ∧
    ∀ b : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup S.carrier S.basepoint), ∀ k, 1 ≤ k →
      (∃ Φ, b.IsLieClassEquiv k Φ) ∧
      (∀ M : HomologyCylinder S, M.InJohnsonTerm (k + 1) →
        (∃! τ, S.IsJohnsonHom k (M.nilpotentAut (k + 2))⁻¹ τ) ∧
        ∃ t, S.IsJohnsonTensor b k (M.nilpotentAut (k + 2))⁻¹ t ∧
          t ∈ FreeLieAlgebra.bracketKernelB ℤ (Fin (2 * g)) (k + 1) ∧
          ∀ t', S.IsJohnsonTensor b k (M.nilpotentAut (k + 2))⁻¹ t' → t' = t) ∧
      ∀ t ∈ FreeLieAlgebra.bracketKernelB ℤ (Fin (2 * g)) (k + 1),
        ∃ M : HomologyCylinder S, M.InJohnsonTerm (k + 1) ∧
          S.IsJohnsonTensor b k (M.nilpotentAut (k + 2))⁻¹ t :=
  sorry

/-- **The Johnson homomorphisms of a homology cylinder determine the Massey products of its
closure.** For `g ≥ 1`: the closure is a closed oriented 3-manifold; when `M` acts trivially on
`H`, `i₊` identifies `H` with its first homology, `Hom(H, ℤ)` with its first cohomology and,
with Poincaré duality, `H²` with `H`; read in `H ⊗ L_{k+1}(H)`, `τ_k(M)` lies in `D_k(H)`.  For
`k ≥ 1` and `M` in level `k`, which is `H[k+1]`, the `(k+1)`-fold Massey products of degree one
classes are defined, and as subsets of `H` they depend only on `τ_k(M)` and the classes.

Catalogue: qt-thm-w-johnson-homomorphisms-of-a-homology-cylinder-det
Convention: τ_k is x ↦ σ(x) x⁻¹ with σ = σ_{k+2}(M) = (i₋)_*⁻¹ ∘ (i₊)_*; the page's τ_n = μ_n enters only through this consequence: Milnor invariants are not named.
First proved or stated (we believe): Kitano (1996), Johnson's homomorphisms of subgroups of the mapping class group, the Magnus expansion and Massey higher products of mapping tori (mapping tori case); Garoufalidis, Levine (1999), Tree-level invariants of three-manifolds, Massey products and the Johnson homomorphism (homology cylinders). -/
theorem masseySet_nonempty_and_eq_of_johnsonHom_eq {g : ℕ} (hg : 1 ≤ g)
    (S : Surface.OneBoundary g) :
    (∀ (M : HomologyCylinder S) (k : ℕ), Bijective (QuotientGroup.map _ _ M.piPlus
        (Group.lowerCentralSeries_le_comap _ k)) ∧
      Bijective (QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ k))) ∧
    (∀ M : HomologyCylinder S, IsClosedManifold 3 M.Closure ∧ ∃! w, M.IsClosureClass w) ∧
    (∀ M : HomologyCylinder S, M.InJohnsonTerm 2 →
      Bijective M.closurePlus ∧
      (∀ u : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ,
        ∃! U : singularCohomologyB ℤ M.Closure ℤ 1,
        ∀ h, singularCohomologyB.kronecker ℤ M.Closure ℤ 1 U (M.closurePlus h) = u h) ∧
      ∀ w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of M.Closure), M.IsClosureClass w →
        (∀ m, ∃! y, IsCapProduct (p := 1) (q := 2) m w y) ∧
        ∀ y, ∃! m, IsCapProduct (p := 1) (q := 2) m w y) ∧
    (Nonempty (FreeGroupBasis (Fin (2 * g)) (FundamentalGroup S.carrier S.basepoint)) ∧
      (∃ ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)),
        S.IsIntersectionForm ω) ∧
      ∀ b : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup S.carrier S.basepoint), ∀ k, 1 ≤ k →
        (∃ Φ, b.IsLieClassEquiv k Φ) ∧
        ∀ M : HomologyCylinder S, M.InJohnsonTerm (k + 1) →
          ∃ t, S.IsJohnsonTensor b k (M.nilpotentAut (k + 2)) t ∧
            t ∈ FreeLieAlgebra.bracketKernelB ℤ (Fin (2 * g)) (k + 1) ∧
            ∀ t', S.IsJohnsonTensor b k (M.nilpotentAut (k + 2)) t' → t' = t) ∧
    ∀ k, 1 ≤ k →
      ∀ u : Fin (k + 1) → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ),
      (∀ M : HomologyCylinder S, M.InJohnsonTerm (k + 1) →
        M.InJohnsonTerm 2 ∧ (∃! τ, S.IsJohnsonHom k (M.nilpotentAut (k + 2)) τ) ∧
          (M.masseySet u).Nonempty) ∧
      ∀ (N N' : HomologyCylinder S)
        (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
          Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)),
        N.InJohnsonTerm (k + 1) → N'.InJohnsonTerm (k + 1) →
        S.IsJohnsonHom k (N.nilpotentAut (k + 2)) τ →
        S.IsJohnsonHom k (N'.nilpotentAut (k + 2)) τ →
        N.masseySet u = N'.masseySet u :=
  sorry

end HomologyCylinder
