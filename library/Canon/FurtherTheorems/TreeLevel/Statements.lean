/-
Johnson homomorphisms and the Massey products of filled mapping tori: statement.
-/
import Canon.AlgebraicTopology.CupProduct
import Canon.GroupTheory.MagnusHom
import Canon.HomologyCylinder.Closure
import Canon.HomologyCylinder.NilpotentAut
import Canon.FurtherTheorems.Hurewicz
import Canon.FurtherTheorems.TreeLevel
import Canon.FurtherTheorems.TreeLevel.ClosureDuality
import Canon.TopManifold.Closed

/-!
# The Johnson homomorphism is the Massey invariant of the closure

* `FurtherTheorems.TreeLevel.exists_johnsonHom_eq_masseyInvariant`: for a mapping class or a homology
  cylinder that acts trivially on `π / π_n`, the Johnson homomorphism is the invariant `μ_n` of the
  closed 3-manifold that it gives, with the formula by Massey products of length `n`.
-/

open AlgebraicTopology TopManifold HomologyCylinder

namespace FurtherTheorems.TreeLevel

/-- **The Johnson homomorphism is the Massey invariant of the closure** (Garoufalidis–Levine).  Let
`Σ = Σ_{g,1}`, `π = π₁(Σ, *)`, `H = H₁(Σ; ℤ)` and `n = k + 1`.  Let `φ` be a mapping class in the
`n`-th term of the Johnson filtration, with `N` its mapping cylinder and `σ` its action on
`π / π_{n+1}`, or let `N` be any homology cylinder in `H_{g,1}[n]`, with `σ = σ_{n+1}(N)`.  The
closure `T` of `N` is a closed 3-manifold, in the first case the mapping torus of `φ` filled by
`D² × S¹`.  Let `D : H ≅ H¹(T; ℤ)` be the identification by the inclusion of `Σ` in `T` and Poincaré
duality on `Σ`.  Then the Johnson homomorphism `τ` and the Massey invariant `μ = μ_n(T)`, for every
homomorphism `π → π₁(T)` that induces the inclusion on homology, satisfy `τ a = μ (D a)` for every
`a` in `H`.

Explicitly, let `x_i` be a basis of `H`, given as the classes of a free basis of `π`, as every basis
is, and let `u_i` be the dual basis of `H¹(T)`.  Every Massey product `⟨u_I⟩` of length `n` is one
class, and `τ = ∑ x_i ⊗ ⟨u_i ∪ ⟨u_I⟩, [T]⟩ t_I`, where `x ⊗ c` sends `a` to `⟨D a, x⟩ c`, and
`π_n / π_{n+1}` is read in the polynomials of degree `n` by the Magnus expansion.

Catalogue: qt-thm-w-part-garoufalidis-levine-homology-cylinders-1

Convention: `τ` is `x ↦ x φ(x)⁻¹`, as on p.25, so `IsJohnsonHom` has `σ⁻¹`; the mapping torus glues `(0, x)` to `(1, φ x)`, as in the proof on p.26; `k ≥ 1` is the index of p.6, as Massey products have length at least 2; `π` has Mathlib's product of loops, second factor first. -/
theorem exists_johnsonHom_eq_masseyInvariant {g : ℕ} (S : Surface.OneBoundary g) {k : ℕ}
    (hk : 1 ≤ k) (N : HomologyCylinder S)
    (σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1)))
    (hσ : (∃ φ : S.homeoGroup, S.InJohnsonTerm k φ ∧ IsMappingCylinder φ N ∧
        ∀ x, σ (QuotientGroup.mk x) = QuotientGroup.mk ((S.piMap (QuotientGroup.mk φ)).1 x)) ∨
      N.InJohnsonTerm (k + 1) ∧ σ = N.nilpotentAut (k + 2)) :
    ∃ (w : (singularHomologyB ℤ 3).obj (TopCat.of N.Closure))
      (D : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) ≃ₗ[ℤ]
        singularCohomologyB ℤ N.Closure ℤ 1)
      (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
        Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k))
      (μ : singularCohomologyB ℤ N.Closure ℤ 1 →+
        Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)),
      IsClosedManifold 3 N.Closure ∧ N.IsClosureClass w ∧ IsClosureDuality N D ∧
      S.IsJohnsonHom k σ⁻¹ τ ∧
      (∀ (x : N.Closure)
        (p : FundamentalGroup S.carrier S.basepoint →* FundamentalGroup N.Closure x),
        (∀ y, hurewicz x (.ofMul (p y)) = N.closurePlus (hurewicz S.basepoint (.ofMul y))) →
          IsMasseyInvariant p k w μ) ∧
      (∀ a, τ a = μ (D a)) ∧
      ∀ b : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup S.carrier S.basepoint),
        ∃ (u : Fin (2 * g) → singularCohomologyB ℤ N.Closure ℤ 1)
          (m : (Fin (k + 1) → Fin (2 * g)) → singularCohomologyB ℤ N.Closure ℤ 2),
          (∀ i j, singularCohomologyB.kronecker ℤ N.Closure ℤ 1 (u i)
            (N.closurePlus (hurewicz S.basepoint (.ofMul (b j)))) = if i = j then 1 else 0) ∧
          (∀ I m', IsMasseyProduct (fun r => u (I r)) m' ↔ m' = m I) ∧
          ∀ a f, (τ a).toMul.1 = QuotientGroup.mk f →
            GradedCompletion.component (FreeAlgebra.gradedPart ℤ (Fin (2 * g))) (k + 1)
                (FreeGroup.magnusHom (2 * g) (b.repr f)) =
              ∑ i, ∑ I : Fin (k + 1) → Fin (2 * g),
                (singularCohomologyB.kronecker ℤ N.Closure ℤ 1 (D a)
                    (N.closurePlus (hurewicz S.basepoint (.ofMul (b i)))) *
                  singularCohomologyB.kronecker ℤ N.Closure ℤ 3
                    (cupProductB (LinearMap.mul ℤ ℤ) (p := 1) (q := 2) (u i) (m I)) w) •
                  (List.ofFn fun r => FreeAlgebra.ι ℤ (I r)).prod :=
  sorry

end FurtherTheorems.TreeLevel
