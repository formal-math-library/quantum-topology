/- Proof that the Johnson homomorphisms of a cylinder determine the Massey products. -/
import Canon.Bridge.Proofs.HomologyCylinder.ClosureDuality
import Canon.HomologyCylinder.Statements
import Canon.Lemmas.HomologyCylinder.JohnsonSurjective
import Canon.Lemmas.HomologyCylinder.MasseyDetermined
import Canon.Lemmas.HomologyCylinder.SymplecticBoundaryBasis

/-!
# The Massey products of the closure

The closure is a closed manifold whose fundamental class is a generator everywhere, so capping
with it is a duality.  Defining systems on the closure exist because every sum met before the last
one has zero dual, and the dual of the last one is read off from the values of the system on the
loops that represent the Johnson homomorphism.
-/

open Function TopManifold AlgebraicTopology
open scoped TensorProduct

namespace HomologyCylinder

/-- The Johnson homomorphisms of a homology cylinder determine the Massey products of its closure.

Route: Stallings' theorem is `HomologyCylinder.bijective_piPlus_piMinus`; the closure is closed by
`HomologyCylinder.isClosedManifold_closure`, with class by `existsUnique_isClosureClass`; its first
homology is `closurePlus_bijective`, its first cohomology `existsUnique_kronecker_closurePlus` and
Poincaré duality `IsClosureClass.existsUnique_of_isCapProduct`;
Dwyer's description of Massey products by unitriangular representations is
`AlgebraicTopology.Massey.exists_transport`.  The representation argument departs from the
published proof, which passes through an invariant `μ_k` of the closure and expresses it by Massey
products, after Fenn and Sjerve's theorem on those of a free nilpotent group and the five-term exact
sequence of Stallings.  None of these is needed, nor the Hopf map to `H₂` of the group and the Gysin
homomorphism that compare `μ_k` with `τ_k`: the argument is run on the cylinder, where the Leibniz
rule turns the dual of the product into the difference of the values at the two ends
(`eq_neg_closurePlus_of_isCapProduct`, `masseySet_nonempty`, `masseySet_eq_of_isJohnsonPair`).
That `τ_k` lies in `D_k(H)` is `exists_johnsonHom_piMinus_piPlus_mem_bracketKernelB`, as both ends
agree on the boundary word. -/
theorem masseySet_nonempty_and_eq_of_johnsonHom_eq_proved {g : ℕ} (_hg : 1 ≤ g)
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
        N.masseySet u = N'.masseySet u := by
  obtain ⟨b⟩ := S.nonempty_freeGroupBasis
  let e : FreeGroup (Fin (2 * g)) ≃* FundamentalGroup S.carrier S.basepoint := b.repr.symm
  have h2 := S.subsingleton_homology_two
  have hbij : ∀ (M : HomologyCylinder S) (k : ℕ),
      Bijective (QuotientGroup.map _ _ M.piPlus (Group.lowerCentralSeries_le_comap _ k)) ∧
        Bijective (QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ k)) :=
    fun M k => M.bijective_piPlus_piMinus e h2 k
  have hH : ∀ P : HomologyCylinder S, P.InJohnsonTerm 2 →
      Bijective P.closurePlus ∧
      (∀ u : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ,
        ∃! U : singularCohomologyB ℤ P.Closure ℤ 1,
        ∀ h, singularCohomologyB.kronecker ℤ P.Closure ℤ 1 U (P.closurePlus h) = u h) ∧
      ∀ w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of P.Closure), P.IsClosureClass w →
        (∀ m, ∃! y, IsCapProduct (p := 1) (q := 2) m w y) ∧
        ∀ y, ∃! m, IsCapProduct (p := 1) (q := 2) m w y := by
    exact fun P hP => ⟨P.closurePlus_bijective hP, existsUnique_kronecker_closurePlus hP,
      fun _ hw => ⟨hw.existsUnique_isCapProduct, hw.existsUnique_of_isCapProduct⟩⟩
  obtain ⟨ω, b₀, σ, ε, γ, hω, hb₀, hγ, hγw⟩ := S.exists_isSymplecticBasis
  have hiff := fun (M : HomologyCylinder S) k τ => Surface.OneBoundary.isJohnsonHom_iff_pair (τ :=
      τ)
    (M.piMinus_nilpotentAut (k + 2)) (hbij M (k + 1)).2.1
  refine ⟨hbij, fun M => ⟨M.isClosedManifold_closure, M.existsUnique_isClosureClass⟩, hH,
    ⟨⟨b⟩, ⟨ω, hω⟩, fun c k hk => ?_⟩, fun k hk u => ⟨fun M hM => ?_, fun N N' τ hN hN' hτ hτ' =>
      masseySet_eq_of_isJohnsonPair e hH hk hN hN' ((hiff N k τ).1 hτ) ((hiff N' k τ).1 hτ') u⟩⟩
  · obtain ⟨Φ, hΦ, hΦ'⟩ := c.exists_isLieClassEquiv k
    refine ⟨⟨Φ, hΦ⟩, fun M hM => ?_⟩
    obtain ⟨τ, t, hτ, ht, htD, -, htu⟩ :=
      M.exists_johnsonHom_piMinus_piPlus_mem_bracketKernelB h2 hb₀
        (hγw ▸ M.piMinus_eq_piPlus_of_subset_boundary γ hγ) hk hω hΦ hΦ' hM
    have hts := Surface.OneBoundary.isJohnsonTensor_iff_pairTensor ((hiff M k τ).2 hτ) hω hΦ
    exact ⟨_, (hts ((-1 : ℤ) ^ k • t)).2 (by simpa [smul_smul, ← mul_pow] using ht),
      Submodule.smul_mem _ _ htD, fun t' h' => by
        simp [← htu _ ((hts t').1 h'), smul_smul, ← mul_pow]⟩
  have h1 : M.InJohnsonTerm 2 := Group.map_lowerCentralQuotient_eq_of_le hk hM
  obtain ⟨τ, hτ⟩ := Surface.OneBoundary.exists_isJohnsonPair (hbij M k).2.1 (hbij M (k + 1)).2
    hM.symm
  exact ⟨h1, ⟨τ, (hiff M k τ).2 hτ, fun τ' h' => ((hiff M k τ').1 h').eq (hbij M (k + 1)).2.1 hτ⟩,
    masseySet_nonempty e (fun v => ((hH M h1).2.1 v).exists) (hH M h1).2.2 hk hM u⟩

end HomologyCylinder
