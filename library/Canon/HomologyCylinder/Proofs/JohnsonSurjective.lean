/-
The proof that the Johnson homomorphisms of homology cylinders are surjective.
-/
import Canon.HomologyCylinder.Statements
import Canon.Lemmas.Braid.PlatExterior.Homology
import Canon.Lemmas.HomologyCylinder.PlatRealisation
import Canon.Lemmas.HomologyCylinder.SurfaceIntersection

/-!
# Proof that the Johnson homomorphisms of homology cylinders are surjective
-/

open Function TopManifold AlgebraicTopology
open scoped TensorProduct

namespace HomologyCylinder

/-- The Johnson homomorphisms of homology cylinders are onto the kernel of the bracket.

Route: the published proof cites Stallings' theorem, by which the embeddings are bijective on
nilpotent quotients: `HomologyCylinder.bijective_piPlus_piMinus`, with `π` free by
`Surface.OneBoundary.nonempty_freeGroupBasis`.  That the values lie in `D_k(H)` follows, as there,
from the class of the boundary being fixed: `HomologyCylinder.exists_johnsonHom_mem_bracketKernelB`.
Departure: the other result that it cites is not used, that every automorphism of a nilpotent
quotient which fixes the class of the boundary comes from a homology cylinder; nor are the bordism
groups and the surgery of Kervaire and Milnor which prove it.  Only elements of `D_k(H)` are
realised here.  Such an element gives longitudes that are realised by a plat without closed
components (`FreeGroup.exists_plat_of_prod_conj`); its exterior, glued to the product of the surface
and an interval along the frontier, is the cylinder
(`HomologyCylinder.exists_isLieClassEquiv_onto_of_plat_homology`).  The homology of that exterior
comes from the Mayer–Vietoris sequence of its two halves
(`Braid.PlatExterior.subsingleton_homology_carrier`,
`Braid.PlatExterior.exists_surjective_abelianization`). -/
theorem exists_johnsonHom_surjective_bracketKernel_proved {g : ℕ} (hg : 1 ≤ g)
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
          S.IsJohnsonTensor b k (M.nilpotentAut (k + 2))⁻¹ t := by
  obtain ⟨b⟩ := S.nonempty_freeGroupBasis
  obtain ⟨ω, hω, h⟩ := exists_isLieClassEquiv_onto_of_plat_homology hg (fun m r w z hm _ hopen => by
    have := isPathConnected_iff_pathConnectedSpace.1
      (Braid.PlatExterior.isPathConnected_carrier (m := m) (r := r) (le_add_right hm) w)
    exact ⟨fun n hn => Braid.PlatExterior.subsingleton_homology_carrier hopen hn,
      fun x => Braid.PlatExterior.exists_surjective_abelianization hopen x⟩) S
  refine ⟨fun M k => M.bijective_piPlus_piMinus b.repr.symm S.subsingleton_homology_two k, ⟨b⟩,
    ⟨ω, hω⟩, fun c k hk => ?_⟩
  obtain ⟨Φ, hΦ, hM, honto⟩ := h c k hk
  have hiff : ∀ (M : HomologyCylinder S) (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)),
      S.IsJohnsonHom k (M.nilpotentAut (k + 2))⁻¹ τ ↔
        S.IsJohnsonPair M.piPlus M.piMinus k τ := fun M τ =>
    Surface.OneBoundary.isJohnsonHom_iff_pair (M.piPlus_nilpotentAut_inv (k + 2))
      (M.bijective_piPlus_piMinus b.repr.symm S.subsingleton_homology_two (k + 1)).1.1
  refine ⟨⟨Φ, hΦ⟩, fun M hMk => ?_, fun t ht => ?_⟩
  · obtain ⟨τ, t, hτ, ht, htD, hτu, htu⟩ := hM M hMk
    have hts := Surface.OneBoundary.isJohnsonTensor_iff_pairTensor ((hiff M τ).2 hτ) hω hΦ
    refine ⟨⟨τ, (hiff M τ).2 hτ, fun τ' h' => hτu τ' ((hiff M τ').1 h')⟩, (-1 : ℤ) ^ k • t,
      (hts _).2 ?_, Submodule.smul_mem _ _ htD, fun t' h' => ?_⟩
    · rwa [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    · rw [← htu _ ((hts t').1 h'), smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  · obtain ⟨M, τ, hMk, hτ, hτt⟩ := honto _ (Submodule.smul_mem _ ((-1 : ℤ) ^ k) ht)
    exact ⟨M, hMk,
      (Surface.OneBoundary.isJohnsonTensor_iff_pairTensor ((hiff M τ).2 hτ) hω hΦ t).2 hτt⟩

end HomologyCylinder
