/-
The proof that the Johnson filtration extends to homology cylinders.
-/
import Canon.HomologyCylinder.Statements
import Canon.Lemmas.HomologyCylinder.ClassesMonoid
import Canon.Lemmas.HomologyCylinder.JohnsonExamples
import Canon.Lemmas.HomologyCylinder.JohnsonFiltration
import Canon.Lemmas.HomologyCylinder.SurfaceIntersection

/-!
# Proof of the extension of the Johnson filtration to homology cylinders
-/

open Function TopManifold AlgebraicTopology
open scoped TensorProduct

namespace HomologyCylinder

/-- The Johnson filtration and Johnson homomorphisms extend to homology cylinders.

Route: the embeddings are bijective on nilpotent quotients
(`HomologyCylinder.bijective_piPlus_piMinus`) by Stallings' theorem
(`FundamentalGroup.bijective_quotient_map_of_isIso`), as `π` is free
(`Surface.OneBoundary.nonempty_freeGroupBasis`); the monoid and `c` come from gluing
(`HomologyCylinder.exists_monoid_classes`); `ρ`, the filtration and `τ` from the transition
automorphisms (`HomologyCylinder.exists_johnsonFiltration`).

Departure: the smoothing of corners is replaced by topological collars. -/
theorem exists_monoid_johnsonFiltration_proved {g : ℕ} (S : Surface.OneBoundary g) :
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
            (τ ⟨c (QuotientGroup.mk φ), h⟩) := by
  obtain ⟨b⟩ := S.nonempty_freeGroupBasis
  have hbij : ∀ (M : HomologyCylinder S) (k : ℕ),
      Bijective (QuotientGroup.map _ _ M.piPlus (Group.lowerCentralSeries_le_comap _ k)) ∧
        Bijective (QuotientGroup.map _ _ M.piMinus
            (Group.lowerCentralSeries_le_comap _ k)) := fun M k =>
    M.bijective_piPlus_piMinus b.repr.symm S.subsingleton_homology_two k
  obtain ⟨inst, c, hmul, hone, hc⟩ := exists_monoid_classes S
  refine ⟨hbij, inst, ?_⟩
  let := inst
  obtain ⟨ρ, C, hρ, hρc, hC, h0, hanti, hCc, hτ⟩ := exists_johnsonFiltration hbij c exists_isProduct
    hmul exists_isMappingCylinder hone hc
  refine ⟨c, ρ, C, fun M N => exists_isProduct N M, hmul, exists_isMappingCylinder, hone, hc,
    fun M k => (M.nilpotentAut_eq (n := k + 1) (hρ M k)).symm, hρc, hC, h0, hanti, hCc,
    fun k hk => ?_⟩
  obtain ⟨τ, hτM, hmul', hker, hτφ⟩ := hτ k hk
  have hiff : ∀ (M : HomologyCylinder S) (τ' : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)),
      S.IsJohnsonHom k (M.nilpotentAut (k + 2)) τ' ↔
        S.IsJohnsonPair M.piMinus M.piPlus k τ' := fun M τ' =>
    Surface.OneBoundary.isJohnsonHom_iff_pair (M.piMinus_nilpotentAut (k + 2)) (hbij M (k + 1)).2.1
  refine ⟨τ, fun M hM => ⟨(hiff M _).2 (hτM M hM).1,
      fun τ' h' => (hτM M hM).2 τ' ((hiff M _).1 h')⟩,
    hmul', hker, fun φ hφ => ?_⟩
  refine (Surface.OneBoundary.isJohnsonHom_iff_pair (fun x => ?_) ?_).2 (hτφ φ hφ)
  · rw [S.map_lowerCentralQuotient_id]
    exact hρc φ (k + 1) x
  · exact (S.bijective_map_lowerCentralQuotient_id (k + 1)).1

end HomologyCylinder
