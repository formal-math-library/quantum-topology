/-
The coefficients of the pieces at the points: two lollipops against the Jones-Wenzl idempotent.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LegPaths

/-!
# The coefficients of the sectors

Let `p = 2 m + 1`.  For a loop `e < m` and an even stick `c ≤ 2 e` there are combinations of the
matchings from `c` points to the legs of a petal of colour `e` and back which, with the band of the
petals between them, give a nonzero multiple of the expansion of the idempotent of the stick for
equal loops and sticks, and zero otherwise.  In that expansion the straight strands have
coefficient one.

## Main results

* `WRT.idempotent_repr_id`: the coefficient of the straight strands.
* `WRT.exists_sectorCoefficients`: the coefficients.
-/

noncomputable section

open CategoryTheory Canon Canon.BHMVPlanar
open Canon.PlanarMatching (petalSize)

namespace WRT

variable {m : ℕ} {A : ℂˣ} {δ : ℂ} (hm : 1 ≤ m)
  (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
include hm hord hδ

/-- The straight strands have coefficient one in the idempotent of a stick. -/
theorem idempotent_repr_id {c : ℕ} (hc : c ≤ 2 * m - 1) :
    (TL.basis δ c c).repr (TL.jonesWenzl δ c).asHom (PlanarMatching.id c) = 1 := by
  obtain ⟨-, -, hu, -⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  exact (TL.isJonesWenzl_jonesWenzl fun k h1 h2 =>
    (hu k h1 (by omega)).isUnit).idCoeff_eq_one

/-- **The coefficients of the sectors.** -/
theorem exists_sectorCoefficients :
    ∃ (cP : ∀ e c, PlanarMatching c (petalSize ![e]) → ℂ)
      (cR : ∀ e c, PlanarMatching (petalSize ![e]) c → ℂ) (s : ℕ → ℕ → ℂ),
      (∀ e c, e < m → Even c ∧ c ≤ 2 * e → s e c ≠ 0 ∧
        ∑ P, ∑ R, (cP e c P * cR e c R) •
            (TL.diagram δ P ≫ TL.petalBand δ ![e] ![e] ≫ TL.diagram δ R) =
          s e c • ∑ D, (TL.basis δ c c).repr (TL.jonesWenzl δ c).asHom D • TL.diagram δ D) ∧
      ∀ e c e' c', e < m → e' < m → Even c ∧ c ≤ 2 * e → Even c' ∧ c' ≤ 2 * e' →
        e ≠ e' ∨ c ≠ c' → ∑ P, ∑ R, (cP e c P * cR e' c' R) •
          (TL.diagram δ P ≫ TL.petalBand δ ![e] ![e'] ≫ TL.diagram δ R) = 0 := by
  classical
  obtain ⟨-, -, hu, -⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  have hδ0 : δ ≠ 0 := by simpa using hu 1 le_rfl (by omega)
  have hex : ∀ e c, e < m ∧ Even c ∧ c ≤ 2 * e →
      ∃ (F : TLCat.of δ c ⟶ TLCat.of δ (petalSize ![e]))
        (G : TLCat.of δ (petalSize ![e]) ⟶ TLCat.of δ c) (s : ℂ), s ≠ 0 ∧
        (TL.jonesWenzl δ c).asHom ≫ F ≫ TL.petalIdem δ ![e] ≫ TL.petalBand δ ![e] ![e] ≫
          TL.petalIdem δ ![e] ≫ G ≫ (TL.jonesWenzl δ c).asHom =
            s • (TL.jonesWenzl δ c).asHom := by
    rintro e c ⟨he, hc⟩
    have hR : ∀ d : ℕ, ¬ 2 * m + 1 ∣ d →
        ((A : ℂ) ^ d - ((A⁻¹ : ℂˣ) : ℂ) ^ d)⁻¹ ∈ (⊤ : Subring ℂ) := fun _ _ => Subring.mem_top _
    obtain ⟨F, -, G, -, hF, hG, -⟩ := exists_lollipopFork hm hord hδ (Subring.mem_top _)
      (Subring.mem_top _) hR hδ0 he hc
    obtain ⟨s, hs, -, -, h⟩ := exists_lollipop_comp_petalBand_comp_self hm hord hδ
      (Subring.mem_top _) (Subring.mem_top _) hR hδ0 he hc hF hG
    exact ⟨F, G, s, hs, h⟩
  choose! F G s hs heq using hex
  refine ⟨fun e c P => (TL.basis δ _ _).repr
      ((TL.jonesWenzl δ c).asHom ≫ F e c ≫ TL.petalIdem δ ![e]) P,
    fun e c R => (TL.basis δ _ _).repr
      (TL.petalIdem δ ![e] ≫ G e c ≫ (TL.jonesWenzl δ c).asHom) R, s, ?_, ?_⟩
  all_goals
    have hsum : ∀ {n₁ n₂ n₃ n₄ : ℕ} (f : TLCat.of δ n₁ ⟶ TLCat.of δ n₂)
        (g : TLCat.of δ n₃ ⟶ TLCat.of δ n₄) (b : TLCat.of δ n₂ ⟶ TLCat.of δ n₃),
        ∑ P, ∑ R, ((TL.basis δ n₁ n₂).repr f P * (TL.basis δ n₃ n₄).repr g R) •
          (TL.diagram δ P ≫ b ≫ TL.diagram δ R) = f ≫ b ≫ g := fun f g b => by
      conv_rhs => rw [← (TL.basis δ _ _).sum_repr f, ← (TL.basis δ _ _).sum_repr g,
        Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Preadditive.comp_sum, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun R _ => ?_
      simp only [TL.basis_apply, Linear.smul_comp, Linear.comp_smul, smul_smul]
      rw [mul_comm]
  · intro e c he hc
    refine ⟨hs e c ⟨he, hc⟩, ?_⟩
    rw [hsum, show ∑ D, (TL.basis δ c c).repr (TL.jonesWenzl δ c).asHom D • TL.diagram δ D =
      (TL.jonesWenzl δ c).asHom by simpa using (TL.basis δ c c).sum_repr _]
    simpa only [Category.assoc] using heq e c ⟨he, hc⟩
  · intro e c e' c' he he' hc hc' hne
    rw [hsum]
    simpa only [Category.assoc] using
      lollipop_comp_petalBand_comp_eq_zero hm hord hδ he he' hc hc' (F e c) (G e' c') hne

end WRT

end
