/-
The torsion half-densities glue.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.ProductBasis
import Canon.Lemmas.FieldTheory.BVBFV.PhaseGluing
import Canon.Lemmas.FieldTheory.BVBFV.TorsionHalfDensity
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.AdaptedBases
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.SeamFrame
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.TorsionProduct

/-!
# The torsion half-densities glue

On a basis made of a lift `Φ u` of a basis `u` of the residual fields of the glued manifold, of
vectors `e` which are not cycles and of their images `D e`, the product of the torsion
half-densities of two pieces, times `2πħ` to half the number of the even `e` and `i/ħ` to half
that of the odd ones, is the torsion half-density of the glued manifold at `u`
(`BVBFV.IsGluingSequence.torsionHalfDensity_glue`).  This is the multiplicativity of the torsion
in the sequence of the gluing, with the phases.
-/

open scoped Manifold ContDiff
open Module AlgebraicTopology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- Bases of `H(M, ∂₁M)` with any finite index have dual classes making up a graded basis. -/
theorem exists_indexed_dual_classes (P : PolarisedManifold n) {ι : ℕ → Type}
    [∀ q, DecidableEq (ι q)]
    {k : ℕ → ℕ} (hA : ∀ q, Basis (ι q) ℝ (P.cohomologyA q)) (e : ∀ q, ι q ≃ Fin (k q)) :
    ∃ (y : ∀ p, ι p → P.cohomologyB (n + 1 - p)) (u : GradedBasis (ResidualFields P)),
      (∀ p ≤ n + 1, ∀ i l,
        classPairing P p (n + 1 - p) (y p i) (hA p l) = if i = l then dualSign n p else 0) ∧
      IsDualClasses P (fun q => (hA q).reindex (e q)) (fun p i => y p ((e p).symm i)) ∧
      IsMadeOf (fun p i => hA p ((e p).symm i)) (fun p i => y p ((e p).symm i)) u := by
  obtain ⟨hB, hdual⟩ := exists_dual_classes P fun q => (hA q).reindex (e q)
  obtain ⟨u, hu⟩ := exists_isMadeOf hdual
  refine ⟨fun p i => hB p (e p i), u, fun p hp i l => ?_, ?_, ?_⟩
  · have h := hdual p hp (e p i) (e p l)
    rw [residualPairing_residualB_residualA P hp, Basis.reindex_apply, Equiv.symm_apply_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at h
    simp only [(e p).apply_eq_iff_eq] at h
    have h' := congrArg (dualSign n p * ·) h
    simp only [← dualSign.eq_1, ← mul_assoc, dualSign_mul_self, one_mul, mul_ite, mul_one,
      mul_zero] at h'
    exact h'
  · simpa only [Equiv.apply_symm_apply] using hdual
  · simpa only [Equiv.apply_symm_apply, Basis.coe_reindex, Function.comp_def] using hu

/-- The frame vectors of even degree. -/
theorem card_frameDegree_even (n : ℕ) (r : ℕ → ℕ) :
    Fintype.card {x // Even (frameDegree n r x)} =
      2 * ∑ j ∈ (Finset.range (n + 1)).filter Odd, r (j + 1) := by
  have hA : ∀ j : Fin (n + 1), (Even (1 - ((j : ℕ) : ℤ)) ↔ Odd (j : ℕ)) ∧
      (Even ((n : ℤ) - 1 - (n + 1 - ((j : ℕ) + 1) : ℕ)) ↔ Odd (j : ℕ)) := fun j => by
    rw [show ((n : ℤ) - 1 - (n + 1 - ((j : ℕ) + 1) : ℕ)) = (j : ℕ) - 1 by omega]
    simp [parity_simps]
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma,
    Fintype.sum_sigma]
  simp only [frameDegree, Sum.elim_inl, Sum.elim_inr, hA, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j => if Odd j then r (j + 1) else 0), ← two_mul,
    Finset.sum_filter]

/-- The frame vectors of odd degree. -/
theorem card_frameDegree_odd (n : ℕ) (r : ℕ → ℕ) :
    Fintype.card {x // Odd (frameDegree n r x)} =
      2 * ∑ j ∈ (Finset.range (n + 1)).filter Even, r (j + 1) := by
  have hA : ∀ j : Fin (n + 1), (Odd (1 - ((j : ℕ) : ℤ)) ↔ Even (j : ℕ)) ∧
      (Odd ((n : ℤ) - 1 - (n + 1 - ((j : ℕ) + 1) : ℕ)) ↔ Even (j : ℕ)) := fun j => by
    rw [show ((n : ℤ) - 1 - (n + 1 - ((j : ℕ) + 1) : ℕ)) = (j : ℕ) - 1 by omega]
    simp [parity_simps]
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma,
    Fintype.sum_sigma]
  simp only [frameDegree, Sum.elim_inl, Sum.elim_inr, hA, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j => if Even j then r (j + 1) else 0), ← two_mul,
    Finset.sum_filter]

variable {ħ : ℝ} {P₁ P₂ P : PolarisedManifold n}
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b₀ : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {G : BoundaryGluing P₁ P₂ P}
  {a : ∀ q, relativeCohomology ℤ P₂.M ℤ (P₂.incl '' P₂.aPart) q →ₗ[ℤ]
    relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q}
  {b : ∀ q, relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q →ₗ[ℤ]
    relativeCohomology ℤ P₁.M ℤ (P₁.incl '' P₁.aPart) q}
  {δ : ∀ q, relativeCohomology ℤ P₁.M ℤ (P₁.incl '' P₁.aPart) q →ₗ[ℤ]
    relativeCohomology ℤ P₂.M ℤ (P₂.incl '' P₂.aPart) (q + 1)}
  {aR : ∀ q, P₂.cohomologyA q →ₗ[ℝ] P.cohomologyA q}
  {bR : ∀ q, P.cohomologyA q →ₗ[ℝ] P₁.cohomologyA q}
  {δR : ∀ q, P₁.cohomologyA q →ₗ[ℝ] P₂.cohomologyA (q + 1)}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
  {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}
  {T₁ : GradedBasis (ResidualFields P₁) → ℂ} {T₂ : GradedBasis (ResidualFields P₂) → ℂ}
  {T : GradedBasis (ResidualFields P) → ℂ} {T₁₂ : GradedBasis (PairResidual P₁ P₂) → ℂ}

/-- A torsion half-density gives the torsion in every family of bases. -/
theorem IsTorsionHalfDensity.exists_isRelativeTorsion
    (hT₁ : IsTorsionHalfDensity P ħ T) {k : ℕ → ℕ}
    (h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)) : ∃ t, IsRelativeTorsion P h t := by
  obtain ⟨-, -, -, k', hA, hB, e, t, -, -, ⟨T₀, Z, hcl, hcov, -⟩, -⟩ := hT₁
  exact BVBFV.exists_isRelativeTorsion hcl hcov (periodsAgree hcl) h

/-- **The torsion half-densities glue.** -/
theorem IsGluingSequence.torsionHalfDensity_glue (hG : IsGluingSequence G a b δ aR bR δR)
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b₀)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b₀ Φ)
    (hDQ : ∀ g h v w, pairForm b₁ b₂ (g - 1) h (D g (g - 1) v) w = G.seamBilin g h v w)
    (hker : ∀ g, LinearMap.ker (D g (g - 1)) =
      LinearMap.range (Φ g) ⊔ LinearMap.range (D (g + 1) g))
    (hdisj : ∀ g, Disjoint (LinearMap.range (Φ g)) (LinearMap.range (D (g + 1) g)))
    (hΦi : ∀ g, Function.Injective (Φ g)) (hħ : 0 < ħ)
    (hT₁ : IsTorsionHalfDensity P₁ ħ T₁) (hT₂ : IsTorsionHalfDensity P₂ ħ T₂)
    (hT : IsTorsionHalfDensity P ħ T) (hT₁₂ : IsHalfDensity T₁₂)
    (hprod : ∀ e₁ e₂ e, (∀ g, Set.range (e g) =
      Set.range (fun i => ((e₁ g i, 0) : PairResidual P₁ P₂ g)) ∪
        Set.range (fun i => ((0, e₂ g i) : PairResidual P₁ P₂ g))) →
      T₁₂ e = T₁ e₁ * T₂ e₂)
    {u : GradedBasis (ResidualFields P)} {m : ℕ} {e : Fin m → Σ g, PairResidual P₁ P₂ g}
    {w : GradedBasis (PairResidual P₁ P₂)}
    (hw : ∀ k x, x ∈ Set.range (w k) ↔ (∃ i, x = Φ k (u k i)) ∨ (∃ r, e r = ⟨k, x⟩) ∨
      ∃ r, (⟨(e r).1 - 1, D (e r).1 ((e r).1 - 1) (e r).2⟩ : Σ g, PairResidual P₁ P₂ g) = ⟨k, x⟩)
    (hind : ∀ g (c : {x // (e x).1 = g} → ℝ),
      D g (g - 1) (∑ x, c x • degreeFamily (fun r => (e r).2) g x) = 0 → c = 0) :
    ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((Fintype.card {r // Even (e r).1} : ℂ) / 2) *
      (Complex.I / ħ) ^ (Fintype.card {r // Odd (e r).1} / 2) * T₁₂ w = T u := by
  classical
  have := fun q => P₁.finiteDimensional_cohomologyA q
  have := fun q => P₂.finiteDimensional_cohomologyA q
  have := fun q => P.finiteDimensional_cohomologyA q
  obtain ⟨r, s, t, hr₀, bA, bB, bC, ha₀, ha, hb₀', hbR, hd₀, hd⟩ := exists_adapted_bases
    hG.injective_real hG.exact_glued_real hG.exact_fst_real hG.exact_snd_real
  let eA : ∀ q, Fin (r q) ⊕ Fin (s q) ≃ Fin (r q + s q) := fun q => finSumFinEquiv
  let eB : ∀ q, Fin (s q) ⊕ Fin (t q) ≃ Fin (s q + t q) := fun q => finSumFinEquiv
  let eC : ∀ q, Fin (t q) ⊕ Fin (r (q + 1)) ≃ Fin (t q + r (q + 1)) := fun q => finSumFinEquiv
  obtain ⟨yC, a₁, hyC, hdualC, ha₁⟩ := exists_indexed_dual_classes P₁ bC eC
  obtain ⟨yA, a₂, hyA, hdualA, ha₂⟩ := exists_indexed_dual_classes P₂ bA eA
  obtain ⟨yB, uA, hyB, hdualB, huA⟩ := exists_indexed_dual_classes P bB eB
  obtain ⟨a₁₂, ha₁₂⟩ := exists_productBasis a₁ a₂
  obtain ⟨vec, hind₀, hspan₀, w₀, hw₀, hber₀⟩ := exists_seamFrame hG hb₁ hb₂ hb hΦ hDQ ha₀ ha
    hb₀' hbR hd₀ hd hyA hyB hyC hker hdisj hΦi ha₁ ha₂ huA ha₁₂
  have hfin := (isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic).2.1
  have := fun g => (isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic).1 g
  have hwE := range_eq_range_frameFamily hw
  have hspan := top_le_ker_sup_span hker u (E := degreeFamily fun r => (e r).2)
    fun k => (hwE k).subset
  choose F hF using exists_frame_basis hker hdisj hΦi uA hind hspan
  let w' : GradedBasis (PairResidual P₁ P₂) := fun g =>
    (F g).reindex ((F g).indexEquiv (finBasis ℝ _))
  have hber : |berezinian a₁₂ w| = |berezinian uA u| := by
    have hw' : ∀ g, Set.range (w' g) =
        Set.range (frameFamily Φ D uA (degreeFamily fun r => (e r).2) g) := fun g => by
      rw [Basis.range_reindex, hF]
    rw [← berezinian_mul_berezinian hfin a₁₂ w' w, ← berezinian_mul_berezinian hfin a₁₂ w₀ w',
      abs_mul, abs_mul, hber₀,
      abs_berezinian_frames hker hdisj hΦi uA hind₀ hspan₀ hind hspan hfin hw₀ hw',
      abs_berezinian_frame_change hker hdisj hΦi hind hspan hfin hw' hwE, one_mul, one_mul]
  obtain ⟨t₁, ht₁⟩ := hT₁.exists_isRelativeTorsion fun q => (bC q).reindex (eC q)
  obtain ⟨t₂, ht₂⟩ := hT₂.exists_isRelativeTorsion fun q => (bA q).reindex (eA q)
  obtain ⟨t₀, ht₀⟩ := hT.exists_isRelativeTorsion fun q => (bB q).reindex (eB q)
  have hval₁ : T₁ a₁ = phase (n + 1) ħ (fun q => t q + r (q + 1)) * t₁ :=
    hT₁.apply_eq hdualC (by simpa only [Basis.coe_reindex, Function.comp_def] using ha₁) ht₁
  have hval₂ : T₂ a₂ = phase (n + 1) ħ (fun q => r q + s q) * t₂ :=
    hT₂.apply_eq hdualA (by simpa only [Basis.coe_reindex, Function.comp_def] using ha₂) ht₂
  have hval : T uA = phase (n + 1) ħ (fun q => s q + t q) * t₀ :=
    hT.apply_eq hdualB (by simpa only [Basis.coe_reindex, Function.comp_def] using huA) ht₀
  have hmul : t₀ = t₁ * t₂ :=
    hG.torsion_eq_mul hr₀ bA bB bC ha₀ ha hb₀' hbR hd₀ hd eC eA eB ht₁ ht₂ ht₀
  have hrn : r (n + 2) = 0 := by
    by_contra h
    exact (bA (n + 2)).ne_zero (.inl ⟨0, Nat.pos_of_ne_zero h⟩)
      (@Subsingleton.elim _ (subsingleton_cohomologyA P₂ (by omega)) _ _)
  have hphase := phase_mul_phase (d := n + 1) (k₁ := fun q => t q + r (q + 1))
    (k₂ := fun q => r q + s q) (k := fun q => s q + t q) (r := fun j => r (j + 1))
    (fun j _ => by
      rcases j with _ | j
      · simp [hr₀]
        omega
      · simp
        omega)
    hrn hħ
  have hcard := card_degree_eq hind hspan hind₀ hspan₀
  have heven : Fintype.card {x // Even (e x).1} =
      2 * ∑ j ∈ (Finset.range (n + 1)).filter Odd, r (j + 1) :=
    (card_subtype_eq_of_degree _ _ hcard Even).trans (card_frameDegree_even n r)
  have hodd : Fintype.card {x // Odd (e x).1} =
      2 * ∑ j ∈ (Finset.range (n + 1)).filter Even, r (j + 1) :=
    (card_subtype_eq_of_degree _ _ hcard Odd).trans (card_frameDegree_odd n r)
  rw [heven, hodd, Nat.mul_div_cancel_left _ two_pos, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero, Complex.cpow_natCast, hT₁₂ a₁₂ w, hT.1 uA u, hber,
    hprod a₁ a₂ a₁₂ ha₁₂, hval₁, hval₂, hval, hmul, Complex.real_smul, Complex.real_smul,
    ← hphase]
  push_cast
  ring

end BVBFV
