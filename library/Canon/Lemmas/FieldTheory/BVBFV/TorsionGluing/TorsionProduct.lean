/-
The relative torsions multiply along the sequence of a gluing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.Sequence
import Canon.Lemmas.FieldTheory.BVBFV.PeriodsAgree
import Canon.Lemmas.Triangulation.TorsionGluing

/-!
# The relative torsions multiply

In bases of the cohomologies adapted to the sequence of a gluing the squared torsion of the glued
manifold is the product of those of the pieces (`BVBFV.IsGluingSequence.torsion_eq_mul`).
-/

open scoped Manifold ContDiff
open Manifold Manifold.DeRhamPeriods AlgebraicTopology Module
open Gauge.IsReidemeisterTorsion (faces)

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- The integral cohomology of `(M, ∂₁M)` is finitely generated and vanishes in high degrees. -/
theorem IsRelativeTorsion.exists_subsingleton_finite {P : PolarisedManifold n} {k : ℕ → ℕ}
    {h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)} {t : ℝ} (ht : IsRelativeTorsion P h t) :
    ∃ N, (∀ q, N ≤ q → Subsingleton (relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q)) ∧
      ∀ q, Module.Finite ℤ (relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q) := by
  obtain ⟨T, Z, -, hcov, -⟩ := ht
  have hR := outsideUnion_relativeFaces hcov
  refine ⟨T.numVertices, fun q hq => ?_, fun q => ?_⟩
  · rw [← hR]
    exact T.subsingleton_relativeCohomology (relativeFaces_subset T) (relativeFaces_up T) hq
  · rw [← hR]
    exact T.finite_relativeCohomology (relativeFaces_subset T) (relativeFaces_up T) q

/-- The torsion in a basis with any finite index. -/
theorem IsRelativeTorsion.exists_sq_eq_prod_reindex {P : PolarisedManifold n} {k : ℕ → ℕ}
    {ι : ℕ → Type} [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)]
    (h : ∀ p, Basis (ι p) ℝ (P.cohomologyA p)) (e : ∀ p, ι p ≃ Fin (k p)) {t : ℝ}
    (ht : IsRelativeTorsion P (fun p => (h p).reindex (e p)) t) :
    ∃ (bH : ∀ q, Basis (ι q) ℤ (relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q ⧸
        Submodule.torsion ℤ (relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q)))
      (c : ∀ q, ι q → relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q) (N₀ : ℕ),
      (∀ q i, (Submodule.torsion ℤ _).mkQ (c q i) = bH q i) ∧
      (∀ q, latticeVolume (basisCoordinates ((h q).map (periodEquivA P q))) (c q) ≠ 0) ∧
      ∀ N, N₀ ≤ N → t ^ 2 = ∏ q ∈ Finset.range N,
        latticeVolume (basisCoordinates ((h q).map (periodEquivA P q))) (c q) ^ ((-1 : ℤ) ^ q) := by
  obtain ⟨hex, N₀, hN⟩ := ht.exists_sq_eq_prod fun _ hT _ => periodsAgree hT
  choose bH c hc hne using hex
  have hvol : ∀ q, latticeVolume (basisCoordinates ((h q).map (periodEquivA P q))) (c q ∘ e q) =
      latticeVolume (basisCoordinates (realBasisA P ((h q).reindex (e q)))) (c q) := fun q => by
    have hu : basisCoordinates ((h q).map (periodEquivA P q)) =
        LinearMap.funLeft ℤ ℝ (e q) ∘ₗ basisCoordinates (realBasisA P ((h q).reindex (e q))) := by
      refine LinearMap.ext fun x => funext fun i => ?_
      simp [basisCoordinates, realBasisA, LinearMap.funLeft_apply]
    rw [hu, latticeVolume_funLeft (e q)]
  refine ⟨fun q => (bH q).reindex (e q).symm, fun q => c q ∘ e q, N₀, fun q i => ?_,
    fun q => ?_, fun N hN' => ?_⟩
  · rw [Basis.reindex_apply, Equiv.symm_symm]
    exact hc q _
  · rw [hvol]; exact hne q
  · rw [hN N hN' bH c hc]
    exact Finset.prod_congr rfl fun q _ => by rw [hvol]

/-- Coordinates of corresponding classes in adapted bases. -/
theorem repr_inl_of_adapted {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] {ι κ μ : Type*} (f : X →ₗ[ℝ] Y) (bX : Basis (ι ⊕ κ) ℝ X)
    (bY : Basis (κ ⊕ μ) ℝ Y) (h0 : ∀ i, f (bX (.inl i)) = 0)
    (h1 : ∀ j, f (bX (.inr j)) = bY (.inl j)) (x : X) (j : κ) :
    bY.repr (f x) (.inl j) = bX.repr x (.inr j) := by
  refine LinearMap.congr_fun (bX.ext (f₁ := bY.coord (.inl j) ∘ₗ f) (f₂ := bX.coord (.inr j))
    fun z => ?_) x
  rcases z with i | l
  · simp [h0]
  · rcases eq_or_ne l j with rfl | hlj <;> simp [*]

variable {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {a : ∀ q, relativeCohomology ℤ P₂.M ℤ (P₂.incl '' P₂.aPart) q →ₗ[ℤ]
    relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q}
  {b : ∀ q, relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q →ₗ[ℤ]
    relativeCohomology ℤ P₁.M ℤ (P₁.incl '' P₁.aPart) q}
  {δ : ∀ q, relativeCohomology ℤ P₁.M ℤ (P₁.incl '' P₁.aPart) q →ₗ[ℤ]
    relativeCohomology ℤ P₂.M ℤ (P₂.incl '' P₂.aPart) (q + 1)}
  {aR : ∀ q, P₂.cohomologyA q →ₗ[ℝ] P.cohomologyA q}
  {bR : ∀ q, P.cohomologyA q →ₗ[ℝ] P₁.cohomologyA q}
  {δR : ∀ q, P₁.cohomologyA q →ₗ[ℝ] P₂.cohomologyA (q + 1)}

/-- **The relative torsions multiply** in bases adapted to the sequence of a gluing. -/
theorem IsGluingSequence.torsion_eq_mul (hG : IsGluingSequence G a b δ aR bR δR) {r s t : ℕ → ℕ}
    (hr : r 0 = 0) (bA : ∀ q, Basis (Fin (r q) ⊕ Fin (s q)) ℝ (P₂.cohomologyA q))
    (bB : ∀ q, Basis (Fin (s q) ⊕ Fin (t q)) ℝ (P.cohomologyA q))
    (bC : ∀ q, Basis (Fin (t q) ⊕ Fin (r (q + 1))) ℝ (P₁.cohomologyA q))
    (ha₀ : ∀ q i, aR q (bA q (.inl i)) = 0) (ha : ∀ q i, aR q (bA q (.inr i)) = bB q (.inl i))
    (hb₀ : ∀ q i, bR q (bB q (.inl i)) = 0) (hb : ∀ q i, bR q (bB q (.inr i)) = bC q (.inl i))
    (hd₀ : ∀ q i, δR q (bC q (.inl i)) = 0)
    (hd : ∀ q i, δR q (bC q (.inr i)) = bA (q + 1) (.inl i))
    {k₁ k₂ k : ℕ → ℕ} (eC : ∀ q, Fin (t q) ⊕ Fin (r (q + 1)) ≃ Fin (k₁ q))
    (eA : ∀ q, Fin (r q) ⊕ Fin (s q) ≃ Fin (k₂ q)) (eB : ∀ q, Fin (s q) ⊕ Fin (t q) ≃ Fin (k q))
    {t₁ t₂ t₀ : ℝ} (ht₁ : IsRelativeTorsion P₁ (fun q => (bC q).reindex (eC q)) t₁)
    (ht₂ : IsRelativeTorsion P₂ (fun q => (bA q).reindex (eA q)) t₂)
    (ht₀ : IsRelativeTorsion P (fun q => (bB q).reindex (eB q)) t₀) :
    t₀ = t₁ * t₂ := by
  classical
  obtain ⟨N₁, -, hf₁⟩ := ht₁.exists_subsingleton_finite
  obtain ⟨N₂, hs₂, hf₂⟩ := ht₂.exists_subsingleton_finite
  obtain ⟨N₀, -, hf₀⟩ := ht₀.exists_subsingleton_finite
  obtain ⟨bHA, cA, MA, hcA, hneA, hvA⟩ := IsRelativeTorsion.exists_sq_eq_prod_reindex bA eA ht₂
  obtain ⟨bHB, cB, MB, hcB, hneB, hvB⟩ := IsRelativeTorsion.exists_sq_eq_prod_reindex bB eB ht₀
  obtain ⟨bHC, cC, MC, hcC, -, hvC⟩ := IsRelativeTorsion.exists_sq_eq_prod_reindex bC eC ht₁
  set N := N₂ + MA + MB + MC with hN
  have key := prod_latticeVolume_of_exact hG.injective hG.exact_glued hG.exact_fst hG.exact_snd hr
    (uA := fun q => basisCoordinates ((bA q).map (periodEquivA P₂ q)))
    (uB := fun q => basisCoordinates ((bB q).map (periodEquivA P q)))
    (uC := fun q => basisCoordinates ((bC q).map (periodEquivA P₁ q)))
    (fun q x i => by
      simp [basisCoordinates, hG.realClass_extension,
        repr_inl_of_adapted (aR q) (bA q) (bB q) (ha₀ q) (ha q)])
    (fun q x i => by
      simp [basisCoordinates, hG.realClass_restriction,
        repr_inl_of_adapted (bR q) (bB q) (bC q) (hb₀ q) (hb q)])
    (fun q x i => by
      simp [basisCoordinates, hG.realClass_connecting,
        repr_inl_of_adapted (δR q) (bC q) (bA (q + 1)) (hd₀ q) (hd q)])
    bHA bHB bHC hcA hcB hcC (fun q => ⟨hneA q, hneB q⟩) (hs₂ N (by omega))
  rw [Finset.prod_congr rfl fun q _ => show (_ / _) ^ ((-1 : ℤ) ^ q) = _ by
    rw [div_zpow, mul_zpow], Finset.prod_div_distrib, Finset.prod_mul_distrib,
    ← hvA N (by omega), ← hvB N (by omega), ← hvC N (by omega)] at key
  refine (pow_left_inj₀ ht₀.pos.le (mul_nonneg ht₁.pos.le ht₂.pos.le) two_ne_zero).1 ?_
  rw [mul_pow, mul_comm, eq_comm]
  exact eq_of_div_eq_one key

end BVBFV
