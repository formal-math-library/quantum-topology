/-
An equivalence with the grid complex normalises the gradings.
-/
import Canon.Lemmas.FloerAnalysis.ALG.VHomology
import Canon.Lemmas.FloerAnalysis.LINK.HatEntries
import Canon.Lemmas.FloerAnalysis.LINK.HatSymmetry
import Canon.Lemmas.FloerAnalysis.LINK.HatTransfer
import Canon.Lemmas.FloerAnalysis.LINK.TopTransfer

/-!
# Gradings for which `CF⁻` is the grid complex

Let a diagram of a link have one pair of basepoints on every component and gradings that change
along the classes by the Maslov index and the multiplicities.  If with them `CF⁻` is
quasi-isomorphic as a filtered complex to the grid complex of a presentation, they are the
normalised gradings: the top class has degree zero and hat homology is symmetric (Manolescu,
Ozsváth and Sarkar, Theorem 1.1).

## Main results

* `FloerAnalysis.Link.isGrading_of_filteredQuasiIsomorphic`: the gradings are normalised.
-/

open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l n : ℕ} {a b : Fin d → Set S} {w z : Fin l → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  [Finite ↥(torus a ∩ torus b)]
  {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin l → ℚ}

/-- The levels indexed by the components of the grid diagram make the same filtered complex. -/
theorem isFilteredComplex_alexanderLevel_comp {Γ : Type} {ι : Type} [DecidableEq ι]
    (c : Fin l ≃ ι) {M : Γ → ℤ} {A : Γ → Fin l → ℚ}
    {δ : (Γ →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (Γ →₀ MvPolynomial (Fin l) (ZMod 2))}
    (h : Grid.IsFilteredComplex (fun i : Fin l => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) δ) :
    Grid.IsFilteredComplex (fun i : Fin l => Pi.single (c i) (1 : ℚ)) (maslovPiece M)
      (fun s => alexanderLevel id A fun i => s (c i)) δ where
  weight_nonneg _ := Pi.single_nonneg.2 zero_le_one
  grade_isInternal := h.grade_isInternal
  C_smul_mem_grade := h.C_smul_mem_grade
  X_smul_mem_grade := h.X_smul_mem_grade
  level_mono s t hst := h.level_mono _ _ fun i => hst (c i)
  X_smul_mem_level i s v hv := by
    have h1 := h.X_smul_mem_level i _ v hv
    rwa [show (fun k => (s - Pi.single (c i) (1 : ℚ) : ι → ℚ) (c k)) =
      (fun k => s (c k)) - Pi.single i 1 from funext fun k => by
        simp [Pi.single_apply, c.injective.eq_iff]]
  exists_level_eq_top := by
    obtain ⟨s₀, hs₀⟩ := h.exists_level_eq_top
    exact ⟨fun j => s₀ (c.symm j), fun s hs => hs₀ _ fun i => by simpa using hs (c i)⟩
  level_le_iSup_inf_grade s := h.level_le_iSup_inf_grade _
  d_mem_level s := h.d_mem_level _
  d_mem_grade := h.d_mem_grade
  d_comp_d := h.d_comp_d

variable (hM : ∀ (x y : ↥(torus a ∩ torus b))
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
    (nw : Fin l → ℤ),
    HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ →
    (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
      M x - M y = maslovDifference μ nw)
  (hA : ∀ (x y : ↥(torus a ∩ torus b))
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (j : Fin l)
    (nw nz : Fin l → ℤ),
    (∀ i, id i = j → HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
    (∀ i, id i = j → HasClassMultiplicity SymmetricProductSpace.mk a b (z i) φ (nz i)) →
      A x j - A y j = alexanderDifference id nw nz j)
  (hz : ∀ i, z i ∈ offCurves a b)
  (hY : Grid.IsFilteredComplex (fun i : Fin l => Pi.single i (1 : ℚ)) (maslovPiece M)
    (alexanderLevel id A) (minusDifferential a b w J))
  {G : _root_.Grid.Diagram n} {start : Fin l → Fin n}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
  (hG : G.PresentsAt start K)
  (h : letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
    Grid.FilteredQuasiIsomorphic (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
      (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
      (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
        (MvPolynomial (Fin l) (ZMod 2)))
      ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
        (MvPolynomial (Fin l) (ZMod 2)))
      (maslovPiece M) (fun s => alexanderLevel id A fun i => s (G.comp (start i)))
      (minusDifferential a b w J))

include hM hA hz hY hG h in
/-- The hat homology of the diagram is hat grid homology. -/
theorem nonempty_hatHomology_linearEquiv_gridHomology (e : ℤ) (s : G.Component → ℚ) :
    Nonempty (hatLinkHomology.model SymmetricProductSpace.mk a b w z J M A e
        (fun i => s (G.comp (start i))) ≃ₗ[ZMod 2]
      G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image start) e s) :=
  nonempty_bigradedHomology_linearEquiv_gridHomology G start hG.bijective M A _
    (hatFloerDifferential_eq_ite_constantCoeff hM hA hz)
    (isFilteredComplex_alexanderLevel_comp (Equiv.ofBijective _ hG.bijective) hY) h e s

include hM hA hz hY hG h in
/-- **The gradings are normalised**: gradings of a diagram of a link for which `CF⁻` is
quasi-isomorphic as a filtered complex to the grid complex are its gradings. -/
theorem isGrading_of_filteredQuasiIsomorphic (hl : 1 ≤ l) : IsGrading a b w z J id M A := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 :=
    ⟨n - 2, (Nat.sub_add_cancel (_root_.Grid.Diagram.two_le_of_column G (start ⟨0, hl⟩))).symm⟩
  obtain ⟨htop, hle⟩ := exists_top_class_and_bounds G start
    (isFilteredComplex_alexanderLevel_comp (Equiv.ofBijective _ hG.bijective) hY) h
  refine ⟨hM, hA, htop, hle, fun t => ?_⟩
  set c : Fin l ≃ G.Component := Equiv.ofBijective _ hG.bijective with hc
  have himage : Finset.univ.image (start ∘ c.symm) = Finset.univ.image start := by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  have htot : ∀ s : G.Component → ℚ, ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
      (hatLinkHomology.model SymmetricProductSpace.mk a b w z J M A e fun i => s (c i)) =
        hatTotal G (start ∘ c.symm) s := fun s => by
    unfold hatTotal
    rw [himage]
    exact finsum_congr fun e => LinearEquiv.finrank_eq
      (nonempty_hatHomology_linearEquiv_gridHomology hM hA hz hY hG h e s).some
  have h1 := htot fun j => t (c.symm j)
  have h2 := htot (-fun j => t (c.symm j))
  rw [show (fun i => t (c.symm (c i))) = t from funext fun i => by simp] at h1
  rw [show (fun i => (-fun j => t (c.symm j)) (c i)) = alexanderReflection id t from
    funext fun i => by simp [alexanderReflection, Finset.filter_eq']] at h2
  exact h1.trans (((hatTotal_neg G (start ∘ c.symm) (fun j => c.apply_symm_apply j) hG c.symm
    (fun i => c.symm_apply_apply i) fun j => t (c.symm j)).symm).trans h2.symm)

end FloerAnalysis.Link
