/-
An equivalence with the grid complex normalises the gradings, with any number of pairs.
-/
import Canon.Lemmas.ComparisonTheorems.LinkGrading.HatEntries
import Canon.Lemmas.ComparisonTheorems.LinkGrading.HatSymmetry
import Canon.Lemmas.ComparisonTheorems.LinkGrading.HatTransfer
import Canon.Lemmas.FloerAnalysis.LINK.TopTransfer

/-!
# Gradings for which `CF⁻` is the grid complex, with several pairs on a component

Let a diagram of a link have `k_j ≥ 1` pairs of basepoints on the component `j` and gradings that
change along the classes by the Maslov index and the multiplicities.  If with them `CF⁻` is
quasi-isomorphic as a filtered complex to the grid complex of a presentation, the variables acting
as those of distinct columns, they are the normalised gradings: the top class has degree zero, and
hat homology has the same total dimension at `s` and at `-s - (k_j - 1)_j`.

## Main results

* `ComparisonTheorems.LinkGrading.nonempty_hatHomology_linearEquiv_gridHomology`: the hat homology of the
  diagram is grid homology with the variables of the columns zero.
* `ComparisonTheorems.LinkGrading.isGrading_of_filteredQuasiIsomorphic`: the gradings are normalised.
-/

open HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.LinkGrading

/-- The levels indexed by other names of the components make the same filtered complex. -/
theorem isFilteredComplex_alexanderLevel_comp {Γ : Type} {ι : Type} [DecidableEq ι] {k r : ℕ}
    {comp : Fin k → Fin r} (c : Fin r ≃ ι) {M : Γ → ℤ} {A : Γ → Fin r → ℚ}
    {δ : (Γ →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
      (Γ →₀ MvPolynomial (Fin k) (ZMod 2))}
    (h : Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) δ) :
    Grid.IsFilteredComplex (fun i : Fin k => Pi.single (c (comp i)) (1 : ℚ)) (maslovPiece M)
      (fun s => alexanderLevel comp A fun j => s (c j)) δ where
  weight_nonneg _ := Pi.single_nonneg.2 zero_le_one
  grade_isInternal := h.grade_isInternal
  C_smul_mem_grade := h.C_smul_mem_grade
  X_smul_mem_grade := h.X_smul_mem_grade
  level_mono s t hst := h.level_mono _ _ fun j => hst (c j)
  X_smul_mem_level i s v hv := by
    have h1 := h.X_smul_mem_level i _ v hv
    rwa [show (fun j => (s - Pi.single (c (comp i)) (1 : ℚ) : ι → ℚ) (c j)) =
      (fun j => s (c j)) - Pi.single (comp i) 1 from funext fun j => by
        simp [Pi.single_apply, c.injective.eq_iff]]
  exists_level_eq_top := by
    obtain ⟨s₀, hs₀⟩ := h.exists_level_eq_top
    exact ⟨fun j => s₀ (c.symm j), fun s hs => hs₀ _ fun i => by simpa using hs (c i)⟩
  level_le_iSup_inf_grade s := h.level_le_iSup_inf_grade _
  d_mem_level s := h.d_mem_level _
  d_mem_grade := h.d_mem_grade
  d_comp_d := h.d_comp_d

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k r n : ℕ} {a b : Fin d → Set S} {w z : Fin k → S} {comp : Fin k → Fin r}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  [Finite ↥(torus a ∩ torus b)]
  {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin r → ℚ}
  (hM : ∀ (x y : ↥(torus a ∩ torus b))
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
    (nw : Fin k → ℤ),
    HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ →
    (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
      M x - M y = maslovDifference μ nw)
  (hA : ∀ (x y : ↥(torus a ∩ torus b))
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (j : Fin r)
    (nw nz : Fin k → ℤ),
    (∀ i, comp i = j → HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
    (∀ i, comp i = j → HasClassMultiplicity SymmetricProductSpace.mk a b (z i) φ (nz i)) →
      A x j - A y j = alexanderDifference comp nw nz j)
  (hz : ∀ i, z i ∈ offCurves a b)
  (hpos : ∀ (x y : ↥(torus a ∩ torus b))
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y),
    (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) (x : SymmetricProductSpace S d) y
      φ).Nonempty →
    ∀ i, ∃ n, 0 ≤ n ∧ HasClassMultiplicity SymmetricProductSpace.mk a b (z i) φ n)
  (hY : Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
    (alexanderLevel comp A) (minusDifferential a b w J))
  {G : _root_.Grid.Diagram n} {start : Fin r → Fin n}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r}
  (hG : G.PresentsAt start K) {u : Fin k → Fin n} (hu : Function.Injective u)
  (hcomp : ∀ i, G.comp (u i) = G.comp (start (comp i)))
  (h : letI := (MvPolynomial.rename u : MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
    Grid.FilteredQuasiIsomorphic (fun i : Fin k => Pi.single (G.comp (u i)) (1 : ℚ))
      (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
      (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
        (MvPolynomial (Fin k) (ZMod 2)))
      ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
        (MvPolynomial (Fin k) (ZMod 2)))
      (maslovPiece M) (fun s => alexanderLevel comp A fun j => s (G.comp (start j)))
      (minusDifferential a b w J))

omit [Finite ↥(torus a ∩ torus b)] in
include hY hG hcomp in
/-- The minus complex with the levels indexed by the components of the grid diagram. -/
theorem isFilteredComplex_minusDifferential_grid :
    Grid.IsFilteredComplex (fun i : Fin k => Pi.single (G.comp (u i)) (1 : ℚ)) (maslovPiece M)
      (fun s => alexanderLevel comp A fun j => s (G.comp (start j)))
      (minusDifferential a b w J) := by
  have h1 := isFilteredComplex_alexanderLevel_comp (Equiv.ofBijective _ hG.bijective) hY
  simp only [hcomp]
  exact h1

include hM hA hz hpos hY hG hu hcomp h in
/-- **The hat homology of the diagram** is the grid homology with the variables of the chosen
columns zero. -/
theorem nonempty_hatHomology_linearEquiv_gridHomology (e : ℤ) (s : G.Component → ℚ) :
    Nonempty (hatLinkHomology.model SymmetricProductSpace.mk a b w z J M A e
        (fun j => s (G.comp (start j))) ≃ₗ[ZMod 2]
      G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) e s) :=
  nonempty_bigradedHomology_linearEquiv_gridHomology G (Equiv.ofBijective _ hG.bijective) M A hu
    (fun i => (hcomp i).symm) _ (hatFloerDifferential_eq_ite_constantCoeff hM hA hz hpos)
    (isFilteredComplex_minusDifferential_grid hY hG hcomp) h e s

include hM hA hz hpos hY hG hu hcomp h in
/-- **The gradings are normalised**: gradings of a diagram of a link for which `CF⁻` is
quasi-isomorphic as a filtered complex to the grid complex are its gradings. -/
theorem isGrading_of_filteredQuasiIsomorphic (hsurj : Function.Surjective comp) (hk : 1 ≤ k) :
    IsGrading a b w z J comp M A := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 :=
    ⟨n - 2, (Nat.sub_add_cancel (_root_.Grid.Diagram.two_le_of_column G (u ⟨0, hk⟩))).symm⟩
  obtain ⟨htop, hle⟩ := Link.exists_top_class_and_bounds G u
    (isFilteredComplex_minusDifferential_grid hY hG hcomp) h
  refine ⟨hM, hA, htop, hle, fun t => ?_⟩
  set c : Fin r ≃ G.Component := Equiv.ofBijective _ hG.bijective with hc
  have hci : ∀ i, c (comp i) = G.comp (u i) := fun i => (hcomp i).symm
  have htot : ∀ s : G.Component → ℚ, ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
      (hatLinkHomology.model SymmetricProductSpace.mk a b w z J M A e fun j => s (c j)) =
        markedTotal G (Finset.univ.image u) s := fun s =>
    finsum_congr fun e => LinearEquiv.finrank_eq
      (nonempty_hatHomology_linearEquiv_gridHomology hM hA hz hpos hY hG hu hcomp h e s).some
  have hcard : ∀ j, ((Finset.univ.image u).filter fun i => G.comp i = c j).card =
      (Finset.univ.filter fun i => comp i = j).card := fun j => by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hu]
    simp only [← hci, c.injective.eq_iff]
  have h1 := htot fun x => t (c.symm x)
  have h2 := htot fun x => -t (c.symm x) -
    ((((Finset.univ.image u).filter fun i => G.comp i = x).card : ℚ) - 1)
  rw [show (fun j => t (c.symm (c j))) = t from funext fun j => by rw [c.symm_apply_apply]] at h1
  rw [show (fun j => -t (c.symm (c j)) -
      ((((Finset.univ.image u).filter fun i => G.comp i = c j).card : ℚ) - 1)) =
        alexanderReflection comp t from funext fun j => by
      rw [c.symm_apply_apply, hcard, alexanderReflection]] at h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine (markedTotal_reflect G (fun x => ?_) hG fun x => t (c.symm x)).symm
  obtain ⟨i, hi⟩ := hsurj (c.symm x)
  exact ⟨u i, Finset.mem_image_of_mem u (Finset.mem_univ i), by
    rw [← hci, hi, c.apply_symm_apply]⟩

end ComparisonTheorems.LinkGrading
