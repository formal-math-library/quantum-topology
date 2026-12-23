import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Representation
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The matrices of boundaries and comparisons

For a local system of free modules `R ^ r`, chains of simplices are vectors indexed by pairs of a
simplex and an index.  The boundary becomes the matrix that, for a representation over a field, is
`TriangulationB.twistedBoundary`, and the comparison of two triangulations a chain map of these
matrices that is bijective on homology in the elementary sense.

## Main definitions

* `SpineCalculus.Singular.coordEquiv`, `SpineCalculus.Singular.LocalSystem.boundaryMatrix`,
  `SpineCalculus.Singular.LocalSystem.comparisonMatrix`

## Main results

* `SpineCalculus.Singular.LocalSystem.boundaryMatrix_ofRepresentation`
* `SpineCalculus.Singular.LocalSystem.boundaryMatrix_mul_comparisonMatrix`
* `SpineCalculus.Singular.LocalSystem.comparisonMatrix_surjective`,
  `SpineCalculus.Singular.LocalSystem.comparisonMatrix_injective`
-/

noncomputable section

namespace SpineCalculus.Singular

open SingularSubdivision Matrix

variable {X : Type*} [TopologicalSpace X] {R : Type*} [CommRing R] {r k : ℕ}

/-- Chains of simplices with coefficients in `R ^ r` as vectors. -/
def coordEquiv (R : Type*) [CommRing R] (r : ℕ) (S : Type*) [Finite S] :
    (S →₀ (Fin r → R)) ≃ₗ[R] (S × Fin r → R) :=
  (Finsupp.linearEquivFunOnFinite R (Fin r → R) S).trans (LinearEquiv.curry R R S (Fin r)).symm

/-- The coordinates of a chain. -/
theorem coordEquiv_apply {S : Type*} [Finite S] (c : S →₀ (Fin r → R)) (p : S × Fin r) :
    coordEquiv R r S c p = c p.1 p.2 := rfl

/-- A basis vector is the chain of one simplex and a basis vector. -/
theorem coordEquiv_symm_single {S : Type*} [Finite S] [DecidableEq S] (q : S) (j : Fin r) :
    (coordEquiv R r S).symm (Pi.single (q, j) 1) = Finsupp.single q (Pi.single j 1) := by
  rw [LinearEquiv.symm_apply_eq]
  funext p
  rw [coordEquiv_apply]
  by_cases h : p.1 = q
  · subst h
    by_cases h' : p.2 = j
    · subst h'
      simp
    · simp [h', Prod.ext_iff]
  · simp [Finsupp.single_eq_of_ne h, Prod.ext_iff, h]

/-- The matrix of a linear map between chains with coefficients in `R ^ r`. -/
def chainMatrix {S S' : Type*} [Fintype S] [DecidableEq S] [Finite S']
    (f : (S →₀ (Fin r → R)) →ₗ[R] (S' →₀ (Fin r → R))) : Matrix (S' × Fin r) (S × Fin r) R :=
  LinearMap.toMatrix' ((coordEquiv R r S').toLinearMap ∘ₗ f ∘ₗ
    (coordEquiv R r S).symm.toLinearMap)

/-- The matrix of a map takes the map. -/
theorem chainMatrix_mulVec {S S' : Type*} [Fintype S] [DecidableEq S] [Finite S']
    (f : (S →₀ (Fin r → R)) →ₗ[R] (S' →₀ (Fin r → R))) (c : S →₀ (Fin r → R)) :
    chainMatrix f *ᵥ coordEquiv R r S c = coordEquiv R r S' (f c) := by
  rw [chainMatrix, LinearMap.toMatrix'_mulVec]
  simp

/-- The matrix of a composite is the product. -/
theorem chainMatrix_comp {S S' S'' : Type*} [Fintype S] [DecidableEq S] [Fintype S']
    [DecidableEq S'] [Finite S''] (g : (S' →₀ (Fin r → R)) →ₗ[R] (S'' →₀ (Fin r → R)))
    (f : (S →₀ (Fin r → R)) →ₗ[R] (S' →₀ (Fin r → R))) :
    chainMatrix (g ∘ₗ f) = chainMatrix g * chainMatrix f := by
  rw [chainMatrix, chainMatrix, chainMatrix, ← LinearMap.toMatrix'_comp]
  exact congrArg _ (LinearMap.ext fun x => by simp)

/-- The matrix of a sum is the sum. -/
theorem chainMatrix_add {S S' : Type*} [Fintype S] [DecidableEq S] [Finite S']
    (g f : (S →₀ (Fin r → R)) →ₗ[R] (S' →₀ (Fin r → R))) :
    chainMatrix (g + f) = chainMatrix g + chainMatrix f := by
  rw [chainMatrix, chainMatrix, chainMatrix, ← map_add]
  exact congrArg _ (LinearMap.ext fun x => by simp)

/-- The entries of the matrix of a map. -/
theorem chainMatrix_apply {S S' : Type*} [Fintype S] [DecidableEq S] [Finite S']
    (f : (S →₀ (Fin r → R)) →ₗ[R] (S' →₀ (Fin r → R))) (p : S' × Fin r) (q : S) (j : Fin r) :
    chainMatrix f p (q, j) = f (Finsupp.single q (Pi.single j 1)) p.1 p.2 := by
  rw [chainMatrix, LinearMap.toMatrix'_apply]
  simp [coordEquiv_symm_single, coordEquiv_apply]

/-- Every point lies in a simplex of the whole space. -/
theorem exists_carrier_subset_univ (T : TriangulationB X) :
    ∀ x ∈ (Set.univ : Set X), ∃ t ∈ T.faces, T.carrier t ⊆ Set.univ ∧ x ∈ T.carrier t :=
  fun x _ =>
    let ⟨t, ht, hx⟩ := exists_coords_mem_closedFace T x
    ⟨t, ht, Set.subset_univ _, (mem_carrier_iff T).2 hx⟩

/-- All chains of simplices lie in the whole space. -/
theorem mem_simplicesIn_univ (T : TriangulationB X) (c : T.Simplex k →₀ (Fin r → R)) :
    c ∈ simplicesIn T R (Fin r → R) Set.univ k :=
  fun _ _ => Set.subset_univ _

namespace LocalSystem

variable (ℒ : LocalSystem R (Fin r → R) X) (T T' : TriangulationB X)

/-- The matrix of the boundary of simplices. -/
def boundaryMatrix (n : ℕ) : Matrix (T.Simplex n × Fin r) (T.Simplex (n + 1) × Fin r) R :=
  chainMatrix (ℒ.simplexBdry T n)

/-- The matrix of the comparison of two triangulations. -/
def comparisonMatrix (N n : ℕ) : Matrix (T'.Simplex n × Fin r) (T.Simplex n × Fin r) R :=
  chainMatrix (ℒ.comparison T T' N n)

/-- The boundary matrix takes the boundary. -/
theorem boundaryMatrix_mulVec (n : ℕ) (c : T.Simplex (n + 1) →₀ (Fin r → R)) :
    ℒ.boundaryMatrix T n *ᵥ coordEquiv R r _ c = coordEquiv R r _ (ℒ.simplexBdry T n c) :=
  chainMatrix_mulVec _ c

/-- The comparison matrix takes the comparison. -/
theorem comparisonMatrix_mulVec (N n : ℕ) (c : T.Simplex n →₀ (Fin r → R)) :
    ℒ.comparisonMatrix T T' N n *ᵥ coordEquiv R r _ c =
      coordEquiv R r _ (ℒ.comparison T T' N n c) :=
  chainMatrix_mulVec _ c

/-- The boundary matrices form a complex. -/
theorem boundaryMatrix_mul_boundaryMatrix (n : ℕ) :
    ℒ.boundaryMatrix T n * ℒ.boundaryMatrix T (n + 1) = 0 := by
  rw [boundaryMatrix, boundaryMatrix, ← chainMatrix_comp, chainMatrix, LinearEquiv.map_eq_zero_iff]
  refine LinearMap.ext fun x => ?_
  exact (congrArg (coordEquiv R r _)
    (ℒ.simplexBdry_simplexBdry T ((coordEquiv R r _).symm x))).trans (map_zero _)

variable {T T'} {N : ℕ}

/-- The comparison matrices form a chain map. -/
theorem boundaryMatrix_mul_comparisonMatrix (h : ℒ.IsFineFor T T' N) (n : ℕ) :
    ℒ.boundaryMatrix T' n * ℒ.comparisonMatrix T T' N (n + 1) =
      ℒ.comparisonMatrix T T' N n * ℒ.boundaryMatrix T n := by
  simp only [boundaryMatrix, comparisonMatrix, ← chainMatrix_comp]
  exact congrArg _ (LinearMap.ext (ℒ.simplexBdry_comparison h))

/-- The comparison matrices are onto on homology. -/
theorem comparisonMatrix_surjective (h : ℒ.IsFineFor T T' N) :
    (∀ x : T'.Simplex 0 × Fin r → R, ∃ y w,
      x = ℒ.comparisonMatrix T T' N 0 *ᵥ y + ℒ.boundaryMatrix T' 0 *ᵥ w) ∧
    ∀ i (x : T'.Simplex (i + 1) × Fin r → R), ℒ.boundaryMatrix T' i *ᵥ x = 0 →
      ∃ y w, ℒ.boundaryMatrix T i *ᵥ y = 0 ∧
        x = ℒ.comparisonMatrix T T' N (i + 1) *ᵥ y + ℒ.boundaryMatrix T' (i + 1) *ᵥ w := by
  have key : ∀ {k} {c' : T'.Simplex k →₀ (Fin r → R)}, c' ∈ ℒ.simplexCycles T' k →
      ∃ c ∈ ℒ.simplexCycles T k, ∃ d,
        c' = ℒ.comparison T T' N k c + ℒ.simplexBdry T' k d := fun {k c'} hc' => by
    obtain ⟨c, hc, -, d, -, hd⟩ := ℒ.comparison_surjective h (exists_carrier_subset_univ T)
      (exists_carrier_subset_univ T') hc' (mem_simplicesIn_univ T' c')
    exact ⟨c, hc, d, hd⟩
  constructor
  · intro x
    obtain ⟨x, rfl⟩ := (coordEquiv R r _).surjective x
    obtain ⟨c, -, d, hd⟩ := key (k := 0) (c' := x) trivial
    exact ⟨coordEquiv R r _ c, coordEquiv R r _ d, by
      rw [comparisonMatrix_mulVec, boundaryMatrix_mulVec, ← map_add, ← hd]⟩
  · intro i x hx
    obtain ⟨x, rfl⟩ := (coordEquiv R r _).surjective x
    rw [boundaryMatrix_mulVec, LinearEquiv.map_eq_zero_iff] at hx
    obtain ⟨c, hc, d, hd⟩ := key (k := i + 1) (c' := x) hx
    refine ⟨coordEquiv R r _ c, coordEquiv R r _ d, ?_, by
      rw [comparisonMatrix_mulVec, boundaryMatrix_mulVec, ← map_add, ← hd]⟩
    rw [boundaryMatrix_mulVec, LinearMap.mem_ker.1 hc, map_zero]

/-- The comparison matrices are one to one on homology. -/
theorem comparisonMatrix_injective (h : ℒ.IsFineFor T T' N) :
    (∀ y : T.Simplex 0 × Fin r → R,
      (∃ w, ℒ.comparisonMatrix T T' N 0 *ᵥ y = ℒ.boundaryMatrix T' 0 *ᵥ w) →
        ∃ v, y = ℒ.boundaryMatrix T 0 *ᵥ v) ∧
    ∀ i (y : T.Simplex (i + 1) × Fin r → R), ℒ.boundaryMatrix T i *ᵥ y = 0 →
      (∃ w, ℒ.comparisonMatrix T T' N (i + 1) *ᵥ y = ℒ.boundaryMatrix T' (i + 1) *ᵥ w) →
        ∃ v, y = ℒ.boundaryMatrix T (i + 1) *ᵥ v := by
  have key : ∀ {k} {c : T.Simplex k →₀ (Fin r → R)}, c ∈ ℒ.simplexCycles T k →
      ∀ {d}, ℒ.comparison T T' N k c = ℒ.simplexBdry T' k d →
        ∃ d', ℒ.simplexBdry T k d' = c := fun {k c} hc {d} hd => by
    obtain ⟨d', -, hd'⟩ := ℒ.comparison_injective h (exists_carrier_subset_univ T)
      (exists_carrier_subset_univ T') hc (mem_simplicesIn_univ T c) (mem_simplicesIn_univ T' d) hd
    exact ⟨d', hd'⟩
  constructor
  · rintro y ⟨w, hw⟩
    obtain ⟨y, rfl⟩ := (coordEquiv R r _).surjective y
    obtain ⟨w, rfl⟩ := (coordEquiv R r _).surjective w
    rw [comparisonMatrix_mulVec, boundaryMatrix_mulVec] at hw
    obtain ⟨d', hd'⟩ := key (k := 0) (c := y) trivial ((coordEquiv R r _).injective hw)
    exact ⟨coordEquiv R r _ d', by rw [boundaryMatrix_mulVec, hd']⟩
  · rintro i y hy ⟨w, hw⟩
    obtain ⟨y, rfl⟩ := (coordEquiv R r _).surjective y
    obtain ⟨w, rfl⟩ := (coordEquiv R r _).surjective w
    rw [boundaryMatrix_mulVec, LinearEquiv.map_eq_zero_iff] at hy
    rw [comparisonMatrix_mulVec, boundaryMatrix_mulVec] at hw
    obtain ⟨d', hd'⟩ := key (k := i + 1) (c := y) hy ((coordEquiv R r _).injective hw)
    exact ⟨coordEquiv R r _ d', by rw [boundaryMatrix_mulVec, hd']⟩

variable (T) {F : Type*} [Field F] {x₀ : X} (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F)

/-- For a representation over a field the boundary matrices are the twisted boundary matrices. -/
theorem boundaryMatrix_ofRepresentation (n : ℕ) :
    (ofRepresentation γ ρ).boundaryMatrix T n = T.twistedBoundary ρ γ n := by
  ext p ⟨q, j⟩
  rw [boundaryMatrix, chainMatrix_apply]
  rw [← sum_twistedBoundary γ T ρ n q (Pi.single j 1) p]
  simp [Pi.single_apply]

end LocalSystem

end SpineCalculus.Singular
