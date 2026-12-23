import Canon.Bridge.Proofs.Jacobi.Trivalent
import Canon.Lemmas.Jacobi.BaseChange
import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Other.Proofs.Lemmas.FiniteType.BaseChange.Injective

/-!
# Formal series of trivalent graphs and their parts in the other part of the library

A formal series of trivalent graphs of this library is given, degree by degree, by elements of
the space of trivalent graphs of the other part of the library. Its terms of degree below `N` are encoded by
their sum there, and this encoding loses exactly the series whose terms all have degree at
least `N`.

## Main definitions and results

* `Jacobi.Space.Completed.ofTrivalentParts`: the series with given parts.
* `Jacobi.Space.Completed.ofTrivalent`: the series of the parts of one combination of graphs.
* `Jacobi.Space.Completed.trivalentPartialSum`: the sum of the terms of degree below `N`.
* `Jacobi.Space.Completed.ofTrivalent_trivalentPartialSum_sub_mem`: it determines the series
  modulo the degrees at least `N`.
-/

noncomputable section

open Canon.FiniteType

namespace Jacobi.Space

variable {R : Type} [CommRing R]

/-- Extension of the coefficients from a field loses nothing on trivalent graphs. -/
theorem baseChange_empty_injective {K S : Type} [Field K] [CommRing S] [Nontrivial S]
    (φ : K →+* S) : Function.Injective (baseChange φ Empty : Space K Empty → Space S Empty) := by
  intro x y h
  refine (trivalentEquiv K).injective (JacobiModule.mapCoeff_injective φ ?_)
  rw [← trivalentEquiv_baseChange, ← trivalentEquiv_baseChange, h]

namespace Completed

/-- The extension of the coefficients of a series, term by term. -/
theorem component_baseChange {S : Type} [CommRing S] (φ : R →+* S) (d : ℕ) (x : Completed R) :
    GradedCompletion.component (degreePart S) d (Completed.baseChange φ x) =
      Space.baseChange φ Empty (GradedCompletion.component (degreePart R) d x) := by
  rw [GradedCompletion.component_apply, GradedCompletion.component_apply]
  exact PowerSeries.coeff_mk d fun e =>
    Space.baseChange φ Empty (PowerSeries.coeff e (x : PowerSeries (Space R Empty)))

/-- A term of a series is its own part of that degree. -/
theorem vertexProj_component (d : ℕ) (x : Completed R) :
    vertexProj R Empty (2 * d) (GradedCompletion.component (degreePart R) d x) =
      GradedCompletion.component (degreePart R) d x :=
  vertexProj_of_mem R (2 * d) (x.2 d)

/-- A term of a series has no part of another degree. -/
theorem vertexProj_component_ne {d e : ℕ} (h : d ≠ e) (x : Completed R) :
    vertexProj R Empty (2 * e) (GradedCompletion.component (degreePart R) d x) = 0 :=
  vertexProj_of_mem_ne R (by omega) (x.2 d)

/-- The series whose term of degree `d` is the part of degree `d` of `z d`, linearly in `z`. -/
def ofTrivalentParts : (ℕ → TrivalentSpace R) →ₗ[R] Completed R where
  toFun z := GradedCompletion.mk (degreePart R) fun d =>
    ⟨vertexProj R Empty (2 * d) ((trivalentEquiv R).symm (z d)), vertexProj_mem R _ _⟩
  map_add' z z' := GradedCompletion.ext fun d => by
    rw [map_add, GradedCompletion.component_mk, GradedCompletion.component_mk,
      GradedCompletion.component_mk]
    simp only [Pi.add_apply, map_add]
  map_smul' r z := GradedCompletion.ext fun d => by
    rw [map_smul, GradedCompletion.component_mk, GradedCompletion.component_mk]
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

theorem component_ofTrivalentParts (z : ℕ → TrivalentSpace R) (d : ℕ) :
    GradedCompletion.component (degreePart R) d (ofTrivalentParts z) =
      vertexProj R Empty (2 * d) ((trivalentEquiv R).symm (z d)) :=
  GradedCompletion.component_mk _ d

/-- Parts that are pure of their degree are the terms of their series. -/
theorem trivalentEquiv_component_ofTrivalentParts (z : ℕ → TrivalentSpace R) (d : ℕ)
    (h : TrivalentSpace.degreeProj R d (z d) = z d) :
    trivalentEquiv R (GradedCompletion.component (degreePart R) d (ofTrivalentParts z)) = z d := by
  rw [component_ofTrivalentParts, ← degreeProj_trivalentEquiv, AlgEquiv.apply_symm_apply, h]

/-- The series of the homogeneous parts of a combination of trivalent graphs. -/
def ofTrivalent : TrivalentSpace R →ₗ[R] Completed R :=
  ofTrivalentParts ∘ₗ LinearMap.pi fun _ => LinearMap.id

theorem component_ofTrivalent (y : TrivalentSpace R) (d : ℕ) :
    GradedCompletion.component (degreePart R) d (ofTrivalent y) =
      vertexProj R Empty (2 * d) ((trivalentEquiv R).symm y) :=
  component_ofTrivalentParts _ d

/-- The sum of the terms of degree below `N` of a series, in the other part of the library. -/
def trivalentPartialSum (N : ℕ) : Completed R →ₗ[R] TrivalentSpace R :=
  ∑ j ∈ Finset.range N,
    (trivalentEquiv R).toLinearMap ∘ₗ GradedCompletion.component (degreePart R) j

theorem trivalentPartialSum_apply (N : ℕ) (x : Completed R) :
    trivalentPartialSum N x =
      ∑ j ∈ Finset.range N,
        trivalentEquiv R (GradedCompletion.component (degreePart R) j x) := by
  simp [trivalentPartialSum, LinearMap.sum_apply]

/-- The series of the sum of the terms of degree below `N` agrees with the series in those
degrees. -/
theorem ofTrivalent_trivalentPartialSum_sub_mem (N : ℕ) (x : Completed R) :
    ofTrivalent (trivalentPartialSum N x) - x ∈
      GradedCompletion.degreeGE (degreePart R) N := by
  refine GradedCompletion.mem_degreeGE.2 fun d hd => ?_
  rw [map_sub, component_ofTrivalent, trivalentPartialSum_apply, map_sum, map_sum,
    Finset.sum_eq_single d, AlgEquiv.symm_apply_apply, vertexProj_component, sub_self]
  · intro j _ hj
    rw [AlgEquiv.symm_apply_apply, vertexProj_component_ne hj]
  · intro h
    exact absurd (Finset.mem_range.2 hd) h

/-- A series without terms of degree below `N` has zero sum of such terms. -/
theorem degreeGE_le_ker_trivalentPartialSum (N : ℕ) :
    GradedCompletion.degreeGE (degreePart R) N ≤
      LinearMap.ker (trivalentPartialSum (R := R) N) := by
  intro x hx
  rw [LinearMap.mem_ker, trivalentPartialSum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [GradedCompletion.mem_degreeGE.1 hx j (Finset.mem_range.1 hj), map_zero]

/-- A linear map out of the quotient by the degrees at least `N` is computed on the sum of the
terms of degree below `N`. -/
theorem comp_mkQ_eq_comp_trivalentPartialSum {M : Type*} [AddCommGroup M] [Module R M] (N : ℕ)
    (f : Completed R ⧸ GradedCompletion.degreeGE (degreePart R) N →ₗ[R] M) :
    f ∘ₗ (GradedCompletion.degreeGE (degreePart R) N).mkQ =
      (f ∘ₗ (GradedCompletion.degreeGE (degreePart R) N).mkQ ∘ₗ ofTrivalent) ∘ₗ
        trivalentPartialSum N := by
  refine LinearMap.ext fun x => congrArg f ?_
  exact ((Submodule.Quotient.eq _).2 (ofTrivalent_trivalentPartialSum_sub_mem N x)).symm

/-- A linear map of the sum of the terms of degree below `N` is a linear map on the quotient by
the degrees at least `N`. -/
theorem exists_comp_mkQ_eq {M : Type*} [AddCommGroup M] [Module R M] (N : ℕ)
    (f : TrivalentSpace R →ₗ[R] M) :
    ∃ g : Completed R ⧸ GradedCompletion.degreeGE (degreePart R) N →ₗ[R] M,
      g ∘ₗ (GradedCompletion.degreeGE (degreePart R) N).mkQ = f ∘ₗ trivalentPartialSum N :=
  ⟨(GradedCompletion.degreeGE (degreePart R) N).liftQ (f ∘ₗ trivalentPartialSum N)
      ((degreeGE_le_ker_trivalentPartialSum N).trans (LinearMap.ker_le_ker_comp _ _)),
    Submodule.liftQ_mkQ _ _ _⟩

end Completed

end Jacobi.Space

end
