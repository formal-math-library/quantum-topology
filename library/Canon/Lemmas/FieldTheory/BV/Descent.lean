/-
The Čech complex of the functionals with compact support along a Weiss cover is exact.
-/
import Canon.Lemmas.Algebra.Homology.CechContraction
import Canon.Lemmas.FieldTheory.BV.Localisation
import Mathlib.Algebra.Module.Pi

/-!
# Weiss descent for the functionals of one polynomial degree

Let `W` be a family of opens inside `U` such that every finite subset of `U` lies in a member.
The functionals of degree `k` with compact support in `U` are then resolved by the Čech chains of
those with compact support in the intersections of members.  Symmetry and cohomological degree are
kept, as the contraction multiplies by symmetric functions.

## Main results

* `BVTheory.observableTerms`: the functionals that are the coefficients of observables on `U`.
* `BVTheory.exists_augmentation_eq`, `BVTheory.exists_boundary_eq_of_augmentation_eq_zero`,
  `BVTheory.exists_boundary_eq`: exactness of the augmented Čech complex.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k : ℕ} {U : Set M} {d : ℤ}

/-- The multiplication by a function as a linear map on functionals. -/
def mulFunctionalLinear (φ : (Fin k → M) → ℝ) : Functional E k →ₗ[ℝ] Functional E k where
  toFun := mulFunctional φ
  map_add' F G := funext fun s => by
    by_cases hs : IsSmoothKernel s <;> simp [mulFunctional, hs]
  map_smul' c F := funext fun s => by
    by_cases hs : IsSmoothKernel s <;> simp [mulFunctional, hs]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The support of the zero functional is empty. -/
theorem distSupport_zero : distSupport (0 : Functional E k) = ∅ :=
  eq_empty_of_forall_notMem fun _ => notMem_distSupport isOpen_univ trivial fun _ _ _ => rfl

variable (E k) in
/-- The coefficients of degree `k` of the observables of degree `d` on `U`: the symmetric
functionals of degree `d` with compact support in `U`. -/
def observableTerms (U : Set M) (d : ℤ) : Submodule ℝ (Functional E k) where
  carrier := {F | IsDistribution F ∧ HasCompactSupportIn F U ∧ IsSymmetric F ∧ IsOfDegree F d}
  add_mem' {F G} := by
    rintro ⟨hF, hFU, hFs, hFd⟩ ⟨hG, hGU, hGs, hGd⟩
    obtain ⟨h, hs⟩ := hF.add_spec hG hFU.isCompact_distSupport hGU.isCompact_distSupport
    obtain ⟨C, hCU, hC, hFC⟩ := hFU
    obtain ⟨D, hDU, hD, hGD⟩ := hGU
    refine ⟨h, ⟨C ∪ D, union_subset hCU hDU, hC.union hD, fun x hx => ?_⟩,
      fun π t ht => by simp [hFs π t ht, hGs π t ht],
      fun t ht h0 => by simp [hFd t ht h0, hGd t ht h0]⟩
    rcases hs hx with hx | hx
    · exact fun i hi => .inl (hFC hx i hi)
    · exact fun i hi => .inr (hGD hx i hi)
  zero_mem' := by
    have h := isDistribution_of_localised (H := (0 : Functional E k)) isCompact_empty
      (fun _ _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ => rfl) fun _ _ _ => contDiff_const
    exact ⟨h.1, ⟨∅, empty_subset U, isCompact_empty, by simp [distSupport_zero]⟩,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' c F := by
    rintro ⟨hF, hFU, hFs, hFd⟩
    have hc := hFU.isCompact_distSupport
    obtain ⟨h, hs⟩ := isDistribution_of_localised (H := c • F) hc
      (fun s t hs ht => by
        simp [hF.map_add s t ((isAdmissible_iff hc).2 hs) ((isAdmissible_iff hc).2 ht), mul_add])
      (fun a s hs => by
        simp [hF.map_smul a s ((isAdmissible_iff hc).2 hs), mul_left_comm])
      (fun s hs => by simp [hF.apply_of_not_isAdmissible s fun ha => hs ha.1])
      (fun φ hφ h1 s hs => by simp [hF.apply_mul_fun hc hφ h1 hs])
      (fun s hs => by simp [hF.apply_projectKernel s ((isAdmissible_iff hc).2 hs)])
      fun m σ hσ => contDiff_const.mul (hF.contDiff_family m σ hσ
        fun t₀ => ⟨univ, Filter.univ_mem, _, hc, fun t _ => inter_subset_right⟩)
    obtain ⟨C, hCU, hC, hFC⟩ := hFU
    exact ⟨h, ⟨C, hCU, hC, hs.trans hFC⟩, fun π t ht => by simp [hFs π t ht],
      fun t ht h0 => by simp [hFd t ht h0]⟩

/-- Membership of the coefficients of observables. -/
theorem mem_observableTerms {F : Functional E k} :
    F ∈ observableTerms E k U d ↔
      IsDistribution F ∧ HasCompactSupportIn F U ∧ IsSymmetric F ∧ IsOfDegree F d := Iff.rfl

/-- The coefficients on a smaller open are coefficients on a larger one. -/
theorem observableTerms_mono {V : Set M} (h : U ⊆ V) :
    observableTerms E k U d ≤ observableTerms E k V d :=
  fun _ ⟨hF, hFU, hFs, hFd⟩ => ⟨hF, hFU.mono h, hFs, hFd⟩

/-- Pieces of the coefficients of degree `d`, one for each set, that grow with the set and are
kept by products with smooth functions that are coefficients: all of the coefficients, or those
with further smoothness. -/
structure IsStablePiece (P : Set M → Submodule ℝ (Functional E k)) (d : ℤ) : Prop where
  /-- The pieces consist of coefficients. -/
  le : ∀ V, P V ≤ observableTerms E k V d
  /-- They grow with the set. -/
  mono : Monotone P
  /-- Products with smooth functions that are coefficients stay in the pieces. -/
  mulFunctional_mem : ∀ {φ : (Fin k → M) → ℝ}, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ →
    ∀ {V W : Set M} {F : Functional E k}, F ∈ P V →
      mulFunctional φ F ∈ observableTerms E k W d → mulFunctional φ F ∈ P W

/-- The coefficients themselves are such pieces. -/
theorem isStablePiece_observableTerms :
    IsStablePiece (fun V => observableTerms E k V d) d :=
  ⟨fun _ => le_rfl, fun _ _ h => observableTerms_mono h, fun _ _ _ _ _ h => h⟩

variable {ι : Type*} (W : ι → Set M) {P : Set M → Submodule ℝ (Functional E k)}

/-- **A partition adapted to finitely many functionals on `U`**: finitely many linear maps, one
for each of some members of the cover, that keep the coefficients on every subset, put them into
the member and have sum the identity on the given functionals. -/
theorem exists_partition (hP : IsStablePiece P d) (hW : ∀ j, IsOpen (W j))
    (hcover : ∀ s ⊆ U, s.Finite → ∃ j, s ⊆ W j)
    (S : Finset (Functional E k)) (hS : ∀ F ∈ S, F ∈ P U) :
    ∃ (t : Finset ι) (L : ι → Functional E k →ₗ[ℝ] Functional E k),
      (∀ F ∈ S, ∑ j ∈ t, L j F = F) ∧
      ∀ j ∈ t, ∀ (V : Set M), ∀ F ∈ P V, L j F ∈ P (W j ∩ V) := by
  classical
  choose! C hCU hC hsupp using fun F (hF : F ∈ S) => (hP.le U (hS F hF)).2.1
  obtain ⟨Q, ψ, j, hψ, hsum⟩ := exists_symmetric_cutoffs (n := n) (k := k) W hW
    (S.isCompact_biUnion hC) fun s hs => hcover s (hs.trans (iUnion₂_subset hCU))
  refine ⟨Q.image j, fun i => ∑ p ∈ Q.filter (fun p => j p = i), mulFunctionalLinear (ψ p),
    fun F hF => ?_, fun i hi V F hF => ?_⟩
  · simp only [LinearMap.sum_apply]
    rw [Finset.sum_fiberwise_of_maps_to fun p hp => Finset.mem_image_of_mem j hp]
    exact ((hP.le U (hS F hF)).1.eq_sum_mulFunctional (hP.le U (hS F hF)).2.1.isCompact_distSupport
      Q (fun p hp => (hψ p hp).1) fun x hx => hsum x fun i _ => mem_biUnion hF (hsupp F hF hx i
        trivial)).symm
  · rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun p hp => ?_
    obtain ⟨hpP, rfl⟩ := Finset.mem_filter.1 hp
    obtain ⟨hsm, hsymm, D, hD, hDc, hDs⟩ := hψ p hpP
    refine hP.mulFunctional_mem (hψ p hpP).1 hF ?_
    obtain ⟨hFdist, hFU, hFs, hFd⟩ := hP.le V hF
    obtain ⟨h, hs⟩ := hFdist.mulFunctional_spec hFU.isCompact_distSupport hsm
    obtain ⟨C', hC'V, hC', hFC'⟩ := hFU
    exact ⟨h, ⟨D ∩ C', inter_subset_inter hD hC'V, hDc.inter_right hC'.isClosed,
      fun x hx i hi => ⟨hDs (hs hx).2 i hi, hFC' (hs hx).1 i hi⟩⟩,
      hFs.mulFunctional hsm hsymm, hFd.mulFunctional hsm⟩

/-- The Čech chains of the coefficients of observables along a family. -/
def IsObservableChain (P : Set M → Submodule ℝ (Functional E k)) {p : ℕ}
    (f : Cech.Chain ι (Functional E k) p) : Prop :=
  ∀ J, f J ∈ P (⋂ i, W (J i))

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The contraction of a partition keeps the chains of coefficients. -/
theorem IsObservableChain.contraction {p : ℕ} {f : Cech.Chain ι (Functional E k) p}
    (hf : IsObservableChain W P f) (t : Finset ι)
    (L : ι → Functional E k →ₗ[ℝ] Functional E k) (hP : Monotone P)
    (hL : ∀ j ∈ t, ∀ (V : Set M), ∀ F ∈ P V, L j F ∈ P (W j ∩ V)) :
    IsObservableChain W P (Cech.contraction t L p f) := fun J' => by
  classical
  rw [← f.sum_single]
  simp only [Finsupp.sum, map_sum, Cech.contraction_single, Finsupp.finsetSum_apply,
    Finsupp.single_apply]
  refine Submodule.sum_mem _ fun J _ => Submodule.sum_mem _ fun j hj => ?_
  split_ifs with h
  · subst h
    refine hP (subset_iInter fun i => ?_) (hL j hj _ _ (hf J))
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [inter_subset_left]
    · simpa using inter_subset_right.trans (iInter_subset (fun i => W (J i)) i)
  · exact Submodule.zero_mem _

variable {W}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A value of a chain is a coefficient on `U`, the members lying in `U`. -/
theorem IsObservableChain.mem_of_subset {p : ℕ} {f : Cech.Chain ι (Functional E k) p}
    (hf : IsObservableChain W P f) (hWU : ∀ j, W j ⊆ U) (hP : Monotone P)
    (J : Fin (p + 1) → ι) :
    f J ∈ P U :=
  hP ((iInter_subset _ 0).trans (hWU (J 0))) (hf J)

variable (hP : IsStablePiece P d) (hW : ∀ j, IsOpen (W j)) (hWU : ∀ j, W j ⊆ U)
  (hcover : ∀ s ⊆ U, s.Finite → ∃ j, s ⊆ W j)
include hP hW hWU hcover

omit hWU in
/-- **Surjectivity**: every coefficient on `U` is a sum of coefficients on members. -/
theorem exists_augmentation_eq {F : Functional E k} (hF : F ∈ P U) :
    ∃ g : Cech.Chain ι (Functional E k) 0,
      IsObservableChain W P g ∧ Cech.augmentation ℝ g = F := by
  classical
  obtain ⟨t, L, hL, hL'⟩ := exists_partition W hP hW hcover {F} (by simpa using hF)
  refine ⟨∑ j ∈ t, Finsupp.single (fun _ => j) (L j F), fun J => ?_, ?_⟩
  · rw [Finsupp.finsetSum_apply]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact hP.mono (subset_iInter fun _ => inter_subset_left) (hL' j hj _ F hF)
    · exact Submodule.zero_mem _
  · simpa [map_sum, Cech.augmentation] using hL F (Finset.mem_singleton_self F)

/-- **Exactness at length zero**: a chain on members with sum zero is a boundary. -/
theorem exists_boundary_eq_of_augmentation_eq_zero {f : Cech.Chain ι (Functional E k) 0}
    (hf : IsObservableChain W P f) (h0 : Cech.augmentation ℝ f = 0) :
    ∃ g, IsObservableChain W P g ∧ Cech.boundary ℝ 0 g = f := by
  classical
  obtain ⟨t, L, hL, hL'⟩ := exists_partition W hP hW hcover (f.support.image f)
    (by simpa using fun J _ => hf.mem_of_subset hWU hP.mono J)
  exact ⟨Cech.contraction t L 0 f, hf.contraction W t L hP.mono hL', Cech.boundary_contraction_zero t L f
    (fun J hJ => hL _ (Finset.mem_image_of_mem f hJ)) h0⟩

/-- **Exactness**: a cycle of positive length is a boundary. -/
theorem exists_boundary_eq {p : ℕ} {f : Cech.Chain ι (Functional E k) (p + 1)}
    (hf : IsObservableChain W P f) (h0 : Cech.boundary ℝ p f = 0) :
    ∃ g, IsObservableChain W P g ∧ Cech.boundary ℝ (p + 1) g = f := by
  classical
  obtain ⟨t, L, hL, hL'⟩ := exists_partition W hP hW hcover (f.support.image f)
    (by simpa using fun J _ => hf.mem_of_subset hWU hP.mono J)
  exact ⟨Cech.contraction t L (p + 1) f, hf.contraction W t L hP.mono hL', Cech.boundary_contraction t L f
    (fun J hJ => hL _ (Finset.mem_image_of_mem f hJ)) h0⟩

end BVTheory
