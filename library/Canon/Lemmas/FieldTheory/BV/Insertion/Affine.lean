/-
Local vector fields with a constant and a linear coefficient.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Local
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Derivative
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Leibniz

/-!
# Affine vector fields

A field `g` and an operator `A` of one degree give the affine vector field `g + A` on the space of
fields.  The composite families that enter its commutators have few terms.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {f e : ℤ} {g : M → Fin E.size → ℝ} {A : FieldOp E}
  {P Q : (k : ℕ) → MultiOp E k}

/-- The affine vector field with constant coefficient `g` and linear coefficient `A`. -/
def affineField (g : M → Fin E.size → ℝ) (A : FieldOp E) : (k : ℕ) → MultiOp E k :=
  constantField g + linearInsertion A

/-- Only the linear coefficient of an affine vector field takes arguments. -/
theorem affineField_one_add (g : M → Fin E.size → ℝ) (A : FieldOp E) (k : ℕ) :
    affineField g A (1 + k) = linearInsertion A (1 + k) := by
  rw [Nat.add_comm]
  exact zero_add _

/-- A permutation whose inverse keeps the order is the identity. -/
theorem perm_eq_one_of_strictMono_symm {k : ℕ} {π : Equiv.Perm (Fin k)} (h : StrictMono π.symm) :
    π = 1 := by
  have h' := h.range_inj (g := id) strictMono_id |>.1 (by simp [π.symm.surjective.range_eq])
  exact Equiv.ext fun a => (π.symm_apply_eq.1 (congrFun h' a)).symm

/-- With no places after the first ones there is one shuffle. -/
theorem shuffles_zero_right (k : ℕ) : shuffles k 0 = {1} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun π hπ => perm_eq_one_of_strictMono_symm ?_⟩
  · simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun a b hab => hab, fun a => a.elim0⟩
  · simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    exact hπ.1

/-- With no first places there is one shuffle. -/
theorem shuffles_zero_left (k : ℕ) : shuffles 0 k = {1} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun π hπ => perm_eq_one_of_strictMono_symm ?_⟩
  · simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun a => a.elim0, fun a b hab => Nat.add_lt_add_left hab 0⟩
  · simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    intro a b hab
    have := hπ.2 (show Fin.cast (Nat.zero_add k) a < Fin.cast (Nat.zero_add k) b from hab)
    simpa [show ∀ c : Fin (0 + k), Fin.natAdd 0 (Fin.cast (Nat.zero_add k) c) = c from
      fun c => Fin.ext (by simp)] using this

/-- **An affine vector field after another one**: the linear coefficient of the values. -/
theorem compositeFamily_affineField (k : ℕ) (s : Kernel E k) :
    compositeFamily (affineField g A) Q k s = A (Q k s) := by
  rw [compositeFamily, Finset.sum_eq_single ⟨(k, 0), Finset.mem_antidiagonal.2 rfl⟩]
  · rw [shuffles_zero_right, Finset.sum_singleton, reindex_one]
    show affineField g A (1 + 0) (applyFirst (Q k) (l := 0) s) = A (Q k s)
    refine (congrFun (affineField_one_add g A 0) _).trans ?_
    refine congrArg A (funext fun y => funext fun c => ?_)
    rw [applyFirst_eq]
    refine congrFun (congrFun (congrArg (Q k) (funext fun x => funext fun α => ?_)) _) _
    rw [firstSlice, Fin.append_right_nil _ _ rfl, Fin.append_right_nil _ _ rfl]
    rfl
  · rintro ⟨⟨a, b⟩, hab⟩ _ hne
    have hb : b ≠ 0 := fun h => hne (Subtype.ext (Prod.ext (by
      simpa [h] using Finset.mem_antidiagonal.1 hab) h))
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [affineField_one_add, linearInsertion_of_ne A (by simpa using hb)]
    rfl
  · exact fun h => absurd (Finset.mem_univ _) h

/-- An insertion takes the zero array to zero. -/
theorem IsInsertion.map_zero {k : ℕ} {B : MultiOp E k} (hB : IsInsertion e B) : B 0 = 0 := by
  have h := hB.map_smul 0 (isSmoothKernel_zero (E := E) (k := k))
  rwa [zero_smul, zero_smul] at h

/-- **A constant field in the arguments** of a family is put in their first place. -/
theorem compositeFamily_constantField (hQ : ∀ k, IsInsertion e (Q k)) (k : ℕ) (s : Kernel E k) :
    compositeFamily Q (constantField g) k s = Q (1 + k) (insertField g s) := by
  rw [compositeFamily, Finset.sum_eq_single ⟨(0, k), Finset.mem_antidiagonal.2 (Nat.zero_add k)⟩]
  · rw [shuffles_zero_left, Finset.sum_singleton, reindex_one]
    refine congrArg (Q (1 + k)) (funext fun y => funext fun γ => ?_)
    rw [applyFirst_eq]
    show castKernel _ s (Fin.append Fin.elim0 (y ∘ Fin.natAdd 1))
      (Fin.append Fin.elim0 (γ ∘ Fin.natAdd 1)) * g _ _ = _
    simp [insertField, castKernel, Fin.elim0_append, Function.comp_def, mul_comm]
  · rintro ⟨⟨a, b⟩, hab⟩ _ hne
    have ha : a ≠ 0 := fun h => hne (Subtype.ext (Prod.ext h (by
      simpa [h] using Finset.mem_antidiagonal.1 hab)))
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    exact Finset.sum_eq_zero fun π _ => (hQ (1 + b)).map_zero
  · exact fun h => absurd (Finset.mem_univ _) h

/-- With no arguments there is no place for an operator. -/
theorem compositeFamily_linearInsertion_zero (hQ : ∀ k, IsInsertion e (Q k)) (s : Kernel E 0) :
    compositeFamily Q (linearInsertion A) 0 s = 0 := by
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
  have h : p.1.1 = 0 := by
    have := Finset.mem_antidiagonal.1 p.2
    omega
  rw [linearInsertion_of_ne A (by omega)]
  exact (hQ _).map_zero

/-- **An operator in the arguments** of a family is put in their first place, over all shuffles. -/
theorem compositeFamily_linearInsertion (hQ : ∀ k, IsInsertion e (Q k)) (l : ℕ)
    (s : Kernel E (1 + l)) :
    compositeFamily Q (linearInsertion A) (1 + l) s =
      ∑ π ∈ shuffles 1 l, Q (1 + l) (applyFirst (linearInsertion A 1) (reindex π s)) := by
  rw [compositeFamily, Finset.sum_eq_single ⟨(1, l), Finset.mem_antidiagonal.2 rfl⟩]
  · rfl
  · rintro ⟨⟨a, b⟩, hab⟩ _ hne
    have ha : a ≠ 1 := fun h => hne (Subtype.ext (Prod.ext h (by
      simpa [h] using Finset.mem_antidiagonal.1 hab)))
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [linearInsertion_of_ne A ha]
    exact (hQ (1 + b)).map_zero
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Composite families are additive in the second family. -/
theorem compositeFamily_add (hQ : ∀ k, IsInsertion e (Q k)) {P P' : (k : ℕ) → MultiOp E k}
    (hP : ∀ k, IsInsertion f (P k)) (hP' : ∀ k, IsInsertion f (P' k)) (k : ℕ) {s : Kernel E k}
    (hs : IsSmoothKernel s) :
    compositeFamily Q (P + P') k s = compositeFamily Q P k s + compositeFamily Q P' k s := by
  simp only [compositeFamily, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun π _ => ?_
  have h := (hs.castKernel (Finset.mem_antidiagonal.mp p.2).symm).reindex π
  rw [← (hQ _).map_add ((hP _).isSmoothKernel_applyFirst h) ((hP' _).isSmoothKernel_applyFirst h)]
  exact congrArg (Q _) (funext fun y => funext fun γ => by simp [applyFirst_eq])

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- A field of one degree is a local vector field. -/
theorem isLocalVectorField_constantField (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g)
    (hdeg : ∀ z c, E.degree c ≠ f → g z c = 0) (hproj : E.projectField g = g) :
    IsLocalVectorField f (constantField g : (k : ℕ) → MultiOp E k) :=
  ⟨isInsertion_constantField hg hdeg hproj, fun k z c => by
    obtain ⟨C, hC, -, h⟩ := exists_compact_constantField (E := E) (u := g) (U := ∅) k
    simpa [subset_empty_iff.1 hC] using h z c⟩

/-- An operator on fields is a local vector field. -/
theorem IsFieldOperator.isLocalVectorField (hA : IsFieldOperator f A) :
    IsLocalVectorField f (linearInsertion A) :=
  ⟨hA.isInsertion_linearInsertion, fun k z c => by
    obtain ⟨C, hC, -, h⟩ := hA.exists_compact_linearInsertion ∅ k
    simpa [subset_empty_iff.1 hC] using h z c⟩

/-- An affine vector field is a local one. -/
theorem isLocalVectorField_affineField (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g)
    (hdeg : ∀ z c, E.degree c ≠ f → g z c = 0) (hproj : E.projectField g = g)
    (hA : IsFieldOperator f A) : IsLocalVectorField f (affineField g A) :=
  (isLocalVectorField_constantField hg hdeg hproj).add hA.isLocalVectorField

/-- **The action of an affine vector field**: the constant coefficient is put in front of the
arguments, the linear one in each place. -/
theorem coderivation_affineField_apply (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g)
    (hdeg : ∀ z c, E.degree c ≠ f → g z c = 0) (hproj : E.projectField g = g)
    (hA : IsFieldOperator f A) {U : Set M} {d : ℤ} {O : Jet E} (hO : IsClassicalObservable U d O)
    {l : ℕ} {w : Kernel E (1 + l)} (hw : IsSmoothKernel w) :
    coderivation f (affineField g A) O (1 + l) w =
      (-1 : ℝ) ^ (f * (d + f)) * O (1 + (1 + l)) (insertField g w) +
        ∑ π ∈ shuffles 1 l,
          O (1 + l) (applyFirst (linearInsertion A 1) (reindex π (degreeTwist f w))) := by
  rw [affineField, coderivation_add_family (isInsertion_constantField hg hdeg hproj)
      hA.isInsertion_linearInsertion hO, coderivation_constantField hg hdeg hproj hO, Pi.add_apply,
    Pi.add_apply, coderivation_linearInsertion_apply hO hw, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, fieldDerivative, onSmooth_apply _ hw]

end BVTheory
