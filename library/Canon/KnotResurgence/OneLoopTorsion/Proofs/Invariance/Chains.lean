import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.LocalSystem
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Tuples

/-!
# Singular chains with coefficients in a local system

A simplex carries its coefficient at its first vertex.  Formal chains of tuples of a convex set
are realised along a map out of it, coefficients being moved by straight segments; this commutes
with boundaries.  So barycentric subdivision, its homotopy to the identity and prisms over
parametrised families of simplices are available with coefficients.

## Main definitions

* `SpineCalculus.Singular.Chains`, `LocalSystem.bdry`, `LocalSystem.realize`
* `SpineCalculus.Singular.LocalSystem.subdiv`, `LocalSystem.subdivHomotopy`

## Main results

* `SpineCalculus.Singular.LocalSystem.bdry_realize`, `bdry_bdry`, `bdry_subdiv`,
  `bdry_subdivHomotopy`
-/

noncomputable section

namespace SpineCalculus.Singular

open Finsupp SingularSubdivision TupleComplex

/-- Singular chains with coefficients in a module, each simplex carrying a vector. -/
abbrev Chains (X : Type*) [TopologicalSpace X] (V : Type*) [AddCommGroup V] (k : ℕ) : Type _ :=
  C(Splx k, X) →₀ V

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] {X : Type*}
  [TopologicalSpace X] (ℒ : LocalSystem R V X) {E E' : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {s : Set E} {s' : Set E'}
  (hs : Convex ℝ s) {j k m n : ℕ}

/-- The barycentre of a tuple in a convex set. -/
def centre (k : ℕ) (v : Fin (k + 1) → s) : s :=
  affineIn hs v (bary k (vertices k))

/-- Maps that commute with affine simplices respect barycentres. -/
theorem IsAffineBetween.map_centre {hs' : Convex ℝ s'} {φ : C(s, s')}
    (hφ : IsAffineBetween hs hs' φ) (k : ℕ) (v : Fin (k + 1) → s) :
    φ (centre hs k v) = centre hs' k (φ ∘ v) :=
  hφ k v _

/-- In a standard simplex the barycentre is the usual one. -/
theorem centre_splx (k : ℕ) (v : Fin (k + 1) → Splx n) : centre (convex_splx n) k v = bary k v := by
  rw [centre, affineIn_splx, affine_respects_bary]
  congr 1
  funext i
  exact affine_vertex v i

namespace LocalSystem

/-- The twisted boundary: the face opposite the first vertex takes the transport of the first
edge. -/
def bdry (k : ℕ) : Chains X V (k + 1) →ₗ[R] Chains X V k :=
  Finsupp.lsum R fun σ => ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    (Finsupp.lsingle (σ.comp (face k i)) ∘ₗ
      (ℒ.segment (convex_splx (k + 1)) σ (vertices _ 0)
        (vertices _ (i.succAbove 0))).toLinearMap)

/-- The boundary of one simplex. -/
theorem bdry_single (σ : C(Splx (k + 1), X)) (u : V) :
    ℒ.bdry k (single σ u) = ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      single (σ.comp (face k i)) (ℒ.segment (convex_splx (k + 1)) σ (vertices _ 0)
        (vertices _ (i.succAbove 0)) u) := by
  simp [bdry]

/-- A formal chain of tuples of a convex set, realised along `σ` from the base point `b`. -/
def realize (σ : C(s, X)) (b : s) (k : ℕ) :
    Chain s (k + 1) →ₗ[ℤ] (V →ₗ[R] Chains X V k) :=
  linearCombination ℤ fun w =>
    Finsupp.lsingle (σ.comp (affineIn hs w)) ∘ₗ (ℒ.segment hs σ b (w 0)).toLinearMap

/-- The realisation of one tuple. -/
theorem realize_single (σ : C(s, X)) (b : s) (w : Fin (k + 1) → s) (u : V) :
    ℒ.realize hs σ b k (single w 1) u =
      single (σ.comp (affineIn hs w)) (ℒ.segment hs σ b (w 0) u) := by
  simp [realize, linearCombination_single]

/-- The vertex tuple of a simplex realises as the simplex. -/
theorem realize_vertices (σ : C(Splx n, X)) (u : V) :
    ℒ.realize (convex_splx n) σ (vertices n 0) n (single (vertices n) 1) u = single σ u := by
  rw [realize_single, segment_self]
  exact congrArg (fun τ => single τ u) (ContinuousMap.ext fun t => congrArg σ (affineIn_vertices t))

/-- Realisation commutes with boundaries. -/
theorem bdry_realize (σ : C(s, X)) (b : s) (c : Chain s (k + 2)) (u : V) :
    ℒ.bdry k (ℒ.realize hs σ b (k + 1) c u) =
      ℒ.realize hs σ b k (TupleComplex.bdry s (k + 1) c) u := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single w a =>
    rw [← smul_single_one w a]
    simp only [map_zsmul, LinearMap.smul_apply, TupleComplex.bdry_single, map_sum,
      LinearMap.sum_apply, realize_single, bdry_single]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [ContinuousMap.comp_assoc, affineIn_comp_face,
      ℒ.segment_comp (convex_splx (k + 1)) (isAffineBetween_affineIn hs w) σ]
    show single _ _ = single _ (ℒ.segment hs σ b (w (i.succAbove 0)) u)
    rw [show affineIn hs w (vertices (k + 1) 0) = w 0 from affineIn_vertex hs w 0,
      show affineIn hs w (vertices (k + 1) (i.succAbove 0)) = w (i.succAbove 0) from
        affineIn_vertex hs w _, segment_segment]

/-- The twisted boundary squares to zero. -/
theorem bdry_bdry (c : Chains X V (k + 2)) : ℒ.bdry k (ℒ.bdry (k + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single σ u =>
    rw [← ℒ.realize_vertices σ u, bdry_realize, bdry_realize, TupleComplex.bdry_bdry, map_zero,
      LinearMap.zero_apply]

/-- Realising along a composite with a map that commutes with affine simplices. -/
theorem realize_comp {hs' : Convex ℝ s'} {φ : C(s, s')} (hφ : IsAffineBetween hs hs' φ)
    (σ : C(s', X)) (b' : s') (b : s) (c : Chain s (k + 1)) (u : V) :
    ℒ.realize hs (σ.comp φ) b k c (ℒ.segment hs' σ b' (φ b) u) =
      ℒ.realize hs' σ b' k (TupleComplex.map φ (k + 1) c) u := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single w a =>
    rw [← smul_single_one w a]
    simp only [map_zsmul, LinearMap.smul_apply, TupleComplex.map_single, realize_single]
    congr 1
    rw [ContinuousMap.comp_assoc, ℒ.segment_comp hs hφ σ, segment_segment]
    refine congrArg (fun τ => single τ _) (ContinuousMap.ext fun t => congrArg σ ?_)
    exact hφ k w t

/-- A formal chain in the standard simplex, applied to every simplex. -/
def extend (c : Chain (Splx k) (m + 1)) : Chains X V k →ₗ[R] Chains X V m :=
  Finsupp.lsum R fun σ => ℒ.realize (convex_splx k) σ (vertices k 0) m c

/-- The extension on one simplex. -/
theorem extend_single (c : Chain (Splx k) (m + 1)) (σ : C(Splx k, X)) (u : V) :
    ℒ.extend c (single σ u) = ℒ.realize (convex_splx k) σ (vertices k 0) m c u := by
  simp [extend]

/-- Substituting a formal chain of the standard simplex into formal chains. -/
def substitute (c : Chain (Splx k) (m + 1)) : Chain s (k + 1) →ₗ[ℤ] Chain s (m + 1) :=
  linearCombination ℤ fun w => TupleComplex.map (affineIn hs w) (m + 1) c

/-- The extension of a realisation is the realisation of the substitution. -/
theorem extend_realize (c : Chain (Splx k) (m + 1)) (σ : C(s, X)) (b : s)
    (d : Chain s (k + 1)) (u : V) :
    ℒ.extend c (ℒ.realize hs σ b k d u) = ℒ.realize hs σ b m (substitute hs c d) u := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single w a =>
    rw [← smul_single_one w a]
    simp only [map_zsmul, LinearMap.smul_apply, realize_single, extend_single, substitute,
      linearCombination_single, one_smul]
    congr 1
    have h := ℒ.realize_comp (convex_splx k) (isAffineBetween_affineIn hs w) σ b (vertices k 0) c u
    rwa [show affineIn hs w (vertices k 0) = w 0 from affineIn_vertex hs w 0] at h

/-- Substituting the subdivided simplex subdivides. -/
theorem substitute_sd (k : ℕ) (d : Chain s (k + 1)) :
    substitute hs (sd bary (k + 1) (single (vertices k) 1)) d =
      sd (centre hs) (k + 1) d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w a =>
    rw [← smul_single_one w a]
    simp only [map_zsmul, substitute, linearCombination_single, one_smul]
    congr 1
    rw [map_sd bary (centre hs) (affineIn hs w) (fun l v => ?_), map_single]
    · congr 2
      funext i
      exact affineIn_vertex hs w i
    · rw [← centre_splx l v]
      exact (isAffineBetween_affineIn hs w).map_centre _ l v

/-- Substituting the homotopy of the simplex gives the homotopy. -/
theorem substitute_hty (k : ℕ) (d : Chain s (k + 1)) :
    substitute hs (hty bary (k + 1) (single (vertices k) 1)) d =
      hty (centre hs) (k + 1) d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w a =>
    rw [← smul_single_one w a]
    simp only [map_zsmul, substitute, linearCombination_single, one_smul]
    congr 1
    rw [map_hty bary (centre hs) (affineIn hs w) (fun l v => ?_), map_single]
    · congr 2
      funext i
      exact affineIn_vertex hs w i
    · rw [← centre_splx l v]
      exact (isAffineBetween_affineIn hs w).map_centre _ l v

/-- Barycentric subdivision with coefficients. -/
def subdiv (k : ℕ) : Chains X V k →ₗ[R] Chains X V k :=
  ℒ.extend (sd bary (k + 1) (single (vertices k) 1))

/-- The homotopy from the identity to subdivision, with coefficients. -/
def subdivHomotopy (k : ℕ) : Chains X V k →ₗ[R] Chains X V (k + 1) :=
  ℒ.extend (hty bary (k + 1) (single (vertices k) 1))

/-- Subdividing a realisation. -/
theorem subdiv_realize (σ : C(s, X)) (b : s) (d : Chain s (k + 1)) (u : V) :
    ℒ.subdiv k (ℒ.realize hs σ b k d u) =
      ℒ.realize hs σ b k (sd (centre hs) (k + 1) d) u := by
  rw [subdiv, extend_realize, substitute_sd]

/-- The homotopy of a realisation. -/
theorem subdivHomotopy_realize (σ : C(s, X)) (b : s) (d : Chain s (k + 1)) (u : V) :
    ℒ.subdivHomotopy k (ℒ.realize hs σ b k d u) =
      ℒ.realize hs σ b (k + 1) (hty (centre hs) (k + 1) d) u := by
  rw [subdivHomotopy, extend_realize, substitute_hty]

/-- Subdivision is a chain map. -/
theorem bdry_subdiv (c : Chains X V (k + 1)) :
    ℒ.bdry k (ℒ.subdiv (k + 1) c) = ℒ.subdiv k (ℒ.bdry k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ u =>
    rw [← ℒ.realize_vertices σ u, subdiv_realize, bdry_realize, bdry_realize, subdiv_realize,
      bdry_sd]

/-- Subdivision does not change chains of points. -/
theorem subdiv_zero (c : Chains X V 0) : ℒ.bdry 0 (ℒ.subdivHomotopy 0 c) = c - ℒ.subdiv 0 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single σ u =>
    rw [← ℒ.realize_vertices σ u, subdivHomotopy_realize, bdry_realize, subdiv_realize,
      bdry_hty_zero, map_sub, LinearMap.sub_apply]

/-- `∂T + T∂ = 1 - Sd`. -/
theorem bdry_subdivHomotopy (c : Chains X V (k + 1)) :
    ℒ.bdry (k + 1) (ℒ.subdivHomotopy (k + 1) c) + ℒ.subdivHomotopy k (ℒ.bdry k c) =
      c - ℒ.subdiv (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
    abel
  | single σ u =>
    rw [← ℒ.realize_vertices σ u, subdivHomotopy_realize, bdry_realize, bdry_realize,
      subdiv_realize, subdivHomotopy_realize, ← LinearMap.add_apply, ← map_add, bdry_hty,
      map_sub, LinearMap.sub_apply]

end LocalSystem

end SpineCalculus.Singular
