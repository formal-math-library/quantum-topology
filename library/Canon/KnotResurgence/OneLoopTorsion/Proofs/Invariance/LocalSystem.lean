import Canon.Lemmas.SingularHomology.Subdivision
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Local systems and affine simplices in convex sets

A local system assigns to every singular edge a linear automorphism of the coefficient module,
multiplicatively around every singular triangle.  Along a map out of a convex set the straight
segments then give transports that compose.  Affine simplices of convex sets are the domain-side
tool: tuples of points of a convex set are singular simplices of it.

## Main definitions

* `SpineCalculus.Singular.LocalSystem`
* `SpineCalculus.Singular.affineIn`
* `SpineCalculus.Singular.LocalSystem.segment`
-/

noncomputable section

namespace SpineCalculus.Singular

open SingularSubdivision

section Affine

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {s : Set E} {s' : Set E'} (hs : Convex ℝ s) {j k n : ℕ}

/-- The affine simplex in a convex set with the given vertices. -/
def affineIn (v : Fin (k + 1) → s) : C(Splx k, s) where
  toFun t := ⟨∑ i, t i • (v i : E),
    hs.sum_mem (fun i _ => t.2.1 i) (stdSimplex.sum_eq_one t) fun i _ => (v i).2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_finsetSum _ fun i _ => ?_) _
    exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

/-- The underlying point of an affine simplex. -/
theorem coe_affineIn (v : Fin (k + 1) → s) (t : Splx k) :
    (affineIn hs v t : E) = ∑ i, t i • (v i : E) := rfl

/-- An affine simplex takes the vertices to its points. -/
theorem affineIn_vertex (v : Fin (k + 1) → s) (i : Fin (k + 1)) :
    affineIn hs v (stdSimplex.vertex i) = v i := by
  ext
  rw [coe_affineIn]
  simp [Pi.single_apply]

/-- An affine simplex after an affine simplex is affine. -/
theorem affineIn_affine (v : Fin (k + 1) → s) (w : Fin (j + 1) → Splx k) (t : Splx j) :
    affineIn hs v (affine w t) = affineIn hs (affineIn hs v ∘ w) t := by
  ext
  simp only [coe_affineIn, affine_apply, Function.comp_apply, Finset.sum_smul, Finset.smul_sum,
    smul_smul]
  exact Finset.sum_comm

/-- An affine simplex after an affine simplex is affine, as continuous maps. -/
theorem affineIn_comp_affine (v : Fin (k + 1) → s) (w : Fin (j + 1) → Splx k) :
    (affineIn hs v).comp (affine w) = affineIn hs (affineIn hs v ∘ w) :=
  ContinuousMap.ext fun t => affineIn_affine hs v w t

/-- The faces of an affine simplex are affine. -/
theorem affineIn_comp_face (v : Fin (k + 2) → s) (i : Fin (k + 2)) :
    (affineIn hs v).comp (face k i) = affineIn hs (v ∘ i.succAbove) := by
  rw [face_eq_affine, affineIn_comp_affine]
  congr 1
  funext l
  exact affineIn_vertex hs v _

/-- A map between convex sets that commutes with affine simplices. -/
def IsAffineBetween (hs' : Convex ℝ s') (φ : C(s, s')) : Prop :=
  ∀ (k : ℕ) (v : Fin (k + 1) → s) (t : Splx k), φ (affineIn hs v t) = affineIn hs' (φ ∘ v) t

/-- The standard simplex as a convex set. -/
theorem convex_splx (n : ℕ) : Convex ℝ (stdSimplex ℝ (Fin (n + 1))) :=
  convex_stdSimplex ℝ _

/-- In a standard simplex the affine simplices are the affine maps. -/
theorem affineIn_splx (v : Fin (k + 1) → Splx n) : affineIn (convex_splx n) v = affine v := by
  refine ContinuousMap.ext fun t => Subtype.ext ?_
  funext l
  rw [coe_affineIn, Finset.sum_apply]
  rfl

/-- The affine simplex on the vertices is the identity. -/
theorem affineIn_vertices (t : Splx n) : affineIn (convex_splx n) (vertices n) t = t := by
  rw [affineIn_splx]
  exact affine_vertices t

/-- An affine simplex commutes with affine simplices of the standard simplex. -/
theorem isAffineBetween_affineIn (v : Fin (k + 1) → s) :
    IsAffineBetween (convex_splx k) hs (affineIn hs v) := fun m w t => by
  rw [affineIn_splx]
  exact affineIn_affine hs v w t

end Affine

/-- A **local system** of modules: an automorphism for each singular edge, multiplicative around
each singular triangle. -/
structure LocalSystem (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V] [Module R V]
    (X : Type*) [TopologicalSpace X] where
  /-- The transport along a singular edge. -/
  val : C(Splx 1, X) → (V ≃ₗ[R] V)
  /-- The transports compose around a singular triangle. -/
  val_triangle : ∀ σ : C(Splx 2, X),
    val (σ.comp (face 1 1)) = (val (σ.comp (face 1 2))).trans (val (σ.comp (face 1 0)))

namespace LocalSystem

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] {X : Type*}
  [TopologicalSpace X] (ℒ : LocalSystem R V X) {E E' : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {s : Set E} {s' : Set E'}
  (hs : Convex ℝ s) {k n : ℕ}

/-- The transport along the image of the straight segment from `p` to `q`. -/
def segment (σ : C(s, X)) (p q : s) : V ≃ₗ[R] V :=
  ℒ.val (σ.comp (affineIn hs ![p, q]))

/-- Straight segments compose. -/
theorem segment_trans (σ : C(s, X)) (p q r : s) :
    ℒ.segment hs σ p r = (ℒ.segment hs σ p q).trans (ℒ.segment hs σ q r) := by
  have h := ℒ.val_triangle (σ.comp (affineIn hs ![p, q, r]))
  rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
    affineIn_comp_face, affineIn_comp_face, affineIn_comp_face] at h
  have h1 : ![p, q, r] ∘ (1 : Fin 3).succAbove = ![p, r] := by ext i : 1; fin_cases i <;> rfl
  have h2 : ![p, q, r] ∘ (2 : Fin 3).succAbove = ![p, q] := by ext i : 1; fin_cases i <;> rfl
  have h0 : ![p, q, r] ∘ (0 : Fin 3).succAbove = ![q, r] := by ext i : 1; fin_cases i <;> rfl
  rwa [h0, h1, h2] at h

/-- A trivial segment transports trivially. -/
theorem segment_self (σ : C(s, X)) (p : s) : ℒ.segment hs σ p p = LinearEquiv.refl R V := by
  have h := ℒ.segment_trans hs σ p p p
  ext u
  exact ((ℒ.segment hs σ p p).injective (LinearEquiv.congr_fun h u)).symm

/-- Segments compose, applied to a vector. -/
theorem segment_segment (σ : C(s, X)) (p q r : s) (u : V) :
    ℒ.segment hs σ q r (ℒ.segment hs σ p q u) = ℒ.segment hs σ p r u :=
  (LinearEquiv.congr_fun (ℒ.segment_trans hs σ p q r) u).symm

/-- Segments are natural for maps that commute with affine simplices. -/
theorem segment_comp {hs' : Convex ℝ s'} {φ : C(s, s')} (hφ : IsAffineBetween hs hs' φ)
    (σ : C(s', X)) (p q : s) :
    ℒ.segment hs (σ.comp φ) p q = ℒ.segment hs' σ (φ p) (φ q) := by
  refine congrArg ℒ.val (ContinuousMap.ext fun t => congrArg σ ?_)
  rw [hφ 1 ![p, q] t]
  congr 2
  funext i
  fin_cases i <;> rfl

end LocalSystem

end SpineCalculus.Singular
