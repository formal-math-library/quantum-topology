/-
Triangular maps of space, and maps made of one map turned to the three arms of a node.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Charts
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Triangular maps of space and their copies at the arms of a node

A differentiable map of space whose components depend on the coordinates in a triangular way,
each increasing in its own coordinate, has a derivative of positive determinant.  A map which is
the identity off a set around one arm of a node has three turned copies; where the three sets do
not overlap these copies make up one map, which is locally one of them.

## Main results

* `Clasper.ModelBridge.PosDerivAt.of_triangular`: the criterion for triangular maps.
* `Clasper.ModelBridge.patch`: the map made of the turned copies.
-/

noncomputable section

open Set Filter Topology Function Module
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V)
open Canon.Clasper (nodeTurn exists_nodeTurn_linear nodeTurn_injective)

/-- The map has at `p` a derivative of positive determinant. -/
def PosDerivAt (f : V → V) (p : V) : Prop :=
  ∃ L : V →L[ℝ] V, HasFDerivAt f L p ∧ 0 < LinearMap.det L.toLinearMap

theorem PosDerivAt.comp {f g : V → V} {p : V} (hg : PosDerivAt g (f p)) (hf : PosDerivAt f p) :
    PosDerivAt (g ∘ f) p := by
  obtain ⟨A, hA, hA'⟩ := hg
  obtain ⟨B, hB, hB'⟩ := hf
  refine ⟨A.comp B, hA.comp p hB, ?_⟩
  rw [show (A.comp B).toLinearMap = A.toLinearMap ∘ₗ B.toLinearMap from rfl, LinearMap.det_comp]
  positivity

theorem PosDerivAt.congr {f g : V → V} {p : V} (hf : PosDerivAt f p) (h : g =ᶠ[𝓝 p] f) :
    PosDerivAt g p := by
  obtain ⟨L, hL, hL'⟩ := hf
  exact ⟨L, hL.congr_of_eventuallyEq h, hL'⟩

theorem PosDerivAt.of_linear {L : V →L[ℝ] V} (hL : 0 < LinearMap.det L.toLinearMap) (p : V) :
    PosDerivAt L p :=
  ⟨L, L.hasFDerivAt, hL⟩

theorem posDerivAt_nodeTurn (k : Fin 3) (p : V) : PosDerivAt (nodeTurn k) p := by
  obtain ⟨L, hL, hd⟩ := exists_nodeTurn_linear k
  exact hL ▸ .of_linear hd p

/-- The unit vector along the axis `i`. -/
abbrev unit (i : Fin 3) : V := EuclideanSpace.single i (1 : ℝ)

/-- A differentiable map which in some order of the coordinates is triangular, each component
increasing in its own coordinate, has a derivative of positive determinant. -/
theorem PosDerivAt.of_triangular {g : V → V} {p : V} (hg : DifferentiableAt ℝ g p)
    (σ : Equiv.Perm (Fin 3))
    (hzero : ∀ i j, i < j → ∀ᶠ t : ℝ in 𝓝 0, g (p + t • unit (σ j)) (σ i) = g p (σ i))
    (hdiag : ∀ i, ∃ d, 0 < d ∧ HasDerivAt (fun t : ℝ => g (p + t • unit i) i) d 0) :
    PosDerivAt g p := by
  refine ⟨_, hg.hasFDerivAt, ?_⟩
  set L := fderiv ℝ g p
  have hline : ∀ i j, HasDerivAt (fun t : ℝ => g (p + t • unit j) i) (L (unit j) i) 0 := by
    intro i j
    have hg' : HasFDerivAt g L (p + (0 : ℝ) • unit j) := by simpa using hg.hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => p + t • unit j) (unit j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unit j)).const_add p
    exact (EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hg'.comp_hasDerivAt 0 hl)
  have hpos : ∀ i, 0 < L (unit i) i := fun i => by
    obtain ⟨d, hd, h⟩ := hdiag i
    rwa [(hline i i).unique h]
  have hoff : ∀ i j, i < j → L (unit (σ j)) (σ i) = 0 := fun i j hij =>
    (hline _ _).unique ((hasDerivAt_const (0 : ℝ) (g p (σ i))).congr_of_eventuallyEq
        (hzero i j hij))
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    ← Matrix.det_submatrix_equiv_self σ, Matrix.det_of_isLowerTriangular _ fun i j hij => ?_]
  · exact Finset.prod_pos fun i _ => by
      simpa [LinearMap.toMatrix_apply] using hpos (σ i)
  · simpa [LinearMap.toMatrix_apply] using hoff i j hij

/-! ### The turned copies of a map -/

theorem nodeTurn_neg (k : Fin 3) (p : V) : nodeTurn (-k) (nodeTurn k p) = p := by
  ext i; simp [nodeTurn]

theorem nodeTurn_turn_neg (k : Fin 3) (p : V) : nodeTurn k (nodeTurn (-k) p) = p := by
  ext i; simp [nodeTurn]

theorem nodeTurn_apply_add (k i : Fin 3) (p : V) : nodeTurn (-k) p i = p (i + k) := by
  simp [nodeTurn]

theorem nodeTurn_add (j k : Fin 3) (p : V) : nodeTurn (j + k) p = nodeTurn j (nodeTurn k p) := by
  ext i; simp [nodeTurn, sub_sub]

theorem continuous_nodeTurn (k : Fin 3) : Continuous (nodeTurn k) := by
  obtain ⟨L, hL, -⟩ := exists_nodeTurn_linear k
  exact hL ▸ L.continuous

theorem contDiff_nodeTurn (k : Fin 3) : ContDiff ℝ ∞ (nodeTurn k) := by
  obtain ⟨L, hL, -⟩ := exists_nodeTurn_linear k
  exact hL ▸ L.contDiff

/-- The map made of the copies of `f` turned to the three arms: each adds its displacement. -/
def patch (f : V → V) (p : V) : V :=
  p + ∑ k : Fin 3, nodeTurn k (f (nodeTurn (-k) p) - nodeTurn (-k) p)

theorem contDiff_patch {f : V → V} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (patch f) :=
  contDiff_id.add (ContDiff.sum fun k _ => (contDiff_nodeTurn k).comp
    ((hf.comp (contDiff_nodeTurn _)).sub (contDiff_nodeTurn _)))

theorem nodeTurn_zero_vec (k : Fin 3) : nodeTurn k 0 = 0 := by ext i; simp [nodeTurn]

variable {f : V → V} {p : V}

theorem patch_eq_self (h : ∀ k, f (nodeTurn (-k) p) = nodeTurn (-k) p) : patch f p = p := by
  simp [patch, h, nodeTurn_zero_vec]

theorem patch_eq_turn (k : Fin 3) (h : ∀ j, j ≠ k → f (nodeTurn (-j) p) = nodeTurn (-j) p) :
    patch f p = nodeTurn k (f (nodeTurn (-k) p)) := by
  rw [patch, Finset.sum_eq_single k (fun j _ hj => by simp [h j hj, nodeTurn_zero_vec]) (by simp)]
  ext i
  simp [nodeTurn]

/-- A map commutes with the turns when it is made of turned copies. -/
theorem patch_nodeTurn (j : Fin 3) (p : V) : patch f (nodeTurn j p) = nodeTurn j (patch f p) := by
  have key : ∀ k, nodeTurn (-(j + k)) (nodeTurn j p) = nodeTurn (-k) p := fun k => by
    rw [← nodeTurn_add, show -(j + k) + j = -k by abel]
  have hadd : ∀ q r : V, nodeTurn j (q + r) = nodeTurn j q + nodeTurn j r := fun q r => by
    ext i; simp [nodeTurn]
  obtain ⟨L, hL, -⟩ := exists_nodeTurn_linear j
  rw [patch, patch, hadd, ← Equiv.sum_comp (Equiv.addLeft j), ← hL, map_sum]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun k _ => ?_)
  simp only [Equiv.coe_addLeft, key, nodeTurn_add, hL]

/-- Where at most one turned coordinate system lies in the closed set `Z'`, off which the map is
the identity, the patched map is near the point one turned copy. -/
theorem patch_eventuallyEq {Z' : Set V} (hc : IsClosed Z') (hZ : ∀ q ∉ Z', f q = q)
    (k : Fin 3) (hp : ∀ j, j ≠ k → nodeTurn (-j) p ∉ Z') :
    patch f =ᶠ[𝓝 p] nodeTurn k ∘ f ∘ nodeTurn (-k) := by
  have : ∀ᶠ q in 𝓝 p, ∀ j, j ≠ k → nodeTurn (-j) q ∉ Z' := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = k
    · exact Eventually.of_forall fun q h => absurd hj h
    · filter_upwards [(continuous_nodeTurn (-j)).continuousAt.preimage_mem_nhds
        (hc.isOpen_compl.mem_nhds (hp j hj))] with q hq h using hq
  filter_upwards [this] with q hq
  exact patch_eq_turn k fun j hj => hZ _ (hq j hj)

/-- Where at most one turned coordinate system lies in the support, the patched map has a
derivative of positive determinant. -/
theorem PosDerivAt.patch {Z' : Set V} (hc : IsClosed Z') (hZ : ∀ q ∉ Z', f q = q) (k : Fin 3)
    (hp : ∀ j, j ≠ k → nodeTurn (-j) p ∉ Z') (hf : PosDerivAt f (nodeTurn (-k) p)) :
    PosDerivAt (ModelBridge.patch f) p :=
  ((posDerivAt_nodeTurn k _).comp (hf.comp (posDerivAt_nodeTurn (-k) p))).congr
    (patch_eventuallyEq hc hZ k hp)

/-- The patched map is injective on a set where the copies are exclusive, are injective, and
have their own places for their images. -/
theorem injOn_patch {S Z T : Set V} (hZ : ∀ q ∉ Z, f q = q) (hf : InjOn f T)
    (hT : ∀ p ∈ S, ∀ k, nodeTurn (-k) p ∈ Z → nodeTurn (-k) p ∈ T) (hfZ : ∀ q ∈ T, f q ∈ Z)
    (hex : ∀ p ∈ S, ∀ j k, nodeTurn (-j) p ∈ Z → nodeTurn (-k) p ∈ Z → j = k)
    (himg : ∀ p ∈ S, ∀ j k, nodeTurn (-j) p ∈ Z → nodeTurn (-k) (patch f p) ∈ Z → j = k) :
    InjOn (patch f) S := by
  have h1 : ∀ p ∈ S, ∀ k, nodeTurn (-k) p ∈ Z →
      patch f p = nodeTurn k (f (nodeTurn (-k) p)) := fun p hp k hk =>
    patch_eq_turn k fun j hj => hZ _ fun h => hj (hex p hp j k h hk)
  intro p hp q hq h
  by_cases hP : ∃ k, nodeTurn (-k) p ∈ Z
  · obtain ⟨k, hk⟩ := hP
    have hkq : nodeTurn (-k) (patch f q) ∈ Z := by
      rw [← h, h1 p hp k hk, nodeTurn_neg]
      exact hfZ _ (hT p hp k hk)
    by_cases hQ : ∃ j, nodeTurn (-j) q ∈ Z
    · obtain ⟨j, hj⟩ := hQ
      obtain rfl := himg q hq j k hj hkq
      rw [h1 p hp j hk, h1 q hq j hj] at h
      exact nodeTurn_injective _ (hf (hT p hp j hk) (hT q hq j hj) (nodeTurn_injective _ h))
    · rw [patch_eq_self fun j => hZ _ fun hj => hQ ⟨j, hj⟩] at hkq
      exact absurd ⟨k, hkq⟩ hQ
  · have hp' : patch f p = p := patch_eq_self fun j => hZ _ fun hj => hP ⟨j, hj⟩
    by_cases hQ : ∃ j, nodeTurn (-j) q ∈ Z
    · obtain ⟨j, hj⟩ := hQ
      refine absurd ⟨j, ?_⟩ hP
      rw [← hp', h, h1 q hq j hj, nodeTurn_neg]
      exact hfZ _ (hT q hq j hj)
    · rwa [hp', patch_eq_self fun j => hZ _ fun hj => hQ ⟨j, hj⟩] at h

end Clasper.ModelBridge
