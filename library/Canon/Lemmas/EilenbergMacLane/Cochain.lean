/-
Singular cochains of an aspherical space and cochains of its fundamental group.
-/
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Covering.TransportCochainDegree
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.EilenbergMacLane.Homotopy
import Canon.Lemmas.GroupCohomology.TrivialCup

/-!
# Singular cochains and inhomogeneous cochains of the fundamental group

A path transport pulls inhomogeneous cochains of the group back to singular cochains, and a
realisation of the nerve pulls singular cochains back.  Both are maps of complexes, the second
after the first is the identity, and the homotopies of simplices to the realisations of their
edges give a cochain homotopy from the first after the second to the identity.

## Main definitions

* `EilenbergMacLane.pullback τ n`: from group cochains to singular cochains.
* `EilenbergMacLane.restrict R n`: from singular cochains to group cochains.
* `EilenbergMacLane.homotopyOperator H n`: the cochain homotopy.

## Main results

* `EilenbergMacLane.coboundary_homotopyOperator_add`: the homotopy identity.
* `EilenbergMacLane.pullback_mulAt`: the pull-back respects the products of cochains.
-/

open CategoryTheory Simplicial Opposite unitInterval SingularSimplex stdSimplex AlgebraicTopology
open groupCohomology.TrivialCup (face d_trivial_apply mulAt)

universe u

namespace EilenbergMacLane

variable {X : Type u} [TopologicalSpace X] {G : Type u} [Group G] {τ : PathTransport X G}
  {k : Type u} [CommRing k]

variable (τ) in
/-- The edge values of the image of a simplex under a morphism of the simplex category. -/
theorem edgeValue_map_op {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i j : Fin (m + 1)) :
    τ.edgeValue ((TopCat.toSSet.obj (TopCat.of X)).map θ.op s) i j =
      τ.edgeValue s (θ.toOrderHom i) (θ.toOrderHom j) := by
  refine τ.toFun_congr _ _ fun t => ?_
  change toMap ((TopCat.toSSet.obj (TopCat.of X)).map θ.op s) (stdVertexPath i j t) =
    toMap s (stdVertexPath (θ.toOrderHom i) (θ.toOrderHom j) t)
  rw [toMap_map_op_apply, map_stdVertexPath]

variable (τ k) in
/-- The pull-back of inhomogeneous cochains of the group to singular cochains along the edges
from each vertex to the next. -/
noncomputable def pullback (n : ℕ) : ((Fin n → G) → k) →ₗ[k] singularCochain X k n :=
  LinearMap.funLeft k k fun s i => τ.edgeValue s i.castSucc i.succ

/-- The value of the pull-back. -/
theorem pullback_apply {n : ℕ} (f : (Fin n → G) → k)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    pullback τ k n f s = f fun i => τ.edgeValue s i.castSucc i.succ :=
  rfl

/-- The pull-back commutes with the differentials. -/
theorem singularCoboundary_pullback {n : ℕ} (f : (Fin n → G) → k) :
    singularCoboundary k X k n (pullback τ k n f) =
      pullback τ k (n + 1) (inhomogeneousCochains.d (Rep.trivial k G k) n f) := by
  funext s
  rw [singularCoboundary_apply_eq_sum, pullback_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (d_trivial_apply f _).symm
  rw [pullback_apply]
  congr 2
  induction i using Fin.cases with
  | zero => exact funext fun l => τ.edgeValue_δ_zero s l
  | succ j => exact τ.edgeValue_δ_succ s j

variable (k) in
/-- The restriction of singular cochains to the simplices that realise the nerve. -/
noncomputable def restrict (R : ∀ n, (Fin (n + 1) → G) → C(stdSimplex ℝ (Fin (n + 1)), X))
    (n : ℕ) : singularCochain X k n →ₗ[k] ((Fin n → G) → k) :=
  LinearMap.funLeft k k fun g => ofMap (R n (Fin.partialProd g))

variable {R : ∀ n, (Fin (n + 1) → G) → C(stdSimplex ℝ (Fin (n + 1)), X)}

/-- The value of the restriction. -/
theorem restrict_apply {n : ℕ} (φ : singularCochain X k n) (g : Fin n → G) :
    restrict k R n φ g = φ (ofMap (R n (Fin.partialProd g))) :=
  rfl

/-- The partial products of a face, up to a translation. -/
theorem exists_mul_partialProd_face {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 1) → G) :
    ∃ h, (Fin.partialProd x ∘ i.succAbove) = fun l => h * Fin.partialProd (face i x) l := by
  induction i using Fin.cases with
  | zero =>
    refine ⟨x 0, funext fun l => ?_⟩
    rw [Function.comp_apply, Fin.succAbove_zero, Fin.partialProd_succ']
    rfl
  | succ j =>
    refine ⟨1, funext fun l => ?_⟩
    rw [one_mul]
    exact (congrFun (Fin.partialProd_contractNth x j) l).symm

/-- The restriction commutes with the differentials. -/
theorem d_restrict (hR : ∀ n, IsRealization τ n (R n))
    (hface : ∀ n v i, (R (n + 1) v).comp (faceInclusion i) = R n (v ∘ i.succAbove))
    {n : ℕ} (φ : singularCochain X k n) :
    inhomogeneousCochains.d (Rep.trivial k G k) n (restrict k R n φ) =
      restrict k R (n + 1) (singularCoboundary k X k n φ) := by
  funext x
  rw [restrict_apply, singularCoboundary_apply_eq_sum]
  refine (d_trivial_apply _ x).trans (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨h, hh⟩ := exists_mul_partialProd_face i x
  rw [restrict_apply, ← ofMap_comp_faceInclusion, hface, hh, (hR n).smul]

/-- The restriction of a pull-back is the cochain itself. -/
theorem restrict_pullback (hR : ∀ n, IsRealization τ n (R n)) {n : ℕ} (f : (Fin n → G) → k) :
    restrict k R n (pullback τ k n f) = f := by
  funext g
  rw [restrict_apply, pullback_apply]
  congr 1
  funext i
  rw [(hR n).edge, Fin.partialProd_right_inv]

variable (τ) in
/-- The partial products of the edges of a simplex are its edges from the first vertex. -/
theorem partialProd_edgeValue {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (Fin.partialProd fun i : Fin n => τ.edgeValue s i.castSucc i.succ) =
      fun l => τ.edgeValue s 0 l := by
  funext l
  induction l using Fin.induction with
  | zero => rw [Fin.partialProd_zero, τ.edgeValue_self]
  | succ i ih => rw [Fin.partialProd_succ, ih, τ.edgeValue_mul]

/-- The pull-back of a restriction reads a cochain on the realisations of the edges. -/
theorem pullback_restrict_apply {n : ℕ} (φ : singularCochain X k n)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    pullback τ k n (restrict k R n φ) s =
      φ (ofMap (R n fun l => τ.edgeValue s 0 l)) := by
  rw [pullback_apply, restrict_apply, partialProd_edgeValue τ s]

/-! ### The homotopy -/

section Homotopy

/-- The `i`-th simplex of the prism over the `(i + 1)`-st, for a face below the levels. -/
theorem prismMap_succ_map_castSucc {n : ℕ} {i : Fin (n + 1)} {j : Fin (n + 2)}
    (h : j ≤ i.castSucc) (t : stdSimplex ℝ (Fin (n + 2))) :
    prismMap i.succ (stdSimplex.map j.castSucc.succAbove t) =
      (stdSimplex.map j.succAbove (prismMap i t).1, (prismMap i t).2) := by
  let D := stdSimplex ℝ (Fin (n + 2))
  let H : C(I × D, D × I) := ⟨fun p => (p.2, p.1), by fun_prop⟩
  have := congrArg (fun s => toMap s t)
    (δ_castSucc_prismSimplex_succ H (ofMap (ContinuousMap.id D)) h)
  simpa [prismSimplex, toMap_δ, H, D] using this

/-- The `i`-th simplex of the prism, for a face above the levels. -/
theorem prismMap_castSucc_map_succ {n : ℕ} {i : Fin (n + 1)} {j : Fin (n + 2)}
    (h : i.castSucc < j) (t : stdSimplex ℝ (Fin (n + 2))) :
    prismMap i.castSucc (stdSimplex.map j.succ.succAbove t) =
      (stdSimplex.map j.succAbove (prismMap i t).1, (prismMap i t).2) := by
  let D := stdSimplex ℝ (Fin (n + 2))
  let H : C(I × D, D × I) := ⟨fun p => (p.2, p.1), by fun_prop⟩
  have := congrArg (fun s => toMap s t)
    (δ_succ_prismSimplex_castSucc H (ofMap (ContinuousMap.id D)) h)
  simpa [prismSimplex, toMap_δ, H, D] using this

variable (k) in
/-- The cochain homotopy of a family of homotopies: the alternating sum over the prism. -/
noncomputable def homotopyOperator
    (H : ∀ n, C(stdSimplex ℝ (Fin (n + 1)), X) → C(stdSimplex ℝ (Fin (n + 1)) × I, X)) (n : ℕ) :
    singularCochain X k (n + 1) →ₗ[k] singularCochain X k n where
  toFun φ s := ∑ i : Fin (n + 1),
    (-1 : ℤ) ^ (i : ℕ) • φ (ofMap ((H n (toMap s)).comp (prismMap i)))
  map_add' φ ψ := by
    funext s
    simp [Finset.sum_add_distrib]
  map_smul' r φ := by
    funext s
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

variable {H : ∀ n, C(stdSimplex ℝ (Fin (n + 1)), X) → C(stdSimplex ℝ (Fin (n + 1)) × I, X)}

/-- The value of the cochain homotopy. -/
theorem homotopyOperator_apply {n : ℕ} (φ : singularCochain X k (n + 1))
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    homotopyOperator k H n φ s = ∑ i : Fin (n + 1),
      (-1 : ℤ) ^ (i : ℕ) • φ (ofMap ((H n (toMap s)).comp (prismMap i))) :=
  rfl

variable (hH : ∀ n, IsHomotopy τ n (R n) (H n))
  (hHface : ∀ n g i y s,
    H (n + 1) g (faceInclusion i y, s) = H n (g.comp (faceInclusion i)) (y, s))

include hH in
/-- The top of the prism over a simplex is the realisation of its edges. -/
theorem prism_top {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (H n (toMap s)).comp (prismLevel 0) = R n fun l => τ.edgeValue s 0 l :=
  ContinuousMap.ext fun t => by
    rw [ContinuousMap.comp_apply, prismLevel_zero, (hH n).one, ofMap_toMap]

include hH in
/-- The bottom of the prism over a simplex is the simplex. -/
theorem prism_bottom {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ofMap ((H n (toMap s)).comp (prismLevel (n + 1))) = s :=
  (congrArg ofMap (ContinuousMap.ext fun t => by
    rw [ContinuousMap.comp_apply, prismLevel_succ, (hH n).zero])).trans (ofMap_toMap s)

include hH hHface in
/-- **The homotopy identity** in positive degrees. -/
theorem coboundary_homotopyOperator_add {n : ℕ} (φ : singularCochain X k (n + 1)) :
    singularCoboundary k X k n (homotopyOperator k H n φ) +
        homotopyOperator k H (n + 1) (singularCoboundary k X k (n + 1) φ) =
      pullback τ k (n + 1) (restrict k R (n + 1) φ) - φ := by
  funext s
  have key := sum_prism_faces n
    (fun i j => φ ((TopCat.toSSet.obj (TopCat.of X)).δ j
      (ofMap ((H (n + 1) (toMap s)).comp (prismMap i)))))
    (fun j i => φ (ofMap
      ((H n (toMap ((TopCat.toSSet.obj (TopCat.of X)).δ j s))).comp (prismMap i))))
    (fun l => φ (ofMap ((H (n + 1) (toMap s)).comp (prismLevel l))))
    (fun i => by
      rw [δ_ofMap]
      exact congrArg (φ ∘ ofMap) (ContinuousMap.ext fun t =>
        congrArg (H (n + 1) (toMap s)) (prismMap_map_castSucc i t)))
    (fun i => by
      rw [δ_ofMap]
      exact congrArg (φ ∘ ofMap) (ContinuousMap.ext fun t =>
        congrArg (H (n + 1) (toMap s)) (prismMap_map_succ i t)))
    (fun i j h => by
      rw [δ_ofMap]
      refine congrArg (φ ∘ ofMap) (ContinuousMap.ext fun t => ?_)
      change H (n + 1) (toMap s) (prismMap i.succ (stdSimplex.map j.castSucc.succAbove t)) = _
      rw [prismMap_succ_map_castSucc h]
      exact (hHface n _ j _ _).trans (congrArg (fun f => H n f (prismMap i t))
        (ContinuousMap.ext fun y => (toMap_δ s j y).symm)))
    (fun i j h => by
      rw [δ_ofMap]
      refine congrArg (φ ∘ ofMap) (ContinuousMap.ext fun t => ?_)
      change H (n + 1) (toMap s) (prismMap i.castSucc (stdSimplex.map j.succ.succAbove t)) = _
      rw [prismMap_castSucc_map_succ h]
      exact (hHface n _ j _ _).trans (congrArg (fun f => H n f (prismMap i t))
        (ContinuousMap.ext fun y => (toMap_δ s j y).symm)))
  rw [Pi.add_apply, Pi.sub_apply, pullback_restrict_apply, singularCoboundary_apply_eq_sum,
    homotopyOperator_apply]
  simp only [homotopyOperator_apply, singularCoboundary_apply_eq_sum]
  rw [key, prism_top hH s, prism_bottom hH s]
  abel

include hH in
/-- **The homotopy identity** in degree zero. -/
theorem homotopyOperator_coboundary_zero (φ : singularCochain X k 0) :
    homotopyOperator k H 0 (singularCoboundary k X k 0 φ) =
      pullback τ k 0 (restrict k R 0 φ) - φ := by
  funext s
  have h0 : (TopCat.toSSet.obj (TopCat.of X)).δ 0 (ofMap ((H 0 (toMap s)).comp (prismMap 0))) =
      ofMap (R 0 fun l => τ.edgeValue s 0 l) := by
    rw [δ_ofMap, ← prism_top hH s]
    exact congrArg ofMap (ContinuousMap.ext fun t =>
      congrArg (H 0 (toMap s)) (prismMap_map_castSucc 0 t))
  have h1 : (TopCat.toSSet.obj (TopCat.of X)).δ 1 (ofMap ((H 0 (toMap s)).comp (prismMap 0))) =
      s := by
    rw [δ_ofMap]
    exact (congrArg ofMap (ContinuousMap.ext fun t =>
      congrArg (H 0 (toMap s)) (prismMap_map_succ 0 t))).trans (prism_bottom hH s)
  rw [Pi.sub_apply, pullback_restrict_apply, homotopyOperator_apply, Fin.sum_univ_one,
    Fin.val_zero, pow_zero, one_smul, singularCoboundary_zero_apply, h0, h1]

end Homotopy

/-! ### Products -/

/-- The pull-back respects the products of cochains. -/
theorem pullback_mulAt {p q : ℕ} (f : (Fin p → G) → k) (g : (Fin q → G) → k) :
    pullback τ k (p + q) (mulAt rfl f g) =
      cochainCup (LinearMap.mul k k) p q (pullback τ k p f) (pullback τ k q g) := by
  funext s
  change f _ * g _ = f _ * g _
  congr 2
  · funext i
    change τ.edgeValue s _ _ = τ.edgeValue _ i.castSucc i.succ
    rw [edgeValue_map_op]
    congr 1 <;> ext <;> simp [frontFace_val] <;> omega
  · funext i
    change τ.edgeValue s _ _ = τ.edgeValue _ i.castSucc i.succ
    rw [edgeValue_map_op]
    congr 1 <;> ext <;> simp [backFace_val] <;> omega

end EilenbergMacLane
