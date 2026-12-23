/-
Singular chains and cochains twisted by multipliers on the edges.
-/
import Canon.Knot.TwistedIntersectionMatrix
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.SingularCohomology.Reindex

/-!
# Twisted singular chains

Let `u` give a multiplier in a commutative ring `R` to every edge of a space `X`.  The twisted
boundary of a simplex carries the face opposite the vertex `0` back along the edge from `0` to `1`,
and the twisted differential of cochains is its transpose; for the monomials of a cocycle with
values in `ℤ/m × ℤ` this is the coboundary of the twisted intersection matrices.  A map into `X`
over which the multipliers are ratios of a function `w` on points sends integral chains to twisted
chains and commutes with the boundaries.

## Main definitions

* `Knot.CassonGordon.twistedBoundary`, `Knot.CassonGordon.twistedDifferential`.
* `Knot.CassonGordon.pushTwisted f w`: the map from integral chains to twisted chains.

## Main results

* `Knot.CassonGordon.twistedBoundary_pushTwisted`: it is a chain map.
* `Knot.CassonGordon.linearCombination_twistedDifferential`: the differential is the transpose.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex

noncomputable section

namespace Knot.CassonGordon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R R' : Type*} [CommRing R]
  [CommRing R']

/-- The edge from the vertex `0` to the vertex `1` of a simplex. -/
abbrev firstEdge {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  (TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 (n + 1)).op σ

/-- The boundary of chains twisted by `u`; it vanishes in degree zero. -/
def twistedBoundary (u : singularCochain X R 1) :
    ∀ n : ℕ, ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) →ₗ[R]
      ((TopCat.toSSet.obj (TopCat.of X)) _⦋n - 1⦌ →₀ R) := fun n => match n with
  | 0 => 0
  | k + 1 => Finsupp.linearCombination R fun σ =>
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) (u (firstEdge σ)) +
        ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i.succ : ℕ)) •
          Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ i.succ σ) (1 : R)

/-- The differential of cochains twisted by `u`. -/
def twistedDifferential (u : singularCochain X R 1) (n : ℕ) :
    singularCochain X R n →ₗ[R] singularCochain X R (n + 1) where
  toFun φ σ := u (firstEdge σ) * φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) +
    ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i.succ : ℕ)) •
      φ ((TopCat.toSSet.obj (TopCat.of X)).δ i.succ σ)
  map_add' φ ψ := by
    funext σ
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, mul_add]
    abel
  map_smul' c φ := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_add,
      mul_smul_comm]
    ring

/-- For the monomials of a cocycle the differential is the twisted coboundary. -/
theorem twistedDifferential_monomial {m n : ℕ} (a : singularCochain X (ZMod m × ℤ) 1)
    (φ : singularCochain X (LaurentPolynomial ℂ) n) :
    twistedDifferential (fun e => IsTwistedIntersectionMatrix.monomial (a e)) n φ =
      IsTwistedIntersectionMatrix.twistedCoboundary a φ :=
  rfl

/-- The differential is the transpose of the boundary. -/
theorem linearCombination_twistedDifferential (u : singularCochain X R 1) (n : ℕ)
    (φ : singularCochain X R n) (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ →₀ R) :
    Finsupp.linearCombination R (twistedDifferential u n φ) c =
      Finsupp.linearCombination R φ (twistedBoundary u (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single σ r =>
    rw [twistedBoundary, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      map_smul, map_add, map_sum, Finsupp.linearCombination_single]
    congr 1
    simp only [twistedDifferential, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_zsmul,
      Finsupp.linearCombination_single, one_mul]

/-- A map of rings carries differentials to differentials. -/
theorem twistedDifferential_map (f : R →+* R') (u : singularCochain X R 1) (n : ℕ)
    (φ : singularCochain X R n) :
    twistedDifferential (fun e => f (u e)) n (fun σ => f (φ σ)) =
      fun σ => f (twistedDifferential u n φ σ) := by
  funext σ
  simp [twistedDifferential]

/-- Pulling back along a continuous map commutes with the differentials. -/
theorem twistedDifferential_comp (f : C(Y, X)) (u : singularCochain X R 1) (n : ℕ)
    (φ : singularCochain X R n) :
    twistedDifferential (fun e => u (singularSimplexMap 1 f e)) n
        (fun σ => φ (singularSimplexMap n f σ)) =
      fun σ => twistedDifferential u n φ (singularSimplexMap (n + 1) f σ) := by
  funext σ
  simp only [twistedDifferential, LinearMap.coe_mk, AddHom.coe_mk, δ_singularSimplexMap]
  congr 1

/-- The map from integral chains of `Y` to twisted chains of `X`: a simplex goes to its image,
weighted by the value of `w` at its vertex `0`. -/
def pushTwisted (f : C(Y, X)) (w : Y → R) (n : ℕ) :
    singularChain Y n →ₗ[ℤ] ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) :=
  Finsupp.linearCombination ℤ fun τ =>
    Finsupp.single (singularSimplexMap n f τ) (w (toMap τ (stdSimplex.vertex 0)))

/-- The image of a multiple of a simplex. -/
theorem pushTwisted_single (f : C(Y, X)) (w : Y → R) {n : ℕ}
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) (j : ℤ) :
    pushTwisted f w n (Finsupp.single τ j) =
      j • Finsupp.single (singularSimplexMap n f τ) (w (toMap τ (stdSimplex.vertex 0))) :=
  Finsupp.linearCombination_single ℤ j τ

/-- A vertex of a simplex reindexed along a map of vertices. -/
theorem toMap_reindex_vertex {n k : ℕ} (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌)
    (g : Fin (k + 1) → Fin (n + 1)) (j : Fin (k + 1)) :
    toMap (reindex g τ) (stdSimplex.vertex j) = toMap τ (stdSimplex.vertex (g j)) := by
  rw [reindex, toMap_ofMap]
  exact congrArg (toMap τ) (stdSimplex.map_vertex g j)

/-- **The map from integral to twisted chains commutes with the boundaries** when the multiplier
of the image of every edge is the ratio of the values of `w` at its ends. -/
theorem twistedBoundary_pushTwisted {u : singularCochain X R 1} {f : C(Y, X)} {w : Y → R}
    (hw : ∀ e : (TopCat.toSSet.obj (TopCat.of Y)) _⦋1⦌,
      w (toMap e (stdSimplex.vertex 0)) * u (singularSimplexMap 1 f e) =
        w (toMap e (stdSimplex.vertex 1)))
    (n : ℕ) (c : singularChain Y n) :
    twistedBoundary u n (pushTwisted f w n c) =
      pushTwisted f w (n - 1) (singularChainBoundary Y n c) := by
  cases n with
  | zero => simp [twistedBoundary, singularChainBoundary]
  | succ n =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add g h hg hh => rw [map_add, map_add, map_add, map_add, hg, hh]
    | single τ j =>
      rw [pushTwisted_single, map_zsmul, singularChainBoundary_single_succ, map_sum,
        Fin.sum_univ_succ, twistedBoundary, Finsupp.linearCombination_single, smul_add,
        Finset.smul_sum, smul_add, Finset.smul_sum]
      have h0 : w (toMap τ (stdSimplex.vertex 0)) * u (firstEdge (singularSimplexMap _ f τ)) =
          w (toMap ((TopCat.toSSet.obj (TopCat.of Y)).δ 0 τ) (stdSimplex.vertex 0)) := by
        have h := hw (firstEdge τ)
        rw [firstEdge, map_eq_reindex, toMap_reindex_vertex, toMap_reindex_vertex] at h
        rw [δ_eq_reindex, toMap_reindex_vertex]
        exact h
      congr 1
      · rw [map_zsmul, pushTwisted_single, δ_singularSimplexMap, Finsupp.smul_single,
          smul_eq_mul, h0]
        simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, pushTwisted_single, δ_singularSimplexMap, δ_eq_reindex i.succ τ,
          toMap_reindex_vertex, smul_comm ((-1 : ℤ) ^ (i.succ : ℕ)) j]
        refine congrArg (j • ·) ?_
        rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]
        exact congrArg (((-1 : ℤ) ^ (i.succ : ℕ)) • ·) (congrArg
          (fun v => Finsupp.single _ (w (toMap τ (stdSimplex.vertex v)))) (Fin.succAbove_ne_zero_zero
            (Fin.succ_ne_zero i)).symm)

end Knot.CassonGordon
