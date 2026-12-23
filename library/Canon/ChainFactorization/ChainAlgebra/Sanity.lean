import Canon.ChainFactorization.ChainAlgebra
import Canon.ChainFactorization.HomeoRelBoundary
import Canon.Lemmas.ChainFactorization.RealChains
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the algebra of singular chains on a monoid

* The underlying complex is that of the singular chains.
* Points multiply as elements of the monoid, in that order; the point at `1` is a unit.
* A path times the point at `0` of the real line is the constant path at `0`.
* The square of the edge of the real line is zero: its two triangles have opposite signs.
* The edge times the constant edge at `1` is its first degeneracy minus its zeroth: the sign of
  the shuffles in degree `(1, 1)`.
* For a group that does not commute the algebra does not commute.
* On the homeomorphisms fixing the boundary the product of two points is their composite, the
  second factor acting first.
* On the opposite monoid of these homeomorphisms it is their composite, the first factor acting
  first, as for the chains composed along `X → X → X`.
* The algebra of the opposite monoid is the graded opposite algebra: exchanging two chains of
  degrees `p` and `q` costs the sign `(-1)^(pq)`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite
open ChainFactorization.EilenbergZilber

namespace ChainFactorization.ChainAlgebraSanity

/-- The underlying complex. -/
theorem carrier_eq : ∀ (R : Type) [CommRing R] (G : Type) [TopologicalSpace G] [Monoid G]
    [ContinuousMul G],
    (chainAlgebra R G).X = (TopCat.singularChainComplex R).obj (TopCat.of G) :=
  fun _ _ _ _ _ _ => rfl

/-- The constant simplex at an element. -/
def elementSimplex {G : Type} [TopologicalSpace G] (n : ℕ) (g : G) :
    (TopCat.toSSet.obj (TopCat.of G)) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ g)

/-- The product of two points is the point at the product. -/
theorem points_multiply : ∀ (R : Type) [CommRing R] (G : Type) [TopologicalSpace G] [Monoid G]
    [ContinuousMul G] (g h : G),
    degreeMul (MonObj.mul (X := (chainAlgebra R G).X)) (n := 0) rfl
        (TopCat.simplexChain R (elementSimplex 0 g)) (TopCat.simplexChain R (elementSimplex 0 h)) =
      TopCat.simplexChain R (elementSimplex 0 (g * h)) := by
  intro R _ G _ _ _ g h
  refine (shuffleProduct_apply R rfl (elementSimplex 0 g) (elementSimplex 0 h)).trans ?_
  rw [Finset.powersetCard_zero, Finset.sum_singleton]
  simp only [EZ.sgn, Finset.sum_empty, Finset.range_zero, add_zero, pow_zero, one_smul,
    productTerm]
  rfl

/-- The point at `1` is a left unit on every simplex. -/
theorem one_point_mul : ∀ (R : Type) [CommRing R] (G : Type) [TopologicalSpace G] [Monoid G]
    [ContinuousMul G] (n : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of G)) _⦋n⦌),
    degreeMul (MonObj.mul (X := (chainAlgebra R G).X)) (zero_add n)
        (TopCat.simplexChain R (elementSimplex 0 (1 : G))) (TopCat.simplexChain R σ) =
      TopCat.simplexChain R σ := by
  intro R _ G _ _ _ n σ
  refine (shuffleProduct_apply R (zero_add n) (oneSimplex G 0) σ).trans ?_
  rw [Finset.powersetCard_zero, Finset.sum_singleton]
  simp only [EZ.sgn, Finset.sum_empty, Finset.range_zero, add_zero, pow_zero, one_smul,
    productTerm]
  congr 1
  rw [gop_ext (EZ.bmono ∅) monotone_id (fun x _ => by simp [EZ.lv]), show
    gop n n id monotone_id = 𝟙 _ from gop_id n]
  simp only [op_id, Functor.map_id_apply]
  exact oneSimplex_simplexMul σ

/-- The edge times the point at `0` is the constant edge at `0`. -/
theorem edge_mul_zero : ∀ (R : Type) [CommRing R],
    degreeMul (MonObj.mul (X := (chainAlgebra R ℝ).X)) (n := 1) rfl (RealChains.edge R)
        (RealChains.point R 0) =
      TopCat.simplexChain R (RealChains.constSimplex 1 0) :=
  fun R _ => RealChains.edge_mul_point_zero R

/-- The two triangles in the square of the edge cancel. -/
theorem edge_mul_edge : ∀ (R : Type) [CommRing R],
    degreeMul (MonObj.mul (X := (chainAlgebra R ℝ).X)) (n := 2) rfl (RealChains.edge R)
      (RealChains.edge R) = 0 := by
  intro R _
  refine (shuffleProduct_apply R (n := 2) rfl RealChains.edgeSimplex RealChains.edgeSimplex).trans ?_
  rw [show (Finset.range 2).powersetCard 1 = {{0}, {1}} by decide,
    Finset.sum_pair (by decide)]
  have h0 : EZ.sgn 1 ({0} : Finset ℕ) = 1 := by simp [EZ.sgn]
  have h1 : EZ.sgn 1 ({1} : Finset ℕ) = -1 := by simp [EZ.sgn]
  rw [h0, h1, one_smul, neg_one_smul, ← sub_eq_add_neg]
  refine sub_eq_zero.2 ?_
  simp only [productTerm]
  congr 1
  rw [gop_ext (EZ.bmono {0}) (EZ.lv_mono {1}) (fun x hx => by interval_cases x <;> rfl),
    gop_ext (EZ.lv_mono {0}) (EZ.bmono {1}) (fun x hx => by interval_cases x <;> rfl)]
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext t
  exact mul_comm _ _

/-- The edge times the constant edge at `1`: the triangle repeating the last vertex counts
positively and the one repeating the first negatively. -/
theorem edge_mul_constant : ∀ (R : Type) [CommRing R],
    degreeMul (MonObj.mul (X := (chainAlgebra R ℝ).X)) (n := 2) rfl (RealChains.edge R)
        (TopCat.simplexChain R (RealChains.constSimplex 1 1)) =
      TopCat.simplexChain R ((TopCat.toSSet.obj (TopCat.of ℝ)).σ 1 RealChains.edgeSimplex) -
        TopCat.simplexChain R ((TopCat.toSSet.obj (TopCat.of ℝ)).σ 0 RealChains.edgeSimplex) := by
  intro R _
  refine (shuffleProduct_apply R (n := 2) rfl RealChains.edgeSimplex
    (RealChains.constSimplex 1 1)).trans ?_
  rw [show (Finset.range 2).powersetCard 1 = {{0}, {1}} by decide,
    Finset.sum_pair (by decide)]
  have h0 : EZ.sgn 1 ({0} : Finset ℕ) = 1 := by simp [EZ.sgn]
  have h1 : EZ.sgn 1 ({1} : Finset ℕ) = -1 := by simp [EZ.sgn]
  have key : ∀ (S : Finset ℕ) (i : Fin 2),
      (∀ x : Fin 3, gop 2 1 (EZ.lv S) (EZ.lv_mono S) x = SimplexCategory.σ i x) →
      productTerm R (n := 2) RealChains.edgeSimplex (RealChains.constSimplex 1 1) S =
        TopCat.simplexChain R ((TopCat.toSSet.obj (TopCat.of ℝ)).σ i RealChains.edgeSimplex) :=
    fun S i h => by
      rw [productTerm, RealChains.constSimplex_map, show gop 2 1 (EZ.lv S) (EZ.lv_mono S) =
        SimplexCategory.σ i from SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))]
      congr 1
      apply (TopCat.toSSetObjEquiv _ _).injective
      ext t
      exact mul_one _
  rw [h0, h1, one_smul, neg_one_smul, ← sub_eq_add_neg, key {0} 1 (by decide),
    key {1} 0 (by decide)]

/-- For a group that does not commute the algebra does not commute. -/
theorem not_comm : ∀ (G : Type) [TopologicalSpace G] [Monoid G] [ContinuousMul G] (g h : G),
    g * h ≠ h * g →
    degreeMul (MonObj.mul (X := (chainAlgebra ℤ G).X)) (n := 0) rfl
        (TopCat.simplexChain ℤ (elementSimplex 0 g)) (TopCat.simplexChain ℤ (elementSimplex 0 h)) ≠
      degreeMul (MonObj.mul (X := (chainAlgebra ℤ G).X)) (n := 0) rfl
        (TopCat.simplexChain ℤ (elementSimplex 0 h))
        (TopCat.simplexChain ℤ (elementSimplex 0 g)) := by
  classical
  intro G _ _ _ g h hne e
  rw [points_multiply, points_multiply] at e
  let c : ((TopCat.singularChainComplex ℤ).obj (TopCat.of G)).X 0 ⟶ ModuleCat.of ℤ ℤ :=
    Limits.Sigma.desc fun τ => if τ = elementSimplex 0 (g * h) then 𝟙 _ else 0
  have hc : ∀ τ, c.hom (TopCat.simplexChain ℤ τ) =
      if τ = elementSimplex 0 (g * h) then 1 else 0 := fun τ => by
    refine Eq.trans (congr(ModuleCat.Hom.hom $(Limits.Sigma.ι_desc
      (fun τ => if τ = elementSimplex 0 (g * h) then 𝟙 (ModuleCat.of ℤ ℤ) else 0) τ) 1)) ?_
    split_ifs <;> simp
  have e' := congrArg c.hom e
  rw [hc, hc, if_pos rfl, if_neg] at e'
  · exact one_ne_zero e'
  · intro he
    have he' := DFunLike.congr_fun ((TopCat.toSSetObjEquiv _ _).symm.injective he)
      (stdSimplex.vertex 0)
    exact hne he'.symm

/-- In the chains on the homeomorphisms of a manifold fixing the boundary the product of two
points is the point at their composite, the second acting first. -/
theorem homeo_points_compose : ∀ (R : Type) [CommRing R] {n : ℕ} (X : BlobComplex.Manifold (n + 1))
    (f g : homeoRelBoundary X), ∃ h : homeoRelBoundary X, (∀ x, h x = f (g x)) ∧
    degreeMul (MonObj.mul (X := (chainAlgebra R (homeoRelBoundary X)).X)) (n := 0) rfl
        (TopCat.simplexChain R (elementSimplex 0 f)) (TopCat.simplexChain R (elementSimplex 0 g)) =
      TopCat.simplexChain R (elementSimplex 0 h) :=
  fun R _ _ _ f g => ⟨f * g, fun _ => rfl, points_multiply R _ f g⟩

/-- On the opposite monoid of the homeomorphisms fixing the boundary the product of two points
is the point at their composite, the first acting first. -/
theorem homeo_points_first_first : ∀ (R : Type) [CommRing R] {n : ℕ}
    (X : BlobComplex.Manifold (n + 1)) (f g : homeoRelBoundary X),
    ∃ h : homeoRelBoundary X, (∀ x, h x = g (f x)) ∧
    degreeMul (MonObj.mul (X := (chainAlgebra R (homeoRelBoundary X)ᵐᵒᵖ).X)) (n := 0) rfl
        (TopCat.simplexChain R (elementSimplex 0 (MulOpposite.op f)))
        (TopCat.simplexChain R (elementSimplex 0 (MulOpposite.op g))) =
      TopCat.simplexChain R (elementSimplex 0 (MulOpposite.op h)) :=
  fun R _ _ _ f g => ⟨g * f, fun _ => rfl, points_multiply R _ _ _⟩

/-- The complement of a set of steps has the opposite shuffle sign, up to `(-1)^(pq)`. -/
theorem sgn_compl {p q : ℕ} {S : Finset ℕ} (hS : S ∈ (Finset.range (p + q)).powersetCard p) :
    EZ.sgn q (Finset.range (p + q) \ S) = (-1) ^ (p * q) * EZ.sgn p S := by
  have hS' := Finset.mem_powersetCard.1 hS
  have h := Finset.sum_sdiff (f := fun x => x) hS'.1
  have e : ∀ m, 2 * ∑ x ∈ Finset.range m, x + m = m * m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Finset.sum_range_succ]; ring_nf; ring_nf at ih; omega
  have ep := e p
  have eq := e q
  have en := e (p + q)
  rw [show (p + q) * (p + q) = p * p + 2 * (p * q) + q * q by ring] at en
  rw [EZ.sgn, EZ.sgn, ← pow_add]
  exact EZ.negpow (by omega)

/-- A simplex of the monoid as one of the opposite monoid. -/
def opSimplex {G : Type} [TopologicalSpace G] {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of G)) _⦋n⦌) : (TopCat.toSSet.obj (TopCat.of Gᵐᵒᵖ)) _⦋n⦌ :=
  (TopCat.toSSet.map (TopCat.ofHom
    ⟨MulOpposite.op, MulOpposite.continuous_op⟩ : TopCat.of G ⟶ TopCat.of Gᵐᵒᵖ)).app _ σ

/-- The algebra of the opposite monoid is the graded opposite algebra, so with `G` the
homeomorphisms fixing the boundary it is composition in the order of `X → X → X`: the product of
two simplices of `G` is `(-1)^(pq)` times their product in the other order, read in the opposite
monoid. -/
theorem opposite_product : ∀ (R : Type) [CommRing R] (G : Type) [TopologicalSpace G] [Monoid G]
    [ContinuousMul G] (p q : ℕ) (a : (TopCat.toSSet.obj (TopCat.of G)) _⦋p⦌)
    (b : (TopCat.toSSet.obj (TopCat.of G)) _⦋q⦌),
    degreeMul (MonObj.mul (X := (chainAlgebra R Gᵐᵒᵖ).X)) (add_comm q p)
        (TopCat.simplexChain R (opSimplex b)) (TopCat.simplexChain R (opSimplex a)) =
      (-1 : ℤ) ^ (p * q) • ((TopCat.singularChainComplex R).map (TopCat.ofHom
          ⟨MulOpposite.op, MulOpposite.continuous_op⟩ : TopCat.of G ⟶ TopCat.of Gᵐᵒᵖ)).f (p + q)
        (degreeMul (MonObj.mul (X := (chainAlgebra R G).X)) rfl
          (TopCat.simplexChain R a) (TopCat.simplexChain R b)) := by
  intro R _ G _ _ _ p q a b
  refine (shuffleProduct_apply R (add_comm q p) (opSimplex b) (opSimplex a)).trans ?_
  refine Eq.trans ?_ (congrArg
    (fun y => (-1 : ℤ) ^ (p * q) • ((TopCat.singularChainComplex R).map (TopCat.ofHom
      ⟨MulOpposite.op, MulOpposite.continuous_op⟩ : TopCat.of G ⟶ TopCat.of Gᵐᵒᵖ)).f (p + q) y)
    (shuffleProduct_apply R rfl a b).symm)
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_nbij' (fun S => Finset.range (p + q) \ S)
    (fun S => Finset.range (p + q) \ S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hS' := Finset.mem_powersetCard.1 hS
    simp [Finset.card_sdiff_of_subset hS'.1, hS'.2]
  · intro S hS
    have hS' := Finset.mem_powersetCard.1 hS
    simp [Finset.card_sdiff_of_subset hS'.1, hS'.2]
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.1 hS).1
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.1 hS).1
  · intro S hS
    have hS' := Finset.mem_powersetCard.1 hS
    have hc : Finset.range (p + q) \ S ∈ (Finset.range (p + q)).powersetCard p := by
      simp [Finset.card_sdiff_of_subset hS'.1, hS'.2]
    rw [map_zsmul, smul_smul]
    congr 1
    · rw [← sgn_compl hc, Finset.sdiff_sdiff_eq_self hS'.1]
    · rw [productTerm, productTerm]
      refine Eq.trans ?_ (congr(ModuleCat.Hom.hom $(SSet.ι_chainComplexMap_f _ _ _ (ModuleCat.of R R) _) 1)).symm
      congr 1
      rw [gop_ext (EZ.bmono S) (EZ.lv_mono (Finset.range (p + q) \ S)) (fun x hx => by
          have := EZ.lv_compl S x hx
          omega),
        gop_ext (EZ.bmono (Finset.range (p + q) \ S)) (EZ.lv_mono S) (fun x hx => by
          have := EZ.lv_compl S x hx
          omega)]
      apply (TopCat.toSSetObjEquiv _ _).injective
      ext t
      rfl

end ChainFactorization.ChainAlgebraSanity

end
