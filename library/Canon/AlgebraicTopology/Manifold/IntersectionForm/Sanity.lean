import Canon.AlgebraicTopology.Manifold.IntersectionForm
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

open CategoryTheory Opposite SimplexCategory
open scoped Manifold ContDiff

namespace AlgebraicTopology

/-- The one-point space. -/
abbrev pt : TopCat.{0} := TopCat.of PUnit

/-- Every singular simplex of the one-point space is the constant one. -/
instance (n : ℕ) : Subsingleton ((TopCat.toSSet.obj pt).obj (op (SimplexCategory.mk n))) :=
  (pt.toSSetObjEquiv _).subsingleton

/-- The empty space has no singular simplices. -/
instance (n : ℕ) :
    IsEmpty ((TopCat.toSSet.obj (TopCat.of Empty)).obj (op (SimplexCategory.mk n))) :=
  ⟨fun σ => ((TopCat.of Empty).toSSetObjEquiv _ σ (Classical.arbitrary _)).elim⟩

/-- A singular `n`-simplex of the point. -/
noncomputable def pointSimplex (n : ℕ) : (TopCat.toSSet.obj pt).obj (op (SimplexCategory.mk n)) :=
  (pt.toSSetObjEquiv _).symm (ContinuousMap.const _ PUnit.unit)

/-- Agreement with the defining formula `Q([φ], [ψ]) = ⟨φ ⌣ ψ, z⟩`, written out with the
Alexander–Whitney faces: `Σ_σ z(σ) φ(σ|[0,1,2]) ψ(σ|[2,3,4])`. -/
theorem intersectionForm_mk (X : TopCat) (z : (X.singularBoundary 3).ker)
    (φ ψ : X.singularCocycles ℤ 2) :
    intersectionForm X z (QuotientAddGroup.mk φ) (QuotientAddGroup.mk ψ) =
      (z : X.SingularChain 4).sum fun σ r => r *
        ((φ : X.SimplexCochain ℤ 2)
            ((TopCat.toSSet.obj X).map (mkOfLeComp 0 1 2 (by decide) (by decide)).op σ) *
          (ψ : X.SimplexCochain ℤ 2)
            ((TopCat.toSSet.obj X).map (mkOfLeComp 2 3 4 (by decide) (by decide)).op σ)) := by
  have h1 : subinterval (n := 2 + 2) 0 2 (by omega) = mkOfLeComp 0 1 2 (by decide) (by decide) := by
    ext i; fin_cases i <;> rfl
  have h2 : subinterval (n := 2 + 2) 2 2 le_rfl = mkOfLeComp 2 3 4 (by decide) (by decide) := by
    ext i; fin_cases i <;> rfl
  change Finsupp.linearCombination ℤ (cupProduct X ℤ 2 2 φ ψ) (z : X.SingularChain 4) = _
  simp only [Finsupp.linearCombination_apply, cupProduct, LinearMap.mk₂_apply, smul_eq_mul, h1,
    h2]

/-- Reversing the orientation negates the intersection form: `Q_{-z} = -Q_z`. -/
theorem intersectionForm_neg (X : TopCat) (z : (X.singularBoundary 3).ker)
    (a b : X.singularCohomology ℤ 2) :
    intersectionForm X (-z) a b = -intersectionForm X z a b := by
  induction a using QuotientAddGroup.induction_on with | H φ => ?_
  induction b using QuotientAddGroup.induction_on with | H ψ => ?_
  exact map_neg (Finsupp.linearCombination ℤ (cupProduct X ℤ 2 2 φ ψ)) (z : X.SingularChain 4)

/-- Degenerate case: the intersection form of the point vanishes, since `H²(pt; ℤ) = 0`. -/
theorem intersectionForm_point_eq_zero (z : (pt.singularBoundary 3).ker) :
    intersectionForm pt z = 0 := by
  have hH : ∀ a : pt.singularCohomology ℤ 2, a = 0 := fun a => by
    induction a using QuotientAddGroup.induction_on with | H φ => ?_
    refine (QuotientAddGroup.eq_zero_iff φ).mpr (AddSubgroup.mem_addSubgroupOf.mpr ?_)
    refine ⟨fun _ => (φ : pt.SimplexCochain ℤ 2) (pointSimplex 2), funext fun σ => ?_⟩
    rw [Subsingleton.elim σ (pointSimplex 2)]
    simp only [TopCat.singularCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, pow_zero, pow_one,
      one_smul, neg_smul, zero_add, Int.reduceNeg]
    abel
  exact LinearMap.ext fun a => LinearMap.ext fun b => by
    simp only [hH a, map_zero, LinearMap.zero_apply]

/-- The point is a closed 0-manifold with fundamental cycle its unique 0-simplex. -/
theorem isFundamentalCycle_point : IsFundamentalCycle pt 0 (Finsupp.single (pointSimplex 0) 1) := by
  refine ⟨trivial, fun x c _ => ⟨c (pointSimplex 0), 0, fun σ hσ => ?_⟩⟩
  obtain rfl := Subsingleton.elim σ (pointSimplex 0)
  simp only [map_zero, sub_zero, Finsupp.mem_support_iff, Finsupp.coe_sub, Finsupp.coe_smul,
    Pi.sub_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_self,
    ne_eq, not_true_eq_false] at hσ

/-- The zero chain is not a fundamental cycle of the point: `H₀(pt) = ℤ` is not generated
by 0. -/
theorem not_isFundamentalCycle_zero_point : ¬ IsFundamentalCycle pt 0 0 := by
  rintro ⟨-, h⟩
  obtain ⟨k, d, hd⟩ := h PUnit.unit (Finsupp.single (pointSimplex 0) 1) trivial
  have h0 : pt.singularBoundary 0 = 0 := Finsupp.lhom_ext fun τ r => by
    have e : (TopCat.toSSet.obj pt).δ 1 τ = (TopCat.toSSet.obj pt).δ 0 τ :=
      Subsingleton.elim _ _
    simp only [Nat.reduceAdd, TopCat.singularBoundary, Int.reduceNeg, Finsupp.smul_single,
      Int.zsmul_eq_mul, mul_one, Fin.sum_univ_succ, Fin.isValue, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, pow_zero, Finset.univ_unique, Fin.default_eq_zero, Fin.val_succ,
      Fin.val_eq_zero, zero_add, pow_one, Finsupp.single_neg, Finset.sum_neg_distrib,
      Finset.sum_singleton, Fin.succ_zero_eq_one, Finsupp.linearCombination_single, e,
      add_neg_cancel, smul_zero, LinearMap.zero_apply]
  have hmem : pointSimplex 0 ∈
      (Finsupp.single (pointSimplex 0) (1 : ℤ) - k • 0 - pt.singularBoundary 0 d).support := by
    simp only [h0, LinearMap.zero_apply, smul_zero, sub_zero, Finsupp.mem_support_iff,
      Finsupp.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true]
  exact hd _ hmem ⟨Classical.arbitrary _, rfl⟩ rfl

/-- The empty space is a closed manifold of every dimension with fundamental cycle `0`. -/
theorem isFundamentalCycle_empty (n : ℕ) : IsFundamentalCycle (TopCat.of Empty) n 0 := by
  refine ⟨?_, fun x => x.elim⟩
  cases n with
  | zero => trivial
  | succ k => intro σ; exact isEmptyElim σ

namespace CupPairingPlumbing

open Simplicial

variable {X : TopCat}

/-- Vertex `i` of the subinterval face `[j, j + l]`. -/
theorem subinterval_apply {n j l : ℕ} (h : j + l ≤ n) (i : Fin (l + 1)) :
    (subinterval j l h).toOrderHom i = ⟨i + j, by rw [len_mk]; omega⟩ := rfl

/-- Vertex `k` of the `i`-th coface. -/
theorem δ_apply {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (δ i).toOrderHom k = i.succAbove k := rfl

/-- Cochains on the 2-faces of a 5-simplex `σ`, as a function of the three vertices. -/
noncomputable def triVal {R : Type*} [Zero R] (ψ : X.SimplexCochain R 2)
    (σ : (TopCat.toSSet.obj X) _⦋5⦌) (i j k : Fin 6) : R :=
  if h : i ≤ j ∧ j ≤ k then ψ ((TopCat.toSSet.obj X).map (mkOfLeComp i j k h.1 h.2).op σ)
  else 0

/-- A 2-face of a 5-simplex is read off by its three vertices. -/
theorem triVal_eq {R : Type*} [Zero R] (ψ : X.SimplexCochain R 2)
    (σ : (TopCat.toSSet.obj X) _⦋5⦌) (f : ⦋2⦌ ⟶ ⦋5⦌) :
    ψ ((TopCat.toSSet.obj X).map f.op σ) =
      triVal ψ σ (f.toOrderHom 0) (f.toOrderHom 1) (f.toOrderHom 2) := by
  have h : f.toOrderHom 0 ≤ f.toOrderHom 1 ∧ f.toOrderHom 1 ≤ f.toOrderHom 2 :=
    ⟨f.toOrderHom.monotone (by decide), f.toOrderHom.monotone (by decide)⟩
  have e : f = mkOfLeComp _ _ _ h.1 h.2 := by ext i; fin_cases i <;> rfl
  simp only [triVal, dif_pos h, ← e]

end CupPairingPlumbing

namespace CupPairingPlumbing

open Simplicial

variable {X : TopCat}

/-- `⟨δγ, c⟩ = ⟨γ, ∂c⟩`. -/
theorem kroneckerPairing_coboundary {F : Type*} [AddCommGroup F] (n : ℕ)
    (c : X.SingularChain (n + 1)) (γ : X.SimplexCochain F n) :
    kroneckerPairing X F (n + 1) c (X.singularCoboundary F n γ) =
      kroneckerPairing X F n (X.singularBoundary n c) γ := by
  have h : Finsupp.linearCombination ℤ (X.singularCoboundary F n γ) =
      Finsupp.linearCombination ℤ γ ∘ₗ X.singularBoundary n :=
    Finsupp.lhom_ext fun σ r => by
      simp only [TopCat.singularBoundary, TopCat.singularCoboundary, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
        Finsupp.linearCombination_single, map_sum, map_zsmul, one_smul, Finset.smul_sum,
        smul_comm r]
  exact LinearMap.congr_fun h c

/-- The Leibniz rule in bidegree `(2, 2)`, `δ(φ ⌣ ψ) = δφ ⌣ ψ + φ ⌣ δψ`. -/
theorem coboundary_cupProduct {R : Type*} [CommRing R] (φ ψ : X.SimplexCochain R 2)
    (σ : (TopCat.toSSet.obj X) _⦋5⦌) :
    X.singularCoboundary R 4 (cupProduct X R 2 2 φ ψ) σ =
      cupProduct X R 3 2 (X.singularCoboundary R 2 φ) ψ σ +
        cupProduct X R 2 3 φ (X.singularCoboundary R 2 ψ) σ := by
  simp only [cupProduct, TopCat.singularCoboundary, LinearMap.mk₂_apply, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp, Fin.sum_univ_succ,
    Fin.sum_univ_zero, triVal_eq φ σ, triVal_eq ψ σ, comp_toOrderHom, OrderHom.comp_coe,
    Function.comp_apply, δ_apply, subinterval_apply]
  simp only [Int.reduceNeg, Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    pow_zero, Fin.succAbove, Fin.castSucc_zero, lt_self_iff_false, ↓reduceIte,
    Fin.succ_zero_eq_one, Nat.one_mod, add_zero, Fin.mk_one, Fin.castSucc_one, not_lt_zero,
    Fin.succ_one_eq_two, Nat.mod_succ, Fin.reduceFinMk, one_smul, pow_one, Fin.lt_def,
    Order.lt_one_iff, Fin.zero_eta, neg_smul, even_two, Even.neg_pow, one_pow, Order.lt_two_iff,
    zero_le, Std.le_refl, zero_add, Fin.reduceCastSucc, Fin.reduceSucc, Nat.reduceMod,
    Nat.not_ofNat_le_one, Int.reducePow, Nat.ofNat_pos, Nat.one_lt_ofNat,
    Nat.lt_add_one, Nat.reduceLT, OfNat.ofNat_ne_zero]
  ring

/-- The cup product of two integral singular 2-cocycles is a cocycle, i.e. its
coboundary in degree 4 vanishes. -/
theorem coboundary_cupProduct_eq_zero (φ ψ : X.singularCocycles ℤ 2) :
    X.singularCoboundary ℤ 4 (cupProduct X ℤ 2 2 φ ψ) = 0 := by
  have hφ : X.singularCoboundary ℤ 2 φ = 0 := φ.2
  have hψ : X.singularCoboundary ℤ 2 ψ = 0 := ψ.2
  funext σ
  rw [coboundary_cupProduct, hφ, hψ]
  simp only [map_zero, LinearMap.zero_apply, Pi.zero_apply, add_zero]

end CupPairingPlumbing

open CupPairingPlumbing in
/-- `Q_z` depends only on the homology class of the 4-cycle `z`: if `z - z' = ∂w`, then
`Q_z = Q_{z'}`. -/
theorem intersectionForm_eq_of_sub_eq_boundary (X : TopCat) (z z' : (X.singularBoundary 3).ker)
    (w : X.SingularChain 5) (h : (z : X.SingularChain 4) - z' = X.singularBoundary 4 w) :
    intersectionForm X z = intersectionForm X z' := by
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  induction a using QuotientAddGroup.induction_on with | H φ => ?_
  induction b using QuotientAddGroup.induction_on with | H ψ => ?_
  change Finsupp.linearCombination ℤ (cupProduct X ℤ 2 2 φ ψ) (z : X.SingularChain 4) =
    Finsupp.linearCombination ℤ (cupProduct X ℤ 2 2 φ ψ) (z' : X.SingularChain 4)
  rw [← sub_eq_zero, ← map_sub, h]
  have e := kroneckerPairing_coboundary 4 w (cupProduct X ℤ 2 2 φ ψ)
  rw [coboundary_cupProduct_eq_zero, map_zero] at e
  exact e.symm

/-- Agreement: on a fundamental cycle, `Q_N` is the cup pairing `⟨a ⌣ b, z⟩`. -/
theorem intersectionFormOfFundamentalCycle_eq (X : TopCat) (z : (X.singularBoundary 3).ker)
    (hz : IsFundamentalCycle X 4 (z : X.SingularChain 4)) :
    intersectionFormOfFundamentalCycle X z hz = intersectionForm X z := rfl

/-- Homologous fundamental cycles give the same `Q_N`. -/
theorem intersectionFormOfFundamentalCycle_eq_of_sub_eq_boundary (X : TopCat)
    (z z' : (X.singularBoundary 3).ker) (hz : IsFundamentalCycle X 4 (z : X.SingularChain 4))
    (hz' : IsFundamentalCycle X 4 (z' : X.SingularChain 4)) (w : X.SingularChain 5)
    (h : (z : X.SingularChain 4) - z' = X.singularBoundary 4 w) :
    intersectionFormOfFundamentalCycle X z hz = intersectionFormOfFundamentalCycle X z' hz' :=
  intersectionForm_eq_of_sub_eq_boundary X z z' w h

/-- Degenerate case: the zero chain is a fundamental 4-cycle of the point, since every
relative 4-cycle of the point is `0` (`∂` of the 4-simplex is the 3-simplex). -/
theorem isFundamentalCycle_zero_point_four : IsFundamentalCycle pt 4 0 := by
  refine ⟨fun σ hσ => ?_, fun x c hc => ⟨0, 0, fun σ hσ => ?_⟩⟩
  · simp only [map_zero, Finsupp.support_zero, Finset.notMem_empty] at hσ
  · exfalso
    simp only [smul_zero, sub_zero, map_zero, Finsupp.mem_support_iff] at hσ
    rw [Subsingleton.elim σ (pointSimplex 4)] at hσ
    have hcs : c = Finsupp.single (pointSimplex 4) (c (pointSimplex 4)) :=
      Finsupp.ext fun τ => by rw [Subsingleton.elim τ (pointSimplex 4), Finsupp.single_eq_same]
    have e : ∀ i, (TopCat.toSSet.obj pt).δ i (pointSimplex 4) = pointSimplex 3 :=
      fun _ => Subsingleton.elim _ _
    have h1 : (∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ)) = 1 := by decide
    have hb : pt.singularBoundary 3 c = Finsupp.single (pointSimplex 3) (c (pointSimplex 4)) := by
      rw [hcs, TopCat.singularBoundary, Finsupp.linearCombination_single]
      simp only [e, ← Finsupp.single_finsetSum, h1, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same]
    have hmem : pointSimplex 3 ∈ (pt.singularBoundary 3 c).support := by
      rw [hb, Finsupp.mem_support_iff, Finsupp.single_eq_same]
      exact hσ
    exact hc _ hmem ⟨Classical.arbitrary _, rfl⟩ rfl

/-- Degenerate case: `Q_N` of the point, on its fundamental 4-cycle `0`, vanishes. -/
theorem intersectionFormOfFundamentalCycle_point_eq_zero :
    intersectionFormOfFundamentalCycle pt 0 isFundamentalCycle_zero_point_four = 0 :=
  intersectionForm_point_eq_zero 0

end AlgebraicTopology

namespace AlgebraicTopology

open Simplicial

namespace TestRowPlumbing

/-- The affine singular `n`-simplex of the real line whose vertex `i` is the real number
`v i`, namely `x ↦ Σᵢ xᵢ vᵢ` on the standard simplex. -/
noncomputable def realSimplex (n : ℕ) (v : Fin (n + 1) → ℝ) :
    (TopCat.toSSet.obj (TopCat.of ℝ)).obj (op (SimplexCategory.mk n)) :=
  ((TopCat.of ℝ).toSSetObjEquiv _).symm
    ⟨fun x => ∑ i, (x : Fin (n + 1) → ℝ) i * v i, continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const⟩

/-- The real `n`-cochain of the real line that reads a singular simplex at its
vertex `j`. -/
noncomputable def vertexCochain (n : ℕ) (j : Fin (n + 1)) :
    (TopCat.of ℝ).SimplexCochain ℝ n :=
  fun τ => (TopCat.of ℝ).toSSetObjEquiv _ τ (stdSimplex.vertex j)

/-- On a face of an affine simplex, the vertex cochain reads the vertex value that the
face map picks. -/
theorem vertexCochain_map_realSimplex {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (v : Fin (n + 1) → ℝ)
    (j : Fin (m + 1)) :
    vertexCochain m j ((TopCat.toSSet.obj (TopCat.of ℝ)).map f.op (realSimplex n v)) =
      v (f.toOrderHom j) := by
  simp only [vertexCochain, realSimplex]
  erw [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply]
  rw [ContinuousMap.coe_mk, stdSimplex.map_vertex]
  simp [Pi.single_apply]
  rfl

end TestRowPlumbing

open TestRowPlumbing

/-- The Alexander–Whitney cup product on the real line. The 2-simplex is the affine
triangle with vertices `2, 3, 5`; the 1-cochains read an edge at its first and at its last
vertex. The product takes the first vertex of the front edge `[0, 1]` (that is `2`) times the
last vertex of the back edge `[1, 2]` (that is `5`): `10`. The zero map gives `0`; swapping the
front and back faces gives `3 · 3 = 9`; taking both factors on one face gives `6` or `15`.
Catalogue: ht-def-alexander-whitney-cup-product-formula. -/
theorem cupProduct_realTriangle_eq_ten :
    cupProduct (TopCat.of ℝ) ℝ 1 1 (vertexCochain 1 0) (vertexCochain 1 1)
      (realSimplex 2 ![2, 3, 5]) = 10 := by
  simp only [cupProduct, LinearMap.mk₂_apply]
  rw [vertexCochain_map_realSimplex, vertexCochain_map_realSimplex]
  have h0 : (subinterval (n := 1 + 1) 0 1 (by omega)).toOrderHom 0 = 0 := rfl
  have h1 : (subinterval (n := 1 + 1) 1 1 le_rfl).toOrderHom 1 = 2 := rfl
  rw [h0, h1]
  show (2 : ℝ) * 5 = 10
  norm_num

/-- The Kronecker pairing on the real line. The chain is `3·[2] + 4·[5]`, the two
points `2` and `5` as singular 0-simplices; the 0-cochain reads a point's value. The pairing
is `3 · 2 + 4 · 5 = 26`. The zero map gives `0`; dropping the coefficients gives `7`.
Catalogue: ht-def-kronecker-pairing. -/
theorem kroneckerPairing_realPoints_eq :
    kroneckerPairing (TopCat.of ℝ) ℝ 0
      (Finsupp.single (realSimplex 0 ![2]) 3 + Finsupp.single (realSimplex 0 ![5]) 4)
      (vertexCochain 0 0) = 26 := by
  have e : ∀ v : Fin 1 → ℝ, vertexCochain 0 0 (realSimplex 0 v) = v 0 := fun v => by
    simpa using vertexCochain_map_realSimplex (𝟙 ⦋0⦌) v 0
  change Finsupp.linearCombination ℤ (vertexCochain 0 0) (_ + _) = (26 : ℝ)
  rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, e, e]
  norm_num

/-- Relative cycles on the real line. The chain is the affine edge from `0` to `1`;
its boundary is `[1] - [0]`. It is a cycle relative to `{0, 1}`, and not relative to `{0}`,
since the endpoint `1` of the boundary lies outside `{0}`. A definition that ignored the
subset, or asked for an honest cycle, would fail one of the two halves.
Catalogue: ht-def-relative-singular-chain-complex. -/
theorem isRelativeCycle_realEdge :
    IsRelativeCycle (TopCat.of ℝ) {0, 1} (Finsupp.single (realSimplex 1 ![0, 1]) 1) ∧
      ¬ IsRelativeCycle (TopCat.of ℝ) {0} (Finsupp.single (realSimplex 1 ![0, 1]) 1) := by
  classical
  have hrange : ∀ τ : (TopCat.toSSet.obj (TopCat.of ℝ)).obj (op (SimplexCategory.mk 0)),
      Set.range ((TopCat.of ℝ).toSSetObjEquiv (op (SimplexCategory.mk 0)) τ) =
        {vertexCochain 0 0 τ} := fun τ => by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      rw [Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) w (stdSimplex.vertex 0)]
      rfl
    · rintro rfl
      exact ⟨_, rfl⟩
  have hv : ∀ i : Fin 2, vertexCochain 0 0 ((TopCat.toSSet.obj (TopCat.of ℝ)).δ i
      (realSimplex 1 ![0, 1])) = ![0, 1] (i.succAbove 0) := fun i =>
    vertexCochain_map_realSimplex (δ i) ![0, 1] 0
  have hb : (TopCat.of ℝ).singularBoundary 0 (Finsupp.single (realSimplex 1 ![0, 1]) 1) =
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of ℝ)).δ 0 (realSimplex 1 ![0, 1])) 1 -
        Finsupp.single ((TopCat.toSSet.obj (TopCat.of ℝ)).δ 1 (realSimplex 1 ![0, 1])) 1 := by
    simp [TopCat.singularBoundary, Finsupp.linearCombination_single, Fin.sum_univ_two,
      sub_eq_add_neg]
  have h0 : vertexCochain 0 0 ((TopCat.toSSet.obj (TopCat.of ℝ)).δ 0
      (realSimplex 1 ![0, 1])) = 1 := hv 0
  have h1 : vertexCochain 0 0 ((TopCat.toSSet.obj (TopCat.of ℝ)).δ 1
      (realSimplex 1 ![0, 1])) = 0 := hv 1
  constructor
  · intro σ hσ
    rw [hb] at hσ
    rcases Finset.mem_union.mp (Finsupp.support_sub hσ) with h | h <;>
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h), hrange]
    · rw [h0]
      simp
    · rw [h1]
      simp
  · intro h
    have hne : (TopCat.toSSet.obj (TopCat.of ℝ)).δ 1 (realSimplex 1 ![0, 1]) ≠
        (TopCat.toSSet.obj (TopCat.of ℝ)).δ 0 (realSimplex 1 ![0, 1]) := fun e => by
      have := h1
      rw [e, h0] at this
      exact one_ne_zero this
    have hmem : (TopCat.toSSet.obj (TopCat.of ℝ)).δ 0 (realSimplex 1 ![0, 1]) ∈
        ((TopCat.of ℝ).singularBoundary 0
          (Finsupp.single (realSimplex 1 ![0, 1]) 1)).support := by
      rw [hb, Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_same]
      simp [hne]
    have := h _ hmem
    rw [hrange, h0, Set.singleton_subset_iff] at this
    exact one_ne_zero this

/-- A fundamental 0-cycle of the two-point discrete space `Bool`. The chain
`[true] + [false]` generates `H₀(Bool, Bool ∖ {x}) = ℤ` at each of the two points: a relative
0-cycle at `x` is its coefficient at `x` times this chain, away from `x`. The empty or `False`
definition fails this test; one that asked only for a cycle passes it but fails the next test.
Catalogue: ht-def-fundamental-class-3. -/
theorem isFundamentalCycle_boolPoints :
    IsFundamentalCycle (TopCat.of Bool) 0
      (Finsupp.single (TopCat.toSSetObj₀Equiv.symm true) 1 +
        Finsupp.single (TopCat.toSSetObj₀Equiv.symm false) 1) := by
  classical
  have hne : (TopCat.toSSetObj₀Equiv (X := TopCat.of Bool)).symm true ≠
      TopCat.toSSetObj₀Equiv.symm false :=
    TopCat.toSSetObj₀Equiv.symm.injective.ne fun h => Bool.noConfusion h
  refine ⟨trivial, fun x c _ => ⟨c (TopCat.toSSetObj₀Equiv.symm x), 0, fun σ hσ => ?_⟩⟩
  rintro _ ⟨w, rfl⟩ (hw : (TopCat.of Bool).toSSetObjEquiv _ σ w = x)
  have hσx : σ = TopCat.toSSetObj₀Equiv.symm x := by
    rw [Equiv.eq_symm_apply, TopCat.toSSetObj₀Equiv_apply, ← hw]
    exact congrArg _ (Subsingleton.elim _ _)
  subst hσx
  rw [Finsupp.mem_support_iff] at hσ
  apply hσ
  cases x <;> simp [hne, hne.symm]

/-- The single point `[true]` is not a fundamental 0-cycle of the two-point discrete
space `Bool`: at the point `false` the relative cycle `[false]` is no multiple of `[true]` away
from `false`, since every singular 1-simplex of a discrete space is constant and so
`∂ = 0` in degree 1. A definition that asked only for a cycle accepts `[true]`.
Catalogue: ht-def-fundamental-class-3. -/
theorem not_isFundamentalCycle_boolTrue :
    ¬ IsFundamentalCycle (TopCat.of Bool) 0
      (Finsupp.single (TopCat.toSSetObj₀Equiv.symm true) 1) := by
  classical
  rintro ⟨-, h⟩
  obtain ⟨k, d, hd⟩ :=
    h false (Finsupp.single (TopCat.toSSetObj₀Equiv.symm false) 1) trivial
  have h0 : (TopCat.of Bool).singularBoundary 0 = 0 := Finsupp.lhom_ext fun τ r => by
    have e : (TopCat.toSSet.obj (TopCat.of Bool)).δ 1 τ = (TopCat.toSSet.obj _).δ 0 τ := by
      apply TopCat.toSSetObj₀Equiv.injective
      exact PreconnectedSpace.constant inferInstance
        ((TopCat.of Bool).toSSetObjEquiv _ τ).continuous
    simp [TopCat.singularBoundary, Fin.sum_univ_two, e]
  have hmem : TopCat.toSSetObj₀Equiv.symm false ∈
      (Finsupp.single (TopCat.toSSetObj₀Equiv.symm false) (1 : ℤ) -
        k • Finsupp.single (TopCat.toSSetObj₀Equiv.symm true) 1 -
          (TopCat.of Bool).singularBoundary 0 d).support := by
    simp [h0]
  exact hd _ hmem ⟨default, rfl⟩ rfl

end AlgebraicTopology

namespace AlgebraicTopology

/-- With `z`, its negative `-z` is a fundamental cycle too: the definition does not fix the sign,
so the choice of `z` is the choice of orientation. -/
theorem isFundamentalCycle_neg (X : TopCat) (n : ℕ) (z : X.SingularChain n)
    (hz : IsFundamentalCycle X n z) : IsFundamentalCycle X n (-z) := by
  obtain ⟨h₁, h₂⟩ := hz
  refine ⟨?_, fun x c hc => ?_⟩
  · cases n with
    | zero => trivial
    | succ k =>
      intro σ hσ
      rw [map_neg, Finsupp.support_neg] at hσ
      exact h₁ σ hσ
  · obtain ⟨k, d, hd⟩ := h₂ x c hc
    exact ⟨-k, d, by simpa only [neg_smul_neg] using hd⟩

/-- Reversing the fundamental cycle negates the intersection form: `Q_N` is fixed only once the
orientation, that is the sign of `z`, is chosen. -/
theorem intersectionFormOfFundamentalCycle_neg (X : TopCat) (z : (X.singularBoundary 3).ker)
    (hz : IsFundamentalCycle X 4 (z : X.SingularChain 4)) :
    intersectionFormOfFundamentalCycle X (-z) (isFundamentalCycle_neg X 4 _ hz) =
      -intersectionFormOfFundamentalCycle X z hz :=
  LinearMap.ext fun a => LinearMap.ext fun b => intersectionForm_neg X z a b

end AlgebraicTopology
