import Canon.AlgebraicTopology.SingularHomology.IntegralChainComplex
import Canon.Lemmas.SingularHomology.PointChains
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Tests for the singular chain complex of a topological space

* Chains: the chains of the singular `n`-simplices, degenerate ones included, form a basis of
  the group of `n`-chains; they are non-zero and pairwise different.
* Differential: the boundary of the chain of a singular simplex is the alternating sum of the
  chains of its faces, where the `i`-th face map of the standard simplex puts a zero into slot
  `i`; the differential squares to zero and vanishes on `0`-chains.
* A continuous map induces a chain map, which composes singular simplices with the map.
* Values: an empty space has no chains; a one-point space has chain groups of rank one in every
  degree, with the differential from degree `1` zero and the differential from degree `2` the
  identification of the two generators; the homology of a contractible space vanishes in
  positive degrees, and the zeroth homology of a path-connected space is infinite cyclic.
-/

namespace AlgebraicTopology.IntegralSingularChainComplex

open CategoryTheory

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-! ### Chains -/

/-- The chain `1 · σ` of a singular simplex `σ`. -/
noncomputable def simplex (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (integralSingularChainComplex X).X n :=
  simplexChain σ

variable (X n) in
/-- The group of `n`-chains is free abelian on the set of all singular `n`-simplices: the chains
of the singular simplices form a basis. -/
noncomputable def basis :
    Module.Basis C(stdSimplex ℝ (Fin (n + 1)), X) ℤ ((integralSingularChainComplex X).X n) :=
  simplexChainBasis X n

/-- The basis vector of a singular simplex is its chain. -/
theorem basis_apply (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) : basis X n σ = simplex σ :=
  simplexChainBasis_apply σ

/-- The chain of a singular simplex is not zero. -/
theorem simplex_ne_zero (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) : simplex σ ≠ 0 :=
  simplexChain_ne_zero σ

/-- Different singular simplices have different chains. -/
theorem simplex_injective :
    Function.Injective
      (simplex : C(stdSimplex ℝ (Fin (n + 1)), X) → (integralSingularChainComplex X).X n) := by
  intro σ τ h
  refine (simplexChainBasis X n).injective ?_
  rw [simplexChainBasis_apply, simplexChainBasis_apply]
  exact h

/-- The chain groups have no `2`-torsion: they are free abelian groups, not vector spaces over
the field with two elements. -/
theorem eq_zero_of_add_self_eq_zero (x : (integralSingularChainComplex X).X n) (h : x + x = 0) :
    x = 0 := by
  apply (basis X n).repr.injective
  ext σ
  have h₁ := congrArg (fun y => (basis X n).repr y σ) h
  simp only [map_add, Finsupp.add_apply, map_zero, Finsupp.zero_apply] at h₁ ⊢
  omega

/-- Degenerate simplices are not left out: the chain of the constant simplex at a point, in any
dimension, is not zero. -/
theorem simplex_const_ne_zero (x : X) (n : ℕ) :
    simplex (n := n) (ContinuousMap.const _ x) ≠ 0 :=
  simplex_ne_zero _

/-! ### The differential -/

/-- The boundary of the chain of a singular simplex `σ` is the alternating sum
`∑ (-1)^i d_i σ` of the chains of its faces `d_i σ = σ ∘ δ_i`. -/
theorem d_simplex (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) :
    ((integralSingularChainComplex X).d (n + 1) n).hom (simplex σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplex (σ.comp (stdFace i)) :=
  d_simplexChain σ

/-- The `i`-th face map of the standard simplex puts a zero into slot `i`. -/
theorem stdFace_slot (i : Fin (n + 2)) (s : stdSimplex ℝ (Fin (n + 1))) : (stdFace i s) i = 0 :=
  stdFace_apply_self i s

/-- The `i`-th face map of the standard simplex keeps the coordinates, in their order, in the
slots other than `i`. -/
theorem stdFace_other_slots (i : Fin (n + 2)) (s : stdSimplex ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) : (stdFace i s) (i.succAbove j) = s j :=
  stdFace_apply_succAbove i s j

/-- The differential squares to zero. -/
theorem d_comp_d (n : ℕ) :
    (integralSingularChainComplex X).d (n + 2) (n + 1) ≫
      (integralSingularChainComplex X).d (n + 1) n = 0 :=
  HomologicalComplex.d_comp_d _ _ _ _

/-- There are no chains in negative degrees: the differential vanishes on `0`-chains. -/
theorem d_zero (k : ℕ) : (integralSingularChainComplex X).d 0 k = 0 :=
  (integralSingularChainComplex X).shape _ _ (by simp)

/-! ### Continuous maps -/

/-- The chain map induced by a continuous map. -/
noncomputable def map (f : C(X, Y)) :
    integralSingularChainComplex X ⟶ integralSingularChainComplex Y :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
    (TopCat.ofHom f)

/-- The chain map induced by `f` sends the chain of a singular simplex `σ` to the chain of
`f ∘ σ`. -/
theorem map_simplex (f : C(X, Y)) (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ((map f).f n).hom (simplex σ) = simplex (f.comp σ) :=
  map_simplexChain f σ

/-! ### Values -/

/-- An empty space has no singular simplices, hence no chains but zero. -/
theorem subsingleton_of_isEmpty [IsEmpty X] (n : ℕ) :
    Subsingleton ((integralSingularChainComplex X).X n) := by
  have : IsEmpty C(stdSimplex ℝ (Fin (n + 1)), X) :=
    ⟨fun σ => IsEmpty.false (σ ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩)⟩
  exact (basis X n).repr.toEquiv.subsingleton

/-- A one-point space has exactly one singular simplex in each dimension: each of its chain
groups has rank one. -/
theorem finrank_punit (n : ℕ) :
    Module.finrank ℤ ((integralSingularChainComplex PUnit.{u + 1}).X n) = 1 := by
  let _ : Unique C(stdSimplex ℝ (Fin (n + 1)), PUnit.{u + 1}) :=
    ⟨⟨ContinuousMap.const _ PUnit.unit⟩, fun σ => simplex_punit_eq σ _⟩
  rw [Module.finrank_eq_card_basis (basis PUnit.{u + 1} n), Fintype.card_unique]

/-- The chain groups of a one-point space are not zero, in any degree. -/
theorem nontrivial_punit (n : ℕ) :
    Nontrivial ((integralSingularChainComplex PUnit.{u + 1}).X n) :=
  ⟨⟨simplex (ContinuousMap.const _ PUnit.unit), 0, simplex_ne_zero _⟩⟩

/-- For a one-point space the differential from degree `1` to degree `0` is zero: the two faces
of the `1`-simplex cancel. -/
theorem d_one_punit_eq_zero : (integralSingularChainComplex PUnit.{u + 1}).d 1 0 = 0 :=
  d_one_punit

/-- For a one-point space the differential from degree `2` sends the `2`-simplex to the
`1`-simplex: of its three faces, two cancel. -/
theorem d_two_punit (σ : C(stdSimplex ℝ (Fin 3), PUnit.{u + 1}))
    (τ : C(stdSimplex ℝ (Fin 2), PUnit.{u + 1})) :
    ((integralSingularChainComplex PUnit.{u + 1}).d 2 1).hom (simplex σ) = simplex τ :=
  d_two_punit_simplexChain σ τ

/-- The homology of the singular chain complex of a contractible space vanishes in positive
degrees. -/
theorem subsingleton_homology_of_contractibleSpace [ContractibleSpace X] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton ((integralSingularChainComplex X).homology n) :=
  subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{u} ℤ)) hn X

/-- The zeroth homology of the singular chain complex of a path-connected space is infinite
cyclic. -/
theorem nonempty_homology_zero_linearEquiv [PathConnectedSpace X] :
    Nonempty ((integralSingularChainComplex X).homology 0 ≃ₗ[ℤ] ℤ) :=
  ⟨(singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of ℤ (ULift.{u} ℤ)) X).trans
    ULift.moduleEquiv⟩

end AlgebraicTopology.IntegralSingularChainComplex
