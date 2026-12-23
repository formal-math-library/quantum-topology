/-
Spiders: Euler structures of a path-connected finite CW complex are represented by spiders.
-/
import Canon.Lemmas.EulerStructure.Components
import Canon.Lemmas.SingularHomology.PathChain

/-!
# Spiders

A *spider* in a finite CW complex `X` is a family of singular 1-simplices `σ c`, one for every
cell `c`, running from a common point `x`, the centre of the spider, to a point of the open cell
`c`; its chain is the alternating sum `∑ c, (-1) ^ dim c • σ c`.  When the alternating number of
the cells vanishes, the chain of a spider is an Euler chain.  This file proves that on a
path-connected `X` every Euler structure is represented by a spider, with any prescribed centre
and with the points of any Euler chain that represents the Euler structure.

## Main results

* `AlgebraicTopology.exists_d_eq_simplexChain_path_trans`: the singular simplices of two paths
  and of their concatenation form a boundary.
* `AlgebraicTopology.exists_simplex_sub_homologyπ_eq`: in a path-connected space, a singular
  1-simplex can be changed, with its end points fixed, by a cycle of any homology class.
* `Topology.CWComplex.EulerChain.exists_spider`, `Topology.CWComplex.EulerStructure.exists_spider`:
  every Euler structure of a path-connected finite CW complex is represented by a spider.
-/

universe u

namespace AlgebraicTopology

open CategoryTheory

variable {X : Type u} [TopologicalSpace X]

/-- **Concatenation of paths.** The singular 1-simplices of two paths `α` from `a` to `b` and
`ρ` from `b` to `c` and of their concatenation form a boundary: `α + ρ - α · ρ ∈ im d`. -/
theorem exists_d_eq_simplexChain_path_trans {a b c : X} (α : Path a b) (ρ : Path b c) :
    ∃ w : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 2,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w =
          simplexChain (α.toContinuousMap.comp
            ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩) +
          simplexChain (ρ.toContinuousMap.comp
            ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩) -
          simplexChain ((α.trans ρ).toContinuousMap.comp
            ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩) := by
  have hinj : ∀ f g : C(stdSimplex ℝ (Fin 2), X),
      Hurewicz.mapSimplex 1 f = Hurewicz.mapSimplex 1 g → f = g := fun f g hfg =>
    ((TopCat.of X).toSSetObjEquiv _).symm.injective hfg
  have h2 := hinj ((Hurewicz.transTriangle α ρ).comp (stdFace 2)) _
    (Hurewicz.δ_two_transTriangle α ρ)
  have h0 := hinj ((Hurewicz.transTriangle α ρ).comp (stdFace 0)) _
    (Hurewicz.δ_zero_transTriangle α ρ)
  have h1 := hinj ((Hurewicz.transTriangle α ρ).comp (stdFace 1)) _
    (Hurewicz.δ_one_transTriangle α ρ)
  refine ⟨simplexChain (Hurewicz.transTriangle α ρ), ?_⟩
  rw [d_simplexChain, Fin.sum_univ_three, h0, h1, h2]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, Fin.val_two,
    even_two, Even.neg_pow, one_pow]
  abel

/-- **Changing a path by a homology class.** In a path-connected space, for every singular
1-simplex `σ` and every class `g` of the first homology group there is a singular 1-simplex
`σ'` with the end points of `σ` such that `σ' - σ` is a cycle of class `g`: the simplex `σ'` is a
loop of class `g` followed by `σ`. -/
theorem exists_simplex_sub_homologyπ_eq [PathConnectedSpace X]
    (σ : C(stdSimplex ℝ (Fin 2), X))
    (g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    ∃ (σ' : C(stdSimplex ℝ (Fin 2), X))
      (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1),
      σ' (stdSimplex.vertex 0) = σ (stdSimplex.vertex 0) ∧
      σ' (stdSimplex.vertex 1) = σ (stdSimplex.vertex 1) ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
          simplexChain σ' - simplexChain σ ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = g := by
  have e0 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) = 0 := by
    rw [← Hurewicz.homeo_symm_zero, Homeomorph.apply_symm_apply]
  have e1 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) = 1 := by
    rw [← Hurewicz.homeo_symm_one, Homeomorph.apply_symm_apply]
  -- a loop of class `g` at the starting point of `σ`
  obtain ⟨q, hq⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ)
    (σ (stdSimplex.vertex 0)) g
  induction q using Additive.rec with | ofMul q =>
  induction q using Path.Homotopic.Quotient.ind with | mk l =>
  obtain ⟨τ, zτ, hτ0, hτ1, hzτ, hcls⟩ := exists_cycles_homologyπ_eq_loopClass l
  -- the paths of the loop and of `σ`
  let α : Path (τ (stdSimplex.vertex 0)) (σ (stdSimplex.vertex 0)) :=
    { toFun := fun t => τ (stdSimplexHomeomorphUnitInterval.symm t)
      continuous_toFun := by fun_prop
      source' := by rw [Hurewicz.homeo_symm_zero]
      target' := by rw [Hurewicz.homeo_symm_one, hτ1] }
  let ρ : Path (σ (stdSimplex.vertex 0)) (σ (stdSimplex.vertex 1)) :=
    { toFun := fun t => σ (stdSimplexHomeomorphUnitInterval.symm t)
      continuous_toFun := by fun_prop
      source' := by rw [Hurewicz.homeo_symm_zero]
      target' := by rw [Hurewicz.homeo_symm_one] }
  have hα : α.toContinuousMap.comp
      ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩ = τ := by
    ext s
    show τ (stdSimplexHomeomorphUnitInterval.symm (stdSimplexHomeomorphUnitInterval s)) = τ s
    rw [Homeomorph.symm_apply_apply]
  have hρ : ρ.toContinuousMap.comp
      ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩ = σ := by
    ext s
    show σ (stdSimplexHomeomorphUnitInterval.symm (stdSimplexHomeomorphUnitInterval s)) = σ s
    rw [Homeomorph.symm_apply_apply]
  obtain ⟨w, hw⟩ := exists_d_eq_simplexChain_path_trans α ρ
  rw [hα, hρ] at hw
  -- the loop followed by `σ`
  let σ' : C(stdSimplex ℝ (Fin 2), X) := (α.trans ρ).toContinuousMap.comp
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
  have h0 : σ' (stdSimplex.vertex 0) = σ (stdSimplex.vertex 0) := by
    show (α.trans ρ) (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) = _
    rw [e0, (α.trans ρ).source, hτ0]
  have h1 : σ' (stdSimplex.vertex 1) = σ (stdSimplex.vertex 1) := by
    show (α.trans ρ) (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) = _
    rw [e1, (α.trans ρ).target]
  have hc : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom
        (simplexChain σ' - simplexChain σ) = 0 := by
    rw [map_sub, d_simplexChain_one, d_simplexChain_one, h0, h1, sub_self]
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _ hc
  refine ⟨σ', z, h0, h1, hz, ?_⟩
  have hdiff : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom (zτ - z) = 0 := by
    rw [Torsion.homologyπ_eq_zero_iff]
    refine ⟨w, ?_⟩
    rw [hw, map_sub, hz, hzτ]
    abel
  rw [map_sub, sub_eq_zero] at hdiff
  rw [← hdiff, hcls, ← hq]

end AlgebraicTopology

namespace Topology.CWComplex

open CategoryTheory AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

omit fin in
/-- The alternating sum over the cells of a family that vanishes outside one cell `c₀` is its
term at `c₀`, with the sign of `c₀`. -/
theorem signedCellSum_ite_eq {M : Type*} [AddCommGroup M]
    [DecidableEq (Σ n, cell (Set.univ : Set X) n)] (c₀ : Σ n, cell (Set.univ : Set X) n)
    (m : M) :
    signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n => if c = c₀ then m else 0) =
      ((-1 : ℤ) ^ c₀.1) • m := by
  rw [signedCellSum_eq_finsum, finsum_eq_single _ c₀]
  · rw [if_pos rfl]
  · intro c hc
    rw [if_neg hc, smul_zero]

/-- **Spiders.** Let `η` be an Euler chain of a path-connected finite CW complex `X` and let `x`
be a point of `X`.  Then there are singular 1-simplices `σ c`, one for every cell `c`, running
from `x` to the point of `η` in `c`, such that the spider `∑ c, (-1) ^ dim c • σ c` is the chain
of an Euler chain `ξ` with the points of `η` and with trivial quotient `ξ / η`. -/
theorem EulerChain.exists_spider [PathConnectedSpace X] (η : EulerChain X) (x : X) :
    ∃ (ξ : EulerChain X) (σ : (Σ n, cell (Set.univ : Set X) n) → C(stdSimplex ℝ (Fin 2), X)),
      (∀ c, σ c (stdSimplex.vertex 0) = x) ∧ (∀ c, σ c (stdSimplex.vertex 1) = η.point c) ∧
      ξ.point = η.point ∧ ξ.chain = signedCellSum (fun c => simplexChain (σ c)) ∧
      ξ.IsQuotient η 0 := by
  classical
  -- a first spider, with the points of `η`
  choose σ₀ hσ0 hσ1 using fun c : Σ n, cell (Set.univ : Set X) n =>
    exists_simplex_of_joined (PathConnectedSpace.joined x (η.point c))
  let ξ₀ : EulerChain X :=
    { chain := signedCellSum fun c => simplexChain (σ₀ c)
      point := η.point
      point_mem := η.point_mem
      d_chain := by
        rw [d_signedCellSum_simplexChain]
        have h0 : (fun c : Σ n, cell (Set.univ : Set X) n => simplexChain
            (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (σ₀ c (stdSimplex.vertex 0)))) =
            fun _ => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) x) := by
          funext c
          rw [hσ0]
        rw [h0, signedCellSum_const, η.signedCellSum_one, zero_smul, sub_zero]
        congr 1
        funext c
        rw [hσ1] }
  obtain ⟨h, hq⟩ := η.exists_isQuotient ξ₀
  -- a cell, in which the leg of the spider is changed
  have hx : x ∈ ⋃ (n : ℕ) (j : cell (Set.univ : Set X) n), openCell n j := by
    rw [CWComplex.iUnion_openCell_eq_complex]
    exact Set.mem_univ x
  obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.1 hx
  obtain ⟨j₀, -⟩ := Set.mem_iUnion.1 hn₀
  let c₀ : Σ n, cell (Set.univ : Set X) n := ⟨n₀, j₀⟩
  obtain ⟨σ', z, h0, h1, hz, hg⟩ := exists_simplex_sub_homologyπ_eq (σ₀ c₀) (((-1 : ℤ) ^ n₀) • h)
  have hsq : ((-1 : ℤ) ^ n₀) * ((-1 : ℤ) ^ n₀) = 1 := by
    rw [← mul_pow]
    norm_num
  -- the new spider is the first one plus a cycle of class `h`
  have hsum : signedCellSum (fun c => simplexChain (Function.update σ₀ c₀ σ' c)) =
      (ξ₀.addCycle (((-1 : ℤ) ^ n₀) • z)).chain := by
    have hfun : (fun c => simplexChain (Function.update σ₀ c₀ σ' c)) =
        fun c => simplexChain (σ₀ c) +
          (if c = c₀ then simplexChain σ' - simplexChain (σ₀ c₀) else 0) := by
      funext c
      by_cases hc : c = c₀
      · subst hc
        rw [Function.update_self, if_pos rfl]
        abel
      · rw [Function.update_of_ne hc, if_neg hc, add_zero]
    rw [hfun, signedCellSum_add, signedCellSum_ite_eq]
    show _ = ξ₀.chain + _
    rw [map_zsmul, hz]
  refine ⟨ξ₀.addCycle (((-1 : ℤ) ^ n₀) • z), Function.update σ₀ c₀ σ', ?_, ?_, rfl, hsum.symm, ?_⟩
  · intro c
    by_cases hc : c = c₀
    · subst hc
      rw [Function.update_self, h0, hσ0]
    · rw [Function.update_of_ne hc, hσ0]
  · intro c
    by_cases hc : c = c₀
    · subst hc
      rw [Function.update_self, h1, hσ1]
    · rw [Function.update_of_ne hc, hσ1]
  · have hcls : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom
          (((-1 : ℤ) ^ n₀) • z) = h := by
      have h2 : ((-1 : ℤ) ^ n₀) • (((-1 : ℤ) ^ n₀) • h) = h := by
        rw [← mul_smul, hsq, one_smul]
      exact (map_zsmul _ _ _).trans ((congrArg (fun y => ((-1 : ℤ) ^ n₀) • y) hg).trans h2)
    have hq' := (ξ₀.isQuotient_addCycle _ hcls).trans hq.symm
    rwa [add_neg_cancel] at hq'

/-- **Every Euler structure is represented by a spider.** Let `e` be an Euler structure of a
path-connected finite CW complex `X` and let `x` be a point of `X`.  Then `e` is the class of an
Euler chain `ξ` whose chain is a spider with centre `x`: the alternating sum
`∑ c, (-1) ^ dim c • σ c` of singular 1-simplices `σ c` running from `x` to the point of `ξ` in
the cell `c`. -/
theorem EulerStructure.exists_spider [PathConnectedSpace X] (e : EulerStructure X) (x : X) :
    ∃ (ξ : EulerChain X) (σ : (Σ n, cell (Set.univ : Set X) n) → C(stdSimplex ℝ (Fin 2), X)),
      (∀ c, σ c (stdSimplex.vertex 0) = x) ∧ (∀ c, σ c (stdSimplex.vertex 1) = ξ.point c) ∧
      ξ.chain = signedCellSum (fun c => simplexChain (σ c)) ∧ EulerStructure.mk ξ = e := by
  obtain ⟨η, rfl⟩ := e.exists_mk_eq
  obtain ⟨ξ, σ, h0, h1, hp, hc, hq⟩ := η.exists_spider x
  exact ⟨ξ, σ, h0, fun c => by rw [h1, hp], hc, (EulerStructure.mk_eq_mk_iff ξ η).2 hq⟩

end Topology.CWComplex
