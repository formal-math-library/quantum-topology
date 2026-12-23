/-
The prism over a meridian disc of a solid torus.
-/
import Canon.Lemmas.AlgebraicTopology.CapChain
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.EulerStructure.DifferenceClass.TriangleTurn

/-!
# The prism of a solid torus

Let `V (θ, z)` have the period `2π` in `θ`.  The prism over a triangle around the unit disc, carried
once along `θ`, is a three-chain whose boundary is off the solid torus `‖z‖ < 2`.  Its cap product
with a two-cochain which vanishes off the solid torus is a loop along `θ`, with the value of the
cochain on the triangle in one meridian disc as its coefficient.

## Main definitions

* `SpinorCocycle.tubePrism V`: the prism.
* `SpinorCocycle.tubeLoop V z`: the loop along `θ` at the point `z` of the disc.
* `SpinorCocycle.meridianTriangle V`: the triangle around a meridian disc.

## Main results

* `SpinorCocycle.singularChainBoundary_tubePrism_mem`: the boundary is off the solid torus.
* `SpinorCocycle.capChain_tubePrism`: the cap product.
* `SpinorCocycle.tubeLoop_sub_mem`: the loops are homologous.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSimplex
open scoped Real

noncomputable section

namespace SpinorCocycle

variable {M : Type} [TopologicalSpace M] (V : C(ℝ × ℂ, M))

/-- The meridian discs, once along the solid torus. -/
def tubeHomotopy : C(unitInterval × ℂ, M) := ⟨fun p => V (2 * π * p.1, p.2), by fun_prop⟩

/-- The prism over a triangle around a meridian disc. -/
def tubePrism : singularChain M 3 :=
  prismOperator (tubeHomotopy V) 2 (Finsupp.single discTriangle 1)

/-- The loop along the solid torus at a point of the disc. -/
def tubeLoop (z : ℂ) : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ :=
  ofMap ⟨fun t => V (2 * π * t 1, z), V.continuous.comp
    ((continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)).prodMk
      continuous_const)⟩

/-- The triangle around a meridian disc. -/
def meridianTriangle : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ :=
  ofMap ((V.comp ⟨fun z => (0, z), by fun_prop⟩).comp (toMap discTriangle))

variable {V} (hV : ∀ t z, V (t + 2 * π, z) = V (t, z)) {K : Set M}
  (hK : ∀ t z, 2 ≤ ‖z‖ → V (t, z) ∉ K)

include hV in
/-- The two ends of the prism agree. -/
theorem homotopySlice_tubeHomotopy :
    homotopySlice (tubeHomotopy V) 1 = homotopySlice (tubeHomotopy V) 0 := by
  refine ContinuousMap.ext fun z => ?_
  show V (2 * π * (1 : ℝ), z) = V (2 * π * (0 : ℝ), z)
  rw [← hV (2 * π * 0), mul_zero, zero_add, mul_one]

include hV hK in
/-- The boundary of the prism is off the solid torus. -/
theorem singularChainBoundary_tubePrism_mem :
    singularChainBoundary M 3 (tubePrism V) ∈ singularChainsIn M Kᶜ 2 := by
  have h := singularChainBoundary_prismOperator_succ (tubeHomotopy V) 1
    (Finsupp.single discTriangle 1)
  rw [homotopySlice_tubeHomotopy hV, sub_self, zero_sub] at h
  refine (congrArg (· ∈ singularChainsIn M Kᶜ 2) h).mpr (neg_mem ?_)
  refine prismOperator_mem_singularChainsIn (tubeHomotopy V) 1 (S := {z | 2 ≤ ‖z‖})
    (fun z hz t => hK _ z hz) ?_
  rw [singularChainBoundary_single_succ]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1)
  rw [toMap_δ_eq]
  exact two_le_norm_toMap_discTriangle (stdFace_apply_self i t)

/-- The first coordinates of a simplex of the prism over a face of it. -/
theorem prismMap_map {m : ℕ} (i : Fin 3) (f : Fin (m + 1) → Fin 4)
    (t : stdSimplex ℝ (Fin (m + 1))) :
    prismMap i (stdSimplex.map f t) = (stdSimplex.map (i.predAbove ∘ f) t,
      coordSum (Finset.univ.filter fun j => i.castSucc < f j) t) := by
  refine Prod.ext (stdSimplex.map_comp_apply _ _ _) ((coordSum_map _ _ _).trans ?_)
  simp

include hV hK in
/-- **The cap product with the prism.** -/
theorem capChain_tubePrism {α : singularCochain M ℤ 2} (hα : ∀ τ, (∀ t, toMap τ t ∉ K) → α τ = 0) :
    capChain 1 2 3 α (tubePrism V) = Finsupp.single (tubeLoop V (corner 0))
      (α (meridianTriangle V)) := by
  have hfront : (TopCat.toSSet.obj (TopCat.of M)).map (frontFace 1 3).op
      (prismSimplex (tubeHomotopy V) discTriangle 0) = tubeLoop V (corner 0) := by
    refine ext_toMap fun t => ?_
    show toMap (prismSimplex (tubeHomotopy V) discTriangle 0)
      (stdSimplex.map (frontFace 1 3).toOrderHom t) = _
    rw [prismSimplex, tubeLoop, toMap_ofMap, toMap_ofMap]
    show V (2 * π * (prismMap 0 _).2, toMap discTriangle (prismMap 0 _).1) = V (2 * π * t 1, _)
    rw [prismMap_map]
    have h1 : (Fin.predAbove (0 : Fin 3) ∘ ⇑(frontFace 1 3).toOrderHom : Fin 2 → Fin 3) =
        fun _ => 0 := by decide
    have h2 : (Finset.univ.filter fun j : Fin 2 =>
        (0 : Fin 3).castSucc < (frontFace 1 3).toOrderHom j) = {1} := by decide
    rw [h1, h2, coe_coordSum, Finset.sum_singleton, discTriangle, tri, affineSimplex, toMap_ofMap]
    refine congrArg (fun z => V (2 * π * t 1, z)) ((affine_map _ _ t).trans ?_)
    rw [affine_apply, Fin.sum_univ_two]
    show t 0 • corner 0 + t 1 • corner 0 = corner 0
    rw [← add_smul, stdSimplex.add_eq_one, one_smul]
  have hback : (TopCat.toSSet.obj (TopCat.of M)).map (backFace 2 3).op
      (prismSimplex (tubeHomotopy V) discTriangle 0) = meridianTriangle V := by
    refine ext_toMap fun t => ?_
    show toMap (prismSimplex (tubeHomotopy V) discTriangle 0)
      (stdSimplex.map (backFace 2 3).toOrderHom t) = _
    rw [prismSimplex, meridianTriangle, toMap_ofMap, toMap_ofMap]
    show V (2 * π * (prismMap 0 _).2, toMap discTriangle (prismMap 0 _).1) =
      V (0, toMap discTriangle t)
    have h1 : (Fin.predAbove (0 : Fin 3) ∘ ⇑(backFace 2 3).toOrderHom : Fin 3 → Fin 3) = id := by
      decide
    have h2 : (Finset.univ.filter fun j : Fin 3 =>
        (0 : Fin 3).castSucc < (backFace 2 3).toOrderHom j) = Finset.univ := by decide
    rw [prismMap_map, h1, h2, coordSum_univ, stdSimplex.map_id_apply]
    simpa using hV 0 (toMap discTriangle t)
  have hside : ∀ i : Fin 3, i ≠ 0 → α ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 2 3).op
      (prismSimplex (tubeHomotopy V) discTriangle i)) = 0 := fun i hi => hα _ fun t => by
    show toMap (prismSimplex (tubeHomotopy V) discTriangle i)
      (stdSimplex.map (backFace 2 3).toOrderHom t) ∉ K
    rw [prismSimplex, toMap_ofMap]
    refine hK _ _ (two_le_norm_toMap_discTriangle (i := 0) ?_)
    rw [prismMap_map]
    have h1 : ∀ j : Fin 3, i.predAbove ((backFace 2 3).toOrderHom j) ≠ 0 := by
      decide +revert
    refine (stdSimplex_map_apply _ t 0).trans (Finset.sum_eq_zero fun j hj => ?_)
    exact absurd (Finset.mem_filter.1 hj).2 (h1 j)
  rw [tubePrism, prismOperator_single, one_smul, map_sum, Fin.sum_univ_three]
  simp only [map_smul, capChain, Finsupp.linearCombination_single, one_smul, hfront, hback,
    hside 1 (by decide), hside 2 (by decide), Finsupp.single_zero, smul_zero, add_zero]
  simp

include hV in
/-- **The loops along the solid torus are homologous.** -/
theorem tubeLoop_sub_mem (z z' : ℂ) :
    Finsupp.single (tubeLoop V z) (1 : ℤ) - Finsupp.single (tubeLoop V z') 1 ∈
      LinearMap.range (singularChainBoundary M 2) := by
  let H : C(unitInterval × stdSimplex ℝ (Fin 2), M) :=
    ⟨fun p => V (2 * π * p.2 1, (1 - (p.1 : ℝ)) • z' + (p.1 : ℝ) • z), V.continuous.comp
      ((continuous_const.mul ((continuous_apply 1).comp
        (continuous_subtype_val.comp continuous_snd))).prodMk (by fun_prop))⟩
  let ι₁ : (TopCat.toSSet.obj (TopCat.of (stdSimplex ℝ (Fin 2)))) _⦋1⦌ :=
    ofMap (ContinuousMap.id _)
  have hends : prismSimplex H ((TopCat.toSSet.obj (TopCat.of (stdSimplex ℝ (Fin 2)))).δ 0 ι₁) 0 =
      prismSimplex H ((TopCat.toSSet.obj (TopCat.of (stdSimplex ℝ (Fin 2)))).δ 1 ι₁) 0 := by
    refine ext_toMap fun t => ?_
    rw [prismSimplex, prismSimplex, toMap_ofMap, toMap_ofMap]
    show V (2 * π * (toMap ((TopCat.toSSet.obj _).δ 0 ι₁) (prismMap 0 t).1) 1, _) =
      V (2 * π * (toMap ((TopCat.toSSet.obj _).δ 1 ι₁) (prismMap 0 t).1) 1, _)
    rw [toMap_δ_eq, toMap_δ_eq, toMap_ofMap]
    show V (2 * π * stdFace 0 (prismMap 0 t).1 1, _) = V (2 * π * stdFace 1 (prismMap 0 t).1 1, _)
    have h0 := stdSimplex.add_eq_one (stdFace 0 (prismMap 0 t).1)
    rw [stdFace_apply_self, zero_add] at h0
    rw [h0, stdFace_apply_self, mul_one, mul_zero]
    exact (congrArg (fun a => V (a, _)) (zero_add (2 * π)).symm).trans (hV 0 _)
  have h : singularChainBoundary M 2 (prismOperator H 1 (Finsupp.single ι₁ 1)) =
      singularChainPush 1 (homotopySlice H 1) (Finsupp.single ι₁ 1) -
        singularChainPush 1 (homotopySlice H 0) (Finsupp.single ι₁ 1) -
          prismOperator H 0 (singularChainBoundary _ 1 (Finsupp.single ι₁ 1)) :=
    singularChainBoundary_prismOperator_succ H 0 (Finsupp.single ι₁ 1)
  have hs : singularChainBoundary (stdSimplex ℝ (Fin 2)) 1 (Finsupp.single ι₁ 1) =
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of (stdSimplex ℝ (Fin 2)))).δ 0 ι₁) 1 -
        Finsupp.single ((TopCat.toSSet.obj (TopCat.of (stdSimplex ℝ (Fin 2)))).δ 1 ι₁) 1 := by
    rw [singularChainBoundary_single_succ, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  refine ⟨_, h.trans ?_⟩
  rw [hs, map_sub, prismOperator_single, prismOperator_single, Fin.sum_univ_one,
    Fin.sum_univ_one, hends, sub_self, sub_zero, singularChainPush_single, singularChainPush_single,
    singularSimplexMap_eq_ofMap, singularSimplexMap_eq_ofMap, toMap_ofMap]
  congr 3 <;> refine ContinuousMap.ext fun t => ?_
  · show V (2 * π * t 1, (1 - (1 : ℝ)) • z' + (1 : ℝ) • z) = V (2 * π * t 1, z)
    simp
  · show V (2 * π * t 1, (1 - (0 : ℝ)) • z' + (0 : ℝ) • z) = V (2 * π * t 1, z')
    simp

end SpinorCocycle
