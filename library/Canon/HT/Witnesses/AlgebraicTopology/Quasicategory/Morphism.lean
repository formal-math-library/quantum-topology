import Canon.AlgebraicTopology.Quasicategory.Morphism
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SingularSet

universe u

open CategoryTheory Simplicial

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Morphism

open SSet

/-- The monotone map `Fin (n + 2) → Fin 2` sending the last vertex to `1` and all others to `0`. -/
def lastToOne (n : ℕ) : Fin (n + 2) →o Fin 2 where
  toFun i := if i = Fin.last (n + 1) then 1 else 0
  monotone' i j hij := by
    by_cases hi : i = Fin.last (n + 1)
    · have hj : j = Fin.last (n + 1) := le_antisymm (Fin.le_last j) (hi ▸ hij)
      simp [hi, hj]
    · simp only [hi, if_false]
      exact Fin.zero_le _

theorem lastToOne_apply (n : ℕ) (i : Fin (n + 2)) :
    lastToOne n i = if i = Fin.last (n + 1) then 1 else 0 :=
  rfl

/-- The `(n+1)`-simplex `(0, …, 0, 1)` of `Δ[1]`. -/
def lastToOneSimplex (n : ℕ) : (Δ[1] : SSet.{u}) _⦋n + 1⦌ :=
  stdSimplex.objMk (n := ⦋1⦌) (m := Opposite.op ⦋n + 1⦌) (lastToOne n)

/-- For every `n`, the `(n+1)`-simplex `(0, …, 0, 1)` of the standard 1-simplex `Δ[1]` (the nerve
of the poset `0 < 1`) is an `n`-morphism from the vertex `0` to the vertex `1`: its face
`Δ^{0,…,n}` is the totally degenerate `n`-simplex on `0` and its last vertex is `1`
(Groth, A short course on ∞-categories, Remark 1.16(ii)). -/
def stdSimplexOneHigherMorphism (n : ℕ) :
    SSet.HigherMorphism (Δ[1] : SSet.{u}) n (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) where
  simplex := lastToOneSimplex n
  initial := by
    ext j : 1
    rw [stdSimplex.δ_apply]
    change lastToOne n ((Fin.last (n + 1)).succAbove j) = 0
    rw [Fin.succAbove_last, lastToOne_apply, if_neg (Fin.castSucc_lt_last j).ne]
  final := by
    ext j : 1
    change lastToOne n (Fin.last (n + 1)) = 1
    rw [lastToOne_apply, if_pos rfl]

/-- The `0`-morphism of the family: the non-identity edge `0 → 1` of `Δ[1]`. -/
def stdSimplexOneEdge : SSet.HigherMorphism (Δ[1] : SSet.{u}) 0 (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 1) :=
  stdSimplexOneHigherMorphism 0

/-- The `1`-morphism of the family: the 2-simplex `(0, 0, 1)` of `Δ[1]`, the constant homotopy of
the edge `0 → 1`. -/
def stdSimplexOneTwoSimplex : SSet.HigherMorphism (Δ[1] : SSet.{u}) 1
    (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
  stdSimplexOneHigherMorphism 1

/-- The source and target vertices are distinct, so the witness is not an endomorphism of a
point. -/
theorem stdSimplexOne_vertices_ne :
    (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) ≠ stdSimplex.obj₀Equiv.symm 1 := by
  intro h
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h) (by decide)

/-- The singular simplicial set `Sing ℝ` of the real line (a Kan complex, hence an
∞-groupoid). -/
noncomputable abbrev singReal : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of ℝ)

/-- The singular `n`-simplex of `ℝ` given by a continuous function on the topological simplex. -/
noncomputable def singRealSimplex {n : ℕ} (f : C(_root_.stdSimplex ℝ (Fin (n + 1)), ℝ)) :
    singReal _⦋n⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋n⦌)).symm f

/-- The simplicial structure maps of `Sing ℝ` are precomposition with the affine maps of
topological simplices. -/
theorem singReal_map_apply {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n) (s : singReal.obj m)
    (q : _root_.stdSimplex ℝ (Fin (n.unop.len + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of ℝ) n (singReal.map g s) q =
      TopCat.toSSetObjEquiv (TopCat.of ℝ) m s (_root_.stdSimplex.map g.unop q) :=
  rfl

theorem singRealSimplex_apply {n : ℕ} (f : C(_root_.stdSimplex ℝ (Fin (n + 1)), ℝ))
    (q : _root_.stdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋n⦌) (singRealSimplex f) q = f q := by
  simp [singRealSimplex]

/-- The constant singular `0`-simplex of `ℝ` at a real number `a`. -/
noncomputable def singRealPoint (a : ℝ) : singReal _⦋0⦌ :=
  singRealSimplex (ContinuousMap.const _ a)

/-- The function `p ↦ p₂ + p₁ p₂` on the topological `2`-simplex. -/
noncomputable def homotopyFun : C(_root_.stdSimplex ℝ (Fin 3), ℝ) :=
  ⟨fun p => p 2 + p 1 * p 2, by
    have h (i : Fin 3) : Continuous fun p : _root_.stdSimplex ℝ (Fin 3) => p i :=
      (continuous_apply i).comp continuous_subtype_val
    exact (h 2).add ((h 1).mul (h 2))⟩

/-- A genuine homotopy in `Sing ℝ`: the singular `2`-simplex `p ↦ p₂ + p₁ p₂` is a `1`-morphism
(in `HigherMorphism` indexing; a `2`-morphism in Groth's count) from the point `0` to the point
`1`. Its face `Δ^{0,1}` is constant at `0`, its last vertex is `1`, and its two remaining edges
`t ↦ t` and `t ↦ t + t (1 - t)` are different paths from `0` to `1`
(Groth, A short course on ∞-categories, Remark 1.16(ii)). -/
noncomputable def singRealHomotopy :
    SSet.HigherMorphism singReal 1 (singRealPoint 0) (singRealPoint 1) where
  simplex := singRealSimplex homotopyFun
  initial := by
    apply (TopCat.toSSetObjEquiv (TopCat.of ℝ) _).injective
    ext q
    rw [SimplicialObject.δ, singReal_map_apply, singRealPoint, singReal_map_apply,
      singRealSimplex_apply, singRealSimplex_apply]
    simp +decide [homotopyFun, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  final := by
    apply (TopCat.toSSetObjEquiv (TopCat.of ℝ) _).injective
    ext q
    rw [singReal_map_apply, singRealPoint, singRealSimplex_apply, singRealSimplex_apply]
    have hc (x : Fin 1) : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 x = 2 := rfl
    simp [homotopyFun, FunOnFinite.linearMap_apply_apply, hc]

/-- The barycentre of the topological `1`-simplex. -/
noncomputable def midpoint₁ : _root_.stdSimplex ℝ (Fin 2) :=
  ⟨![1 / 2, 1 / 2], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- The homotopy `singRealHomotopy` is not the constant homotopy: its two edges `Δ^{0,2}`
(`t ↦ t`) and `Δ^{1,2}` (`t ↦ t + t (1 - t)`) are different singular `1`-simplices, as their
values `1/2` and `3/4` at the barycentre show. -/
theorem singRealHomotopy_edges_ne :
    singReal.δ 0 singRealHomotopy.simplex ≠ singReal.δ 1 singRealHomotopy.simplex := by
  intro h
  have h' : TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋1⦌)
      (singReal.δ 0 singRealHomotopy.simplex) midpoint₁ =
      TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋1⦌)
      (singReal.δ 1 singRealHomotopy.simplex) midpoint₁ := by
    rw [h]
  rw [SimplicialObject.δ, SimplicialObject.δ, singReal_map_apply, singReal_map_apply] at h'
  change TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋2⦌) (singRealSimplex homotopyFun) _ =
    TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋2⦌) (singRealSimplex homotopyFun) _ at h'
  rw [singRealSimplex_apply, singRealSimplex_apply] at h'
  have hm (i : Fin 2) : midpoint₁ i = 1 / 2 := by fin_cases i <;> rfl
  have a0 : SimplexCategory.δ (0 : Fin 3) 0 = 1 := rfl
  have a1 : SimplexCategory.δ (0 : Fin 3) 1 = 2 := rfl
  have b0 : SimplexCategory.δ (1 : Fin 3) 0 = 0 := rfl
  have b1 : SimplexCategory.δ (1 : Fin 3) 1 = 2 := rfl
  simp only [homotopyFun, ContinuousMap.coe_mk, _root_.stdSimplex.map_coe,
    FunOnFinite.linearMap_apply_apply,
    Finset.sum_filter, Quiver.Hom.unop_op, hm] at h'
  repeat erw [Fin.sum_univ_two] at h'
  simp only [a0, a1, b0, b1] at h'
  simp +decide at h'

/-- The endpoints `0` and `1` of `singRealHomotopy` are different points of `Sing ℝ`. -/
theorem singRealPoint_zero_ne_one : singRealPoint 0 ≠ singRealPoint 1 := by
  intro h
  have h' : TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋0⦌) (singRealPoint 0)
      (_root_.stdSimplex.vertex 0) =
      TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋0⦌) (singRealPoint 1)
      (_root_.stdSimplex.vertex 0) := by
    rw [h]
  rw [singRealPoint, singRealPoint, singRealSimplex_apply, singRealSimplex_apply] at h'
  norm_num at h'

end HT.Witnesses.AlgebraicTopology.Quasicategory.Morphism

