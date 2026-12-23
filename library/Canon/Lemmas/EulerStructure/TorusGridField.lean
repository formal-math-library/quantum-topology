/-
The singular vector field of the two-torus triangulated by a grid.
-/
import Canon.Lemmas.Triangulation.TorusGrid

/-!
# The singular vector field of the triangulated two-torus

The torus `ℝ² / ℤ²` is triangulated by nine squares cut along their diagonals
(`AbstractSimplicialComplex.torusGridHomeomorph`), and its tangent bundle is trivialised by the
coordinate frame.  On the standard simplex the vector field with components
`y k * (∑ l, y l ^ 2 - y k)` is tangent to every face and vanishes at the barycentres of the
faces.  Its image under the differential of the triangulation is a vector field on the whole
torus, continuous across the simplices, whose coefficients are written out here
(`AbstractSimplicialComplex.torusGridSingularCoeff`).

On a simplex of the square with lower left vertex in the column `i` the first coefficient is a
third of the weight of the field in the column `i + 1`.  The weights `a` of the columns of the
point and the weights `c` of the columns of the field vanish in the column `i + 2`, the `a` have
sum one and the `c` have sum zero, so this weight is the cyclic sum
`∑ p, (a p * c (p + 1) - a (p + 1) * c p)`, an expression which does not mention the square.

## Main results

* `AbstractSimplicialComplex.continuous_torusGridSingularCoeff`: the coefficients are continuous.
* `AbstractSimplicialComplex.torusGridSingularCoeff_eq`: the field with these coefficients is, at
  every point of every closed simplex, the image of the vector `y k * (∑ l, y l ^ 2 - y k)` under
  any derivative of the triangulation within this simplex.
* `AbstractSimplicialComplex.exists_int_of_torusGridSingularCoeff_eq_zero`: the field vanishes
  only at points whose coordinates are multiples of `1 / 18`.
-/

open Set Topology
open scoped Manifold

namespace AbstractSimplicialComplex

open Manifold.FlatTorus

/-- The cyclic sum `∑ p, (a p * c (p + 1) - a (p + 1) * c p)` of two families indexed by three
indices. -/
def cyclicArea (a c : Fin 3 → ℝ) : ℝ := ∑ p, (a p * c (p + 1) - a (p + 1) * c p)

/-- In `Fin 3`, adding one twice is adding two. -/
theorem fin_three_add_one_add_one (i : Fin 3) : i + 1 + 1 = i + 2 := by revert i; decide

/-- If `a` and `c` vanish at the index `i + 2`, the `a` have sum one and the `c` have sum zero,
the cyclic sum is `c (i + 1)`. -/
theorem cyclicArea_eq {a c : Fin 3 → ℝ} {i : Fin 3} (ha : a (i + 2) = 0) (hc : c (i + 2) = 0)
    (hasum : ∑ p, a p = 1) (hcsum : ∑ p, c p = 0) : cyclicArea a c = c (i + 1) := by
  unfold cyclicArea
  rw [sum_fin_three_cyclic _ i] at hasum hcsum ⊢
  rw [fin_three_add_one_add_one, fin_three_add_two_add_one, ha, hc]
  rw [ha] at hasum
  rw [hc] at hcsum
  have h1 : a i = 1 - a (i + 1) := by linarith
  have h2 : c i = -c (i + 1) := by linarith
  rw [h1, h2]
  ring

/-- The vector with components `y k * (∑ l, y l ^ 2 - y k)`: the singular field of the standard
simplex at the point `y`. -/
def gridSingular (y : Fin 9 → ℝ) : Fin 9 → ℝ := fun k => y k * (∑ l, y l ^ 2 - y k)

/-- The component of index `k` of the vector `gridSingular y` vanishes when the coordinate `y k`
does. -/
theorem gridSingular_apply_of_eq_zero {y : Fin 9 → ℝ} {k : Fin 9} (h : y k = 0) :
    gridSingular y k = 0 := by
  unfold gridSingular
  rw [h, zero_mul]

/-- On the hyperplane of coordinates of sum one the components of the singular field have sum
zero. -/
theorem sum_gridSingular {y : Fin 9 → ℝ} (hy : ∑ k, y k = 1) : ∑ k, gridSingular y k = 0 := by
  unfold gridSingular
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy, one_mul, ← sq, sub_self]

/-- The vector `gridSingular y` depends continuously on `y`. -/
theorem continuous_gridSingular : Continuous gridSingular :=
  continuous_pi fun k => (continuous_apply k).mul
    ((continuous_finsetSum _ fun l _ => (continuous_apply l).pow 2).sub (continuous_apply k))

/-- The barycentric coordinates of a point of the torus in its triangulation by the grid. -/
noncomputable def torusGridBarycentric (q : Manifold.FlatTorus 2) : Fin 9 → ℝ :=
  (torusGridHomeomorph.symm q).1

/-- The barycentric coordinates of the image of a point `y` of the realisation of the grid under the
homeomorphism onto the torus are `y`. -/
theorem torusGridBarycentric_homeomorph (y : torusGrid.stdRealization) :
    torusGridBarycentric (torusGridHomeomorph y) = y :=
  congrArg Subtype.val (torusGridHomeomorph.symm_apply_apply y)

/-- The barycentric coordinates of a point of the torus depend continuously on the point. -/
theorem continuous_torusGridBarycentric : Continuous torusGridBarycentric :=
  continuous_subtype_val.comp torusGridHomeomorph.symm.continuous

/-- The coefficients, in the coordinate frame, of the singular vector field of the torus
triangulated by the grid: at the point with barycentric coordinates `y`, a third of the cyclic
sums of the weights of `y` and of the vector `y k * (∑ l, y l ^ 2 - y k)`, in the columns and in
the rows. -/
noncomputable def torusGridSingularCoeff (q : Manifold.FlatTorus 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![cyclicArea (gridColWeight (torusGridBarycentric q))
        (gridColWeight (gridSingular (torusGridBarycentric q))) / 3,
      cyclicArea (gridRowWeight (torusGridBarycentric q))
        (gridRowWeight (gridSingular (torusGridBarycentric q))) / 3]

/-- The coefficients of the singular field of the triangulated torus are continuous. -/
theorem continuous_torusGridSingularCoeff : Continuous torusGridSingularCoeff := by
  have hy := continuous_torusGridBarycentric
  have hb := continuous_gridSingular.comp hy
  have key : ∀ {a c : Manifold.FlatTorus 2 → Fin 3 → ℝ}, Continuous a → Continuous c →
      Continuous fun q => cyclicArea (a q) (c q) / 3 := fun {a c} ha hc =>
    (continuous_finsetSum _ fun p _ =>
      (((continuous_apply p).comp ha).mul ((continuous_apply (p + 1)).comp hc)).sub
        (((continuous_apply (p + 1)).comp ha).mul ((continuous_apply p).comp hc))).div_const 3
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m => ?_)
  fin_cases m
  · exact key (continuous_gridColWeight.comp hy) (continuous_gridColWeight.comp hb)
  · exact key (continuous_gridRowWeight.comp hy) (continuous_gridRowWeight.comp hb)

/-- At a point of the realisation which vanishes outside the square with lower left vertex in
the column `i` and the row `j`, the coefficients of the singular field are the image of the
vector `y k * (∑ l, y l ^ 2 - y k)` under the linear part of the affine map of the square. -/
theorem torusGridSingularCoeff_eq_gridLinear (y : torusGrid.stdRealization) {i j : Fin 3}
    (hw : ∀ c r, (c = i + 2 ∨ r = j + 2) → (y : Fin 9 → ℝ) (gridVertex c r) = 0) :
    torusGridSingularCoeff (torusGridHomeomorph y) = gridLinear i j (gridSingular y) := by
  have hy := torusGrid.realization_subset_stdSimplex y.2
  have hwb : ∀ c r, (c = i + 2 ∨ r = j + 2) → gridSingular y (gridVertex c r) = 0 :=
    fun c r h => gridSingular_apply_of_eq_zero (hw c r h)
  obtain ⟨-, -, a3, -, -, b3⟩ := gridWeight_of_square hw
  obtain ⟨-, -, a3', -, -, b3'⟩ := gridWeight_of_square hwb
  unfold torusGridSingularCoeff
  rw [torusGridBarycentric_homeomorph, gridLinear_apply,
    cyclicArea_eq a3 a3' ((sum_gridColWeight _).trans hy.2)
      ((sum_gridColWeight _).trans (sum_gridSingular hy.2)),
    cyclicArea_eq b3 b3' ((sum_gridRowWeight _).trans hy.2)
      ((sum_gridRowWeight _).trans (sum_gridSingular hy.2))]

/-- **The singular field of the triangulated torus.**  Let `g` agree with the triangulation of
the torus on the closed face spanned by a simplex `s`, and let `L` be a derivative of `g` within
this face at a point `y`.  The vector with the coefficients `torusGridSingularCoeff` at the image
of `y` is the image under `L` of the vector with components `y k * (∑ l, y l ^ 2 - y k)`. -/
theorem torusGridSingularCoeff_eq {s : Finset (Fin 9)} (hs : s ∈ torusGrid.faces)
    {g : (Fin 9 → ℝ) → Manifold.FlatTorus 2}
    (hg : ∀ y : torusGrid.stdRealization, (y : Fin 9 → ℝ) ∈ closedFace s →
      g y = torusGridHomeomorph y)
    (y : torusGrid.stdRealization) (hy : (y : Fin 9 → ℝ) ∈ closedFace s)
    {L : TangentSpace 𝓘(ℝ, Fin 9 → ℝ) (y : Fin 9 → ℝ) →L[ℝ] TangentSpace (𝓡 2) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin 9 → ℝ) (𝓡 2) g (closedFace s) y L) :
    torusGridSingularCoeff (g y) =
      L (fun k => (y : Fin 9 → ℝ) k * (∑ l, (y : Fin 9 → ℝ) l ^ 2 - (y : Fin 9 → ℝ) k)) := by
  obtain ⟨i, j, h⟩ := exists_square_of_mem_torusGrid hs
  have hgp : ∀ w ∈ closedFace s, g w = proj (gridAffine i j w) := by
    intro w hw
    obtain ⟨-, -, a3, -, -, b3⟩ := gridWeight_of_square (h w hw.2).1
    exact (hg ⟨w, torusGrid.closedFace_subset_realization hs hw⟩ hw).trans
      (torusGridToTorus_eq _ a3 b3)
  have hb0 : ∀ k, k ∉ s → gridSingular y k = 0 := fun k hk =>
    gridSingular_apply_of_eq_zero (hy.2 k hk)
  have h1 := torusGrid_hasMFDerivWithinAt_apply hgp hy hL hb0 (sum_gridSingular hy.1.2)
  rw [hg y hy, torusGridSingularCoeff_eq_gridLinear y (h y hy.2).1]
  exact h1.symm

/-- A simplex of the grid has at most three vertices. -/
theorem card_le_three_of_mem_torusGrid {s : Finset (Fin 9)} (hs : s ∈ torusGrid.faces) :
    s.card ≤ 3 := by
  obtain ⟨-, i, j, h | h⟩ := hs
  · exact (Finset.card_le_card h).trans Finset.card_le_three
  · exact (Finset.card_le_card h).trans Finset.card_le_three

/-- The first coordinate of `gridAffine i j w` is `(i + a) / 3`, where `a` is the weight of `w` in
the column `i + 1`. -/
theorem gridAffine_apply_zero (i j : Fin 3) (w : Fin 9 → ℝ) :
    gridAffine i j w 0 = ((i : ℕ) + gridColWeight w (i + 1)) / 3 := rfl

/-- The second coordinate of `gridAffine i j w` is `(j + b) / 3`, where `b` is the weight of `w` in
the row `j + 1`. -/
theorem gridAffine_apply_one (i j : Fin 3) (w : Fin 9 → ℝ) :
    gridAffine i j w 1 = ((j : ℕ) + gridRowWeight w (j + 1)) / 3 := rfl

/-- **The zeros of the singular field of the triangulated torus** are barycentres of simplices:
if the field vanishes at the image of a point `x` of the plane, the coordinates of `x` are
multiples of `1 / 18`. -/
theorem exists_int_of_torusGridSingularCoeff_eq_zero {x : EuclideanSpace ℝ (Fin 2)}
    (h : torusGridSingularCoeff (proj x) = 0) (m : Fin 2) : ∃ N : ℤ, 18 * x m = N := by
  classical
  obtain ⟨y, hyx⟩ := torusGridHomeomorph.surjective (proj x)
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp y.2
  obtain ⟨i, j, hsq⟩ := exists_square_of_mem_torusGrid hs
  obtain ⟨hw, hd⟩ := hsq y hys.2
  have hy := hys.1
  -- the singular vector vanishes at `y`
  have hb : gridSingular y = 0 := by
    refine eq_zero_of_gridLinear_eq_zero
      (fun c r hcr => gridSingular_apply_of_eq_zero (hw c r hcr))
      (hd.imp gridSingular_apply_of_eq_zero gridSingular_apply_of_eq_zero)
      (sum_gridSingular hy.2) ?_
    rw [← torusGridSingularCoeff_eq_gridLinear y hw, hyx]
    exact h
  -- so the coordinates of `y` take one non-zero value
  set σ : ℝ := ∑ l, (y : Fin 9 → ℝ) l ^ 2 with hσ
  have hk : ∀ k, (y : Fin 9 → ℝ) k = 0 ∨ (y : Fin 9 → ℝ) k = σ := fun k => by
    have h1 : (y : Fin 9 → ℝ) k * (σ - (y : Fin 9 → ℝ) k) = 0 := congrFun hb k
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hsum : ((Finset.univ.filter fun k => (y : Fin 9 → ℝ) k ≠ 0).card : ℝ) * σ = 1 := by
    rw [← hy.2, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk0
    · exact ((hk k).resolve_left hk0).symm
    · exact (not_not.1 hk0).symm
  have hcard : (Finset.univ.filter fun k => (y : Fin 9 → ℝ) k ≠ 0).card ≤ 3 := by
    refine (Finset.card_le_card fun k hk' => ?_).trans (card_le_three_of_mem_torusGrid hs)
    by_contra hks
    exact (Finset.mem_filter.1 hk').2 (hys.2 k hks)
  obtain ⟨N, hN⟩ : ∃ N : ℤ, 6 * σ = N := by
    have h1 : (Finset.univ.filter fun k => (y : Fin 9 → ℝ) k ≠ 0).card = 1 ∨
        (Finset.univ.filter fun k => (y : Fin 9 → ℝ) k ≠ 0).card = 2 ∨
        (Finset.univ.filter fun k => (y : Fin 9 → ℝ) k ≠ 0).card = 3 := by
      have h0 : (Finset.univ.filter fun k => (y : Fin 9 → ℝ) k ≠ 0).card ≠ 0 := fun h0 => by
        rw [h0] at hsum
        simp at hsum
      omega
    rcases h1 with h1 | h1 | h1 <;> rw [h1] at hsum
    · exact ⟨6, by push_cast at hsum ⊢; linarith⟩
    · exact ⟨3, by push_cast at hsum ⊢; linarith⟩
    · exact ⟨2, by push_cast at hsum ⊢; linarith⟩
  -- the weights of `y` are multiples of this value
  have hcol : ∀ c, ∃ n : ℕ, gridColWeight y c = n * σ := fun c => by
    refine ⟨(Finset.univ.filter fun r => (y : Fin 9 → ℝ) (gridVertex c r) ≠ 0).card, ?_⟩
    unfold gridColWeight
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hk0
    · exact (hk _).resolve_left hk0
    · exact not_not.1 hk0
  have hrow : ∀ r, ∃ n : ℕ, gridRowWeight y r = n * σ := fun r => by
    refine ⟨(Finset.univ.filter fun c => (y : Fin 9 → ℝ) (gridVertex c r) ≠ 0).card, ?_⟩
    unfold gridRowWeight
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hk0
    · exact (hk _).resolve_left hk0
    · exact not_not.1 hk0
  -- the coordinates of `x`
  obtain ⟨-, -, a3, -, -, b3⟩ := gridWeight_of_square hw
  have hxy : proj x = proj (gridAffine i j y) := by
    rw [← hyx]
    exact torusGridToTorus_eq y a3 b3
  obtain ⟨n', hn'⟩ := proj_eq_proj_iff.1 hxy m
  fin_cases m
  · obtain ⟨n, hn⟩ := hcol (i + 1)
    refine ⟨6 * ((i : ℕ) : ℤ) + n * N - 18 * n', ?_⟩
    have h2 : gridAffine i j y 0 - x 0 = n' := hn'
    rw [gridAffine_apply_zero, hn] at h2
    show 18 * x 0 = _
    push_cast
    rw [← hN]
    linarith
  · obtain ⟨n, hn⟩ := hrow (j + 1)
    refine ⟨6 * ((j : ℕ) : ℤ) + n * N - 18 * n', ?_⟩
    have h2 : gridAffine i j y 1 - x 1 = n' := hn'
    rw [gridAffine_apply_one, hn] at h2
    show 18 * x 1 = _
    push_cast
    rw [← hN]
    linarith

/-- The singular field of the triangulated torus has no zeros on the frame between the squares
of half-sides `12 / 25` and `1 / 2` about the point `(19 / 36, 19 / 36)`. -/
theorem torusGridSingularCoeff_ne_zero_of_frame {x : EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ m, |x m - 19 / 36| ≤ 1 / 2) (h2 : ∃ m, 12 / 25 ≤ |x m - 19 / 36|) :
    torusGridSingularCoeff (proj x) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := h2
  obtain ⟨N, hN⟩ := exists_int_of_torusGridSingularCoeff_eq_zero h m
  have h3 := abs_le.1 (h1 m)
  rcases le_abs.1 hm with h4 | h4
  · have e1 : ((18 : ℤ) : ℝ) < N := by push_cast; linarith
    have e2 : (N : ℝ) < ((19 : ℤ) : ℝ) := by push_cast; linarith
    have e1' : (18 : ℤ) < N := by exact_mod_cast e1
    have e2' : N < (19 : ℤ) := by exact_mod_cast e2
    omega
  · have e1 : ((0 : ℤ) : ℝ) < N := by push_cast; linarith
    have e2 : (N : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have e1' : (0 : ℤ) < N := by exact_mod_cast e1
    have e2' : N < (1 : ℤ) := by exact_mod_cast e2
    omega

end AbstractSimplicialComplex
