/-
The prism over a fundamental cycle of the incoming end, in the collar of a bordism.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.LocalCyclePush

/-!
# The prism in the collar of a bordism

The in-collar of a bordism `W` is an orientation-preserving embedding of `[0, ∞) × S`, with the
half-line first.  The prism over a fundamental cycle `y` of the incoming end `S`, between the
heights `0` and `T`, is a chain of `W` with boundary `y` at the height `T` minus `y` at the
height `0`, and it represents the orientation of `W` at the points of the collar strictly
between the two heights.

The chain is the image of `y` under the prism operator of the map `(s, x) ↦ W.inCollar (s T, x)`.
Near a point `q` of `S` the cycle `y` is an affine simplex `τ` in a chart, up to a boundary and
a chain which misses `q`, so over `q` the prism over `y` is the prism over `τ`.  The boundary of
the prism over `τ` misses a connected open set which contains the points over `q` of height
strictly between `0` and `T`, so it is enough to find its class at one of them.  At a point of
the open interior of the first simplex of the prism the other simplices do not count, and the
first one is affine in the product chart: its frame of edge vectors is `(T ∂ₛ, T ∂ₛ + b₁, …)`
for the frame `(b₁, …)` of `τ`, which has the orientation of `(∂ₛ, b₁, …)`.

## Main definitions

* `BordismB.inSlice W t`: the slice of the in-collar at the height `t`.

## Main results

* `AlgebraicTopology.exists_singularChainBoundary_prismOperator`: the prism identity in all
  degrees.
* `Orientation.exists_basis_prismFrame`: the frame of the first simplex of a prism and its
  orientation.
* `Manifold.hasFDerivAt_extChartAt_comp_halfLineMk_prod`: a map on a collar, in coordinates.
* `BordismB.isInteriorPoint_inCollar`: the points of the in-collar of positive height are
  interior points.
* `BordismB.isLocalCycleAt_single_inCollar`: the first simplex of the prism over an affine
  simplex represents the orientation of the bordism.
* `BordismB.exists_collar_prism`: the prism in the collar.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology ContDiff

universe u

noncomputable section

/-! ### Chains and the prism operator -/

namespace AlgebraicTopology

section Chains

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The boundary of a multiple of a singular simplex is carried by the image of the boundary of
the standard simplex, the points with a vanishing barycentric coordinate. -/
theorem singularChainBoundary_single_mem {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (c : ℤ) :
    singularChainBoundary X n (Finsupp.single σ c) ∈
      singularChainsIn X (SingularSimplex.toMap σ '' {r | ∃ i, r i = 0}) (n - 1) := by
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ n =>
    rw [singularChainBoundary_single_succ]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) c
    have h : (TopCat.toSSet.obj (TopCat.of X)).δ i σ = SingularSimplex.ofMap
        ((SingularSimplex.toMap σ).comp ⟨stdSimplex.map i.succAbove,
          stdSimplex.continuous_map _⟩) := by
      conv_lhs => rw [← SingularSimplex.ofMap_toMap σ]
      exact SingularSimplex.δ_ofMap _ i
    rw [h, SingularSimplex.toMap_ofMap]
    exact ⟨_, ⟨i, stdSimplex_map_apply_eq_zero _ t i fun j => Fin.succAbove_ne i j⟩, rfl⟩

/-- The value of a simplex of the prism over a singular simplex. -/
theorem toMap_prismSimplex (H : C(unitInterval × X, Y)) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i : Fin (n + 1))
    (r : stdSimplex ℝ (Fin (n + 2))) :
    SingularSimplex.toMap (prismSimplex H σ i) r =
      H ((prismMap i r).2, SingularSimplex.toMap σ (prismMap i r).1) := by
  rw [prismSimplex, SingularSimplex.toMap_ofMap]
  rfl

/-- **The prism identity**, in all degrees: the boundary of the prism over a chain `c` is
`H₁ c - H₀ c` minus a chain `r`, the prism over the boundary of `c`, which vanishes when `c` is
a cycle and is carried by every set which contains the image under `H` of `[0, 1] × S`, for a
set `S` which carries the boundary of `c`. -/
theorem exists_singularChainBoundary_prismOperator (H : C(unitInterval × X, Y)) (n : ℕ)
    (c : singularChain X n) :
    ∃ r : singularChain Y n,
      singularChainBoundary Y (n + 1) (prismOperator H n c) =
        singularChainPush n (homotopySlice H 1) c - singularChainPush n (homotopySlice H 0) c - r ∧
      (singularChainBoundary X n c = 0 → r = 0) ∧
      ∀ (S : Set X) (T : Set Y), (∀ x ∈ S, ∀ t, H (t, x) ∈ T) →
        singularChainBoundary X n c ∈ singularChainsIn X S (n - 1) →
        r ∈ singularChainsIn Y T n := by
  cases n with
  | zero =>
    exact ⟨0, by rw [singularChainBoundary_prismOperator_zero, sub_zero], fun _ => rfl,
      fun _ _ _ _ => Submodule.zero_mem _⟩
  | succ n =>
    exact ⟨prismOperator H n (singularChainBoundary X (n + 1) c),
      singularChainBoundary_prismOperator_succ H n c, fun h => by rw [h, map_zero],
      fun S T h hc => prismOperator_mem_singularChainsIn H n h hc⟩

end Chains

section Prism

variable {n : ℕ}

/-- On the simplices of the prism other than the first, the height and the first barycentric
coordinate of the projection add up to at most `1`. -/
theorem prismMap_snd_add_fst_zero_le {i : Fin (n + 1)} (hi : i ≠ 0)
    (r : stdSimplex ℝ (Fin (n + 2))) :
    ((prismMap i r).2 : ℝ) + (prismMap i r).1 0 ≤ 1 := by
  classical
  have h1 : (prismMap i r).1 0 = r 0 := by
    change stdSimplex.map i.predAbove r 0 = r 0
    rw [stdSimplex_map_apply]
    refine Finset.sum_eq_single_of_mem 0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      fun j hj hj0 => absurd (Finset.mem_filter.1 hj).2 ?_
    · exact Fin.predAbove_right_zero
    · intro h
      rcases Fin.le_or_lt j i.castSucc with hji | hji
      · rw [Fin.predAbove_of_le_castSucc _ _ hji] at h
        have h3 := congrArg Fin.val h
        rw [Fin.coe_castPred, Fin.val_zero] at h3
        exact hj0 (Fin.ext h3)
      · rw [Fin.predAbove_of_castSucc_lt _ _ hji] at h
        have h3 := congrArg Fin.val h
        rw [Fin.val_pred, Fin.val_zero] at h3
        have h4 : (i : ℕ) < j := hji
        exact hi (Fin.ext (by rw [Fin.val_zero]; omega))
  have h2 : ((prismMap i r).2 : ℝ) = ∑ k ∈ Finset.univ.filter fun k => i.castSucc < k, r k :=
    rfl
  rw [h1, h2, ← stdSimplex.sum_eq_one r, add_comm,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 2)))]
  refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
    fun k _ _ => stdSimplex.zero_le r k) _
  exact Finset.mem_erase.2 ⟨fun h => by simp [h] at hk, Finset.mem_univ _⟩

/-- The first simplex of the prism over an affine simplex, in coordinates: the point with the
barycentric coordinates `r` has the height `∑ k ≠ 0, r k`, and its projection is the point
`r 0 • a 0 + ∑ j, r (j + 1) • a j` of the affine simplex with the vertices `a`. -/
theorem affine_cons_prismMap_zero {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (a : Fin (n + 1) → E) (T : ℝ)
    (r : stdSimplex ℝ (Fin (n + 2))) :
    SingularSimplex.affine (Fin.cons ((0 : ℝ), a 0) fun j => (T, a j) : Fin (n + 2) → ℝ × E) r =
      (((prismMap (0 : Fin (n + 1)) r).2 : ℝ) * T,
        SingularSimplex.affine a (prismMap (0 : Fin (n + 1)) r).1) := by
  classical
  have h2 : ((prismMap (0 : Fin (n + 1)) r).2 : ℝ) = ∑ j : Fin (n + 1), r j.succ := by
    change ∑ k ∈ Finset.univ.filter fun k => (0 : Fin (n + 1)).castSucc < k, r k = _
    rw [Finset.sum_filter, Fin.sum_univ_succ, if_neg (by simp)]
    simp
  have h1 : SingularSimplex.affine a (prismMap (0 : Fin (n + 1)) r).1 =
      r 0 • a 0 + ∑ j : Fin (n + 1), r j.succ • a j := by
    change SingularSimplex.affine a (stdSimplex.map (0 : Fin (n + 1)).predAbove r) = _
    rw [SingularSimplex.affine_map, SingularSimplex.affine_apply, Fin.sum_univ_succ]
    simp
  rw [h1, h2, SingularSimplex.affine_apply, Fin.sum_univ_succ]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum, Finset.sum_mul]
  · simp [Prod.snd_sum]

end Prism

end AlgebraicTopology

/-! ### The frame of the first simplex of a prism -/

/-- The determinant of the frame obtained from a basis by scaling one vector by `T` and adding
the scaled vector to all the others is `T`. -/
theorem Module.Basis.det_add_smul_eq {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι] (B : Basis ι R M) (k₀ : ι) (T : R) (f : ι → M)
    (h₀ : f k₀ = T • B k₀) (h : ∀ k, k ≠ k₀ → f k = B k + T • B k₀) : B.det f = T := by
  rw [Basis.det_apply, ← Matrix.det_transpose]
  have hdet : (Matrix.diagonal fun k => if k = k₀ then T else 1 : Matrix ι ι R).det = T := by
    rw [Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ k₀ fun _ => T]
    simp
  rw [← hdet]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun k => if k = k₀ then 0 else 1) k₀
    (if_pos rfl) fun k i => ?_
  rw [Matrix.transpose_apply, Basis.toMatrix_apply]
  by_cases hk : k = k₀
  · subst hk
    rw [h₀, map_smul, Finsupp.smul_apply, Basis.repr_self, if_pos rfl, zero_mul, add_zero,
      Matrix.diagonal_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hi : k = i <;> simp [hi]
  · rw [h k hk, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self,
      Basis.repr_self, if_neg hk, one_mul, Matrix.diagonal_apply, Matrix.diagonal_apply,
      Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul, if_neg hk]
    by_cases hi : k = i <;> by_cases hi' : k₀ = i <;> simp [hi, hi']

namespace Orientation

/-- **The frame of the first simplex of a prism.**  Let `V` be a line with the basis `e` and `F`
a space with the basis `b`, and let `A` be a linear equivalence from `V × F`.  For `T > 0` the
vectors `A (T e, 0)` and `A (T e, b j)` form a basis of the target.  Its orientation is the image
under `A` of the product of the orientation of `e` and an orientation `oF` of `F` when `b` has
the orientation `oF`, and the opposite one when `b` has the orientation `-oF`. -/
theorem exists_basis_prismFrame {V F E' : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup E'] [Module ℝ E'] (e : Basis (Fin (finrank ℝ V)) ℝ V)
    (b : Basis (Fin (finrank ℝ F)) ℝ F) (hV : finrank ℝ V = 1) (v₀ : V) (hv₀ : ∀ i, e i = v₀)
    (A : (V × F) ≃ₗ[ℝ] E') {T : ℝ} (hT : 0 < T) (oF : Orientation ℝ F (Fin (finrank ℝ F))) :
    ∃ b' : Basis (Fin (finrank ℝ E')) ℝ E',
      (b.orientation = oF → b'.orientation = Orientation.reindex ℝ E' (finCongr A.finrank_eq)
        (Orientation.map (Fin (finrank ℝ (V × F))) A (Orientation.prod e.orientation oF))) ∧
      (b.orientation = -oF → b'.orientation = -Orientation.reindex ℝ E' (finCongr A.finrank_eq)
        (Orientation.map (Fin (finrank ℝ (V × F))) A (Orientation.prod e.orientation oF))) ∧
      (∀ i : Fin (finrank ℝ E'), (i : ℕ) = 0 → b' i = A (T • v₀, 0)) ∧
      ∀ (i : Fin (finrank ℝ E')) (j : Fin (finrank ℝ F)), (i : ℕ) = j + 1 →
        b' i = A (T • v₀, b j) := by
  classical
  set β : Basis (Fin (finrank ℝ (V × F))) ℝ (V × F) :=
    (e.prod b).reindex (finSumFinrankEquiv ℝ V F) with hβ
  have hβl : ∀ i, β (finSumFinrankEquiv ℝ V F (Sum.inl i)) = (v₀, 0) := fun i => by
    rw [hβ, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply, Sum.elim_inl,
      Function.comp_apply, hv₀]
    rfl
  have hβr : ∀ j, β (finSumFinrankEquiv ℝ V F (Sum.inr j)) = (0, b j) := fun j => by
    rw [hβ, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply, Sum.elim_inr,
      Function.comp_apply]
    rfl
  set k₀ : Fin (finrank ℝ (V × F)) := finSumFinrankEquiv ℝ V F (Sum.inl ⟨0, hV ▸ Nat.one_pos⟩)
    with hk₀
  set f : Fin (finrank ℝ (V × F)) → V × F := fun k =>
    if k = k₀ then T • β k₀ else β k + T • β k₀ with hf
  have hdet : β.det f = T := β.det_add_smul_eq k₀ T f (if_pos rfl) fun k hk => if_neg hk
  have hbasis := β.is_basis_iff_det.2 (by rw [hdet]; exact isUnit_iff_ne_zero.2 hT.ne')
  set b₀ : Basis (Fin (finrank ℝ (V × F))) ℝ (V × F) := Basis.mk hbasis.1 hbasis.2.ge with hb₀
  have hb₀f : ⇑b₀ = f := Basis.coe_mk _ _
  have hor : b₀.orientation = Orientation.prod e.orientation b.orientation := by
    rw [prod_basis_orientation, eq_comm, Basis.orientation_eq_iff_det_pos, hb₀f, hdet]
    exact hT
  have hor' : ((b₀.map A).reindex (finCongr A.finrank_eq)).orientation =
      Orientation.reindex ℝ E' (finCongr A.finrank_eq)
        (Orientation.map (Fin (finrank ℝ (V × F))) A
          (Orientation.prod e.orientation b.orientation)) := by
    rw [Basis.orientation_reindex, Basis.orientation_map, hor]
  refine ⟨(b₀.map A).reindex (finCongr A.finrank_eq), fun h => by rw [hor', h], fun h => ?_,
    fun i hi => ?_, fun i j hij => ?_⟩
  · have h' : oF = -b.orientation := by rw [h, neg_neg_eq]
    rw [hor', h', prod_neg_right, Orientation.map_neg, Orientation.reindex_neg, neg_neg_eq]
  · have hi' : (finCongr A.finrank_eq).symm i = k₀ := Fin.ext (by
      rw [hk₀]
      simp [finSumFinrankEquiv, hi])
    rw [Basis.reindex_apply, Basis.map_apply, hi', hb₀f, hf]
    simp only [if_true]
    rw [hβl, Prod.smul_mk, smul_zero]
  · have hi' : (finCongr A.finrank_eq).symm i = finSumFinrankEquiv ℝ V F (Sum.inr j) :=
      Fin.ext (by simp [finSumFinrankEquiv, hij, hV, add_comm])
    have hne : finSumFinrankEquiv ℝ V F (Sum.inr j) ≠ k₀ := by
      rw [hk₀]
      exact fun h => by simpa using (finSumFinrankEquiv ℝ V F).injective h
    rw [Basis.reindex_apply, Basis.map_apply, hi', hb₀f, hf]
    simp only [if_neg hne]
    rw [hβl, hβr, Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add, add_zero]

end Orientation

/-! ### Maps on a collar, in coordinates -/

namespace Manifold

section Collar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- **A map on a collar, in coordinates.**  Let `Φ` be a map on the collar `[0, ∞) × N`,
differentiable at a point `(s, q)` of positive height.  Read through the coordinate of the half
line and the preferred chart at `q` on the source, and through the preferred chart at the image
on the target, it is differentiable in the usual sense, and its derivative is the differential
of `Φ` after the linear identification of `ℝ × F` with the tangent space of the collar. -/
theorem hasFDerivAt_extChartAt_comp_halfLineMk_prod
    {Φ : EuclideanHalfSpace 1 × N → M'} {s : ℝ} (hs : 0 < s) (q : N)
    (hΦ : MDifferentiableAt ((𝓡∂ 1).prod J) I' Φ (halfLineMk s, q)) :
    HasFDerivAt (fun z : ℝ × F => extChartAt I' (Φ (halfLineMk s, q))
        (Φ (halfLineMk z.1, (extChartAt J q).symm z.2)))
      ((mfderiv ((𝓡∂ 1).prod J) I' Φ (halfLineMk s, q) :
          EuclideanSpace ℝ (Fin 1) × F →L[ℝ] E').comp
        (((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prodMap (ContinuousLinearMap.id ℝ F)))
      (s, extChartAt J q q) := by
  set ι : ℝ × F →L[ℝ] EuclideanSpace ℝ (Fin 1) × F :=
    ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prodMap (ContinuousLinearMap.id ℝ F) with hι
  have hιz : ∀ z : ℝ × F, ι z = (EuclideanSpace.single (0 : Fin 1) z.1, z.2) := fun z =>
    Prod.ext (equivOfUnique_symm_eq_single z.1) rfl
  have hchart : ∀ z : ℝ × F, 0 ≤ z.1 → z.2 ∈ (extChartAt J q).target →
      extChartAt ((𝓡∂ 1).prod J) (halfLineMk s, q)
        (halfLineMk z.1, (extChartAt J q).symm z.2) = ι z := fun z hz1 hz2 => by
    rw [hιz, extChartAt_prod]
    refine Prod.ext ?_ ((extChartAt J q).right_inv hz2)
    change extChartAt (𝓡∂ 1) (halfLineMk s) (halfLineMk z.1) = _
    rw [extChartAt_self_apply]
    change EuclideanSpace.single (0 : Fin 1) (max z.1 0) = EuclideanSpace.single 0 z.1
    rw [max_eq_left hz1]
  have hpt : extChartAt ((𝓡∂ 1).prod J) (halfLineMk s, q) (halfLineMk s, q) =
      ι (s, extChartAt J q q) := by
    have h := hchart (s, extChartAt J q q) hs.le (mem_extChartAt_target q)
    rwa [extChartAt_to_inv] at h
  have hnhds : Set.range ((𝓡∂ 1).prod J) ∈ 𝓝 (ι (s, extChartAt J q q)) := by
    rw [ModelWithCorners.range_prod, hιz, ModelWithCorners.Boundaryless.range_eq_univ (I := J)]
    refine prod_mem_nhds (mem_interior_iff_mem_nhds.1 ?_) Filter.univ_mem
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    simpa using hs
  have h1 := hΦ.hasMFDerivAt.2
  rw [hpt] at h1
  have h2 := (h1.hasFDerivAt hnhds).comp (s, extChartAt J q q) ι.hasFDerivAt
  refine h2.congr_of_eventuallyEq ?_
  have hev1 : ∀ᶠ z : ℝ × F in 𝓝 (s, extChartAt J q q), 0 < z.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hs)
  have hev2 : ∀ᶠ z : ℝ × F in 𝓝 (s, extChartAt J q q), z.2 ∈ (extChartAt J q).target :=
    continuous_snd.continuousAt.eventually (extChartAt_target_mem_nhds q)
  filter_upwards [hev1, hev2] with z hz1 hz2
  rw [Function.comp_apply, ← hchart z hz1.le hz2, writtenInExtChartAt, Function.comp_apply,
    Function.comp_apply, (extChartAt ((𝓡∂ 1).prod J) (halfLineMk s, q)).left_inv]
  rw [extChartAt_prod, PartialEquiv.prod_source]
  exact ⟨by rw [extChartAt_source]; exact Set.mem_univ _, (extChartAt J q).map_target hz2⟩

end Collar

end Manifold

/-! ### The prism in the collar -/

namespace BordismB

variable {m : ℕ} {S S' : ClosedOrientedManifold m}

/-- Two points of the in-collar of a bordism agree only if they have the same height and lie
over the same point of the incoming end. -/
theorem inCollar_halfLineMk_eq_iff (W : BordismB S S') {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    {x x' : S.carrier} :
    W.inCollar (Manifold.halfLineMk s, x) = W.inCollar (Manifold.halfLineMk s', x') ↔
      s = s' ∧ x = x' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h1 := Prod.mk.inj (W.injective_inCollar h)
  have h2 := congrArg Manifold.halfLineCoord h1.1
  rw [Manifold.halfLineCoord_mk_of_nonneg hs, Manifold.halfLineCoord_mk_of_nonneg hs'] at h2
  exact ⟨h2, h1.2⟩

/-- The points of the in-collar of a bordism of positive height are interior points. -/
theorem isInteriorPoint_inCollar (W : BordismB S S') {p : EuclideanHalfSpace 1 × S.carrier}
    (hp : 0 < p.1.1 0) : (𝓡∂ (m + 1)).IsInteriorPoint (W.inCollar p) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb' : W.inCollar p ∈ (𝓡∂ (m + 1)).boundary W.carrier := hb
  rw [W.boundary_eq] at hb'
  rcases hb' with ⟨q, hq, hqp⟩ | hb'
  · rw [W.injective_inCollar hqp] at hq
    exact hp.ne' hq
  · exact W.inCollar_notMem_image_outCollar p _ hb'

/-- The point of positive height `s` over a point of the incoming end is an interior point. -/
theorem isInteriorPoint_inCollar_halfLineMk (W : BordismB S S') {s : ℝ} (hs : 0 < s)
    (x : S.carrier) :
    (𝓡∂ (m + 1)).IsInteriorPoint (W.inCollar (Manifold.halfLineMk s, x)) :=
  W.isInteriorPoint_inCollar (p := (Manifold.halfLineMk s, x))
    (lt_of_lt_of_eq hs (Manifold.halfLineCoord_mk_of_nonneg hs.le).symm)

/-- **The first simplex of the prism over an affine simplex.**  Let `a` be the vertices of an
affine simplex in the preferred chart at the point `q` of the incoming end, with a frame `b` of
edge vectors and the sign `c` of that frame.  The simplex with the vertices `(0, a 0)` and
`(T, a j)` of `ℝ × ℝ ^ m`, read through the in-collar, represents with the same sign the
orientation of the bordism at the point of height `s₀` over `q`, when that point lies in its
open interior. -/
theorem isLocalCycleAt_single_inCollar (W : BordismB S S') (q : S.carrier) {T s₀ : ℝ}
    (hT : 0 < T) (hs₀ : 0 < s₀) (a : Fin (m + 1) → EuclideanSpace ℝ (Fin m))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡 m) q))
    (hb : ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) (k : Fin (m + 1)),
      (k : ℕ) = i + 1 → b i = a k - a 0)
    (c : ℤ) (hor : b.orientation = S.orientation.toFun q ∧ c = 1 ∨
      b.orientation = -S.orientation.toFun q ∧ c = -1)
    (ha : ∀ t : stdSimplex ℝ (Fin (m + 1)),
      SingularSimplex.affine a t ∈ (extChartAt (𝓡 m) q).target)
    (t₁ : stdSimplex ℝ (Fin (m + 2))) (ht₁ : ∀ k, 0 < t₁ k)
    (h₁ : SingularSimplex.affine (Fin.cons ((0 : ℝ), a 0) fun j => (T, a j) :
      Fin (m + 2) → ℝ × EuclideanSpace ℝ (Fin m)) t₁ = (s₀, extChartAt (𝓡 m) q q))
    (σ : (TopCat.toSSet.obj (TopCat.of W.carrier)) _⦋m + 1⦌)
    (hσ : ∀ r, SingularSimplex.toMap σ r = W.inCollar
      (Manifold.halfLineMk (SingularSimplex.affine (Fin.cons ((0 : ℝ), a 0) fun j => (T, a j) :
        Fin (m + 2) → ℝ × EuclideanSpace ℝ (Fin m)) r).1,
      (extChartAt (𝓡 m) q).symm (SingularSimplex.affine (Fin.cons ((0 : ℝ), a 0)
        fun j => (T, a j) : Fin (m + 2) → ℝ × EuclideanSpace ℝ (Fin m)) r).2)) :
    Manifold.IsLocalCycleAt W.orientation (Finsupp.single σ c)
      (W.inCollar (Manifold.halfLineMk s₀, q)) := by
  classical
  set a' : Fin (m + 2) → ℝ × EuclideanSpace ℝ (Fin m) :=
    Fin.cons ((0 : ℝ), a 0) fun j => (T, a j) with ha'
  set g : ℝ × EuclideanSpace ℝ (Fin m) → W.carrier := fun z =>
    W.inCollar (Manifold.halfLineMk z.1, (extChartAt (𝓡 m) q).symm z.2) with hg
  set D : Set (ℝ × EuclideanSpace ℝ (Fin m)) := Set.univ ×ˢ (extChartAt (𝓡 m) q).target with hD
  have hgD : ContinuousOn g D :=
    W.continuous_inCollar.comp_continuousOn
      ((Manifold.continuous_halfLineMk.comp continuous_fst).continuousOn.prodMk
        ((continuousOn_extChartAt_symm q).comp continuous_snd.continuousOn fun z hz => hz.2))
  have hDp : D ∈ 𝓝 (s₀, extChartAt (𝓡 m) q q) :=
    prod_mem_nhds Filter.univ_mem (extChartAt_target_mem_nhds q)
  have hgx : g (s₀, extChartAt (𝓡 m) q q) = W.inCollar (Manifold.halfLineMk s₀, q) := by
    rw [hg]
    simp only
    rw [extChartAt_to_inv]
  have hgp : ∀ z ∈ D, g z = W.inCollar (Manifold.halfLineMk s₀, q) →
      z = (s₀, extChartAt (𝓡 m) q q) := fun z hz hgz => by
    have h1 := Prod.mk.inj (W.injective_inCollar hgz)
    have h2 := congrArg Manifold.halfLineCoord h1.1
    rw [Manifold.halfLineCoord_mk, Manifold.halfLineCoord_mk_of_nonneg hs₀.le] at h2
    have h3 : z.1 = s₀ := by
      rcases le_total z.1 0 with h | h
      · rw [max_eq_right h] at h2
        exact absurd h2 hs₀.ne
      · rwa [max_eq_left h] at h2
    refine Prod.ext h3 ?_
    have h4 := (extChartAt (𝓡 m) q).right_inv hz.2
    rw [h1.2] at h4
    exact h4.symm
  have haD : ∀ t : stdSimplex ℝ (Fin (m + 2)), SingularSimplex.affine a' t ∈ D := fun t => by
    rw [ha', affine_cons_prismMap_zero]
    exact ⟨Set.mem_univ _, ha _⟩
  have hσeq : σ = affineSimplexOn hgD a' haD :=
    SingularSimplex.ext_toMap fun r => by
      rw [hσ, affineSimplexOn, SingularSimplex.toMap_ofMap]
      rfl
  rw [hσeq]
  -- the differential of the collar
  obtain ⟨A, hA, hAo⟩ := W.preserves_inCollar (Manifold.halfLineMk s₀, q)
  set A' : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ]
    EuclideanSpace ℝ (Fin (m + 1)) := A with hA'
  set L : (ℝ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm.prodCongr
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)))).trans
      A'.toContinuousLinearEquiv with hL
  have hLz : ∀ z : ℝ × EuclideanSpace ℝ (Fin m),
      L z = A' (z.1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), z.2) := fun z => by
    have h1 : (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm z.1 =
        z.1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      rw [Manifold.equivOfUnique_symm_eq_single]
      ext i
      simp
    rw [← h1]
    rfl
  have hdiff : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.inCollar
      (Manifold.halfLineMk s₀, q) :=
    W.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (by simp) _
  have hLd : HasFDerivAt (fun z => extChartAt (𝓡∂ (m + 1))
      (W.inCollar (Manifold.halfLineMk s₀, q)) (g z))
      (L : ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
      (s₀, extChartAt (𝓡 m) q q) := by
    have h := Manifold.hasFDerivAt_extChartAt_comp_halfLineMk_prod hs₀ q hdiff
    have hLeq : (L : ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) =
        (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.inCollar (Manifold.halfLineMk s₀, q) :
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
            EuclideanSpace ℝ (Fin (m + 1))).comp
          (((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
            ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prodMap
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))) :=
      ContinuousLinearMap.ext fun z => hA _
    rw [hLeq]
    exact h
  -- the frame of the simplex
  set e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm) with he
  have hev : ∀ i, e i = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := fun i => by
    rw [he, Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      Subsingleton.elim ((finCongr _).symm i) 0]
  obtain ⟨b', hb'p, hb'n, hb'0, hb'j⟩ := Orientation.exists_basis_prismFrame e
    (b : Basis _ ℝ (EuclideanSpace ℝ (Fin m))) finrank_euclideanSpace_fin _ hev A' hT
    (S.orientation.toFun q)
  have hm : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  have hb'' : ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) (k : Fin (m + 2)),
      (k : ℕ) = i + 1 → b' i = L (a' k - a' 0) := fun i k hk => by
    obtain ⟨j, rfl⟩ : ∃ j : Fin (m + 1), j.succ = k :=
      Fin.exists_succ_eq.2 (by rintro rfl; simp at hk)
    have hak : a' j.succ - a' 0 = (T, a j - a 0) := by
      rw [ha']
      simp [Fin.cons_succ, Fin.cons_zero]
    rw [hak, hLz]
    rw [Fin.val_succ] at hk
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · have hj : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [hj, sub_self]
      exact hb'0 i hi
    · have hi' : (i : ℕ) - 1 < finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
        have h1 : (i : ℕ) < m + 1 := lt_of_lt_of_eq i.2 finrank_euclideanSpace_fin
        rw [hm]
        omega
      have hbj : b ⟨(i : ℕ) - 1, hi'⟩ = a j - a 0 := hb ⟨(i : ℕ) - 1, hi'⟩ j (by
        change (j : ℕ) = (i : ℕ) - 1 + 1
        omega)
      rw [← hbj]
      exact hb'j i ⟨(i : ℕ) - 1, hi'⟩ (by
        change (i : ℕ) = (i : ℕ) - 1 + 1
        omega)
  have hc : b'.orientation = W.orientation.toFun (W.inCollar (Manifold.halfLineMk s₀, q)) ∧
      c = 1 ∨ b'.orientation = -W.orientation.toFun (W.inCollar (Manifold.halfLineMk s₀, q)) ∧
      c = -1 := by
    rcases hor with ⟨h, hc⟩ | ⟨h, hc⟩
    · exact Or.inl ⟨(hb'p h).trans hAo, hc⟩
    · exact Or.inr ⟨(hb'n h).trans (congrArg (fun o => -o) hAo), hc⟩
  exact Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq finrank_euclideanSpace_fin hgD hDp
    hgx (W.isInteriorPoint_inCollar_halfLineMk hs₀ q) hgp L hLd a' haD t₁ ht₁ h₁ b' hb'' c hc

/-- The slice of the in-collar of a bordism at the height `t`: the point `x` of the incoming end
goes to `W.inCollar (t, x)`. -/
def inSlice (W : BordismB S S') (t : ℝ) : C(S.carrier, W.carrier) :=
  ⟨fun x => W.inCollar (Manifold.halfLineMk t, x),
    (W.isLocalDiffeomorph_inCollar.contMDiff.continuous).comp
      (continuous_const.prodMk continuous_id)⟩

/-- **The prism in the collar.**  For a fundamental cycle `y` of the incoming end and a height
`T > 0` there is a chain `c`, carried by the part of the in-collar below the height `T`, whose
boundary is the cycle `y` at the height `T` minus `y` at the height `0`, and which represents
the orientation of the bordism at every point of the in-collar of height strictly between `0`
and `T`. -/
theorem exists_collar_prism (W : BordismB S S') {y : singularChain S.carrier m}
    (hy : Manifold.IsFundamentalCycle S.orientation y) {T : ℝ} (hT : 0 < T) :
    ∃ c : singularChain W.carrier (m + 1),
      singularChainBoundary W.carrier (m + 1) c =
        singularChainPush m (W.inSlice T) y - singularChainPush m W.inEnd y ∧
      c ∈ singularChainsIn W.carrier (W.inCollar '' {p | p.1.1 0 ≤ T}) (m + 1) ∧
      ∀ (t : ℝ) (q : S.carrier), 0 < t → t < T →
        Manifold.IsLocalCycleAt W.orientation c (W.inCollar (Manifold.halfLineMk t, q)) := by
  classical
  -- the homotopy which sweeps the incoming end through the collar up to the height `T`
  set H : C(unitInterval × S.carrier, W.carrier) :=
    ⟨fun p => W.inCollar (Manifold.halfLineMk ((p.1 : ℝ) * T), p.2),
      W.continuous_inCollar.comp ((Manifold.continuous_halfLineMk.comp
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).prodMk
          continuous_snd)⟩ with hH
  have hHapp : ∀ (s : unitInterval) (x : S.carrier),
      H (s, x) = W.inCollar (Manifold.halfLineMk ((s : ℝ) * T), x) := fun _ _ => rfl
  have hH1 : homotopySlice H 1 = W.inSlice T := ContinuousMap.ext fun x => by
    change W.inCollar (Manifold.halfLineMk (((1 : unitInterval) : ℝ) * T), x) =
      W.inCollar (Manifold.halfLineMk T, x)
    rw [Set.Icc.coe_one, one_mul]
  have hH0 : homotopySlice H 0 = W.inEnd := ContinuousMap.ext fun x => by
    change W.inCollar (Manifold.halfLineMk (((0 : unitInterval) : ℝ) * T), x) =
      W.inCollar (Manifold.halfLineMk 0, x)
    rw [Set.Icc.coe_zero, zero_mul]
  have hsT : ∀ s : unitInterval, 0 ≤ (s : ℝ) * T := fun s => mul_nonneg s.2.1 hT.le
  refine ⟨prismOperator H m y, ?_, ?_, fun t q ht0 htT => ?_⟩
  · obtain ⟨r, hr, hr0, -⟩ := exists_singularChainBoundary_prismOperator H m y
    rw [hr, hr0 hy.boundary_eq_zero, sub_zero, hH1, hH0]
  · refine prismOperator_mem_singularChainsIn H m (S := Set.univ) (fun x _ s => ?_)
      ((mem_singularChainsIn_iff y).2 fun _ _ _ => Set.mem_univ _)
    refine ⟨(Manifold.halfLineMk ((s : ℝ) * T), x), ?_, rfl⟩
    change Manifold.halfLineCoord (Manifold.halfLineMk ((s : ℝ) * T)) ≤ T
    rw [Manifold.halfLineCoord_mk_of_nonneg (hsT s)]
    exact mul_le_of_le_one_left hT.le s.2.2
  · -- the local class at the point `p` of height `t` over `q`
    obtain ⟨a, b, t₀, τ, w, u, cq, hb, hor, ht₀, hp, hτ, hu, hw⟩ :=
      hy.2.2 q BoundarylessManifold.isInteriorPoint
    have hτ1 : ∀ r, SingularSimplex.affine a r ∈ (extChartAt (𝓡 m) q).target := fun r => (hτ r).1
    have hτ2 : ∀ r, SingularSimplex.toMap τ r =
        (extChartAt (𝓡 m) q).symm (SingularSimplex.affine a r) := fun r => (hτ r).2
    have hp' : SingularSimplex.affine a t₀ = extChartAt (𝓡 m) q q := hp
    have hli : LinearIndependent ℝ fun j : Fin m => a j.succ - a 0 := by
      let bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (EuclideanSpace ℝ (Fin m)) :=
        b
      have h1 := bE.linearIndependent.comp _ (finCongr hy.1.symm).injective
      have h2 : bE ∘ finCongr hy.1.symm = fun j : Fin m => a j.succ - a 0 :=
        funext fun j => hb _ j.succ (Fin.val_succ j)
      exact h2 ▸ h1
    have hτq : ∀ r, SingularSimplex.toMap τ r = q → r = t₀ := fun r hr => by
      have h1 := (extChartAt (𝓡 m) q).right_inv (hτ1 r)
      rw [← hτ2 r, hr, ← hp'] at h1
      exact Subtype.ext (funext fun k =>
        (Manifold.eq_of_affine_eq_of_linearIndependent hli h1 k).symm)
    -- the prism over `y` is homologous to the prism over `cq τ` relative to the complement
    have hA : HomologousRel {W.inCollar (Manifold.halfLineMk t, q)}ᶜ
        (prismOperator H m (Finsupp.single τ cq)) (prismOperator H m y) := by
      have h1 := singularChainBoundary_prismOperator_succ H m w
      rw [hw, map_sub, map_sub] at h1
      refine ⟨-prismOperator H (m + 1) w, prismOperator H m u +
        (singularChainPush (m + 1) (homotopySlice H 1) w -
          singularChainPush (m + 1) (homotopySlice H 0) w), ?_, ?_⟩
      · refine Submodule.add_mem _ ?_ (Submodule.sub_mem _ ?_ ?_)
        · refine prismOperator_mem_singularChainsIn H m (fun x hx s => ?_) hu
          intro hxs
          exact hx ((W.inCollar_halfLineMk_eq_iff (hsT s) ht0.le).1 hxs).2
        · refine singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x => ?_) w
          intro hxs
          have h2 := ((W.inCollar_halfLineMk_eq_iff (hsT 1) ht0.le).1 hxs).1
          rw [Set.Icc.coe_one, one_mul] at h2
          exact htT.ne' h2
        · refine singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x => ?_) w
          intro hxs
          have h2 := ((W.inCollar_halfLineMk_eq_iff (hsT 0) ht0.le).1 hxs).1
          rw [Set.Icc.coe_zero, zero_mul] at h2
          exact ht0.ne h2
      · rw [map_neg, h1]
        abel
    refine Manifold.IsLocalCycleAt.of_homologousRel ?_ hA
    -- a connected open set `Ω` of the collar around `p` which the boundary of the prism misses
    set Z : Set S.carrier := SingularSimplex.toMap τ '' {r | ∃ i, r i = 0} with hZ
    have hZc : IsClosed Z := by
      refine (IsCompact.image (IsClosed.isCompact ?_) (SingularSimplex.toMap τ).continuous).isClosed
      rw [Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun i =>
        isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
    have hqZ : q ∉ Z := by
      rintro ⟨r, ⟨i, hi⟩, hr⟩
      rw [hτq r hr] at hi
      exact (ht₀ i).ne' hi
    have : LocallyConnectedSpace S.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin m)) S.carrier
    set V : Set S.carrier := connectedComponentIn Zᶜ q with hV
    have hVo : IsOpen V := hZc.isOpen_compl.connectedComponentIn
    have hVq : q ∈ V := mem_connectedComponentIn hqZ
    have hVZ : V ⊆ Zᶜ := connectedComponentIn_subset _ _
    have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
    set Ω : Set W.carrier := (fun z : ℝ × S.carrier =>
      W.inCollar (Manifold.halfLineMk z.1, z.2)) '' (Set.Ioo 0 T ×ˢ V) with hΩ
    have hΩmem : ∀ {s : ℝ} {x : S.carrier}, 0 ≤ s →
        (W.inCollar (Manifold.halfLineMk s, x) ∈ Ω ↔ (0 < s ∧ s < T) ∧ x ∈ V) := by
      intro s x hs
      constructor
      · rintro ⟨z, ⟨hz1, hz2⟩, hz⟩
        obtain ⟨h1, h2⟩ := (W.inCollar_halfLineMk_eq_iff hz1.1.le hs).1 hz
        exact ⟨h1 ▸ hz1, h2 ▸ hz2⟩
      · exact fun h => ⟨(s, x), ⟨h.1, h.2⟩, rfl⟩
    have hΩo : IsOpen Ω := by
      have hΩ' : Ω = W.inCollar '' ((Manifold.halfLineCoord ⁻¹' Set.Ioo 0 T) ×ˢ V) := by
        ext x
        constructor
        · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
          refine ⟨(Manifold.halfLineMk z.1, z.2), ⟨?_, hz2⟩, rfl⟩
          change Manifold.halfLineCoord (Manifold.halfLineMk z.1) ∈ Set.Ioo 0 T
          rwa [Manifold.halfLineCoord_mk_of_nonneg hz1.1.le]
        · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
          refine ⟨(Manifold.halfLineCoord z.1, z.2), ⟨hz1, hz2⟩, ?_⟩
          change W.inCollar (Manifold.halfLineMk (Manifold.halfLineCoord z.1), z.2) = _
          rw [Manifold.halfLineMk_coord]
      rw [hΩ']
      exact W.isOpenEmbedding_inCollar.isOpenMap _
        ((isOpen_Ioo.preimage Manifold.continuous_halfLineCoord).prod hVo)
    have hΩc : IsPreconnected Ω := (isPreconnected_Ioo.prod hVc).image _
      (W.continuous_inCollar.comp ((Manifold.continuous_halfLineMk.comp continuous_fst).prodMk
        continuous_snd)).continuousOn
    have hΩi : ∀ x ∈ Ω, (𝓡∂ (m + 1)).IsInteriorPoint x := by
      rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
      exact W.isInteriorPoint_inCollar_halfLineMk hz.1 z.2
    have hbd : singularChainBoundary W.carrier (m + 1)
        (prismOperator H m (Finsupp.single τ cq)) ∈
          singularChainsIn W.carrier Ωᶜ (m + 1 - 1) := by
      obtain ⟨r, hr, -, hrmem⟩ :=
        exists_singularChainBoundary_prismOperator H m (Finsupp.single τ cq)
      rw [hr]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_)
        (hrmem Z Ωᶜ (fun x hx s => ?_) (singularChainBoundary_single_mem τ cq))
      · refine singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x => ?_) _
        intro hxs
        have h2 := ((hΩmem (hsT 1)).1 hxs).1.2
        rw [Set.Icc.coe_one, one_mul] at h2
        exact lt_irrefl _ h2
      · refine singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x => ?_) _
        intro hxs
        have h2 := ((hΩmem (hsT 0)).1 hxs).1.1
        rw [Set.Icc.coe_zero, zero_mul] at h2
        exact lt_irrefl _ h2
      · intro hxs
        exact hVZ ((hΩmem (hsT s)).1 hxs).2 hx
    -- a point `p₀` of `Ω` in the open interior of the first simplex of the prism
    set s₀ : ℝ := T * (1 - t₀ 0 / 2) with hs₀
    have ht00 : 0 < t₀ 0 := ht₀ 0
    have ht01 : t₀ 0 ≤ 1 := stdSimplex.le_one t₀ 0
    have hs₀pos : 0 < s₀ := mul_pos hT (by linarith)
    have hs₀T : s₀ < T := by
      have h1 := mul_pos hT (half_pos ht00)
      have h2 : s₀ = T - T * (t₀ 0 / 2) := by
        rw [hs₀]
        ring
      rw [h2]
      linarith
    refine Manifold.IsLocalCycleAt.of_isPreconnected finrank_euclideanSpace_fin hΩo hΩc hΩi hbd
      ((hΩmem hs₀pos.le).2 ⟨⟨hs₀pos, hs₀T⟩, hVq⟩) ((hΩmem ht0.le).2 ⟨⟨ht0, htT⟩, hVq⟩) ?_
    -- at `p₀` the prism is homologous to its first simplex: the others miss `p₀`
    have hC : HomologousRel {W.inCollar (Manifold.halfLineMk s₀, q)}ᶜ
        (Finsupp.single (prismSimplex H τ 0) cq) (prismOperator H m (Finsupp.single τ cq)) := by
      refine HomologousRel.of_sub (HomologousRel.of_mem ?_)
      rw [prismOperator_single, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, smul_add,
        Finsupp.smul_single_one, add_sub_cancel_left]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
      refine single_mem_singularChainsIn_of_forall_mem _ (fun r => ?_) 1
      intro hr
      rw [toMap_prismSimplex, hHapp] at hr
      obtain ⟨h1, h2⟩ := (W.inCollar_halfLineMk_eq_iff (hsT _) hs₀pos.le).1 hr
      have h4 := prismMap_snd_add_fst_zero_le (Fin.succ_ne_zero i) r
      rw [hτq _ h2] at h4
      have h5 : ((prismMap i.succ r).2 : ℝ) = 1 - t₀ 0 / 2 := by
        apply mul_right_cancel₀ hT.ne'
        rw [h1, hs₀]
        ring
      linarith
    refine Manifold.IsLocalCycleAt.of_homologousRel ?_ hC
    -- the first simplex is affine in the product chart, with `p₀` in its open interior
    set f₁ : Fin (m + 2) → ℝ := Fin.cons (t₀ 0 / 2) fun j : Fin (m + 1) =>
      t₀ j - if j = 0 then t₀ 0 / 2 else 0 with hf₁
    have hf₁pos : ∀ k, 0 < f₁ k := fun k => by
      refine Fin.cases ?_ (fun j => ?_) k
      · rw [hf₁, Fin.cons_zero]
        exact half_pos ht00
      · rw [hf₁, Fin.cons_succ]
        split_ifs with hj
        · rw [hj]
          linarith
        · rw [sub_zero]
          exact ht₀ j
    have hf₁sum : ∑ k, f₁ k = 1 := by
      rw [Fin.sum_univ_succ, hf₁, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [Finset.sum_sub_distrib, stdSimplex.sum_eq_one, Finset.sum_ite_eq' Finset.univ 0,
        if_pos (Finset.mem_univ _)]
      ring
    set t₁ : stdSimplex ℝ (Fin (m + 2)) := ⟨f₁, fun k => (hf₁pos k).le, hf₁sum⟩ with ht₁
    have ht₁pos : ∀ k, 0 < t₁ k := hf₁pos
    have h₁ : SingularSimplex.affine (Fin.cons ((0 : ℝ), a 0) fun j => (T, a j) :
        Fin (m + 2) → ℝ × EuclideanSpace ℝ (Fin m)) t₁ = (s₀, extChartAt (𝓡 m) q q) := by
      have ht₁k : ∀ k, t₁ k = f₁ k := fun _ => rfl
      rw [SingularSimplex.affine_apply, Fin.sum_univ_succ]
      simp only [ht₁k, hf₁, Fin.cons_zero, Fin.cons_succ, sub_smul, Finset.sum_sub_distrib,
        ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, smul_eq_mul,
          ← Finset.sum_mul, stdSimplex.sum_eq_one, hs₀]
        ring
      · simp only [Prod.snd_add, Prod.snd_sub, Prod.snd_sum, Prod.smul_snd]
        rw [← hp', SingularSimplex.affine_apply]
        abel
    refine W.isLocalCycleAt_single_inCollar q hT hs₀pos a b hb cq hor hτ1 t₁ ht₁pos h₁
      (prismSimplex H τ 0) fun r => ?_
    rw [toMap_prismSimplex, hHapp, affine_cons_prismMap_zero, hτ2]

end BordismB
