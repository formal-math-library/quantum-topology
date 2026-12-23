/-
The path from `0` to `1` as a fundamental chain of the interval, and the interval run backwards.
-/
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Bordism.IntervalChain
import Canon.Manifold.FundamentalCycle.Sanity

/-!
# Fundamental cycles of the interval and the signs of its end points

The path from `0` to `1` is a fundamental cycle of the interval `[0, 1]` with its standard
orientation, and minus this path is one for the opposite orientation.  Conversely a fundamental
cycle of the interval crosses its midpoint once in the positive direction, which fixes the
coefficient of the end point `1` in its boundary.

## Main statements

* `Manifold.IsFundamentalCycle.linearCombination_boundary_unitInterval`: the function `1` on
  the points to the right of `1/2` has the value `1` on the boundary of a fundamental cycle of
  the unit interval.
* `BordismB.isFundamentalCycle_point_iff`: the fundamental cycles of the positive point are the
  point with coefficient `1`.
* `BordismB.isFundamentalCycle_intervalChain`: the path from `0` to `1` is a fundamental cycle of
  the interval.
* `BordismB.eq_one_of_singularChainBoundary_eq`: if the boundary of a fundamental cycle of the
  interval is `c₁` times the end point `1` minus `c₀` times the end point `0`, then `c₁ = 1`.
* `BordismB.flippedIntervalChain`, `BordismB.isFundamentalCycle_flippedIntervalChain`,
  `BordismB.singularChainBoundary_flippedIntervalChain`, `BordismB.mapDomain_flippedInterval_ends`:
  minus the path, a fundamental cycle of the interval run backwards, its boundary and the
  images of the two ends.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Module Set
open scoped Manifold

namespace Manifold

noncomputable section

/-- The two end points of a path in the complement of a point of the unit interval lie on the
same side of the point. -/
theorem lt_iff_lt_of_path_unitInterval_compl {x : unitInterval}
    {A B : ({x}ᶜ : Set unitInterval)} (γ : Path A B) :
    (x : ℝ) < ((A : unitInterval) : ℝ) ↔ (x : ℝ) < ((B : unitInterval) : ℝ) := by
  let f : unitInterval → ℝ := fun t => (((γ t : ({x}ᶜ : Set unitInterval)) : unitInterval) : ℝ)
  have hpre : _root_.IsPreconnected (Set.range f) :=
    isPreconnected_range
      (continuous_subtype_val.comp (continuous_subtype_val.comp γ.continuous))
  have hA : ((A : unitInterval) : ℝ) ∈ Set.range f := ⟨0, by simp [f]⟩
  have hB : ((B : unitInterval) : ℝ) ∈ Set.range f := ⟨1, by simp [f]⟩
  have hno : (x : ℝ) ∉ Set.range f := by
    rintro ⟨t, ht⟩
    exact (γ t).2 (Subtype.ext ht)
  constructor
  · intro h
    by_contra h'
    exact hno (hpre.Icc_subset hB hA ⟨not_lt.1 h', h.le⟩)
  · intro h
    by_contra h'
    exact hno (hpre.Icc_subset hA hB ⟨not_lt.1 h', h.le⟩)

/-- A vector in the target of the preferred chart of the unit interval at a point other than
`1` has its coordinate in `[0, 1)`. -/
theorem coord_mem_of_mem_extChartAt_unitInterval_target {x : unitInterval} (hx : (x : ℝ) < 1)
    {v : EuclideanSpace ℝ (Fin 1)} (hv : v ∈ (extChartAt (𝓡∂ 1) x).target) :
    0 ≤ v 0 ∧ v 0 < 1 := by
  simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top hx,
    OpenPartialHomeomorph.extend_target, mem_inter_iff, mem_preimage,
    range_modelWithCornersEuclideanHalfSpace] at hv
  obtain ⟨h1, h0⟩ := hv
  refine ⟨h0, ?_⟩
  simpa [IccLeftChart, modelWithCornersEuclideanHalfSpace_symm_apply, h0] using h1

/-- **Crossing number.** A fundamental cycle of the unit interval with its standard orientation
crosses the midpoint once in the positive direction: the function `1` on the points to the
right of `1/2` has the value `1` on its boundary. -/
theorem IsFundamentalCycle.linearCombination_boundary_unitInterval
    {z : singularChain unitInterval 1} (h : IsFundamentalCycle (Orientation.icc 0 1) z) :
    Finsupp.linearCombination ℤ
      (fun v : (TopCat.toSSet.obj (TopCat.of unitInterval)) _⦋0⦌ =>
        if (1 / 2 : ℝ) < (SingularSimplex.toMap v default : unitInterval) then (1 : ℤ) else 0)
      (singularChainBoundary unitInterval 1 z) = 1 := by
  classical
  obtain ⟨-, -, h3⟩ := h
  set x : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩ with hx
  have hxv : (x : ℝ) = 1 / 2 := rfl
  have hx1 : (x : ℝ) < 1 := by rw [hxv]; norm_num
  have hxi : (𝓡∂ 1).IsInteriorPoint x :=
    Icc_isInteriorPoint_interior ⟨by rw [hxv]; norm_num, hx1⟩
  obtain ⟨a, b, t₀, τ, w, u, c, hab, hor, ht₀, hsum, hτ, hu, hw⟩ := h3 x hxi
  set g : singularCochain unitInterval ℤ 0 := fun v =>
    if (1 / 2 : ℝ) < (SingularSimplex.toMap v default : unitInterval) then 1 else 0 with hg
  have hgv : ∀ y : unitInterval, g (SingularSimplex.vertexAt y) =
      if (1 / 2 : ℝ) < y then 1 else 0 := by
    intro y
    simp [hg, SingularSimplex.vertexAt]
  have hf : ∀ e : (TopCat.toSSet.obj (TopCat.of unitInterval)) _⦋1⦌,
      singularCoboundary ℤ unitInterval ℤ 0 g e =
        (if (1 / 2 : ℝ) < (SingularSimplex.toMap e (stdSimplex.vertex 1) : unitInterval)
          then 1 else 0) -
          (if (1 / 2 : ℝ) < (SingularSimplex.toMap e (stdSimplex.vertex 0) : unitInterval)
            then 1 else 0) := by
    intro e
    rw [singularCoboundary_zero_apply, δ_zero_eq_vertexAt, δ_one_eq_vertexAt, hgv, hgv]
  rw [linearCombination_singularChainBoundary]
  -- the value on the boundary of `w`
  have hFw : Finsupp.linearCombination ℤ (singularCoboundary ℤ unitInterval ℤ 0 g)
      (singularChainBoundary unitInterval (1 + 1) w) = 0 := by
    rw [linearCombination_singularChainBoundary, singularCoboundary_sq_apply]
    simp
  -- the value on `u`
  have hFu : Finsupp.linearCombination ℤ (singularCoboundary ℤ unitInterval ℤ 0 g) u = 0 := by
    obtain ⟨u', rfl⟩ := hu
    rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun e' _ => ?_
    have key : singularCoboundary ℤ unitInterval ℤ 0 g
        ((TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id unitInterval).restrict
          ({x}ᶜ : Set unitInterval)))).app (op ⦋1⦌) e') = 0 := by
      rw [hf]
      have hiff := lt_iff_lt_of_path_unitInterval_compl (SingularSimplex.edgePath e')
      rw [hxv] at hiff
      have e0 : SingularSimplex.toMap ((TopCat.toSSet.map (TopCat.ofHom
          ((ContinuousMap.id unitInterval).restrict ({x}ᶜ : Set unitInterval)))).app (op ⦋1⦌) e')
            (stdSimplex.vertex 0) = ((SingularSimplex.toMap e' (stdSimplex.vertex 0) :
              ({x}ᶜ : Set unitInterval)) : unitInterval) := rfl
      have e1 : SingularSimplex.toMap ((TopCat.toSSet.map (TopCat.ofHom
          ((ContinuousMap.id unitInterval).restrict ({x}ᶜ : Set unitInterval)))).app (op ⦋1⦌) e')
            (stdSimplex.vertex 1) = ((SingularSimplex.toMap e' (stdSimplex.vertex 1) :
              ({x}ᶜ : Set unitInterval)) : unitInterval) := rfl
      rw [e0, e1]
      by_cases h : (1 / 2 : ℝ) < (((SingularSimplex.toMap e' (stdSimplex.vertex 0) :
          ({x}ᶜ : Set unitInterval)) : unitInterval) : ℝ)
      · rw [if_pos h, if_pos (hiff.1 h), sub_self]
      · rw [if_neg h, if_neg (fun h' => h (hiff.2 h')), sub_self]
    simp only [Function.comp_apply]
    rw [key, smul_zero]
  -- the simplex around `x`
  have hmem : ∀ j : Fin 2, 0 ≤ a j 0 ∧ a j 0 < 1 := by
    intro j
    have h1 := (hτ (stdSimplex.vertex j)).1
    have h2 : ∑ k, (stdSimplex.vertex j : stdSimplex ℝ (Fin (1 + 1))).1 k • a k = a j := by
      fin_cases j <;> simp
    rw [h2] at h1
    exact coord_mem_of_mem_extChartAt_unitInterval_target hx1 h1
  have hτv : ∀ j : Fin 2,
      ((SingularSimplex.toMap τ (stdSimplex.vertex j) : unitInterval) : ℝ) = a j 0 := by
    intro j
    have h1 := (hτ (stdSimplex.vertex j)).2
    have h2 : ∑ k, (stdSimplex.vertex j : stdSimplex ℝ (Fin (1 + 1))).1 k • a k = a j := by
      fin_cases j <;> simp
    rw [h2] at h1
    change SingularSimplex.toMap τ (stdSimplex.vertex j) = _ at h1
    rw [h1]
    exact (extChartAt_unitInterval_symm hx1 (hmem j).1 (hmem j).2).2
  -- the barycentre is the midpoint
  have ht₀sum : t₀.1 0 + t₀.1 1 = 1 := by
    have := t₀.2.2
    rwa [Fin.sum_univ_two] at this
  have hsum0 : t₀.1 0 * a 0 0 + t₀.1 1 * a 1 0 = 1 / 2 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hsum
    simp only [] at h
    rw [extChartAt_unitInterval_apply hx1 0, Fin.sum_univ_two, hxv] at h
    simpa using h
  -- the edge vector and its direction
  have hi : (0 : ℕ) < finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [finrank_euclideanSpace_fin]
    exact zero_lt_one
  -- the basis `b`, read in the model vector space
  let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) := b
  have hb0 : b' ⟨0, hi⟩ = a 1 - a 0 := hab ⟨0, hi⟩ 1 (by simp)
  have hd : a 1 0 - a 0 0 ≠ 0 := by
    intro h0
    have h1 : a 1 - a 0 = 0 := by
      ext j
      rw [Subsingleton.elim j 0]
      simpa using h0
    rw [← hb0] at h1
    exact b'.ne_zero _ h1
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  have hbe : b' = e.unitsSMul fun _ => Units.mk0 (a 1 0 - a 0 0) hd := by
    refine Basis.eq_of_apply_eq fun i => ?_
    have hi0 : i = ⟨0, hi⟩ := by
      have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
      have := i.2
      ext
      change (i : ℕ) = 0
      omega
    rw [hi0, hb0, Basis.unitsSMul_apply]
    ext j
    rw [Subsingleton.elim j 0]
    simp [e]
  have hicc : (Orientation.icc 0 1).toFun x = Orientation.line := if_pos hx1
  have hor' : b'.orientation = Orientation.line ∧ c = 1 ∨
      b'.orientation = -Orientation.line ∧ c = -1 := by
    rcases hor with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · exact Or.inl ⟨hb.trans hicc, hc⟩
    · exact Or.inr ⟨hb.trans (congrArg Neg.neg hicc), hc⟩
  have hprod : ((∏ _i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))),
      Units.mk0 (a 1 0 - a 0 0) hd : ℝˣ) : ℝ) = a 1 0 - a 0 0 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      finrank_euclideanSpace_fin, pow_one, Units.val_mk0]
  have hbo : b'.orientation = (∏ _i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))),
      Units.mk0 (a 1 0 - a 0 0) hd)⁻¹ • Orientation.line := by
    rw [hbe, Basis.orientation_unitsSMul]
    rfl
  have hline : Orientation.line ≠ -Orientation.line := Module.Ray.ne_neg_self _
  have hcτ : c * singularCoboundary ℤ unitInterval ℤ 0 g τ = 1 := by
    have h0 := ht₀ 0
    have h1 := ht₀ 1
    rw [hf, hτv, hτv]
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · have hu : (((∏ _i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))),
          Units.mk0 (a 1 0 - a 0 0) hd)⁻¹ : ℝˣ) : ℝ) < 0 := by
        rw [Units.val_inv_eq_inv_val, inv_lt_zero, hprod]
        exact hneg
      rw [Module.Ray.units_smul_of_neg _ hu] at hbo
      have hc : c = -1 := by
        rcases hor' with ⟨hb, -⟩ | ⟨-, hc⟩
        · rw [hbo] at hb
          exact absurd hb.symm hline
        · exact hc
      have hlt1 : ¬ (1 / 2 : ℝ) < a 1 0 := by
        have : 1 / 2 - a 1 0 = t₀.1 0 * (a 0 0 - a 1 0) := by
          rw [← hsum0]
          linear_combination a 1 0 * ht₀sum
        nlinarith
      have hlt0 : (1 / 2 : ℝ) < a 0 0 := by
        have : a 0 0 - 1 / 2 = t₀.1 1 * (a 0 0 - a 1 0) := by
          rw [← hsum0]
          linear_combination (-a 0 0) * ht₀sum
        nlinarith
      rw [if_neg hlt1, if_pos hlt0, hc]
      norm_num
    · have hu : 0 < (((∏ _i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))),
          Units.mk0 (a 1 0 - a 0 0) hd)⁻¹ : ℝˣ) : ℝ) := by
        rw [Units.val_inv_eq_inv_val, inv_pos, hprod]
        exact hpos
      rw [Module.Ray.units_smul_of_pos _ hu] at hbo
      have hc : c = 1 := by
        rcases hor' with ⟨-, hc⟩ | ⟨hb, -⟩
        · exact hc
        · rw [hbo] at hb
          exact absurd hb hline
      have hlt1 : (1 / 2 : ℝ) < a 1 0 := by
        have : a 1 0 - 1 / 2 = t₀.1 0 * (a 1 0 - a 0 0) := by
          rw [← hsum0]
          linear_combination (-a 1 0) * ht₀sum
        nlinarith
      have hlt0 : ¬ (1 / 2 : ℝ) < a 0 0 := by
        have : 1 / 2 - a 0 0 = t₀.1 1 * (a 1 0 - a 0 0) := by
          rw [← hsum0]
          linear_combination a 0 0 * ht₀sum
        nlinarith
      rw [if_pos hlt1, if_neg hlt0, hc]
      norm_num
  have key := congrArg (Finsupp.linearCombination ℤ (singularCoboundary ℤ unitInterval ℤ 0 g)) hw
  rw [hFw, map_sub, map_sub, hFu, Finsupp.linearCombination_single, smul_eq_mul, hcτ] at key
  linarith

end

end Manifold

namespace BordismB

noncomputable section

/-- The fundamental cycles of the positive point are the point with coefficient `1`. -/
theorem isFundamentalCycle_point_iff (p : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌)
    (z : singularChain point.carrier 0) :
    Manifold.IsFundamentalCycle point.orientation z ↔ z = Finsupp.single p 1 := by
  have ho : Manifold.Orientation.euclidean 0 = Manifold.Orientation.ofModel (𝓡 0)
      ((EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)).orientation :=
    congrArg (Manifold.Orientation.ofModel (𝓡 0)) (Basis.orientation_reindex _ _).symm
  change Manifold.IsFundamentalCycle (Manifold.Orientation.euclidean 0) _ ↔ _
  rw [ho]
  exact Manifold.isFundamentalCycle_of_subsingleton_iff (E := EuclideanSpace ℝ (Fin 0)) _ p z

/-- The path from `0` to `1` is a fundamental cycle of the interval with its standard
orientation. -/
theorem isFundamentalCycle_intervalChain :
    Manifold.IsFundamentalCycle interval.orientation intervalChain := by
  have hσ : (TopCat.toSSetObjEquiv (TopCat.of unitInterval) (op ⦋1⦌)).symm
      ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩ =
        SingularSimplex.ofPath
          (⟨ContinuousMap.id unitInterval, rfl, rfl⟩ : Path (0 : unitInterval) 1) := by
    refine SingularSimplex.ext_toMap fun t => ?_
    rw [SingularSimplex.toMap_ofPath]
    rfl
  have h := Manifold.isFundamentalCycle_unitInterval
  rw [hσ] at h
  exact h

/-- If the boundary of a fundamental cycle of the unit interval is `c₁` times the end point `1`
minus `c₀` times the end point `0`, then `c₁ = 1`. -/
theorem eq_one_of_singularChainBoundary_eq {z : singularChain unitInterval 1}
    (hz : Manifold.IsFundamentalCycle (Manifold.Orientation.icc 0 1) z) {c₀ c₁ : ℤ}
    (hb : singularChainBoundary unitInterval 1 z =
      Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) c₁ -
        Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) c₀) : c₁ = 1 := by
  have h := hz.linearCombination_boundary_unitInterval
  rw [hb, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single] at h
  norm_num [SingularSimplex.vertexAt] at h
  exact h

/-- Minus the path from `0` to `1`, as a singular chain of the interval run backwards. -/
def flippedIntervalChain : singularChain flippedInterval.carrier (0 + 1) :=
  -Finsupp.single (SingularSimplex.ofPath
    (⟨ContinuousMap.id unitInterval, rfl, rfl⟩ : Path (0 : unitInterval) 1)) 1

/-- Minus the path from `0` to `1` is a fundamental cycle of the interval run backwards, which
has the opposite orientation. -/
theorem isFundamentalCycle_flippedIntervalChain :
    Manifold.IsFundamentalCycle flippedInterval.orientation flippedIntervalChain := by
  have h0 : Manifold.IsFundamentalCycle (Manifold.Orientation.icc 0 1)
      (Finsupp.single (SingularSimplex.ofPath
        (⟨ContinuousMap.id unitInterval, rfl, rfl⟩ : Path (0 : unitInterval) 1)) 1) :=
    isFundamentalCycle_intervalChain
  have h : Manifold.IsFundamentalCycle (-Manifold.Orientation.icc 0 1)
      (-Finsupp.single (SingularSimplex.ofPath
        (⟨ContinuousMap.id unitInterval, rfl, rfl⟩ : Path (0 : unitInterval) 1)) 1) := by
    rw [Manifold.isFundamentalCycle_neg_iff, neg_neg]
    exact h0
  exact h

/-- The boundary of minus the path from `0` to `1` is the end point `0` minus the end point
`1`. -/
theorem singularChainBoundary_flippedIntervalChain :
    singularChainBoundary flippedInterval.carrier (0 + 1) flippedIntervalChain =
      Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) 1 -
        Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) 1 := by
  have h0 : singularChainBoundary unitInterval 1 (Finsupp.single (SingularSimplex.ofPath
      (⟨ContinuousMap.id unitInterval, rfl, rfl⟩ : Path (0 : unitInterval) 1)) 1) =
      Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) 1 -
        Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) 1 :=
    singularChainBoundary_intervalChain
  have h : singularChainBoundary unitInterval 1 (-Finsupp.single (SingularSimplex.ofPath
      (⟨ContinuousMap.id unitInterval, rfl, rfl⟩ : Path (0 : unitInterval) 1)) 1) =
      Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) 1 -
        Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) 1 := by
    rw [map_neg, h0, neg_sub]
  exact h

/-- The incoming end of the interval run backwards is the end point `1`. -/
theorem flippedInterval_inEnd (x : point.carrier) :
    flippedInterval.inEnd x = (1 : unitInterval) := by
  refine Subtype.ext ?_
  have h := coe_intervalOutCollar (Manifold.halfLineMk 0, x)
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero, sub_zero] at h
  exact h

/-- The outgoing end of the interval run backwards is the end point `0`. -/
theorem flippedInterval_outEnd (x : point.carrier) :
    flippedInterval.outEnd x = (0 : unitInterval) := by
  refine Subtype.ext ?_
  have h := coe_intervalInCollar (Manifold.halfLineMk 0, x)
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero] at h
  exact h

/-- The images in the interval run backwards of the chains of the triangulated points at its
two ends: the end point `0` with the sign of the outgoing end, minus the end point `1` with the
sign of the incoming end. -/
theorem mapDomain_flippedInterval_ends (ε₀ ε₁ : ℤˣ) :
    Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom flippedInterval.outEnd)).app (op ⦋0⦌))
        (pointOrientation ε₁).singularChain -
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom flippedInterval.inEnd)).app (op ⦋0⦌))
        (pointOrientation ε₀).singularChain =
      Finsupp.single (SingularSimplex.vertexAt (0 : unitInterval)) ((ε₁ : ℤˣ) : ℤ) -
        Finsupp.single (SingularSimplex.vertexAt (1 : unitInterval)) ((ε₀ : ℤˣ) : ℤ) := by
  have p : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌ :=
    SingularSimplex.vertexAt (0 : EuclideanSpace ℝ (Fin 0))
  have h0 : (TopCat.toSSet.map (TopCat.ofHom flippedInterval.inEnd)).app (op ⦋0⦌) p =
      SingularSimplex.vertexAt (1 : unitInterval) :=
    SingularSimplex.ext_toMap fun t => flippedInterval_inEnd _
  have h1 : (TopCat.toSSet.map (TopCat.ofHom flippedInterval.outEnd)).app (op ⦋0⦌) p =
      SingularSimplex.vertexAt (0 : unitInterval) :=
    SingularSimplex.ext_toMap fun t => flippedInterval_outEnd _
  rw [singularChain_pointOrientation ε₁ p, singularChain_pointOrientation ε₀ p,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, h0, h1]
  rfl

end

end BordismB
