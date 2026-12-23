/-
The prism over a triangle across an axis, under the half turn of a constant field towards the
planar radial field of the axis.
-/
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Manifold.LocalCycle
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.SpherePointCocycle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A prism that covers the origin once, negatively

In `ℝ³` let `H (t, x) = cos (π t) • e₀ + sin (π t) • (0, x₁, x₂)` and let `S` be a triangle of
the plane `x₀ = 0` around the origin, oriented by `(e₁, e₂)`.  Modulo chains off the origin the
prism of `S` under `H` is minus a positive tetrahedron around the origin.

## Main results

* `Export.AxisTurn.isLocalCycleAt_affineSimplex`: an affine simplex read through a map with one
  point over the origin and a derivative there of known sign.
* `Export.AxisTurn.eq_of_single_homologousRel`: the multiple of a simplex around the origin is
  determined by the class relative to the complement of the origin.
* `Export.AxisTurn.homologousRel_prism`: the prism above.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Module Topology
open scoped Manifold

noncomputable section

namespace Export.AxisTurn

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard orientation of `ℝ³` as a manifold. -/
def orientation : Manifold.Orientation (𝓡 3) E3 :=
  Manifold.Orientation.ofModel (𝓡 3) (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation)

/-- The chart of `ℝ³` is the identity. -/
theorem extChartAt_apply (x y : E3) : extChartAt (𝓡 3) x y = y := by
  rw [extChartAt_model_space_eq_id]
  rfl

/-- An affine simplex in the domain `D`, read through a map with the point `p` alone over the
origin, represents the origin with the sign of the derivative on its edges. -/
theorem isLocalCycleAt_affineSimplex (g : C(E3, E3)) {p : E3} {D : Set E3} (hD : D ∈ 𝓝 p)
    (hp : g p = 0) (hgp : ∀ q ∈ D, g q = 0 → q = p) (L : E3 ≃L[ℝ] E3)
    (hL : HasFDerivAt g (L : E3 →L[ℝ] E3) p) (a : Fin 4 → E3)
    (ha : ∀ t : stdSimplex ℝ (Fin 4), SingularSimplex.affine a t ∈ D)
    (t₀ : stdSimplex ℝ (Fin 4)) (ht₀ : ∀ k, 0 < t₀ k) (h₀ : SingularSimplex.affine a t₀ = p)
    (c : ℤ) (hc : c = 1 ∨ c = -1)
    (hdet : 0 < (c : ℝ) * (Matrix.of fun i j : Fin 3 => L (a j.succ - a 0) i).det) :
    Manifold.IsLocalCycleAt orientation (Finsupp.single (SingularSimplex.affineSimplex g a) c)
      (0 : E3) := by
  let e : Basis (Fin 3) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let v : Fin 3 → E3 := fun j => L (a j.succ - a 0)
  have hdet' : e.det v = (Matrix.of fun i j : Fin 3 => L (a j.succ - a 0) i).det := by
    rw [Basis.det_apply]
    congr 1
  have hne : e.det v ≠ 0 := by
    rw [hdet']
    intro h
    rw [h, mul_zero] at hdet
    exact lt_irrefl _ hdet
  obtain ⟨hli, hsp⟩ := e.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hne)
  let b : Basis (Fin 3) ℝ E3 := Basis.mk hli hsp.ge
  have hb : ⇑b = v := Basis.coe_mk _ _
  let κ : Fin 3 ≃ Fin (finrank ℝ E3) := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  have hs : SingularSimplex.affineSimplex g a =
      affineSimplexOn (g.continuous.continuousOn (s := D)) a ha := SingularSimplex.ext_toMap
    fun t => by rw [affineSimplexOn, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
      SingularSimplex.toMap_ofMap]; rfl
  rw [hs]
  refine Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq (finrank_euclideanSpace_fin)
    g.continuous.continuousOn hD hp BoundarylessManifold.isInteriorPoint
    hgp L (hL.congr_of_eventuallyEq (.of_forall fun q => extChartAt_apply _ _)) a ha t₀ ht₀ h₀
    (b.reindex κ) (fun i k hk => ?_) c ?_
  · have hk' : (κ.symm i).succ = k := Fin.ext (by rw [Fin.val_succ, hk]; simp [κ])
    exact ((Basis.reindex_apply b κ i).trans (congrFun hb _)).trans
      (congrArg (fun k => L (a k - a 0)) hk')
  · show (b.reindex κ).orientation = (e.reindex κ).orientation ∧ c = 1 ∨
      (b.reindex κ).orientation = -(e.reindex κ).orientation ∧ c = -1
    rw [Basis.orientation_reindex, Basis.orientation_reindex]
    rcases hc with rfl | rfl
    · refine Or.inl ⟨congrArg _ ?_, rfl⟩
      refine ((Basis.orientation_eq_iff_det_pos e b).2 ?_).symm
      rw [hb, hdet']
      simpa using hdet
    · refine Or.inr ⟨?_, rfl⟩
      rcases Basis.orientation_eq_or_eq_neg b e.orientation with h | h
      · have h' := (Basis.orientation_eq_iff_det_pos e b).1 h
        rw [hb, hdet'] at h'
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hdet
        linarith
      · rw [h, _root_.Orientation.reindex_neg]
        exact (neg_neg (_root_.Orientation.reindex ℝ E3 κ b.orientation)).symm

/-- Multiples of a simplex around the origin which are homologous off it are equal. -/
theorem eq_of_single_homologousRel {τ : (TopCat.toSSet.obj (TopCat.of E3)) _⦋3⦌}
    (hτ : ∃ c : ℤ, Manifold.IsLocalCycleAt orientation (Finsupp.single τ c) (0 : E3))
    {d d' : ℤ} (h : HomologousRel ({0}ᶜ : Set E3) (Finsupp.single τ d) (Finsupp.single τ d')) :
    d = d' := by
  obtain ⟨c, hc⟩ := hτ
  obtain ⟨ρ, hρ, hv, h1⟩ := hc.exists_cocycle_isVanishingOn_compl_singleton (d := 2)
    (by simp) BoundarylessManifold.isInteriorPoint
  obtain ⟨w, u, hu, hw⟩ := h
  have h0 : Finsupp.linearCombination ℤ ρ (singularChainBoundary E3 (2 + 1 + 1) w) = 0 := by
    rw [Manifold.IntersectionForm.linearCombination_singularChainBoundary_real (2 + 1) ρ w, hρ]
    simp
  have hu0 : Finsupp.linearCombination ℤ ρ u = 0 :=
    Manifold.IntersectionForm.linearCombination_eq_zero_of_mem_singularChainsIn hv hu
  rw [hw, map_sub, map_sub, hu0, sub_zero, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, zsmul_eq_mul, zsmul_eq_mul] at h0
  rw [Finsupp.linearCombination_single, zsmul_eq_mul] at h1
  have hρ0 : ρ τ ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact zero_ne_one h1
  have : ((d' : ℝ) - d) * ρ τ = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_right hρ0
  exact_mod_cast (sub_eq_zero.1 this).symm

/-- The half turn of `e₀` towards `(0, x₁, x₂)`, the time being the first coordinate. -/
def turnMap : C(E3, E3) :=
  ⟨fun x => !₂[Real.cos (Real.pi * x 0), Real.sin (Real.pi * x 0) * x 1,
    Real.sin (Real.pi * x 0) * x 2], by fun_prop⟩

/-- The vertices of the triangle. -/
def corner : Fin 3 → E3 := ![!₂[0, -1, -1], !₂[0, 2, -1], !₂[0, -1, 2]]

/-- The triangle, in the whole space. -/
def triangle : (TopCat.toSSet.obj (TopCat.of ↥(Set.univ : Set E3))) _⦋2⦌ :=
  SingularSimplex.affineSimplex (⟨fun x => ⟨x, trivial⟩, by fun_prop⟩ : C(E3, ↥(Set.univ : Set E3)))
    corner

/-- The vertices of the triangle under the simplices of the prism, listed. -/
theorem predAbove_eq (i : Fin 3) (k : Fin 4) :
    i.predAbove k = ![![0, 0, 1, 2], ![0, 1, 1, 2], ![0, 1, 2, 2]] i k := by
  decide +revert

/-- The vertices of the simplices of the prism, the height first. -/
def prismVertex (i : Fin 3) (k : Fin 4) : E3 :=
  !₂[if i.castSucc < k then (1 : ℝ) else 0, corner (i.predAbove k) 1, corner (i.predAbove k) 2]

/-- The height of a simplex of the prism is a sum of barycentric coordinates. -/
theorem prismVertex_height (i : Fin 3) (t : stdSimplex ℝ (Fin 4)) :
    SingularSimplex.affine (prismVertex i) t 0 =
      coordSum (Finset.univ.filter fun k => i.castSucc < k) t := by
  rw [coe_coordSum, Finset.sum_filter, SingularSimplex.affine_apply]
  simp [prismVertex, Fin.sum_univ_four]

variable {H : C(unitInterval × ↥(Set.univ : Set E3), E3)}

/-- The simplices of the prism under the half turn. -/
theorem prismSimplex_eq (hH : ∀ (t : unitInterval) (x : ↥(Set.univ : Set E3)), H (t, x) =
      Real.cos (Real.pi * t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.sin (Real.pi * t) • !₂[0, (x : E3) 1, (x : E3) 2]) (i : Fin 3) :
    prismSimplex H triangle i = SingularSimplex.affineSimplex turnMap (prismVertex i) := by
  refine SingularSimplex.ext_toMap fun t => ?_
  rw [prismSimplex, triangle, SingularSimplex.affineSimplex, SingularSimplex.affineSimplex,
    SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap]
  show H ((prismMap i t).2, ⟨SingularSimplex.affine corner (prismMap i t).1, trivial⟩) = _
  rw [hH]
  show Real.cos (Real.pi *
      (coordSum (Finset.univ.filter fun k => i.castSucc < k) t : ℝ)) • _ +
    Real.sin (Real.pi * (coordSum (Finset.univ.filter fun k => i.castSucc < k) t : ℝ)) •
      !₂[0, SingularSimplex.affine corner (stdSimplex.map i.predAbove t) 1,
        SingularSimplex.affine corner (stdSimplex.map i.predAbove t) 2] = _
  rw [← prismVertex_height, SingularSimplex.affine_map]
  have h1 : SingularSimplex.affine (corner ∘ i.predAbove) t 1 =
      SingularSimplex.affine (prismVertex i) t 1 := by
    simp [SingularSimplex.affine_apply, prismVertex, Fin.sum_univ_four]
  have h2 : SingularSimplex.affine (corner ∘ i.predAbove) t 2 =
      SingularSimplex.affine (prismVertex i) t 2 := by
    simp [SingularSimplex.affine_apply, prismVertex, Fin.sum_univ_four]
  rw [h1, h2]
  show _ = turnMap (SingularSimplex.affine (prismVertex i) t)
  ext j
  fin_cases j <;> simp [turnMap]

/-- Over the origin lies only the middle height on the axis. -/
theorem eq_of_turnMap_eq_zero {x : E3} (hx : x 0 ∈ Set.Icc (0 : ℝ) 1) (h : turnMap x = 0) :
    x 0 = 1 / 2 ∧ x 1 = 0 ∧ x 2 = 0 := by
  have hpi := Real.pi_pos
  have h0 : Real.cos (Real.pi * x 0) = 0 := by simpa [turnMap] using congrArg (fun y : E3 => y 0) h
  have h1 : Real.sin (Real.pi * x 0) * x 1 = 0 := by
    simpa [turnMap] using congrArg (fun y : E3 => y 1) h
  have h2 : Real.sin (Real.pi * x 0) * x 2 = 0 := by
    simpa [turnMap] using congrArg (fun y : E3 => y 2) h
  have hh : x 0 = 1 / 2 := by
    rw [← Real.cos_pi_div_two] at h0
    have := Real.injOn_cos (x₁ := Real.pi * x 0) ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      (x₂ := Real.pi / 2) ⟨by positivity, by linarith⟩ h0
    field_simp at this
    linarith
  rw [hh, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_mul] at h1 h2
  exact ⟨hh, h1, h2⟩

/-- A positive tetrahedron around the origin represents it. -/
theorem isLocalCycleAt_tetrahedron : Manifold.IsLocalCycleAt orientation
    (Finsupp.single (SingularSimplex.affineSimplex (ContinuousMap.id E3)
      ![!₂[(-1 : ℝ), -1, -1], !₂[3, -1, -1], !₂[-1, 3, -1], !₂[-1, -1, 3]]) 1) (0 : E3) := by
  refine isLocalCycleAt_affineSimplex (ContinuousMap.id E3) (p := 0) Filter.univ_mem rfl
    (fun q _ h => h) (ContinuousLinearEquiv.refl ℝ E3) (hasFDerivAt_id _) _
    (fun _ => trivial) ⟨fun _ => 1 / 4, fun _ => by norm_num, by simp⟩
    (fun k => by change (0 : ℝ) < 1 / 4; norm_num) ?_ 1 (Or.inl rfl) ?_
  · rw [SingularSimplex.affine_apply]
    show ∑ k : Fin 4, (1 / 4 : ℝ) • _ = (0 : E3)
    ext j
    fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num
  · simp [Matrix.det_fin_three]
    norm_num

/-- The derivative of the half turn where it vanishes. -/
theorem hasFDerivAt_turnMap : ∃ L : E3 ≃L[ℝ] E3,
    (∀ x, L x = !₂[-Real.pi * x 0, x 1, x 2]) ∧
      HasFDerivAt turnMap (L : E3 →L[ℝ] E3) !₂[1 / 2, 0, 0] := by
  have hpi := Real.pi_ne_zero
  let l : E3 ≃ₗ[ℝ] E3 :=
    { toFun := fun x => !₂[-Real.pi * x 0, x 1, x 2]
      invFun := fun x => !₂[-(x 0 / Real.pi), x 1, x 2]
      map_add' := fun x y => by ext j; fin_cases j <;> simp [mul_add]
      map_smul' := fun r x => by ext j; fin_cases j <;> simp [mul_left_comm]
      left_inv := fun x => by ext j; fin_cases j <;> simp; field_simp
      right_inv := fun x => by ext j; fin_cases j <;> simp; field_simp }
  refine ⟨l.toContinuousLinearEquiv, fun x => rfl, ?_⟩
  set p : E3 := !₂[1 / 2, 0, 0] with hp
  have hc : ∀ i : Fin 3, HasFDerivAt (fun x : E3 => x i)
      (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ) p := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have ha := (hc 0).const_mul Real.pi
  have hsin : Real.sin (Real.pi * p 0) = 1 := by
    rw [hp]; simp [show Real.pi * 2⁻¹ = Real.pi / 2 by ring]
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro j
  rw [hasFDerivWithinAt_univ]
  fin_cases j
  · refine (ha.cos.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun x => by simp [turnMap])
    ext x
    simp [l, hsin]
  · refine ((ha.sin.mul (hc 1)).congr_fderiv ?_).congr_of_eventuallyEq
      (.of_forall fun x => by simp [turnMap])
    ext x
    simp [l, hp, show Real.pi * 2⁻¹ = Real.pi / 2 by ring]
  · refine ((ha.sin.mul (hc 2)).congr_fderiv ?_).congr_of_eventuallyEq
      (.of_forall fun x => by simp [turnMap])
    ext x
    simp [l, hp, show Real.pi * 2⁻¹ = Real.pi / 2 by ring]

/-- The middle simplex of the prism represents the origin positively. -/
theorem isLocalCycleAt_middle : Manifold.IsLocalCycleAt orientation
    (Finsupp.single (SingularSimplex.affineSimplex turnMap (prismVertex 1)) 1) (0 : E3) := by
  obtain ⟨L, hLx, hL⟩ := hasFDerivAt_turnMap
  have hop : IsOpen (Set.ofPred fun x : E3 => 0 < x 0 ∧ x 0 < 1) :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)
  refine isLocalCycleAt_affineSimplex turnMap 
    (D := (fun x : E3 => x 0) ⁻¹' Set.Icc (0 : ℝ) 1)
    (Filter.mem_of_superset (hop.mem_nhds (x := !₂[(1 / 2 : ℝ), 0, 0]) (by simp; norm_num))
      fun x hx => ⟨hx.1.le, hx.2.le⟩) ?_ ?_ L hL _ (fun t => ?_)
    ⟨![1 / 3, 1 / 6, 1 / 6, 1 / 3], fun k => by fin_cases k <;> simp,
      by simp [Fin.sum_univ_four]; norm_num⟩
    (fun k => by
      show (0 : ℝ) < ![1 / 3, 1 / 6, 1 / 6, 1 / 3] k
      fin_cases k <;> simp) ?_ 1 (Or.inl rfl) ?_
  · ext j
    fin_cases j <;> simp [turnMap, show Real.pi * 2⁻¹ = Real.pi / 2 by ring]
  · intro q hq hq0
    obtain ⟨h0, h1, h2⟩ := eq_of_turnMap_eq_zero hq hq0
    ext j
    fin_cases j <;> simp [h0, h1, h2]
  · show SingularSimplex.affine (prismVertex 1) t 0 ∈ Set.Icc (0 : ℝ) 1
    rw [prismVertex_height]
    exact (coordSum _ t).2
  · rw [SingularSimplex.affine_apply]
    show ∑ k, (![1 / 3, 1 / 6, 1 / 6, 1 / 3] : Fin 4 → ℝ) k • prismVertex 1 k = _
    ext j
    fin_cases j <;>
      simp [Fin.sum_univ_four, prismVertex, corner, predAbove_eq] <;> norm_num
  · simp [hLx, Matrix.det_fin_three, prismVertex, corner, predAbove_eq]
    nlinarith [Real.pi_pos]

/-- The two outer simplices of the prism miss the origin. -/
theorem turnMap_affine_ne_zero {i : Fin 3} (hi : i ≠ 1) (t : stdSimplex ℝ (Fin 4)) :
    turnMap (SingularSimplex.affine (prismVertex i) t) ≠ 0 := by
  intro h
  obtain ⟨h0, h1, h2⟩ := eq_of_turnMap_eq_zero (by
    rw [prismVertex_height]; exact (coordSum _ t).2) h
  have hs := stdSimplex.sum_eq_one t
  have hn := fun k => stdSimplex.zero_le t k
  rw [Fin.sum_univ_four] at hs
  fin_cases i
  · simp [SingularSimplex.affine_apply, Fin.sum_univ_four, prismVertex, corner,
      predAbove_eq] at h0 h1 h2
    linarith [hn 0, hn 1, hn 2, hn 3]
  · exact hi rfl
  · simp [SingularSimplex.affine_apply, Fin.sum_univ_four, prismVertex, corner,
      predAbove_eq] at h0 h1 h2
    linarith [hn 0, hn 1, hn 2, hn 3]

/-- **The prism over the triangle is minus a positive tetrahedron around the origin.** -/
theorem homologousRel_prism (hH : ∀ (t : unitInterval) (x : ↥(Set.univ : Set E3)), H (t, x) =
      Real.cos (Real.pi * t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.sin (Real.pi * t) • !₂[0, (x : E3) 1, (x : E3) 2]) :
    HomologousRel ({0}ᶜ : Set E3)
      (Finsupp.single (SingularSimplex.affineSimplex (ContinuousMap.id E3)
        ![!₂[(-1 : ℝ), -1, -1], !₂[3, -1, -1], !₂[-1, 3, -1], !₂[-1, -1, 3]]) (-1))
      (prismOperator H 2 (Finsupp.single triangle 1)) := by
  have hout : ∀ i : Fin 3, i ≠ 1 → HomologousRel ({0}ᶜ : Set E3)
      (Finsupp.single (prismSimplex H triangle i) 1) 0 := fun i hi => HomologousRel.of_mem <|
    single_mem_singularChainsIn_of_forall_mem _ (fun t => by
      rw [prismSimplex_eq hH, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
      exact turnMap_affine_ne_zero hi t) 1
  have hmid := (Manifold.IsLocalCycleAt.homologousRel (finrank_euclideanSpace_fin)
    BoundarylessManifold.isInteriorPoint isLocalCycleAt_tetrahedron
    isLocalCycleAt_middle).neg
  rw [← prismSimplex_eq hH, ← Finsupp.single_neg] at hmid
  rw [prismOperator_single, one_smul, Fin.sum_univ_three]
  refine hmid.trans (HomologousRel.symm ?_)
  have h := ((hout 0 (by decide)).add (HomologousRel.refl _
    (-Finsupp.single (prismSimplex H triangle 1) (1 : ℤ)))).add (hout 2 (by decide))
  simpa using h

end Export.AxisTurn

end
