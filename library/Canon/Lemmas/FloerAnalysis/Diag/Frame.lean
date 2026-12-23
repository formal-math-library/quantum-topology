/-
The complex structure of a collared Heegaard surface.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Manifold.Orientation.Prod
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold3.CrossingFrame
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.RingTheory.Complex

/-!
# Complex structures on collared Heegaard surfaces

A Riemann surface `S` with a product neighbourhood `C : S × ℝ → M` which carries its complex
orientation, followed by that of the line, to the orientation of the three-manifold is a complex
structure on the Heegaard surface `C (S × {0})`: at a crossing the velocities of the two curves
and the third axis of the straightening chart form a positive frame of the manifold.

## Main results

* `FloerAnalysis.Diag.isSurfaceComplexStructure_of_collar`.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Diag

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of a surface times a line. -/
private abbrev JS : ModelWithCorners ℝ (ℂ × ℝ) (ModelProd ℂ ℝ) :=
  ModelWithCorners.prod (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℝ)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

omit [IsManifold 𝓘(ℂ) ω S] in
/-- The derivative of a chart of the product at its centre is the identity. -/
private theorem hasMFDerivAt_chart_prod (p : S) (r : ℝ) :
    HasMFDerivAt JS 𝓘(ℝ, ℂ × ℝ) (fun z : S × ℝ => (chartAt ℂ p z.1, z.2)) (p, r)
      (ContinuousLinearMap.id ℝ (ℂ × ℝ)) := by
  have hfun : (fun z : S × ℝ => (chartAt ℂ p z.1, z.2)) =
      extChartAt JS ((p, r) : S × ℝ) := by
    ext z <;> simp [chartAt_self_eq]
  rw [hfun]
  refine ⟨continuousAt_extChartAt _, ?_⟩
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := JS) ((p, r) : S × ℝ)] with z hz
    exact (extChartAt JS ((p, r) : S × ℝ)).right_inv hz
  · exact (extChartAt JS ((p, r) : S × ℝ)).right_inv
      ((extChartAt JS ((p, r) : S × ℝ)).map_source (mem_extChartAt_source _))

/-- The determinant of two horizontal vectors and a third one. -/
private theorem det_horizontal (v v' u : ℂ) (l m r : ℝ) :
    ((Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv).det
      ![(l • (v, (0 : ℝ))), m • (v', (0 : ℝ)), (u, r)] =
      l * m * r * ((starRingEnd ℂ) v * v').im := by
  rw [Basis.det_apply, Matrix.det_fin_three, Manifold3.im_conj_mul]
  have e0 : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := rfl
  have e1 : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := rfl
  have e2 : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := rfl
  simp only [Basis.toMatrix_apply, Basis.repr_reindex, Finsupp.mapDomain_equiv_apply, e0, e1, e2,
    Basis.prod_repr_inl, Basis.prod_repr_inr]
  simp
  ring

/-- The vectors `1`, `i` of the surface and `1` of the line are a positive frame of the collar. -/
theorem prod_orientation_eq {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {oR : Manifold.Orientation 𝓘(ℝ) ℝ}
    (hoR : ∀ t, oR.toFun t =
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
    (hn : finrank ℝ (ℂ × ℝ) = 3) (q : S × ℝ) :
    (oS.prod oR).toFun q =
      (((Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv).reindex
        (finCongr hn.symm)).orientation := by
  refine (congrArg₂ (_root_.Orientation.prod (R := ℝ) (E := ℂ) (F := ℝ))
    (hoS q.1) (hoR q.2)).trans ?_
  refine (_root_.Orientation.prod_basis_orientation
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm))
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm))).trans ?_
  congr 1
  apply Basis.eq_of_apply_eq
  intro k
  obtain ⟨s, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ ℂ ℝ).surjective k
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.reindex_apply, Basis.reindex_apply]
  rcases s with i | j
  · have h : (finSumFinEquiv (m := 2) (n := 1)).symm ((finCongr hn.symm).symm
        (_root_.Orientation.finSumFinrankEquiv ℝ ℂ ℝ (Sum.inl i))) =
        Sum.inl (finCongr Complex.finrank_real_complex i) := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [_root_.Orientation.finSumFinrankEquiv]
      rfl
    rw [h]
    ext <;> simp
  · have h : (finSumFinEquiv (m := 2) (n := 1)).symm ((finCongr hn.symm).symm
        (_root_.Orientation.finSumFinrankEquiv ℝ ℂ ℝ (Sum.inr j))) =
        Sum.inr (finCongr (finrank_self ℝ) j) := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [_root_.Orientation.finSumFinrankEquiv]
      rfl
    rw [h]
    ext <;> simp

/-- An angle of absolute value less than `π` which is trivial on the circle is zero. -/
private theorem eq_zero_of_exp_eq_one {θ : ℝ} (hθ : |θ| < π) (h : Circle.exp θ = 1) : θ = 0 := by
  have h4 := Circle.arg_exp (x := θ) (by linarith [(abs_lt.1 hθ).1]) (abs_lt.1 hθ).2.le
  rw [h] at h4
  simpa using h4.symm

omit [IsManifold 𝓘(ℂ) ω S] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] in
/-- An axis of a chart that runs along a curve of the surface is, read on the collar, a multiple
of the velocity of the curve. -/
private theorem axis_eq_smul {C : S × ℝ → M}
    {F : M → ℂ × ℝ} {c : Circle → S} {s : Circle} (hc : Continuous c)
    (hF : ∀ᶠ p in 𝓝 ((c s, 0) : S × ℝ), F (C p) = (chartAt ℂ (c s) p.1, p.2))
    (ha : IsEmbedding (fun u => C (c u, 0))) (hv : HeegaardFloer.velocity c s ≠ 0)
    {ψ : E3 → M} (hψc : Continuous ψ) (hψi : Injective ψ) (hψ0 : ψ 0 = C (c s, 0))
    {κ : ℝ} (j : Fin 3) {D : E3 →L[ℝ] ℂ × ℝ} (hD : HasFDerivAt (fun v => F (ψ v)) D 0)
    (hax : ∀ x : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ κ * x * θ ∧
      ψ (x • EuclideanSpace.single j 1) = C (c (s * Circle.exp θ), 0)) :
    ∃ l : ℝ, 0 ≤ κ * l ∧
      D (EuclideanSpace.single j 1) = l • (HeegaardFloer.velocity c s, (0 : ℝ)) := by
  choose T hTπ hTs hT using hax
  have hline : Continuous fun x : ℝ => x • (EuclideanSpace.single j 1 : E3) :=
    continuous_id.smul continuous_const
  have hTc : Continuous T :=
    Manifold3.continuous_angle_of_isEmbedding ha s (hψc.comp hline) hTπ hT
  have hT0 : T 0 = 0 := by
    refine eq_zero_of_exp_eq_one (hTπ 0) ?_
    have h1 := hT 0
    rw [zero_smul, hψ0] at h1
    exact mul_eq_left.1 (ha.injective h1).symm
  have hγ : HasDerivAt (fun x : ℝ => F (ψ (x • EuclideanSpace.single j 1)))
      (D (EuclideanSpace.single j 1)) 0 := by
    have hl : HasDerivAt (fun x : ℝ => x • (EuclideanSpace.single j 1 : E3))
        (EuclideanSpace.single j 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1 : E3)
    have h0 : HasFDerivAt (fun v => F (ψ v)) D ((0 : ℝ) • (EuclideanSpace.single j 1 : E3)) := by
      rwa [zero_smul]
    exact h0.comp_hasDerivAt (0 : ℝ) hl
  have hcθ : Continuous fun θ : ℝ => c (s * Circle.exp θ) :=
    hc.comp (continuous_const.mul Circle.exp.continuous)
  have hΓ : HasDerivAt (fun θ : ℝ => F (C (c (s * Circle.exp θ), 0)))
      (HeegaardFloer.velocity c s, (0 : ℝ)) 0 := by
    have hd : DifferentiableAt ℝ (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0 := by
      by_contra h
      exact hv (deriv_zero_of_not_differentiableAt h)
    refine HasDerivAt.congr_of_eventuallyEq
      (hd.hasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))) ?_
    have ht : Tendsto (fun θ : ℝ => ((c (s * Circle.exp θ), 0) : S × ℝ)) (𝓝 0)
        (𝓝 ((c s, 0) : S × ℝ)) := by
      simpa using (hcθ.prodMk (continuous_const (y := (0 : ℝ)))).tendsto 0
    filter_upwards [ht.eventually hF] with θ hθ
    exact hθ
  refine Manifold3.deriv_eq_smul_of_comp hγ hΓ
    (fun h => hv (congrArg Prod.fst h)) hTc.continuousAt hT0 (fun x hx => ?_) hTs
    fun x => by rw [hT x]
  have h2 : x • (EuclideanSpace.single j 1 : E3) = 0 :=
    hψi (by rw [hT x, hx, Circle.exp_zero, mul_one, hψ0])
  simpa using h2

/-- **Complex structures on collared Heegaard surfaces.** A Riemann surface with a product
neighbourhood in an oriented three-manifold, negative side in the lower and positive side in the
upper handlebody, that carries `1, i` and the direction of the line to a positive frame, is a
complex structure on the Heegaard surface. -/
theorem isSurfaceComplexStructure_of_collar (o : Manifold.Orientation (𝓡 3) M)
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {oR : Manifold.Orientation 𝓘(ℝ) ℝ}
    (hoR : ∀ t, oR.toFun t =
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
    {C : S × ℝ → M} (hC : IsLocalDiffeomorph JS (𝓡 3) ∞ C) (hinj : Injective C)
    (hCo : (oS.prod oR).Preserves o C)
    {g : ℕ} {H₁ H₂ : Set M} (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (h₁ : ∀ p t, C (p, t) ∈ H₁ ↔ t ≤ 0) (h₂ : ∀ p t, C (p, t) ∈ H₂ ↔ 0 ≤ t)
    (hsub : H₁ ∩ H₂ ⊆ range fun p => C (p, 0)) :
    HeegaardFloer.IsSurfaceComplexStructure o g H₁ H₂ (fun p => C (p, 0)) := by
  have hemb : IsEmbedding fun p => C (p, 0) :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hC.contMDiff.continuous hinj
      hC.isOpenMap).isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  refine ⟨hs, hemb, hC.contMDiff.comp (contMDiff_id.prodMk contMDiff_const), fun p => ?_,
    Subset.antisymm (range_subset_iff.2 fun p => ⟨(h₁ p 0).2 le_rfl, (h₂ p 0).2 le_rfl⟩) hsub,
    ?_⟩
  · have hd : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun p => C (p, 0)) p
        ((mfderiv JS (𝓡 3) C (p, 0)).comp
          ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℝ))) :=
      (hC.mdifferentiable (by simp) ((p, 0) : S × ℝ)).hasMFDerivAt.comp p
        ((hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) p).prodMk
          (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) (0 : ℝ) p))
    rw [hd.mfderiv]
    refine Injective.comp (g := mfderiv JS (𝓡 3) C (p, 0)) ?_ fun a b h => congrArg Prod.fst h
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hC (p, 0)) (by simp)]
    exact ((hC (p, 0)).mfderivToContinuousLinearEquiv (by simp)).injective
  intro c c' s t ε hv hv' hcross
  obtain ⟨-, ha, hb, -, -, ψ, hψs, hψi, hψo, hψa, hψb, hψ1, hψ2, hψx, hψy⟩ := hcross
  simp only [comp_apply] at hψa hψb hψx hψy
  have heq : c' t = c s := (Prod.ext_iff.1 (hinj (hψb.symm.trans hψa))).1
  have hcc : Continuous c := hemb.continuous_iff.2 ha.continuous
  have hcc' : Continuous c' := hemb.continuous_iff.2 hb.continuous
  set q : S × ℝ := (c s, 0) with hq
  -- the coordinates of the collar near the crossing
  let G : M → S × ℝ := (hC q).localInverse
  let χ : S × ℝ → ℂ × ℝ := fun z => (chartAt ℂ (c s) z.1, z.2)
  let F : M → ℂ × ℝ := fun y => χ (G y)
  have hGC : ∀ᶠ p in 𝓝 q, G (C p) = p := (hC q).localInverse_eventuallyEq_left
  have hGq : G (C q) = q := hGC.self_of_nhds
  have hF : ∀ᶠ p in 𝓝 q, F (C p) = (chartAt ℂ (c s) p.1, p.2) :=
    hGC.mono fun p hp => congrArg χ hp
  have hχ := hasMFDerivAt_chart_prod (c s) (0 : ℝ)
  have hχ' : HasMFDerivAt JS 𝓘(ℝ, ℂ × ℝ) χ (G (C q)) (ContinuousLinearMap.id ℝ (ℂ × ℝ)) := by
    rw [hGq]; exact hχ
  set A : ℂ × ℝ →L[ℝ] E3 := mfderiv JS (𝓡 3) C q with hA
  set A' : E3 →L[ℝ] ℂ × ℝ := mfderiv (𝓡 3) JS G (C q) with hA'
  have hFd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) F (C q) A' :=
    hχ'.comp (C q) ((hC q).localInverse_mdifferentiableAt (by simp)).hasMFDerivAt
  have hAA : ∀ w, A (A' w) = w := fun w => by
    have h := ((hC q).mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply w
    exact h
  set P : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) ψ 0 with hP
  set D : E3 →L[ℝ] ℂ × ℝ := A'.comp P with hDdef
  have hD : HasFDerivAt (fun v => F (ψ v)) D 0 := by
    have hψd := (hψs.mdifferentiable (by simp) (0 : E3)).hasMFDerivAt
    have hFd' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) F (ψ 0) A' := by rw [hψa]; exact hFd
    exact hasMFDerivAt_iff_hasFDerivAt.1 (hFd'.comp (0 : E3) hψd)
  -- the two orientations
  have hn : finrank ℝ (ℂ × ℝ) = 3 := by simp
  have hn' : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  set b : Basis (Fin 3) ℝ (ℂ × ℝ) :=
    (Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv with hb'
  have : Nonempty (Fin (finrank ℝ E3)) := ⟨⟨0, by rw [hn']; norm_num⟩⟩
  let ox : _root_.Orientation ℝ E3 (Fin (finrank ℝ E3)) := o.toFun (C q)
  set bM : Basis (Fin 3) ℝ E3 := ((((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr hn'.symm)).adjustToOrientation ox).reindex (finCongr hn')) with hbM
  have hox : ox = (bM.reindex (finCongr hn'.symm)).orientation := by
    have : bM.reindex (finCongr hn'.symm) = ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr hn'.symm)).adjustToOrientation ox := by
      apply Basis.eq_of_apply_eq; intro i; simp [hbM]
    rw [this, Basis.orientation_adjustToOrientation]
  have hdetA : 0 < bM.det fun i => A (b i) := by
    obtain ⟨L, hL, hLo⟩ := hCo q
    have hLo' := hLo
    rw [prod_orientation_eq hoS hoR hn q] at hLo'
    have h := (Manifold.reindex_map_orientation_eq_iff hn hn' L.finrank_eq b bM L).1
      (hLo'.trans hox)
    exact h.trans_eq (congrArg (fun f : Fin 3 → E3 => bM.det f) (funext fun i => hL (b i)))
  have hdetP : 0 < bM.det fun i => P (EuclideanSpace.single i 1) := by
    obtain ⟨L, hL, hLo⟩ := hψo 0
    have hL0 : (Manifold.Orientation.euclidean 3).toFun 0 =
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr hn'.symm)).orientation :=
      (Basis.orientation_reindex _ _).symm
    rw [hL0] at hLo
    have hox' : ∀ y : M, y = C q → (o.toFun y : _root_.Orientation ℝ E3 (Fin (finrank ℝ E3))) =
        (bM.reindex (finCongr hn'.symm)).orientation := fun y hy => by
      subst hy
      exact hox
    have h := (Manifold.reindex_map_orientation_eq_iff hn' hn' L.finrank_eq
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis bM L).1 (hLo.trans (hox' _ hψa))
    refine h.trans_eq (congrArg (fun f : Fin 3 → E3 => bM.det f) (funext fun i => (hL _).trans ?_))
    exact congrArg P (by simp)
  have hdet : 0 < b.det fun i => D (EuclideanSpace.single i 1) := by
    have h := AlternatingMap.eq_smul_basis_det b (bM.det.compLinearMap A.toLinearMap)
    have h' := DFunLike.congr_fun h fun i => D (EuclideanSpace.single i 1)
    simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at h'
    have e : (fun i => A.toLinearMap (D (EuclideanSpace.single i 1))) =
        fun i => P (EuclideanSpace.single i 1) := funext fun i => hAA _
    rw [show (fun i => A.toLinearMap (D (EuclideanSpace.single i 1))) = _ from e] at h'
    rw [h'] at hdetP
    exact (mul_pos_iff_of_pos_left hdetA).1 hdetP
  -- the three axes
  obtain ⟨l, hl, hl'⟩ := axis_eq_smul hcc hF ha hv hψs.continuous hψi hψa (κ := 1) 0 hD
    fun x => by
      obtain ⟨θ, h1, h2, h3⟩ := hψx x
      refine ⟨θ, h1, by simpa using h2, ?_⟩
      rw [← h3, Manifold3.vec_eq_single_zero]
      congr 1; ext i; fin_cases i <;> simp
  have hF' : ∀ᶠ p in 𝓝 ((c' t, 0) : S × ℝ), F (C p) = (chartAt ℂ (c' t) p.1, p.2) := by
    rw [heq]; exact hF
  obtain ⟨m, hm, hm'⟩ := axis_eq_smul hcc' hF' hb hv' hψs.continuous hψi hψb
    (κ := ((ε : ℤ) : ℝ)) 1 hD fun y => by
      obtain ⟨θ, h1, h2, h3⟩ := hψy y
      refine ⟨θ, h1, h2, ?_⟩
      rw [← h3, Manifold3.vec_eq_single_one]
      congr 1; ext i; fin_cases i <;> simp
  set e2 : E3 := EuclideanSpace.single 2 1 with he2
  have hr : 0 ≤ (D e2).2 := by
    have hl2 : HasDerivAt (fun z : ℝ => z • e2) e2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e2
    have h0 : HasFDerivAt (fun v => F (ψ v)) D ((0 : ℝ) • e2) := by rwa [zero_smul]
    have h4 : HasDerivAt (fun z : ℝ => F (ψ (z • e2))) (D e2) 0 :=
      h0.comp_hasDerivAt (0 : ℝ) hl2
    have h3 : HasDerivAt (fun z : ℝ => (F (ψ (z • e2))).2) (D e2).2 0 :=
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
    have hz : (F (ψ ((0 : ℝ) • e2))).2 = 0 := by
      rw [zero_smul, hψa]
      change (G (C q)).2 = 0
      rw [hGq, hq]
    have hev : ∀ᶠ z : ℝ in 𝓝 0, C (G (ψ (z • e2))) = ψ (z • e2) := by
      have ht : Tendsto (fun z : ℝ => ψ (z • e2)) (𝓝 0) (𝓝 (C q)) := by
        have hc2 : Continuous fun z : ℝ => ψ (z • e2) :=
          hψs.continuous.comp (continuous_id.smul continuous_const)
        simpa [hψa] using hc2.tendsto (0 : ℝ)
      exact ht.eventually (hC q).localInverse_eventuallyEq_right
    simpa using Manifold3.mul_deriv_nonneg_of_eventually_mul_nonneg (c := 1) h3 hz <| by
      filter_upwards [hev] with z hz'
      have hv2 : (z • e2) 2 = z := by simp [he2]
      change 0 ≤ 1 * z * (G (ψ (z • e2))).2
      rw [one_mul]
      rcases le_total 0 z with hz0 | hz0
      · refine mul_nonneg hz0 ((h₂ (G (ψ (z • e2))).1 _).1 ?_)
        rw [Prod.mk.eta, hz']
        exact (hψ2 _).2 (by rw [hv2]; exact hz0)
      · refine mul_nonneg_of_nonpos_of_nonpos hz0 ((h₁ (G (ψ (z • e2))).1 _).1 ?_)
        rw [Prod.mk.eta, hz']
        exact (hψ1 _).2 (by rw [hv2]; exact hz0)
  -- the sign
  have hfun : (fun i => D (EuclideanSpace.single i 1)) =
      ![l • (HeegaardFloer.velocity c s, (0 : ℝ)), m • (HeegaardFloer.velocity c' t, (0 : ℝ)),
        ((D e2).1, (D e2).2)] := by
    funext i
    fin_cases i
    exacts [hl', hm', rfl]
  rw [hfun, hb', det_horizontal] at hdet
  have hεε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rw [one_mul] at hl
  refine pos_of_mul_pos_right (a := l * (((ε : ℤ) : ℝ) * m) * (D e2).2) ?_
    (mul_nonneg (mul_nonneg hl hm) hr)
  calc (0 : ℝ) < _ := hdet
    _ = _ := by linear_combination (norm := ring_nf) (-(l * m * (D e2).2 *
        ((starRingEnd ℂ) (HeegaardFloer.velocity c s) * HeegaardFloer.velocity c' t).im)) * hεε

end FloerAnalysis.Diag

end
