/-
The push of the equator of the round 3-sphere along its normal.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereTriangulationClass
import Canon.Lemmas.Triangulation.SpherePositiveOrdering

/-!
# Pushing the equator along its normal

The map `(x, t) ↦ (x, t) / √(1 + t²)` thickens the round 2-sphere in the round 3-sphere, charted
over the half-space: the outward normal of the equator followed by a positive basis of it and
the direction of `(0, 1)` is a positive basis of `ℝ⁴`.

## Main definitions

* `DefectTQFT.RTDefect.equatorThickening`: this map.
-/

open scoped Manifold ContDiff
open Manifold Module Metric BordismB

noncomputable section

namespace DefectTQFT.RTDefect

/-- The inclusion of `ℝ³` as `ℝ³ × 0`. -/
def equatorInclusion : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i.castSucc 1)

/-- Its coordinates. -/
theorem equatorInclusion_apply (z : EuclideanSpace ℝ (Fin 3)) :
    equatorInclusion z 0 = z 0 ∧ equatorInclusion z 1 = z 1 ∧ equatorInclusion z 2 = z 2 ∧
      equatorInclusion z 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [equatorInclusion, Fin.sum_univ_three, Fin.ext_iff]

/-- The unit normal of the equator. -/
abbrev northPole : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single 3 1

/-- A point off the origin of the line through the normal over a point of the sphere. -/
theorem equatorInclusion_add_ne_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    equatorInclusion x.1 + t • northPole ≠ 0 := fun h => by
  have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have h0 : x.1 = 0 := by
    obtain ⟨a, b, c, -⟩ := equatorInclusion_apply x.1
    ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z i.castSucc) h
    fin_cases i
    · simpa [a] using hi
    · simpa [b] using hi
    · simpa [c] using hi
  simp [h0] at hx

/-- The inclusion keeps norms. -/
theorem norm_equatorInclusion (z : EuclideanSpace ℝ (Fin 3)) : ‖equatorInclusion z‖ = ‖z‖ := by
  obtain ⟨a, b, c, d⟩ := equatorInclusion_apply z
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_three, a, b,
    c, d]
  simp

/-- The thickening, into the round sphere. -/
def equatorPush (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  SphereCone.radial ⟨EuclideanSpace.single 0 1, by simp⟩
    (equatorInclusion p.1.1 + p.2 • northPole)

/-- Its value. -/
theorem coe_equatorPush (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    (equatorPush p : EuclideanSpace ℝ (Fin 4)) =
      ‖equatorInclusion p.1.1 + p.2 • northPole‖⁻¹ •
        (equatorInclusion p.1.1 + p.2 • northPole) :=
  SphereCone.coe_radial _ (equatorInclusion_add_ne_zero p.1 p.2)

/-- It is smooth. -/
theorem contMDiff_equatorPush : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ equatorPush := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have h : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
        equatorInclusion p.1.1 + p.2 • northPole) :=
    (equatorInclusion.contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_fst)).add
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) northPole).contMDiff.comp contMDiff_snd)
  exact (SphereCone.contMDiffOn_radial (n := 3) _).comp_contMDiff h
    fun p => equatorInclusion_add_ne_zero p.1 p.2

/-- The determinant of vectors of the equator followed by the normal. -/
theorem det_equatorInclusion (z : EuclideanSpace ℝ (Fin 3)) (w : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        ![equatorInclusion z, equatorInclusion (w 0), equatorInclusion (w 1), northPole] =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (Fin.cons z w) := by
  obtain ⟨a, b, c, d⟩ := equatorInclusion_apply z
  obtain ⟨a0, b0, c0, d0⟩ := equatorInclusion_apply (w 0)
  obtain ⟨a1, b1, c1, d1⟩ := equatorInclusion_apply (w 1)
  rw [Basis.det_apply, Basis.det_apply, Matrix.det_fin_three, Matrix.det_succ_row _ (Fin.last 3)]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Basis.toMatrix_apply, Fin.succAbove, a, b, c, d,
    a0, b0, c0, d0, a1, b1, c1, d1]
  rw [show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cons_succ]
  ring

/-- The thickening into the sphere preserves orientation along the equator. -/
theorem preservesAt_equatorPush (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((sphereOrientation 2).prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
      ((Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (finrank_self ℝ).symm)).orientation)).PreservesAt
      (sphereOrientation 3) equatorPush (x, 0) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hn : 2 + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) := by simp [Module.finrank_prod]
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := ⟨finCongr hE.symm 0⟩
  set b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).adjustToOrientation ((sphereOrientation 2).toFun x)
  have hb : b.orientation = (sphereOrientation 2).toFun x :=
    Basis.orientation_adjustToOrientation _ _
  have hpos := (basis_orientation_eq_sphereOrientation_iff 2 x b).1 hb
  set B : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))) ℝ
      (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (((b.reindex (finCongr hE)).prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv).reindex
      (finCongr hn)
  have hB : B.orientation =
      ((sphereOrientation 2).prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)).toFun
        (x, 0) := by
    refine ((Orientation.prod_reindex_orientation hE (finrank_self ℝ) (b.reindex (finCongr hE))
      (Basis.singleton (Fin 1) ℝ) hn).symm.trans ?_)
    have e : (b.reindex (finCongr hE)).reindex (finCongr hE.symm) = b :=
      Basis.eq_of_apply_eq fun i => by simp [Basis.reindex_apply]
    rw [e, hb]
    rfl
  set y := equatorPush (x, (0 : ℝ))
  set D := mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) equatorPush (x, (0 : ℝ))
  set ι₂ := mvfderiv (𝓡 2) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    EuclideanSpace ℝ (Fin 3)) x
  set ι₃ := mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
    EuclideanSpace ℝ (Fin 4)) y
  set q₀ := equatorInclusion x.1
  have hy : (y : EuclideanSpace ℝ (Fin 4)) = q₀ := by
    rw [coe_equatorPush]
    simp [norm_equatorInclusion, q₀, mem_sphere_zero_iff_norm.1 x.2]
  have hq : q₀ ≠ 0 := by simpa [q₀] using equatorInclusion_add_ne_zero x 0
  have hd := (differentiableAt_norm_inv_smul (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))
    (y := q₀) hq).hasFDerivAt
  have hh : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
        equatorInclusion p.1.1 + p.2 • northPole) (x, 0) _ :=
    ((equatorInclusion.hasFDerivAt.hasMFDerivAt).comp (x, (0 : ℝ))
      ((((contMDiff_coe_sphere (m := 1)) x).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp
        (x, (0 : ℝ)) (hasMFDerivAt_fst (x, (0 : ℝ))))).add
      (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) northPole).hasFDerivAt.hasMFDerivAt).comp
        (x, (0 : ℝ)) (hasMFDerivAt_snd (x, (0 : ℝ))))
  have hval : ∀ u : EuclideanSpace ℝ (Fin 2) × ℝ, ∃ c : ℝ,
      ι₃ (D u) = equatorInclusion (ι₂ u.1) + u.2 • northPole + c • q₀ := fun u => by
    have h1 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun p => (equatorPush p : EuclideanSpace ℝ (Fin 4))) (x, 0) (ι₃.comp D) :=
      (((contMDiff_coe_sphere (m := 1)) y).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp
        (x, (0 : ℝ)) ((contMDiff_equatorPush _).mdifferentiableAt (by simp)).hasMFDerivAt
    have hd' := hd
    rw [show q₀ = equatorInclusion x.1 + (0 : ℝ) • northPole by simp [q₀]] at hd'
    have h2 := hd'.hasMFDerivAt.comp (x, (0 : ℝ)) hh
    have e : (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
        (equatorPush p : EuclideanSpace ℝ (Fin 4))) = _ := funext coe_equatorPush
    rw [e] at h1
    have h3 := congrArg (fun f => f u) (hasMFDerivAt_unique h1 h2)
    obtain ⟨ν, hν⟩ := exists_eq_smul_add_of_hasFDerivAt_norm_inv_smul
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) (y := q₀) hq hd
      (equatorInclusion (ι₂ u.1) + u.2 • northPole)
    have hn1 : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) q₀‖ = 1 :=
      (norm_equatorInclusion x.1).trans (mem_sphere_zero_iff_norm.1 x.2)
    rw [hn1, one_smul] at hν
    simp only [ContinuousLinearMap.id_apply] at hν
    refine ⟨-ν, ?_⟩
    rw [neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq, hν, add_comm]
    congr 1
    refine h3.trans ?_
    simp only [ContinuousLinearMap.id_apply, zero_smul, add_zero]
    rfl
  choose c hc using hval
  set v : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun j => ι₃ (D (B (finCongr hn j)))
  have hv : (Fin.cons (y : EuclideanSpace ℝ (Fin 4)) v : Fin 4 → _) = Fin.cons q₀ fun j =>
      (![equatorInclusion (ι₂ (b (finCongr hE.symm 0))),
        equatorInclusion (ι₂ (b (finCongr hE.symm 1))), northPole] : Fin 3 → _) j +
      c (B (finCongr hn j)) • q₀ := by
    rw [hy]
    congr 1
    funext j
    simp only [v]
    rw [hc]
    congr 1
    have hB0 : B (finCongr hn 0) = (b (finCongr hE.symm 0), 0) := by
      simp only [B, Basis.reindex_apply, Equiv.symm_apply_apply]
      rw [show (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 from rfl]
      simp
    have hB1 : B (finCongr hn 1) = (b (finCongr hE.symm 1), 0) := by
      simp only [B, Basis.reindex_apply, Equiv.symm_apply_apply]
      rw [show (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 from rfl]
      simp
    have hB2 : B (finCongr hn 2) = (0, 1) := by
      simp only [B, Basis.reindex_apply, Equiv.symm_apply_apply]
      rw [show (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 from rfl]
      simp
    fin_cases j
    · show _ = ![_, _, northPole] 0
      rw [show ((⟨0, _⟩ : Fin 3)) = 0 from rfl, hB0]
      simp
    · show _ = ![_, _, northPole] 1
      rw [show ((⟨1, _⟩ : Fin 3)) = 1 from rfl, hB1]
      simp
    · show _ = ![_, _, northPole] 2
      rw [show ((⟨2, _⟩ : Fin 3)) = 2 from rfl, hB2]
      simp only [one_smul, Matrix.cons_val]
      rw [show ι₂ (0 : EuclideanSpace ℝ (Fin 2)) = 0 from map_zero ι₂, map_zero, zero_add]
  have hdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (y : EuclideanSpace ℝ (Fin 4)) v) := by
    rw [hv, det_cons_add_smul_const]
    exact lt_of_lt_of_eq hpos (det_equatorInclusion x.1 fun j => ι₂ (b (finCongr hE.symm j))).symm
  have hli : LinearIndependent ℝ (D.toLinearMap ∘ B) := by
    have h1 : LinearIndependent ℝ (Fin.cons (y : EuclideanSpace ℝ (Fin 4)) v : Fin 4 → _) := by
      by_contra hcon
      exact hdet.ne' (AlternatingMap.map_linearDependent _ _ hcon)
    have h2 := h1.comp Fin.succ (Fin.succ_injective 3)
    have h3 : LinearIndependent ℝ (fun j : Fin 3 => D (B (finCongr hn j))) :=
      LinearIndependent.of_comp ι₃.toLinearMap h2
    have h4 := h3.comp _ (finCongr hn).symm.injective
    exact h4
  let D' : (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := D.toLinearMap
  have hrank : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Module.finrank_prod]
  have hli' : LinearIndependent ℝ (D' ∘ B) := hli
  have hbij : Function.Bijective D' := by
    have hspan := hli'.span_eq_top_of_card_eq_finrank'
      ((Fintype.card_fin _).trans hrank)
    have hs : Function.Surjective D' := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨B i, rfl⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).2 hs, hs⟩
  let A : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofBijective D' hbij
  refine ⟨A, fun _ => rfl, ?_⟩
  rw [← hB]
  change _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A.finrank_eq)
    (_root_.Orientation.map _ A B.orientation) = (sphereOrientation 3).toFun y
  rw [← Basis.orientation_map, ← Basis.orientation_reindex]
  refine (basis_orientation_eq_sphereOrientation_iff 3 y
    ((B.map A).reindex (finCongr A.finrank_eq))).2 ?_
  refine lt_of_lt_of_eq hdet (congrArg _ (congrArg (Fin.cons _) (funext fun j => ?_)))
  have e : ((B.map A).reindex (finCongr A.finrank_eq))
    (finCongr finrank_euclideanSpace_fin.symm j) =
      A (B (finCongr hn j)) := by
    rw [Basis.reindex_apply, Basis.map_apply]
    exact congrArg (fun i => A (B i)) (Fin.ext rfl)
  exact congrArg ι₃ e.symm

/-- The thickening, into the sphere charted over the half-space. -/
def equatorThickening (p : (ClosedOrientedManifold.sphere 2).carrier × ℝ) :
    (BordismB.sphere 2).carrier :=
  ModelChange.equiv (EuclideanHalfSpace.expChart 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (chartAt_mem_source_expChart 3 _) (equatorPush p)

/-- It is injective on the equator. -/
theorem equatorThickening_injective :
    Function.Injective fun x => equatorThickening (x, 0) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  intro (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (x' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) h
  have h1 := congrArg Subtype.val ((ModelChange.equiv _ _ _).injective h)
  replace h1 := (coe_equatorPush (x, 0)).symm.trans (h1.trans (coe_equatorPush (x', 0)))
  simp only [zero_smul, add_zero, norm_equatorInclusion, mem_sphere_zero_iff_norm.1 x.2,
    mem_sphere_zero_iff_norm.1 x'.2, inv_one, one_smul] at h1
  obtain ⟨a, b, c, -⟩ := equatorInclusion_apply x.1
  obtain ⟨a', b', c', -⟩ := equatorInclusion_apply x'.1
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact a.symm.trans ((congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) h1).trans a')
  · exact b.symm.trans ((congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 1) h1).trans b')
  · exact c.symm.trans ((congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 2) h1).trans c')

/-- It is smooth and preserves orientation along the equator. -/
theorem contMDiff_equatorThickening :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ equatorThickening ∧
      ∀ x, ((ClosedOrientedManifold.sphere 2).orientation.prod
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
          ((Basis.singleton (Fin 1) ℝ).reindex
            (finCongr (finrank_self ℝ).symm)).orientation)).PreservesAt
        (BordismB.sphere 2).orientation equatorThickening (x, 0) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  exact ⟨(OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).contMDiff.comp
    contMDiff_equatorPush, fun x => (ModelChange.preservesAt_equiv_comp_iff _ _
      ((contMDiff_equatorPush _).mdifferentiableAt (by simp))).2 (preservesAt_equatorPush x)⟩

end DefectTQFT.RTDefect

end
