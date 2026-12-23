import Canon.Lemmas.AdditionalLemmas.MarkedTorus

/-!
# A field of planes along a vertical segment that tilts into the segment

In the cylinder `[0, 1] × ℝ³ / ℤ³`, the field of the planes spanned by the first coordinate vector
of the torus and by the combination of the second coordinate vector and the direction of the
segment, with weights `1 - f t` and `f t` at the level `t`.  For a smooth function `f` that vanishes
near `0` and `1` this is a smooth field of planes which is horizontal at both ends; where `f` is one
it contains the direction of the segment.
-/

open Set Topology
open scoped Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.ProdOverHalfSpace
open InstantonFloer InstantonFloer.TorusAxis
open InstantonFloer.OrientedCylinder (Space)

noncomputable section

namespace AdditionalLemmas.MarkedTorus

/-- The combination of the second coordinate vector of the torus and the direction of the segment
with weights `1 - f t` and `f t`, at the level `t`. -/
def tilted (f : ℝ → ℝ) (p : Space 3 (FlatTorus 3)) : TangentSpace (𝓡∂ (3 + 1)) p :=
  modelEquiv 3 (f (toProd p).1 • EuclideanSpace.single 0 1, (1 - f (toProd p).1) • direction 1)

/-- The level of a point of the cylinder is a smooth function. -/
theorem contMDiff_level :
    ContMDiff (𝓡∂ (3 + 1)) 𝓘(ℝ) ∞ (fun p : Space 3 (FlatTorus 3) => ((toProd p).1 : ℝ)) :=
  contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp
    (Manifold.ProdOverHalfSpace.diffeomorph 3 (Icc (0 : ℝ) 1 × FlatTorus 3) ∞).symm.contMDiff)

/-- Below its upper end, the changes of coordinates of the segment are the identity. -/
theorem tangentCoordChange_Icc {s t : Icc (0 : ℝ) 1} (hs : (s : ℝ) < 1) (ht : (t : ℝ) < 1)
    (u : EuclideanSpace ℝ (Fin 1)) : tangentCoordChange (𝓡∂ 1) s t s u = u := by
  have h : achart (EuclideanHalfSpace 1) s = achart (EuclideanHalfSpace 1) t :=
    Subtype.ext (by
      change (if (s : ℝ) < 1 then _ else _) = (if (t : ℝ) < 1 then _ else _)
      rw [if_pos hs, if_pos ht])
  have h2 : tangentCoordChange (𝓡∂ 1) s t s = tangentCoordChange (𝓡∂ 1) s s s := by
    unfold tangentCoordChange
    rw [h]
  rw [h2]
  exact tangentCoordChange_self (mem_extChartAt_source s)

/-- Below the upper end, the tilted field is smooth. -/
theorem contMDiffOn_tilted {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiffOn (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
      (fun p : Space 3 (FlatTorus 3) => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (3 + 1))) p
        (tilted f p) : TangentBundle (𝓡∂ (3 + 1)) (Space 3 (FlatTorus 3))))
      {p | ((toProd p).1 : ℝ) < 1} := by
  intro p₀ hp₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [Bundle.contMDiffAt_section]
  have hev : (fun p : Space 3 (FlatTorus 3) =>
      (trivializationAt (EuclideanSpace ℝ (Fin (3 + 1))) (TangentSpace (𝓡∂ (3 + 1))) p₀
        (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (3 + 1))) p (tilted f p))).2)
        =ᶠ[𝓝 p₀] fun p => modelEquiv 3 (f (toProd p).1 • EuclideanSpace.single 0 1,
          (1 - f (toProd p).1) • direction 1) := by
    have hs : (extChartAt (𝓡∂ (3 + 1)) p₀).source ∈ 𝓝 p₀ := extChartAt_source_mem_nhds p₀
    have ht : {p : Space 3 (FlatTorus 3) | ((toProd p).1 : ℝ) < 1} ∈ 𝓝 p₀ :=
      (isOpen_lt contMDiff_level.continuous continuous_const).mem_nhds hp₀
    filter_upwards [hs, ht] with p hp hp1
    have hp' := (mem_extChartAt_source_iff p₀ p).1 hp
    have hp2 := hp'
    rw [extChartAt_prod] at hp2
    have h := tangentCoordChange_eq p p₀ p ⟨mem_extChartAt_source _, hp'⟩
    rw [tangentCoordChange_prod ⟨mem_extChartAt_source _, hp2.1⟩
      ⟨mem_extChartAt_source _, hp2.2⟩,
      FlatTorus.tangentCoordChange_eq_id (mem_extChartAt_source _) hp2.2] at h
    rw [TangentBundle.trivializationAt_apply]
    change tangentCoordChange (𝓡∂ (3 + 1)) p p₀ p (modelEquiv 3 _) = _
    rw [h]
    change modelEquiv 3 ((tangentCoordChange (𝓡∂ 1) (toProd p).1 (toProd p₀).1 (toProd p).1).prodMap
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
      ((modelEquiv 3).symm (modelEquiv 3 _))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg (modelEquiv 3) (Prod.ext (tangentCoordChange_Icc hp1 hp₀ _) rfl)
  have hf' : ContMDiff (𝓡∂ (3 + 1)) 𝓘(ℝ) ∞ fun p : Space 3 (FlatTorus 3) => f (toProd p).1 :=
    hf.contMDiff.comp contMDiff_level
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  exact ((modelEquiv 3).contDiff.contMDiff.comp ((hf'.smul contMDiff_const).prodMk_space
    ((contMDiff_const.sub hf').smul contMDiff_const))).contMDiffAt

/-- A smooth function that vanishes below `1/4` and above `3/4` and is one at `1/2`. -/
def bump (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t - 1) * Real.smoothTransition (3 - 4 * t)

/-- The function `bump` is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The function `bump` vanishes above `3/4`. -/
theorem bump_eq_zero {t : ℝ} (ht : 3 / 4 ≤ t) : bump t = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * t) (by linarith), mul_zero]

/-- The function `bump` vanishes at `0`. -/
theorem bump_zero : bump 0 = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (x := 4 * 0 - 1) (by norm_num), zero_mul]

/-- The function `bump` is one at `1/2`. -/
theorem bump_half : bump (1 / 2) = 1 := by
  rw [bump, Real.smoothTransition.one_of_one_le (x := 4 * (1 / 2) - 1) (by norm_num),
    Real.smoothTransition.one_of_one_le (x := 3 - 4 * (1 / 2)) (by norm_num), mul_one]

/-- Where `bump` vanishes, the tilted field is the second coordinate vector of the torus. -/
theorem tilted_bump_eq {p : Space 3 (FlatTorus 3)} (hp : bump (toProd p).1 = 0) :
    tilted bump p = vertical (direction 1) p := by
  rw [tilted, hp, zero_smul, sub_zero, one_smul]
  rfl

/-- The first coordinate vector of the torus, and the combination of the direction of the segment
and the second coordinate vector with weights `b` and `1 - b`. -/
def pair (b : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin (3 + 1)) :=
  ![modelEquiv 3 (0, direction 0),
    modelEquiv 3 (b • EuclideanSpace.single 0 1, (1 - b) • direction 1)]

/-- The two vectors of `pair` are independent. -/
theorem linearIndependent_pair (b : ℝ) : LinearIndependent ℝ (pair b) := by
  rw [pair, LinearIndependent.pair_iff]
  intro s t hst
  rw [← map_smul, ← map_smul, ← map_add] at hst
  have h1 := (modelEquiv 3).injective (hst.trans (map_zero _).symm)
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) => z.1 0) h1
  have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) => z.2 0) h1
  have h4 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) => z.2 1) h1
  simp [direction] at h2 h3 h4
  exact ⟨h3, h2.elim id fun hb => h4.elim id fun h => by linarith⟩

/-- The first coordinate vector of the torus and the tilted field. -/
def frame (i : Fin 2) (p : Space 3 (FlatTorus 3)) : TangentSpace (𝓡∂ (3 + 1)) p :=
  pair (bump (toProd p).1) i

/-- The plane that tilts into the segment. -/
def tiltedPlane (p : Space 3 (FlatTorus 3)) : Submodule ℝ (EuclideanSpace ℝ (Fin (3 + 1))) :=
  Submodule.span ℝ (range (pair (bump (toProd p).1)))

/-- The tilted plane has dimension two. -/
theorem finrank_tiltedPlane (p : Space 3 (FlatTorus 3)) :
    Module.finrank ℝ (tiltedPlane p) = 2 :=
  (finrank_span_eq_card (linearIndependent_pair _)).trans (Fintype.card_fin 2)

/-- Where `bump` vanishes, the tilted plane is the plane of the torus. -/
theorem tiltedPlane_eq {p : Space 3 (FlatTorus 3)} (hp : bump (toProd p).1 = 0) :
    tiltedPlane p = planeAt := by
  rw [← span_vertical p, tiltedPlane]
  congr 2
  funext i
  fin_cases i
  · rfl
  · exact tilted_bump_eq hp

/-- Around each point of the cylinder, the tilted planes are spanned by two smooth fields, the first
of which is the first coordinate vector of the torus. -/
theorem exists_frame (x : Space 3 (FlatTorus 3)) :
    ∃ (U : Set (Space 3 (FlatTorus 3)))
      (V : Fin 2 → ∀ y : Space 3 (FlatTorus 3), TangentSpace (𝓡∂ (3 + 1)) y),
      IsOpen U ∧ x ∈ U ∧
      (∀ i, ContMDiffOn (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
        (fun y => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (3 + 1))) y (V i y) :
          TangentBundle (𝓡∂ (3 + 1)) (Space 3 (FlatTorus 3)))) U) ∧
      ∀ y ∈ U, V 0 y = vertical (direction 0) y ∧
        Submodule.span ℝ (range fun i => V i y) = tiltedPlane y := by
  by_cases hx : ((toProd x).1 : ℝ) < 1
  · refine ⟨{p | ((toProd p).1 : ℝ) < 1}, frame, isOpen_lt contMDiff_level.continuous
      continuous_const, hx, fun i => ?_, fun y _ => ⟨rfl, rfl⟩⟩
    fin_cases i
    · exact (contMDiff_vertical _).contMDiffOn
    · exact contMDiffOn_tilted contDiff_bump
  · refine ⟨{p | 3 / 4 < ((toProd p).1 : ℝ)}, fun i => vertical (direction i),
      isOpen_lt continuous_const contMDiff_level.continuous, by
        change 3 / 4 < ((toProd x).1 : ℝ)
        linarith, fun i => (contMDiff_vertical _).contMDiffOn,
      fun y hy => ⟨rfl, (span_vertical y).trans (tiltedPlane_eq (bump_eq_zero hy.le)).symm⟩⟩

/-- The point over `x` at the level `1/2`. -/
def middle (x : FlatTorus 3) : Space 3 (FlatTorus 3) :=
  ofProd ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1), x)

/-- At the level `1/2`, the tilted plane contains the direction of the segment. -/
theorem mem_tiltedPlane_middle (x : FlatTorus 3) (a : ℝ) :
    modelEquiv 3 (a • EuclideanSpace.single 0 1, 0) ∈ tiltedPlane (middle x) := by
  have h : pair (bump (toProd (middle x)).1) 1 = modelEquiv 3 (EuclideanSpace.single 0 1, 0) := by
    change modelEquiv 3 (bump (1 / 2) • EuclideanSpace.single 0 1,
      (1 - bump (1 / 2)) • direction 1) = _
    rw [bump_half, one_smul, sub_self, zero_smul]
  have h2 : modelEquiv 3 (a • EuclideanSpace.single 0 1, 0) =
      a • pair (bump (toProd (middle x)).1) 1 := by
    rw [h, ← map_smul, Prod.smul_mk, smul_zero]
  rw [h2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self 1))

/-- At the two ends of the cylinder, the tilted plane is the plane of the torus. -/
theorem mem_tiltedPlane_incl (q : FlatTorus 3 ⊕ FlatTorus 3) (w : EuclideanSpace ℝ (Fin (3 + 1))) :
    w ∈ tiltedPlane (cylinder.incl q) ↔
      ∃ u ∈ plane, mfderiv (𝓡 3) (𝓡∂ (3 + 1)) cylinder.incl q u = w := by
  rcases q with y | y
  · rw [tiltedPlane_eq (p := cylinder.incl (Sum.inl y)) (by
      rw [TorusAxis.cylinder_incl_inl]
      exact bump_zero)]
    exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, (TorusAxis.mfderiv_cylinder_incl_inl _ u).trans h⟩,
      fun ⟨u, hu, h⟩ => ⟨u, hu, (TorusAxis.mfderiv_cylinder_incl_inl _ u).symm.trans h⟩⟩
  · rw [tiltedPlane_eq (p := cylinder.incl (Sum.inr y)) (by
      rw [TorusAxis.cylinder_incl_inr]
      exact bump_eq_zero (by
        change 3 / 4 ≤ (1 : ℝ)
        norm_num))]
    exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, (TorusAxis.mfderiv_cylinder_incl_inr _ u).trans h⟩,
      fun ⟨u, hu, h⟩ => ⟨u, hu, (TorusAxis.mfderiv_cylinder_incl_inr _ u).symm.trans h⟩⟩

/-- At the level `1/2`, a multiple of the direction of the segment is a velocity of a curve in the
vertical segment. -/
theorem exists_ray_segment (x : FlatTorus 3) :
    ∃ (γ : ℝ → Space 3 (FlatTorus 3)) (c : ℝ), c ≠ 0 ∧ γ 0 = middle x ∧
      γ '' Ici 0 ⊆ cylinderOver {x} ∧
      HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (modelEquiv 3 (c • EuclideanSpace.single 0 1, 0))) := by
  let γ : ℝ → Space 3 (FlatTorus 3) := fun s =>
    ofProd (projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + s), x)
  have h0 : γ 0 = middle x := by
    refine OrientedCylinder.ext_toProd (m := 3) (Y := FlatTorus 3) ?_ rfl
    change ((projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + 0) : Icc (0 : ℝ) 1) : ℝ) = 1 / 2
    rw [add_zero, projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩]
  have hγ : γ '' Ici 0 ⊆ cylinderOver {x} := by
    rintro _ ⟨s, -, rfl⟩
    rfl
  have h1 : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (1 / 2 + 0) :=
    ((contMDiffOn_projIcc (n := 1) (1 / 2 + 0) ⟨by norm_num, by norm_num⟩).contMDiffAt
      (Icc_mem_nhds (by norm_num) (by norm_num))).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1)
      (fun s : ℝ => projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + s)) 0 :=
    h1.comp (0 : ℝ) (differentiableAt_id.const_add _).mdifferentiableAt
  have hs : MDifferentiableAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ 0 :=
    ((Manifold.ProdOverHalfSpace.diffeomorph 3 (Icc (0 : ℝ) 1 × FlatTorus 3) ∞).contMDiff
      |>.mdifferentiableAt (by simp)).comp (0 : ℝ) (h2.prodMk mdifferentiableAt_const)
  have hd : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ) (𝓡∂ (3 + 1)) γ 0 (1 : ℝ))) :=
    hs.hasMFDerivAt.hasMFDerivWithinAt.congr_mfderiv (ContinuousLinearMap.ext_ring
      (one_smul ℝ (mfderiv 𝓘(ℝ) (𝓡∂ (3 + 1)) γ 0 (1 : ℝ))).symm)
  have hl : MDifferentiableAt (𝓡∂ (3 + 1)) 𝓘(ℝ)
      (fun p : Space 3 (FlatTorus 3) => ((toProd p).1 : ℝ)) (γ 0) :=
    contMDiff_level.mdifferentiableAt (by simp)
  generalize mfderiv 𝓘(ℝ) (𝓡∂ (3 + 1)) γ 0 (1 : ℝ) = w at hd
  have hw0 : w ≠ 0 := by
    rintro rfl
    have hp : ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2), 1 / 2 + s =
        ((projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + s) : Icc (0 : ℝ) 1) : ℝ) := fun s hs => by
      rw [projIcc_of_mem zero_le_one ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    have h3 : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => 1 / 2 + s) (Ici 0) 0 (0 : ℝ →L[ℝ] ℝ) :=
      ((hl.hasMFDerivAt.comp_hasMFDerivWithinAt 0 hd).congr_mfderiv (ContinuousLinearMap.ext_ring
        (by
          change mfderiv (𝓡∂ (3 + 1)) 𝓘(ℝ) (fun p : Space 3 (FlatTorus 3) => ((toProd p).1 : ℝ))
            (γ 0) ((1 : ℝ) • (0 : EuclideanSpace ℝ (Fin (3 + 1)))) = (0 : ℝ)
          rw [smul_zero]
          exact map_zero _))).congr_of_eventuallyEq
        (mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
          (Ioo_mem_nhds (by norm_num) (by norm_num)) hp)) (hp 0 ⟨by norm_num, by norm_num⟩)
    have h4 : HasFDerivWithinAt (fun s : ℝ => 1 / 2 + s) (ContinuousLinearMap.id ℝ ℝ) (Ici 0) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).const_add (1 / 2)).hasFDerivWithinAt
    have h5 := (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Ici 0) 0 self_mem_Ici).eq h3
      h4.hasMFDerivWithinAt
    have h6 : (0 : ℝ) = 1 := DFunLike.congr_fun h5 (1 : ℝ)
    exact zero_ne_one h6
  have hw2 := snd_eq_zero_of_hasMFDerivWithinAt hγ hd
  obtain ⟨z, rfl⟩ := (modelEquiv 3).surjective w
  rw [ContinuousLinearEquiv.symm_apply_apply] at hw2
  refine ⟨γ, z.1 0, fun h => hw0 ?_, h0, hγ, ?_⟩
  · have hz : z = 0 := Prod.ext (by
      ext i
      rw [Subsingleton.elim i 0]
      exact h) hw2
    rw [hz]
    exact map_zero _
  · have hz : z = (z.1 0 • EuclideanSpace.single 0 1, 0) := Prod.ext (by
      ext i
      rw [Subsingleton.elim i 0]
      simp) hw2
    rwa [← hz]

end AdditionalLemmas.MarkedTorus
