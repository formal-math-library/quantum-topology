/-
Orientations of neat pieces of surfaces and of their edges.
-/
import Canon.Lemmas.Checks.NeatPiece.Faces
import Canon.Lemmas.Checks.OpenClosed.CollarOrientation
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation

/-!
# Orientations of neat pieces

A neat piece of an oriented surface is oriented, and a collar of its edge orients the edge.  Collars
on the two sides of a curve compare in opposite ways with the orientation of the surface.

## Main results

* `Checks.exists_orientation_of_collar`: a collar orients the edge.
* `Checks.preservesAt_neg_of_opposite`: the two sides of a curve.
-/

open Set Filter Topology Function Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace Checks

section Minimum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- At a local minimum the derivative is nonnegative on vectors which point into the manifold. -/
theorem mfderiv_nonneg_of_isLocalMin {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hmin : ∀ᶠ y in 𝓝 x, f x ≤ f y) {v : E} (hv : extChartAt I x x + v ∈ range I) :
    @LE.le ℝ _ 0 (mfderiv I 𝓘(ℝ, ℝ) f x v) := by
  have h1 : IsLocalMinOn (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) := by
    have h2 := (continuousAt_extChartAt_symm (I := I) x).continuousWithinAt (s := range I)
    have h3 : ∀ᶠ z in 𝓝[range I] extChartAt I x x, f x ≤ f ((extChartAt I x).symm z) :=
      h2.eventually (by rwa [extChartAt_to_inv])
    filter_upwards [h3] with z hz
    rwa [comp_apply, extChartAt_to_inv]
  exact h1.hasFDerivWithinAt_nonneg hf.hasMFDerivAt.2
    (mem_posTangentConeAt_of_segment_subset (I.convex_range.segment_subset (mem_range_self _) hv))

end Minimum

/-- The first vector of a half-open cylinder points into it. -/
theorem extChartAt_add_single_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {P : Type*} [TopologicalSpace P]
    [ChartedSpace G P] (p : EuclideanHalfSpace 1 × P) :
    extChartAt ((𝓡∂ 1).prod J) p p +
      ((EuclideanSpace.single 0 1, 0) : EuclideanSpace ℝ (Fin 1) × F) ∈ range ((𝓡∂ 1).prod J) := by
  rw [extChartAt_prod, ModelWithCorners.range_prod]
  refine ⟨?_, ?_⟩
  · change extChartAt (𝓡∂ 1) p.1 p.1 + EuclideanSpace.single 0 1 ∈ range (𝓡∂ 1)
    rw [range_modelWithCornersEuclideanHalfSpace]
    have h := (chartAt (EuclideanHalfSpace 1) p.1 p.1).2
    change 0 ≤ (chartAt (EuclideanHalfSpace 1) p.1 p.1).1 0 + _
    simpa using add_nonneg h zero_le_one
  · simp

section Opposite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {P : Type*} [TopologicalSpace P]
  [ChartedSpace G P] [IsManifold J 1 P]

/-- **The two sides of a hypersurface.**  Two maps of a half-open cylinder which agree on its bottom
and lead to opposite sides compare in opposite ways with orientations. -/
theorem preservesAt_neg_of_opposite {oP : Manifold.Orientation J P} {o : Manifold.Orientation I W}
    {c c' : EuclideanHalfSpace 1 × P → W} {x : P}
    (hcc' : ∀ z, c' (halfLineMk 0, z) = c (halfLineMk 0, z))
    (hc : MDifferentiableAt ((𝓡∂ 1).prod J) I c (halfLineMk 0, x))
    (hc' : MDifferentiableAt ((𝓡∂ 1).prod J) I c' (halfLineMk 0, x))
    (hb : Bijective (mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x)))
    (hb' : Bijective (mfderiv ((𝓡∂ 1).prod J) I c' (halfLineMk 0, x))) (ℓ : E →L[ℝ] ℝ)
    (hℓ0 : ∀ w : F, ℓ (mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x)
      ((0, w) : EuclideanSpace ℝ (Fin 1) × F)) = 0)
    (hℓ1 : 0 < ℓ (mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x)
      ((EuclideanSpace.single 0 1, 0) : EuclideanSpace ℝ (Fin 1) × F)))
    (hℓ2 : ℓ (mfderiv ((𝓡∂ 1).prod J) I c' (halfLineMk 0, x)
      ((EuclideanSpace.single 0 1, 0) : EuclideanSpace ℝ (Fin 1) × F)) < 0)
    (h : (BordismB.halfLine.prod oP).PreservesAt o c (halfLineMk 0, x)) :
    (BordismB.halfLine.prod oP).PreservesAt (-o) c' (halfLineMk 0, x) := by
  let D : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] E := mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x)
  let D' : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] E := mfderiv ((𝓡∂ 1).prod J) I c' (halfLineMk 0, x)
  have hDD' : ∀ w : F, D' (0, w) = D (0, w) := fun w =>
    (mfderiv_bottom hc' w).trans ((congrArg (fun f : P → W => mfderiv J I f x w)
      (funext hcc')).trans (mfderiv_bottom hc w).symm)
  have hdim : finrank ℝ F + 1 = finrank ℝ E := by
    rw [← (LinearEquiv.ofBijective D.toLinearMap hb).finrank_eq, finrank_prod,
      finrank_euclideanSpace_fin, add_comm]
  let b := finBasis ℝ F
  have hv : ℓ (-D (EuclideanSpace.single 0 1, 0)) < 0 := by
    rw [map_neg]
    exact neg_neg_of_pos hℓ1
  obtain ⟨C, hC0, hC⟩ := exists_basis_cons hdim (L := D.toLinearMap ∘ₗ LinearMap.inr ℝ _ F)
    (hb.1.comp fun _ _ e => congrArg Prod.snd e) b (ℓ := ℓ.toLinearMap) hℓ0 (ne_of_lt hv)
  let C' := C.unitsSMul (Function.update 1 (Fin.cast hdim 0) (-1))
  have hC'0 : C' (Fin.cast hdim 0) = D (EuclideanSpace.single 0 1, 0) := by
    rw [Basis.unitsSMul_apply, Function.update_self, hC0, Units.smul_def]
    simp
  have hC' : ∀ i : Fin (finrank ℝ F), C' (Fin.cast hdim i.succ) = D' (0, b i) := fun i => by
    have hi : Fin.cast hdim i.succ ≠ Fin.cast hdim 0 := fun e =>
      Fin.succ_ne_zero i (Fin.cast_injective hdim e)
    rw [Basis.unitsSMul_apply, Function.update_of_ne hi, Pi.one_apply, one_smul, hC, hDD']
    rfl
  let O : W → _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun
  have h1 := preservesAt_neg_iff_of_covector (oP := oP) (o := o) hb ℓ hℓ0 hℓ1 hdim b C
    (by rw [hC0]; exact hv) hC
  have h2 := preservesAt_neg_iff_of_covector (oP := oP) (o := o) hb' (-ℓ)
    (fun w => neg_eq_zero.2 ((congrArg ℓ (hDD' w)).trans (hℓ0 w))) (neg_pos.2 hℓ2) hdim b C'
    (by rw [hC'0]; exact neg_neg_of_pos hℓ1) hC'
  rw [h2]
  have h3 : ¬(b.orientation = oP.toFun x ↔ C.orientation = O (c (halfLineMk 0, x))) := fun h' =>
    h.not_neg (h1.2 h')
  have h4 : C'.orientation = -C.orientation := C.orientation_neg_single _
  change _ ↔ C'.orientation = O (c' (halfLineMk 0, x))
  rw [hcc' x, h4]
  rcases C.orientation_eq_or_eq_neg (O (c (halfLineMk 0, x))) with h5 | h5
  · exact iff_of_false (fun h6 => h3 (iff_of_true h6 h5.symm)) fun h6 =>
      Module.Ray.ne_neg_self _ (h5.symm.trans h6.symm)
  · exact iff_of_true (by_contra fun h6 => h3 (iff_of_false h6 fun h7 =>
      Module.Ray.ne_neg_self _ (h7.trans h5))) h5.symm

omit [IsManifold I 1 W] [FiniteDimensional ℝ F] [IsManifold J 1 P] in
/-- A map of a half-open cylinder to the nonnegative side of a function, which vanishes on the image
of the bottom: the differential of the function. -/
theorem mfderiv_bottom_eq_zero_and_pos {c : EuclideanHalfSpace 1 × P → W} {x : P} {f : W → ℝ}
    (hc : MDifferentiableAt ((𝓡∂ 1).prod J) I c (halfLineMk 0, x))
    (hb : Surjective (mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x)))
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (c (halfLineMk 0, x))) {ℓ : E →L[ℝ] ℝ}
    (hℓ : ℓ = mfderiv I 𝓘(ℝ, ℝ) f (c (halfLineMk 0, x))) (hℓ' : ℓ ≠ 0)
    (h0 : ∀ᶠ z in 𝓝 x, f (c (halfLineMk 0, z)) = 0)
    (hpos : ∀ᶠ p in 𝓝 (halfLineMk 0, x), 0 ≤ f (c p)) :
    (∀ w : F, ℓ (mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x)
      ((0, w) : EuclideanSpace ℝ (Fin 1) × F)) = 0) ∧
    0 < ℓ (mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x)
      ((EuclideanSpace.single 0 1, 0) : EuclideanSpace ℝ (Fin 1) × F)) := by
  subst hℓ
  let ℓ : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f (c (halfLineMk 0, x))
  let D : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] E := mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x)
  have h1 : ∀ v, mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) (f ∘ c) (halfLineMk 0, x) v = ℓ (D v) := fun v =>
    DFunLike.congr_fun (mfderiv_comp (halfLineMk 0, x) hf hc) v
  have h2 : ∀ w : F, ℓ (D (0, w)) = 0 := fun w => by
    refine (h1 _).symm.trans ((mfderiv_bottom (hf.comp _ hc) w).trans ?_)
    have h3 : (fun z => (f ∘ c) (halfLineMk 0, z)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := h0
    exact (DFunLike.congr_fun h3.mfderiv_eq w).trans (DFunLike.congr_fun mfderiv_const w)
  refine ⟨h2, lt_of_le_of_ne ((mfderiv_nonneg_of_isLocalMin (hf.comp _ hc) ?_
    (extChartAt_add_single_mem _)).trans_eq (h1 _)) fun h => hℓ' ?_⟩
  · filter_upwards [hpos] with p hp
    exact h0.self_of_nhds.le.trans hp
  · ext v
    obtain ⟨⟨t, w⟩, rfl⟩ := hb v
    have h3 : ((t, w) : EuclideanSpace ℝ (Fin 1) × F) =
        t 0 • (EuclideanSpace.single 0 1, 0) + (0, w) := by
      refine Prod.ext ?_ (by simp)
      ext k
      fin_cases k
      simp
    have h4 : ℓ (D (EuclideanSpace.single 0 1, 0)) = 0 := h.symm
    change ℓ (D (t, w)) = 0
    rw [h3, map_add, map_smul, map_add, map_smul, h4, h2, smul_zero, add_zero]

/-- **The two sides of a curve** on which a function vanishes: two maps of a half-open cylinder
which agree on its bottom and lead to the two sides compare in opposite ways with orientations. -/
theorem preservesAt_neg_of_sides {oP : Manifold.Orientation J P} {o : Manifold.Orientation I W}
    {c c' : EuclideanHalfSpace 1 × P → W} {x : P} {f : W → ℝ}
    (hcc' : ∀ z, c' (halfLineMk 0, z) = c (halfLineMk 0, z))
    (hc : MDifferentiableAt ((𝓡∂ 1).prod J) I c (halfLineMk 0, x))
    (hc' : MDifferentiableAt ((𝓡∂ 1).prod J) I c' (halfLineMk 0, x))
    (hb : Bijective (mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, x)))
    (hb' : Bijective (mfderiv ((𝓡∂ 1).prod J) I c' (halfLineMk 0, x)))
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (c (halfLineMk 0, x)))
    (hf' : mfderiv I 𝓘(ℝ, ℝ) f (c (halfLineMk 0, x)) ≠ 0)
    (h0 : ∀ᶠ z in 𝓝 x, f (c (halfLineMk 0, z)) = 0)
    (hpos : ∀ᶠ p in 𝓝 (halfLineMk 0, x), 0 ≤ f (c p))
    (hneg : ∀ᶠ p in 𝓝 (halfLineMk 0, x), f (c' p) ≤ 0)
    (h : (BordismB.halfLine.prod oP).PreservesAt o c (halfLineMk 0, x)) :
    (BordismB.halfLine.prod oP).PreservesAt (-o) c' (halfLineMk 0, x) := by
  let ℓ : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f (c (halfLineMk 0, x))
  have h1 := mfderiv_bottom_eq_zero_and_pos hc hb.2 hf (ℓ := ℓ) rfl hf' h0 hpos
  have hf2 : MDifferentiableAt I 𝓘(ℝ, ℝ) (-f) (c' (halfLineMk 0, x)) := by
    rw [hcc' x]
    exact hf.neg
  have hℓ2 : -ℓ = mfderiv I 𝓘(ℝ, ℝ) (-f) (c' (halfLineMk 0, x)) := by
    rw [hcc' x]
    exact hf.hasMFDerivAt.neg.mfderiv.symm
  have h2 := mfderiv_bottom_eq_zero_and_pos hc' hb'.2 hf2 hℓ2 (neg_ne_zero.2 hf')
    (h0.mono fun z hz => by rw [hcc' z, Pi.neg_apply, hz, neg_zero])
    (hneg.mono fun p hp => neg_nonneg.2 hp)
  exact preservesAt_neg_of_opposite hcc' hc hc' hb hb' ℓ h1.1 h1.2 (neg_pos.1 h2.2) h

end Opposite

section Collar

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {P : Type*} [TopologicalSpace P]
  [ChartedSpace G P] [IsManifold J 1 P]

/-- **The orientation of a collar is that of its bottom**: a local diffeomorphism of a half-open
cylinder into an oriented manifold orients the bottom. -/
theorem exists_orientation_of_collar (o : Manifold.Orientation I W)
    {c : EuclideanHalfSpace 1 × P → W} (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) :
    ∃ R : Manifold.Orientation J P, (BordismB.halfLine.prod R).Preserves o c := by
  have hc1 : ContMDiff ((𝓡∂ 1).prod J) I 1 c := hc.contMDiff.of_le (by simp)
  have hb : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod J) I c p) := fun p =>
    (hc.mfderivToContinuousLinearEquiv (by simp) p).bijective
  obtain ⟨R, hR⟩ := Orientation.exists_eq_prod_right BordismB.halfLine (halfLineMk 0)
    (o.comap c hc1 hb)
  refine ⟨R, fun ⟨t, x⟩ => ?_⟩
  refine (?_ : (BordismB.halfLine.prod R).PreservesAt o c (halfLineMk 0, x))
    |>.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (isPreconnected_range (f := fun q : EuclideanHalfSpace 1 => (q, x))
        (Continuous.prodMk_left x)) (fun p _ => hc p) ⟨halfLineMk 0, rfl⟩ ⟨t, rfl⟩
  obtain ⟨A, hA, hAo⟩ := Orientation.preserves_comap o c hc1 hb (halfLineMk 0, x)
  exact ⟨A, hA, hR x ▸ hAo⟩

end Collar

namespace NeatPiece

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  [IsManifold (𝓡∂ 2) ∞ N] (K : NeatPiece N) (o : Manifold.Orientation (𝓡∂ 2) N)

/-- The orientation of a neat piece of an oriented surface. -/
def orientation : Manifold.Orientation (𝓠 2) K.Surface :=
  o.comap K.val (contMDiff_val.of_le (by simp)) bijective_mfderiv_val

theorem preserves_val : (K.orientation o).Preserves o K.val := Orientation.preserves_comap _ _ _ _

end NeatPiece

end Checks
