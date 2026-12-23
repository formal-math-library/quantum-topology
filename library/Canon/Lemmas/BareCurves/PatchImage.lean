/-
Curves from the image of a surface.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.PatchCoordinates
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps

/-!
# Curves from their images

A compact subspace of an almost complex manifold with immersed holomorphic patches is a clean curve.
The patches of a surface are patches of the spaces in which it is open.

## Main results

* `BareCurves.exists_isClean_of_isPatch`: the curve.
* `BareCurves.IsCurveOn.exists_isPatch_comp`: patches of a space that is locally a surface.
* `BareCurves.IsCurveOn.contMDiffAt_and_preservesAt`: the surface is holomorphic in the curve.
* `BareCurves.preservesAt_of_hasComplexPlaneAt`: maps to a curve preserve the orientation.
-/

open EuclideanHalfSpace Filter Manifold Metric Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The half plane near a point has unique derivatives. -/
theorem uniqueDiffOn_halfBall (a : ℂ) (ε : ℝ) : UniqueDiffOn ℝ (halfBall a ε) := by
  have h1 : halfBall a ε = {ζ | 0 ≤ ζ.im} ∩ ball a ε :=
    Set.ext fun ζ => and_congr_right fun _ => mem_ball_iff_norm.symm
  rw [h1]
  refine (uniqueDiffOn_convex (convex_halfSpace_im_ge 0) ⟨Complex.I, ?_⟩).inter isOpen_ball
  exact mem_interior.2 ⟨{ζ | 0 < ζ.im}, fun ζ (hζ : 0 < ζ.im) => hζ.le,
    isOpen_lt continuous_const Complex.continuous_im, by simp⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

section Orientation

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {S' : Type} [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [BorderedRiemannSurface S']

/-- A map to a holomorphic curve preserves the orientation where it gives a surface with a complex
tangent plane. -/
theorem preservesAt_of_hasComplexPlaneAt {J : EndoField E X} {w : S → X} {v : S' → X} {f : S → S'}
    {x : S} (hv : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) v (f x))
    (hvJ : ∀ η, curveDeriv (E := E) v (f x) (turn η) =
      structureAt J (v (f x)) (curveDeriv v (f x) η))
    (hf : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f x) (h : v ∘ f =ᶠ[𝓝 x] w)
    (hw : HasComplexPlaneAt J w x) :
    (BorderedRiemannSurface.orientation S).PreservesAt (BorderedRiemannSurface.orientation S') f
      x := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) f x
  have h0 : v (f x) = w x := h.self_of_nhds
  have h1 (η : EuclideanSpace ℝ (Fin 2)) :
      curveDeriv (E := E) w x η = curveDeriv v (f x) (D η) := by
    have h2 := (hv.hasMFDerivAt.comp x hf.hasMFDerivAt).congr_of_eventuallyEq h.symm
    exact DFunLike.congr_fun h2.mfderiv η
  have h2 : Function.Injective (curveDeriv (E := E) v (f x) ∘ D) := fun η η' h3 =>
    hw.1 ((h1 η).trans (h3.trans (h1 η').symm))
  have h3 : Function.Surjective D := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1
    h2.of_comp
  have h4 : Function.Injective (curveDeriv (E := E) v (f x)) := h2.of_comp_right h3
  have hdet : 0 < LinearMap.det D.toLinearMap := by
    obtain ⟨η, h5, h6⟩ := hw.2 (EuclideanSpace.single 1 1) (by simp)
    have h7 : D η = turn (D (EuclideanSpace.single 1 1)) := h4 <| by
      rw [hvJ, ← h1, ← h1, h0, h5]
    have h8 : 0 < η 0 := by simpa using h6
    have h9 : η = η 0 • EuclideanSpace.single 0 1 + η 1 • EuclideanSpace.single 1 1 := by
      ext k
      fin_cases k <;> simp
    rw [h9, map_add, map_smul, map_smul] at h7
    set p := D (EuclideanSpace.single 1 1) with hp
    set q := D (EuclideanSpace.single 0 1)
    have h10 : η 0 * q 0 + η 1 * p 0 = p 1 := by
      simpa [turn] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h7
    have h11 : η 0 * q 1 + η 1 * p 1 = -p 0 := by
      simpa [turn] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h7
    have h12 : LinearMap.det D.toLinearMap = q 0 * p 1 - p 0 * q 1 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, p, q]
    have h13 : p ≠ 0 := fun h => by
      have h14 := h2.of_comp ((hp.symm.trans h).trans (map_zero D).symm)
      simp at h14
    have h14 : 0 < p 0 ^ 2 + p 1 ^ 2 := by
      by_contra! h14
      refine h13 (PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;> simp <;>
        nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    rw [h12]
    refine (mul_pos_iff_of_pos_left h8).1 (h14.trans_eq ?_)
    linear_combination p 0 * h11 - p 1 * h10
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofInjectiveEndo D.toLinearMap h2.of_comp
  exact ⟨A, fun _ => rfl, (Manifold.Orientation.reindex_finCongr_self A.finrank_eq _).trans
    ((Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)).2 hdet)⟩

end Orientation

/-- A part of a patch is a patch. -/
theorem IsPatch.mono {J : EndoField E X} {Z : Type} [TopologicalSpace Z] {f : Z → X} {B : Set Z}
    {a : ℂ} {ε ε' : ℝ} {κ : ℂ → Z} (h : IsPatch J f B a ε κ) (h0 : 0 < ε') (hε : ε' ≤ ε) :
    IsPatch J f B a ε' κ := by
  have hs : halfBall a ε' ⊆ halfBall a ε := fun ζ hζ => ⟨hζ.1, hζ.2.trans_le hε⟩
  refine ⟨h0, h.im_nonneg, h.isOpenEmbedding.comp (.inclusion hs ?_),
    fun ζ hζ => h.mem_iff ζ (hs hζ), h.contMDiffOn.mono hs, fun ζ hζ => h.injective ζ (hs hζ),
    fun ζ hζ => h.mfderiv_eq ζ (hs hζ)⟩
  have h1 : (Subtype.val ⁻¹' halfBall a ε' : Set (halfBall a ε)) = Subtype.val ⁻¹' ball a ε' :=
    Set.ext fun ζ => ⟨fun h => mem_ball_iff_norm.2 h.2, fun h => ⟨ζ.2.1, mem_ball_iff_norm.1 h⟩⟩
  exact h1 ▸ isOpen_ball.preimage continuous_subtype_val

section Image

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A map of a surface is smooth where it is smooth in a smooth patch. -/
theorem IsPatch.contMDiffAt [IsManifold (𝓡∂ 2) ∞ S] {J : EndoField E X} {w : S → X} {a : ℂ} {ε : ℝ}
    {κ : ℂ → S} (h : IsPatch J w ((𝓡∂ 2).boundary S) a ε κ)
    (hκ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ κ (halfBall a ε))
    (hi : Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) κ (halfBall a ε) a)) {S' : Type}
    [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S'] {f : S → S'}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun ζ => f (κ ζ)) (halfBall a ε)) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ f (κ a) := by
  have ha : a ∈ halfBall a ε := ⟨h.im_nonneg, by simpa using h.pos⟩
  obtain ⟨q, h1, h2⟩ := exists_contMDiffAt_leftInverse (uniqueDiffOn_halfBall a ε)
    h.isOpenEmbedding hκ ha hi
  have h3 : κ '' halfBall a ε ∈ 𝓝 (κ a) := by
    have h4 := h.isOpenEmbedding.isOpen_range.mem_nhds ⟨⟨a, ha⟩, rfl⟩
    rwa [image_eq_range]
  have h4 : ContMDiffWithinAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun y => f (κ (q y))) (κ '' halfBall a ε) (κ a) := by
    refine ContMDiffWithinAt.comp (κ a) (t := halfBall a ε) (by rw [h2 a ha]; exact hf a ha)
      h1.contMDiffWithinAt ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    rwa [h2 ζ hζ]
  refine (h4.congr ?_ (by rw [h2 a ha])).contMDiffAt h3
  rintro _ ⟨ζ, hζ, rfl⟩
  rw [h2 ζ hζ]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [BorderedRiemannSurface S]

/-- **Patches of a space that is locally a surface**: where `g` is an open embedding of the surface,
patches of the surface are patches of the space. -/
theorem IsCurveOn.exists_isPatch_comp {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    {L : Set X} {w : S → X} {O N : Set S} (hO : IsOpen O) (hw : IsCurveOn J L w O) {Z : Type}
    [TopologicalSpace Z] {f : Z → X} {g : S → Z} (hN : IsOpen N) (hNO : N ⊆ O)
    (hg : IsOpenEmbedding fun x : N => g x) (hfg : ∀ x ∈ N, f (g x) = w x)
    (hwi : ∀ x ∈ N, w x ∈ L → x ∈ (𝓡∂ 2).boundary S) {x : S} (hx : x ∈ N) :
    ∃ a ε κ, IsPatch J w ((𝓡∂ 2).boundary S) a ε κ ∧ κ a = x ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ κ (halfBall a ε) ∧
      Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) κ (halfBall a ε) a) ∧
      IsPatch J f {z | f z ∈ L} a ε (fun ζ => g (κ ζ)) ∧ Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => f (g (κ ζ))) (halfBall a ε) a) := by
  obtain ⟨a, δ, κ, h1, rfl, -, h3, h4⟩ := hw.exists_isPatch_of_mem hJ hO (hNO hx)
  have ha : a ∈ halfBall a δ := ⟨h1.im_nonneg, by simpa using h1.pos⟩
  obtain ⟨ε₀, hε₀, h5⟩ := Metric.mem_nhdsWithin_iff.1
    ((h3 a ha).continuousWithinAt.preimage_mem_nhdsWithin (hN.mem_nhds hx))
  set ε := min ε₀ δ
  have hε : 0 < ε := lt_min hε₀ h1.pos
  have hs : halfBall a ε ⊆ halfBall a δ := fun ζ hζ => ⟨hζ.1, hζ.2.trans_le (min_le_right _ _)⟩
  have hsN : ∀ ζ ∈ halfBall a ε, κ ζ ∈ N := fun ζ hζ =>
    h5 ⟨mem_ball_iff_norm.2 (hζ.2.trans_le (min_le_left _ _)), hs hζ⟩
  have h6 := h1.mono hε (min_le_right _ _)
  have hfκ : ∀ ζ ∈ halfBall a ε, f (g (κ ζ)) = w (κ ζ) := fun ζ hζ => hfg _ (hsN ζ hζ)
  have heq {ζ : ℂ} (hζ : ζ ∈ halfBall a ε) (h0 : 0 < ζ.im) :
      (fun ζ => f (g (κ ζ))) =ᶠ[𝓝 ζ] fun ζ => w (κ ζ) :=
    eventually_of_mem (halfBall_mem_nhds hζ h0) hfκ
  have ha' : a ∈ halfBall a ε := ⟨h1.im_nonneg, by simpa using hε⟩
  have h7 : Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) κ (halfBall a ε) a) := by
    have h8 : halfBall a ε = halfBall a δ ∩ ball a ε := Set.ext fun ζ =>
      ⟨fun h => ⟨hs h, mem_ball_iff_norm.2 h.2⟩, fun h => ⟨h.1.1, mem_ball_iff_norm.1 h.2⟩⟩
    rw [h8, mfderivWithin_inter (ball_mem_nhds a hε)]
    exact h4
  have h8 : IsOpenEmbedding fun ζ : halfBall a ε => (⟨κ ζ, hsN ζ ζ.2⟩ : N) :=
    hN.isOpenEmbedding_subtypeVal.of_comp _ h6.isOpenEmbedding
  refine ⟨a, ε, κ, h6, rfl, h3.mono hs, h7, ⟨hε, h6.im_nonneg, hg.comp h8, fun ζ hζ => ?_,
    h6.contMDiffOn.congr hfκ, fun ζ hζ h0 => ?_, fun ζ hζ h0 => ?_⟩, ?_⟩
  · show f (g (κ ζ)) ∈ L ↔ _
    rw [hfκ ζ hζ, ← h6.mem_iff ζ hζ]
    exact ⟨hwi _ (hsN ζ hζ), hw.mem _ (hNO (hsN ζ hζ))⟩
  · rw [(heq hζ h0).mfderiv_eq]
    exact h6.injective ζ hζ h0
  · rw [(heq hζ h0).mfderiv_eq]
    exact (h6.mfderiv_eq ζ hζ h0).trans
      (congrArg (fun x => structureAt J x _) (hfκ ζ hζ).symm)
  · have h8 := mfderiv_comp_mfderivWithin a
      ((hw.contMDiffOn.contMDiffAt (hO.mem_nhds (hNO hx))).mdifferentiableAt (by simp))
      ((h3.mono hs a ha').mdifferentiableWithinAt (by simp))
      (uniqueDiffOn_halfBall a ε a ha').uniqueMDiffWithinAt
    rw [mfderivWithin_congr hfκ (hfκ a ha')]
    exact (congrArg (fun L : ℂ →L[ℝ] E => Function.Injective L) h8).mpr
      ((hw.hasComplexPlaneAt _ (hNO hx)).1.comp h7)

/-- Where `g` is an open embedding of the surface in a holomorphic curve, it is holomorphic for the
complex structure of its image. -/
theorem IsCurveOn.contMDiffAt_and_preservesAt {J : EndoField E X}
    (hJ : IsAlmostComplexStructure J) {L : Set X} {w : S → X} {O N : Set S} (hO : IsOpen O)
    (hw : IsCurveOn J L w O) {Z : Type} [TopologicalSpace Z] {f : Z → X} {g : S → Z} (hN : IsOpen N)
    (hNO : N ⊆ O) (hg : IsOpenEmbedding fun x : N => g x) (hfg : ∀ x ∈ N, f (g x) = w x)
    (hwi : ∀ x ∈ N, w x ∈ L → x ∈ (𝓡∂ 2).boundary S) {v : BareMap L}
    (hv : v.IsHolomorphic fun _ => J) {e : Z → v.carrier} (he : ∀ z, v.toFun (e z) = f z)
    (he' : ∀ a ε κ, IsPatch J f {z | f z ∈ L} a ε κ →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun ζ => e (κ ζ)) (halfBall a ε)) {x : S} (hx : x ∈ N) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun x => e (g x)) x ∧
      (BorderedRiemannSurface.orientation S).PreservesAt
        (BorderedRiemannSurface.orientation v.carrier) (fun x => e (g x)) x := by
  obtain ⟨a, ε, κ, h1, rfl, h2, h3, h4, -⟩ := hw.exists_isPatch_comp hJ hO hN hNO hg hfg hwi hx
  have h5 := h1.contMDiffAt h2 h3 (f := fun x => e (g x)) (he' a ε _ h4)
  exact ⟨h5, preservesAt_of_hasComplexPlaneAt ((hv.1 _).mdifferentiableAt (by simp))
    (hv.curveDeriv_turn (hJ.comp_self _)) (h5.mdifferentiableAt (by simp))
    (eventually_of_mem (hN.mem_nhds hx) fun y hy => (he _).trans (hfg y hy))
    (hw.hasComplexPlaneAt _ (hNO hx))⟩

end Image

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **A compact subspace with immersed holomorphic patches is a clean curve.** -/
theorem exists_isClean_of_isPatch [T2Space X] {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    {L : Set X} {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] {f : Z → X}
    (hf : Function.Injective f) (h : ∀ z, ∃ a ε κ, IsPatch J f {z | f z ∈ L} a ε κ ∧ κ a = z ∧
      Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => f (κ ζ)) (halfBall a ε) a)) :
    ∃ (v : BareMap L) (e : Z ≃ₜ v.carrier), v.IsHolomorphic (fun _ => J) ∧ IsClean E v ∧
      (∀ z, v.toFun (e z) = f z) ∧ ∀ a ε κ, IsPatch J f {z | f z ∈ L} a ε κ →
        ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun ζ => e (κ ζ)) (halfBall a ε) := by
  obtain ⟨v, e, h1, h2, h3, h4⟩ := exists_bareMap_of_isPatch hJ (L := L) (f := f)
    (B := {z | f z ∈ L}) (fun z hz => hz) fun z => let ⟨a, ε, κ, h, hz, _⟩ := h z; ⟨a, ε, κ, h, hz⟩
  have hv (z : Z) : v.toFun (e z) = f z := congrFun h1 z
  refine ⟨v, e, h2, ⟨h2.1, ?_, fun p => ?_, fun p hp hpL => ?_⟩, hv, fun a ε κ h => (h4 a ε κ h).1⟩
  · intro p q hpq
    obtain ⟨z, rfl⟩ := e.surjective p
    obtain ⟨z', rfl⟩ := e.surjective q
    rw [hv, hv] at hpq
    rw [hf hpq]
  · obtain ⟨z, rfl⟩ := e.surjective p
    obtain ⟨a, ε, κ, h5, rfl, h6⟩ := h z
    have ha : a ∈ halfBall a ε := ⟨h5.im_nonneg, by simpa using h5.pos⟩
    let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (fun ζ => e (κ ζ)) (halfBall a ε) a
    rw [show (fun ζ => f (κ ζ)) = v.toFun ∘ fun ζ => e (κ ζ) from funext fun ζ => (hv _).symm,
      mfderiv_comp_mfderivWithin a ((h2.1 (e (κ a))).mdifferentiableAt (by simp))
        (((h4 a ε κ h5).1 a ha).mdifferentiableWithinAt (by simp))
        (uniqueDiffOn_halfBall a ε a ha).uniqueMDiffWithinAt] at h6
    have h7 : Function.Injective (curveDeriv (E := E) v.toFun (e (κ a)) ∘ D) := h6
    have h8 : Function.Surjective D :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) (by simp)).1
        h7.of_comp
    exact h7.of_comp_right h8
  · obtain ⟨z, rfl⟩ := e.surjective p
    rw [hv] at hpL
    have h5 := (h3 z).2 hpL
    rw [← (𝓡∂ 2).compl_interior] at h5
    exact h5 hp

end BareCurves
