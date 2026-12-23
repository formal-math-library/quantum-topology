/-
The operators of curves under a change of surface, and curves with meridian discs.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.Degree
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Union
import Canon.Other.Proofs.TQFT.BHMV.ConformalBlocks
import Canon.Other.Proofs.Skein.CurveLift

/-!
# The operators of curves that bound discs in the handlebody

A diffeomorphism of surfaces carries the operator of a link in the pulled back collar to that of
its image, and the flat lift of a curve to that of its image.  A curve of the collar that has a
meridian disc is null-homotopic in the handlebody, so of degree one modulo two.

## Main results

* `Canon.IsTQFTOperator.of_comp_diffeomorph`;
* `Canon.SimpleClosedCurve.flatLift_map_isIsotopic`;
* `Canon.IsMeridianDisc.modTwoDegree_eq_one`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [IsManifold I ∞ G]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

omit [FiniteDimensional ℝ E] in
/-- A diffeomorphism carries the flat lift of a curve to the flat lift of its image. -/
theorem SimpleClosedCurve.flatLift_map_isIsotopic [T2Space F] (γ : SimpleClosedCurve I G)
    (φ : G ≃ₘ⟮I, I⟯ F) (hi : Injective (Prod.map φ (id : openUnitInterval → openUnitInterval)))
    (hs : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
      (Prod.map φ (id : openUnitInterval → openUnitInterval)))
    (himm : ∀ x, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      (Prod.map φ (id : openUnitInterval → openUnitInterval)) x)) :
    (γ.flatLift.map hs hi himm).IsIsotopic (γ.mapDiffeomorph φ).flatLift := by
  refine FramedLink.isIsotopic_of_band_eq (Equiv.refl (Fin 1)) fun i => funext fun t => ?_
  show (γ.mapDiffeomorph φ).flatBand t =
    tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map φ id) (γ.flatBand t)
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show ((0 : E), (1 : ℝ)) = mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map φ id)
    (γ t, middleHeight) ((0 : E), (1 : ℝ))
  rw [((φ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.prodMap (p := (γ t, middleHeight))
    (hasMFDerivAt_id (I := 𝓘(ℝ)) middleHeight)).mfderiv]
  refine Prod.ext ?_ ?_
  · show (0 : E) = mfderiv I I φ (γ t) (0 : E)
    exact (mfderiv I I φ (γ t)).map_zero.symm
  · rw [mfderiv_id]
    rfl

variable {R : Type*} [CommRing R] {A : Rˣ} {genera : List ℕ}
  {o : ManifoldOrientation I G} {o' : ManifoldOrientation I F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}

/-- The operator of a link in a collar pulled back along a diffeomorphism is the operator of its
image. -/
theorem IsTQFTOperator.of_comp_diffeomorph
    (hc : IsBoundaryCollar (Skein.thickeningOrientation o')
        (standardHandlebodyOrientation genera) c)
    (φ : G ≃ₘ⟮I, I⟯ F) (he : IsOrientationPreserving o o' φ)
    {L : FramedLink (I.prod 𝓘(ℝ)) (G × openUnitInterval)}
    {T : Module.End R (bhmvStateSpace R A genera)}
    (hT : IsTQFTOperator (hc.comp_diffeomorph φ he) L T)
    (hi : Injective (Prod.map φ (id : openUnitInterval → openUnitInterval)))
    (hs : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
      (Prod.map φ (id : openUnitInterval → openUnitInterval)))
    (himm : ∀ x, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      (Prod.map φ (id : openUnitInterval → openUnitInterval)) x)) :
    IsTQFTOperator hc (L.map hs hi himm) T := by
  intro a K hL hK h
  have himg : (c ∘ Prod.map φ id) '' (univ ×ˢ Ici a) = c '' (univ ×ˢ Ici a) := by
    rw [image_comp, prodMap_image_prod, image_univ, (EquivLike.surjective φ).range_eq, image_id]
  have hmm : (L.map hs hi himm).map hc.contMDiff hc.injective hc.injective_mfderiv =
      L.map (hc.comp_diffeomorph φ he).contMDiff (hc.comp_diffeomorph φ he).injective
        (hc.comp_diffeomorph φ he).injective_mfderiv := FramedLink.map_map ..
  have h' : Disjoint (L.map (hc.comp_diffeomorph φ he).contMDiff
      (hc.comp_diffeomorph φ he).injective
      (hc.comp_diffeomorph φ he).injective_mfderiv).image K.image := hmm ▸ h
  rw [hT a K (fun q hq => ?_) (himg.symm ▸ hK) h']
  · congr 2
    exact hmm.symm
  · refine ⟨mem_univ _, ?_⟩
    rw [FramedLink.image_map] at hL
    exact (hL (mem_image_of_mem _ hq)).2

/-- A curve of a collar with a meridian disc is trivial in the homology modulo two of the
handlebody. -/
theorem IsMeridianDisc.modTwoDegree_eq_one
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} [PathConnectedSpace U]
    {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}
    {hc : IsBoundaryCollar oP oU c} {γ : SimpleClosedCurve I F} {d : openUnitDisc → U}
    (hd : IsMeridianDisc hc γ d) (x₀ : U) (r : openUnitInterval) (K : FramedLink (𝓡 3) U)
    (hK : ∀ i, K.curve i = fun t => c (γ t, r)) : Skein.modTwoDegree x₀ K = 1 := by
  obtain ⟨-, -, hemb, t₀, ht₀⟩ := hd
  set s : openUnitInterval := ⟨((t₀ : ℝ) + 1) / 2, by
    show (0 : ℝ) < _; linarith [t₀.2.1], by show _ < (1 : ℝ); linarith [t₀.2.2]⟩
  have hts : t₀ < s := by
    show (t₀ : ℝ) < ((t₀ : ℝ) + 1) / 2
    linarith [t₀.2.2]
  have hmem : ∀ t, c (γ t, s) ∈ range d := fun t =>
    (ht₀.ge ⟨(γ t, s), ⟨⟨t, rfl⟩, hts⟩, rfl⟩).1
  choose w hw using hmem
  have hwc : Continuous w := hemb.isEmbedding.continuous_iff.2 (by
    rw [show (d ∘ w) = fun t => c (γ t, s) from funext hw]
    exact hc.contMDiff.continuous.comp (γ.contMDiff_toFun.continuous.prodMk continuous_const))
  have hwp : ∀ t, w (t + 1) = w t := fun t => hemb.injective (by
    rw [hw, hw, show γ (t + 1) = γ t from γ.periodic t])
  -- shrink in the disc
  let clamp : ℝ → ℝ := fun u => max 0 (min 1 u)
  have hz : ∀ (u t : ℝ), clamp u • ((w t : openUnitDisc) : EuclideanSpace ℝ
      (Fin 2)) ∈ openUnitDisc :=
    fun u t => by
      show clamp u • _ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (max_le zero_le_one (min_le_left _ _))) (mem_ball_zero_iff.1 (w t).2)
  let Hd : C(ℝ × ℝ, U) := ⟨fun q => d ⟨_, hz q.1 q.2⟩, hemb.continuous.comp
    (Continuous.subtype_mk (by fun_prop) _)⟩
  let lev : ℝ → openUnitInterval := fun u => ⟨(1 - clamp u) * s + clamp u * r, by
    have h₁ : 0 ≤ 1 - clamp u := sub_nonneg.2 (max_le zero_le_one (min_le_left _ _))
    have h₂ : 0 ≤ clamp u := le_max_left _ _
    exact convex_Ioo (0 : ℝ) 1 s.2 r.2 h₁ h₂ (sub_add_cancel _ _)⟩
  have hlev : Continuous lev := Continuous.subtype_mk (by fun_prop) _
  let Hc : C(ℝ × ℝ, U) := ⟨fun q => c (γ q.2, lev q.1),
    hc.contMDiff.continuous.comp ((γ.contMDiff_toFun.continuous.comp continuous_snd).prodMk
      (hlev.comp continuous_fst))⟩
  have h0 : LoopRepresents (fun t => Hd (0, t)) (1 : FundamentalGroup U x₀) := by
    have hc0 : ∀ t, Hd (0, t) = Hd (0, 0) := fun t => congrArg d (Subtype.ext (by simp [clamp]))
    refine ⟨Path.refl _, PathConnectedSpace.somePath x₀ _, fun t => (hc0 t).symm, ?_⟩
    set p := PathConnectedSpace.somePath x₀ (Hd (0, 0))
    show (1 : FundamentalGroup U x₀) = _
    rw [FundamentalGroup.one_def]
    refine congrArg FundamentalGroup.fromPath ?_
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
  have h1 := LoopRepresents.of_homotopy (H := Hd)
    (fun u t => congrArg d (Subtype.ext (by simp [hwp t]))) h0
  have h1' : LoopRepresents (fun t => Hc (0, t)) (1 : FundamentalGroup U x₀) := by
    convert h1 using 1
    funext t
    show c (γ t, _) = d _
    rw [show (⟨_, hz 1 t⟩ : openUnitDisc) = w t from Subtype.ext (by simp [clamp]), hw]
    exact congrArg c (Prod.ext rfl (Subtype.ext (by simp [lev, clamp])))
  have h2 := LoopRepresents.of_homotopy (H := Hc)
    (fun u t => congrArg c (Prod.ext (γ.periodic t) rfl)) h1'
  have hfin : LoopRepresents (fun t => c (γ t, r)) (1 : FundamentalGroup U x₀) := by
    convert h2 using 1
    funext t
    exact congrArg c (Prod.ext rfl (Subtype.ext (by simp [lev, clamp])))
  rw [Skein.modTwoDegree_eq_prod K (fun _ => 1) fun i => hK i ▸ hfin]
  exact Finset.prod_eq_one fun i _ => map_one _

end Canon

end
