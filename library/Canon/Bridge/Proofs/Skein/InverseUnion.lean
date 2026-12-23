/-
Trivial unions come from extensions by trivial circles.
-/
import Canon.Bridge.Proofs.Skein.BandLink
import Canon.Bridge.Proofs.Skein.TrivialUnion
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# Trivial unions in the other part of the library

A trivial union of annuli is the thickening of a link extended by a trivial circle: the oriented
ball becomes a positive embedding of space by squashing space into the cube, and the flat annulus
is shrunk while it is tilted up to the vertical band over the circle of radius one half.

## Main results

* `Skein.OtherBridge.isPositiveEmbedding_comp_boxMap`: oriented balls give positive embeddings.
* `Skein.OtherBridge.exists_isTrivialCircleExtension`: the inverse circle relation.
-/

noncomputable section

open Set Function Real Filter
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- An oriented ball preserves orientation in the sense of the other part of the library. -/
theorem isOrientationPreserving_of_isOrientedBall (hφ : IsOrientedBall o φ) :
    Canon.IsOrientationPreserving (Canon.standardOrientation 3) o.toOther φ := by
  rw [← Manifold.Orientation.toOther_euclidean]
  exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hφ.2.1

/-- An oriented ball shrunk by a factor at most one is an oriented ball. -/
theorem isOrientedBall_comp_smul_of_le (hφ : IsOrientedBall o φ) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) : IsOrientedBall o fun x => φ (c • x) := by
  have hs : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => c • x := contDiff_id.const_smul c
  have hso := isOrientationPreserving_smul hc
  refine ⟨hφ.1.comp hs.contMDiff, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_,
    fun x hx y hy h => smul_right_injective _ hc.ne' (hφ.2.2 ?_ ?_ h)⟩
  · rw [Manifold.Orientation.toOther_euclidean]
    exact (isOrientationPreserving_of_isOrientedBall hφ).comp hso
      (hφ.1.mdifferentiable (by simp))
      (hs.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  · intro k
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
    nlinarith [hx k, abs_nonneg (x k)]
  · intro k
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
    nlinarith [hy k, abs_nonneg (y k)]

/-- Squashing space into the cube makes an oriented ball a positive embedding. -/
theorem isPositiveEmbedding_comp_boxMap (hφ : IsOrientedBall o φ) :
    Canon.Skein.IsPositiveEmbedding o.toOther (φ ∘ Canon.Skein.boxMap 1 1) := by
  have hmem : ∀ p, Canon.Skein.boxMap 1 1 p ∈ standardBall := fun p => by
    obtain ⟨a, b, c⟩ := Canon.Skein.abs_boxMap_lt one_ne_zero one_ne_zero p
    norm_num at a b c
    intro k
    fin_cases k
    exacts [a.le, b.le, c.le]
  have hbox : ContMDiff (𝓡 3) (𝓡 3) ∞ (Canon.Skein.boxMap 1 1) :=
    (Canon.Skein.contDiff_boxMap 1 1).contMDiff
  refine Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving (hφ.1.comp hbox)
    (fun p q h => Canon.Skein.injective_boxMap one_ne_zero one_ne_zero
      (hφ.2.2 (hmem p) (hmem q) h))
    ((isOrientationPreserving_of_isOrientedBall hφ).comp (fun p => ?_)
      (hφ.1.mdifferentiable (by simp)) (hbox.mdifferentiable (by simp)))
  refine (Canon.preservesOrientation_self_iff_det_pos _ _).2 ?_
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, Canon.Skein.Closure.differential_eq_fderiv,
    Canon.Skein.fderiv_boxMap_apply, b]
  exact mul_pos (mul_pos (Canon.Skein.Torus.deriv_squash_pos _)
    (Canon.Skein.Torus.deriv_squash_pos _)) (Canon.Skein.Torus.deriv_squash_pos _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- On the cube the squashed ball agrees with the ball, with its differential. -/
theorem tangentMap_comp_boxMap (φ : EuclideanSpace ℝ (Fin 3) → M)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Canon.Skein.modelBox)
    (v : EuclideanSpace ℝ (Fin 3)) :
    tangentMap (𝓡 3) I (φ ∘ Canon.Skein.boxMap 1 1) ⟨p, v⟩ = tangentMap (𝓡 3) I φ ⟨p, v⟩ := by
  have hopen : IsOpen Canon.Skein.modelBox := by
    simp only [Canon.Skein.modelBox, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have he : ∀ q ∈ Canon.Skein.modelBox, (φ ∘ Canon.Skein.boxMap 1 1) q = φ q := fun q hq => by
    rw [comp_apply, Canon.Skein.boxMap_of_mem hq]
    congr 1
    ext i
    fin_cases i <;> simp
  have heq : φ ∘ Canon.Skein.boxMap 1 1 =ᶠ[𝓝 p] φ := by
    filter_upwards [hopen.mem_nhds hp] with q hq using he q hq
  refine Bundle.TotalSpace.ext (he p hp) (heq_of_eq ?_)
  exact congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E => D v) heq.mfderiv_eq

variable [T2Space M]

/-- **The inverse circle relation.**  A trivial union consists of the thickenings of a link and
of its extension by a trivial circle. -/
theorem exists_isTrivialCircleExtension {K K' : FramedLink I M} (h : IsTrivialUnion o K K') :
    ∃ L L' : Canon.FramedLink I M, Canon.Skein.IsTrivialCircleExtension o.toOther L L' ∧
      linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K ∧
      linkClass L' = Quotient.mk (FramedLink.isotopySetoid I M) K' ∧
      IsInterior L ∧ IsInterior L' := by
  obtain ⟨φ, hφ, hdisj, hset⟩ := h
  obtain ⟨n, b, hb, hKb⟩ := K.exists_bands
  have hKb' : (K : Set M) = bandSet b := hKb
  -- bands of the union
  have hflat : IsBandFamily I fun _ : Fin 1 => fun q => φ (tiltedBand 0 q) :=
    SkeinModule.isBandFamily_comp_tiltedBand hφ 0
  have hflatset : bandSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) =
      φ '' standardAnnulus := by
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hann : φ '' standardAnnulus ⊆ φ '' standardBall := by
    rw [← bandSet_tiltedBand_zero]
    refine image_mono ?_
    rintro x ⟨-, s, t, ht, rfl⟩
    exact tiltedBand_mem_standardBall 0 ht
  have hfam' : IsBandFamily I (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b) :=
    hflat.append hb (by rw [hflatset, ← hKb']; exact hdisj.mono_left hann)
  have hKset : (K' : Set M) =
      bandSet (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b) := by
    rw [hset, Skein.bandSet_append, hflatset, ← hKb', union_comm]
  -- the moving circle
  let circ : ℝ → Fin 1 → ℝ × ℝ → M := fun u =>
    thinBand (6 * (1 - smoothTransition u) + smoothTransition u)
      (circleBand φ ((1 - smoothTransition u) / 3 + smoothTransition u)
        ((1 - smoothTransition u) * (π / 2)))
  have hσ := fun u => And.intro (smoothTransition.nonneg u) (smoothTransition.le_one u)
  have hcirc : ∀ u, IsBandGerm I (circ u) := fun u => IsBandGerm.thinBand
    (SkeinModule.isBandFamily_comp_tiltedBand (isOrientedBall_comp_smul_of_le hφ
      (c := (1 - smoothTransition u) / 3 + smoothTransition u)
      (by nlinarith [hσ u]) (by nlinarith [hσ u])) _).isBandGerm (ne_of_gt (by nlinarith [hσ u]))
  have hcore : ∀ u i s, circ u i (s, 0) ∈ φ '' standardBall := fun u i s => by
    refine ⟨((1 - smoothTransition u) / 3 + smoothTransition u) •
      tiltedBand ((1 - smoothTransition u) * (π / 2)) (s, 0), fun k => ?_, ?_⟩
    swap
    · simp only [circ, thinBand_apply, mul_zero]
      rfl
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
    have h3 := tiltedBand_mem_standardBall ((1 - smoothTransition u) * (π / 2))
      (s := s) (t := 0) (by simp) k
    rw [abs_of_nonneg (by nlinarith [hσ u] : (0:ℝ) ≤ (1 - smoothTransition u) / 3 +
      smoothTransition u)]
    nlinarith [hσ u, abs_nonneg (tiltedBand ((1 - smoothTransition u) * (π / 2)) (s, 0) k)]
  have hbK : ∀ j s, b j (s, 0) ∈ (K : Set M) := fun j s => by
    rw [hKb']
    exact ⟨j, s, 0, by simp, rfl⟩
  have hgerm : ∀ u, IsBandGerm I (Fin.append (circ u) b) := fun u =>
    isBandGerm_append (hcirc u) hb.isBandGerm fun i j s s' e =>
      hdisj.notMem_of_mem_left (hcore u i s) (e ▸ hbK j s')
  refine ⟨bandLink hb.isBandGerm, bandLink (hgerm 0), ⟨φ ∘ Canon.Skein.boxMap 1 1,
    isPositiveEmbedding_comp_boxMap hφ, ?_, ?_⟩, ?_, ?_, (isGermOf_bandLink _).isInterior,
    (isGermOf_bandLink _).isInterior⟩
  · -- the link misses the squashed ball
    refine Set.disjoint_left.2 ?_
    rintro x hx ⟨p, hp, rfl⟩
    have hpK : (φ ∘ Canon.Skein.boxMap 1 1) p ∈ (K : Set M) := by
      obtain ⟨i, t, e⟩ := Canon.FramedLink.mem_image.1 (show _ ∈ (bandLink hb.isBandGerm).image
        from hx)
      exact e ▸ hbK i t
    refine hdisj.notMem_of_mem_left ?_ hpK
    exact ⟨_, fun k => by
      rw [Canon.Skein.boxMap_of_mem hp]
      fin_cases k <;> simpa using (hp _).le.trans (by norm_num), rfl⟩
  · -- its framed points and those of the circle
    have h0 : circ 0 = thinBand 6 (circleBand φ (1 / 3) (π / 2)) := by
      simp [circ]
    have hband : ∀ t, (tangentMap 𝓘(ℝ, ℝ × ℝ) I (circ 0 0) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩) =
        tangentMap (𝓡 3) I (φ ∘ Canon.Skein.boxMap 1 1)
          ⟨(1 / 3 : ℝ) • tiltedBand (π / 2) (t, 0), Canon.Skein.vertical⟩ := by
      intro t
      have hmem := smul_tiltedBand_core_mem_modelBox (by norm_num : (0:ℝ) ≤ 1 / 3) le_rfl (π / 2) t
      rw [tangentMap_comp_boxMap φ hmem]
      refine (tangentMap_core_eq_iff (circ 0) 0 t _).2 ⟨?_, ?_⟩
      · rw [h0, thinBand_apply, mul_zero]
        rfl
      · have hL : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, 6 * q.2) : ℝ × ℝ))
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((6 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
            (t, 0) := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul 6)
        have hfun : circ 0 0 = circleBand φ (1 / 3) (π / 2) 0 ∘
            fun q : ℝ × ℝ => ((q.1, 6 * q.2) : ℝ × ℝ) := by
          rw [h0]
          funext q
          exact thinBand_apply _ _ _ q.1 q.2
        have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (circleBand φ (1 / 3) (π / 2) 0) :=
          hφ.1.comp ((contDiff_tiltedBand.comp (f := fun q : ℝ × ℝ => (π / 2, q))
            (by fun_prop)).const_smul (1 / 3 : ℝ)).contMDiff
        have h := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (circleBand φ (1 / 3) (π / 2) 0)
          (t, 6 * (0:ℝ)) from hsm.mdifferentiableAt (by simp)).hasMFDerivAt.comp
            ((t, 0) : ℝ × ℝ) hL.hasMFDerivAt).mfderiv
        have hw : coreWidth (I := I) (circ 0) 0 t =
            (6 : ℝ) • coreWidth (I := I) (circleBand φ (1 / 3) (π / 2)) 0 t := by
          rw [coreWidth, hfun]
          refine (DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ))).trans ?_
          let D : ℝ × ℝ →L[ℝ] E :=
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (circleBand φ (1 / 3) (π / 2) 0) (t, 6 * 0)
          show D (0, 6 * 1) = _
          rw [show ((0, 6 * 1) : ℝ × ℝ) = (6 : ℝ) • (0, 1) by simp, map_smul]
          show (6 : ℝ) • mfderiv 𝓘(ℝ, ℝ × ℝ) I (circleBand φ (1 / 3) (π / 2) 0) (t, 6 * (0 : ℝ))
            (0, 1) = _
          rw [show (6 : ℝ) * 0 = 0 from mul_zero 6]
          rfl
        rw [hw, coreWidth_circleBand hφ.1, smul_smul]
        norm_num
        rfl
    have hmodel : Canon.Skein.unknotModel ∩ Canon.Skein.modelBox = Canon.Skein.unknotModel := by
      rw [← range_smul_tiltedBand_core, inter_eq_left]
      rintro _ ⟨s, rfl⟩
      exact smul_tiltedBand_core_mem_modelBox (by norm_num) le_rfl _ s
    ext p
    rw [Canon.Skein.localPiece, hmodel, ← range_smul_tiltedBand_core, ← range_comp]
    simp only [mem_union, Canon.FramedLink.support, mem_iUnion, mem_range, comp_apply, bandLink]
    constructor
    · rintro ⟨i, t, rfl⟩
      induction i using Fin.addCases with
      | left i =>
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact .inr ⟨t, by rw [Fin.append_left]; exact (hband t).symm⟩
      | right i => exact .inl ⟨i, t, by rw [Fin.append_right]⟩
    · rintro (⟨i, t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨Fin.natAdd 1 i, t, by rw [Fin.append_right]⟩
      · exact ⟨Fin.castAdd _ 0, t, by rw [Fin.append_left]; exact hband t⟩
  · rw [linkClass_eq_germClass (isGermOf_bandLink hb.isBandGerm)]
    exact germClass_eq_of_isBandFamily hb K hKb'
  · rw [linkClass_eq_germClass (isGermOf_bandLink (hgerm 0))]
    have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
        fun p : ℝ × ℝ × ℝ => Fin.append (circ p.1) b i p.2 := by
      have := smoothTransition.contDiff (n := (⊤ : ℕ∞))
      intro i
      induction i using Fin.addCases with
      | left i =>
        simp only [Fin.append_left]
        have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
            (1 - smoothTransition p.1) / 3 + smoothTransition p.1 := by fun_prop
        refine (hφ.1.comp (ContDiff.contMDiff (hc.smul (contDiff_tiltedBand.comp
          (f := fun p : ℝ × ℝ × ℝ => ((1 - smoothTransition p.1) * (π / 2), p.2.1,
            (6 * (1 - smoothTransition p.1) + smoothTransition p.1) * p.2.2))
          (by fun_prop))))).congr fun p => ?_
        exact thinBand_apply _ _ _ p.2.1 p.2.2
      | right i =>
        simp only [Fin.append_right]
        exact (hb.1 i).comp contDiff_snd.contMDiff
    refine (germClass_eq_of_family hsm fun u _ => hgerm u).trans ?_
    have h1 : circ 1 = fun _ : Fin 1 => fun q => φ (tiltedBand 0 q) := by
      funext i q
      simp [circ, circleBand, thinBand_one]
    rw [h1]
    exact germClass_eq_of_isBandFamily hfam' K' hKset

end Skein.OtherBridge
