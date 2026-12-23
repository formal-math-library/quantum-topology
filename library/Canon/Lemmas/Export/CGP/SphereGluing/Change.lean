/-
Surgery maps under a change of the tube: thinning, and diffeomorphisms of the ambient manifold.
-/
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgerySplit
import Canon.Lemmas.Knot.ThinnedTube
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.Manifold3.SurgeryTubeChange

/-!
# The tube of a surgery map

* `Export.SphereGluing.isSurgeryMap_squeeze`: a surgery map serves the thinned tubes.
* `Export.SphereGluing.isSurgeryMap_comp_of_eqOn`: a surgery map follows a diffeomorphism that
  carries the closed solid tori of one tube onto those of another.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Export.SphereGluing

open Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L L' : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {T' : Knot.Tube L'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {g : Y → M}

/-- **A surgery map serves thinner tubes.** -/
theorem isSurgeryMap_squeeze (hg : IsSurgeryMap oY T 0 1 oM g) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) : IsSurgeryMap oY (T.squeeze s hs) 0 1 oM g := by
  obtain ⟨hM, hT, h, r, S, he, hgs, hU, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  let F : Fin n → ℝ × ℂ → ℝ × ℂ := fun i p => (p.1, Knot.radialShrink (s i) p.2)
  have hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (F i) := fun i =>
    (contDiff_shrinkTorus (hs i)).contMDiff
  -- the shrinking moves the logarithm of the modulus alone
  have hlog : ∀ (i : Fin n) (u : ℝ), ∃ u' : ℝ, ∀ a : ℝ,
      Knot.radialShrink (s i) (Complex.exp ((u : ℂ) + (a : ℂ) * Complex.I)) =
        Complex.exp ((u' : ℂ) + (a : ℂ) * Complex.I) := fun i u => by
    have hden : 0 < (√(1 + s i * Real.exp u ^ 2))⁻¹ :=
      inv_pos.2 (Real.sqrt_pos.2 (by nlinarith [mul_nonneg (hs i) (sq_nonneg (Real.exp u))]))
    refine ⟨u + Real.log (√(1 + s i * Real.exp u ^ 2))⁻¹, fun a => ?_⟩
    rw [Knot.radialShrink, Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.real_smul]
    have hre : ((u : ℂ) + (a : ℂ) * Complex.I).re = u := by simp
    rw [hre]
    simp only [Complex.ofReal_add, Complex.exp_add]
    rw [← Complex.ofReal_exp (Real.log _), Real.exp_log hden]
    ring
  refine ⟨hM, preservesOrientation_squeeze hT s hs, fun i z => h i (F i z), r, S, he, hgs, hU,
    fun i => (hhs i).comp (hF i), fun i z => ?_, ?_, hdet, fun i y t u θ hy => ?_,
    fun i j t t' w w' e => ?_, fun i t => ?_⟩
  · have hp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
        oM (fun z => h i z) := hho i
    have hF0 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) (F i) z := by
      refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
      -- the determinant does not vanish and is positive at the core
      have hcd : Continuous fun x => (fderiv ℝ (F i) x).det :=
        ContinuousLinearMap.continuous_det.comp
          ((contDiff_shrinkTorus (hs i)).continuous_fderiv (by simp))
      have hne : ∀ x, (fderiv ℝ (F i) x).det ≠ 0 := fun x h0 => by
        have hinj' := Knot.fderiv_prod_radialShrink_injective (hs i) x
        exact (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0) (LinearMap.ker_eq_bot.2 hinj')
      have h00 : (fderiv ℝ (F i) (0, 0)).det = 1 := by
        have h2 : HasFDerivAt (fun p : ℝ × ℂ => Knot.radialShrink (s i) p.2)
            ((ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (0, 0) :=
          hasFDerivAt_radialShrink_snd (s i)
        have h3 : HasFDerivAt (F i) (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (0, 0) :=
          (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℂ)))).prodMk h2
        rw [h3.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
      by_contra hle
      obtain ⟨x, hx⟩ := intermediate_value_univ z (0, 0) hcd
        (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hle, by rw [h00]; exact zero_le_one⟩)
      exact hne x hx
    exact (hp _).comp hF0 ((hhs i).mdifferentiableAt (by simp))
      ((hF i).mdifferentiableAt (by simp))
  · refine eq_univ_of_forall fun x => ?_
    rcases (hcov ▸ mem_univ x : x ∈ _) with hx | hx
    · exact Or.inl hx
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hx
      rcases eq_or_ne w 0 with rfl | hw
      · exact Or.inr (mem_iUnion.2 ⟨i, (t, 0), by simp [F, Knot.radialShrink_zero]⟩)
      · refine Or.inl ⟨⟨_, T.mem_complement i (((1 : Fin n → ℤ) i : ℝ) * w.arg + (S i : ℝ) * t)
          (Complex.exp_ne_zero ((Real.log ‖w‖ : ℂ) +
            ((((0 : Fin n → ℤ) i : ℝ) * w.arg + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I))⟩, ?_⟩
        refine (hglue i _ t (Real.log ‖w‖) w.arg rfl).trans ?_
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw),
          Complex.norm_mul_exp_arg_mul_I]
  · obtain ⟨u', hu⟩ := hlog i u
    show g y = h i (t, Knot.radialShrink (s i) _)
    rw [hu]
    refine hglue i y t u' θ ?_
    rw [hy, Knot.Tube.squeeze_apply, hu]
  · obtain ⟨rfl, h1, h2⟩ := hinj i j t t' _ _ e
    exact ⟨rfl, Knot.radialShrink_injective (hs i) h1, h2⟩
  · simpa [F, Knot.radialShrink_zero] using hcore i t

/-- **The change of tube, with the map named.**  If a diffeomorphism carries the closed solid
tori of `T` onto those of `T'`, a surgery map of `T'` followed back along it is one of `T`. -/
theorem isSurgeryMap_comp_of_eqOn (hg : IsSurgeryMap oY T' 0 1 oM g)
    (hT : T.PreservesOrientation oY) (Φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y) (hΦ : oY.Preserves oY Φ)
    (hTT : ∀ (i : Fin n) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Φ (T i (t, w)) = T' i (t, w)) :
    IsSurgeryMap oY T 0 1 oM (g ∘ Φ) := by
  classical
  have hgd := fun {y : Y} (hy : y ∈ L'.complement) => hg.contMDiffAt_preservesAt hy
  obtain ⟨hM, -, k, r, s, hemb, -, -, hks, hko, hcov, hdet, hglue, -, -⟩ := hg
  have hL : ∀ i t, Φ (L i t) = L' i t := fun i t => by
    rw [← T.core, hTT i t 0 (by simp), T'.core]
  have hmem : ∀ y, y ∈ L.complement ↔ Φ y ∈ L'.complement := fun y => by
    simp only [Knot.Link.mem_complement]
    exact forall₂_congr fun i t => by rw [← hL]; exact Φ.injective.ne_iff.symm
  let κ : L.complement ≃ₜ L'.complement := Φ.toHomeomorph.subtype hmem
  have hΦd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) Φ y := fun y =>
    Φ.contMDiff.mdifferentiableAt (by simp)
  have hrule : ∀ i, s i * (0 : Fin n → ℤ) i - (1 : Fin n → ℤ) i * r i = 1 := hdet
  set σ : Y → Y := surgeryMap T s 1 r 0 with hσ
  have hσ' : ∀ i (z : ℝ × ℂ), z.2 ≠ 0 → σ (T i z) ∈ L.complement ∧
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ σ (T i z) ∧ oY.PreservesAt oY σ (T i z) ∧
      (‖z.2‖ < 1 → k i z = g (Φ (σ (T i z)))) := fun i z hz => by
    obtain ⟨u, θ, hw⟩ := SurgeryData.exists_exp_eq hz
    have hz' : z = expCoord (z.1, (u : ℂ) + (θ : ℂ) * Complex.I) := Prod.ext rfl hw.symm
    rw [hz', hσ]
    refine ⟨?_, contMDiffAt_surgeryMap T _ _ _ _ i _,
      preservesAt_surgeryMap T hT (fun j => by rw [hrule j]; exact one_pos) i _, fun hlt => ?_⟩
    · rw [surgeryMap_apply, apply_expCoord_angleChange_eq]
      exact T.mem_complement i _ (Complex.exp_ne_zero _)
    · rw [surgeryMap_apply, apply_expCoord_angleChange_eq]
      have hn : ∀ a : ℝ, ‖Complex.exp ((u : ℂ) + (a : ℂ) * Complex.I)‖ = Real.exp u := fun a => by
        simp [Complex.norm_exp]
      have hu : Real.exp u ≤ 1 := by
        rw [← hn θ]
        simpa [expCoord] using hlt.le
      rw [hTT i _ _ ((hn _).trans_le hu)]
      exact (hglue i ⟨_, T'.mem_complement i _ (Complex.exp_ne_zero _)⟩ z.1 u θ rfl).symm
  let k' : Fin n → ℝ × ℂ → M := fun i z => if ‖z.2‖ < 1 then k i z else g (Φ (σ (T i z)))
  have h2 : ∀ i (z : ℝ × ℂ), z.2 ≠ 0 → k' i z = g (Φ (σ (T i z))) := fun i z hz => by
    by_cases hlt : ‖z.2‖ < 1
    · exact (if_pos hlt).trans ((hσ' i z hz).2.2.2 hlt)
    · exact if_neg hlt
  have h1' : ∀ i (z : ℝ × ℂ), ‖z.2‖ < 1 → k' i =ᶠ[𝓝 z] k i := fun i z hz => by
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd)
      continuous_const).mem_nhds (show ‖z.2‖ < 1 from hz)] with y hy using if_pos hy
  have h2' : ∀ i (z : ℝ × ℂ), z.2 ≠ 0 → k' i =ᶠ[𝓝 z] fun y => g (Φ (σ (T i y))) :=
    fun i z hz => by
      filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hz] with y hy
        using h2 i y hy
  have hsm : ∀ y ∈ L.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (g ∘ Φ) y ∧
      oY.PreservesAt oM (g ∘ Φ) y := fun y hy =>
    ⟨(hgd ((hmem y).1 hy)).1.comp y (Φ.contMDiff y),
      (hgd ((hmem y).1 hy)).2.comp (hΦ y) ((hgd ((hmem y).1 hy)).1.mdifferentiableAt (by simp))
        (hΦd y)⟩
  obtain ⟨-, hgs', hor⟩ := isOpenEmbedding_of_preservesAt (oY := oY) (oM := oM)
    (U := L.complement) (f := g ∘ Φ) (fun y hy => (hsm y hy).1) (fun y hy => (hsm y hy).2)
    fun x hx y hy e => Φ.injective (congrArg Subtype.val (hemb.injective
      (a₁ := ⟨Φ x, (hmem x).1 hx⟩) (a₂ := ⟨Φ y, (hmem y).1 hy⟩) e))
  have hk's : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (k' i) := fun i z => by
    by_cases hz : ‖z.2‖ < 1
    · exact (hks i z).congr_of_eventuallyEq (h1' i z hz)
    · have hz0 : z.2 ≠ 0 := fun h0 => hz (by simp [h0])
      refine ContMDiffAt.congr_of_eventuallyEq ?_ (h2' i z hz0)
      exact ((hsm _ (hσ' i z hz0).1).1.comp _ (hσ' i z hz0).2.1).comp z (T.contMDiff_self i z)
  have hk'o : ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      stdOrientationRealComplex).Preserves oM (k' i) := fun i z => by
    by_cases hz : ‖z.2‖ < 1
    · exact (hko i z).congr_of_eventuallyEq (h1' i z hz).symm
    · have hz0 : z.2 ≠ 0 := fun h0 => hz (by simp [h0])
      have d1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) z :=
        (T.contMDiff_self i z).mdifferentiableAt (by simp)
      have d2 := (hσ' i z hz0).2.1.mdifferentiableAt (by simp)
      have p1 := Manifold.Orientation.PreservesAt.comp (hσ' i z hz0).2.2.1 (hT i z) d2 d1
      have p2 := Manifold.Orientation.PreservesAt.comp (f := σ ∘ T i) (g := g ∘ Φ)
        (hsm _ (hσ' i z hz0).1).2 p1 ((hsm _ (hσ' i z hz0).1).1.mdifferentiableAt (by simp))
        (d2.comp z d1)
      exact p2.congr_of_eventuallyEq (h2' i z hz0).symm
  have he : Topology.IsOpenEmbedding fun y : L.complement => (g ∘ Φ) y :=
    hemb.comp κ.isOpenEmbedding
  have hgl : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i (((1 : Fin n → ℤ) i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) +
          ((((0 : Fin n → ℤ) i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      (g ∘ Φ) y = k' i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := fun i y t u θ hy => by
    rw [h2 i _ (Complex.exp_ne_zero _), hσ,
      show ((t : ℝ), Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        expCoord (t, (u : ℂ) + (θ : ℂ) * Complex.I) from rfl,
      surgeryMap_apply, apply_expCoord_angleChange_eq]
    exact congrArg (fun z => g (Φ z)) hy
  refine ⟨hM, hT, k', r, s, he, hgs', hor, hk's, hk'o, ?_, hrule, hgl,
    fun i j t t' w w' e => SurgeryData.eq_of_apply_eq he.isEmbedding hk's
      (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hk'o i x)) hrule hgl e,
    fun i t => SurgeryData.core_notMem_range he.isInducing (fun i => (hk's i).continuous) hgl i t⟩
  refine eq_univ_of_forall fun m => ?_
  have hrange : ∀ y ∈ L'.complement, g y ∈ range fun y : L.complement => (g ∘ Φ) y :=
    fun y hy => ⟨κ.symm ⟨y, hy⟩, congrArg g (Φ.apply_symm_apply y)⟩
  rcases (hcov ▸ mem_univ m : m ∈ _ ∪ _) with ⟨y, rfl⟩ | hm
  · exact Or.inl (hrange y y.2)
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hm
    by_cases hlt : ‖w‖ < 1
    · exact Or.inr (mem_iUnion.2 ⟨i, (t, w), if_pos hlt⟩)
    · have hw : w ≠ 0 := fun h0 => hlt (by simp [h0])
      obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
      rw [← hglue i ⟨_, T'.mem_complement i _ (Complex.exp_ne_zero _)⟩ t u θ rfl]
      exact Or.inl (hrange _ (T'.mem_complement i _ (Complex.exp_ne_zero _)))

/-- Thinning does not change the linking numbers of the cores with the parallels in the
3-sphere. -/
theorem sphereLinkingNumber_corePair_squeeze
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (i : Fin n) :
    ((T.squeeze s hs).corePair i).sphereLinkingNumber 0 1 =
      (T.corePair i).sphereLinkingNumber 0 1 := by
  obtain ⟨Ξ, -, hΞ⟩ := T.exists_diffeomorph_of_isCoreFamily fun i =>
    Knot.isCoreFamily_radialShrink (hs i)
  refine Knot.Tube.sphereLinkingNumber_corePair_eq_of_homeomorph hT
    (preservesOrientation_squeeze hT s hs) Ξ.toHomeomorph (fun j t w hw => ?_) i
  have h := hΞ j (t, w) hw
  simp only [Real.smoothTransition.zero, mul_zero, Knot.radialShrink_zero_left,
    Real.smoothTransition.one, mul_one] at h
  simpa using h

end Export.SphereGluing
