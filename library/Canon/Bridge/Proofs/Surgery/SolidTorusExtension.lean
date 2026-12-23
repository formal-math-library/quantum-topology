/-
Extension of a homeomorphism over a smooth solid torus as a diffeomorphism.
-/
import Canon.Other.Proofs.Lemmas.CharacterVariety.PeripheralSlope
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SphereBalls
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.SeifertOpen
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.OpenIrreducible
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Smoothing a homeomorphism over a solid torus

A homeomorphism of smooth oriented 3-manifolds which is a diffeomorphism on the outer part of a
smooth open solid torus agrees along the torus of radius one with a diffeomorphism of the closed
solid torus inside it onto its image.

The open solid torus is irreducible, as it is a part of the 3-sphere with connected complement,
and so is its image; the meridian bounds discs on both sides, so the extension theorem for sides
of regular levels applies.

## Main results

* `Canon.isIrreducible_circle_prod_complex`: the open solid torus is irreducible.
* `Canon.exists_extension_of_solidTorus`: the extension.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon

open Chartwise SphereThree

/-- The open solid torus is irreducible. -/
theorem isIrreducible_circle_prod_complex : IsIrreducible (Circle × ℂ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcompl : IsConnected (range standardTubeMap)ᶜ := by
    let f : Circle → SphereThree := fun z =>
      mk' !₂[0, 0, (z : ℂ).re, (z : ℂ).im] (by
        have := Circle.normSq_coe z
        rw [Complex.normSq_apply] at this
        simp only [Matrix.cons_val]
        linear_combination this)
    have hf : Continuous f := by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ).comp ?_) _
      exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
    have : ConnectedSpace Circle :=
      Circle.exp_surjective.connectedSpace Circle.exp.continuous
    convert isConnected_range hf using 1
    ext x
    constructor
    · intro hx
      have h0 : firstCoord x = 0 := by
        by_contra h
        exact hx (exists_standardTubeMap_eq h)
      have h1 := normSq_firstCoord_add x
      rw [h0, map_zero, zero_add] at h1
      refine ⟨⟨secondCoord x, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
      · rw [Complex.norm_def, h1, Real.sqrt_one]
      · refine ext_coord ?_ ?_
        · rw [h0]
          apply Complex.ext <;> simp [f, firstCoord, mk']
        · apply Complex.ext <;> simp [f, secondCoord, mk']
    · rintro ⟨z, rfl⟩ ⟨s, hs⟩
      have := congrArg firstCoord hs
      rw [firstCoord_standardTubeMap] at this
      have h0 : firstCoord (f z) = 0 := by apply Complex.ext <;> simp [f, firstCoord, mk']
      rw [h0, div_eq_zero_iff] at this
      rcases this with h | h
      · exact Circle.coe_ne_zero _ h
      · exact (Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg s.2] :
          (0 : ℝ) < 1 + Complex.normSq s.2)).ne' (Complex.ofReal_eq_zero.1 h)
  exact ((spheresBoundBalls_sphereThree hcompl).isIrreducible (ManifoldOrientation.sphere 3)
    isOpenEmbedding_standardTubeMap.isOpen_range).of_homeomorph
    isOpenEmbedding_standardTubeMap.isEmbedding.toHomeomorph.symm

/-- A function whose composition with a curve has a non-zero derivative has a non-zero
differential. -/
theorem mfderiv_ne_zero_of_hasDerivAt {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {g : N → ℝ} {γ : ℝ → N} {t d : ℝ}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t) (hd : HasDerivAt (g ∘ γ) d t) (hd0 : d ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (γ t) ≠ 0 := by
  intro h
  have hcomp := mfderiv_comp t hg hγ
  rw [h, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at hcomp
  have h1 := DFunLike.congr_fun hcomp (1 : ℝ)
  exact hd0 ((one_smul ℝ d).symm.trans h1)

namespace SolidTorusExtension

/-- The profile of the height: `1 - s` about `1`, then the constants `±1`. -/
def profile : ℝ → ℝ := fun s =>
  let ρ := Real.smoothTransition (4 * s - 2) * Real.smoothTransition (6 - 4 * s)
  ρ * (1 - s) + (1 - ρ) * (1 - 2 * Real.smoothTransition (2 * s - 3 / 2))

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  have h : ∀ a b : ℝ, ContDiff ℝ ∞ fun s => Real.smoothTransition (a * s + b) := fun a b =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have h1 := h 4 (-2)
  have h2 := h (-4) 6
  have h3 := h 2 (-(3 / 2))
  simp only [← sub_eq_add_neg, neg_mul, neg_add_eq_sub] at h1 h2 h3
  exact ((h1.mul h2).mul (contDiff_const.sub contDiff_id)).add
    ((contDiff_const.sub (h1.mul h2)).mul (contDiff_const.sub (contDiff_const.mul h3)))

/-- Up to `1 / 2` the profile is `1`. -/
theorem profile_eq_one {s : ℝ} (h : s ≤ 1 / 2) : profile s = 1 := by
  simp [profile, Real.smoothTransition.zero_of_nonpos (show 4 * s - 2 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 2 * s - 3 / 2 ≤ 0 by linarith)]

/-- From `3 / 2` on the profile is `-1`. -/
theorem profile_eq_neg_one {s : ℝ} (h : 3 / 2 ≤ s) : profile s = -1 := by
  simp [profile, Real.smoothTransition.zero_of_nonpos (show 6 - 4 * s ≤ 0 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * s - 3 / 2 by linarith)]
  norm_num

/-- Near `1` the profile is linear. -/
theorem profile_eq_sub {s : ℝ} (h : s ∈ Icc (3 / 4 : ℝ) (5 / 4)) : profile s = 1 - s := by
  simp [profile, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * s - 2 by linarith [h.1]),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 6 - 4 * s by linarith [h.2])]

/-- The profile is positive below `1`. -/
theorem profile_pos {s : ℝ} (h : s < 1) : 0 < profile s := by
  rcases le_or_gt s (3 / 4) with h' | h'
  · simp only [profile, Real.smoothTransition.zero_of_nonpos (show 2 * s - 3 / 2 ≤ 0 by linarith)]
    set ρ := Real.smoothTransition (4 * s - 2) * Real.smoothTransition (6 - 4 * s)
    have h0 : 0 ≤ ρ :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have h1 : ρ ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    nlinarith
  · rw [profile_eq_sub ⟨h'.le, by linarith⟩]
    linarith

/-- The profile is negative above `1`. -/
theorem profile_neg {s : ℝ} (h : 1 < s) : profile s < 0 := by
  rcases le_or_gt (5 / 4) s with h' | h'
  · simp only [profile, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * s - 3 / 2 by linarith)]
    set ρ := Real.smoothTransition (4 * s - 2) * Real.smoothTransition (6 - 4 * s)
    have h0 : 0 ≤ ρ :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have h1 : ρ ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    nlinarith
  · rw [profile_eq_sub ⟨by linarith, h'.le⟩]
    linarith

/-- The profile is non-negative up to `1` alone. -/
theorem profile_nonneg_iff {s : ℝ} : 0 ≤ profile s ↔ s ≤ 1 := by
  refine ⟨fun h => le_of_not_gt fun h' => absurd (profile_neg h') (not_lt.2 h), fun h => ?_⟩
  rcases h.lt_or_eq with h' | rfl
  · exact (profile_pos h').le
  · rw [profile_eq_sub ⟨by norm_num, by norm_num⟩, sub_self]

/-- The profile is positive below `1` alone. -/
theorem profile_pos_iff {s : ℝ} : 0 < profile s ↔ s < 1 := by
  refine ⟨fun h => lt_of_not_ge fun h' => ?_, profile_pos⟩
  rcases h'.lt_or_eq with h' | h'
  · exact absurd (profile_neg h') (not_lt.2 h.le)
  · rw [← h', profile_eq_sub ⟨by norm_num, by norm_num⟩, sub_self] at h
    exact lt_irrefl _ h

/-- The profile vanishes at `1` alone. -/
theorem profile_eq_zero_iff {s : ℝ} : profile s = 0 ↔ s = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, profile_eq_sub ⟨by norm_num, by norm_num⟩, sub_self]⟩
  rcases lt_trichotomy s 1 with h' | h' | h'
  · exact absurd h (profile_pos h').ne'
  · exact h'
  · exact absurd h (profile_neg h').ne

variable {N : Type} (f : Circle × ℂ → N)

/-- The height of a solid torus: the profile of the squared radius, `-1` outside. -/
def height (x : N) : ℝ :=
  open Classical in if x ∈ range f then profile (‖(invFun f x).2‖ ^ 2) else -1

variable {f}

/-- The height at a point of the solid torus. -/
theorem height_apply (hf : Injective f) (p : Circle × ℂ) :
    height f (f p) = profile (‖p.2‖ ^ 2) := by
  rw [height, if_pos (mem_range_self p), leftInverse_invFun hf p]

/-- The non-negative heights fill the closed solid torus of radius one. -/
theorem setOf_nonneg_height (hf : Injective f) :
    {x | 0 ≤ height f x} = f '' (univ ×ˢ closedBall 0 1) := by
  ext x
  by_cases hx : x ∈ range f
  · obtain ⟨p, rfl⟩ := hx
    rw [mem_ofPred_eq, height_apply hf, hf.mem_set_image, profile_nonneg_iff,
      sq_le_one_iff₀ (norm_nonneg _)]
    simp
  · simp only [mem_ofPred_eq, height, if_neg hx]
    exact iff_of_false (by norm_num) fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩

/-- The positive heights fill the open solid torus of radius one. -/
theorem setOf_pos_height (hf : Injective f) :
    {x | 0 < height f x} = f '' (univ ×ˢ ball 0 1) := by
  ext x
  by_cases hx : x ∈ range f
  · obtain ⟨p, rfl⟩ := hx
    rw [mem_ofPred_eq, height_apply hf, hf.mem_set_image, profile_pos_iff,
      sq_lt_one_iff₀ (norm_nonneg _)]
    simp
  · simp only [mem_ofPred_eq, height, if_neg hx]
    exact iff_of_false (by norm_num) fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩

/-- The height vanishes on the torus of radius one alone. -/
theorem setOf_height_eq_zero (hf : Injective f) :
    {x | height f x = 0} = f '' (univ ×ˢ sphere 0 1) := by
  ext x
  by_cases hx : x ∈ range f
  · obtain ⟨p, rfl⟩ := hx
    rw [mem_ofPred_eq, height_apply hf, hf.mem_set_image, profile_eq_zero_iff,
      sq_eq_one_iff]
    simp only [mem_prod, mem_univ, true_and, mem_sphere_zero_iff_norm]
    exact ⟨fun h => h.resolve_right fun h' => by linarith [norm_nonneg p.2], Or.inl⟩
  · simp only [mem_ofPred_eq, height, if_neg hx]
    exact iff_of_false (by norm_num) fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The inverse of the solid torus is smooth on it. -/
theorem contMDiffAt_tubeInverse (hf : Injective f)
    (hfl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (p : Circle × ℂ) :
    ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (invFun f) (f p) := by
  refine (hfl p).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(hfl p).localInverse_eventuallyEq_right] with y hy
  exact hf ((invFun_eq (f := f) ⟨_, hy⟩).trans hy.symm)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Beyond the radius two the height is `-1`. -/
theorem eventually_height_eq_neg_one [T2Space N] (hfc : Continuous f) (hf : Injective f) {x : N}
    (hx : x ∉ f '' (univ ×ˢ closedBall 0 2)) : ∀ᶠ y in 𝓝 x, height f y = -1 := by
  refine eventually_of_mem (((isCompact_univ.prod (isCompact_closedBall _ _)).image
    hfc).isClosed.isOpen_compl.mem_nhds hx) fun y hy => ?_
  by_cases h : y ∈ range f
  · obtain ⟨p, rfl⟩ := h
    rw [height_apply hf]
    refine profile_eq_neg_one ?_
    have h2 : 2 < ‖p.2‖ := lt_of_not_ge fun h2 => hy ⟨p, ⟨mem_univ _,
      mem_closedBall_zero_iff.2 h2⟩, rfl⟩
    nlinarith
  · rw [height, if_neg h]

/-- The height is smooth. -/
theorem contMDiff_height [T2Space N] (hf : Injective f)
    (hfl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (height f) := by
  intro x
  by_cases hx : x ∈ range f
  · obtain ⟨p, rfl⟩ := hx
    have h : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
        (fun q : Circle × ℂ => profile (‖q.2‖ ^ 2)) (invFun f (f p)) :=
      ((contDiff_profile.comp (contDiff_norm_sq ℝ)).contMDiff.comp contMDiff_snd).contMDiffAt
    refine (h.comp (f p) (contMDiffAt_tubeInverse hf hfl p)).congr_of_eventuallyEq ?_
    filter_upwards [hfl.isLocalHomeomorph.isOpenMap.range_mem_nhds p] with y hy
    exact if_pos hy
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (eventually_height_eq_neg_one hfl.contMDiff.continuous hf
        fun h => hx (image_subset_range _ _ h))

end SolidTorusExtension

open SolidTorusExtension

variable {N N' : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace N'] [T2Space N'] [SecondCountableTopology N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']

omit [SecondCountableTopology N] in
/-- Where a solid torus is open, spheres in its open core part bound balls. -/
theorem spheresBoundBalls_image_ball (o : ManifoldOrientation (𝓡 3) N) {F : Circle × ℂ → N}
    (hF : IsOpenEmbedding F) : SpheresBoundBalls (F '' (univ ×ˢ ball 0 1)) := by
  let U : TopologicalSpace.Opens N :=
    ⟨F '' (univ ×ˢ ball 0 1), hF.isOpenMap _ (isOpen_univ.prod isOpen_ball)⟩
  let b : Circle × ℂ ≃ₜ ↥((univ : Set Circle) ×ˢ ball (0 : ℂ) 1) :=
    ((Homeomorph.Set.univ Circle).symm.prodCongr Homeomorph.unitBall).trans
      (Homeomorph.Set.prod _ _).symm
  exact spheresBoundBalls_of_isIrreducible o U
    (isIrreducible_circle_prod_complex.of_homeomorph
      (b.trans (hF.isEmbedding.homeomorphImage _)))

omit [SecondCountableTopology N] [SecondCountableTopology N'] in
/-- **Smoothing over a solid torus.**  A homeomorphism which is a diffeomorphism on the part of a
smooth open solid torus beyond the radius a half agrees along the torus of radius one with a
diffeomorphism of the closed solid torus inside it onto its image. -/
theorem exists_extension_of_solidTorus (o : ManifoldOrientation (𝓡 3) N)
    (o' : ManifoldOrientation (𝓡 3) N') (e : N ≃ₜ N') {f : Circle × ℂ → N}
    (hf : Injective f) (hfl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (he : ∀ p : Circle × ℂ, 1 / 2 < ‖p.2‖ → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e (f p)) :
    ∃ Ψ : OpenPartialHomeomorph N N', ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ Ψ.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ.symm Ψ.target ∧
      f '' (univ ×ˢ closedBall 0 1) ⊆ Ψ.source ∧
      Ψ '' (f '' (univ ×ˢ closedBall 0 1)) = e '' (f '' (univ ×ˢ closedBall 0 1)) ∧
      ∀ᶠ x in 𝓝ˢ (f '' (univ ×ˢ sphere 0 1)), Ψ x = e x := by
  have hfo : IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hfl.contMDiff.continuous hf hfl.isLocalHomeomorph.isOpenMap
  set h : N → ℝ := height f with hh
  set h' : N' → ℝ := fun y => h (e.symm y) with hh'
  have hh1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := contMDiff_height hf hfl
  have hsymm : ∀ p : Circle × ℂ, 1 / 2 < ‖p.2‖ →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ e.symm (e (f p)) := fun p hp => by
    refine (he p hp).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(he p hp).localInverse_eventuallyEq_right] with y hy
    exact e.symm_apply_eq.2 hy.symm
  have hh'1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h' := by
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hconst : ∀ c : ℝ, (∀ᶠ z in 𝓝 x, h z = c) →
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ h' (e x) := fun c hc =>
      contMDiffAt_const.congr_of_eventuallyEq
        ((e.symm.continuous.tendsto' (e x) x (e.symm_apply_apply x)).eventually hc)
    by_cases hx : x ∈ range f
    · obtain ⟨p, rfl⟩ := hx
      rcases lt_or_ge (1 / 2) ‖p.2‖ with hp | hp
      · exact (hh1.contMDiffAt).comp (e (f p)) (hsymm p hp)
      · refine hconst 1 (eventually_of_mem (hfo.isOpenMap.image_mem_nhds
          ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
            (show ‖p.2‖ < 0.7 by linarith))) ?_)
        rintro _ ⟨q, hq, rfl⟩
        rw [hh, height_apply hf]
        refine profile_eq_one ?_
        have hq' : ‖q.2‖ < 0.7 := hq
        nlinarith [norm_nonneg q.2]
    · exact hconst (-1) (eventually_height_eq_neg_one hfo.continuous hf
        fun hx' => hx (image_subset_range _ _ hx'))
  -- both levels are regular
  have hzero := setOf_height_eq_zero (f := f) hf
  have hradial : ∀ p : Circle × ℂ, ‖p.2‖ = 1 →
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => f (p.1, s • p.2)) 1 ∧
      HasDerivAt (fun s : ℝ => h (f (p.1, s • p.2))) (-2) 1 := fun p hp => by
    refine ⟨(hfl.contMDiff.comp (contMDiff_const.prodMk
      (contDiff_id.smul contDiff_const).contMDiff)).mdifferentiableAt (by simp), ?_⟩
    have hd : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2) 1 := by
      have := (hasDerivAt_pow 2 (1 : ℝ)).const_sub 1
      norm_num at this
      exact this
    refine hd.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ s : ℝ in 𝓝 1, s ^ 2 ∈ Icc (3 / 4 : ℝ) (5 / 4) :=
      ((continuous_pow 2).tendsto' 1 1 (one_pow 2)).eventually
        (Icc_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [hev] with s hs
    have hn : ‖(p.1, s • p.2).2‖ ^ 2 = s ^ 2 := by
      show ‖s • p.2‖ ^ 2 = _
      rw [norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs]
    rw [hh, height_apply hf, hn, profile_eq_sub hs]
  have hhreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 := by
    intro x hx
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hzero.subset hx
    obtain ⟨hγ, hd⟩ := hradial p (mem_sphere_zero_iff_norm.1 hp)
    have := mfderiv_ne_zero_of_hasDerivAt (hh1.mdifferentiableAt (by simp)) hγ hd (by norm_num)
    rwa [one_smul] at this
  have hh'reg : ∀ y, h' y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' y ≠ 0 := by
    intro y hy
    obtain ⟨p, ⟨-, hp⟩, hpy⟩ := hzero.subset hy
    obtain rfl : y = e (f p) := by rw [hpy, e.apply_symm_apply]
    have hp1 := mem_sphere_zero_iff_norm.1 hp
    obtain ⟨hγ, hd⟩ := hradial p hp1
    have hx1 : f (p.1, (1 : ℝ) • p.2) = f p := by rw [one_smul]
    have hec : MDifferentiableAt (𝓡 3) (𝓡 3) e (f (p.1, (1 : ℝ) • p.2)) :=
      hx1 ▸ (he p (by rw [hp1]; norm_num)).contMDiffAt.mdifferentiableAt (by simp)
    have hcomp : HasDerivAt (h' ∘ (e ∘ fun s : ℝ => f (p.1, s • p.2))) (-2) 1 := by
      simpa [hh', Function.comp_def] using hd
    have := mfderiv_ne_zero_of_hasDerivAt (hh'1.mdifferentiableAt (by simp))
      (hec.comp 1 hγ) hcomp (by norm_num)
    rwa [comp_apply, hx1] at this
  -- connected and compact sides
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hZ : IsConnected {x | h x = 0} := hzero ▸
    (isConnected_univ.prod (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0
      zero_le_one)).image f hfo.continuous.continuousOn
  have hV : IsCompact {x | 0 ≤ h x} :=
    setOf_nonneg_height (f := f) hf ▸
      (isCompact_univ.prod (isCompact_closedBall _ _)).image hfo.continuous
  have hVc : IsConnected {x | 0 ≤ h x} := setOf_nonneg_height (f := f) hf ▸
    (isConnected_univ.prod ⟨⟨0, mem_closedBall_self zero_le_one⟩,
      (convex_closedBall _ _).isPreconnected⟩).image f hfo.continuous.continuousOn
  have heq : ∀ P : ℝ → Prop, {y | P (h' y)} = e '' {x | P (h x)} := fun P => by
    ext y
    exact ⟨fun hy => ⟨_, hy, e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ => show P (h (e.symm y)) by rwa [← hxy, e.symm_apply_apply]⟩
  have hside : IsRegularSide h := ⟨hh1, hhreg, hV, hZ, hVc⟩
  have hside' : IsRegularSide h' :=
    ⟨hh'1, hh'reg, heq (0 ≤ ·) ▸ hV.image e.continuous,
      heq (· = 0) ▸ hZ.image e e.continuous.continuousOn,
      heq (0 ≤ ·) ▸ hVc.image e e.continuous.continuousOn⟩
  have hb : SpheresBoundBalls {x | 0 < h x} :=
    setOf_pos_height (f := f) hf ▸ spheresBoundBalls_image_ball o hfo
  have hb' : SpheresBoundBalls {y | 0 < h' y} := by
    rw [heq (0 < ·), setOf_pos_height hf, ← image_comp]
    exact spheresBoundBalls_image_ball o' (e.isOpenEmbedding.comp hfo)
  -- the germ
  set A : Set N := f '' {p | 1 / 2 < ‖p.2‖}
  have hA : IsOpen A :=
    hfo.isOpenMap _ (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))
  let φ := e.toOpenPartialHomeomorph.restrOpen A hA
  have hφs : φ.source = A := by simp [φ]
  have hφa : ∀ x, φ x = e x := fun _ => rfl
  have hsubA : {x | h x = 0} ⊆ A := fun x hx => by
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hzero.subset hx
    exact ⟨p, show (1 : ℝ) / 2 < ‖p.2‖ by rw [mem_sphere_zero_iff_norm.1 hp]; norm_num, rfl⟩
  have hφ : IsSideGerm h h' φ :=
    { contMDiffOn := by
        rintro x hx
        obtain ⟨p, hp, rfl⟩ := hφs.subset hx
        exact (he p hp).contMDiffAt.contMDiffWithinAt
      contMDiffOn_symm := by
        intro y hy
        obtain ⟨p, hp, hpy⟩ := hφs.subset (φ.map_target hy)
        obtain rfl : y = e (f p) := by rw [hpy]; exact (e.apply_symm_apply y).symm
        exact (hsymm p hp).contMDiffWithinAt
      subset_source := hφs.symm ▸ hsubA
      image_eq := (heq (· = 0)).symm
      pos_iff := fun x _ => by simp [hh', hφa] }
  -- the meridian band
  set a : Fin 1 → ℂ → N := fun _ z => f (Circle.exp (‖z‖ - 1), (‖z‖⁻¹ : ℝ) • z)
  set R : Set ℂ := {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}
  have hne : ∀ z ∈ R, z ≠ 0 := fun z hz => norm_pos_iff.1 (lt_trans (by norm_num) hz.1)
  have hunit : ∀ z ∈ R, ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := fun z hz => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne z hz))]
  let P : Circle × ℂ → ℂ := fun q => (1 + Real.arcsin (q.1 : ℂ).im) • q.2
  have harg : ∀ z ∈ R, -(π / 2) < ‖z‖ - 1 ∧ ‖z‖ - 1 < π / 2 := fun z hz =>
    ⟨by linarith [hz.1, Real.two_le_pi], by linarith [hz.2, Real.two_le_pi]⟩
  have hP : ∀ z ∈ R, P (Circle.exp (‖z‖ - 1), (‖z‖⁻¹ : ℝ) • z) = z := fun z hz => by
    simp only [P]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      Real.arcsin_sin (harg z hz).1.le (harg z hz).2.le, add_sub_cancel, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne z hz)), one_smul]
  have hasm : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (a i) R := fun _ z hz => by
    have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ (hne z hz)
    exact (hfl.contMDiff.contMDiffAt.comp z
      ((contMDiff_circleExp.contMDiffAt.comp z (hn.sub contDiffAt_const).contMDiffAt).prodMk
        ((hn.inv (norm_ne_zero_iff.2 (hne z hz))).smul contDiffAt_id).contMDiffAt)
      ).contMDiffWithinAt
  have ha0 : ∀ i, ∀ z : ℂ, z ∈ R → h (a i z) = 0 := fun i z hz =>
    hzero.symm.subset ⟨_, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (hunit z hz)⟩, rfl⟩
  have hacircle : ∀ i, ∀ z : ℂ, ‖z‖ = 1 → a i z = f (1, z) := fun i z hz => by
    simp [a, hz]
  have hcard : homTwoCard {x // h x = 0} ≤ 2 ^ (2 * 1) := by
    let k : {x // h x = 0} ≃ₜ Torus :=
      ((Homeomorph.setCongr hzero).trans (hfo.isEmbedding.homeomorphImage _).symm).trans
        ((Homeomorph.Set.prod _ _).trans
          ((Homeomorph.Set.univ Circle).prodCongr (Homeomorph.refl _)))
    have : PathConnectedSpace {x // h x = 0} := by
      have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace
        Circle.exp.continuous
      exact k.symm.surjective.pathConnectedSpace k.symm.continuous
    obtain ⟨x⟩ := (inferInstance : Nonempty {x // h x = 0})
    obtain ⟨E⟩ := CharacterVariety.nonempty_fundamentalGroup_torus k x
    rw [homTwoCard_eq x, Nat.card_congr (E.monoidHomCongrLeftEquiv
      (N := Multiplicative (ZMod 2))), Nat.card_congr AddMonoidHom.toMultiplicative.symm]
    refine (Nat.card_le_card_of_injective
      (fun ψ : ℤ × ℤ →+ ZMod 2 => (ψ (1, 0), ψ (0, 1))) fun ψ ψ' hψ => ?_).trans (by simp)
    simp only [Prod.mk.injEq] at hψ
    refine AddMonoidHom.ext fun v => ?_
    have hv : v = v.1 • ((1 : ℤ), (0 : ℤ)) + v.2 • ((0 : ℤ), (1 : ℤ)) := by simp
    rw [hv, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, hψ.1, hψ.2]
  have hhalf : IsConnected ({x | h x = 0} \ ⋃ i, a i '' sphere 0 1) := by
    have hc : IsConnected (f '' (({1}ᶜ : Set Circle) ×ˢ sphere (0 : ℂ) 1)) := by
      refine IsConnected.image ?_ f hfo.continuous.continuousOn
      refine IsConnected.prod ?_ (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num)
        0 zero_le_one)
      have hmod : ∀ t, Circle.exp (toIcoMod Real.two_pi_pos 0 t) = Circle.exp t := fun t =>
        Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 t, by
          rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring⟩
      have hI : ({1}ᶜ : Set Circle) = Circle.exp '' Ioo 0 (2 * π) := by
        ext w
        constructor
        · intro hw
          obtain ⟨t, ht⟩ := Circle.exp_surjective w
          refine ⟨toIcoMod Real.two_pi_pos 0 t, ?_, ?_⟩
          · obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico Real.two_pi_pos 0 t
            refine ⟨lt_of_le_of_ne h1 fun h0 => hw ?_, by linarith⟩
            rw [← ht, ← hmod t, mem_singleton_iff, ← h0, Circle.exp_zero]
          · rw [← ht]
            exact hmod t
        · rintro ⟨t, ⟨h0, h1⟩, rfl⟩ hm
          obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 hm
          have h2 : (0 : ℝ) < m := by nlinarith [Real.two_pi_pos]
          have h3 : (1 : ℝ) ≤ m := by exact_mod_cast (show (0 : ℤ) < m by exact_mod_cast h2)
          nlinarith [Real.two_pi_pos]
      rw [hI]
      exact (isConnected_Ioo Real.two_pi_pos).image _ Circle.exp.continuous.continuousOn
    convert hc using 1
    have : (⋃ i, a i '' sphere 0 1) = f '' ({1} ×ˢ sphere (0 : ℂ) 1) := by
      rw [show (⋃ i, a i '' sphere 0 1) = a 0 '' sphere 0 1 from
        iSup_unique _, singleton_prod,
        image_image]
      exact image_congr fun z hz => hacircle 0 z (mem_sphere_zero_iff_norm.1 hz)
    rw [this, hzero, ← image_sdiff hf]
    congr 1
    ext p
    simp only [Set.mem_sdiff, mem_prod, mem_univ, true_and, mem_singleton_iff, mem_compl_iff]
    tauto
  have hnull : ∀ i, ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, 0 ≤ h (F z)) ∧ ∀ z, ‖z‖ = 1 → F z = a i z := fun i =>
    ⟨fun z => f (1, z), (hfo.continuous.comp (Continuous.prodMk_right 1)).continuousOn,
      fun z hz => (setOf_nonneg_height (f := f) hf).symm.subset ⟨_, ⟨mem_univ _, hz⟩, rfl⟩,
      fun z hz => (hacircle i z hz).symm⟩
  have hnull' : ∀ i, ∃ F : ℂ → N', ContinuousOn F (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, 0 ≤ h' (F z)) ∧ ∀ z, ‖z‖ = 1 → F z = φ (a i z) := fun i => by
    obtain ⟨F, hFc, hF, hFe⟩ := hnull i
    exact ⟨e ∘ F, e.continuous.comp_continuousOn hFc,
      fun z hz => by simpa [hh'] using hF z hz, fun z hz => congrArg e (hFe z hz)⟩
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_extension_side hside hside' hb hb' hφ
    (r := 1 / 2) (R := 2) (by norm_num) (by norm_num) (by norm_num) a hasm
    (fun i z hz w hw hzw => by rw [← hP z hz, ← hP w hw, hf hzw])
    (fun i z hz => by
      refine ⟨P ∘ invFun f, ?_, ?_⟩
      · refine ContMDiffAt.comp _ ?_ (contMDiffAt_tubeInverse hf hfl _)
        rw [leftInverse_invFun hf]
        have hs : (Circle.exp (‖z‖ - 1) : ℂ).im = Real.sin (‖z‖ - 1) := by
          rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        have h1 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
            (fun q : Circle × ℂ => Real.arcsin (q.1 : ℂ).im)
            (Circle.exp (‖z‖ - 1), (‖z‖⁻¹ : ℝ) • z) := by
          have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by rw [Complex.finrank_real_complex]⟩
          have hsm : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
              (fun q : Circle × ℂ => (q.1 : ℂ).im) :=
            Complex.imCLM.contMDiff.comp
              ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_fst)
          refine ContDiffAt.comp_contMDiffAt (g := Real.arcsin) ?_ hsm.contMDiffAt
          rw [hs]
          exact Real.contDiffAt_arcsin
            (fun hc => by
              have := congrArg Real.arcsin hc
              rw [Real.arcsin_sin (harg z hz).1.le (harg z hz).2.le, Real.arcsin_neg_one] at this
              linarith [(harg z hz).1])
            (fun hc => by
              have := congrArg Real.arcsin hc
              rw [Real.arcsin_sin (harg z hz).1.le (harg z hz).2.le, Real.arcsin_one] at this
              linarith [(harg z hz).2])
        exact (contMDiffAt_const.add h1).smul contMDiff_snd.contMDiffAt
      · have hR : IsOpen R := isOpen_Ioo.preimage continuous_norm
        filter_upwards [hR.mem_nhds hz] with v hv
        simp only [comp_apply, a, leftInverse_invFun hf _]
        exact hP v hv)
    ha0 (fun i j hij => absurd (Subsingleton.elim i j) hij) hhalf hcard hnull hnull'
  refine ⟨Ψ, h1, h2, setOf_nonneg_height (f := f) hf ▸ h3, ?_, ?_⟩
  · rw [← setOf_nonneg_height (f := f) hf]
    exact h4.trans (heq (0 ≤ ·))
  · rw [← hzero]
    filter_upwards [h5] with x hx using hx.trans (hφa x)

end Canon
