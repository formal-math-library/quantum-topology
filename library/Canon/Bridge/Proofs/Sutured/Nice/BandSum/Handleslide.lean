/-
The two moves of a band slide at a site on the closed surface of a frame.
-/
import Canon.Bridge.Proofs.Heegaard.PantsMap
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.ComplexCharts
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmoothPants
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.FloerAnalysis.Moves
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Pants

/-!
# A slide as an isotopy and a smooth handleslide

At a site the circle that is slid goes to a parallel on the far side of the bridge by an isotopy
with support in the site, off the other beta circles.  The parallel, the circle slid over and the
new circle bound smooth pants in the site.  Transverse systems give crossing families of curves.

## Main results

* `Sutured.Nice.crosses_of_isTransverse`.
* `Sutured.Nice.exists_parallelPush`: the isotopy.
* `Sutured.Nice.isSmoothHandleslide_of_site`: the handleslide.
-/

noncomputable section

open Set Filter Topology Function Canon.Floer.Heegaard
open Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Slide
open Canon (squeezeLine IsOrientationPreserving IsCompactlyIsotopicToId strictMono_squeezeLine squeezeLine_zero squeezeLine_neg
  abs_squeezeLine_lt exists_isotopy_along)
open HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff ComplexConjugate

namespace Sutured.Nice

variable {M : Type*} {F : Frame M}

/-- A circle embedded smoothly for the charts in the plane is so for the complex ones. -/
theorem isSmoothEmbedding_complex {f : Circle → F.Closed}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ f := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ F.Closed := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨hsm, hinj, hd⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hf
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨F.contMDiff_cod_complex hsm, hinj, fun x => ?_⟩
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (id : F.Closed → F.Closed) (f x) :=
    F.contMDiff_id_plane_complex.mdifferentiable (by simp) _
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (id : F.Closed → F.Closed) (f x) :=
    F.contMDiff_id_complex_plane.mdifferentiable (by simp) _
  have hid : Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (id : F.Closed → F.Closed) (f x)) := by
    have hc := mfderiv_comp (f x) h2 h1
    rw [Function.id_comp, mfderiv_id] at hc
    intro v w hvw
    have hv := DFunLike.congr_fun hc v
    have hw := DFunLike.congr_fun hc w
    exact hv.trans ((congrArg _ hvw).trans hw.symm)
  rw [show f = id ∘ f from rfl, mfderiv_comp x h1 (hsm.mdifferentiable (by simp) x)]
  exact hid.comp (hd x)

variable {m k : ℕ} {H : CurveSystem F.Closed m k}
  {o : Canon.ManifoldOrientation (𝓡 2) F.Closed}

/-- Curves on the two families of a transverse system cross. -/
theorem crosses_of_isTransverse (hT : H.IsTransverse o) {n : ℕ}
    {a b : Fin n → Circle → F.Closed} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (haH : ∀ i, range (a i) ⊆ H.betaUnion) (hbH : ∀ i, range (b i) ⊆ H.alphaUnion) :
    Crosses a b := by
  intro l l' x y hxy
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
  obtain ⟨η, rfl⟩ := Circle.exp_surjective y
  have hA : ∀ u : ℝ, b l' (Circle.exp u) ∈ H.alphaUnion := fun u => hbH l' (mem_range_self _)
  have hB : ∀ u : ℝ, a l (Circle.exp u) ∈ H.betaUnion := fun u => haH l (mem_range_self _)
  obtain ⟨⟨c, hpos, hsrc, -, -, hax, hbx⟩⟩ :=
    hT (a l (Circle.exp θ)) ⟨hxy ▸ hA η, hB θ⟩
  have hca := ha.contMDiff l
  have hcb := hb.contMDiff l'
  have hsrc' : b l' (Circle.exp η) ∈ c.source := hxy ▸ hsrc
  have hne := velocity_independent_of_axes hcb hca hxy.symm (hb.velocity_ne_zero l' _)
    (ha.velocity_ne_zero l _) hpos.1 hsrc'
    ((hcb.continuous.continuousAt.eventually_mem (c.open_source.mem_nhds hsrc')).mono
      fun u hu => (hax _ hu).1 (hA u))
    ((hca.continuous.continuousAt.eventually_mem (c.open_source.mem_nhds hsrc)).mono
      fun u hu => (hbx _ hu).1 (hB u))
  intro him
  refine hne ?_
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at him ⊢
  linarith

variable (site : H.SlideSite o)

/-- The circle slid goes to a parallel by an isotopy supported in the site, off the other beta
circles, that keeps the alpha curves. -/
theorem exists_parallelPush (hT : H.IsTransverse o) (hd : Pairwise (Disjoint on H.beta)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∃ (L : Set F.Closed)
      (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ), IsCompact L ∧
      L ⊆ site.map '' bridgeDomain site.width ∧ (∀ i, i ≠ site.src → Disjoint L (H.beta i)) ∧
      (∀ i, Φ.map 1 '' H.beta i = (site.parallelSystem δ).beta i) ∧
      (site.parallelSystem δ).IsTransverse o := by
  have he := (site.isOrientedBand_levelBand (c := 0) (Or.inl (by norm_num))).1
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨B, hB⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set s := 1 / (2 * (B + 1)) with hs
  have hs0 : 0 < s := by positivity
  set w : ℝ × ℝ → ℝ := fun q => -s * χ q.2 with hw
  have hws : ContDiff ℝ ∞ w := contDiff_const.mul (χ.contDiff.comp contDiff_snd)
  have hbd : ∀ q, |w q| ≤ s := fun q => by
    rw [hw, abs_mul, abs_neg, abs_of_pos hs0, abs_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_right hs0.le χ.le_one
  have hpos : ∀ q : ℝ × ℝ, 0 < 1 + fderiv ℝ w q (0, 1) := fun q => by
    have h1 := (((χ.contDiffAt (n := (⊤ : ℕ∞))).differentiableAt (by simp)).hasFDerivAt.comp q
      (hasFDerivAt_snd (p := q))).const_mul (-s)
    rw [show w = fun q => -s * ((χ : ℝ → ℝ) ∘ Prod.snd) q from rfl, h1.fderiv]
    have h2 : |fderiv ℝ χ q.2 1| ≤ B :=
      ((fderiv ℝ χ q.2).le_opNorm 1).trans (by simpa using hB q.2)
    have h3 : s * B < 1 := by
      rw [hs, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    nlinarith [abs_le.1 h2]
  obtain ⟨g, ⟨Φ, hΦ, hΦ', hΦ0, hΦ1, K, hK, hKV, hfix⟩, hg⟩ :=
    he.exists_isIsotopicToIdIn_apply_eq_add (X := fun q => w q • ((0 : ℝ), (1 : ℝ))) (r := 1)
      (fun q => by simp [hw]) (fun q hq => by
        simp [hw, χ.zero_of_le_dist (show χ.rOut ≤ dist q.2 0 by simpa using hq)])
      (exists_isotopy_along hws hbd _ hpos) (V := range (site.levelBand 0))
      fun x s' _ => mem_range_self _
  have hlev : ∀ q, site.levelBand 0 q = site.map (q.1, squeezeLine (1 / 2) q.2) := fun q => by
    simp [SlideSite.levelBand]
  have hmem : ∀ q : ℝ × ℝ, (q.1, squeezeLine (1 / 2) q.2) ∈ bridgeDomain site.width := fun q => by
    have := site.levelBand_mem (c := 0) (Or.inl (by norm_num)) q
    rwa [zero_add] at this
  have hsq : ∀ t : ℝ, -(1 / 2) < squeezeLine (1 / 2) t ∧ squeezeLine (1 / 2) t < 1 / 2 := fun t =>
    abs_lt.1 (abs_squeezeLine_lt (by norm_num) t)
  have hoff : ∀ i, i ≠ site.src → Disjoint K (H.beta i) := fun i hi =>
    Set.disjoint_left.2 fun z hzK hz => by
      obtain ⟨q, rfl⟩ := hKV hzK
      rw [hlev] at hz
      rcases (site.beta_iff _ (hmem q)).1 (mem_iUnion.2 ⟨i, hz⟩) with h0 | h3
      · refine Set.disjoint_left.1 (hd hi) hz ?_
        rw [show squeezeLine (1 / 2) q.2 = 0 from h0, ← site.range_src]
        exact mem_range_self q.1
      · linarith [show squeezeLine (1 / 2) q.2 = 3 from h3, (hsq q.2).2]
  have himg : ∀ i, Φ 1 '' H.beta i = (site.parallelSystem (squeezeLine (1 / 2) s)).beta i := by
    intro i
    simp only [SlideSite.parallelSystem, beta_triple]
    by_cases hi : i = site.src
    · subst hi
      rw [update_self, ← site.range_src, ← range_comp]
      congr 1
      funext x
      show Φ 1 (site.map (x, 0)) = _
      rw [← site.levelBand_zero, hΦ1, hg, hlev]
      have h1 : χ (0 : ℝ) = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
      simp [hw, h1, squeezeLine_neg]
    · rw [update_of_ne hi]
      exact (image_congr fun z hz => hfix 1 z (Set.disjoint_right.1 (hoff i hi) hz)).trans
        (image_id _)
  refine ⟨squeezeLine (1 / 2) s, by
      rw [← squeezeLine_zero (1 / 2)]; exact strictMono_squeezeLine (by norm_num) hs0, (hsq s).2, K,
    { map := fun x => F.toComplexDiffeomorph (Φ x)
      contMDiff_map := F.contMDiff_dom_complex hΦ
      contMDiff_symm := F.contMDiff_dom_complex hΦ'
      map_zero := hΦ0
      map_eq_self := fun x z hz => hfix x z hz }, hK, ?_, hoff, himg, ?_⟩
  · intro z hz
    obtain ⟨q, rfl⟩ := hKV hz
    exact ⟨_, hmem q, (hlev q).symm⟩
  have ho : IsOrientationPreserving o o (Φ 1).symm :=
    IsCompactlyIsotopicToId.isOrientationPreserving
      ⟨fun t => (Φ t).symm, hΦ', hΦ, fun x => (Φ 0).injective
        (((Φ 0).apply_symm_apply x).trans (hΦ0 x).symm), rfl, K, hK, fun t x hx =>
          (Φ t).injective (((Φ t).apply_symm_apply x).trans (hfix t x hx).symm)⟩
  have halpha : ∀ z, Φ 1 z ∈ H.alphaUnion ↔ z ∈ H.alphaUnion := fun z => by
    by_cases hz : z ∈ K
    · obtain ⟨q, rfl⟩ := hKV hz
      rw [hΦ1, hg, hlev, hlev, site.alpha_iff _ (hmem _), site.alpha_iff _ (hmem _)]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
      constructor <;> rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact Or.inl ⟨by linarith [(hsq q.2).2], h⟩
      · exact absurd h (by linarith [(hsq (q + w q • ((0 : ℝ), (1 : ℝ))).2).2])
      · exact Or.inl ⟨by linarith [(hsq (q + w q • ((0 : ℝ), (1 : ℝ))).2).2], h⟩
      · exact absurd h (by linarith [(hsq q.2).2])
    · rw [hfix 1 z hz]
  have h := hT.image_beta (Φ 1) ho halpha
  rwa [funext himg] at h

/-- **The parallel slides over the other circle to the new circle.** -/
theorem isSmoothHandleslide_of_site (hd : Pairwise (Disjoint on H.beta)) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} {γ γ' : Fin n → Circle → F.Closed}
    (hγe : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ l))
    (hγe' : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ' l))
    {ρ : Fin n → Fin m} (hρ : Injective ρ) {i j : Fin n} (hi : ρ i = site.over)
    (hj : ρ j = site.src) (hγ : ∀ l, range (γ l) = (site.parallelSystem δ).beta (ρ l))
    (hγ' : ∀ l, range (γ' l) = site.slidSystem.beta (ρ l)) {A : Set F.Closed}
    (hA : Disjoint (site.pantsImage δ) A) :
    FloerAnalysis.IsSmoothHandleslide A γ γ' := by
  have : Nonempty F.Closed := ⟨site.map (0, 0)⟩
  have : ConnectedSpace F.Closed := ⟨this⟩
  have hij : i ≠ j := fun e => site.src_ne_over (by rw [← hi, ← hj, e])
  have hne : ∀ {l}, l ≠ j → ρ l ≠ site.src := fun hl e => hl (hρ (e.trans hj.symm))
  have ha : range (γ i) = H.beta site.over := by
    rw [hγ, hi]
    simp [SlideSite.parallelSystem, update_of_ne site.src_ne_over.symm]
  have hb : range (γ j) = range fun x => site.map (x, -δ) := by
    rw [hγ, hj]
    simp [SlideSite.parallelSystem]
  have hc : range (γ' j) = site.slidCircle := by
    rw [hγ', hj]
    simp [SlideSite.slidSystem]
  obtain ⟨φ⟩ := site.nonempty_homeomorph_pantsImage hδ
  obtain ⟨P, hP, hPr, hPc⟩ := Bridge.exists_pantsMap (ι := (id : F.Closed → F.Closed))
    IsEmbedding.id φ
    ((site.image_manifoldBoundary_pantsImage hδ).trans (by rw [← ha, ← hb, ← hc]))
    (isConnected_range (hγe i).isEmbedding.continuous)
    (isConnected_range (hγe j).isEmbedding.continuous)
    (isConnected_range (hγe' j).isEmbedding.continuous)
  simp only [image_id] at hPr hPc
  have hsm : ∀ A ∈ ({range (γ i), range (γ j), range (γ' j)} : Set (Set F.Closed)),
      ∃ a : Circle → F.Closed, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a ∧ A = range a := by
    rintro A (rfl | rfl | rfl)
    exacts [⟨_, hγe i, rfl⟩, ⟨_, hγe j, rfl⟩, ⟨_, hγe' j, rfl⟩]
  obtain ⟨a₀, ha₀, hr₀⟩ := hsm _ (hPc.subset (mem_insert _ _))
  obtain ⟨a₁, ha₁, hr₁⟩ := hsm _ (hPc.subset (mem_insert_of_mem _ (mem_insert _ _)))
  obtain ⟨a₂, ha₂, hr₂⟩ := hsm _ (hPc.subset
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))))
  obtain ⟨g, hg⟩ := StableMappingClass.Moduli.exists_isOfType F.Closed
  obtain ⟨U, Q, hU, hsub, hQi, hQ, hQ', hq3, hq0, hq1, hQP⟩ :=
    FloerAnalysis.MOV.exists_smoothPants hg hP (c := ![a₀, a₁, a₂])
      (fun l => by fin_cases l <;> assumption) hr₀ hr₁ hr₂
  rw [hPr] at hQP
  refine ⟨Equiv.refl _, i, j, hij, fun l hl => ?_, U, Q, hU, hsub, hQi, hQ, hQ',
    hA.mono_left hQP, fun l hli hlj => ?_, ?_⟩
  · rw [Equiv.refl_apply, hγ, hγ']
    simp [SlideSite.parallelSystem, SlideSite.slidSystem, update_of_ne (hne hl)]
  · have hl : range (γ l) = H.beta (ρ l) := by
      rw [hγ]
      simp [SlideSite.parallelSystem, update_of_ne (hne hlj)]
    exact hl ▸ (site.disjoint_pantsImage_beta hd (hne hlj)
      fun e => hli (hρ (e.trans hi.symm))).mono_left hQP
  · rw [hq3, hq0, hq1]
    show ({range a₀, range a₁, range a₂} : Set (Set F.Closed)) = _
    rw [← hr₀, ← hr₁, ← hr₂]
    exact hPc

end Sutured.Nice

end
