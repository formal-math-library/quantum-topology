/-
The retiming of a height round a level as a band over the level.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelObjects
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandFamilies
import Canon.Lemmas.Bordism.Cut

/-!
# The retimed band of a level

A flow that raises a height at unit speed near a level identifies the band round the level with
the level times a line. The edge that retimes the graph of the height over the band to the product
of the level is a band over the level: at each time it is the level moved by the flow by the
retimed height, with the coordinates of space corrected by the gradient as frames.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_retimedCollar`: the level moved by the flow by the retimed
  height;
* `FusionFieldTheory.Handles.Tower.exists_retimedFrames`: its frames, corrected by the gradient;
* `FusionFieldTheory.Handles.Tower.exists_isBand_retimeGraph`: **the band.**
-/

open Bundle Module Set Function HigherBord
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- A smooth increasing map of the line into a symmetric interval that fixes a smaller one. -/
theorem exists_symmetric_squeeze {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t, 0 < deriv κ t) ∧ (∀ t, |t| ≤ δ / 4 → κ t = t) ∧
      ∀ t, |κ t| < δ := by
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := Manifold.exists_contDiff_squeeze hδ
  refine ⟨fun t => κ (-κ (-t)), hκ.comp ((hκ.comp contDiff_neg).neg), fun t => ?_, fun t ht => ?_,
    fun t => abs_lt.2 ⟨?_, hκlt _⟩⟩
  · have h1 : HasDerivAt (fun t => -κ (-t)) (deriv κ (-t)) t :=
      (((((hκ.differentiable (by simp)) (-t)).hasDerivAt).comp t
        (hasDerivAt_neg t)).neg).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t => κ (-κ (-t))) (deriv κ (-κ (-t)) * deriv κ (-t)) t :=
      (((hκ.differentiable (by simp)) (-κ (-t))).hasDerivAt).comp t h1
    rw [h2.deriv]
    exact mul_pos (hκd _) (hκd _)
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    show κ (-κ (-t)) = t
    rw [hκid (-t) (by linarith), neg_neg, hκid t h2]
  · have h := (strictMono_of_deriv_pos hκd) (show -δ < -κ (-t) by linarith [hκlt (-t)])
    rwa [hκid (-δ) (by linarith)] at h

variable {X Q : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {φ : Q → OrthonormalFrameB 3 E}
  {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S}
  {T : EuclideanSpace ℝ (Fin 3) → ℝ} {c r δ : ℝ}
  {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {Ψ : S → EuclideanSpace ℝ (Fin 3)}

omit [IsManifold (𝓡 2) ∞ S] in
/-- The level moved by the flow by the retimed height. -/
theorem exists_retimedCollar (hT : ContDiff ℝ ∞ T) (hr : 0 < r) (hrδ : 4 * r ≤ δ)
    (hΘ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Θ p.1 p.2)
    (hΘ0 : ∀ q, Θ 0 q = q) (hadd : ∀ s t q, Θ (s + t) q = Θ s (Θ t q))
    (hΘT : ∀ s q, |T q - c| < δ → |T q + s - c| < δ → T (Θ s q) = T q + s)
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Injective Ψ)
    (hΨd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) (hΨr : range Ψ = {q | T q = c}) :
    ∃ (G : (Fin 1 → ℝ) → S × ℝ → EuclideanSpace ℝ (Fin 3)) (ν : (Fin 1 → ℝ) → ℝ → ℝ),
      ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
        (fun q : (Fin 1 → ℝ) × (S × ℝ) => G q.1 q.2) ∧
      (∀ t p p', p.2 = p'.2 → G t p = G t p' → p = p') ∧
      (∀ t p (v : EuclideanSpace ℝ (Fin 2)),
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G t) p (v, (0 : ℝ)) = 0 → v = 0) ∧
      (∀ t p, |T (G t p) - c| < δ) ∧
      (∀ t p (w : EuclideanSpace ℝ (Fin 2) × ℝ),
        fderiv ℝ T (G t p) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G t) p w) = ν t p.2 * w.2) ∧
      (∀ t u a, 0 < a → 0 < ν t u + 2 * r * Real.smoothTransition (t 0) * a) ∧
      (∀ t, ∀ u ∈ Ioo (0 : ℝ) 1, ν t u = (1 - Real.smoothTransition (t 0)) * (2 * r)) ∧
      (∀ t p, p.2 ∈ Ioo (0 : ℝ) 1 →
        T (G t p) - c = (1 - Real.smoothTransition (t 0)) * (r * (2 * p.2 - 1))) ∧
      (∀ t, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ q,
        T q - c = (1 - Real.smoothTransition (t 0)) * (r * (2 * u - 1)) →
        ∃ y, G t (y, u) = q) ∧
      G (fun _ => 1) = Ψ ∘ Prod.fst ∧
      (∀ t p, p.2 ∈ Icc (0 : ℝ) 1 →
        G t p = Θ ((1 - Real.smoothTransition (t 0)) * (r * (2 * p.2 - 1))) (Ψ p.1)) ∧
      Bornology.IsBounded (range fun z : (Fin 1 → ℝ) × (S × ℝ) =>
        (planeCoords (G z.1 z.2)).1) := by
  have hδ : 0 < δ := by linarith
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := exists_symmetric_squeeze hδ
  let st : (Fin 1 → ℝ) → ℝ := fun t => Real.smoothTransition (t 0)
  have hst : ContDiff ℝ ∞ st := Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 0)
  have hst0 : ∀ t, 0 ≤ st t ∧ st t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let σ : (Fin 1 → ℝ) → ℝ → ℝ := fun t u => (1 - st t) * κ (r * (2 * u - 1))
  have hσlt : ∀ t u, |σ t u| < δ := fun t u => by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hst0 t).2)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hst0 t).1]))
      (hκlt _)
  have hσs : ContDiff ℝ ∞ fun z : (Fin 1 → ℝ) × ℝ => σ z.1 z.2 :=
    (contDiff_const.sub (hst.comp contDiff_fst)).mul
      (hκ.comp (contDiff_const.mul ((contDiff_const.mul contDiff_snd).sub contDiff_const)))
  let σ' : (Fin 1 → ℝ) → ℝ → ℝ := fun t u => (1 - st t) * (deriv κ (r * (2 * u - 1)) * (2 * r))
  have hσd : ∀ t u, HasDerivAt (σ t) (σ' t u) u := fun t u => by
    have h1 : HasDerivAt (fun u : ℝ => r * (2 * u - 1)) (2 * r) u := by
      simpa [mul_comm] using (((hasDerivAt_id' u).const_mul 2).sub_const 1).const_mul r
    exact (((hκ.differentiable (by simp)) _).hasDerivAt.comp u h1).const_mul _
  have hκ1 : ∀ u ∈ Ioo (0 : ℝ) 1, κ (r * (2 * u - 1)) = r * (2 * u - 1) ∧
      deriv κ (r * (2 * u - 1)) = 1 := by
    intro u hu
    have hmem : |r * (2 * u - 1)| < δ / 4 := by
      rw [abs_mul, abs_of_pos hr]
      have : |2 * u - 1| < 1 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      nlinarith
    refine ⟨hκid _ hmem.le, ?_⟩
    have e : κ =ᶠ[nhds (r * (2 * u - 1))] id := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hmem] with t ht
      exact hκid t (le_of_lt ht)
    rw [e.deriv_eq, deriv_id]
  let G : (Fin 1 → ℝ) → S × ℝ → EuclideanSpace ℝ (Fin 3) := fun t p => Θ (σ t p.2) (Ψ p.1)
  have hG : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
      (fun q : (Fin 1 → ℝ) × (S × ℝ) => G q.1 q.2) :=
    hΘ.comp_contMDiff ((hσs.comp_contMDiff (contMDiff_fst.prodMk_space
      (contMDiff_snd.comp contMDiff_snd))).prodMk_space
        (hΨ.comp (contMDiff_fst.comp contMDiff_snd)))
  have hGt : ∀ t, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (G t) := fun t =>
    (hG.comp (contMDiff_const.prodMk contMDiff_id) :)
  have hlev : ∀ x, T (Ψ x) = c := fun x => hΨr.le (mem_range_self x)
  have hTG : ∀ t p, T (G t p) = c + σ t p.2 := fun t p => by
    rw [hΘT _ _ (by simpa [hlev] using hδ) (by simpa [hlev] using hσlt t p.2), hlev]
  have hGband : ∀ t p, |T (G t p) - c| < δ := fun t p => by simpa [hTG] using hσlt t p.2
  have hdTG : ∀ t p (w : EuclideanSpace ℝ (Fin 2) × ℝ),
      fderiv ℝ T (G t p) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G t) p w) = σ' t p.2 * w.2 := by
    intro t p w
    have h1 : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (T ∘ G t) p w =
        fderiv ℝ T (G t p) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G t) p w) := by
      rw [mfderiv_comp_apply p ((hT.differentiable (by simp)) _).mdifferentiableAt
        ((hGt t).mdifferentiableAt (by simp)) w, mfderiv_eq_fderiv]
      rfl
    have h2 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ((fun u => c + σ t u) ∘ Prod.snd) p _ :=
      (((hσd t p.2).const_add c).hasFDerivAt.hasMFDerivAt).comp p
        (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) p)
    rw [← h1, show T ∘ G t = (fun u => c + σ t u) ∘ Prod.snd from funext fun q => hTG t q,
      h2.mfderiv]
    exact mul_comm w.2 _
  have hGinj : ∀ t p (v : EuclideanSpace ℝ (Fin 2)),
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G t) p (v, (0 : ℝ)) = 0 → v = 0 := by
    rintro t ⟨x, u⟩ v hv
    have hs : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun y => G t (y, u)) :=
      (hGt t).comp (contMDiff_id.prodMk contMDiff_const)
    have hback : ContDiff ℝ ∞ (Θ (-σ t u)) := hΘ.comp (contDiff_const.prodMk contDiff_id)
    have e : Θ (-σ t u) ∘ (fun y => G t (y, u)) = Ψ := funext fun y => by
      show Θ _ (Θ (σ t u) (Ψ y)) = Ψ y
      rw [← hadd, neg_add_cancel, hΘ0]
    have hv' : mfderiv (𝓡 2) (𝓡 3) (fun y => G t (y, u)) x v = 0 := by
      refine Eq.trans ?_ hv
      refine ((mfderiv_prod_eq_add_apply ((hGt t).mdifferentiableAt (by simp))).trans ?_).symm
      exact (congrArg (_ + ·) (map_zero _)).trans (add_zero _)
    refine hΨd x (Eq.trans ?_ (map_zero (mfderiv (𝓡 2) (𝓡 3) Ψ x)).symm)
    rw [← e, mfderiv_comp_apply x ((hback.differentiable (by simp)) _).mdifferentiableAt
      (hs.mdifferentiableAt (by simp)) v, hv']
    exact map_zero _
  refine ⟨G, σ', hG, fun t p p' hu e => ?_, hGinj, hGband, hdTG, fun t u a ha => ?_,
    fun t u hu => by simp only [σ', st, (hκ1 u hu).2, one_mul],
    fun t p hu => by rw [hTG, add_sub_cancel_left]; simp only [σ, st, (hκ1 p.2 hu).1],
    fun t u hu q hq => ?_, funext fun p => ?_, fun t p hu => ?_, ?_⟩
  · refine Prod.ext (hΨi ?_) hu
    have e3 := congrArg (Θ (-σ t p.2)) e
    simp only [G] at e3
    rw [← hu, ← hadd, ← hadd, neg_add_cancel, hΘ0, hΘ0] at e3
    exact e3
  · obtain ⟨h2, h3⟩ := hst0 t
    have h4 := mul_pos (hκd (r * (2 * u - 1))) (by linarith : (0 : ℝ) < 2 * r)
    have h6 := mul_nonneg (sub_nonneg.2 h3) h4.le
    show 0 < (1 - st t) * _ + 2 * r * st t * a
    rcases h2.eq_or_lt with h5 | h5
    · rw [← h5]
      simpa using h4
    · positivity
  · have hσq : σ t u = T q - c := by
      rw [hq]
      simp only [σ, st, (hκ1 u hu).1]
    obtain ⟨y, hy⟩ : ∃ y, Ψ y = Θ (-σ t u) q := hΨr.ge (by
      show T _ = c
      rw [hΘT _ _ (hσq ▸ hσlt t u) (by rw [hσq]; simpa using hδ), hσq]
      ring)
    refine ⟨y, ?_⟩
    show Θ (σ t u) (Ψ y) = q
    rw [hy, ← hadd, add_neg_cancel, hΘ0]
  · simp only [G, σ, st, Real.smoothTransition.one, sub_self, zero_mul, hΘ0, comp_apply]
  · show Θ ((1 - st t) * κ _) _ = _
    rw [hκid]
    rw [abs_mul, abs_of_pos hr]
    have : |2 * p.2 - 1| ≤ 1 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    nlinarith
  · refine ((isCompact_Icc (a := -δ) (b := δ)).prod (isCompact_univ (X := S))).image
      (f := fun z : ℝ × S => (planeCoords (Θ z.1 (Ψ z.2))).1) ?_ |>.isBounded.subset ?_
    · exact continuous_fst.comp (planeCoords.continuous.comp (hΘ.continuous.comp
        (continuous_fst.prodMk (hΨ.continuous.comp continuous_snd))))
    · rintro _ ⟨⟨t, p⟩, rfl⟩
      exact ⟨(σ t p.2, p.1), ⟨⟨(abs_lt.1 (hσlt t p.2)).1.le, (abs_lt.1 (hσlt t p.2)).2.le⟩,
        trivial⟩, rfl⟩

omit [CompactSpace S] in
/-- The frames of the band over a collar of the level. -/
theorem exists_retimedFrames (hT : ContDiff ℝ ∞ T) (hr : 0 < r)
    (hreg : ∀ q, |T q - c| < δ → fderiv ℝ T q ≠ 0)
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ)
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
    {G : (Fin 1 → ℝ) → S × ℝ → EuclideanSpace ℝ (Fin 3)} {ν : (Fin 1 → ℝ) → ℝ → ℝ}
    (hG : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
      (fun q : (Fin 1 → ℝ) × (S × ℝ) => G q.1 q.2))
    (hGinj : ∀ t p (v : EuclideanSpace ℝ (Fin 2)),
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G t) p (v, (0 : ℝ)) = 0 → v = 0)
    (hGband : ∀ t p, |T (G t p) - c| < δ)
    (hdTG : ∀ t p (w : EuclideanSpace ℝ (Fin 2) × ℝ),
      fderiv ℝ T (G t p) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G t) p w) = ν t p.2 * w.2)
    (hν : ∀ t u a, 0 < a → 0 < ν t u + 2 * r * Real.smoothTransition (t 0) * a)
    (hG1 : G (fun _ => 1) = Ψ ∘ Prod.fst) :
    ∃ M : (Fin 1 → ℝ) × (S × ℝ) → EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ q w, M q w = (show EuclideanSpace ℝ (Fin 3) from
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G q.1) q.2 w) +
          w.2 • (2 * r * Real.smoothTransition (q.1 0)) • ∇ T (G q.1 q.2)) ∧
      (∀ q, Bijective (M q)) ∧
      (∀ q w, fderiv ℝ T (G q.1 q.2) (M q w) = w.2 * (ν q.1 q.2.2 +
        2 * r * Real.smoothTransition (q.1 0) * ‖∇ T (G q.1 q.2)‖ ^ 2)) ∧
      (Continuous fun z : (Fin 1 → ℝ) × TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        M (z.1, z.2.1) z.2.2) ∧
      ∀ t x u (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
        b.orientation = o.toFun x → 0 < (Matrix.of fun i j : Fin 3 => M (t, x, u) ((![
          ((b (Fin.cast finrank_euclideanSpace_fin.symm 0) : EuclideanSpace ℝ (Fin 2)), 0),
          ((b (Fin.cast finrank_euclideanSpace_fin.symm 1) : EuclideanSpace ℝ (Fin 2)), 0),
          (0, 1)] : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ) i) j).det := by
  let M : ∀ q : (Fin 1 → ℝ) × (S × ℝ),
      EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := fun q =>
    (show EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G q.1) q.2).toLinearMap) +
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).smulRight
        ((2 * r * Real.smoothTransition (q.1 0)) • ∇ T (G q.1 q.2))
  have hM : ∀ q (w : EuclideanSpace ℝ (Fin 2) × ℝ), M q w =
      (show EuclideanSpace ℝ (Fin 3) from
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G q.1) q.2 w) +
      w.2 • (2 * r * Real.smoothTransition (q.1 0)) • ∇ T (G q.1 q.2) := fun q w => rfl
  have hN : ∀ q, fderiv ℝ T q (∇ T q) = ‖∇ T q‖ ^ 2 := fun q => by
    rw [← real_inner_self_eq_norm_sq, gradient, InnerProductSpace.toDual_symm_apply]
  have hN0 : ∀ q, |T q - c| < δ → 0 < ‖∇ T q‖ ^ 2 := fun q hq => by
    have : ∇ T q ≠ 0 := fun h0 => hreg q hq (by
      rw [gradient] at h0
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.map_eq_zero_iff.1 h0)
    positivity
  have hdTM : ∀ q w, fderiv ℝ T (G q.1 q.2) (M q w) =
      w.2 * (ν q.1 q.2.2 + 2 * r * Real.smoothTransition (q.1 0) * ‖∇ T (G q.1 q.2)‖ ^ 2) :=
      fun q w => by
    rw [hM, map_add, map_smul, map_smul, hN, hdTG, smul_eq_mul, smul_eq_mul]
    ring
  have hMinj : ∀ q w, M q w = 0 → w = 0 := by
    intro q w hw
    have hk : w.2 = 0 := by
      have := hdTM q w
      rw [hw, map_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (hν _ _ _ (hN0 _ (hGband q.1 q.2))).ne'
    have hv : w.1 = 0 := hGinj q.1 q.2 w.1 (by
      have h1 := hM q w
      rw [hw, hk, zero_smul, add_zero] at h1
      rw [show ((w.1, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) = w from Prod.ext rfl hk.symm]
      exact h1.symm)
    exact Prod.ext hv hk
  have hst : ContDiff ℝ ∞ fun t : Fin 1 → ℝ => Real.smoothTransition (t 0) :=
    Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 0)
  have hgrad : Continuous (∇ T) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      (hT.continuous_fderiv (by simp))
  have hbase : Continuous fun z : (Fin 1 → ℝ) × TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      G z.1 z.2.1 :=
    hG.continuous.comp (continuous_fst.prodMk ((FiberBundle.continuous_proj
      (EuclideanSpace ℝ (Fin 2) × ℝ) (TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) : S × ℝ → Type _)).comp
        continuous_snd))
  have hMc : Continuous fun z : (Fin 1 → ℝ) × TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      M (z.1, z.2.1) z.2.2 :=
    (continuous_mfderiv_family (hG.of_le (by exact_mod_cast le_top))).add
      ((continuous_lineVector.comp continuous_snd).smul
        (((continuous_const.mul (hst.continuous.comp continuous_fst))).smul (hgrad.comp hbase)))
  refine ⟨M, hM, fun q => ⟨(injective_iff_map_eq_zero _).2 (hMinj q),
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
      ((injective_iff_map_eq_zero _).2 (hMinj q))⟩, hdTM, hMc, fun t₀ x u₀ b hb => ?_⟩
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ :=
    ![((b (Fin.cast finrank_euclideanSpace_fin.symm 0) : EuclideanSpace ℝ (Fin 2)), 0),
      ((b (Fin.cast finrank_euclideanSpace_fin.symm 1) : EuclideanSpace ℝ (Fin 2)), 0), (0, 1)]
  let D : (Fin 1 → ℝ) × ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun z =>
    Matrix.of fun i j => M (z.1, (x, z.2)) (v i) j
  have hne : ∀ z, (D z).det ≠ 0 := by
    intro z h0
    obtain ⟨a, ha, ha0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have hsum : ∑ i, a i • M (z.1, (x, z.2)) (v i) = 0 := by
      ext j
      simpa [D, Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun ha0 j
    simp only [← map_smul] at hsum
    rw [← map_sum] at hsum
    have h3 := hMinj _ _ hsum
    rw [Fin.sum_univ_three] at h3
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_zero, mul_zero, add_zero, zero_add, smul_eq_mul, mul_one, Prod.fst_zero,
      Prod.snd_zero] at h4 h5
    have hli := Fintype.linearIndependent_iff.1 b.linearIndependent
      (fun i => ![a 0, a 1] (Fin.cast finrank_euclideanSpace_fin i)) (by
        rw [← (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).sum_comp,
          Fin.sum_univ_two]
        exact h4)
    refine ha (funext fun i => ?_)
    fin_cases i
    · exact hli (Fin.cast finrank_euclideanSpace_fin.symm 0)
    · exact hli (Fin.cast finrank_euclideanSpace_fin.symm 1)
    · exact h5
  have hDc : Continuous fun z => (D z).det := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    exact (PiLp.continuous_apply 2 _ j).comp (hMc.comp (continuous_fst.prodMk
      (continuous_bandVector (v := fun _ => ⟨x, (v i).1⟩) continuous_const continuous_snd
        (continuous_const (y := (v i).2)))))
  have hone : 0 < (D (fun _ => 1, (1 / 2 : ℝ))).det := by
    have hM1 : ∀ w, M (fun _ => 1, (x, (1 / 2 : ℝ))) w =
        (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 2) (𝓡 3) Ψ x w.1) +
          w.2 • (2 * r) • ∇ T (Ψ x) := fun w => by
      rw [hM]
      simp only [Real.smoothTransition.one, mul_one, congrFun hG1, comp_apply]
      refine congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a + _) ?_
      refine (congrArg (fun F : S × ℝ → EuclideanSpace ℝ (Fin 3) =>
        (show EuclideanSpace ℝ (Fin 3) from
          mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) F (x, (1 / 2 : ℝ)) w)) hG1).trans ?_
      refine (mfderiv_comp_apply _ (hΨ.mdifferentiableAt (by simp)) mdifferentiableAt_fst w).trans
        ?_
      rw [mfderiv_fst]
      rfl
    have e : D (fun _ => 1, (1 / 2 : ℝ)) = Matrix.diagonal ![1, 1, 2 * r] *
        Matrix.of (fun i j : Fin 3 => (![
          mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
          mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
          ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j) := by
      ext i j
      rw [Matrix.diagonal_mul]
      simp only [D, Matrix.of_apply, hM1]
      fin_cases i
      · simp [v]
        exact congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a j) (add_zero _)
      · simp [v]
        exact congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a j) (add_zero _)
      · simp [v]
        refine (congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a j)
          ((congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a + (2 * r) • ∇ T (Ψ x))
            (map_zero (mfderiv (𝓡 2) (𝓡 3) Ψ x))).trans (zero_add _))).trans ?_
        simp
    rw [e, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_pos (by simp [Fin.prod_univ_three, hr]) (hor x b hb)
  have hdet : 0 < (D (t₀, u₀)).det := by
    by_contra hle
    obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value
      (mem_univ (t₀, u₀)) (mem_univ ((fun _ => 1), (1 / 2 : ℝ))) hDc.continuousOn
      ⟨not_lt.1 hle, hone.le⟩
    exact hne z hz
  exact hdet

/-- Space over the coordinates of a level with a height. -/
theorem heightProjection_withHeight (q : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    heightProjection (withHeight 1 (planeCoords q, a)) = q := by
  ext i
  fin_cases i <;> simp [heightProjection, withHeight, planeCoords]

/-- The coordinates of a level with a height determine a vector. -/
theorem withHeight_heightProjection (v : (Fin 1 → ℝ) × (Fin 3 → ℝ)) :
    withHeight 1 (planeCoords (heightProjection v), v.2 2) = v := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    simp [heightProjection, withHeight, planeCoords]
  · fin_cases i <;> simp [heightProjection, withHeight, planeCoords]

omit [CompactSpace S] [IsManifold (𝓡 2) ∞ S] in
/-- The derivative of a family of points of space with a height, in coordinates. -/
theorem mfderiv_withHeight_planeCoords {G : S × ℝ → EuclideanSpace ℝ (Fin 3)} {h : ℝ → ℝ} {k : ℝ}
    {p : S × ℝ} (hG : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) G p)
    (hh : HasDerivAt h k p.2) (w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 3 → ℝ))
        (fun p => withHeight 1 (planeCoords (G p), h p.2)) p w =
      withHeight 1 (planeCoords (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) G p w), k * w.2) := by
  let L : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] (Fin 1 → ℝ) × (Fin 3 → ℝ) :=
    (withHeight 1).comp (planeCoords.prodMap (ContinuousLinearMap.id ℝ ℝ))
  have h2 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (h ∘ Prod.snd) p _ :=
    (hh.hasFDerivAt.hasMFDerivAt).comp p (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) p)
  have hK : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
      (fun p => (G p, h p.2)) p := hG.prodMk_space h2.mdifferentiableAt
  have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (τ : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] F),
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) (τ ∘ fun p => (G p, h p.2)) p w =
        τ (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
          (fun p => (G p, h p.2)) p w) := fun τ =>
    (mfderiv_comp_apply p τ.mdifferentiableAt hK w).trans (DFunLike.congr_fun τ.mfderiv_eq _)
  obtain ⟨z, hz⟩ : ∃ z : EuclideanSpace ℝ (Fin 3) × ℝ,
      z = mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
        (fun p => (G p, h p.2)) p w := ⟨_, rfl⟩
  have e1 : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) G p w = z.1 :=
    (key (ContinuousLinearMap.fst ℝ _ ℝ)).trans (congrArg Prod.fst hz.symm)
  have e2 : z.2 = k * w.2 := by
    refine ((key (ContinuousLinearMap.snd ℝ _ ℝ)).trans (congrArg Prod.snd hz.symm)).symm.trans ?_
    show mfderiv _ _ (h ∘ Prod.snd) p w = _
    rw [h2.mfderiv]
    exact mul_comm w.2 _
  refine ((key L).trans (congrArg L hz.symm)).trans ?_
  exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => withHeight 1 (planeCoords z.1, z.2))
    (Prod.ext e1.symm e2 : z = (_, _))

/-- **The band.** See the module's doc. -/
theorem exists_isBand_retimeGraph (hT : ContDiff ℝ ∞ T) (hr : 0 < r) (hrδ : 4 * r ≤ δ)
    (hΘ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Θ p.1 p.2)
    (hΘ0 : ∀ q, Θ 0 q = q) (hadd : ∀ s t q, Θ (s + t) q = Θ s (Θ t q))
    (hΘT : ∀ s q, |T q - c| < δ → |T q + s - c| < δ → T (Θ s q) = T q + s)
    (hreg : ∀ q, |T q - c| < δ → fderiv ℝ T q ≠ 0)
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Injective Ψ)
    (hΨd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) (hΨr : range Ψ = {q | T q = c})
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
    (f : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E))
    (hf : ∀ q, ∃ y : PositiveFrame φ, ∀ i,
      (⟨(f q).proj, (f q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨y.proj, y.vec i⟩)
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1)
    (hI : ∀ t, (I 2).a 0 (timePoint t) = c - r ∧ (I 2).b (Fin.last _) (timePoint t) = c + r)
    (hbtw : ∀ t q, |T q - c| < δ →
      ((I 0).b 0 (timePoint t) < q 1 ∧ q 1 < (I 0).a (Fin.last _) (timePoint t)) ∧
        (I 1).b 0 (timePoint t) < q 0 ∧ q 0 < (I 1).a (Fin.last _) (timePoint t)) :
    ∃ (J : (Fin 1 → ℝ) → S × ℝ → (Fin 1 → ℝ) × (Fin 3 → ℝ))
      (g : (Fin 1 → ℝ) × (S × ℝ) → X) (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)),
      IsBand φ o I J g A ∧ bandGraph J g A = retimeGraph T c I f ∧
      ∀ t (p : S × ℝ), p.2 ∈ Icc (0 : ℝ) 1 → J t p = withHeight 1
        (planeCoords (Θ ((1 - Real.smoothTransition (t 0)) * (r * (2 * p.2 - 1))) (Ψ p.1)),
          (1 - p.2) * (c - r) + p.2 * (c + r)) := by
  have hδ : 0 < δ := by linarith
  obtain ⟨G, ν, hG, hGi, hGinj, hGband, hdTG, hν, hν1, hTG, hGex, hG1, hGΘ, hGbdd⟩ :=
    exists_retimedCollar hT hr hrδ hΘ hΘ0 hadd hΘT hΨ hΨi hΨd hΨr
  obtain ⟨M, hM, hMbij, hdTM, hMc, hdet⟩ :=
    exists_retimedFrames hT hr hreg hΨ hor hG hGinj hGband hdTG hν hG1
  let st : (Fin 1 → ℝ) → ℝ := fun t => Real.smoothTransition (t 0)
  have hN : ∀ q, fderiv ℝ T q (∇ T q) = ‖∇ T q‖ ^ 2 := fun q => by
    rw [← real_inner_self_eq_norm_sq, gradient, InnerProductSpace.toDual_symm_apply]
  have hGt : ∀ t, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (G t) := fun t =>
    (hG.comp (contMDiff_const.prodMk contMDiff_id) :)
  let h : ℝ → ℝ := fun u => (1 - u) * (c - r) + u * (c + r)
  let J : (Fin 1 → ℝ) → S × ℝ → (Fin 1 → ℝ) × (Fin 3 → ℝ) := fun t p =>
    withHeight 1 (planeCoords (G t p), h p.2)
  have hdJ : ∀ t p (w : EuclideanSpace ℝ (Fin 2) × ℝ),
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 3 → ℝ)) (J t) p w =
        withHeight 1 (planeCoords (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G t) p w),
          2 * r * w.2) := fun t p w => by
    have hh : HasDerivAt h (2 * r) p.2 := by
      refine ((((hasDerivAt_id' p.2).const_sub 1).mul_const (c - r)).add
        ((hasDerivAt_id' p.2).mul_const (c + r))).congr_deriv ?_
      ring
    exact mfderiv_withHeight_planeCoords ((hGt t).mdifferentiableAt (by simp)) hh w
  let g : (Fin 1 → ℝ) × (S × ℝ) → X := fun q => (f (G q.1 q.2)).proj
  let A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q) := fun q =>
    (f (G q.1 q.2)).basis.repr.symm.toLinearEquiv.toLinearMap.comp (M q)
  have hbase : Continuous fun z : (Fin 1 → ℝ) × TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      G z.1 z.2.1 :=
    hG.continuous.comp (continuous_fst.prodMk ((FiberBundle.continuous_proj
      (EuclideanSpace ℝ (Fin 2) × ℝ) (TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) : S × ℝ → Type _)).comp
        continuous_snd))
  have hhs : ∀ t p, heightSpace 1 (familyPoint J (t, p)).toAmbient = G t p := fun t p =>
    heightProjection_withHeight (G t p) (h p.2)
  have hJeq : ∀ t p, p.2 ∈ Ioo (0 : ℝ) 1 →
      retimeEquation T c (familyPoint J (t, p)).toAmbient = 0 := fun t p hu => by
    show T (heightSpace 1 _) - _ = 0
    rw [hhs, show (familyPoint J (t, p)).toAmbient.2.1 2 = h p.2 from
      congrFun (withHeight_snd _ _) 2, show retimeStep (familyPoint J (t, p)).toAmbient = st t
      from rfl]
    simp only [h, st]
    linear_combination hTG t p hu
  have hdEq : ∀ t p (v : (Fin 1 → ℝ) × (Fin 3 → ℝ)),
      fderiv ℝ (retimeEquation T c) (familyPoint J (t, p)).toAmbient (v.1, v.2, 0) =
        fderiv ℝ T (G t p) (heightProjection v) - (1 - st t) * v.2 2 := fun t p v => by
    rw [fderiv_retimeEquation hT, hhs]
    rfl
  have hval : ∀ t p (q : EuclideanSpace ℝ (Fin 3)) (k : ℝ),
      retimeProjection T (familyPoint J (t, p)).toAmbient (withHeight 1 (planeCoords q, k)) =
        q + k • st t • ∇ T (G t p) := fun t p q k => by
    refine (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => a + b)
      (heightProjection_withHeight q k) ?_ : heightProjection _ + _ = _)
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply]
    rw [congrFun (withHeight_snd _ _) 2, hhs]
    rfl
  have hvalM : ∀ t p (w : EuclideanSpace ℝ (Fin 2) × ℝ),
      retimeProjection T (familyPoint J (t, p)).toAmbient
        (withHeight 1 (planeCoords (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G t) p w),
          2 * r * w.2)) = M (t, p) w := fun t p w => by
    refine (hval t p _ _).trans (Eq.trans ?_ (hM (t, p) w).symm)
    refine congrArg (fun a : EuclideanSpace ℝ (Fin 3) => _ + a) ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  refine ⟨J, g, A,
    { contMDiff := ?_
      injective := fun t p p' e => ?_
      mfderiv_injective := fun t p w w' e => ?_
      isBounded := ?_
      between := fun t p i hi => ?_
      height := fun t x u => ?_
      continuous_frame := continuous_repr_symm (f.continuous.comp hbase) hMc
      isBandFrame := fun q b hb => ?_ },
    Set.ext fun z => ⟨?_, ?_⟩, fun t p hu => ?_⟩
  · exact (withHeight 1).contMDiff.comp ((planeCoords.contMDiff.comp hG).prodMk_space
      ((((contDiff_const (c := (1 : ℝ))).sub contDiff_id).mul contDiff_const |>.add
        (contDiff_id.mul contDiff_const)).comp_contMDiff (contMDiff_snd.comp contMDiff_snd)))
  · have e1 := congrArg heightProjection e
    rw [heightProjection_withHeight, heightProjection_withHeight] at e1
    have e2 : h p.2 = h p'.2 := by
      have := congrFun (congrArg Prod.snd e) 2
      simpa [J, withHeight] using this
    have hu : p.2 = p'.2 := mul_left_cancel₀ (by positivity : 2 * r ≠ 0)
      (by simp only [h] at e2; linarith)
    exact hGi t p p' hu e1
  · have e1 := (hdJ t p w).symm.trans (e.trans (hdJ t p w'))
    have e2 := (heightProjection_withHeight _ _).symm.trans
      ((congrArg heightProjection e1).trans (heightProjection_withHeight _ _))
    have e3 : (2 * r) * w.2 = (2 * r) * w'.2 := by
      have := congrFun (congrArg Prod.snd e1) 2
      simpa [withHeight] using this
    have hk := mul_left_cancel₀ (by positivity : 2 * r ≠ 0) e3
    refine Prod.ext (sub_eq_zero.1 (hGinj t p _ ?_)) hk
    refine (congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G t) p)
      (Prod.ext rfl (sub_eq_zero.2 hk).symm : ((w.1 - w'.1, (0 : ℝ)) :
        EuclideanSpace ℝ (Fin 2) × ℝ) = (w.1 - w'.1, w.2 - w'.2))).trans ?_
    exact (map_sub (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G t) p) w w').trans (sub_eq_zero.2 e2)
  · convert hGbdd using 3
    rfl
  · obtain ⟨h0, h1⟩ := hbtw t _ (hGband t p)
    show _ < (withHeight 1 _).2 i ∧ (withHeight 1 _).2 i < _
    rw [withHeight_snd]
    fin_cases i
    · simpa [planeCoords] using h0
    · simpa [planeCoords] using h1
    · exact absurd hi (by simp)
  · rw [(hI t).1, (hI t).2]
    exact congrFun (withHeight_snd _ _) 2
  · -- the frames are positive
    obtain ⟨t₀, x, u₀⟩ := q
    obtain ⟨y, hy⟩ := hf (G t₀ (x, u₀))
    obtain ⟨y', hy'⟩ := y.exists_recombine (hdet t₀ x u₀ b hb)
    refine ⟨y', fun i => Eq.trans ?_ ((sum_smul_congr hy _).trans (hy' i))⟩
    refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _) ?_
    exact ((f (G t₀ (x, u₀))).basis.sum_repr_symm _).symm
  · rintro ⟨⟨t, p⟩, hu, w, rfl⟩
    refine ⟨familyPoint J (t, p), withHeight 1
      (planeCoords (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G t) p w), 2 * r * w.2), fun i => ?_,
      hJeq t p hu, ?_, ?_⟩
    · obtain ⟨h0, h1⟩ := hbtw t _ (hGband t p)
      fin_cases i
      · refine ⟨((I 0).lt 0 _).trans ?_, lt_trans ?_ ((I 0).lt (Fin.last _) _)⟩
        · exact lt_of_lt_of_eq h0.1 (congrFun (withHeight_snd (planeCoords (G t p)) (h p.2)) 0).symm
        · exact lt_of_eq_of_lt (congrFun (withHeight_snd (planeCoords (G t p)) (h p.2)) 0) h0.2
      · refine ⟨((I 1).lt 0 _).trans ?_, lt_trans ?_ ((I 1).lt (Fin.last _) _)⟩
        · exact lt_of_lt_of_eq h1.1 (congrFun (withHeight_snd (planeCoords (G t p)) (h p.2)) 1).symm
        · exact lt_of_eq_of_lt (congrFun (withHeight_snd (planeCoords (G t p)) (h p.2)) 1) h1.2
      · constructor
        · refine (hI t).1.trans_lt ?_
          refine lt_of_lt_of_eq ?_ (congrFun (withHeight_snd _ _) 2).symm
          show c - r < h p.2
          simp only [h]
          nlinarith [hu.1]
        · refine lt_of_lt_of_eq ?_ (hI t).2.symm
          refine (congrFun (withHeight_snd _ _) 2).trans_lt ?_
          show h p.2 < c + r
          simp only [h]
          nlinarith [hu.2]
    · refine (hdEq t p _).trans ((congrArg₂ (fun a b => fderiv ℝ T (G t p) a - (1 - st t) * b)
        (heightProjection_withHeight _ _) (congrFun (withHeight_snd _ _) 2)).trans ?_)
      rw [hdTG, hν1 t p.2 hu]
      simp [st]
      ring
    · refine Prod.ext (Prod.ext rfl (congrArg (extendZeroProd 1 3) (hdJ t p w))) ?_
      rw [hvalM, hhs]
      rfl
  · rintro ⟨x, v, hbox, heq, hdv, rfl⟩
    let t : Fin 1 → ℝ := fun i => x.2.2.1 i.succ
    have ht : timePoint t = x.2.2 := timePoint_tail x.2.2
    let q := heightSpace 1 x.toAmbient
    have hq : T q - c = (1 - st t) * (x.2.1 2 - c) := by
      have : T q - ((1 - st t) * x.2.1 2 + st t * c) = 0 := heq
      linarith
    obtain ⟨h2a, h2b⟩ := hbox 2
    have h2a' : c - r < x.2.1 2 := ((congrArg _ ht).symm.trans (hI t).1).symm.trans_lt h2a
    have h2b' : x.2.1 2 < c + r := h2b.trans_eq ((congrArg _ ht).symm.trans (hI t).2)
    let u : ℝ := (x.2.1 2 - (c - r)) / (2 * r)
    have hu : u ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    have hu2 : r * (2 * u - 1) = x.2.1 2 - c := by
      simp only [u]
      field_simp
      ring
    obtain ⟨y, hGq⟩ := hGex t u hu q (by rw [hq, hu2])
    have hx : familyPoint J (t, (y, u)) = x := by
      have e : J t (y, u) = (x.1, x.2.1) := by
        refine Eq.trans ?_ (withHeight_heightProjection (x.1, x.2.1))
        show withHeight 1 (planeCoords (G t (y, u)), h u) =
          withHeight 1 (planeCoords q, x.2.1 2)
        rw [hGq, show h u = x.2.1 2 by simp only [h, u]; field_simp; ring]
      exact Prod.ext (congrArg Prod.fst e :) (Prod.ext (congrArg Prod.snd e :) ht)
    rw [← hx, hdEq] at hdv
    obtain ⟨w, hw⟩ := (hMbij (t, (y, u))).2 (heightProjection v + v.2 2 • st t • ∇ T (G t (y, u)))
    have hwk : 2 * r * w.2 = v.2 2 := by
      have e' := congrArg (fderiv ℝ T (G t (y, u))) hw
      rw [map_add, map_smul, map_smul, hN, smul_eq_mul, smul_eq_mul] at e'
      have e := (hdTM (t, (y, u)) w).symm.trans e'
      simp only at e
      rw [hν1 t u hu] at e
      have hne : (1 - st t) + st t * ‖∇ T (G t (y, u))‖ ^ 2 ≠ 0 := by
        have h1 : ∇ T (G t (y, u)) ≠ 0 := fun h0 => hreg _ (hGband t (y, u)) (by
          rw [gradient] at h0
          exact (InnerProductSpace.toDual ℝ
            (EuclideanSpace ℝ (Fin 3))).symm.map_eq_zero_iff.1 h0)
        have h2 := hν t u (‖∇ T (G t (y, u))‖ ^ 2) (by positivity)
        rw [hν1 t u hu] at h2
        exact ne_of_gt (pos_of_mul_pos_right (a := 2 * r)
          (h2.trans_eq (by simp only [st]; ring)) (by linarith))
      refine mul_right_cancel₀ hne ?_
      linear_combination e + hdv
    have hwp : (show EuclideanSpace ℝ (Fin 3) from
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G t) (y, u) w) = heightProjection v := by
      have e := (hM (t, (y, u)) w).symm.trans hw
      rw [smul_smul, smul_smul, show w.2 * (2 * r * st t) = v.2 2 * st t by rw [← hwk]; ring] at e
      exact add_right_cancel e
    have hv : withHeight 1 (planeCoords (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (G t) (y, u) w),
        2 * r * w.2) = v := by
      rw [hwk]
      exact (congrArg (fun a => withHeight 1 (planeCoords a, v.2 2)) hwp).trans
        (withHeight_heightProjection v)
    refine ⟨(t, (y, u)), hu, w, Prod.ext (Prod.ext (congrArg Total.toInf hx)
      (congrArg (extendZeroProd 1 3) ((hdJ t (y, u) w).trans hv))) ?_⟩
    rw [← hx, ← hv, hvalM, hhs]
    rfl
  · exact congrArg (fun a => withHeight 1 (planeCoords a, h p.2)) (hGΘ t p hu)

end FusionFieldTheory.Handles.Tower
