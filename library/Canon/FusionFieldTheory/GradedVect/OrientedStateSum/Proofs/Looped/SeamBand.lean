/-
The middle of a moving collar as a band.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.FrameMaps

/-!
# The middle of a moving collar as a band

Let a manifold move by a family of embeddings with linear maps of the tangent spaces to the
fibres that give a graph, let a surface be collared in it, and let the height on the middle two
thirds of the collar be a positive multiple of the coordinate of the collar.  A simplex of the
points of that middle in boxes that are strictly wider in the first two directions and symmetric
round the height zero in the last one is a band over the surface: the line is run affinely over
the height, and outside the unit interval the coordinate of the collar is squeezed back into the
middle while the height goes on affinely.

## Main results

* `FusionFieldTheory.exists_isBand_collar`: **the band.**
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- A smooth map of the line into the middle two thirds of `[-1, 1]` that fixes its middle half. -/
theorem exists_middle_squeeze :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ w, abs (κ w) < 2 / 3) ∧ ∀ w, abs w ≤ 1 / 2 → κ w = w := by
  refine ⟨fun w => w * Real.smoothTransition (4 - 12 * w ^ 2),
    contDiff_id.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))), fun w => ?_, fun w hw => ?_⟩
  · rcases lt_or_ge (abs w) (2 / 3) with hw | hw
    · refine lt_of_le_of_lt ?_ hw
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)
    · have : 4 - 12 * w ^ 2 ≤ 0 := by nlinarith [sq_abs w]
      simp [Real.smoothTransition.zero_of_nonpos this]
  · have : 1 ≤ 4 - 12 * w ^ 2 := by nlinarith [sq_abs w, abs_nonneg w]
    simp [Real.smoothTransition.one_of_one_le this]

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {φ : Q → OrthonormalFrameB 3 E}
  {S : Type} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {oM : Manifold.Orientation (𝓡∂ 3) M} {R l : ℕ}

omit [TopologicalSpace Q] in
/-- **The band.** See the module's doc. -/
theorem exists_isBand_collar {β : ℝ × S → M}
    (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ β) (hβi : Function.Injective β)
    (hβo : ∀ (p : ℝ × S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p.2)),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun p.2 →
      ∃ c : Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) (β p)),
        (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oM.toFun (β p) ∧
        c 0 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p ((0 : ℝ), b 0) ∧
        c 1 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p ((0 : ℝ), b 1) ∧
        c 2 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β p
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))))
    {J : (Fin l → ℝ) → M → (Fin R → ℝ) × (Fin 3 → ℝ)}
    (hJ : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞
      (fun p : (Fin l → ℝ) × M => J p.1 p.2))
    (hJi : ∀ t, Function.Injective (J t))
    (hJd : ∀ t m, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J t) m))
    (hJb : Bornology.IsBounded (range fun p : (Fin l → ℝ) × M => (J p.1 p.2).1))
    {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋l⦌}
    {g : (Fin l → ℝ) × M → X} {A : ∀ q, EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E (g q)}
    (hA : IsFamilyFrames φ oM σ.1.1 (σ.1.2 0) J g A)
    {h k : (Fin l → ℝ) → ℝ} (hk : ContDiff ℝ ∞ k)
    (hheight : ∀ t (u : ℝ) (y : S), |u| < 2 / 3 → (J t (β (u, y))).2 2 = k t * u)
    (ha : ∀ t, (σ.1.1 2).a 0 (timePoint t) = -h t)
    (hb : ∀ t, (σ.1.1 2).b (Fin.last _) (timePoint t) = h t) (hhk : ∀ t, h t ≤ k t / 2)
    (hside : ∀ t m, ∀ i : Fin 3, (i : ℕ) < 2 →
      (σ.1.1 i).b 0 (timePoint t) < (J t m).2 i ∧
        (J t m).2 i < (σ.1.1 i).a (Fin.last _) (timePoint t))
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (σ.1.2 0) =
      (fun p => (familyPoint (fun t q => J t (β q)) p).toInf) ''
        {p | abs p.2.1 < 2 / 3 ∧
          (familyPoint (fun t q => J t (β q)) p).2 ∈ boxFamily σ.1.1}) :
    ∃ (J' : (Fin l → ℝ) → S × ℝ → (Fin R → ℝ) × (Fin 3 → ℝ))
      (g' : (Fin l → ℝ) × (S × ℝ) → X)
      (A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' q)),
      IsBand φ o σ.1.1 J' g' A' ∧ σ.1.2 0 = bandGraph J' g' A' ∧
      ∀ t, ∀ p : S × ℝ, p.2 ∈ Icc (0 : ℝ) 1 →
        J' t p = J t (β (h t / k t * (2 * p.2 - 1), p.1)) := by
  let B : S × ℝ → M := fun q => β (q.2, q.1)
  have hh0 : ∀ t, 0 < h t := fun t => by
    have := ((σ.1.1 2).lt 0 (timePoint t)).trans_le
      ((σ.1.1 2).b_mono _ _ (Fin.le_last _) _)
    rw [ha, hb] at this
    linarith
  have hk0 : ∀ t, 0 < k t := fun t => by linarith [hh0 t, hhk t]
  have hh : ContDiff ℝ ∞ h := by
    obtain ⟨G, hG, hG'⟩ := (σ.1.1 2).smooth_b (Fin.last _)
    rw [show h = G ∘ fun t => (timePoint t).1 from
      funext fun t => (hb t).symm.trans (hG' _).symm]
    exact hG.comp contDiff_timePoint
  let c : (Fin l → ℝ) → ℝ := fun t => h t / k t
  have hc : ContDiff ℝ ∞ c := hh.div hk fun t => (hk0 t).ne'
  have hc0 : ∀ t, 0 < c t := fun t => div_pos (hh0 t) (hk0 t)
  -- the coordinate of the collar, squeezed into the middle
  obtain ⟨κ, hκ, hκlt, hκid⟩ := exists_middle_squeeze
  let w : (Fin l → ℝ) → ℝ → ℝ := fun t v => κ (c t * (2 * v - 1))
  let e : (Fin l → ℝ) → ℝ → ℝ := fun t v => h t * (2 * v - 1) - k t * w t v
  have hw : ContDiff ℝ ∞ fun z : (Fin l → ℝ) × ℝ => w z.1 z.2 :=
    hκ.comp ((hc.comp contDiff_fst).mul ((contDiff_const.mul contDiff_snd).sub contDiff_const))
  have he : ContDiff ℝ ∞ fun z : (Fin l → ℝ) × ℝ => e z.1 z.2 :=
    ((hh.comp contDiff_fst).mul ((contDiff_const.mul contDiff_snd).sub contDiff_const)).sub
      ((hk.comp contDiff_fst).mul hw)
  have hclt : ∀ t, ∀ v ∈ Icc (0 : ℝ) 1, abs (c t * (2 * v - 1)) ≤ 1 / 2 := fun t v hv => by
    rw [abs_mul, abs_of_pos (hc0 t)]
    refine (mul_le_of_le_one_right (hc0 t).le
      (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)).trans ?_
    rw [div_le_iff₀ (hk0 t)]
    linarith [hhk t]
  have hwI : ∀ t, ∀ v ∈ Icc (0 : ℝ) 1, w t v = c t * (2 * v - 1) := fun t v hv =>
    hκid _ (hclt t v hv)
  have heI : ∀ t, ∀ v ∈ Icc (0 : ℝ) 1, e t v = 0 := fun t v hv => by
    have := hk0 t
    simp only [e, hwI t v hv, c]
    field_simp
    ring
  let ι : ℝ →L[ℝ] (Fin R → ℝ) × (Fin 3 → ℝ) :=
    (ContinuousLinearMap.inr ℝ _ _).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 2)
  have hι : ∀ a, (ι a).1 = 0 ∧ (ι a).2 2 = a ∧ ∀ i : Fin 3, (i : ℕ) < 2 → (ι a).2 i = 0 :=
    fun a => ⟨rfl, by simp [ι], fun i hi => by
      have : i ≠ 2 := fun h => absurd hi (by simp [h])
      simp [ι, this]⟩
  let J' : (Fin l → ℝ) → S × ℝ → (Fin R → ℝ) × (Fin 3 → ℝ) := fun t p =>
    J t (B (p.1, w t p.2)) + ι (e t p.2)
  have hJ'I : ∀ t, ∀ p : S × ℝ, p.2 ∈ Icc (0 : ℝ) 1 →
      J' t p = J t (β (h t / k t * (2 * p.2 - 1), p.1)) := fun t p hp => by
    show J t (B (p.1, w t p.2)) + ι (e t p.2) = _
    rw [heI t _ hp, map_zero, add_zero, hwI t _ hp]
  have hheight' : ∀ t (p : S × ℝ), (J' t p).2 2 = h t * (2 * p.2 - 1) := fun t p => by
    show (J t (B (p.1, w t p.2))).2 2 + (ι (e t p.2)).2 2 = _
    rw [(hι _).2.1, hheight t _ _ (hκlt _)]
    ring
  have hside' : ∀ t (p : S × ℝ) (i : Fin 3), (i : ℕ) < 2 →
      (J' t p).2 i = (J t (B (p.1, w t p.2))).2 i := fun t p i hi => by
    show _ + (ι (e t p.2)).2 i = _
    rw [(hι _).2.2 i hi, add_zero]
  -- smoothness and differentials
  have hB : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ B :=
    hβ.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hdB : ∀ (q : S × ℝ) (v : EuclideanSpace ℝ (Fin 2) × ℝ),
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) B q v =
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β (q.2, q.1) (v.2, v.1) := fun q v => by
    exact congrArg (fun F => F v) ((hβ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      ((hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) q).prodMk
        (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) q))).mfderiv
  have hBd : ∀ q, Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) B q) := fun q v v' h => by
    have := ((hβ (q.2, q.1)).mfderivToContinuousLinearEquiv (by simp)).injective
      ((hdB q v).symm.trans (h.trans (hdB q v')))
    exact Prod.ext (congrArg Prod.snd this :) (congrArg Prod.fst this :)
  have hJt : ∀ t, ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ (J t) := fun t =>
    (hJ.comp (contMDiff_const.prodMk contMDiff_id) :)
  have hvpair : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
      𝓘(ℝ, (Fin l → ℝ) × ℝ) ∞ fun q : (Fin l → ℝ) × (S × ℝ) => (q.1, q.2.2) :=
    contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)
  have hJ' : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
      𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ (fun q : (Fin l → ℝ) × (S × ℝ) => J' q.1 q.2) :=
    (hJ.comp (contMDiff_fst.prodMk (hB.comp ((contMDiff_fst.comp contMDiff_snd).prodMk
      (hw.comp_contMDiff hvpair))))).add (ι.contDiff.comp_contMDiff (he.comp_contMDiff hvpair))
  have hJ't : ∀ t, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ (J' t) :=
    fun t => (hJ'.comp (contMDiff_const.prodMk contMDiff_id) :)
  have hd0 : ∀ t (p : S × ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J' t) p (v, (0 : ℝ)) =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J t) (B (p.1, w t p.2))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) B (p.1, w t p.2) (v, (0 : ℝ))) := fun t p v => by
    refine ((mfderiv_prod_eq_add_apply ((hJ't t).mdifferentiableAt (by simp))).trans
      ((congrArg (_ + ·) (map_zero _)).trans (add_zero _))).trans ?_
    have h1 := (((hasFDerivAt_id (J t (B (p.1, w t p.2)))).add_const
      (ι (e t p.2))).hasMFDerivAt.comp p.1
      ((((hJt t).mdifferentiableAt (by simp)).hasMFDerivAt.comp p.1
        (((hB.mdifferentiableAt (by simp)).hasMFDerivAt.comp p.1
          ((hasMFDerivAt_id (I := 𝓡 2) p.1).prodMk
            (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (w t p.2) p.1))))))).mfderiv
    exact congrArg (fun F => F v) h1
  have hd1 : ∀ t (p : S × ℝ), p.2 ∈ Ioo (0 : ℝ) 1 → ∀ v,
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J' t) p v =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J t) (B (p.1, w t p.2))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) B (p.1, w t p.2) (scaleLine (2 * c t) v)) := by
    intro t p hp v
    let ν : ℝ → ℝ := fun u => c t * (2 * u - 1)
    have hν : HasFDerivAt ν ((2 * c t) • ContinuousLinearMap.id ℝ ℝ) p.2 := by
      refine hasFDerivAt_iff_hasDerivAt.2 ?_
      refine ((((hasDerivAt_id' p.2).const_mul 2).sub_const 1).const_mul (c t)).congr_deriv ?_
      simp
      ring
    have hmap := (hasMFDerivAt_id (I := 𝓡 2) p.1).prodMap hν.hasMFDerivAt
    rw [mfderiv_id, mfderiv_eq_fderiv, hν.fderiv] at hmap
    have e1 : J' t =ᶠ[nhds p] fun z => J t (B (Prod.map id ν z)) := by
      filter_upwards [(continuous_snd.isOpen_preimage _ isOpen_Ioo).mem_nhds hp] with z hz
      exact hJ'I t z (Ioo_subset_Icc_self hz)
    have hwp : (p.1, w t p.2) = Prod.map id ν p :=
      Prod.ext rfl (hwI t _ (Ioo_subset_Icc_self hp))
    rw [e1.mfderiv_eq, hwp]
    exact congrArg (fun F => F v) (((hJt t).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      ((hB.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hmap)).mfderiv
  have hinj : ∀ t, Function.Injective (J' t) := fun t p p' hpp' => by
    have h2 : p.2 = p'.2 := by
      have := congrArg (fun z => z.2 2) hpp'
      rw [hheight', hheight'] at this
      have := mul_left_cancel₀ (hh0 t).ne' this
      linarith
    have h3 : J t (B (p.1, w t p.2)) = J t (B (p'.1, w t p.2)) := by
      have h4 : J t (B (p.1, w t p.2)) + ι (e t p.2) =
          J t (B (p'.1, w t p'.2)) + ι (e t p'.2) := hpp'
      rw [← h2] at h4
      exact add_right_cancel h4
    exact Prod.ext (congrArg Prod.snd (hβi (hJi t h3)) :) h2
  have hd : ∀ t p, Function.Injective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J' t) p) := by
    intro t p
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    let ρ : (Fin R → ℝ) × (Fin 3 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.snd ℝ _ _)
    have hρ : ρ ∘ J' t = (fun u : ℝ => h t * (2 * u - 1)) ∘ Prod.snd :=
      funext fun z => hheight' t z
    have hu : HasFDerivAt (fun u : ℝ => h t * (2 * u - 1))
        ((2 * h t) • ContinuousLinearMap.id ℝ ℝ) p.2 := by
      refine hasFDerivAt_iff_hasDerivAt.2 ?_
      refine ((((hasDerivAt_id' p.2).const_mul 2).sub_const 1).const_mul (h t)).congr_deriv ?_
      simp
      ring
    have h2 : v.2 = 0 := by
      have h3 := Manifold.mfderiv_clm_comp_apply ρ ((hJ't t).mdifferentiableAt (by simp) (x := p)) v
      have h4 := h3.trans ((congrArg ρ hv).trans (map_zero ρ))
      rw [hρ, (hu.hasMFDerivAt.comp p
        (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) p)).mfderiv] at h4
      exact (mul_eq_zero.1 h4).resolve_left (mul_pos two_pos (hh0 t)).ne'
    have h1 : v = (v.1, 0) := Prod.ext rfl h2
    rw [h1, hd0] at hv
    have := (injective_iff_map_eq_zero _).1 (hBd _) _
      ((injective_iff_map_eq_zero _).1 (hJd t _) _ hv)
    exact Prod.ext (congrArg Prod.fst this :) h2
  -- the frames
  let g' : (Fin l → ℝ) × (S × ℝ) → X := fun q => g (q.1, B (q.2.1, w q.1 q.2.2))
  let A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' q) := fun q =>
    ((A (q.1, B (q.2.1, w q.1 q.2.2))).comp
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) B (q.2.1, w q.1 q.2.2)).toLinearMap).comp
        (scaleLine (2 * c q.1))
  have hA' : Continuous fun z : (Fin l → ℝ) × TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g' (z.1, z.2.1)) (A' (z.1, z.2.1) z.2.2) :=
    hA.1.comp (continuous_fst.prodMk ((hB.continuous_tangentMap (by simp)).comp
      (continuous_bandVector (continuous_surfaceVector.comp continuous_snd)
        (hw.continuous.comp (continuous_fst.prodMk
          (continuous_snd.comp ((FiberBundle.continuous_proj _ _).comp continuous_snd))))
        ((continuous_const.mul (hc.continuous.comp continuous_fst)).mul
          (continuous_lineVector.comp continuous_snd)))))
  have hframe : ∀ q, IsBandFrame φ o q.2.1 (A' q) := by
    intro q
    refine IsBandFrame.scaleLine (fun b hb => ?_) (mul_pos two_pos (hc0 q.1))
    obtain ⟨c', hco, hc'0, hc'1, hc'2⟩ := hβo (w q.1 q.2.2, q.2.1)
      (b.reindex (finCongr finrank_euclideanSpace_fin)) (by
        rw [← hb]
        congr 1
        ext i
        simp)
    obtain ⟨y, hy⟩ := hA.2.1 q.1 _ c' hco
    refine ⟨y, fun i => (congrArg (TotalSpace.mk _)
      (congrArg (A (q.1, B (q.2.1, w q.1 q.2.2))) ?_)).trans (hy i)⟩
    refine (hdB _ _).trans ?_
    fin_cases i
    · exact (hc'0.trans (by rw [Basis.reindex_apply]; rfl)).symm
    · exact (hc'1.trans (by rw [Basis.reindex_apply]; rfl)).symm
    · exact hc'2.symm
  have hband : IsBand φ o σ.1.1 J' g' A' :=
    { contMDiff := hJ'
      injective := hinj
      mfderiv_injective := hd
      isBounded := hJb.subset (range_subset_iff.2 fun q =>
        ⟨(q.1, B (q.2.1, w q.1 q.2.2)), by
          show (J q.1 _).1 = (J q.1 _).1 + (ι _).1
          rw [(hι _).1, add_zero]⟩)
      between := fun t p i hi => by rw [hside' t p i hi]; exact hside t _ i hi
      height := fun t y u => by
        rw [hheight', ha, hb]
        ring
      continuous_frame := hA'
      isBandFrame := hframe }
  -- the graph
  obtain ⟨τ, -, hτG, -⟩ := hband.exists_simplex
  have hbox : ∀ t (p : S × ℝ), p.2 ∈ Ioo (0 : ℝ) 1 →
      (familyPoint J (t, B (p.1, w t p.2))).2 ∈ boxFamily σ.1.1 := by
    intro t p hp i
    by_cases hi : i = 2
    · subst hi
      change (σ.1.1 2).a 0 (timePoint t) < (J t (B _)).2 2 ∧
        (J t (B _)).2 2 < (σ.1.1 2).b (Fin.last _) (timePoint t)
      rw [ha, hb, hheight t _ _ (hκlt _), show κ (c t * (2 * p.2 - 1)) = c t * (2 * p.2 - 1) from
        hwI t _ (Ioo_subset_Icc_self hp), ← mul_assoc, mul_div_cancel₀ _ (hk0 t).ne']
      constructor <;> nlinarith [hh0 t, hp.1, hp.2]
    · have hi' : (i : ℕ) < 2 := by
        have := i.2
        have : (i : ℕ) ≠ 2 := fun h => hi (Fin.ext h)
        omega
      exact ⟨((σ.1.1 i).lt 0 _).trans (hside t _ i hi').1,
        (hside t _ i hi').2.trans ((σ.1.1 i).lt (Fin.last _) _)⟩
  have hpoint : ∀ t (p : S × ℝ), p.2 ∈ Ioo (0 : ℝ) 1 →
      familyPoint J' (t, p) = familyPoint J (t, B (p.1, w t p.2)) := fun t p hp => by
    have : J' t p = J t (B (p.1, w t p.2)) := by
      show _ + ι _ = _
      rw [heI t _ (Ioo_subset_Icc_self hp), map_zero, add_zero]
    simp [familyPoint, this]
  have hsupp' : GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (bandGraph J' g' A') =
      GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (σ.1.2 0) := by
    rw [hsupp]
    ext z
    constructor
    · rintro ⟨_, ⟨⟨t, p⟩, hp, v, rfl⟩, rfl⟩
      exact ⟨(t, (w t p.2, p.1)), ⟨hκlt _, hbox t p hp⟩, congrArg Total.toInf (hpoint t p hp).symm⟩
    · rintro ⟨⟨t, u, y⟩, ⟨hu, hz⟩, rfl⟩
      have hz2 := hz 2
      change (σ.1.1 2).a 0 (timePoint t) < (J t (β _)).2 2 ∧
        (J t (β _)).2 2 < (σ.1.1 2).b (Fin.last _) (timePoint t) at hz2
      rw [ha, hb, hheight t u y hu] at hz2
      let v : ℝ := (1 + k t * u / h t) / 2
      have hlt : |k t * u / h t| < 1 := by
        rw [abs_div, abs_of_pos (hh0 t), div_lt_one (hh0 t)]
        exact abs_lt.2 hz2
      have hv : v ∈ Ioo (0 : ℝ) 1 :=
        ⟨by simp only [v]; linarith [(abs_lt.1 hlt).1],
          by simp only [v]; linarith [(abs_lt.1 hlt).2]⟩
      have hwv : w t v = u := by
        rw [hwI t v (Ioo_subset_Icc_self hv)]
        have := hk0 t
        have := hh0 t
        simp only [v, c]
        field_simp
        ring
      refine ⟨_, ⟨(t, (y, v)), hv, 0, rfl⟩, congrArg Total.toInf ((hpoint t (y, v) hv).trans ?_)⟩
      show familyPoint J (t, B (y, w t v)) = _
      rw [hwv]
      rfl
  let b₃ : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    Module.finBasisOfFinrankEq ℝ _ (by simp)
  refine ⟨J', g', A', hband, ?_, hJ'I⟩
  rw [← hτG]
  refine (graph_eq_of_forall_mem τ σ (by rw [hτG]; exact hsupp') fun z hz => ?_).symm
  rw [hτG] at hz
  obtain ⟨_, ⟨⟨t, p⟩, hp, v, rfl⟩, rfl⟩ := hz
  let G : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] (ℕ → ℝ) × (Fin 3 → ℝ) :=
    (extendZeroProd R 3).comp
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J' t) p).toLinearMap
  refine ⟨fun i => G (b₃ i), b₃.linearIndependent.map' G (LinearMap.ker_eq_bot.2
    ((extendZeroProd_injective R 3).comp (hd t p))),
    fun i => ⟨⟨g' (t, p), A' (t, p) (b₃ i)⟩, ?_, ?_⟩⟩
  · rw [hτG]
    exact ⟨(t, p), hp, b₃ i, rfl⟩
  · have h1 := hA.2.2 t _ (hbox t p hp)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) B (p.1, w t p.2) (scaleLine (2 * c t) (b₃ i)))
    have e : ((familyPoint J (t, B (p.1, w t p.2))).toInf, extendZeroProd R 3
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J t) (B (p.1, w t p.2))
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) B (p.1, w t p.2)
              (scaleLine (2 * c t) (b₃ i))))) =
        ((familyPoint J' (t, p)).toInf, G (b₃ i)) :=
      Prod.ext (congrArg Total.toInf (hpoint t p hp).symm)
        (congrArg (extendZeroProd R 3) (hd1 t p hp (b₃ i)).symm)
    exact (congrArg (fun u => (u, (⟨g' (t, p), A' (t, p) (b₃ i)⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 3)) E))) e).subst
        (motive := fun z => z ∈ σ.1.2 0) h1

end FusionFieldTheory
