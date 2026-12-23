/-
The pairs of points of the torus with a long neck as a disc times the torus.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PairParam

/-!
# The chart of the pairs of a long neck

The map of the pairs is a diffeomorphism of the pairs off the small disc with sum in an open set
`C` off the centre onto the unit disc times `C`.  On the pairs with a point `l / ζ` deep in the
neck, so `r / 2 ≤ ‖ζ‖`, it is the blend, and off the band of the cut-off its derivative commutes
with `i`.

## Main results

* `FloerAnalysis.PairBlend.IsPairChart`: the properties of the chart.
* `FloerAnalysis.PairBlend.exists_isPairChart`: the chart exists.
* `FloerAnalysis.PairBlend.bijective_mfderiv_torusBlend`: the derivative of the blend is
  bijective.
-/

open Filter Topology Set Metric Complex HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.PairBlend

open FloerAnalysis.Stab FloerAnalysis.PairFunction

/-- The plane times the plane over the plane times the torus has the identity as derivative. -/
theorem hasMFDerivAt_prod_centredProj (z : ℂ × ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun q : ℂ × ℂ => (q.1, centredProj q.2)) z
      (ContinuousLinearMap.id ℝ (ℂ × ℂ)) :=
  ((((ContinuousLinearMap.fst ℝ ℂ ℂ).hasMFDerivAt).prodMk
    ((hasMFDerivAt_centredProj z.2).comp z ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasMFDerivAt))
      )).congr_mfderiv (by ext v <;> rfl)

/-- It is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_prod_centredProj (z : ℂ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : ℂ × ℂ => (q.1, centredProj q.2)) z :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun q => ((ContinuousLinearMap.fst ℝ ℂ ℂ).contMDiff.contMDiffAt).prodMk
      (contMDiff_centredProj.contMDiffAt.comp q
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).contMDiff.contMDiffAt)))
    (by rw [(hasMFDerivAt_prod_centredProj z).mfderiv]; exact Function.bijective_id)

/-- The properties of the chart of the pairs of a long neck of size `l` with cut-off at `r`, over
the open set `C`. -/
structure IsPairChart (l r : ℝ) (β : ℂ → ℝ) (C : Set AngleTorus)
    (e : OpenPartialHomeomorph (SymmetricProductSpace AngleTorus (1 + 1)) (ℂ × AngleTorus)) :
    Prop where
  /-- It is defined on the pairs off the small disc with sum in `C`. -/
  source_eq : e.source = neckPairs l β C
  /-- Its image is the disc times `C`. -/
  target_eq : e.target = ball (0 : ℂ) 1 ×ˢ C
  /-- It is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin (1 + 1) → ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ e e.source
  /-- Its inverse is smooth. -/
  contMDiffOn_symm :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (1 + 1) → ℂ) ∞ e.symm e.target
  /-- On the pairs with a point deep in the neck it is the blend. -/
  apply_blend : ∀ (ζ : ℂ) (y : AngleTorus), r / 2 ≤ ‖ζ‖ → ‖ζ‖ < 1 → (torusBlend l β (ζ, y)).2 ∈ C →
    SymmetricProductSpace.mk ![centredProj ((l : ℂ) / ζ), y] ∈ e.source ∧
      e (SymmetricProductSpace.mk ![centredProj ((l : ℂ) / ζ), y]) = torusBlend l β (ζ, y)
  /-- Its second component is the sum. -/
  snd_eq : ∀ P ∈ e.source, (e P).2 = squeezeSum l β P
  /-- Off the band its derivative commutes with `i`. -/
  smul_I : ∀ P ∈ e.source, ¬HasBandPoint l r P → ∀ v : Fin (1 + 1) → ℂ,
    (show ℂ × ℂ from mfderiv 𝓘(ℝ, Fin (1 + 1) → ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) e P (I • v)) =
      I • (show ℂ × ℂ from mfderiv 𝓘(ℝ, Fin (1 + 1) → ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) e P v)

variable {B ε M l r : ℝ} {β : ℂ → ℝ} (h : IsPairScale B ε M l r β) {C : Set AngleTorus}
  (hCo : IsOpen C) (hC : ∀ y ∈ C, centredLift y ∈ offLattice torusPeriods 2)
include h hC

/-- A point deep in the neck and a point with the blended sum in `C` form a pair of the domain,
where the map is the blend. -/
theorem pairMap_deep {ζ : ℂ} {y : AngleTorus} (hr : r / 2 ≤ ‖ζ‖) (h1 : ‖ζ‖ < 1)
    (hy : (torusBlend l β (ζ, y)).2 ∈ C) :
    SymmetricProductSpace.mk ![centredProj ((l : ℂ) / ζ), y] ∈ neckPairs l β C ∧
      pairMap l ε β (SymmetricProductSpace.mk ![centredProj ((l : ℂ) / ζ), y]) =
        torusBlend l β (ζ, y) := by
  have hζ : 0 < ‖ζ‖ := (half_pos h.r_pos).trans_le hr
  have hη : ‖(l : ℂ) / ζ‖ = l / ‖ζ‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le]
  have hsmall : ‖(l : ℂ) / ζ‖ ≤ ε / 2 := by
    rw [hη]
    refine le_trans (div_le_div_of_nonneg_left h.pos.le (half_pos h.r_pos) hr) ?_
    rw [div_div_eq_mul_div, mul_div_right_comm]
    linarith [h.div_le]
  have hlift : centredLift (centredProj ((l : ℂ) / ζ)) = (l : ℂ) / ζ := centredLift_centredProj
    (by linarith [h.range.le_quarter, Real.pi_gt_three, h.range.pos])
  have hl : l < ‖(l : ℂ) / ζ‖ := by
    rw [hη, lt_div_iff₀ hζ]
    nlinarith [h.pos]
  have hinv : (l : ℂ) / ((l : ℂ) / ζ) = ζ :=
    div_div_cancel₀ (Complex.ofReal_ne_zero.2 h.pos.ne')
  set e := centredLift y with he
  set s := (β ζ : ℂ) * ((l : ℂ) / ζ) with hs
  have hblend : (torusBlend l β (ζ, y)).2 = centredProj (e + s) := rfl
  have hsn : ‖s‖ ≤ ε / 2 := by
    rw [hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.cutoff.mem_Icc _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.cutoff.mem_Icc _).2).trans hsmall
  have hbig : 3 / 2 ≤ ‖e‖ := by
    have h2 := mem_offLattice.1 (mem_offLattice_of_proj_mem hC (hblend ▸ hy)) 0 (zero_mem _)
    rw [sub_zero] at h2
    linarith [norm_add_le e s, h.range.le_quarter]
  have hsum : squeezeSum l β (SymmetricProductSpace.mk ![centredProj ((l : ℂ) / ζ), y]) ∈ C := by
    rw [squeezeSum, torusSum_mk_centredProj (π' := fun z => centredProj (squeezeLift l β z))
      (p := ![centredProj ((l : ℂ) / ζ), y])
      (η := fun k => squeezeLift l β (![centredProj ((l : ℂ) / ζ), y] k)) fun k => rfl,
      Fin.sum_univ_two]
    have h1 : squeezeLift l β y = e :=
      squeezeLift_of_le h (by linarith [h.div_le, h.range.le_quarter, h.range.pos])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h1, squeezeLift, hlift, hinv, ← hs, add_comm, ← hblend]
    exact hy
  have hp : SymmetricProductSpace.mk ![centredProj ((l : ℂ) / ζ), y] ∈ neckPairs l β C := by
    refine ⟨fun z hz => ?_, hsum⟩
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hz
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · simpa [hlift] using hl
    · show l < ‖e‖
      linarith [h.lt_small, h.le_eighth]
  refine ⟨hp, ?_⟩
  rw [pairMap_eq_blend h hC hp (by rw [Matrix.cons_val_zero, hlift]; linarith [h.range.pos]),
    Matrix.cons_val_zero, Matrix.cons_val_one, hlift, hinv]
  rfl

omit hC in
/-- **The derivative of the blend is bijective** at a point deep in the neck and a point off the
centre. -/
theorem bijective_mfderiv_torusBlend {ζ : ℂ} {y : AngleTorus} (hr : r / 2 ≤ ‖ζ‖)
    (hy : centredLift y ∈ offLattice torusPeriods 1) :
    Function.Bijective (show ℂ × ℂ → ℂ × ℂ from
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (torusBlend l β) (ζ, y)) := by
  have hζ : 0 < ‖ζ‖ := (half_pos h.r_pos).trans_le hr
  have hsmall : l ≤ ε * ‖ζ‖ := by
    have h1 := (div_le_iff₀ h.r_pos).1 h.div_le
    nlinarith [h.range.pos]
  obtain ⟨-, -, D, hD, -, hDle⟩ := h.range.close l β ζ (centredLift y) h.pos
    (norm_pos_iff.1 hζ) hsmall hy (h.cutoff.mem_Icc _) (h.differentiableAt_cutoff _).1
    (h.differentiableAt_cutoff _).2
  rw [centredProj_centredLift] at hD
  rw [hD.mfderiv]
  have hb : Function.Bijective (ContinuousLinearMap.id ℝ (ℂ × ℂ) + D) := by
    simpa using bijective_id_add_smul hζ (by norm_num) (right_mem_Icc.2 zero_le_one) hDle
  exact hb

include hCo

/-- **The chart of the pairs exists.** -/
theorem exists_isPairChart : ∃ e, IsPairChart l r β C e := by
  have : Nonempty (SymmetricProductSpace AngleTorus (1 + 1)) :=
    ⟨SymmetricProductSpace.mk fun _ => torusCenter⟩
  have hloc : ∀ P ∈ neckPairs l β C,
      IsLocalDiffeomorphAt 𝓘(ℝ, Fin (1 + 1) → ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (pairMap l ε β) P := by
    intro P hP
    obtain ⟨w, j, g, rfl, hj, -, hev, hg, hgb, -⟩ := exists_parameter h hCo hC hP
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hj
      ((isLocalDiffeomorphAt_of_fderiv hg hgb).comp _ _
        (isLocalDiffeomorphAt_prod_centredProj (g w))) hev
  obtain ⟨e, hes, het, hef, hsm, hsm'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (isOpen_neckPairs h hCo) (injOn_pairMap h hC) hloc
  refine ⟨e, hes, het.trans (image_pairMap h hC), hsm, hsm', fun ζ y hr h1 hy => ?_,
    fun P hP => ?_, fun P hP hband v => ?_⟩
  · obtain ⟨hp, hval⟩ := pairMap_deep h hC hr h1 hy
    exact ⟨hes ▸ hp, hef ▸ hval⟩
  · rw [hef, pairMap_snd h hC (hes ▸ hP)]
  · rw [hef]
    obtain ⟨w, j, g, rfl, hj, hjI, hev, -, -, hgd⟩ := exists_parameter h hCo hC (hes ▸ hP)
    have hg' := (hgd hband).hasFDerivAt.restrictScalars ℝ
    have hd : ∀ u : ℂ × ℂ, (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        ((fun q : ℂ × ℂ => (q.1, centredProj q.2)) ∘ g) w u) = fderiv ℂ g w u := fun u => by
      rw [((hasMFDerivAt_prod_centredProj (g w)).comp w hg'.hasMFDerivAt).mfderiv]
      rfl
    exact Manifold.mfderiv_intertwines_of_comp_eq
      (hj.contMDiffAt.mdifferentiableAt (by simp))
      ((hloc _ (hes ▸ hP)).contMDiffAt.mdifferentiableAt (by simp))
      (hj.mfderivToContinuousLinearEquiv (by simp)).surjective hev
      (a := fun u : ℂ × ℂ => I • u) (b := fun u : Fin (1 + 1) → ℂ => I • u)
      (c := fun u : ℂ × ℂ => I • u) hjI
      (fun u => by
        show (show ℂ × ℂ from mfderiv _ _ _ w (I • u)) = I • (show ℂ × ℂ from mfderiv _ _ _ w u)
        rw [hd, hd, map_smul]) v

end FloerAnalysis.PairBlend

end
