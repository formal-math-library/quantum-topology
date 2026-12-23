/-
Moving the squeezed model member onto the lens of a region, in straight coordinates.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.Squeeze
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Move.Stage
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.MoveStar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneFamily
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.RegionMotion

/-!
# The move in straight coordinates

A model handlebody squeezed along the chart of the reference goes, thinned in time, by a motion
supported over the inside of a region next to the seam onto the handlebody that the chart of the
region reads in straight coordinates.

## Main results

* `FieldTheoryResults.Orbifold.exists_straightMove`: the motion.
-/

open Set Function Filter Topology Manifold
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook.Model (frame position)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (toSpace straightPoint)
open Canon.HandlebodyProfile (rounded edge)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ} {K₀ : ℝ × ℝ × ℝ → ℂ} {L : ℝ}
  {Θ₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The model over a level, in the coordinates of the domain. -/
def levelSolid (g : ℕ) (L : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | L ≤ rounded g (Skein.ofCoords3 p)}

/-- The model over a positive level is inside. -/
theorem levelSolid_subset (hL : 0 < L) : levelSolid g L ⊆ openRounded g := fun p hp => by
  rw [openRounded_eq]
  show 0 < planeRounded g p
  rw [planeRounded_eq]
  exact hL.trans_le hp

/-- The model over a level is compact. -/
theorem isCompact_levelSolid (hL : 0 ≤ L) : IsCompact (levelSolid g L) :=
  (isCompact_closedRounded (g := g)).of_isClosed_subset
    (isClosed_le continuous_const
      ((Canon.HandlebodyProfile.contDiff_rounded g).continuous.comp Skein.ofCoords3.continuous))
    fun p hp => (mem_closedRounded_iff p).2 (hL.trans hp)

/-- Over a level the plane point is on the level of the profile, and the height is bounded. -/
theorem levelSolid_profile {p : ℝ × ℝ × ℝ} (hp : p ∈ levelSolid g L) :
    L ≤ planeProfile g (p.1, p.2.1) ∧ (0 ≤ L → p.2.2 ^ 2 ≤ edge) := by
  have e : Canon.HandlebodyProfile.profile g (Skein.ofCoords3 p) = planeProfile g (p.1, p.2.1) :=
    Canon.HandlebodyProfile.profile_congr (by simp [Skein.ofCoords3]) (by simp [Skein.ofCoords3])
  have h : L ≤ planeProfile g (p.1, p.2.1) - p.2.2 ^ 2 := by
    have h' : L ≤ rounded g (Skein.ofCoords3 p) := hp
    rw [rounded, e] at h'
    simpa [Skein.ofCoords3] using h'
  refine ⟨by nlinarith [sq_nonneg p.2.2], fun hL => ?_⟩
  have := Canon.HandlebodyProfile.profile_le_edge g (Skein.ofCoords3 p)
  rw [e] at this
  linarith

/-- A squeezed model is over the box of the slots, away from them, upright in time. -/
theorem IsModelSqueeze.mem_slotBox (hΘ : IsModelSqueeze g K₀ L Θ₀) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ levelSolid g L) :
    (⟨Θ₀ (Skein.ofCoords3 p) 0, Θ₀ (Skein.ofCoords3 p) 2⟩ : ℂ) ∈ slotBox g ∧
      (∀ k < g, 1 / 4 < ‖(⟨Θ₀ (Skein.ofCoords3 p) 0, Θ₀ (Skein.ofCoords3 p) 2⟩ : ℂ) - (k : ℂ)‖) ∧
      Θ₀ (Skein.ofCoords3 p) 1 = -p.2.2 := by
  obtain ⟨M, G, -, -, -, -, -, -, hG, hΘeq⟩ := hΘ
  obtain ⟨-, h1, h2⟩ := hG ⟨p.1, p.2.1⟩ (levelSolid_profile hp).1
  rw [hΘeq _ hp]
  simp [plate, Skein.ofCoords3] at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- The straight points over the inside of a region next to the seam. -/
def seamSlab {n g a : ℕ} (h : a + g ≤ n) (d : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | straightPoint p ∈ regionInside h ∧ p.2.2 ∈ Ioo (-d) d}

/-- The slab is open. -/
theorem isOpen_seamSlab (h : a + g ≤ n) (d : ℝ) : IsOpen (seamSlab h d) := by
  have hs : IsOpen (regionInside h) :=
    isOpen_interior.inter (isOpen_iff_eventually.2 fun z hz =>
      DefectTQFT.SurgeryHQFT.OpenBook.Cell.eventually_mem_straightDomain
        (c := fun _ => slots n) continuousAt_const continuousAt_id hz)
  refine (hs.preimage ?_).inter (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- The plane point over a point of the domain. -/
def domainPoint (p : ℝ × ℝ × ℝ) : ℂ :=
  ⟨p.1, p.2.1⟩

/-- The plane point depends smoothly on the point. -/
theorem contDiff_domainPoint : ContDiff ℝ ∞ domainPoint :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))

variable {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}

/-- The squashes at height zero give a family of straight points. -/
theorem isPointFamily_squashed (hK : IsRegionChart h₀ δ K₀) {M : ℝ → ℂ → ℂ}
    (hM : IsPlaneFamily M)
    (hMP : ∀ τ u, 0 < planeProfile g (u.re, u.im) →
      0 < planeProfile g ((M τ u).re, (M τ u).im))
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) :
    IsPointFamily g fun s p => squashedPoint K₀ M (r s) (domainPoint p) := by
  have hpos : ∀ (τ : ℝ), ∀ p ∈ openRounded g,
      0 < planeProfile g ((M τ (domainPoint p)).re, (M τ (domainPoint p)).im) := fun τ p hp =>
    hMP τ _ ((sq_nonneg p.2.2).trans_lt hp)
  have hmem : ∀ (τ : ℝ), ∀ p ∈ openRounded g,
      (((M τ (domainPoint p)).re, (M τ (domainPoint p)).im, 0) : ℝ × ℝ × ℝ) ∈ openRounded g :=
    fun τ p hp => by
      show (0 : ℝ) ^ 2 < _
      rw [zero_pow two_ne_zero]
      exact hpos τ p hp
  have hm : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ × ℝ) => M (r x.1) (domainPoint x.2) :=
    hM.contDiff.comp ((hr.comp contDiff_fst).prodMk (contDiff_domainPoint.comp contDiff_snd))
  refine ⟨?_, fun s p hp => ?_, fun s p hp p' hp' e => ?_, fun s p hp u v e => ?_⟩
  · exact (hK.contDiffOn.comp ((Complex.reCLM.contDiff.comp hm).prodMk
      ((Complex.imCLM.contDiff.comp hm).prodMk contDiff_const)).contDiffOn
        fun x hx => hmem (r x.1) x.2 hx.2).sub contDiffOn_const
  · exact referenceDomain_subset_offSlits (chart_mem_referenceDomain hK (hpos (r s) p hp))
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simp only [squashedPoint, sub_left_inj] at e1
    have h3 := hK.injOn (hmem (r s) p hp) (hmem (r s) p' hp') (Prod.ext e1 rfl)
    simp only [Prod.mk.injEq, and_true] at h3
    have h4 := hM.injective _ (Complex.ext h3.1 h3.2)
    simp only [domainPoint, Complex.mk.injEq] at h4
    exact Prod.ext h4.1 (Prod.ext h4.2 e2)
  · set π : ℝ × ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
    set ι' : ℂ →L[ℝ] ℝ × ℝ × ℝ := Complex.reCLM.prod (Complex.imCLM.prod 0)
    set w := M (r s) (domainPoint p)
    have hd : HasFDerivAt (fun q => squashedPoint K₀ M (r s) (domainPoint q))
        ((fderiv ℝ K₀ (w.re, w.im, 0)).comp
          (ι'.comp ((fderiv ℝ (M (r s)) (domainPoint p)).comp π))) p :=
      (((hK.contDiffOn.contDiffAt
        ((isOpen_openRounded g).mem_nhds (hmem (r s) p hp))).differentiableAt
          (by simp)).hasFDerivAt.comp p (ι'.hasFDerivAt.comp p
          (((hM.contDiff_apply (r s)).differentiable (by simp) _).hasFDerivAt.comp p
            π.hasFDerivAt))).sub_const 1
    rw [hd.fderiv] at e
    set y := fderiv ℝ (M (r s)) (domainPoint p) (π (u, v, 0))
    have e' : fderiv ℝ K₀ (w.re, w.im, 0) (y.re, y.im, 0) = 0 := e
    have hc := hK.cross_pos _ (hmem (r s) p hp)
    rw [show ((y.re, y.im, 0) : ℝ × ℝ × ℝ) =
      y.re • ((1, 0, 0) : ℝ × ℝ × ℝ) + y.im • (0, 1, 0) by simp, map_add, map_smul,
      map_smul] at e'
    have f1 := congrArg Complex.re e'
    have f2 := congrArg Complex.im e'
    simp at f1 f2
    have hy : y = 0 := by
      set A := fderiv ℝ K₀ (w.re, w.im, 0) (1, 0, 0)
      set B := fderiv ℝ K₀ (w.re, w.im, 0) (0, 1, 0)
      apply Complex.ext
      · exact (mul_eq_zero.1 (show y.re * (A.re * B.im - A.im * B.re) = 0 by
          linear_combination B.im * f1 - B.re * f2)).resolve_right hc.ne'
      · exact (mul_eq_zero.1 (show y.im * (A.re * B.im - A.im * B.re) = 0 by
          linear_combination A.re * f2 - A.im * f1)).resolve_right hc.ne'
    have hdet := hM.det_pos (r s) (domainPoint p)
    have : π (u, v, 0) = 0 := (LinearMap.equivOfDetNeZero
      (fderiv ℝ (M (r s)) (domainPoint p) : ℂ →ₗ[ℝ] ℂ) hdet.ne').injective
        (show fderiv ℝ (M (r s)) (domainPoint p) (π (u, v, 0)) =
          fderiv ℝ (M (r s)) (domainPoint p) 0 by rw [map_zero]; exact hy)
    simpa [π, Complex.ext_iff, Complex.equivRealProdCLM] using this

/-- A smooth family of charts gives a family of straight points. -/
theorem isPointFamily_charts {ζ : ℝ → ℝ × ℝ × ℝ → ℂ}
    (hs : ContDiffOn ℝ ∞ (uncurry ζ) (univ ×ˢ openRounded g))
    (hoff : ∀ s, ∀ p ∈ openRounded g, ζ s p ∈ offSlits g)
    (hinj : ∀ s, InjOn (fun p => (ζ s p, p.2.2)) (openRounded g))
    (hcross : ∀ s, ∀ p ∈ openRounded g, ∃ D : ℝ × ℝ × ℝ →L[ℝ] ℂ,
      (∀ u v, fderiv ℝ (ζ s) p (u, v, 0) = D (u, v, 0)) ∧
        0 < (D (1, 0, 0)).re * (D (0, 1, 0)).im - (D (1, 0, 0)).im * (D (0, 1, 0)).re) :
    IsPointFamily g ζ := by
  refine ⟨hs, hoff, hinj, fun s p hp u v e => ?_⟩
  obtain ⟨D, hD, hc⟩ := hcross s p hp
  rw [hD, show ((u, v, 0) : ℝ × ℝ × ℝ) = u • ((1, 0, 0) : ℝ × ℝ × ℝ) + v • (0, 1, 0) by simp,
    map_add, map_smul, map_smul] at e
  have f1 := congrArg Complex.re e
  have f2 := congrArg Complex.im e
  simp at f1 f2
  set A := D (1, 0, 0)
  set B := D (0, 1, 0)
  exact ⟨(mul_eq_zero.1 (show u * (A.re * B.im - A.im * B.re) = 0 by
      linear_combination B.im * f1 - B.re * f2)).resolve_right hc.ne',
    (mul_eq_zero.1 (show v * (A.re * B.im - A.im * B.re) = 0 by
      linear_combination A.re * f2 - A.im * f1)).resolve_right hc.ne'⟩

/-- The closing of a point off the discs over a point inside a region stays inside. -/
theorem add_closeSlots_mem_regionInside (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) {v : ℂ}
    (hv : (a : ℂ) + v ∈ interior (regionSet h)) (hfar : ∀ k < g, 1 / 20 < ‖v - (k : ℂ)‖) :
    (a : ℂ) + closeSlots g v ∈ regionInside h := by
  refine mem_regionInside_of_offSlots h ha hn ?_ fun k hk => ?_
  · rcases closeSlots_eq_or (g := g) v with e | ⟨k, hk, -, hclose⟩
    · rwa [e]
    · exact add_mem_interior_regionSet h ha hn
        (slotInner_subset g (mem_slotInner_of_near hk (hclose.le.trans (by norm_num))))
  · rw [add_sub_cancel_left] at hk ⊢
    exact (closeSlots_spec hfar).1 k hk

/-- The opening of a point over a point inside a region stays inside. -/
theorem add_openSlots_mem_interior (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) {z : ℂ}
    (hz : (a : ℂ) + z ∈ interior (regionSet h)) :
    (a : ℂ) + openSlots g z ∈ interior (regionSet h) := by
  rcases openSlots_eq_or (g := g) z with e | ⟨k, hk, -, hopen⟩
  · rwa [e]
  · exact add_mem_interior_regionSet h ha hn
      (slotInner_subset g (mem_slotInner_of_near hk (hopen.le.trans (by norm_num))))

/-- The box of the slots is convex. -/
theorem convex_slotBox (g : ℕ) : Convex ℝ (slotBox g) :=
  ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)

/-- **The move in straight coordinates**, by a motion of the reference region to the region. -/
theorem exists_straightMove (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K₀) (hL : 0 < L)
    (hΘ : IsModelSqueeze g K₀ L Θ₀) (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) :
    ∃ K₁, IsRegionChart h δ K₁ ∧
      (∃ W, IsRegionMotion (h₀ := h₀) h δ K₀ W ∧ K₁ = fun p => W 1 (K₀ p, p.2.2)) ∧
      ∀ d ε κ : ℝ, 0 < ε → 0 < κ → ε * √edge < d → κ * √edge < d →
      ∃ F : ℝ → (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ, IsSupportedFamily (seamSlab h d) F ∧
        ∀ p ∈ levelSolid g L,
          F 1 (toSpace ((a : ℂ) + ⟨Θ₀ (Skein.ofCoords3 p) 0, Θ₀ (Skein.ofCoords3 p) 2⟩)
            (ε * Θ₀ (Skein.ofCoords3 p) 1)) = toSpace (K₁ p) (-(κ * p.2.2)) := by
  have hbox : ∀ p ∈ levelSolid g L, _ := fun p hp => hΘ.mem_slotBox hp
  obtain ⟨M, G, hM, hM0, hMP, hG, hG0, hGfix, hGC, hΘeq⟩ := hΘ
  obtain ⟨W, hK1, hW0, ⟨e, he, hWsm⟩, hWmid, hWfam⟩ := exists_regionChartFamily hδ hK h ha hn
  set Ks : ℝ → ℝ × ℝ × ℝ → ℂ := fun s p => W s (K₀ p, p.2.2)
  set R := (fun p : ℝ × ℝ × ℝ => (K₀ p, p.2.2)) '' openRounded g with hRdef
  have hR : IsOpen R := Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp)
    (isOpen_openRounded g) (hK.contDiffOn.continuousOn.prodMk (by fun_prop)) hK.injOn
  have hKs0 : Ks 0 = K₀ := funext fun p => hW0 _
  have hKsm : ContDiffOn ℝ ∞ (uncurry Ks) (Ioo (-e) (1 + e) ×ˢ openRounded g) :=
    hWsm.comp (contDiffOn_fst.prodMk ((hK.contDiffOn.comp contDiffOn_snd fun x hx => hx.2).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn))
      fun x hx => ⟨hx.1, mem_image_of_mem _ hx.2⟩
  have hKinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun p => (Ks s p, p.2.2)) (openRounded g) :=
    fun s hs p hp p' hp' e => by
      obtain ⟨e1, e2 : p.2.2 = p'.2.2⟩ := Prod.mk.inj e
      refine hK.injOn hp hp' (Prod.ext ((hWfam s hs).1 p.2.2 (mem_image_of_mem _ hp) ?_ ?_) e2)
      · rw [e2]; exact mem_image_of_mem _ hp'
      · simp only [Ks] at e1
        rw [← e2] at e1
        exact e1
  have hKder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ openRounded g, ∀ u v : ℝ,
      fderiv ℝ (Ks s) p (u, v, 0) = 0 → u = 0 ∧ v = 0 := fun s hs p hp u v e' => by
    have hWd : DifferentiableAt ℝ (W s) (K₀ p, p.2.2) :=
      ((hWsm.contDiffAt ((isOpen_Ioo.prod hR).mem_nhds (show (s, K₀ p, p.2.2) ∈ _ from
        ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_image_of_mem _ hp⟩))).comp _
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hKd : HasFDerivAt (fun q => (K₀ q, q.2.2)) ((fderiv ℝ K₀ p).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
      ((hK.contDiffOn.contDiffAt ((isOpen_openRounded g).mem_nhds hp)).differentiableAt
        (by simp)).hasFDerivAt.prodMk (hasFDerivAt_snd.comp p hasFDerivAt_snd)
    have hslice : fderiv ℝ (fun z => W s (z, p.2.2)) (K₀ p) =
        (fderiv ℝ (W s) (K₀ p, p.2.2)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ) :=
      (hWd.hasFDerivAt.comp (K₀ p) (hasFDerivAt_prodMk_left (K₀ p) p.2.2)).fderiv
    have hdet := ((hWfam s hs).2 _ (mem_image_of_mem _ hp)).1
    rw [show fderiv ℝ (Ks s) p = _ from (hWd.hasFDerivAt.comp p hKd).fderiv] at e'
    have h1 : fderiv ℝ K₀ p (u, v, 0) = 0 := by
      refine (LinearMap.equivOfDetNeZero
        (fderiv ℝ (fun z => W s (z, p.2.2)) (K₀ p) : ℂ →ₗ[ℝ] ℂ) hdet.ne').injective ?_
      show fderiv ℝ (fun z => W s (z, p.2.2)) (K₀ p) _ =
        fderiv ℝ (fun z => W s (z, p.2.2)) (K₀ p) 0
      rw [map_zero, hslice]
      simpa using e'
    rw [show ((u, v, 0) : ℝ × ℝ × ℝ) = u • ((1, 0, 0) : ℝ × ℝ × ℝ) + v • (0, 1, 0) by simp,
      map_add, map_smul, map_smul] at h1
    have f1 := congrArg Complex.re h1
    have f2 := congrArg Complex.im h1
    simp at f1 f2
    set A := fderiv ℝ K₀ p (1, 0, 0)
    set B := fderiv ℝ K₀ p (0, 1, 0)
    have hc := (hK.cross_pos p hp).ne'
    exact ⟨(mul_eq_zero.1 (show u * (A.re * B.im - A.im * B.re) = 0 by
        linear_combination B.im * f1 - B.re * f2)).resolve_right hc,
      (mul_eq_zero.1 (show v * (A.re * B.im - A.im * B.re) = 0 by
        linear_combination A.re * f2 - A.im * f1)).resolve_right hc⟩
  refine ⟨Ks 1, hK1, ⟨W, ⟨hK1, hW0, ⟨e, he, hWsm⟩, hWmid, hWfam⟩, rfl⟩,
    fun d ε κ hε hκ hεd hκd => ?_⟩
  set T := Real.smoothTransition with hTdef
  have hTs : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff
  have hT01 : ∀ s, T s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  set C := levelSolid g L
  have hC : IsCompact C := isCompact_levelSolid hL.le
  have hCU : C ⊆ openRounded g := levelSolid_subset hL
  have hT0 : T 0 = 0 := Real.smoothTransition.zero
  have hT1 : T 1 = 1 := Real.smoothTransition.one
  -- the four families of straight points
  have hζA : IsPointFamily g fun _ p => squashedPoint K₀ M 1 (domainPoint p) :=
    isPointFamily_squashed hK hM hMP (r := fun _ => 1) contDiff_const
  have hζB : IsPointFamily g fun s p => squashedPoint K₀ M (1 - s) (domainPoint p) :=
    isPointFamily_squashed hK hM hMP (contDiff_const.sub contDiff_id)
  set ζC : ℝ → ℝ × ℝ × ℝ → ℂ := fun s p => K₀ (p.1, p.2.1, T s * p.2.2) - 1
  have hlam : ∀ s, ∀ p ∈ openRounded g,
      ((p.1, p.2.1, T s * p.2.2) : ℝ × ℝ × ℝ) ∈ openRounded g := fun s p hp => by
    show (T s * p.2.2) ^ 2 < _
    refine lt_of_le_of_lt ?_ (show p.2.2 ^ 2 < _ from hp)
    simp only [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hT01 s).1 (hT01 s).2)
  have hζC : IsPointFamily g ζC := by
    refine isPointFamily_charts ?_ (fun s p hp => ?_) (fun s p hp p' hp' e' => ?_)
      fun s p hp => ?_
    · refine (hK.contDiffOn.comp ?_ fun x hx => hlam x.1 x.2 hx.2).sub contDiffOn_const
      exact ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
          ((hTs.comp contDiff_fst).mul
            (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))).contDiffOn
    · obtain ⟨x, q, hxq, hlt⟩ := (hK.image_inside ▸ mem_image_of_mem _ (hlam s p hp) :
        (K₀ (p.1, p.2.1, T s * p.2.2), T s * p.2.2) ∈ {z : ℂ × ℝ | _})
      have hin := (hK.profile_pos_iff x q).1 ((sq_nonneg _).trans_lt hlt)
      rw [hxq] at hin
      rw [regionInside_reference] at hin
      exact hin.2
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e'
      have h3 := hK.injOn (hlam s p hp) (hlam s p' hp')
        (Prod.ext (sub_left_injective e1) (congrArg (T s * ·) e2))
      simp only [Prod.mk.injEq] at h3
      exact Prod.ext h3.1 (Prod.ext h3.2.1 e2)
    · refine ⟨fderiv ℝ K₀ (p.1, p.2.1, T s * p.2.2), fun u v => ?_,
        hK.cross_pos _ (hlam s p hp)⟩
      set S : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (T s • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      have hd : HasFDerivAt (ζC s) ((fderiv ℝ K₀ (p.1, p.2.1, T s * p.2.2)).comp S) p :=
        (((hK.contDiffOn.contDiffAt ((isOpen_openRounded g).mem_nhds
          (hlam s p hp))).differentiableAt (by simp)).hasFDerivAt.comp p S.hasFDerivAt).sub_const 1
      rw [hd.fderiv]
      simp [S]
  set ζD : ℝ → ℝ × ℝ × ℝ → ℂ :=
    fun s p => Ks (T s) p - ((T s * ((a : ℝ) - 1) : ℝ) : ℂ) - 1
  have hTe : ∀ s, T s ∈ Ioo (-e) (1 + e) := fun s =>
    ⟨by linarith [(hT01 s).1], by linarith [(hT01 s).2]⟩
  have hζD : IsPointFamily g ζD := by
    refine ⟨?_, fun s p hp k hk => ?_, fun s p hp p' hp' e' => ?_, fun s p hp u v e' => ?_⟩
    · refine ((hKsm.comp ((hTs.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun x hx => ⟨hTe x.1, hx.2⟩).sub ?_).sub contDiffOn_const
      exact (Complex.ofRealCLM.contDiff.comp
        ((hTs.comp contDiff_fst).mul contDiff_const)).contDiffOn
    · by_contra hle
      push Not at hle
      refine ((hWfam (T s) (hT01 s)).2 _ (mem_image_of_mem _ hp)).2.2 k
        ((DefectTQFT.SurgeryHQFT.OpenBook.Cell.mem_slit_iff _ _ _).2 ?_)
      have e' : frame (slots (g + 2) ⟨k + 1, by omega⟩)
          (Ks (T s) p - ((T s * ((a : ℝ) - 1) : ℝ) : ℂ)) = frame (slots g k) (ζD s p) := by
        simp [frame, slots, ζD]
        ring
      rw [e']
      exact ⟨hk, hle⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e'
      exact hKinj (T s) (hT01 s) hp hp'
        (Prod.ext (sub_left_injective (sub_left_injective e1)) e2)
    · refine hKder (T s) (hT01 s) p hp u v ?_
      rw [← e']
      show _ = fderiv ℝ (fun q => Ks (T s) q - _ - 1) p _
      rw [fderiv_sub_const, fderiv_sub_const]
  have hζE : IsPointFamily g fun _ p => ζD 1 p :=
    ⟨(hζD.contDiffOn.comp (contDiffOn_const.prodMk contDiffOn_snd) fun x hx =>
      ⟨mem_univ _, hx.2⟩), fun _ => hζD.mem_offSlits 1, fun _ => hζD.injOn 1,
      fun _ => hζD.nondegenerate 1⟩
  -- the union of the opened points met on the way
  have hcont : ∀ {ζ : ℝ → ℝ × ℝ × ℝ → ℂ}, IsPointFamily g ζ →
      ContinuousOn (fun x : ℝ × (ℝ × ℝ × ℝ) => openSlots g (ζ x.1 x.2)) (Icc 0 1 ×ˢ C) :=
    fun {ζ} hζ x hx => by
      have h1 : ContDiffAt ℝ ∞ (uncurry ζ) x := hζ.contDiffOn.contDiffAt
        ((isOpen_univ.prod (isOpen_openRounded g)).mem_nhds ⟨mem_univ _, hCU hx.2⟩)
      exact (ContinuousAt.comp (g := openSlots g) (f := uncurry ζ)
        (openSlots_spec (hζ.mem_offSlits x.1 x.2 (hCU hx.2))).1.continuousAt
        h1.continuousAt).continuousWithinAt
  set wB : ℝ × (ℝ × ℝ × ℝ) → ℂ := fun x =>
    G (1 - x.1) (openSlots g (squashedPoint K₀ M 1 (domainPoint x.2)))
  set wC : ℝ × (ℝ × ℝ × ℝ) → ℂ := fun x =>
    openSlots g (squashedPoint K₀ M (1 - x.1) (domainPoint x.2))
  set wC' : ℝ × (ℝ × ℝ × ℝ) → ℂ := fun x => openSlots g (ζC x.1 x.2)
  set wD : ℝ × (ℝ × ℝ × ℝ) → ℂ := fun x => openSlots g (ζD x.1 x.2)
  set I : Set (ℝ × (ℝ × ℝ × ℝ)) := Icc 0 1 ×ˢ C
  have hI : IsCompact I := isCompact_Icc.prod hC
  have hwB : ContinuousOn wB I :=
    hG.contDiff.continuous.comp_continuousOn
      ((continuous_const.sub continuous_fst).continuousOn.prodMk (hcont hζA))
  have hA4 : ∀ p ∈ openRounded g, ∀ k < g,
      1 / 20 < ‖openSlots g (squashedPoint K₀ M 1 (domainPoint p)) - (k : ℂ)‖ := fun p hp =>
    (openSlots_spec (hζA.mem_offSlits 0 p hp)).2.2.2
  obtain ⟨H, hH, hH0, hHfix, hHseg, hHone, -, -⟩ := exists_slotSqueeze g
    (T := wB '' I ∪ wC '' I ∪ wC' '' I ∪ wD '' I)
    ((((hI.image_of_continuousOn hwB).union (hI.image_of_continuousOn (hcont hζB))).union
      (hI.image_of_continuousOn (hcont hζC))).union (hI.image_of_continuousOn (hcont hζD)))
    (by
      rintro z (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · exact lt_norm_of_fix (hG.injective _) (hGfix _) (hA4 _ (hCU hx.2))
      · exact (openSlots_spec (hζB.mem_offSlits _ _ (hCU hx.2))).2.2.2
      · exact (openSlots_spec (hζC.mem_offSlits _ _ (hCU hx.2))).2.2.2
      · exact (openSlots_spec (hζD.mem_offSlits _ _ (hCU hx.2))).2.2.2)
  -- the heights stay in the slab
  have hz : ∀ p ∈ C, |p.2.2| ≤ √edge := fun p hp =>
    Real.abs_le_sqrt ((levelSolid_profile hp).2 hL.le)
  have htime : ∀ c : ℝ, |c| * √edge < d → ∀ p ∈ C, c * p.2.2 ∈ Ioo (-d) d := fun c hc p hp => by
    rw [mem_Ioo, ← abs_lt, abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hz p hp) (abs_nonneg c)) hc
  have hneg : ∀ c : ℝ, 0 < c → c * √edge < d → |-c| * √edge < d := fun c hc hcd => by
    rwa [abs_neg, abs_of_pos hc]
  have hslab : ∀ {v : ℂ} {c : ℝ}, |c| * √edge < d → (∀ k < g, 1 / 20 < ‖v - (k : ℂ)‖) →
      (a : ℂ) + v ∈ interior (regionSet h) → ∀ p ∈ C,
        toSpace ((a : ℂ) + closeSlots g v) (c * p.2.2) ∈ seamSlab h d :=
    fun {v c} hc hfar hv p hp =>
      ⟨add_closeSlots_mem_regionInside h ha hn hv hfar, htime c hc p hp⟩
  have hinBox : ∀ {v : ℂ}, v ∈ slotBox g → (a : ℂ) + v ∈ interior (regionSet h) := fun hv =>
    add_mem_interior_regionSet h ha hn hv
  have hfixH : ∀ s z, ∀ k < g, ‖z - (k : ℂ)‖ ≤ 1 / 20 → H s z = z := hHfix
  -- stage 1: the new squeeze after the old one
  obtain ⟨F₁, hF₁, hF₁e⟩ := exists_motion_moveMap (a := a) (C := C) (O := seamSlab h d) hζA
    (hH.comp (hG.reparam (r := fun _ => 1) contDiff_const))
    (fun s z k hk hzk => by simp only [comp_apply, hGfix 1 z k hk hzk, hHfix s z k hk hzk])
    (t := fun _ => -ε) contDiff_const (fun _ => neg_ne_zero.2 hε.ne') hC hCU
    (isOpen_seamSlab h d) (fun s hs p hp => by
      have hw : G 1 (openSlots g (squashedPoint K₀ M 1 (domainPoint p))) ∈ wB '' I :=
        ⟨(0, p), ⟨left_mem_Icc.2 zero_le_one, hp⟩, by simp [wB]⟩
      obtain ⟨y, hy, hseg⟩ := hHseg _ (Or.inl (Or.inl (Or.inl hw))) s
      refine hslab (hneg ε hε hεd) (lt_norm_of_fix (hH.injective s) (hfixH s)
        (lt_norm_of_fix (hG.injective 1) (hGfix 1) (hA4 p (hCU hp)))) ?_ p hp
      exact hinBox ((convex_slotBox g).segment_subset
        (hGC (domainPoint p) (levelSolid_profile hp).1).2.1 hy hseg))
  -- stage 2: undo the old squeeze
  obtain ⟨F₂, hF₂, hF₂e⟩ := exists_motion_moveMap (a := a) (C := C) (O := seamSlab h d) hζA
    ((hH.reparam (r := fun _ => 1) contDiff_const).comp
      (hG.reparam (r := fun s => 1 - s) (contDiff_const.sub contDiff_id)))
    (fun s z k hk hzk => by simp only [comp_apply, hGfix (1 - s) z k hk hzk, hHfix 1 z k hk hzk])
    (t := fun _ => -ε) contDiff_const (fun _ => neg_ne_zero.2 hε.ne') hC hCU
    (isOpen_seamSlab h d) (fun s hs p hp => by
      refine hslab (hneg ε hε hεd) (lt_norm_of_fix (hH.injective 1) (hfixH 1)
        (lt_norm_of_fix (hG.injective _) (hGfix _) (hA4 p (hCU hp)))) ?_ p hp
      exact hinBox (hHone _ (Or.inl (Or.inl (Or.inl ⟨(s, p), ⟨hs, hp⟩, rfl⟩)))).1)
  -- stage 3: undo the squash
  obtain ⟨F₃, hF₃, hF₃e⟩ := exists_motion_moveMap (a := a) (C := C) (O := seamSlab h d) hζB
    (hH.reparam (r := fun _ => 1) contDiff_const) (fun _ => hHfix 1)
    (t := fun _ => -ε) contDiff_const (fun _ => neg_ne_zero.2 hε.ne') hC hCU
    (isOpen_seamSlab h d) (fun s hs p hp => by
      refine hslab (hneg ε hε hεd) (lt_norm_of_fix (hH.injective 1) (hfixH 1)
        (openSlots_spec (hζB.mem_offSlits s p (hCU hp))).2.2.2) ?_ p hp
      exact hinBox (hHone _ (Or.inl (Or.inl (Or.inr ⟨(s, p), ⟨hs, hp⟩, rfl⟩)))).1)
  -- stage 4: the heights back into the chart, and the thinning changed
  have hbetween : ∀ s, 0 < ε + (κ - ε) * T s ∧ (ε + (κ - ε) * T s) * √edge < d := fun s => by
    obtain ⟨t0, t1⟩ := hT01 s
    constructor
    · rcases t0.eq_or_lt with e' | e'
      · rw [← e']; linarith
      · nlinarith
    · rcases le_total ε κ with hle | hle
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)) hκd
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)) hεd
  obtain ⟨F₄, hF₄, hF₄e⟩ := exists_motion_moveMap (a := a) (C := C) (O := seamSlab h d) hζC
    (hH.reparam (r := fun _ => 1) contDiff_const) (fun _ => hHfix 1)
    (t := fun s => -(ε + (κ - ε) * T s))
    (contDiff_const.add (contDiff_const.mul hTs)).neg
    (fun s => neg_ne_zero.2 (hbetween s).1.ne') hC hCU
    (isOpen_seamSlab h d) (fun s hs p hp => by
      refine hslab (hneg _ (hbetween s).1 (hbetween s).2) (lt_norm_of_fix (hH.injective 1)
        (hfixH 1) (openSlots_spec (hζC.mem_offSlits s p (hCU hp))).2.2.2) ?_ p hp
      exact hinBox (hHone _ (Or.inl (Or.inr ⟨(s, p), ⟨hs, hp⟩, rfl⟩))).1)
  -- stage 5: along the family of charts
  obtain ⟨F₅, hF₅, hF₅e⟩ := exists_motion_moveMap (a := a) (C := C) (O := seamSlab h d) hζD
    (hH.reparam (r := fun _ => 1) contDiff_const) (fun _ => hHfix 1)
    (t := fun _ => -κ) contDiff_const (fun _ => neg_ne_zero.2 hκ.ne') hC hCU
    (isOpen_seamSlab h d) (fun s hs p hp => by
      refine hslab (hneg κ hκ hκd) (lt_norm_of_fix (hH.injective 1) (hfixH 1)
        (openSlots_spec (hζD.mem_offSlits s p (hCU hp))).2.2.2) ?_ p hp
      exact hinBox (hHone _ (Or.inr ⟨(s, p), ⟨hs, hp⟩, rfl⟩)).1)
  -- stage 6: undo the new squeeze in the region
  have hend : ∀ p, (a : ℂ) + ζD 1 p = Ks 1 p := fun p => by
    simp [ζD, hT1]
    ring
  obtain ⟨F₆, hF₆, hF₆e⟩ := exists_motion_moveMap (a := a) (C := C) (O := seamSlab h d) hζE
    (hH.reparam (r := fun s => 1 - s) (contDiff_const.sub contDiff_id))
    (fun s => hHfix (1 - s))
    (t := fun _ => -κ) contDiff_const (fun _ => neg_ne_zero.2 hκ.ne') hC hCU
    (isOpen_seamSlab h d) (fun s hs p hp => by
      obtain ⟨y, hy, hseg⟩ := hHseg _ (Or.inr ⟨(1, p), ⟨right_mem_Icc.2 zero_le_one, hp⟩, rfl⟩)
        (1 - s)
      refine hslab (hneg κ hκ hκd) (lt_norm_of_fix (hH.injective (1 - s)) (hfixH (1 - s))
        (openSlots_spec (hζD.mem_offSlits 1 p (hCU hp))).2.2.2) ?_ p hp
      have hw : (a : ℂ) + openSlots g (ζD 1 p) ∈ interior (regionSet h) := by
        refine add_openSlots_mem_interior h ha hn ?_
        rw [hend]
        obtain ⟨x, q, hxq, hlt⟩ := (hK1.image_inside ▸ mem_image_of_mem _ (hCU hp) :
          (Ks 1 p, p.2.2) ∈ {z : ℂ × ℝ | _})
        have hin := ((hK1.profile_pos_iff x q).1 ((sq_nonneg _).trans_lt hlt)).1
        rwa [hxq] at hin
      exact segment_subset_interior_regionSet h ha hn hw hy
        ((mem_segment_translate ℝ (a : ℂ)).2 hseg))
  refine ⟨fun t x => F₆ t (F₅ t (F₄ t (F₃ t (F₂ t (F₁ t x))))),
    hF₆.comp (hF₅.comp (hF₄.comp (hF₃.comp (hF₂.comp hF₁)))), fun p hp => ?_⟩
  have h1 := hF₁e p hp
  have h2 := hF₂e p hp
  have h3 := hF₃e p hp
  have h4 := hF₄e p hp
  have h5 := hF₅e p hp
  have h6 := hF₆e p hp
  simp only [moveMap, movedPoint, comp_apply, hH0, hG0, sub_zero, sub_self] at h1 h2 h3 h4 h5 h6
  obtain ⟨-, hfar, htime'⟩ := hbox p hp
  have hstart : toSpace ((a : ℂ) + ⟨Θ₀ (Skein.ofCoords3 p) 0, Θ₀ (Skein.ofCoords3 p) 2⟩)
      (ε * Θ₀ (Skein.ofCoords3 p) 1) = toSpace ((a : ℂ) + closeSlots g
        (G 1 (openSlots g (squashedPoint K₀ M 1 (domainPoint p))))) (-ε * p.2.2) := by
    have e' : (⟨Θ₀ (Skein.ofCoords3 p) 0, Θ₀ (Skein.ofCoords3 p) 2⟩ : ℂ) =
        G 1 (openSlots g (squashedPoint K₀ M 1 (domainPoint p))) := by
      rw [hΘeq _ hp]
      apply Complex.ext <;> simp [plate, domainPoint, Skein.ofCoords3]
    rw [(openSlots_of_far (z := G 1 _) fun k hk => by
      have := hfar k hk
      rw [e'] at this
      linarith).2, e', htime']
    congr 1
    ring
  dsimp only
  rw [hstart, h1, h2]
  have e23 : squashedPoint K₀ M 0 (domainPoint p) = ζC 0 p := by
    simp [squashedPoint, ζC, hM0, hT0, domainPoint]
  rw [h3, e23, show -ε = -(ε + (κ - ε) * T 0) by rw [hT0]; ring, h4]
  have e45 : ζC 1 p = ζD 0 p := by
    simp [ζC, ζD, hT0, hT1, hKs0]
  rw [e45, show -(ε + (κ - ε) * T 1) = -κ by rw [hT1]; ring, h5, h6,
    (openSlots_spec (hζD.mem_offSlits 1 p (hCU hp))).2.2.1, hend, neg_mul]

end FieldTheoryResults.Orbifold

end
