/-
The chart of the inner piece along the plane at two neighbouring strands.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.InnerCoordinates
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.LegCoordinates
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.LegSlab
import Canon.Bridge.Proofs.GilmerMasbaum.TurnbackBox
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Criterion

/-!
# The chart at two neighbouring strands

The slab along the legs, read in the coordinates of the box at two neighbouring strands and thin
enough, is a positive chart of the half space `y ≤ 2` in the inner piece.  It is the collar over the
window of the two strands near `y = 2`, and its plane is the middle plane below the holes and,
inside the window, along the legs up to the seam.

## Main results

* `GilmerMasbaum.exists_legChart`
-/

noncomputable section

open Set Function Filter Topology Metric Real
open scoped Manifold ContDiff

namespace GilmerMasbaum

open Canon (standardHandlebodyUnion)
open Canon.BHMVPlanar
open Canon.Skein.BoxAlgebra (flatPt)
open Canon.Skein.LineKink (Space)

variable {g : ℕ} {S : BordismB.ExtendedSurface} (P : WRT.BandedPoints S) {ε : ℝ}
  {e : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g}
  {w : ℝ} {p₀ : standardHandlebodyUnion [g]} {i : Fin P.count} {k k' : Fin (P.colour i)}

theorem flatPt_eq (X Y : ℝ) : flatPt (X, Y) = slabPoint X Y 0 := rfl

/-- **The chart along the plane at two neighbouring strands.** -/
theorem exists_legChart
    (he : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e)
    (hε : IsThin g P.colour ε)
    (hpos : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      e (P.interval j t) = rimPoint g (rimSlope g P.colour ε j t))
    (hw : ∀ d ≤ w + 1, (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g d ^ 2)
    (hk : (k : ℕ) + 1 = k') (L : LegCoordinates g P.colour ε i k k') :
    ∃ (χ : EuclideanSpace ℝ (Fin 2) → S.surface.carrier)
      (ψ : Space → (innerPiece (isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.carrier)
      (κ₀ : ℝ),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ χ ∧ Injective χ ∧ 0 < κ₀ ∧
      (∀ r ∈ Icc (-1 : ℝ) 1, χ !₂[-(r / L.scale), 0] = P.interval i r) ∧
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ ψ {q | q 1 ≤ 2} ∧ InjOn ψ {q | q 1 ≤ 2} ∧
      (∀ q, q 1 < 2 → (𝓡∂ 3).IsInteriorPoint (ψ q)) ∧
      (∀ q : Space, q 1 < 2 → ∀ h : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 1)) = 3,
        Canon.IsPositiveFrame
          ((innerPiece (isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.toOther.orientation.orient
            (ψ q)) fun l =>
          Canon.differential
            (N := (innerPiece (isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.toOther.carrier)
            (𝓡 3) (Canon.collarModel 2) ψ q (EuclideanSpace.single (Fin.cast h l) (1 : ℝ))) ∧
      (∀ q : Space, L.slope (q 0) ∈ Icc (capLow g P.colour ε i k') (capHigh g P.colour ε i k) →
        3 / 2 < q 1 → q 1 ≤ 2 →
        ψ q = (innerPiece (isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.inCollar
          (Manifold.halfLineMk (2 - q 1), χ !₂[q 0, q 2])) ∧
      (∀ q : Space, q 1 ≤ 2 →
        innerMap (isBoundaryCollar_rimCollar e he) w (ψ q) 2 = 1 / 2 → q 2 = 0) ∧
      (∀ q : Space, q 1 < 2 → 0 < LinearMap.det
        (fderiv ℝ (innerMap (isBoundaryCollar_rimCollar e he) w ∘ ψ) q).toLinearMap) ∧
      (∀ X, ∀ Y ≤ 2, innerMap (isBoundaryCollar_rimCollar e he) w (ψ (flatPt (X, Y))) =
        planePoint (legPlane g w (L.slope X) (L.time X Y))) ∧
      ∀ X, ∀ Y < 2,
        0 < fderiv ℝ (innerMap (isBoundaryCollar_rimCollar e he) w ∘ ψ) (flatPt (X, Y))
          Canon.Skein.vertical 2 ∧
        (L.time X Y < -(9 / 10) →
          fderiv ℝ (innerMap (isBoundaryCollar_rimCollar e he) w ∘ ψ) (flatPt (X, Y))
            Canon.Skein.vertical = κ₀ • Canon.Skein.vertical) := by
  classical
  have : Nonempty S.surface.carrier := ⟨P.interval i 0⟩
  have hc := isBoundaryCollar_rimCollar e he
  set b := slopeBase g + slopeSpan g
  have hbase : slopeBase g < b := by linarith [(slopeSpan_mem g).1]
  obtain ⟨χ₀, hχ₀, hχ₀i, hχ₀e, hC₀, -, hup⟩ :=
    exists_rimStrip (S := S.surface) (e := e) he hbase
  -- the given map of space
  set C : Space → Space := fun q => stripCollar e χ₀ (q + (-w) • EuclideanSpace.single 1 1)
    with hC
  have hshift : ∀ s t z : ℝ, slabPoint s t z + (-w) • EuclideanSpace.single 1 1 =
      (!₂[s, t - w, z] : Space) := fun s t z => by
    ext l
    fin_cases l <;> simp [slabPoint, sub_eq_add_neg]
  have hCl : ∀ q : Space, C q = lineCollar (rimCollar e) (w - q 1, χ₀ !₂[q 0, q 2]) := fun q => by
    simp [hC, stripCollar, sub_eq_add_neg]
  have hrim : IsRimMap C g w := by
    refine ⟨hC₀.comp (contDiff_id.add contDiff_const), fun s hs t => ?_, fun s hs t => ?_⟩
    · show stripCollar e χ₀ _ = _
      rw [hshift, stripCollar_rim (hχ₀e s hs), neg_sub, sectorPoint_sectorHeight]
    · have h := (hC₀.differentiable (by simp) _).hasFDerivAt.comp (slabPoint s t 0)
        ((hasFDerivAt_id (slabPoint s t 0)).add_const ((-w) • EuclideanSpace.single 1 1))
      rw [show fderiv ℝ C (slabPoint s t 0) = _ from h.fderiv, id_eq, hshift]
      exact hup s hs (t - w)
  have hsl := contDiff_legSlab (g := g) (w := w) hrim.smooth
  -- the plane of the box
  set Z : ℝ × ℝ → Space := fun p => slabPoint p.1 p.2 0 with hZ
  have hZc : Continuous Z := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => by
    fin_cases l <;> simp <;> fun_prop)
  set lo := -(1 / 100) / crossHeight g
  set hi := (3 * (g : ℝ) + 63 / 50) / crossHeight g
  set R : Set (ℝ × ℝ) := Icc lo hi ×ˢ Icc (-(99 / 50) : ℝ) (-(49 / 50)) ∪
    Icc (slopeBase g) b ×ˢ Icc (-(49 / 50) : ℝ) 0 with hR
  have hK : IsCompact (Z '' R) :=
    ((isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc)).image hZc
  have hRt : ∀ p ∈ R, p.2 ≤ 1 ∧ (p.2 ≤ -(9 / 10) ∨ p.1 ∈ Icc (slopeBase g) b) := by
    rintro p (⟨-, -, h⟩ | ⟨h', -, h⟩)
    exacts [⟨by linarith, .inl (by linarith)⟩, ⟨by linarith, .inr h'⟩]
  have hinj : InjOn (legSlab C g w) (Z '' R) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ h
    simp only [hZ, legSlab_plane, planePoint] at h
    have h0 := congrArg (fun v : Space => v 0) h
    have h1 := congrArg (fun v : Space => v 1) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact congrArg Z (legPlane_injOn w (hRt p hp).1 (hRt p' hp').1 (Prod.ext h0 h1))
  obtain ⟨V, hV, hKV, hVi, hVd⟩ := Canon.exists_isOpen_injOn_det_pos hsl hK hinj (by
    rintro _ ⟨p, hp, rfl⟩
    exact det_fderiv_legSlab_pos hrim (hRt p hp).1 (hRt p hp).2)
  -- its part away from the seam is in the open core
  have hdeep : Z '' (R ∩ {p | p.2 ≤ -(1 / 4)}) ⊆ legSlab C g w ⁻¹' openCore (rimCollar e) w := by
    rintro _ ⟨p, ⟨hp, hp4⟩, rfl⟩
    rw [mem_preimage, hZ]
    show legSlab C g w (slabPoint p.1 p.2 0) ∈ _
    rw [legSlab_plane]
    refine planePoint_mem_openCore he hw ?_
    rcases hp with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3⟩
    · rw [div_le_iff₀ (crossHeight_pos g)] at h1
      rw [le_div_iff₀ (crossHeight_pos g)] at h2
      exact .inl ⟨h3, h1, h2⟩
    · exact .inr ⟨⟨h2, lt_of_le_of_lt hp4 (by norm_num)⟩, h1⟩
  have hO : IsOpen {q : Space | 0 < fderiv ℝ (legSlab C g w) q (EuclideanSpace.single 2 1) 2} :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp
      ((hsl.continuous_fderiv (by simp)).clm_apply continuous_const))
  obtain ⟨η₁, hη₁, hthick₁'⟩ := hK.exists_thickening_subset_open (hV.inter hO) (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hKV (mem_image_of_mem Z hp), vertical_legSlab_pos hrim (hRt p hp).2⟩)
  obtain ⟨hthick₁, hthick₃⟩ := subset_inter_iff.1 hthick₁'
  obtain ⟨η₂, hη₂, hthick₂⟩ :=
    ((((isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_le continuous_snd continuous_const)).image hZc).exists_thickening_subset_open
      ((isOpen_openCore hc w).preimage hsl.continuous) hdeep
  set η := min η₁ η₂ / 2 with hη
  have hη0 : 0 < η := half_pos (lt_min hη₁ hη₂)
  have hz : ∀ Z' : ℝ, |η * arctan Z'| < min η₁ η₂ := fun Z' => by
    have h := abs_lt.2 ⟨neg_pi_div_two_lt_arctan Z', arctan_lt_pi_div_two Z'⟩
    rw [abs_mul, abs_of_pos hη0]
    have h4 := pi_lt_four
    calc η * |arctan Z'| < η * 2 := mul_lt_mul_of_pos_left (by linarith) hη0
      _ = _ := by rw [hη]; ring
  -- the coordinates of the box
  set G : Space → Space := fun q =>
    slabPoint (L.slope (q 0)) (L.time (q 0) (q 1)) (η * arctan (q 2)) with hG
  have hp : ∀ l : Fin 3, ContDiff ℝ ∞ fun q : Space => q l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
  have hGc : ContDiff ℝ ∞ G := contDiff_piLp' 2 fun l => by
    fin_cases l
    · exact L.contDiff_slope.comp (hp 0)
    · exact L.contDiff_time.comp ((hp 0).prodMk (hp 1))
    · exact contDiff_const.mul (contDiff_arctan.comp (hp 2))
  have htle : ∀ X, ∀ Y ≤ (2 : ℝ), L.time X Y ≤ 0 := fun X Y hY => by
    have hcl : IsClosed {Y | L.time X Y ≤ 0} :=
      isClosed_le (L.contDiff_time.continuous.comp (continuous_const.prodMk continuous_id))
        continuous_const
    exact hcl.closure_subset_iff.2 (fun Y hY => (L.time_neg X Y hY).le)
      (by rwa [closure_Iio] : Y ∈ closure (Iio (2 : ℝ)))
  have hwin : ∀ X Y, -(49 / 50) ≤ L.time X Y → L.slope X ∈ Icc (slopeBase g) b := fun X Y h => by
    obtain ⟨h1, h2, h3⟩ := capWindow_mem (g := g) hε hk
    by_contra hn
    exact absurd (L.time_lt X (fun hm => hn ⟨by linarith [hm.1], by linarith [hm.2]⟩) Y)
      (not_lt.2 h)
  have hGR : ∀ q : Space, q 1 ≤ 2 → (L.slope (q 0), L.time (q 0) (q 1)) ∈ R := fun q hq => by
    obtain ⟨h1, h2⟩ := L.slope_mem (q 0)
    have ht := L.time_mem (q 0) (q 1)
    rcases le_or_gt (L.time (q 0) (q 1)) (-(49 / 50)) with h | h
    · exact .inl ⟨⟨by rwa [div_le_iff₀ (crossHeight_pos g)],
        by rwa [le_div_iff₀ (crossHeight_pos g)]⟩, ht.1.le, h⟩
    · exact .inr ⟨hwin _ _ h.le, h.le, htle _ _ hq⟩
  have hdist : ∀ s t z : ℝ, dist (slabPoint s t z) (slabPoint s t 0) = |z| := fun s t z => by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simp [slabPoint, Real.sqrt_sq_eq_abs]
  have hGV : ∀ q : Space, q 1 ≤ 2 → G q ∈ V := fun q hq => hthick₁ <| mem_thickening_iff.2
    ⟨_, mem_image_of_mem Z (hGR q hq), (hdist _ _ _).trans_lt
      ((hz _).trans_le (min_le_left _ _))⟩
  -- above a point of the compact part the height changes
  have hflat : ∀ p ∈ R, ∀ z : ℝ, |z| < η₁ →
      legSlab C g w (slabPoint p.1 p.2 z) 2 = 1 / 2 → z = 0 := by
    intro p hp z hz' h
    set f : ℝ → ℝ := fun τ => legSlab C g w (slabPoint p.1 p.2 τ) 2
    have hd : ∀ τ, HasDerivAt f
        (fderiv ℝ (legSlab C g w) (slabPoint p.1 p.2 τ) (EuclideanSpace.single 2 1) 2) τ := by
      intro τ
      have hl : HasDerivAt (fun τ : ℝ => slabPoint p.1 p.2 τ) (EuclideanSpace.single 2 1) τ := by
        refine ((((hasDerivAt_id τ).smul_const
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add
          (slabPoint p.1 p.2 0)).congr_of_eventuallyEq (.of_forall fun σ => ?_)).congr_deriv
            (by simp)
        ext l
        fin_cases l <;> simp [slabPoint]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt τ
        ((hsl.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ hl)
    have hmono : StrictMonoOn f (Ioo (-η₁) η₁) := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun τ _ => (hd τ).continuousAt.continuousWithinAt) fun τ hτ => by
        rw [(hd τ).deriv]
        rw [interior_Ioo] at hτ
        exact hthick₃ <| mem_thickening_iff.2
          ⟨_, mem_image_of_mem Z hp, (hdist _ _ _).trans_lt (abs_lt.2 hτ)⟩
    refine hmono.injOn (abs_lt.1 hz') ⟨neg_lt_zero.2 hη₁, hη₁⟩ (h.trans ?_)
    show (1 / 2 : ℝ) = legSlab C g w (slabPoint p.1 p.2 0) 2
    rw [legSlab_plane]
    simp [planePoint]
  set T : Space → Space := legSlab C g w ∘ G with hT
  have hTc : ContDiff ℝ ∞ T := hsl.comp hGc
  -- from the time `-1 / 4` on it is the collar
  have hTcol : ∀ q : Space, -(1 / 2) ≤ L.time (q 0) (q 1) →
      T q = lineCollar (rimCollar e)
        (w - L.time (q 0) (q 1), χ₀ !₂[L.slope (q 0), η * arctan (q 2)]) := fun q h => by
    show legSlab C g w (G q) = _
    rw [legSlab_of_ge hrim hw
      (by simpa [hG, slabPoint] using hwin (q 0) (q 1) (by linarith))
      (by simpa [hG, slabPoint] using h), hCl]
    simp [hG, slabPoint]
  have hopen : ∀ q : Space, q 1 < 2 → T q ∈ openCore (rimCollar e) w := fun q hq => by
    rcases le_or_gt (L.time (q 0) (q 1)) (-(1 / 4)) with h | h
    · exact hthick₂ <| mem_thickening_iff.2 ⟨_, mem_image_of_mem Z ⟨hGR q hq.le, h⟩,
        (hdist _ _ _).trans_lt ((hz _).trans_le (min_le_right _ _))⟩
    · rw [hTcol q (by linarith), lineCollar_mem_openCore_iff hc]
      linarith [L.time_neg (q 0) (q 1) hq]
  have hcore : ∀ q : Space, q 1 ≤ 2 → T q ∈ collarCore (rimCollar e) w := fun q hq => by
    rcases hq.lt_or_eq with h | h
    · exact openCore_subset_collarCore w (hopen q h)
    rcases le_or_gt (L.time (q 0) (q 1)) (-(1 / 4)) with h4 | h4
    · exact openCore_subset_collarCore w (hthick₂ <| mem_thickening_iff.2
        ⟨_, mem_image_of_mem Z ⟨hGR q hq, h4⟩,
          (hdist _ _ _).trans_lt ((hz _).trans_le (min_le_right _ _))⟩)
    · rw [hTcol q (by linarith), lineCollar_mem_collarCore_iff hc]
      linarith [htle (q 0) (q 1) hq]
  obtain ⟨ρ, hρ, hρv⟩ := exists_innerRetraction (p₀ := p₀) hc (w := w)
  set ψ := ρ ∘ T with hψ
  have hψv : ∀ q : Space, q 1 ≤ 2 → innerMap hc w (ψ q) = T q := fun q hq => hρv _ (hcore q hq)
  -- the strip
  have hmono := strictMono_of_deriv_pos L.deriv_slope_pos
  set χ : EuclideanSpace ℝ (Fin 2) → S.surface.carrier :=
    χ₀ ∘ fun z => !₂[L.slope (z 0), η * arctan (z 1)] with hχ
  have hχl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ χ := by
    refine IsLocalDiffeomorph.comp hχ₀ (fun z => ?_)
    have hd : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
        (!₂[L.slope (z 0), η * arctan (z 1)] : EuclideanSpace ℝ (Fin 2)) :=
      contDiff_piLp' 2 fun l => by
        fin_cases l
        · exact L.contDiff_slope.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact contDiff_const.mul
            (contDiff_arctan.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun _ => hd.contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    set D := fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) =>
      (!₂[L.slope (z 0), η * arctan (z 1)] : EuclideanSpace ℝ (Fin 2))) z
    have hD := fun l : Fin 2 => (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp z
      (hd.differentiable (by simp) z).hasFDerivAt
    have h0 := ((L.contDiff_slope.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt).congr_of_eventuallyEq
      (f₁ := fun y : EuclideanSpace ℝ (Fin 2) =>
        (!₂[L.slope (y 0), η * arctan (y 1)] : EuclideanSpace ℝ (Fin 2)) 0)
      (.of_forall fun y => by simp)
    have h1 := (((hasDerivAt_arctan _).const_mul η).comp_hasFDerivAt z
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt).congr_of_eventuallyEq
      (f₁ := fun y : EuclideanSpace ℝ (Fin 2) =>
        (!₂[L.slope (y 0), η * arctan (y 1)] : EuclideanSpace ℝ (Fin 2)) 1)
      (.of_forall fun y => by simp)
    have hinj : Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
      have e0 := DFunLike.congr_fun ((hD 0).unique h0) v
      have e1 := DFunLike.congr_fun ((hD 1).unique h1) v
      have hv' : ∀ l : Fin 2, D v l = 0 := fun l => by rw [show D v = 0 from hv]; rfl
      simp at e0 e1
      ext l
      fin_cases l
      · exact (mul_eq_zero.1 (e0.symm.trans (hv' 0))).resolve_left (L.deriv_slope_pos _).ne'
      · exact (mul_eq_zero.1 (e1.symm.trans (hv' 1))).resolve_left (by positivity)
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩
  have hdet : ∀ q : Space, q 1 < 2 →
      0 < LinearMap.det (fderiv ℝ (innerMap hc w ∘ ψ) q).toLinearMap := by
    intro q hq
    have hev : ∀ᶠ r : Space in 𝓝 q, r 1 ≤ 2 :=
      ((PiLp.continuous_apply 2 _ (1 : Fin 3)).continuousAt.eventually_lt
        continuousAt_const hq).mono fun r hr => hr.le
    rw [Filter.EventuallyEq.fderiv_eq (show innerMap hc w ∘ ψ =ᶠ[𝓝 q] T from hev.mono hψv), hT,
      fderiv_comp q (hsl.differentiable (by simp) _) (hGc.differentiable (by simp) q)]
    rw [show ((fderiv ℝ (legSlab C g w) (G q)).comp (fderiv ℝ G q)).toLinearMap =
      (fderiv ℝ (legSlab C g w) (G q)).toLinearMap ∘ₗ (fderiv ℝ G q).toLinearMap from rfl,
      LinearMap.det_comp]
    refine mul_pos (hVd _ (hGV q hq.le)) ?_
    set D := fderiv ℝ G q
    have hD := fun l : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp q
      (hGc.differentiable (by simp) q).hasFDerivAt
    have hDl : ∀ l m : Fin 3, D (EuclideanSpace.single m 1) l =
        fderiv ℝ (fun r => G r l) q (EuclideanSpace.single m 1) := fun l m =>
      (DFunLike.congr_fun (hD l).fderiv _).symm
    have e0 : fderiv ℝ (fun r => G r 0) q = deriv L.slope (q 0) • EuclideanSpace.proj 0 :=
      ((L.contDiff_slope.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt).fderiv
    have e2 : fderiv ℝ (fun r => G r 2) q =
        (η * (1 / (1 + q 2 ^ 2))) • EuclideanSpace.proj 2 :=
      (((hasDerivAt_arctan _).const_mul η).comp_hasFDerivAt q
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt).fderiv
    have e11 : fderiv ℝ (fun r => G r 1) q (EuclideanSpace.single 1 1) =
        deriv (L.time (q 0)) (q 1) := by
      have hl : HasDerivAt (fun τ : ℝ => q + τ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single 1 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add q
      have hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun r => G r 1)
        (l' := fderiv ℝ (fun r => G r 1) q) (by
          simpa [comp_def] using (((EuclideanSpace.proj (𝕜 := ℝ)
            (1 : Fin 3)).contDiff.comp hGc).differentiable (by simp) q).hasFDerivAt) hl
      refine hd.unique ?_
      have ht : HasDerivAt (L.time (q 0)) (deriv (L.time (q 0)) (q 1)) (q 1 + 0) := by
        rw [add_zero]
        exact ((L.contDiff_time.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
          _).hasDerivAt
      refine (ht.comp_const_add (q 1) 0).congr_of_eventuallyEq (.of_forall fun τ => ?_)
      simp [hG, slabPoint]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, hDl, e0, e2, e11]
    simp
    refine lt_of_lt_of_eq (mul_pos
      (mul_pos (L.deriv_slope_pos (q 0)) (L.deriv_time_pos (q 0) (q 1)))
      (mul_pos hη0 (show 0 < (1 + q 2 ^ 2)⁻¹ by positivity))) (by ring)
  refine ⟨χ, ψ, η, hχl, hχ₀i.comp fun z z' h => ?_, hη0, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_,
    fun q hq h => ?_, hdet, ?_, fun X Y hY => ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp at h0 h1
    ext l
    fin_cases l
    exacts [hmono.injective h0, h1.resolve_right hη0.ne']
  · refine e.injective ?_
    show e _ = e _
    have hm := rimSlope_mem (g := g) hε i hr
    obtain ⟨hs0, hs1, -⟩ := slotStart_mem (g := g) i
    rw [hpos i r hr]
    simp only [hχ, comp_apply, Fin.isValue]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, arctan_zero, mul_zero,
      L.slope_eq r hr]
    exact hχ₀e _ ⟨by linarith [hm.1], by simp only [b]; linarith [hm.2]⟩
  · exact hρ.comp hTc.contMDiff.contMDiffOn hcore
  · intro q hq q' hq' h
    have h' := hVi (hGV q hq) (hGV q' hq') ((hψv q hq).symm.trans
      ((congrArg (innerMap hc w) h).trans (hψv q' hq')))
    have e0 := congrArg (fun v : Space => v 0) h'
    have e1 := congrArg (fun v : Space => v 1) h'
    have e2 := congrArg (fun v : Space => v 2) h'
    simp [hG, slabPoint] at e0 e1 e2
    obtain e0 := hmono.injective e0
    rw [← e0] at e1
    ext l
    fin_cases l
    exacts [e0, (strictMono_of_deriv_pos (L.deriv_time_pos (q 0))).injective e1,
      e2.resolve_right hη0.ne']
  · intro q hq
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    obtain ⟨⟨u, x⟩, ⟨hu, -⟩, hux⟩ := (mem_boundary_innerPiece_iff hc w (ψ q)).1 hb
    have := hopen q hq
    rw [← hψv q hq.le, ← hux, lineCollar_mem_openCore_iff hc, show u = w from hu] at this
    exact lt_irrefl w this
  · intro q hq h
    have hev : ∀ᶠ r : Space in 𝓝 q, r 1 ≤ 2 :=
      ((PiLp.continuous_apply 2 _ (1 : Fin 3)).continuousAt.eventually_lt
        continuousAt_const hq).mono
        fun r hr => hr.le
    refine Canon.PreservesOrientationAt.isPositiveFrame_single ?_ h
    refine Canon.PreservesOrientationAt.congr (preservesOrientationAt_of_det_innerMap hc
      ((hρ.comp hTc.contMDiff.contMDiffOn hcore).contMDiffAt hev) (hdet q hq))
        (.of_forall fun _ => rfl)
  · intro q hs h h'
    refine injective_innerMap hc w ?_
    have ht : L.time (q 0) (q 1) = q 1 - 2 :=
      L.time_of_window _ hs _ ⟨by linarith, by linarith⟩
    rw [hψv q h', hTcol q (by rw [ht]; linarith), innerMap_inCollar, ht,
      Manifold.halfLineCoord_mk, max_eq_left (by linarith)]
    simp only [hχ, comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  · rw [hψv q hq] at h
    have h0 := hflat _ (hGR q hq) _ ((hz _).trans_le (min_le_left _ _))
      (by simpa [hT, hG] using h)
    exact arctan_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left hη0.ne')
  · intro X Y hY
    rw [hψv _ (by simpa [flatPt_eq, slabPoint] using hY), ← legSlab_plane (C := C)]
    simp [hT, hG, flatPt_eq, slabPoint]
  · have hq : (flatPt (X, Y) : Space) 1 < 2 := by simpa [flatPt_eq, slabPoint] using hY
    have hev : ∀ᶠ r : Space in 𝓝 (flatPt (X, Y)), r 1 ≤ 2 :=
      ((PiLp.continuous_apply 2 _ (1 : Fin 3)).continuousAt.eventually_lt
        continuousAt_const hq).mono
        fun r hr => hr.le
    rw [Filter.EventuallyEq.fderiv_eq
      (show innerMap hc w ∘ ψ =ᶠ[𝓝 (flatPt (X, Y))] T from hev.mono hψv)]
    set s := L.slope X
    set t := L.time X Y
    have hl : HasDerivAt (fun τ : ℝ => flatPt (X, Y) + τ • Canon.Skein.vertical)
        Canon.Skein.vertical 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (flatPt (X, Y))
    have hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := T) (l' := fderiv ℝ T (flatPt (X, Y)))
      (by simpa using (hTc.differentiable (by simp) _).hasFDerivAt) hl
    have hline : HasDerivAt (fun τ : ℝ => slabPoint s t (η * arctan τ))
        (η • Canon.Skein.vertical) 0 := by
      have h := ((((hasDerivAt_arctan (0 : ℝ)).const_mul η).smul_const
        Canon.Skein.vertical).const_add (slabPoint s t 0))
      refine (h.congr_of_eventuallyEq (.of_forall fun τ => ?_)).congr_deriv (by simp)
      ext l
      fin_cases l <;> simp [slabPoint, Canon.Skein.vertical]
    have hslab := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := legSlab C g w)
      (l' := fderiv ℝ (legSlab C g w) (slabPoint s t 0))
      (by simpa using (hsl.differentiable (by simp) _).hasFDerivAt) hline
    have heq : fderiv ℝ T (flatPt (X, Y)) Canon.Skein.vertical =
        η • fderiv ℝ (legSlab C g w) (slabPoint s t 0) Canon.Skein.vertical := by
      rw [← map_smul]
      refine hd.unique (hslab.congr_of_eventuallyEq (.of_forall fun τ => ?_))
      simp [hT, hG, flatPt_eq, slabPoint, Canon.Skein.vertical, s, t]
    rw [heq]
    have hR' := hGR (flatPt (X, Y)) hq.le
    simp only [flatPt_eq, slabPoint, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hR'
    refine ⟨?_, fun hlow => ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_pos hη0 (vertical_legSlab_pos hrim (hRt _ hR').2)
    · rw [show Canon.Skein.vertical = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from rfl,
        fderiv_legSlab_vertical hrim.smooth hlow.le]

end GilmerMasbaum

end
