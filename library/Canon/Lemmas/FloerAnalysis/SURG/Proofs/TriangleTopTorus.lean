/-
The two small triangles on the torus of the surgery triangle as triangular regions.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.WedgeRegion
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandTriangle
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTorusCoordinates

/-!
# The two triangles on the torus

In the squeezed coordinates the meridian, the middle curve and the longitude are straight lines,
which cut off two triangles: next to the origin, and opposite in the unit square.  In affine
coordinates with the middle curve as axis and the meridian upright each is a straight wedge.  So
both are triangular regions in one chart with the three tops as vertices, and the three curves
turn along their sides as for triangles with straight sides.

## Main definitions

* `FloerAnalysis.Surgery.cornerCoord`: the affine coordinates.
* `FloerAnalysis.Surgery.cornerTriangle`: the triangle in squeezed coordinates.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.exists_cornerTriangle`: the regions.
-/

open Set Metric Function Filter Topology HeegaardFloer HeegaardFloer.ClassMaslov Manifold Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- The coordinates with the middle line as axis and the meridian upright, at the corner `m`, run
backwards for `σ = -1`. -/
def cornerCoord (σ m : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (3 / 10 + σ * p.1, m - σ * p.1 + σ * p.2)

/-- The straight wedge of width `c` in these coordinates. -/
def cornerWedge (c : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ c}

/-- The triangle at the corner `m`, in the squeezed coordinates. -/
def cornerTriangle (σ m c : ℝ) : Set (ℝ × ℝ) :=
  cornerCoord σ m '' cornerWedge c

/-- The three data of a corner: the one at the origin and the one opposite. -/
def IsCorner (σ : ℝ) (m : ℤ) (c : ℝ) : Prop :=
  σ = -1 ∧ m = 0 ∧ c = 3 / 10 ∨ σ = 1 ∧ m = 1 ∧ c = 7 / 10

theorem IsCorner.facts {σ : ℝ} {m : ℤ} {c : ℝ} (h : IsCorner σ m c) :
    σ * σ = 1 ∧ 3 / 10 + σ * c = m ∧ 3 / 10 ≤ c ∧ c ≤ 7 / 10 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num

/-- An integer within a proper interval about zero is zero. -/
theorem eq_zero_of_intCast {x : ℝ} (hx : |x| < 1) {k : ℤ} (hk : x = k) : x = 0 := by
  rw [hk, ← Int.cast_abs] at hx
  have : |k| < 1 := by exact_mod_cast hx
  rw [hk, Int.abs_lt_one_iff.1 this, Int.cast_zero]

/-- The wedge in a straight shape is the straight wedge. -/
theorem wedge_subset_cornerWedge {c : ℝ}
    (hD : HS.IsShapeData 0 c (fun _ => c) id (Icc 0 c)) :
    HS.wedge 0 c (fun _ => c) id ⊆ cornerWedge c := by
  intro p hp
  obtain ⟨-, -, a, ⟨ha, ha1⟩, h1, h2, h3⟩ := hD.exists_of_mem_wedge hp
  have hc : 0 ≤ c := h2.1.trans h2.2
  simp only [sub_zero, zero_add] at h1
  simp only [id_eq, abs_of_nonneg h2.1, h1, abs_of_nonneg (mul_nonneg ha hc)] at h3
  exact ⟨h2.1, h1 ▸ h3, h1 ▸ mul_le_of_le_one_left hc ha1⟩

/-- The straight shape. -/
theorem isShapeData_straight {c : ℝ} (hc : 0 < c) :
    HS.IsShapeData 0 c (fun _ => c) id (Icc 0 c) where
  convex := convex_Icc _ _
  zero_mem := ⟨le_rfl, hc.le⟩
  top_mem := ⟨hc.le, le_rfl⟩
  zero := rfl
  corner := rfl
  diff_strand _ _ := differentiableAt_const _
  side _ _ := by simpa using mul_pos hc hc
  diff_graph _ _ _ _ := differentiableAt_id
  pos _ _ p hp := by simpa using mul_pos hc (mul_pos hp.1 hc)
  height_mem _ _ p hp := by
    simpa using ⟨mul_nonneg hp.1 hc.le, mul_le_of_le_one_left hc.le hp.2⟩
  flat t _ := by simp

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A curve parametrised by the squeezed coordinate along a line runs along it. -/
theorem runsAlong_line (hε : 0 < ε) (hε' : ε ≤ 1) {G : ℝ × ℝ → S} {c : Circle → S}
    {ℓ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {σ : ℝ} (hσ : σ ≠ 0) (hℓ : ∀ r, HasDerivAt ℓ (σ • v) r)
    (hc : ∀ r, c (Circle.exp (squeeze (1 / 8) ε r * (2 * π))) = G (ℓ r)) (r₀ : ℝ) :
    HS.RunsAlong G c (ℓ r₀) v := by
  have hη : (0 : ℝ) < 1 / 8 := by norm_num
  have hη' : (1 / 8 : ℝ) < 1 / 2 := by norm_num
  set e := squeezeHomeo hη hη' hε hε' with he
  set g : ℝ → ℝ := fun φ => e.symm (squeeze (1 / 8) ε r₀ + φ / (2 * π)) with hg
  have hpi := Real.two_pi_pos
  have hd := deriv (squeeze (1 / 8) ε) r₀
  have hpos : 0 < deriv (squeeze (1 / 8) ε) r₀ := hε.trans_le (le_deriv_squeeze hη hη' hε' r₀)
  have h0 : g 0 = r₀ := by
    simp only [hg, zero_div, add_zero]
    rw [← squeezeHomeo_apply hη hη' hε hε' r₀, he, Homeomorph.symm_apply_apply]
  have hinv : ∀ y, squeeze (1 / 8) ε (e.symm y) = y := fun y => by
    rw [← squeezeHomeo_apply hη hη' hε hε' (e.symm y)]
    exact e.apply_symm_apply y
  have hsymm : HasDerivAt (e.symm : ℝ → ℝ) (deriv (squeeze (1 / 8) ε) r₀)⁻¹
      (squeeze (1 / 8) ε r₀) := by
    refine HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt ?_ hpos.ne'
      (Eventually.of_forall hinv)
    rw [← squeezeHomeo_apply hη hη' hε hε' r₀, he, Homeomorph.symm_apply_apply]
    exact ((contDiff_squeeze hη hη').differentiable (by simp) r₀).hasDerivAt
  have hgd : HasDerivAt g ((deriv (squeeze (1 / 8) ε) r₀)⁻¹ * (1 / (2 * π))) 0 := by
    refine hsymm.comp_of_eq 0 (((hasDerivAt_id (0 : ℝ)).div_const (2 * π)).const_add _) ?_
    simp
  refine ⟨_, hc r₀, ℓ ∘ g, (deriv (squeeze (1 / 8) ε) r₀)⁻¹ * (1 / (2 * π)) * σ,
    mul_ne_zero (mul_ne_zero (inv_ne_zero hpos.ne') (by positivity)) hσ, ?_, by simp [h0],
    Eventually.of_forall fun φ => ?_⟩
  · rw [mul_smul]
    exact (hℓ (g 0)).scomp (0 : ℝ) hgd
  · simp only [comp_apply, hg]
    rw [← hc, hinv, ← Circle.exp_add]
    congr 2
    field_simp

/-- The meridian, the middle curve and the longitude by the squeezed coordinate along them. -/
theorem line_exp (hε : 0 < ε) (hε' : ε ≤ 1) (r : ℝ) (k : ℤ) :
    F.meridianSystem (Fin.last t) (Circle.exp (squeeze (1 / 8) ε r * (2 * π))) =
        F.squeezedTorus ε (k, r) ∧
      F.middleSystem hε hε' (Fin.last t) (Circle.exp (squeeze (1 / 8) ε r * (2 * π))) =
        F.squeezedTorus ε (r, 3 / 10 + k - r) ∧
      F.longitudeSystem ε (Fin.last t) (Circle.exp (squeeze (1 / 8) ε r * (2 * π))) =
        F.squeezedTorus ε (r, k) := by
  have hd : squeeze (1 / 8) ε r * (2 * π) / (2 * π) = squeeze (1 / 8) ε r :=
    mul_div_cancel_right₀ _ Real.two_pi_pos.ne'
  have h0 : squeeze (1 / 8) ε (0 : ℝ) = 0 := by exact_mod_cast squeeze_intCast (ε := ε) 0
  refine ⟨?_, ?_, ?_⟩
  · simp only [meridianSystem, Fin.snoc_last, graphCircle]
    rw [circleDescent_exp F.periodic_meridianChart]
    simp only [meridianChart, Pi.zero_apply, hd]
    rw [show ((k : ℝ), r) = ((0 : ℝ) + (k : ℤ), r + ((0 : ℤ) : ℝ)) by simp,
      F.squeezedTorus_periodic (0, r) k 0]
    simp only [squeezedTorus, squeezePair, h0]
  · simp only [middleSystem, Fin.snoc_last, graphCircle]
    rw [circleDescent_exp (F.periodic_longitudeChart fun u => ⟨-1, by
      have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) u 1
      push_cast at this ⊢
      linarith⟩)]
    simp only [longitudeChart, hd]
    rw [diagonalHeight_squeeze (η := 1 / 8) (by norm_num) (by norm_num) hε hε',
      show (r, 3 / 10 + (k : ℝ) - r) = (r + ((0 : ℤ) : ℝ), 3 / 10 - r + (k : ℤ)) by
        refine Prod.ext ?_ ?_ <;> push_cast <;> ring,
      F.squeezedTorus_periodic (r, 3 / 10 - r) 0 k]
    rfl
  · simp only [longitudeSystem, Fin.snoc_last, graphCircle, Pi.zero_apply]
    rw [circleDescent_exp (F.periodic_longitudeChart (h := fun _ => 0) fun _ => ⟨0, by simp⟩)]
    simp only [longitudeChart, hd]
    rw [show (r, (k : ℝ)) = (r + ((0 : ℤ) : ℝ), (0 : ℝ) + (k : ℤ)) by simp,
      F.squeezedTorus_periodic (r, 0) 0 k]
    simp only [squeezedTorus, squeezePair, h0]

variable [RiemannSurface S] [PreconnectedSpace S]

/-- **A straight triangle on the torus.**  In affine coordinates `T` of the squeezed torus with
positive determinant, whose wedge lies in the bands and maps injectively, let three curves run
along the upright line, the axis and the diagonal, and `A`, `B` meet the wedge only there.  Then
the wedge is a triangular region in one chart with its corners as vertices, and the curves turn
along its sides as along straight ones. -/
theorem exists_straightTriangle (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 3 / 8 * ε ≤ F.radius)
    {T : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hT : ∀ p, T p = T 0 + L p)
    (hdet : 0 < (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 7 / 10)
    (hbands : ∀ p : ℝ × ℝ, -(1 / 20) < p.2 → p.1 < c + 1 / 20 → p.2 < p.1 + 1 / 20 →
      T p ∈ TorusModel.bands (1 / 8))
    (hTinj : ∀ p q : ℝ × ℝ, |p.1 - q.1| < 1 → |p.2 - q.2| < 1 →
      (∃ k : ℤ, (T p).1 - (T q).1 = k) → (∃ l : ℤ, (T p).2 - (T q).2 = l) → p = q)
    {A B : Set S} (hA : ∀ p ∈ cornerWedge c, F.squeezedTorus ε (T p) ∈ A → p.1 = c)
    (hB : ∀ p ∈ cornerWedge c, F.squeezedTorus ε (T p) ∈ B → p.2 = 0 ∨ p.2 = p.1)
    {α β γ : Circle → S}
    (hα : ∀ s, HS.RunsAlong (F.squeezedTorus ε ∘ T) α (c, s) (0, 1))
    (hβ : ∀ r, HS.RunsAlong (F.squeezedTorus ε ∘ T) β (r, 0) (1, 0))
    (hγ : ∀ r, HS.RunsAlong (F.squeezedTorus ε ∘ T) γ (r, r) (1, 1)) :
    ∃ (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ) (K : Set S)
      (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ),
      IsTriangleRegion K A B Φ Ψ ∧
      K ⊆ F.squeezedTorus ε '' (T '' cornerWedge c) ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ K ⊆ φ.source ∧
      Ψ (-Complex.I) = F.squeezedTorus ε (T (c, 0)) ∧
      Ψ (-1) = F.squeezedTorus ε (T (0, 0)) ∧ Ψ Complex.I = F.squeezedTorus ε (T (c, c)) ∧
      Isotopy.IsEdgeTurns φ Ψ α β γ σa σb σc La Lb Lc := by
  have hT' : T = fun p => T 0 + L p := funext hT
  have hTs : ∀ p, HasFDerivAt T L p := fun p => by
    rw [hT']; exact L.hasFDerivAt.const_add _
  set G : ℝ × ℝ → S := F.squeezedTorus ε ∘ T with hG
  set W : Set (ℝ × ℝ) := {p | -(1 / 20) < p.2 ∧ p.1 < c + 1 / 20 ∧ p.2 < p.1 + 1 / 20} with hW
  have hWo : IsOpen W := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd (continuous_fst.add continuous_const)))
  have hcross : ∀ p ∈ W, squeezePair ε (T p) ∈ cross F.radius := fun p hp =>
    squeezePair_mem_cross hε hr (hbands p hp.1 hp.2.1 hp.2.2)
  have hloc : ∀ p ∈ W, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G p := fun p hp =>
    (F.squeezedTorus_pos hε hε1 (hcross p hp)).1.contMDiffAt.comp p
      (by rw [hT']; exact (contDiff_const.add L.contDiff).contMDiff.contMDiffAt)
  have hGs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 G W := fun p hp =>
    ((hloc p hp).of_le (by simp)).contMDiffWithinAt
  have hinj : InjOn G W := by
    rintro p hp q hq he
    obtain ⟨hk, hl⟩ := F.squeezedTorus_injective hε hε1 (hcross p hp) (hcross q hq) he
    obtain ⟨p1, p2, p3⟩ := hp
    obtain ⟨q1, q2, q3⟩ := hq
    exact hTinj p q (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
      hk hl
  have hpos : ∀ p ∈ W, 0 < HS.bandArea G (G p) p := by
    intro p hp
    obtain ⟨hd, harea⟩ := F.squeezedTorus_pos hε hε1 (hcross p hp)
    have hdG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p :=
      (hloc p hp).mdifferentiableAt (by simp)
    set L₀ : ℝ × ℝ →L[ℝ] ℂ :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.squeezedTorus ε) (T p)
    have e : ∀ v, fderiv ℝ (fun r => chartAt ℂ (G p) (G r)) p v = L₀ (L v) := fun v => by
      have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p =
          fderiv ℝ (fun r => chartAt ℂ (G p) (G r)) p := by
        rw [hdG.mfderiv]
        simp [mfld_simps, Function.comp_def]
        rfl
      have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p v =
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.squeezedTorus ε) (T p)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T p v) :=
        mfderiv_comp_apply p (hd.mdifferentiableAt (by simp))
          (hTs p).hasMFDerivAt.mdifferentiableAt v
      rw [(hTs p).hasMFDerivAt.mfderiv] at h2
      exact (DFunLike.congr_fun h1.symm v).trans h2
    rw [HS.bandArea, e, e, Isotopy.signedArea_map]
    exact mul_pos hdet harea
  -- the wedge
  have hD := isShapeData_straight hc
  have hwed := wedge_subset_cornerWedge hD
  have hTW : cornerWedge c ⊆ W := fun p ⟨h1, h2, h3⟩ =>
    ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨Φ, Ψ, pos, hreg, hcont, hmap, hΨ, hx, hv, hy, hright, hupper, hlower⟩ :=
    HS.exists_wedgeRegion hWo hGs hinj hpos hD (hwed.trans hTW)
      (A := A) (B := B) (fun p hp => hA p (hwed hp)) (fun p hp => hB p (hwed hp))
  -- one chart
  set P : Set (ℝ × ℝ) := cornerWedge c
  set Kc : Set (ℝ × ℝ) := {p | -(1 / 40) ≤ p.2 ∧ p.1 ≤ c + 1 / 40 ∧ p.2 ≤ p.1 + 1 / 40}
  have hKW : Kc ⊆ W := fun p ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, by linarith⟩
  have hhalf : ∀ (f : ℝ × ℝ →ₗ[ℝ] ℝ) (a : ℝ), Convex ℝ {p | f p ≤ a} := fun f a =>
    convex_halfSpace_le f.isLinear a
  have hKc : Convex ℝ Kc := by
    have := (hhalf (-(LinearMap.snd ℝ ℝ ℝ)) (1 / 40)).inter
      ((hhalf (LinearMap.fst ℝ ℝ ℝ) (c + 1 / 40)).inter
        (hhalf (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ) (1 / 40)))
    convert this using 1
    ext p
    simp [Kc, neg_le, add_comm]
  have hcompact : ∀ (K : Set (ℝ × ℝ)), IsClosed K →
      K ⊆ Icc (-1) 2 ×ˢ Icc (-1) 2 → IsCompact K := fun K h1 h2 =>
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset h1 h2
  have hKcomp : IsCompact Kc := hcompact Kc
    ((isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le continuous_snd (continuous_fst.add continuous_const))))
    fun p ⟨h1, h2, h3⟩ => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hPint : P ⊆ interior Kc := by
    refine fun p ⟨h1, h2, h3⟩ => interior_maximal (s := Kc)
      (t := {p : ℝ × ℝ | -(1 / 40) < p.2 ∧ p.1 < c + 1 / 40 ∧ p.2 < p.1 + 1 / 40})
      (fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩)
      ((isOpen_lt continuous_const continuous_snd).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_snd (continuous_fst.add continuous_const))))
      ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨φ, hφ, hsrc⟩ := Isotopy.exists_chart_of_injOn hKcomp hKc
    ⟨(0, 0), hPint ⟨le_rfl, le_rfl, hc.le⟩⟩ (hGs.continuousOn.mono hKW) (hinj.mono hKW)
  have hPconv : Convex ℝ P := by
    have := (hhalf (-(LinearMap.snd ℝ ℝ ℝ)) 0).inter
      ((hhalf (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ) 0).inter
        (hhalf (LinearMap.fst ℝ ℝ ℝ) c))
    convert this using 1
    ext p
    simp [P, cornerWedge]
  have hPcomp : IsCompact P := hcompact P
    ((isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_fst continuous_const)))
    fun p ⟨h1, h2, h3⟩ => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- the three curves
  obtain ⟨σa, σb, σc, La, Lb, Lc, ha, hc', hb, cLa, cLc, cLb, tLa, tLc, tLb, wx, wy, wv⟩ :=
    HS.exists_wedgeDirections hφ isOpen_interior hPint hPcomp hPconv
      (hGs.mono (interior_subset.trans hKW))
      (fun p hp => hsrc (mem_image_of_mem G hp))
      (fun p hp => hpos p (hTW hp)) hD hwed hcont hmap hΨ hv hy hright hupper hlower
      (by simpa using continuousOn_const) (by simpa using continuousOn_const) (by simp)
      (α := α) (β := β) (γ := γ)
      (fun p _ _ e => by
        rw [show p = (c, p.2) from Prod.ext e rfl]
        simpa using hα p.2)
      (fun p _ e => by
        rw [show p = (p.1, 0) from Prod.ext rfl e]
        exact hβ p.1)
      (fun p _ e => by
        rw [show p = (p.1, p.1) from Prod.ext rfl e]
        simpa using hγ p.1)
  have hturn : ∀ L : ℝ, Complex.exp ((2 * (L - π) : ℝ) * Complex.I) =
      Complex.exp ((2 * L : ℝ) * Complex.I) := fun L => by
    rw [show ((2 * (L - π) : ℝ) : ℂ) * Complex.I =
      ((2 * L : ℝ) : ℂ) * Complex.I - 2 * π * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hI : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  refine ⟨Φ, Ψ, φ, _, σa, σb, σc, fun s => La s - π, Lb, Lc, hreg, ?_, hφ,
    (image_mono (hwed.trans hPint)).trans hsrc, ?_, ?_, ?_,
    ⟨ha, hc', hb, cLa.sub continuousOn_const, cLc, cLb, fun s hs => (tLa s hs).trans
      (hturn _).symm, tLc, tLb, by simpa [sub_sub_eq_add_sub, sub_add_eq_add_sub] using wx, wy,
      by simpa [sub_sub_eq_add_sub, sub_add_eq_add_sub] using wv⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, mem_image_of_mem _ (hwed hp), rfl⟩
  · rw [hΨ _ (hI _ (by simp)), hx]; rfl
  · rw [hΨ _ (hI _ (by simp)), hy]; rfl
  · rw [hΨ _ (hI _ (by simp)), hv]; rfl

/-- **The triangles on the torus** are triangular regions in charts, with the tops as vertices,
and the three curves turn along their sides as along straight ones. -/
theorem exists_cornerTriangle (hε : 0 < ε) (hε' : ε < 1 / 2) (hr : ε ≤ F.radius) {σ : ℝ} {m : ℤ}
    {c : ℝ} (hσmc : IsCorner σ m c) :
    ∃ (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ) (K : Set S)
      (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ),
      IsTriangleRegion K (circleSet F.meridianSystem)
        (circleSet (F.middleSystem hε (hε'.le.trans (by norm_num))) ∪
          circleSet (F.longitudeSystem ε)) Φ Ψ ∧
      K ⊆ F.squeezedTorus ε '' cornerTriangle σ m c ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ K ⊆ φ.source ∧
      Ψ (-Complex.I) = F.torus (0, 3 / 10 * ε) ∧ Ψ (-1) = F.torus (3 / 10 * ε, 0) ∧
      Ψ Complex.I = F.torus (0, 0) ∧
      Isotopy.IsEdgeTurns φ Ψ (F.meridianSystem (Fin.last t))
        (F.middleSystem hε (hε'.le.trans (by norm_num)) (Fin.last t))
        (F.longitudeSystem ε (Fin.last t)) σa σb σc La Lb Lc := by
  have hε1 : ε ≤ 1 := hε'.le.trans (by norm_num)
  obtain ⟨hσ2, hσc, hc0, hc1⟩ := hσmc.facts
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ2
  have habsσ : ∀ x : ℝ, |σ * x| = |x| := fun x => by
    rcases mul_self_eq_one_iff.1 hσ2 with e | e <;> simp [e]
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (σ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (-(σ • ContinuousLinearMap.fst ℝ ℝ ℝ) + σ • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hbands : ∀ p : ℝ × ℝ, -(1 / 20) < p.2 → p.1 < c + 1 / 20 → p.2 < p.1 + 1 / 20 →
      cornerCoord σ m p ∈ TorusModel.bands (1 / 8) := by
    intro p h1 h2 h3
    by_cases hh : c - p.1 < 3 / 8
    · refine Or.inl ⟨m, ?_⟩
      rw [show (cornerCoord σ m p).1 - (m : ℝ) = σ * (p.1 - c) by
        simp only [cornerCoord]; linarith, habsσ, abs_lt]
      constructor <;> linarith
    · refine Or.inr ⟨m, ?_⟩
      rw [show (cornerCoord σ m p).2 - (m : ℝ) = σ * (p.2 - p.1) by
        simp only [cornerCoord]; ring, habsσ, abs_lt]
      constructor <;> linarith
  have hcross : ∀ p ∈ cornerWedge c, squeezePair ε (cornerCoord σ m p) ∈ cross F.radius :=
    fun p ⟨h1, h2, h3⟩ => squeezePair_mem_cross hε (by linarith)
      (hbands p (by linarith) (by linarith) (by linarith))
  have hd : ∀ r : ℝ, HasDerivAt (fun r => σ * (r - 3 / 10)) σ r := fun r => by
    simpa using ((hasDerivAt_id r).sub_const (3 / 10 : ℝ)).const_mul σ
  have key : ∀ x : ℝ, 3 / 10 + σ * (σ * (x - 3 / 10)) = x := fun x => by
    rw [← mul_assoc, hσ2]; ring
  have hback : ∀ x : ℝ, σ * ((3 / 10 + σ * x) - 3 / 10) = x := fun x => by
    rw [add_sub_cancel_left, ← mul_assoc, hσ2, one_mul]
  obtain ⟨Φ, Ψ, φ, K, σa, σb, σc, La, Lb, Lc, hreg, hK, hφ, hsrc, hx, hy, hv, hedge⟩ :=
    F.exists_straightTriangle hε hε1 (by linarith) (T := cornerCoord σ m) (L := L)
      (fun p => by
        simp only [cornerCoord, hL, ContinuousLinearMap.prod_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, neg_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Prod.mk_add_mk, mul_zero, add_zero, sub_zero]
        refine Prod.ext rfl ?_
        ring)
      (by simp [hL, hσ2]) (by linarith) hc1 hbands
      (fun p q h1 h2 ⟨k, hk⟩ ⟨l, hl⟩ => by
        simp only [cornerCoord] at hk hl
        have e1 : σ * (p.1 - q.1) = 0 :=
          eq_zero_of_intCast (k := k) (by rwa [habsσ]) (by rw [← hk]; ring)
        have e2 : σ * (p.2 - q.2) = 0 :=
          eq_zero_of_intCast (k := l) (by rwa [habsσ]) (by rw [← hl]; linarith)
        exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hσ0))
          (sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hσ0)))
      (A := circleSet F.meridianSystem)
      (B := circleSet (F.middleSystem hε hε1) ∪ circleSet (F.longitudeSystem ε))
      (fun p hp hpA => by
        obtain ⟨k, hk⟩ := (F.squeezedTorus_mem_meridianSystem_iff hε hε1 (hcross p hp)).1 hpA
        obtain ⟨h1, h2, h3⟩ := hp
        have h0 : σ * (p.1 - c) = 0 := eq_zero_of_intCast (k := k - m)
          (by rw [habsσ, abs_lt]; constructor <;> linarith)
          (by simp only [cornerCoord] at hk; push_cast; linarith)
        exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hσ0))
      (fun p hp hpB => by
        rcases hpB with hpB | hpB
        · obtain ⟨k, hk⟩ := (F.squeezedTorus_mem_middleSystem_iff hε hε1 hr (hcross p hp)).1 hpB
          obtain ⟨h1, h2, h3⟩ := hp
          have h0 : σ * p.2 = 0 := eq_zero_of_intCast (k := k - m)
            (by rw [habsσ, abs_lt]; constructor <;> linarith)
            (by simp only [cornerCoord] at hk; push_cast; linarith)
          exact Or.inl ((mul_eq_zero.1 h0).resolve_left hσ0)
        · obtain ⟨k, hk⟩ := (F.squeezedTorus_mem_longitudeSystem_iff hε hε'
            (hcross p hp)).1 hpB
          obtain ⟨h1, h2, h3⟩ := hp
          have h0 : σ * (p.2 - p.1) = 0 := eq_zero_of_intCast (k := k - m)
            (by rw [habsσ, abs_lt]; constructor <;> linarith)
            (by simp only [cornerCoord] at hk; push_cast; linarith)
          exact Or.inr (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hσ0)))
      (α := F.meridianSystem (Fin.last t)) (β := F.middleSystem hε hε1 (Fin.last t))
      (γ := F.longitudeSystem ε (Fin.last t))
      (fun s => by
        have h := runsAlong_line hε hε1 hσ0 (G := F.squeezedTorus ε ∘ cornerCoord σ m)
          (c := F.meridianSystem (Fin.last t)) (ℓ := fun r => (c, σ * (r - 3 / 10)))
          (v := (0, 1)) (fun r => by simpa using (hasDerivAt_const r c).prodMk (hd r))
          (fun r => by
            rw [(F.line_exp hε hε1 r m).1]
            simp only [comp_apply, cornerCoord, hσc, ← mul_assoc, hσ2]
            congr 2
            linarith)
          (3 / 10 + σ * s)
        simpa only [hback] using h)
      (fun s => by
        have h := runsAlong_line hε hε1 hσ0 (G := F.squeezedTorus ε ∘ cornerCoord σ m)
          (c := F.middleSystem hε hε1 (Fin.last t)) (ℓ := fun r => (σ * (r - 3 / 10), 0))
          (v := (1, 0)) (fun r => by simpa using (hd r).prodMk (hasDerivAt_const r (0 : ℝ)))
          (fun r => by
            rw [(F.line_exp hε hε1 r m).2.1]
            simp only [comp_apply, cornerCoord, ← mul_assoc, hσ2]
            ring_nf)
          (3 / 10 + σ * s)
        simpa only [hback] using h)
      (fun s => by
        have h := runsAlong_line hε hε1 hσ0 (G := F.squeezedTorus ε ∘ cornerCoord σ m)
          (c := F.longitudeSystem ε (Fin.last t))
          (ℓ := fun r => (σ * (r - 3 / 10), σ * (r - 3 / 10)))
          (v := (1, 1)) (fun r => by simpa using (hd r).prodMk (hd r))
          (fun r => by
            rw [(F.line_exp hε hε1 r m).2.2]
            simp only [comp_apply, cornerCoord, key]
            ring_nf)
          (3 / 10 + σ * s)
        simpa only [hback] using h)
  refine ⟨Φ, Ψ, φ, K, σa, σb, σc, La, Lb, Lc, hreg, hK, hφ, hsrc, ?_, ?_, ?_, hedge⟩
  · rw [hx, ← F.squeezedTorus_first]
    simp only [cornerCoord, mul_zero, add_zero, hσc]
    rw [show (m : ℝ) - σ * c = 3 / 10 by linarith,
      show ((m : ℝ), (3 / 10 : ℝ)) = ((0 : ℝ) + (m : ℤ), 3 / 10 + ((0 : ℤ) : ℝ)) by simp,
      F.squeezedTorus_periodic (0, 3 / 10) m 0]
  · rw [hy, ← F.squeezedTorus_second]
    simp only [cornerCoord, mul_zero, add_zero, sub_zero]
    rw [show ((3 / 10 : ℝ), (m : ℝ)) = (3 / 10 + ((0 : ℤ) : ℝ), (0 : ℝ) + (m : ℤ)) by simp,
      F.squeezedTorus_periodic (3 / 10, 0) 0 m]
  · rw [hv, ← F.squeezedTorus_zero_zero (ε := ε)]
    simp only [cornerCoord, hσc, sub_add_cancel]
    rw [show ((m : ℝ), (m : ℝ)) = ((0 : ℝ) + (m : ℤ), (0 : ℝ) + (m : ℤ)) by simp,
      F.squeezedTorus_periodic (0, 0) m m]

end TriangleFrame

end FloerAnalysis.Surgery

end
