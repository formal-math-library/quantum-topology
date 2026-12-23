/-
The ends of a boundary tangle at a collared boundary edge are made transverse to the edge away
from a closed set.
-/
import Canon.Lemmas.Skein.BigonCharts
import Canon.Lemmas.Skein.EndNormal.Main
import Canon.Skein.Bigon

/-!
# Ends transverse to a collared edge, off a closed set

A band whose end lies on the boundary edge `x = 0` of a collar `κ` may leave it tangentially.  If
it does, a small multiple of the distance from the end is added to `x` near the end
(`Skein.KRel.exists_isotopicB_endWindow`); the moved points stay next to the end segment, hence
off a given closed set which the band misses.

## Main results

* `Skein.IntervalMain.isOrientedHalfDisc_collar`: half-disc charts along a collar.
* `Skein.IntervalMain.exists_isotopicB_tiltEnd`: one end.
* `Skein.IntervalMain.exists_isotopicB_tiltEnds`: the ends of a set, in a collar.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Skein.KRel

noncomputable section

namespace Skein.IntervalMain

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {κ : Icc (0 : ℝ) 1 × ℝ → S}

/-- A collar with its first coordinate run over the half-line is a half-disc chart at every
point of the collared edge. -/
theorem isOrientedHalfDisc_collar (hκ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ κ)
    (hinj : Injective κ) (hpres : Bigon.orientation.Preserves o κ)
    (hbd : ∀ z, (z.1 : ℝ) < 1 → (κ z ∈ (𝓡∂ 2).boundary S ↔ (z.1 : ℝ) = 0)) (b : ℝ) :
    IsOrientedHalfDisc o (κ ∘ Bigon.leftChart 1 b) := by
  obtain ⟨hs, ho, hi, -⟩ := Bigon.isOrientedHalfDisc_leftChart one_pos b
  refine ⟨hκ.comp hs, fun x => (hpres _).comp (ho x) (hκ.mdifferentiable (by simp) _)
    (hs.mdifferentiable (by simp) _), hinj.comp_injOn hi, fun x => ?_⟩
  have h1 : 0 < 1 + x.1 0 := by have := x.2; linarith
  have hlt : ((Bigon.leftChart 1 b x).1 : ℝ) < 1 := by
    rw [Bigon.leftChart_fst_coe, div_lt_one h1]
    linarith
  show κ (Bigon.leftChart 1 b x) ∈ _ ↔ _
  rw [hbd _ hlt, Bigon.leftChart_fst_coe, div_eq_zero_iff]
  simp [h1.ne']

variable [T2Space S]

/-- **One end is made transverse to the boundary, off a closed set.** -/
theorem exists_isotopicB_tiltEnd {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) {j : Fin m} {e : Bool} {w ρ y₀ : ℝ}
    (hw : 0 < w) (hw4 : w ≤ 1 / 4) (hρ : 0 < ρ)
    (hrib : ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (fromEnd e τ, s) = ((a j (fromEnd e τ, 0)).1, (a j (fromEnd e τ, 0)).2 + ρ * s))
    (hy₀ : |y₀| < 3) (hend : (a j (fromEnd e 0, 0)).1 = ψ (halfPlanePt 0 y₀))
    {K : Set (S × ℝ)} (hK : IsClosed K) (hKj : Disjoint (a j '' bandRect) K) :
    ∃ (a₁ : Fin m → ℝ × ℝ → S × ℝ) (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a₁)
      (w₁ : ℝ) (X₁ Y₁ : ℝ → ℝ),
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
      0 < w₁ ∧ w₁ ≤ w ∧ ContDiff ℝ ∞ X₁ ∧ X₁ 0 = 0 ∧ 0 < deriv X₁ 0 ∧
      (∀ τ ∈ Icc (0 : ℝ) w₁, 0 ≤ X₁ τ ∧
        (a₁ j (fromEnd e τ, 0)).1 = ψ (halfPlanePt (X₁ τ) (Y₁ τ))) ∧
      (∀ τ ∈ Icc (0 : ℝ) w₁, ∀ s ∈ Icc (-1 : ℝ) 1, a₁ j (fromEnd e τ, s) =
        ((a₁ j (fromEnd e τ, 0)).1, (a₁ j (fromEnd e τ, 0)).2 + ρ * s)) ∧
      Disjoint (a₁ j '' bandRect) K ∧ a₁ j (fromEnd e 0, 0) = a j (fromEnd e 0, 0) ∧
      ∀ j' p, (j' = j → 1 / 2 < fromEnd e p.1) → a₁ j' p = a j' p := by
  -- the core near the end
  have hline : ContDiff ℝ ∞ fun τ : ℝ => ((fromEnd e τ, 0) : ℝ × ℝ) :=
    (contDiff_fromEnd e).prodMk contDiff_const
  have hmaps : ∀ τ ∈ Icc (0 : ℝ) w, ((fromEnd e τ, 0) : ℝ × ℝ) ∈ bandRect := fun τ hτ =>
    ⟨fromEnd_mem_Icc e ⟨hτ.1, by linarith [hτ.2]⟩, by norm_num, by norm_num⟩
  have hcore : ContMDiffOn 𝓘(ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun τ => a j (fromEnd e τ, 0))
      (Icc (0 : ℝ) w) := (hp.1.2.1 j).comp hline.contMDiff.contMDiffOn hmaps
  obtain ⟨w₁, X, Y, hw₁, hw₁w, hX, hY, hX0, hY0, hXY⟩ :=
    hψ.exists_coords hw (contMDiff_fst.comp_contMDiffOn hcore) hend
  set h₀ : ℝ := (a j (fromEnd e 0, 0)).2 with hh₀
  obtain ⟨Z, hZ, hZe⟩ := exists_contDiff_extension_Icc hw
    (f := fun τ => ((a j (fromEnd e τ, 0)).2 - h₀) / (4 * ρ))
    ((((contMDiff_snd.comp_contMDiffOn hcore).contDiffOn).sub contDiffOn_const).div_const _)
  have hZ0 : Z 0 = 0 := by simp [hZe 0 ⟨le_rfl, hw.le⟩, ← hh₀]
  set f : ℝ → ℝ := fun z => h₀ + 4 * ρ * z with hfdef
  have hf : IsHeightChange f := by
    refine ⟨by fun_prop, fun h => ?_⟩
    have hd : HasDerivAt f (4 * ρ * 1) h :=
      ((hasDerivAt_id h).const_mul (4 * ρ)).const_add h₀
    rw [hd.deriv]
    positivity
  -- a window inside the box of the chart
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), X τ < 1 ∧ |Y τ| < 3 ∧ |Z τ| < 1 :=
    (hX.continuous.continuousAt.eventually (gt_mem_nhds (by rw [hX0]; norm_num))).and
      ((hY.continuous.abs.continuousAt.eventually (gt_mem_nhds (by simpa [hY0] using hy₀))).and
        (hZ.continuous.abs.continuousAt.eventually (gt_mem_nhds (by simp [hZ0]))))
  obtain ⟨r, hr, hrbox⟩ := exists_pos_forall_Icc_of_eventually hev
  set w₂ : ℝ := min w₁ r with hw₂def
  have hw₂ : 0 < w₂ := lt_min hw₁ hr
  have hw₂w : w₂ ≤ w := (min_le_left _ _).trans hw₁w
  have hsub₁ : ∀ τ ∈ Icc (0 : ℝ) w₂, τ ∈ Icc (0 : ℝ) w₁ := fun τ hτ =>
    ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hsub : ∀ τ ∈ Icc (0 : ℝ) w₂, τ ∈ Icc (0 : ℝ) w := fun τ hτ => ⟨hτ.1, hτ.2.trans hw₂w⟩
  have hwin : ∀ τ ∈ Icc (0 : ℝ) w₂, ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (fromEnd e τ, s) = halfChart ψ f (curveRibbon X Y Z (τ, s)) := by
    intro τ hτ s hs
    rw [hrib τ (hsub τ hτ) s hs]
    refine Prod.ext (hXY τ (hsub₁ τ hτ)).2 ?_
    show (a j (fromEnd e τ, 0)).2 + ρ * s = h₀ + 4 * ρ * (Z τ + s / 4)
    rw [hZe τ (hsub τ hτ)]
    field_simp
    ring
  have hXpos : ∀ τ ∈ Ioc (0 : ℝ) w₂, 0 < X τ := by
    intro τ hτ
    obtain ⟨hnn, hpt⟩ := hXY τ (hsub₁ τ ⟨hτ.1.le, hτ.2⟩)
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hb : (a j (fromEnd e τ, 0)).1 ∈ (𝓡∂ 2).boundary S := by
      rw [show (a j (fromEnd e τ, 0)).1 = ψ (halfPlanePt (X τ) (Y τ)) from hpt]
      refine (hψ.2.2.2 _).2 ?_
      show (halfPlanePt (X τ) (Y τ)).val 0 = 0
      rw [halfPlanePt_val_zero, ← h0, max_self]
    have hb' := (hp.1.2.2.2.2.1 j _ (hmaps τ (hsub τ ⟨hτ.1.le, hτ.2⟩))).1
      (TangleStack.mem_boundary_prod_real_iff.2 hb)
    have hτ4 : τ ≤ 1 / 4 := hτ.2.trans (hw₂w.trans hw4)
    cases e <;> simp only [fromEnd_false, fromEnd_true] at hb' <;>
      rcases hb' with h | h <;> linarith [hτ.1]
  have hw₂1 : w₂ < 1 := lt_of_le_of_lt (hw₂w.trans hw4) (by norm_num)
  have himm : deriv X 0 ≠ 0 ∨ deriv Y 0 ≠ 0 :=
    deriv_ne_zero_of_endWindow hψ hf hp hw₂ hw₂1.le hwin hX hY hZ
      fun τ hτ => (hXY τ (hsub₁ τ hτ)).1
  rcases (deriv_nonneg_of_pos_Ioc hX hX0 hw₂ hXpos).lt_or_eq with hpos | hzero
  · exact ⟨a, hp, w₂, X, Y, fun σ => StatedTangle.IsotopicB.refl _, hw₂, hw₂w, hX, hX0, hpos,
      fun τ hτ => hXY τ (hsub₁ τ hτ), fun τ hτ s hs => hrib τ (hsub τ hτ) s hs, hKj, rfl,
      fun _ _ _ => rfl⟩
  -- the box about the end off the set and free of other points of the tangle
  have hY' : deriv Y 0 ≠ 0 := himm.resolve_left (fun h => h hzero.symm)
  obtain ⟨r₁, hr₁, hder⟩ := exists_pos_forall_Icc_of_eventually
    ((hY.continuous_deriv (by simp)).continuousAt.eventually_ne hY')
  set w' : ℝ := min w₂ r₁
  have hw' : 0 < w' := lt_min hw₂ hr₁
  have hw'w₂ : w' ≤ w₂ := min_le_left _ _
  have hsub' : ∀ τ ∈ Icc (0 : ℝ) w', τ ∈ Icc (0 : ℝ) w₂ := fun τ hτ => ⟨hτ.1, hτ.2.trans hw'w₂⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) w₂ := ⟨le_rfl, hw₂.le⟩
  have hseg : ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (fromEnd e 0, s) = halfChart ψ f ((0, Y 0), Z 0 + s / 4) := by
    intro s hs
    rw [hwin 0 h00 s hs, curveRibbon, hX0]
  obtain ⟨η, hη, hηbox⟩ := exists_pos_forall_eq_endWindow hψ.1.continuous hf.1.continuous hp j e
    hw' hseg
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x y z : ℝ, |x| ≤ δ → |y - Y 0| ≤ δ →
      |z - Z 0| ≤ δ → ∀ s ∈ Icc (-1 : ℝ) 1, halfChart ψ f ((x, y), z + s / 4) ∉ K := by
    have hcont : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ =>
        halfChart ψ f ((q.1.1, q.1.2.1), q.1.2.2 + q.2 / 4) := by
      refine Continuous.prodMk (hψ.1.continuous.comp (continuous_halfPlanePt.comp ?_))
        (hf.1.continuous.comp ?_) <;> fun_prop
    have hloc : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ᶠ q : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (((0 : ℝ), Y 0, Z 0), s),
        halfChart ψ f ((q.1.1, q.1.2.1), q.1.2.2 + q.2 / 4) ∈ Kᶜ := fun s hs =>
      hcont.continuousAt.eventually (hK.isOpen_compl.mem_nhds (by
        show halfChart ψ f ((0, Y 0), Z 0 + s / 4) ∉ K
        rw [← hseg s hs]
        exact disjoint_left.1 hKj
          ⟨(fromEnd e 0, s), ⟨(hmaps 0 ⟨le_rfl, hw.le⟩).1, hs⟩, rfl⟩))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun (q : ℝ × ℝ × ℝ) (s : ℝ) =>
          halfChart ψ f ((q.1, q.2.1), q.2.2 + s / 4) ∈ Kᶜ) hloc)
    refine ⟨ε / 2, half_pos hε, fun x y z hx hy hz s hs => hball (y := (x, y, z)) ?_ s hs⟩
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  set η' : ℝ := min η δ
  have hη' : 0 < η' := lt_min hη hδ
  -- the moving part of the window
  have hnear : ∀ᶠ τ in 𝓝 (0 : ℝ),
      |X τ| < η' / 2 ∧ |Y τ - Y 0| < η' ∧ |Z τ - Z 0| < η' :=
    (hX.continuous.abs.continuousAt.eventually (gt_mem_nhds (by simp [hX0, hη']))).and
      (((hY.continuous.sub continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds (by simp [hη']))).and
      ((hZ.continuous.sub continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds (by simp [hη']))))
  obtain ⟨r₂, hr₂, hnear₀⟩ := exists_pos_forall_Icc_of_eventually hnear
  set v : ℝ := min (min (w' / 2) r₂) (η' / 2) with hv
  have hv0 : 0 < v := lt_min (lt_min (half_pos hw') hr₂) (half_pos hη')
  have hvw' : v < w' :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hw')
  have hvr₂ : v ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hvη : v ≤ η' / 2 := min_le_right _ _
  obtain ⟨β, hβ, hβ01, hβ1, hβ0⟩ := exists_contDiff_cutoff hv0
  set X' : ℝ → ℝ → ℝ := fun u τ => X τ + u * (β τ * τ) with hX'def
  have hX'0 : X' 0 = X := by funext τ; simp [hX'def]
  have hbump : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) w',
      0 ≤ u * (β τ * τ) ∧ u * (β τ * τ) ≤ τ ∧ (v ≤ τ → u * (β τ * τ) = 0) := fun u hu τ hτ =>
    ⟨mul_nonneg hu.1 (mul_nonneg (hβ01 τ).1 hτ.1),
      (mul_le_of_le_one_left (mul_nonneg (hβ01 τ).1 hτ.1) hu.2).trans
        (mul_le_of_le_one_left hτ.1 (hβ01 τ).2), fun h => by simp [hβ0 τ h]⟩
  have hwin0 : ∀ τ ∈ Icc (0 : ℝ) w', ∀ u ∈ Icc (0 : ℝ) 1, τ ≤ v →
      |X' u τ| ≤ η' ∧ |Y τ - Y 0| ≤ η' ∧ |Z τ - Z 0| ≤ η' := by
    intro τ hτ u hu hτv
    obtain ⟨h1, h2, h3⟩ := hnear₀ τ ⟨hτ.1, hτv.trans hvr₂⟩
    obtain ⟨c1, c2, -⟩ := hbump u hu τ hτ
    refine ⟨?_, h2.le, h3.le⟩
    show |X τ + u * (β τ * τ)| ≤ η'
    rw [abs_le]
    have h1' := abs_lt.1 h1
    constructor <;> linarith
  have hw'4 : w' ≤ 1 / 4 := hw'w₂.trans (hw₂w.trans hw4)
  obtain ⟨a₁, h₁, hiso, hwin₁, hoff, -⟩ := exists_isotopicB_endWindow hψ hf hp (j := j) (e := e)
    (w := w') (v := v) (η := η') (X := X') (Y := fun _ => Y) (Z := fun _ => Z)
    ⟨hv0.le, hvw', lt_of_le_of_lt hw'w₂ hw₂1⟩
    (fun x y z s hx hy hz hs h => hηbox x y z s (hx.trans (min_le_left _ _))
      (hy.trans (min_le_left _ _)) (hz.trans (min_le_left _ _)) hs h)
    (fun τ hτ s hs => by rw [hX'0]; exact hwin τ (hsub' τ hτ) s hs)
    ((hX.comp contDiff_snd).add
      (contDiff_fst.mul ((hβ.comp contDiff_snd).mul contDiff_snd)))
    (hY.comp contDiff_snd) (hZ.comp contDiff_snd)
    (fun u hu τ hτ => ⟨by simp [hX'def, hβ0 τ hτ.1], rfl, rfl⟩)
    (fun u _ => by simp [hX'def, hX0])
    (fun u hu τ hτ => by
      have h1 := hXpos τ ⟨hτ.1, hτ.2.trans hw'w₂⟩
      have h2 := (hbump u hu τ ⟨hτ.1.le, hτ.2⟩).1
      show 0 < X τ + u * (β τ * τ)
      linarith)
    (fun u _ => rfl)
    (fun u _ τ hτ => Or.inr (hder τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩))
    (fun u hu τ hτ s hs => by
      obtain ⟨b1, b2, b3⟩ := hrbox τ ⟨hτ.1, (hsub' τ hτ).2.trans (min_le_right _ _)⟩
      obtain ⟨c1, c2, -⟩ := hbump u hu τ hτ
      have hnn := (hXY τ (hsub₁ τ (hsub' τ hτ))).1
      have hb3 := abs_lt.1 b3
      exact ⟨add_nonneg hnn c1, by
          show X τ + u * (β τ * τ) ≤ 3
          linarith [hτ.2], b2.le,
        by show -3 ≤ Z τ + s / 4; linarith [hs.1],
        by show Z τ + s / 4 ≤ 3; linarith [hs.2]⟩)
    (fun u _ τ hτ τ' hτ' _ h2 => injOn_Icc_of_deriv_ne_zero hY
      (fun t ht => hder t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩) hτ hτ' h2)
    (fun u hu τ hτ => hwin0 τ ⟨hτ.1, hτ.2.trans hvw'.le⟩ u hu hτ.2)
  -- the new end
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0w' : (0 : ℝ) ∈ Icc (0 : ℝ) w' := ⟨le_rfl, hw'.le⟩
  have h0s : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hderiv : deriv (X' 1) 0 = 1 := by
    have hev1 : X' 1 =ᶠ[𝓝 (0 : ℝ)] fun τ => X τ + τ := by
      filter_upwards [gt_mem_nhds (half_pos hv0)] with τ hτ
      simp [hX'def, hβ1 τ hτ.le]
    have hd : HasDerivAt (fun τ => X τ + τ) (deriv X 0 + 1) 0 :=
      ((hX.differentiable (by simp)) 0).hasDerivAt.add (hasDerivAt_id' 0)
    rw [hev1.deriv_eq, hd.deriv, ← hzero, zero_add]
  refine ⟨a₁, h₁, w', X' 1, Y, hiso, hw', hw'w₂.trans hw₂w,
    hX.add (contDiff_const.mul (hβ.mul contDiff_id)), by simp [hX'def, hX0],
    by rw [hderiv]; exact one_pos, fun τ hτ => ⟨add_nonneg (hXY τ (hsub₁ τ (hsub' τ hτ))).1
      (hbump 1 h11 τ hτ).1, by rw [hwin₁ τ hτ 0 h0s]; rfl⟩, fun τ hτ s hs => ?_, ?_, ?_,
    fun j' p h => hoff j' p fun hj hmem => absurd (h hj) (not_lt.2 (by
      linarith [hmem.2, hvw']))⟩
  · rw [hwin₁ τ hτ s hs, hwin₁ τ hτ 0 h0s]
    refine Prod.ext rfl ?_
    show h₀ + 4 * ρ * (Z τ + s / 4) = h₀ + 4 * ρ * (Z τ + 0 / 4) + ρ * s
    ring
  · rw [disjoint_left]
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    by_cases hmem : fromEnd e t ∈ Icc (0 : ℝ) v
    · have hτ : fromEnd e t ∈ Icc (0 : ℝ) w' := ⟨hmem.1, hmem.2.trans hvw'.le⟩
      have hpt := hwin₁ _ hτ s hs
      rw [fromEnd_fromEnd] at hpt
      rw [hpt]
      obtain ⟨k1, k2, k3⟩ := hwin0 _ hτ 1 h11 hmem.2
      exact hδK _ _ _ (k1.trans (min_le_right _ _)) (k2.trans (min_le_right _ _))
        (k3.trans (min_le_right _ _)) s hs
    · rw [hoff j (t, s) fun _ => hmem]
      exact disjoint_left.1 hKj ⟨_, ⟨ht, hs⟩, rfl⟩
  · rw [hwin₁ 0 h0w' 0 h0s, hseg 0 h0s]
    simp [curveRibbon, hX'def, hX0]

/-- **The ends at a collared edge are made transverse to it, off a closed set.**  The bands
with ends in `P` keep off `K`; near each of these ends they are vertical ribbons over a core
along which the first coordinate of the collar has positive derivative at the end. -/
theorem exists_isotopicB_tiltEnds (hκ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ κ)
    (hinj : Injective κ) (hpres : Bigon.orientation.Preserves o κ)
    (hbd : ∀ z, (z.1 : ℝ) < 1 → (κ z ∈ (𝓡∂ 2).boundary S ↔ (z.1 : ℝ) = 0))
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (P : Set (Fin m × Bool))
    (hPE : ∀ q ∈ P, (a q.1 (fromEnd q.2 0, 0)).1 ∈ κ '' {z | (z.1 : ℝ) = 0})
    {w ρ : ℝ} (hw : 0 < w) (hw4 : w ≤ 1 / 4) (hρ : 0 < ρ)
    (hrib : ∀ q ∈ P, IsRibbonEnd ρ (a q.1) q.2 w) {K : Set (S × ℝ)} (hK : IsClosed K)
    (hKP : ∀ q ∈ P, Disjoint (a q.1 '' bandRect) K) :
    ∃ (a₁ : Fin m → ℝ × ℝ → S × ℝ) (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a₁),
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
      (∀ k, (∀ e, (k, e) ∉ P) → a₁ k = a k) ∧
      (∀ q ∈ P, Disjoint (a₁ q.1 '' bandRect) K) ∧
      (∀ k e, a₁ k (fromEnd e 0, 0) = a k (fromEnd e 0, 0)) ∧
      ∀ q ∈ P, ∃ (w₁ : ℝ) (g : ℝ → ℝ), 0 < w₁ ∧ w₁ ≤ 1 / 4 ∧ ContDiffAt ℝ ∞ g 0 ∧ g 0 = 0 ∧
        0 < deriv g 0 ∧ ∀ τ ∈ Icc (0 : ℝ) w₁,
          (∃ z : Icc (0 : ℝ) 1 × ℝ, (z.1 : ℝ) = g τ ∧ κ z = (a₁ q.1 (fromEnd q.2 τ, 0)).1) ∧
          ∀ s ∈ Icc (-1 : ℝ) 1, a₁ q.1 (fromEnd q.2 τ, s) =
            ((a₁ q.1 (fromEnd q.2 τ, 0)).1, (a₁ q.1 (fromEnd q.2 τ, 0)).2 + ρ * s) := by
  classical
  have hs4 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) := ⟨le_rfl, by norm_num⟩
  have key : ∀ F : Finset (Fin m × Bool), (∀ q ∈ F, q ∈ P) →
      ∃ (a₁ : Fin m → ℝ × ℝ → S × ℝ) (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a₁),
        (∀ {L : Type} (σ : Fin m → Bool → L),
          (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
        (∀ k, (∀ e, (k, e) ∉ P) → a₁ k = a k) ∧
        (∀ q ∈ P, Disjoint (a₁ q.1 '' bandRect) K) ∧
        (∀ k e, a₁ k (fromEnd e 0, 0) = a k (fromEnd e 0, 0)) ∧
        (∀ q ∈ P, q ∉ F → ∀ τ ∈ Icc (0 : ℝ) (1 / 4), ∀ s,
          a₁ q.1 (fromEnd q.2 τ, s) = a q.1 (fromEnd q.2 τ, s)) ∧
        ∀ q ∈ F, ∃ (w₁ : ℝ) (g : ℝ → ℝ), 0 < w₁ ∧ w₁ ≤ 1 / 4 ∧ ContDiffAt ℝ ∞ g 0 ∧ g 0 = 0 ∧
          0 < deriv g 0 ∧ ∀ τ ∈ Icc (0 : ℝ) w₁,
            (∃ z : Icc (0 : ℝ) 1 × ℝ, (z.1 : ℝ) = g τ ∧
              κ z = (a₁ q.1 (fromEnd q.2 τ, 0)).1) ∧
            ∀ s ∈ Icc (-1 : ℝ) 1, a₁ q.1 (fromEnd q.2 τ, s) =
              ((a₁ q.1 (fromEnd q.2 τ, 0)).1, (a₁ q.1 (fromEnd q.2 τ, 0)).2 + ρ * s) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨a, hp, fun σ => StatedTangle.IsotopicB.refl _, fun _ _ => rfl, hKP,
        fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun q hq => by simp at hq⟩
    | insert q F hq ih =>
      intro hFP
      obtain ⟨a₁, h₁, hiso₁, hfix₁, hK₁, hend₁, hold₁, hnew₁⟩ :=
        ih fun q' hq' => hFP q' (Finset.mem_insert_of_mem hq')
      have hqP : q ∈ P := hFP q (Finset.mem_insert_self _ _)
      obtain ⟨j, e⟩ := q
      obtain ⟨z₀, hz₀, hz₀e⟩ := hPE (j, e) hqP
      have hchart : Bigon.leftChart 1 z₀.2 (halfPlanePt 0 0) = z₀ := by
        refine Prod.ext (Subtype.ext ?_) ?_
        · rw [Bigon.leftChart_fst_coe, halfPlanePt_val_zero, max_self, zero_div]
          exact hz₀.symm
        · show 1 * (halfPlanePt 0 0).val 1 + z₀.2 = z₀.2
          rw [halfPlanePt_val_one, mul_zero, zero_add]
      obtain ⟨a₂, h₂, w₁, X, Y, hiso₂, hw₁, hw₁w, hX, hX0, hX', hXY, hrib₂, hK₂, hpt, hoff⟩ :=
        exists_isotopicB_tiltEnd (isOrientedHalfDisc_collar hκ hinj hpres hbd z₀.2) h₁
          (j := j) (e := e) hw hw4 hρ (y₀ := 0)
          (fun τ hτ s _ => by
            have hτ' : τ ∈ Icc (0 : ℝ) (1 / 4) := ⟨hτ.1, hτ.2.trans hw4⟩
            rw [hold₁ (j, e) hqP hq τ hτ' s, hold₁ (j, e) hqP hq τ hτ' 0]
            exact hrib (j, e) hqP τ hτ s)
          (by norm_num) (by rw [hend₁, comp_apply, hchart]; exact hz₀e.symm) hK (hK₁ _ hqP)
      have hsame : ∀ q' : Fin m × Bool, q' ≠ (j, e) → ∀ τ ∈ Icc (0 : ℝ) (1 / 4), ∀ s,
          a₂ q'.1 (fromEnd q'.2 τ, s) = a₁ q'.1 (fromEnd q'.2 τ, s) := by
        rintro ⟨j', e'⟩ hne τ hτ s
        refine hoff j' _ fun hj => ?_
        have he : e' ≠ e := fun he => hne (by rw [hj, he])
        exact half_lt_fromEnd_fromEnd he hτ.2
      refine ⟨a₂, h₂, fun σ => (hiso₁ σ).trans (hiso₂ σ), fun k hk => funext fun p => ?_,
        fun q' hq' => ?_, fun k e' => ?_, fun q' hq' hq'F τ hτ s => ?_, fun q' hq' => ?_⟩
      · rw [hoff k p fun hkj => absurd hqP (hkj ▸ hk e), hfix₁ k hk]
      · by_cases hj' : q'.1 = j
        · rw [hj']
          exact hK₂
        · rw [show a₂ q'.1 = a₁ q'.1 from funext fun p => hoff _ p fun h => absurd h hj']
          exact hK₁ q' hq'
      · by_cases hne : (k, e') = (j, e)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hne
          rw [hpt, hend₁]
        · rw [hsame (k, e') hne 0 hs4 0, hend₁]
      · have hne : q' ≠ (j, e) := fun h => hq'F (h ▸ Finset.mem_insert_self _ _)
        rw [hsame q' hne τ hτ s,
          hold₁ q' hq' (fun h => hq'F (Finset.mem_insert_of_mem h)) τ hτ s]
      · rcases Finset.mem_insert.1 hq' with rfl | hq'F
        · refine ⟨w₁, fun τ => X τ / (1 + X τ), hw₁, hw₁w.trans hw4,
            hX.contDiffAt.div (contDiffAt_const.add hX.contDiffAt) (by simp [hX0]),
            by simp [hX0], ?_, fun τ hτ => ⟨?_, hrib₂ τ hτ⟩⟩
          · have hd := (hX.differentiable (by simp) 0).hasDerivAt
            have hdiv : HasDerivAt (fun τ => X τ / (1 + X τ))
                ((deriv X 0 * (1 + X 0) - X 0 * deriv X 0) / (1 + X 0) ^ 2) 0 :=
              hd.div (hd.const_add 1) (by simp [hX0])
            rw [hdiv.deriv, hX0]
            simpa using hX'
          · obtain ⟨hnn, hτe⟩ := hXY τ hτ
            refine ⟨Bigon.leftChart 1 z₀.2 (halfPlanePt (X τ) (Y τ)), ?_, hτe.symm⟩
            rw [Bigon.leftChart_fst_coe, halfPlanePt_val_zero, max_eq_left hnn]
        · obtain ⟨w₂, g, hw₂, hw₂4, hg, hg0, hg', hprop⟩ := hnew₁ q' hq'F
          have hne : q' ≠ (j, e) := fun h => hq (h ▸ hq'F)
          refine ⟨w₂, g, hw₂, hw₂4, hg, hg0, hg', fun τ hτ => ?_⟩
          have hτ' : τ ∈ Icc (0 : ℝ) (1 / 4) := ⟨hτ.1, hτ.2.trans hw₂4⟩
          rw [hsame q' hne τ hτ' 0]
          exact ⟨(hprop τ hτ).1, fun s hs => by
            rw [hsame q' hne τ hτ' s]; exact (hprop τ hτ).2 s hs⟩
  obtain ⟨a₁, h₁, hiso, hfix, hK₁, hend, -, hnew⟩ :=
    key (Finset.univ.filter (· ∈ P)) fun q hq => (Finset.mem_filter.1 hq).2
  exact ⟨a₁, h₁, hiso, hfix, hK₁, hend, fun q hq => hnew q (by simp [hq])⟩

end Skein.IntervalMain
