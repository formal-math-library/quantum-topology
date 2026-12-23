/-
Squares onto boxes of the plane and curves through drawing maps.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.SquareFaces
import Canon.Lemmas.DefectTQFT.FRS.Existence.StarSquare
import Canon.Lemmas.DefectTQFT.FRS.Net.Disc
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Chart

/-!
# Boxes as squares

A box around the origin of the plane is an affine square, in either orientation and with either
of its horizontal sides on top.  Where its image in a surface is inside and its edge meets a set
in finitely many points it may be added to the set.

## Main definitions

* `DefectTQFT.FRS.boxSquare L h s ζ`: the square onto the box.

## Main results

* `DefectTQFT.FRS.image_boxSquare`, `DefectTQFT.FRS.fills_box`.
* `DefectTQFT.FRS.IsDrawingMap.mfderivWithin_eq_of_eventually`: velocities through drawing maps.
-/

open Set Metric Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane box)

/-- The affine square onto the box `(L, h)` with base direction `s` and top at height `ζ h`. -/
def boxSquare (L h s ζ : ℝ) : ℝ × ℝ → Plane :=
  affineSquare !₂[-(L * s), -(h * ζ)] !₂[2 * L * s, 0] !₂[0, 2 * h * ζ]

theorem boxSquare_apply (L h s ζ : ℝ) (q : ℝ × ℝ) :
    boxSquare L h s ζ q = !₂[L * s * (2 * q.1 - 1), h * ζ * (2 * q.2 - 1)] := by
  ext i
  fin_cases i <;> simp [boxSquare, affineSquare] <;> ring

theorem area_boxSquare (L h s ζ : ℝ) :
    area !₂[2 * L * s, 0] !₂[0, 2 * h * ζ] = 4 * L * h * (s * ζ) := by
  simp [area]
  ring

variable {L h s ζ : ℝ}

theorem abs_boxSquare (hs : |s| = 1) (hζ : |ζ| = 1) (hL : 0 < L) (hh : 0 < h) (q : ℝ × ℝ) :
    |boxSquare L h s ζ q 0| = L * |2 * q.1 - 1| ∧ |boxSquare L h s ζ q 1| = h * |2 * q.2 - 1| := by
  rw [boxSquare_apply]
  constructor <;> simp [abs_mul, hs, hζ, abs_of_pos hL, abs_of_pos hh]

/-- The point of the square with the sheared coordinates `z`. -/
theorem boxSquare_symm (hs : |s| = 1) (hζ : |ζ| = 1) (hL : 0 < L) (hh : 0 < h) (z : Plane) :
    boxSquare L h s ζ ((1 + s * z 0 / L) / 2, (1 + ζ * z 1 / h) / 2) = z := by
  rw [boxSquare_apply]
  ext i
  fin_cases i
  · show L * s * (2 * ((1 + s * z 0 / L) / 2) - 1) = z 0
    have h2 : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
    field_simp
    linear_combination z 0 * h2
  · show h * ζ * (2 * ((1 + ζ * z 1 / h) / 2) - 1) = z 1
    have h2 : ζ * ζ = 1 := by rw [← abs_mul_abs_self, hζ, one_mul]
    field_simp
    linear_combination z 1 * h2

theorem image_boxSquare (hs : |s| = 1) (hζ : |ζ| = 1) (hL : 0 < L) (hh : 0 < h) :
    boxSquare L h s ζ '' unitSquare = box L h ∧
      boxSquare L h s ζ '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = {z | |z 0| < L ∧ |z 1| < h} := by
  have key : ∀ (w : ℝ) (M : ℝ) (t : ℝ), |t| = 1 → 0 < M → |t * w / M| = |w| / M := fun w M t ht hM => by
    rw [abs_div, abs_mul, ht, one_mul, abs_of_pos hM]
  constructor <;> refine Subset.antisymm ?_ fun z hz => ⟨_, ?_, boxSquare_symm hs hζ hL hh z⟩
  · rintro _ ⟨q, ⟨⟨h10, h11⟩, h20, h21⟩, rfl⟩
    obtain ⟨e1, e2⟩ := abs_boxSquare hs hζ hL hh q
    constructor
    · rw [e1]
      exact mul_le_of_le_one_right hL.le (abs_le.2 ⟨by linarith, by linarith⟩)
    · rw [e2]
      exact mul_le_of_le_one_right hh.le (abs_le.2 ⟨by linarith, by linarith⟩)
  · have h1 := abs_le.1 ((key (z 0) L s hs hL).trans_le ((div_le_one hL).2 hz.1))
    have h2 := abs_le.1 ((key (z 1) h ζ hζ hh).trans_le ((div_le_one hh).2 hz.2))
    constructor <;> constructor <;> linarith
  · rintro _ ⟨q, ⟨⟨h10, h11⟩, h20, h21⟩, rfl⟩
    obtain ⟨e1, e2⟩ := abs_boxSquare hs hζ hL hh q
    constructor
    · rw [e1]
      exact mul_lt_of_lt_one_right hL (abs_lt.2 ⟨by linarith, by linarith⟩)
    · rw [e2]
      exact mul_lt_of_lt_one_right hh (abs_lt.2 ⟨by linarith, by linarith⟩)
  · have h1 := abs_lt.1 ((key (z 0) L s hs hL).trans_lt ((div_lt_one hL).2 hz.1))
    have h2 := abs_lt.1 ((key (z 1) h ζ hζ hh).trans_lt ((div_lt_one hh).2 hz.2))
    constructor <;> constructor <;> linarith

theorem injective_boxSquare (hs : |s| = 1) (hζ : |ζ| = 1) (hL : 0 < L) (hh : 0 < h) :
    Function.Injective (boxSquare L h s ζ) := by
  refine affineSquare_injective ?_
  rw [area_boxSquare]
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  have hζ0 : ζ ≠ 0 := fun h0 => by simp [h0] at hζ
  positivity

/-- **Boxes in surfaces may be added.** -/
theorem fills_box {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 2) X] (W : Net.Disc X) {g : Plane → Plane} {G : Set X}
    (hg : Continuous g) (hgi : Function.Injective g) (hgo : IsOpen (g '' {z | |z 0| < L ∧ |z 1| < h}))
    (hL : 0 < L) (hh : 0 < h)
    (hmaps : MapsTo g (box L h) (closedBall W.centre W.radius ∩ Net.upper))
    (hfin : {z ∈ box L h | ¬ (|z 0| < L ∧ |z 1| < h) ∧ W.coord.symm (g z) ∈ G}.Finite)
    (hne : {z ∈ box L h | ¬ (|z 0| < L ∧ |z 1| < h) ∧ W.coord.symm (g z) ∈ G}.Nonempty) :
    Net.Fills G (W.coord.symm '' (g '' box L h)) := by
  have hone : |(1 : ℝ)| = 1 := abs_one
  obtain ⟨himg, himgo⟩ := image_boxSquare hone hone hL hh
  set r := W.coord.symm ∘ g ∘ boxSquare L h 1 1 with hr
  have hK : W.coord.symm '' (g '' box L h) = r '' unitSquare := by
    rw [hr, image_comp, image_comp, himg]
  have hU : MapsTo (boxSquare L h 1 1) unitSquare (box L h) := fun q hq =>
    himg ▸ mem_image_of_mem _ hq
  have hcont : ContinuousOn r unitSquare :=
    W.continuousOn_coord_symm.comp (hg.comp (contDiff_affineSquare _ _ _).continuous).continuousOn
      fun q hq => hmaps (hU hq)
  have hinj : InjOn r unitSquare := fun p hp q hq e =>
    injective_boxSquare hone hone hL hh (hgi (W.coord.symm.injOn (W.subset_target (hmaps (hU hp)))
      (W.subset_target (hmaps (hU hq))) e))
  have hedge : ∀ q ∈ unitSquare, q ∈ sphere Net.squareCentre (1 / 2) ↔
      ¬ (|boxSquare L h 1 1 q 0| < L ∧ |boxSquare L h 1 1 q 1| < h) := by
    intro q hq
    have hball : q ∈ ball Net.squareCentre (1 / 2) ↔
        |boxSquare L h 1 1 q 0| < L ∧ |boxSquare L h 1 1 q 1| < h := by
      rw [Net.ball_squareCentre]
      refine ⟨fun hm => himgo.le (mem_image_of_mem _ hm), fun hm => ?_⟩
      obtain ⟨q', hq', e⟩ := himgo.ge hm
      exact injective_boxSquare hone hone hL hh e ▸ hq'
    rw [← hball]
    have hq' : q ∈ closedBall Net.squareCentre (1 / 2) := Net.closedBall_squareCentre.ge hq
    rw [mem_closedBall] at hq'
    rw [mem_sphere, mem_ball, not_lt]
    exact ⟨fun e => e.ge, fun e => le_antisymm hq' e⟩
  rw [hK]
  refine Net.fills_square hcont hinj ?_ ?_ ?_
  · rw [hr, image_comp, image_comp, himgo,
      W.coord.symm_image_eq_source_inter_preimage (fun z hz => W.subset_target ?_)]
    · exact W.chart.continuousOn_extend.isOpen_inter_preimage W.chart.isOpen_extend_source hgo
    · obtain ⟨z', hz', rfl⟩ := hz
      exact hmaps ⟨hz'.1.le, hz'.2.le⟩
  · refine (hfin.image (W.coord.symm ∘ g)).subset ?_
    rintro _ ⟨hG, q, hq, rfl⟩
    have hq' : q ∈ unitSquare := Net.closedBall_squareCentre ▸ sphere_subset_closedBall hq
    exact ⟨_, ⟨hU hq', (hedge q hq').1 hq, hG⟩, rfl⟩
  · obtain ⟨z, hz, hz', hG⟩ := hne
    obtain ⟨q, hq, rfl⟩ := himg.ge hz
    exact ⟨_, hG, q, (hedge q hq).2 hz', rfl⟩

/-- **The velocity of a curve** which near a time is the image of a plane curve. -/
theorem IsDrawingMap.mfderivWithin_eq_of_eventually {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {Φ : Plane → X} {U : Set Plane}
    (hD : IsDrawingMap Φ U) {f : ℝ → X} {γ : ℝ → Plane} {R a : ℝ} (ha : a ∈ Ioo 0 R)
    (hγ : ContDiffOn ℝ ∞ γ (Icc 0 R)) (hU : U ∈ 𝓝 (γ a))
    (heq : ∀ᶠ ρ in 𝓝 a, f ρ = Φ (γ ρ)) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 R) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      drawDeriv Φ U (γ a) (derivWithin γ (Icc 0 R) a) := by
  have hn : Icc 0 R ∈ 𝓝 a := Icc_mem_nhds ha.1 ha.2
  have hev : ∀ᶠ ρ in 𝓝 a, f ρ = Φ (γ ρ) ∧ γ ρ ∈ U ∧ ρ ∈ Icc 0 R :=
    heq.and (Eventually.and ((hγ.continuousOn.continuousAt hn).preimage_mem_nhds hU) hn)
  obtain ⟨δ, hδ, hδI⟩ := Metric.eventually_nhds_iff.1 hev
  set J := Icc (a - δ / 2) (a + δ / 2) with hJ
  have hJd : ∀ ρ ∈ J, f ρ = Φ (γ ρ) ∧ γ ρ ∈ U ∧ ρ ∈ Icc 0 R := fun ρ hρ => hδI (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hρ.1, hρ.2])
  have haJ : a ∈ J := ⟨by linarith, by linarith⟩
  have hJn : J ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  have hd : HasDerivWithinAt γ (derivWithin γ (Icc 0 R) a) J a :=
    (hγ.differentiableOn (by simp) _ (Ioo_subset_Icc_self ha)).hasDerivWithinAt.mono
      fun ρ hρ => (hJd ρ hρ).2.2
  have h1 := (hD.hasMFDerivWithinAt (hJd a haJ).2.1).comp a hd.hasFDerivWithinAt.hasMFDerivWithinAt
    fun ρ hρ => (hJd ρ hρ).2.1
  rw [mfderivWithin_of_mem_nhds hn, ← mfderivWithin_of_mem_nhds hJn]
  refine (congrArg (fun M : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => M 1)
    ((mfderivWithin_congr (f := Φ ∘ γ) (fun ρ hρ => (hJd ρ hρ).1) (hJd a haJ).1).trans
      (h1.mfderivWithin ((uniqueDiffOn_Icc (by linarith : a - δ / 2 < a + δ / 2)) _
        haJ).uniqueMDiffWithinAt))).trans ?_
  show drawDeriv _ _ (γ a)
    (ContinuousLinearMap.toSpanSingleton ℝ (derivWithin γ (Icc 0 R) a) (1 : ℝ)) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]

end DefectTQFT.FRS

end
