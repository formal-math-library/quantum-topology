/-
The round loop of a column and its motions inside the column.
-/
import Canon.Other.Proofs.Lemmas.Skein.DiscCircle
import Canon.Other.Proofs.Lemmas.Skein.StatedTurn.Turn
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Column

/-!
# The round loop of a column

A trivial loop is the vertically framed circle in the middle of a column.  Inside a column which
misses a tangle the circle may be moved and shrunk, so all trivial loops added in sub-columns of
one free column give isotopic tangles.

## Main definitions and results

* `Skein.MarkedBridge.unknotLoop`: the loop, with its range `range_unknotLoop`.
* `Skein.MarkedBridge.isIsotopic_subColumn`: loops in sub-columns of a free column.
-/

noncomputable section

open Set Function Canon Canon.Skein
open Canon.Skein.DiscCircle (planeCircle contDiff_planeCircle deriv_planeCircle_ne_zero
  planeCircle_eq_iff)
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- The plane circle has period one. -/
theorem planeCircle_add_one (t : ℝ) : planeCircle (t + 1) = planeCircle t := by
  simp only [planeCircle, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The plane circle is the circle of radius one half. -/
theorem range_planeCircle :
    range planeCircle = {v : EuclideanSpace ℝ (Fin 2) | v 0 ^ 2 + v 1 ^ 2 = 1 / 4} := by
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    simp only [planeCircle, mem_ofPred_eq, Canon.planePoint_zero, Canon.planePoint_one]
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
  · intro hv
    simp only [mem_ofPred_eq] at hv
    set z : ℂ := ⟨2 * v 0, 2 * v 1⟩ with hz
    have hn : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, hz]
      rw [show 2 * v 0 * (2 * v 0) + 2 * v 1 * (2 * v 1) = 1 by nlinarith, Real.sqrt_one]
    have hne : z ≠ 0 := fun h => by simp [h] at hn
    refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
    ext i
    simp only [planeCircle, mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.cos_arg hne,
      Complex.sin_arg, hn, div_one]
    fin_cases i <;> simp [hz, Canon.planePoint]

/-- The coordinates of the plane circle are at most one half. -/
theorem abs_planeCircle_le (t : ℝ) (i : Fin 2) : |planeCircle t i| ≤ 1 / 2 := by
  have h := range_planeCircle.le ⟨t, rfl⟩
  simp only [mem_ofPred_eq] at h
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (planeCircle t 1)]) (by norm_num),
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (planeCircle t 0)]) (by norm_num)⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ}

/-- The circle of the chart at the height `h`, framed vertically with length `k`. -/
def unknotLoop (ψ : EuclideanSpace ℝ (Fin 2) → F) (h k t : ℝ) : FramedPoint F :=
  vertPoint (ψ (planeCircle t)) h k

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The loop is the framed unknot of the column.** -/
theorem range_unknotLoop (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ) :
    range (unknotLoop ψ c r) =
      columnPiece (ψ ∘ Canon.Skein.planePoint) c r (unknotModel ∩ modelBox) := by
  rw [columnPiece_eq]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨!₂[planeCircle t 0, planeCircle t 1, 0], ⟨⟨range_planeCircle.le ⟨t, rfl⟩, by simp⟩,
      fun i => ?_⟩, ?_⟩
    · fin_cases i
      · exact (abs_planeCircle_le t 0).trans_lt (by norm_num)
      · exact (abs_planeCircle_le t 1).trans_lt (by norm_num)
      · simp
    · have e : Canon.Skein.planePoint !₂[planeCircle t 0, planeCircle t 1, 0] = planeCircle t := by
        ext i
        fin_cases i <;> simp [Canon.Skein.planePoint]
      simp [unknotLoop, columnPoint, e]
  · rintro ⟨p, ⟨⟨hp, hp2⟩, -⟩, rfl⟩
    obtain ⟨t, ht⟩ := range_planeCircle.ge (show Canon.Skein.planePoint p ∈ _ by
      simpa [Canon.Skein.planePoint] using hp)
    exact ⟨t, by rw [unknotLoop, columnPoint, ht, hp2, mul_zero, add_zero]⟩

/-- The loop is a framed knot. -/
theorem isFramedLinkBand_unknotLoop (hψ : IsPlaneChartMap ψ) (h : ℝ) {k : ℝ} (hk : k ≠ 0) :
    IsFramedLinkBand fun _ : Fin 1 => unknotLoop ψ h k := by
  have hf : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ fun u => ψ (planeCircle u) :=
    hψ.smooth.comp contDiff_planeCircle.contMDiff
  refine
    { smooth := fun _ => contMDiff_vertPoint hf contMDiff_const contMDiff_const
      periodic := fun _ t => by simp [unknotLoop, planeCircle_add_one]
      injective := fun i j s t e => ⟨Subsingleton.elim i j, planeCircle_eq_iff
        (hψ.isOpenEmbedding.injective (congrArg Prod.fst e))⟩
      independent := fun _ t => linearIndependent_vertical ?_ hk }
  intro h0
  refine deriv_planeCircle_ne_zero t ((hψ.bijective (planeCircle t)).1 ?_)
  refine (Eq.trans ?_ h0).trans (map_zero _).symm
  show _ = (curveVelocity thickeningModel (fun u => (ψ (planeCircle u), h)) t :
    EuclideanSpace ℝ (Fin 2) × ℝ).1
  rw [curveVelocity_prodMk_fst (hf.mdifferentiableAt (by simp)) mdifferentiableAt_const,
    curveVelocity, show (fun u => ψ (planeCircle u)) = ψ ∘ planeCircle from rfl,
    mfderiv_comp t (hψ.smooth.mdifferentiableAt (by simp))
      (contDiff_planeCircle.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

/-- A smaller chart inside a positive plane chart is one. -/
theorem isPositivePlaneChart_subChart {o : ManifoldOrientation (𝓡∂ 2) F}
    (hψ : IsPositivePlaneChart o ψ) (w : EuclideanSpace ℝ (Fin 2)) {η : ℝ} (hη : 0 < η) :
    IsPositivePlaneChart o fun v => ψ (w + η • v) :=
  hψ.comp_affine (η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (by
    rw [show (η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap =
      η • LinearMap.id from rfl, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos hη _) w

/-- **A trivial loop moves inside its free column**: the loop of a sub-column gives an isotopic
tangle. -/
theorem isIsotopic_subColumn [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F}
    (hψ : IsPositivePlaneChart o ψ) {β : StatedTangle F}
    (hK : IsColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r β.support)
    {w : EuclideanSpace ℝ (Fin 2)} {z η k : ℝ} (hη : 0 < η) (hk : 0 < k)
    (hw : ∀ i, |w i| + η / 2 < 1) (hz : |z| < 1) {α α' : StatedTangle F}
    (hα : α.support = β.support ∪
      columnPiece (ψ ∘ Canon.Skein.planePoint) c r (unknotModel ∩ modelBox))
    (hαe : α.statedEnds = β.statedEnds)
    (hα' : α'.support = β.support ∪ columnPiece ((fun v => ψ (w + η • v)) ∘ Canon.Skein.planePoint)
      (c + r * z) (r * k) (unknotModel ∩ modelBox))
    (hαe' : α'.statedEnds = β.statedEnds) : α.IsIsotopic α' := by
  obtain ⟨hr, h0, h1, hd⟩ := hK
  set σ : ℝ → ℝ := Real.smoothTransition
  set d : ℝ → ℝ := fun s => 1 - σ s + σ s * η with hdef
  set e : ℝ → ℝ := fun s => 1 - σ s + σ s * k with hedef
  have hσ : ∀ s, 0 ≤ σ s ∧ σ s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hd0 : ∀ s, 0 < d s := fun s => by
    rcases (hσ s).2.eq_or_lt with e | e
    · simp [hdef, e, hη]
    · nlinarith [mul_nonneg (hσ s).1 hη.le]
  have he0 : ∀ s, 0 < e s := fun s => by
    rcases (hσ s).2.eq_or_lt with h | h
    · simp [hedef, h, hk]
    · nlinarith [mul_nonneg (hσ s).1 hk.le]
  have hdI : ∀ s, ∀ i, |σ s * w i| + d s / 2 < 1 := fun s i => by
    rw [abs_mul, abs_of_nonneg (hσ s).1]
    rcases (hσ s).1.eq_or_lt with e | e
    · simp [hdef, ← e]; norm_num
    · have := mul_lt_mul_of_pos_left (hw i) e
      nlinarith [(hσ s).2]
  let P : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => σ q.1 • w + d q.1 • planeCircle q.2
  let ℓ : ℝ × ℝ → FramedPoint F := fun q =>
    unknotLoop (fun v => ψ (σ q.1 • w + d q.1 • v)) (c + r * (σ q.1 * z)) (r * e q.1) q.2
  have hσs : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hds : ContDiff ℝ ∞ fun q : ℝ × ℝ => d q.1 :=
    (contDiff_const.sub hσs).add (hσs.mul contDiff_const)
  have hes : ContDiff ℝ ∞ fun q : ℝ × ℝ => e q.1 :=
    (contDiff_const.sub hσs).add (hσs.mul contDiff_const)
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ ℓ :=
    contMDiff_vertPoint (hψ.2.1.comp
      (((hσs.smul contDiff_const).add (hds.smul (contDiff_planeCircle.comp
          contDiff_snd))).contMDiff))
      (contDiff_const.add (contDiff_const.mul (hσs.mul contDiff_const))).contMDiff
      (contDiff_const.mul hes).contMDiff
  have hmem : ∀ q : ℝ × ℝ, (!₂[P q 0, P q 1, σ q.1 * z] : EuclideanSpace ℝ (Fin 3)) ∈ modelBox := by
    intro q i
    have key : ∀ j, |P q j| < 1 := fun j => by
      show |σ q.1 * w j + d q.1 * planeCircle q.2 j| < 1
      refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (hdI q.1 j)
      rw [abs_mul, abs_of_pos (hd0 _)]
      calc d q.1 * |planeCircle q.2 j| ≤ d q.1 * (1 / 2) :=
            mul_le_mul_of_nonneg_left (abs_planeCircle_le _ _) (hd0 _).le
        _ = d q.1 / 2 := by ring
    have hzz : |σ q.1 * z| < 1 := by
      rw [abs_mul, abs_of_nonneg (hσ _).1]
      nlinarith [abs_nonneg z, (hσ q.1).2]
    fin_cases i
    exacts [key 0, key 1, hzz]
  obtain ⟨γ, γ', h₀, h₀', h₁, h₁', hiso⟩ := β.exists_isIsotopic_addLoop hsm
    (fun s => isFramedLinkBand_unknotLoop
      (isPositivePlaneChart_subChart hψ (σ s • w) (hd0 s)).isPlaneChartMap (c + r * (σ s * z))
      (mul_pos hr (he0 s)).ne')
    (fun s t => by
      obtain ⟨a, b⟩ := abs_lt.1 (hmem (s, t) 2)
      have a' : -1 < σ s * z := by simpa using a
      have b' : σ s * z < 1 := by simpa using b
      show c + r * (σ s * z) ∈ Ioo (0 : ℝ) 1
      constructor <;> nlinarith)
    (fun s t => hψ.isPlaneChartMap.isInteriorPoint _)
    (fun s t ht => hd.notMem_of_mem_left ht ⟨_, hmem (s, t), Prod.ext (congrArg ψ (by
      ext i
      fin_cases i <;> simp [P, Canon.Skein.planePoint]))
      (by simp [ℓ, unknotLoop, column])⟩)
  have e0 : range (fun t => ℓ (0, t)) =
      columnPiece (ψ ∘ Canon.Skein.planePoint) c r (unknotModel ∩ modelBox) := by
    rw [← range_unknotLoop]
    simp [ℓ, hdef, hedef, σ, Real.smoothTransition.zero]
  have e1 : range (fun t => ℓ (1, t)) = columnPiece ((fun v => ψ (w + η • v)) ∘
      Canon.Skein.planePoint) (c + r * z) (r * k) (unknotModel ∩ modelBox) := by
    rw [← range_unknotLoop]
    simp [ℓ, hdef, hedef, σ, Real.smoothTransition.one]
  refine .trans _ γ _ (StatedTangle.isIsotopic_of_statedEnds_eq ?_ (hαe.trans h₀'.symm))
    (.trans _ γ' _ hiso
      (StatedTangle.isIsotopic_of_statedEnds_eq ?_ (h₁'.trans hαe'.symm)))
  · rw [hα, h₀, e0]
  · rw [hα', h₁, e1]

end Skein.MarkedBridge
