/-
The two strands of a bump crossing and a field of widths adapted to them.
-/
import Canon.Bridge.Proofs.Skein.StrandWindow
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Other.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Twist.CrossField
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The strands of a bump crossing

Near the double point a link with the other part of the library's crossing runs along two lines, at
parameters depending smoothly on the coordinate.  In an oriented manifold a field across both
velocity and framing is found which, near the two points, is the horizontal normal of the lines.

## Main definitions and results

* `Skein.OtherBridge.crossingLine`, `Skein.OtherBridge.sideVec`: lines and horizontal normals.
* `Skein.OtherBridge.exists_crossing_parameters`: the parameters along the lines.
* `Skein.OtherBridge.isPositiveFrame_sideVec`: the normals complete velocity and vertical to
  positive frames.
* `Skein.OtherBridge.exists_positive_field`: a smooth positive field along a link.
-/

noncomputable section

open Set Function Filter Module
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

/-- The two lines of the bump crossing, the upper first, parametrised by their coordinate. -/
def crossingLine (w : Fin 2) (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if w = 0 then !₂[x, 0, Canon.Skein.bend (x ^ 2)] else !₂[0, x, 0]

/-- The coordinate along a line. -/
def lineAxis (w : Fin 2) : Fin 3 := if w = 0 then 0 else 1

/-- The horizontal normal of a line run in the direction of the sign `σ w`. -/
def sideVec (σ : Fin 2 → ℝ) (w : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  if w = 0 then -σ w • EuclideanSpace.single 1 (1 : ℝ)
  else σ w • EuclideanSpace.single 0 (1 : ℝ)

@[simp]
theorem crossingLine_lineAxis (w : Fin 2) (x : ℝ) : crossingLine w x (lineAxis w) = x := by
  fin_cases w <;> simp [crossingLine, lineAxis]

theorem contDiff_crossingLine (w : Fin 2) : ContDiff ℝ ∞ (crossingLine w) := by
  refine contDiff_euclidean.2 fun i => ?_
  have := Canon.Skein.contDiff_bend
  fin_cases w <;> fin_cases i <;> simp [crossingLine] <;> fun_prop

/-- The bump is at least `1/32` near zero. -/
theorem le_bend {s : ℝ} (hs : s ≤ 1 / 8) : 1 / 32 ≤ Canon.Skein.bend s := by
  have h0 : (1 / 2 : ℝ) ≤ Real.smoothTransition (1 / 2) := by
    have h : expNegInvGlue (1 / 2 : ℝ) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
    simp only [Real.smoothTransition]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    norm_num
  have h : Real.smoothTransition (1 / 2) ≤ Real.smoothTransition (1 - 4 * s) :=
    Real.smoothTransition.monotone (by linarith)
  unfold Canon.Skein.bend
  linarith

/-- The lines make up the crossing of the other part of the library. -/
theorem mem_crossingModel_iff {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ Canon.Skein.crossingModel ↔ ∃ w x, q = crossingLine w x := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h0, h2⟩)
    · exact ⟨0, q 0, by ext i; fin_cases i <;> simp [crossingLine, h1, h2]⟩
    · exact ⟨1, q 1, by ext i; fin_cases i <;> simp [crossingLine, h0, h2]⟩
  · rintro ⟨w, x, rfl⟩
    fin_cases w
    · exact Or.inl ⟨by simp [crossingLine], by simp [crossingLine]⟩
    · exact Or.inr ⟨by simp [crossingLine], by simp [crossingLine]⟩

/-- The lines stay in the cube for coordinates below one. -/
theorem crossingLine_mem_modelBox (w : Fin 2) {x : ℝ} (hx : |x| < 1) :
    crossingLine w x ∈ Canon.Skein.modelBox := by
  intro i
  have h1 := Canon.Skein.bend_le (x ^ 2)
  have h2 := Canon.Skein.bend_nonneg (x ^ 2)
  fin_cases w <;> fin_cases i <;> simp [crossingLine, abs_of_nonneg h2, hx]
  linarith

/-- Near the middle of one line the other does not pass. -/
theorem eq_of_norm_crossingLine_sub_lt {w w' : Fin 2} {x : ℝ}
    (h : ‖crossingLine w' x - crossingLine w 0‖ < 1 / 32) : w' = w := by
  have hc : ∀ i, |crossingLine w' x i - crossingLine w 0 i| < 1 / 32 := fun i => by
    simpa using lt_of_le_of_lt (PiLp.norm_apply_le (crossingLine w' x - crossingLine w 0) i) h
  have h0 := hc 0
  have h2 := hc 2
  rw [abs_lt] at h0 h2
  fin_cases w <;> fin_cases w' <;> simp [crossingLine] at h0 h2 ⊢
  · have : Canon.Skein.bend 0 ≥ 1 / 16 := by
      simp [Canon.Skein.bend, Real.smoothTransition.one_of_one_le]
    linarith
  · have := le_bend (s := x ^ 2) (by nlinarith)
    linarith

/-- The middles of the two lines are at least `1/32` apart, and near them in the cube. -/
theorem mem_modelBox_of_norm_sub_lt {w : Fin 2} {q : EuclideanSpace ℝ (Fin 3)}
    (h : ‖q - crossingLine w 0‖ < 1 / 32) : q ∈ Canon.Skein.modelBox := by
  intro i
  have hi := lt_of_le_of_lt (PiLp.norm_apply_le (q - crossingLine w 0) i) h
  have h1 := Canon.Skein.bend_le (0 : ℝ)
  have h2 := Canon.Skein.bend_nonneg (0 : ℝ)
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hi
  rw [abs_lt]
  fin_cases w <;> fin_cases i <;> simp [crossingLine] at hi ⊢ <;> constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Canon.ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {L : Canon.FramedLink I M} {K : Set (TangentBundle I M)}

/-- **The parameters along the two lines** of a link with a bump crossing, near the middle. -/
theorem exists_crossing_parameters (hφ : Canon.Skein.IsPositiveEmbedding o φ)
    (h : Canon.Skein.AgreesWith φ K Canon.Skein.crossingModel L) {U : Set M} (hU : IsOpen U)
    (hLU : L.image ⊆ U) :
    ∃ (ι : Fin 2 → Fin L.numComponents) (T : Fin 2 → ℝ → ℝ) (σ : Fin 2 → ℝ) (ρ : ℝ),
      0 < ρ ∧ ρ ≤ 1 / 64 ∧ ∀ w, ContDiff ℝ ∞ (T w) ∧ (σ w = 1 ∨ σ w = -1) ∧
      (∀ q, ‖q - crossingLine w 0‖ < ρ → φ q ∈ U) ∧
      (∀ x ∈ Icc (-ρ) ρ, L.curve (ι w) (T w x) = φ (crossingLine w x) ∧
        0 < σ w * deriv (T w) x ∧ |T w x - T w 0| < 1 / 8) ∧
      ∀ j t q, ‖q - crossingLine w 0‖ < ρ → L.curve j t = φ q →
        ∃ (x : ℝ) (m : ℤ), x ∈ Icc (-ρ) ρ ∧ q = crossingLine w x ∧ j = ι w ∧ t = T w x + m := by
  have himg : L.image = Bundle.TotalSpace.proj '' K ∪
      φ '' (Canon.Skein.crossingModel ∩ Canon.Skein.modelBox) := by
    rw [Canon.FramedLink.image, h.2, image_union, Canon.Skein.localPiece, image_image]
    rfl
  have hmem : ∀ w, φ (crossingLine w 0) ∈ L.image := fun w => himg ▸
    Or.inr ⟨_, ⟨mem_crossingModel_iff.2 ⟨w, 0, rfl⟩, crossingLine_mem_modelBox w (by simp)⟩, rfl⟩
  have hline : ∀ w i t q, ‖q - crossingLine w 0‖ < 1 / 32 → L.curve i t = φ q →
      ∃ x, q = crossingLine w x := by
    intro w i t q hq hit
    have hbox := mem_modelBox_of_norm_sub_lt hq
    have : φ q ∈ L.image := hit ▸ L.proj_band_mem_image i t
    rw [himg] at this
    rcases this with hK | ⟨p, ⟨hp, -⟩, hpq⟩
    · exact (h.1.notMem_of_mem_left hK ⟨q, hbox, rfl⟩).elim
    · obtain rfl := hφ.1.injective hpq
      obtain ⟨w', x, rfl⟩ := mem_crossingModel_iff.1 hp
      obtain rfl := eq_of_norm_crossingLine_sub_lt hq
      exact ⟨x, rfl⟩
  have hopen : ∀ w, ∃ δ > 0, δ ≤ 1 / 64 ∧ ∀ q, ‖q - crossingLine w 0‖ < δ → φ q ∈ U := fun w => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hφ.1.continuous)
      (crossingLine w 0) (hLU (hmem w))
    exact ⟨min δ (1 / 64), lt_min hδ (by norm_num), min_le_right _ _, fun q hq =>
      hball (mem_ball_iff_norm.2 (lt_of_lt_of_le hq (min_le_left _ _)))⟩
  choose δ hδ hδ64 hδU using hopen
  choose ι T ρ hρ hρδ hT hrun huniq using fun w => exists_strand_parameter L hφ.2.1 hφ.1
    hφ.bijective_mfderiv (contDiff_crossingLine w) (crossingLine_lineAxis w) (hδ w) (hmem w)
    fun i t q hq => hline w i t q (hq.trans_le ((hδ64 w).trans (by norm_num)))
  have hsign : ∀ w, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ x ∈ Icc (-ρ w) (ρ w), 0 < s * deriv (T w) x := by
    intro w
    have hc : ContinuousOn (deriv (T w)) (Icc (-ρ w) (ρ w)) :=
      ((hT w).continuous_deriv (by simp)).continuousOn
    have h0 : (0 : ℝ) ∈ Icc (-ρ w) (ρ w) := ⟨by linarith [hρ w], (hρ w).le⟩
    rcases (hrun w 0 h0).2.1.lt_or_gt with hneg | hpos
    · refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
      by_contra hle
      obtain ⟨y, hy, hy0⟩ := isPreconnected_Icc.intermediate_value h0 hx hc
        (show (0 : ℝ) ∈ Icc (deriv (T w) 0) (deriv (T w) x) from ⟨hneg.le, by linarith⟩)
      exact (hrun w y hy).2.1 hy0
    · refine ⟨1, Or.inl rfl, fun x hx => ?_⟩
      by_contra hle
      obtain ⟨y, hy, hy0⟩ := isPreconnected_Icc.intermediate_value hx h0 hc
        (show (0 : ℝ) ∈ Icc (deriv (T w) x) (deriv (T w) 0) from ⟨by linarith, hpos.le⟩)
      exact (hrun w y hy).2.1 hy0
  choose σ hσ hσd using hsign
  refine ⟨ι, T, σ, min (ρ 0) (ρ 1), lt_min (hρ 0) (hρ 1),
    (min_le_left _ _).trans ((hρδ 0).trans (hδ64 0)), fun w => ?_⟩
  have hle : min (ρ 0) (ρ 1) ≤ ρ w := by fin_cases w <;> simp
  have hI : Icc (-min (ρ 0) (ρ 1)) (min (ρ 0) (ρ 1)) ⊆ Icc (-ρ w) (ρ w) :=
    Icc_subset_Icc (neg_le_neg hle) hle
  refine ⟨hT w, hσ w, fun q hq => hδU w q (hq.trans_le (hle.trans (hρδ w))),
    fun x hx => ⟨(hrun w x (hI hx)).1, hσd w x (hI hx), (hrun w x (hI hx)).2.2⟩,
    fun j t q hq hjt => ?_⟩
  obtain ⟨x, m, -, hqx, hj, ht⟩ := huniq w j t q (hq.trans_le hle) hjt
  refine ⟨x, m, abs_le.1 (le_of_lt (lt_of_le_of_lt ?_ hq)), hqx, hj, ht⟩
  simpa [hqx] using PiLp.norm_apply_le (q - crossingLine w 0) (lineAxis w)

variable (hE : finrank ℝ E = 3)

omit [FiniteDimensional ℝ E] in
/-- The vectors of a positive triple are independent. -/
theorem linearIndependent_of_isPositiveFrame {r : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {a b c : E} (h : Canon.IsPositiveFrame r (Canon.frameTriple hE a b c)) :
    LinearIndependent ℝ ![a, b, c] := by
  have hli : LinearIndependent ℝ (Canon.frameTriple hE a b c) := by
    induction r using Module.Ray.ind with | h g hg =>
    rw [Canon.isPositiveFrame_rayOfNeZero] at h
    by_contra hdep
    rw [g.map_linearDependent _ hdep] at h
    exact lt_irrefl _ h
  exact hli.comp (Fin.cast hE.symm) (Fin.cast_injective _)

/-- **The normals of the lines.**  Velocity along a line in the direction `σ w`, vertical and
normal make a positive frame. -/
theorem isPositiveFrame_sideVec (hφ : Canon.Skein.IsPositiveEmbedding o φ) (σ : Fin 2 → ℝ)
    (w : Fin 2) (x : ℝ) {c : ℝ} (hc : 0 < c * σ w) :
    Canon.IsPositiveFrame (o.orient (φ (crossingLine w x))) (Canon.frameTriple hE
      (Canon.differential (𝓡 3) I φ (crossingLine w x) (c • deriv (crossingLine w) x))
      (Canon.differential (𝓡 3) I φ (crossingLine w x) Canon.Skein.vertical)
      (Canon.differential (𝓡 3) I φ (crossingLine w x) (sideVec σ w))) := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  refine ((hφ.isOrientationPreserving (crossingLine w x)).isPositiveFrame_frameTriple
    (h := h3) (h' := hE) _ _ _).2 ?_
  show Canon.IsPositiveFrame (Canon.euclideanOrientation 3) _
  rw [Canon.euclideanOrientation, Canon.Basis.isPositiveFrame_orientation,
    Module.Basis.det_reindex]
  have hd : deriv (crossingLine w) x (lineAxis w) = 1 := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (lineAxis w)).hasFDerivAt.comp_hasDerivAt x
      ((contDiff_crossingLine w).differentiable (by simp) x).hasDerivAt
    exact h1.unique (show HasDerivAt (fun y => crossingLine w y (lineAxis w)) 1 x by
      simpa using hasDerivAt_id' x)
  fin_cases w <;> simp [lineAxis] at hd <;>
    simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply,
      Canon.frameTriple, Canon.Skein.vertical, sideVec, hd] <;>
    simpa [mul_comm] using hc

/-- **A positive field along a link** in an oriented manifold. -/
theorem exists_positive_field [T2Space M] [SecondCountableTopology M]
    (o : Canon.ManifoldOrientation I M) (L : Canon.FramedLink I M) :
    ∃ w₀ : Fin L.numComponents → ℝ → E,
      (∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => (⟨L.curve i t, w₀ i t⟩ : TangentBundle I M)) ∧
      (∀ i, Periodic (w₀ i) 1) ∧
      ∀ i t, Canon.IsPositiveFrame (o.orient (L.curve i t)) (Canon.frameTriple hE
        (Canon.curveVelocity I (L.curve i) t : E) (framingVec L i t) (w₀ i t)) := by
  obtain ⟨C, hC⟩ := Canon.exists_isCrossField (J := I) hE o
  let vel : Fin L.numComponents → ℝ → E := fun i t => Canon.curveVelocity I (L.curve i) t
  have hvel : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞
      fun t => (⟨L.curve i t, vel i t⟩ : TangentBundle I M) := by
    intro i
    have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    exact ((L.contMDiff_curve i).contMDiff_tangentMap (by simp)).comp h1
  let Cf : M → E → E → E := fun x a b => C x a b
  refine ⟨fun i t => Cf (L.curve i t) (vel i t) (framingVec L i t), fun i t => ?_, fun i t => ?_,
    fun i t => hC.positive _ _ _ (L.isFramedLinkBand.independent i t)⟩
  · exact hC.contMDiffAt_apply (hvel i t) (L.isFramedLinkBand.smooth i t)
  · have hp : ∀ r, L.band i (r + 1) = L.band i r := L.isFramedLinkBand.periodic i
    have h1 : vel i (t + 1) = vel i t := by
      have hh : HasFDerivAt (fun r : ℝ => r + 1) (ContinuousLinearMap.id ℝ ℝ) t :=
        (hasFDerivAt_id t).add_const 1
      have h := ((show MDifferentiableAt 𝓘(ℝ) I (L.curve i) (t + 1) from
        (L.contMDiff_curve i).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
          hh.hasMFDerivAt).mfderiv
      rw [show L.curve i ∘ (fun r : ℝ => r + 1) = L.curve i from funext (L.periodic_curve i)] at h
      exact (DFunLike.congr_fun h (1 : ℝ)).symm
    show Cf (L.curve i (t + 1)) (vel i (t + 1)) (framingVec L i (t + 1)) = _
    rw [h1, framingVec, hp t]
    rw [L.periodic_curve i t]
    rfl

end Skein.OtherBridge
