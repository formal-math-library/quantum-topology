/-
Frames along the boundaries of curves with a hole.
-/
import Canon.Lemmas.BareCurves.Linear.FrameSigns
import Canon.Lemmas.BareCurves.Neck.GluedFrames
import Canon.Lemmas.BareCurves.Neck.HoleCircle
import Canon.Lemmas.BareCurves.Neck.HoleLoop
import Canon.Lemmas.BareCurves.Neck.ModelSections
import Canon.Lemmas.BareCurves.Neck.NodeFrames
import Canon.Lemmas.FundamentalGroup.CocycleCircle

/-!
# Frames along the boundaries of curves with a hole

Let a rotation along a curve be adapted to frames that close up.  Then the rotations along the
curves with a hole are adapted to frames that close up: off the node the frames are carried to these
curves, and on the new circle they are given by the model.

## Main result

* `BareCurves.Hole.Turns.eventually_isAdapted`: the rotations are adapted to frames.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The real parts of the coordinates. -/
private def rePart : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun k => Complex.ofRealCLM.comp (Complex.reCLM.comp (.proj k))

/-- The opposites of the imaginary parts of the coordinates. -/
private def imPart : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun k => Complex.ofRealCLM.comp (-Complex.imCLM.comp (.proj k))

private theorem rePart_sub_imPart (z : Fin 3 → ℂ) : rePart z - Complex.I • imPart z = z := by
  ext k
  change ((z k).re : ℂ) - Complex.I * ((-(z k).im : ℝ) : ℂ) = z k
  conv_rhs => rw [← Complex.re_add_im (z k)]
  push_cast
  ring

variable {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)} {e : ℂ → Fin 3 → ℂ}

/-- On the boundary circle of the model the section consists of two real vectors, and the rotation
turns them to each other. -/
private theorem exists_section_eq (hN : IsHoleModel N W e) {s : ℂ} (hs : ‖s‖ = 1) : ∃ c > (0 : ℝ),
    let α : ℂ := s.re
    let β : ℂ := s.im
    rePart (e s) = α • ![α, β, 0] + β • ![0, 0, (c : ℂ)] ∧
      imPart (e s) = α • ![0, 0, (c : ℂ)] - β • ![α, β, 0] ∧
      N s (rePart (e s)) = imPart (e s) ∧ N s (imPart (e s)) = -rePart (e s) := by
  obtain ⟨c, hc, h1, h2, h3⟩ := hN.2.2 s hs
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have h4 : rePart (e s) = (s.re : ℂ) • ![(s.re : ℂ), (s.im : ℂ), 0] +
      (s.im : ℂ) • ![0, 0, (c : ℂ)] := by
    rw [h3]
    ext k
    fin_cases k <;> simp [rePart]
  have h5 : imPart (e s) = (s.re : ℂ) • ![0, 0, (c : ℂ)] -
      (s.im : ℂ) • ![(s.re : ℂ), (s.im : ℂ), 0] := by
    rw [h3]
    ext k
    fin_cases k <;> simp [imPart]
  have h6 : (![0, 0, (c : ℂ)] : Fin 3 → ℂ) = (c : ℂ) • ![0, 0, 1] := by simp
  refine ⟨c, hc, h4, h5, ?_, ?_⟩
  · rw [h4, h5, map_add, map_smul, map_smul, h6, map_smul, h1, h2, smul_neg, smul_smul (c : ℂ),
      mul_inv_cancel₀ hc0, one_smul]
    module
  · rw [h4, h5, map_sub, map_smul, map_smul, h6, map_smul, h1, h2, smul_neg, smul_smul (c : ℂ),
      mul_inv_cancel₀ hc0, one_smul]
    module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {J' : ℝ → EndoField E X} {t₀ : ℝ} {u : BareMap (range i)} {B : Hole J' i t₀ u}

open Hole

omit [FiniteDimensional ℝ E] in
/-- Frames at the points of the new circle with the coordinates given by the model. -/
private theorem eventually_exists_circleFrame (hN : IsHoleModel N W e)
    (hE : Module.finrank ℝ E = 6) (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hp : IsPositiveAt (E := E) o i (B.chart 0) (u.toFun (B.disc 0))) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ s : ℂ, ‖s‖ = 1 → ∀ b : ℝ, 0 < b → ∃ F : OrientedFrameBundle o,
        i F.1.1 = (B.curve (ε ^ 2)).toFun (B.neckPoint ε s) ∧ ∀ k, chartVector (E := E)
          (B.chart (ε ^ 2)) ((B.curve (ε ^ 2)).toFun (B.neckPoint ε s)) (frameVector i F k) =
            (![(b : ℂ) • ![(s.im : ℂ), -s.re, 0], rePart (e s), imPart (e s)] :
              Fin 3 → Fin 3 → ℂ) k := by
  obtain ⟨hx0, hx1⟩ := B.chart_disc (mem_ball_self B.radius_pos)
  obtain ⟨δ, hδ, F, hF⟩ := B.isFlatChart.exists_coordinateFrames hE hi hx0 (by
    rw [hx1]
    ext k
    fin_cases k <;> simp) hp
  have hδ' : 0 < min B.radius (min 1 (δ / 2)) :=
    lt_min B.radius_pos (lt_min one_pos (half_pos hδ))
  filter_upwards [Ioo_mem_nhdsGT hδ'] with ε hε' s hs b hb
  have hε : ε ∈ Ioo 0 B.radius := ⟨hε'.1, hε'.2.trans_le (min_le_left _ _)⟩
  have hε1 : ε < 1 := hε'.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεδ : ε < δ / 2 := hε'.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨c, hc, h2, h3, -, -⟩ := exists_section_eq hN hs
  have h4 : s.re ^ 2 + s.im ^ 2 = 1 := by
    rw [← Complex.sq_norm_sub_sq_im, hs]
    ring
  obtain ⟨-, h5, h6⟩ := chart_neckPoint hε le_rfl hs.ge (by rw [hs, mul_one]; exact hε.2)
  let Q : Matrix (Fin 3) (Fin 3) ℝ := !![b * s.im, -(b * s.re), 0;
    s.re * s.re, s.re * s.im, s.im * c; -(s.im * s.re), -(s.im * s.im), s.re * c]
  have hQ : Q.det = b * c := by
    rw [Matrix.det_fin_three]
    simp [Q]
    linear_combination b * c * (s.re ^ 2 + s.im ^ 2 + 1) * h4
  have h7 : |ε ^ 2| < δ := by
    rw [abs_of_pos (pow_pos hε.1 2)]
    nlinarith [hε.1]
  have h8 : ‖![2 * ε * s.re, 2 * ε * s.im, 0]‖ < δ := by
    have h9 (x : ℝ) (hx : |x| ≤ ‖s‖) : ‖2 * ε * x‖ < δ := by
      rw [norm_mul, Real.norm_of_nonneg (by linarith [hε.1]), Real.norm_eq_abs]
      rw [hs] at hx
      nlinarith [hε.1]
    refine (pi_norm_lt_iff hδ).2 fun k => ?_
    fin_cases k
    exacts [h9 _ (Complex.abs_re_le_norm s), h9 _ (Complex.abs_im_le_norm s), by simpa]
  obtain ⟨h9, h10, h11⟩ := hF ⟨(ε ^ 2, ![2 * ε * s.re, 2 * ε * s.im, 0], Q), h7, h8, by
    rw [hQ]
    exact mul_pos hb hc⟩
  have h12 : s⁻¹ = s.re - s.im * Complex.I := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hs]
    simp [Complex.ext_iff]
  have h13 : i (F _).1.1 = (B.curve (ε ^ 2)).toFun (B.neckPoint ε s) :=
    B.isFlatChart.injOn _ h9 h5 (h10.trans (by
      rw [h6, h12]
      ext k
      fin_cases k
      · simp [Complex.ext_iff]
        ring
      · simp [Complex.ext_iff]
        ring
      · simp))
  rw [h13] at h11
  refine ⟨F _, h13, fun k => (h11 k).trans ?_⟩
  rw [h2, h3]
  ext j
  fin_cases k <;> fin_cases j <;> simp [Q]

/-- **Frames along the boundaries of the curves with a hole**, to which the rotations are adapted.
Off the node they are carried from the limit curve, and on the new circle they are given by the
model. -/
private theorem eventually_exists_frames (T : B.Turns N W) (hN : IsHoleModel N W e)
    (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    (hp : IsPositiveAt (E := E) o i (B.chart 0) (u.toFun (B.disc 0)))
    {f : C((𝓡∂ 2).boundary u.carrier, OrientedFrameBundle o)} {n : u.carrier → E}
    (hf : ∀ p, i (f p).1.1 = u.toFun p)
    (hA : IsAdaptedWith (J' t₀) u.toFun i {B.disc 0} T.limit f n) {δ : ℝ} (hδ : δ ∈ Ioc 0 T.size)
    (hn : ∀ a ∈ ball (0 : ℂ) δ,
      chartVector (B.chart 0) (u.toFun (B.disc a)) (n (B.disc a)) = ![1, Complex.I, -Complex.I])
    {ψ : ∀ r, (B.curve r).carrier → u.carrier} (hC : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsCommonPart (J' t₀) (J' (B.time (ε ^ 2))) i u.toFun (B.curve (ε ^ 2)).toFun
        (B.disc '' ball 0 (δ / 2))ᶜ (B.map (ε ^ 2)) (ψ (ε ^ 2)) (T.transport ε) (T.transportInv ε)
          T.limit (T.turn ε))
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p : (𝓡∂ 2).boundary u.carrier, p.1 ∈ (B.disc '' ball 0 (δ / 2))ᶜ →
      ∃ F : OrientedFrameBundle o, i F.1.1 = B.path (ε ^ 2) p ∧ (∃ r > 0, frameVector i F 0 =
        curveDeriv (E := E) (B.path (ε ^ 2)) p (EuclideanSpace.single 1 r)) ∧
          ∀ k ≠ 0, frameVector i F k = T.transport ε p (frameVector i (f p) k)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (f' : C((𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier, OrientedFrameBundle o))
        (n' : (B.curve (ε ^ 2)).carrier → E),
      (∀ p, i (f' p).1.1 = (B.curve (ε ^ 2)).toFun p ∧ ∃ r > 0, frameVector i (f' p) 0 =
        curveDeriv (E := E) (B.curve (ε ^ 2)).toFun p (EuclideanSpace.single 1 r)) ∧
      IsAdaptedWith (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun i ∅ (T.turn ε) f' n' ∧
      (∀ x ∈ (B.disc '' ball 0 (δ / 2))ᶜ, ∀ hx hx', ∀ k ≠ 0,
        frameVector i (f' ⟨B.map (ε ^ 2) x, hx'⟩) k =
          T.transport ε x (frameVector i (f ⟨x, hx⟩) k)) ∧
      ∀ q : (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier, q.1 ∈ B.neck δ (ε ^ 2) →
        let s := B.neckCoord ε q
        let ζ (k) := chartVector (E := E) (B.chart (ε ^ 2)) ((B.curve (ε ^ 2)).toFun q)
          (frameVector i (f' q) k)
        (∃ b > (0 : ℝ), ζ 0 = (b : ℂ) • ![(s.im : ℂ), -s.re, 0]) ∧ ζ 1 = rePart (e s) ∧
          ζ 2 = imPart (e s) := by
  have hi := hu.isSmoothEmbedding
  have hE := hu.finrank_eq
  have hδB : δ ≤ B.radius := (hδ.2.trans_lt T.size_lt).le
  set K := (B.disc '' ball 0 (δ / 2))ᶜ with hK
  have hKc : IsClosed K := (B.isOpen_image_disc isOpen_ball
    (ball_subset_ball (by linarith [hδ.1]))).isClosed_compl
  filter_upwards [hB, hC, T.isBoundaryRotation, nhdsWithin_le_nhds T.transport_disc, T.turn_disc,
    hF, eventually_exists_circleFrame (o := o) hN hE hi hp,
    Ioo_mem_nhdsGT (show 0 < δ / 8 by linarith [hδ.1])] with ε hB hC hI hΘ hIN hF hF' hε'
  have hε : ε ∈ Ioo 0 δ := ⟨hε'.1, by linarith [hε'.2, hδ.1]⟩
  have hε2 : ε ≤ δ / 2 := by linarith [hε'.2, hδ.1]
  have hδ2 : δ / 2 < δ := half_lt_self hδ.1
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  have hnorm (s : ℂ) : ‖(ε * s : ℂ)‖ = ε * ‖s‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
  have hΩ : IsOpen {s : ℂ | 9 / 10 < ‖s‖} := isOpen_lt continuous_const continuous_norm
  set v := (B.curve (ε ^ 2)).toFun with hv
  let C (q : (B.curve (ε ^ 2)).carrier) : E →L[ℝ] Fin 3 → ℂ := chartVector (B.chart (ε ^ 2)) (v q)
  -- the rotation over the neck
  have hneck (q) (hq : q ∈ B.neck δ (ε ^ 2)) : (ε ^ 2, v q) ∈ B.region ∧
      9 / 10 < ‖B.neckCoord ε q‖ ∧ ∀ a, C q (T.turn ε q a) = N (B.neckCoord ε q) (C q a) := by
    obtain ⟨s, hs, hs', rfl⟩ := (mem_neck_iff hε hδB).1 hq
    obtain ⟨h1, h2, -⟩ := chart_neckPoint hε hδB hs hs'
    rw [neckCoord_neckPoint hε hδB hs hs']
    refine ⟨h2, lt_of_lt_of_le (by norm_num) hs, fun a => ?_⟩
    have h3 := hIN (ε * s) (mem_ball_zero_iff.2 ((hnorm s).trans_lt (hs'.trans_le hδ.2))) (by
      rw [hnorm]
      exact le_mul_of_one_le_right hε.1.le hs) a
    rwa [h1, mul_div_cancel_left₀ _ hε0] at h3
  have hCi (q) (hq : q ∈ B.neck δ (ε ^ 2)) : (C q).IsInvertible :=
    B.isFlatChart.isInvertible_chartVector hE (hneck q hq).1
  -- the section
  obtain ⟨n', hnK, hnA⟩ := hC.exists_field hCi subset_rfl (w := n)
    (c := fun q => e (B.neckCoord ε q)) fun x hx hxA => by
      obtain ⟨s, hs, hs2, hs', rfl⟩ := exists_disc_eq hε hδB hε2 hx hxA
      have hsδ : (ε * s : ℂ) ∈ ball 0 δ := mem_ball_zero_iff.2 ((hnorm s).trans_lt hs')
      have hs0 : s ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hs)
      have h2 := hΘ (ε * s) (ball_subset_ball hδ.2 hsδ) (mul_ne_zero hε0 hs0) (by
        rw [hnorm, sq]
        exact mul_le_mul (hε.2.trans_le hδ.2).le (le_mul_of_one_le_right hε.1.le hs) hε.1.le
          T.size_pos.le) (n (B.disc (ε * s)))
      rw [(chart_neckPoint hε hδB hs hs').1, hn _ hsδ] at h2
      refine h2.trans ?_
      have h3 : B.neckCoord ε (B.map (ε ^ 2) (B.disc (ε * s))) = s :=
        neckCoord_neckPoint hε hδB hs hs'
      rw [h3, (hN.2.1 s (by
        by_contra! h4
        nlinarith [hε'.1, hε'.2])).2.2.2]
      have h4 : √5 * ε / (ε * s) = √5 / s := by
        field_simp
      have h5 : (ε : ℂ) ^ 2 / (ε * s) ^ 2 = (s ^ 2)⁻¹ := by
        field_simp
      ext k
      fin_cases k <;> simp [h4, h5, ← sq]
  have hsec (q) (hq : q ∈ B.neck δ (ε ^ 2)) := hN.1.isAdapted_section B.isFlatChart hΩ hE
    (hB.contMDiff q) (hneck q hq).1 (contMDiffAt_neckCoord hε hδB hB.contMDiff hq)
    (hneck q hq).2.1 (hneck q hq).2.2 (mem_of_superset ((isOpen_neck hε hδB).mem_nhds hq) hnA)
  -- the fields along the boundary
  have hfield (k : Fin 3) (P : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ)) :
      ∃ w : (B.curve (ε ^ 2)).carrier → E,
        (∀ x ∈ K, ∀ hx, w (B.map (ε ^ 2) x) = T.transport ε x (frameVector i (f ⟨x, hx⟩) k)) ∧
        (∀ q ∈ B.neck δ (ε ^ 2), C q (w q) = P (e (B.neckCoord ε q))) ∧
        ContinuousOn (fun q => (⟨v q, w q⟩ : TangentBundle 𝓘(ℝ, E) X))
          ((𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier) := by
    obtain ⟨w, h1, h2⟩ := hC.exists_field hCi (Q := K ∩ (𝓡∂ 2).boundary u.carrier)
      inter_subset_left (w := Function.extend Subtype.val (fun p => frameVector i (f p) k) 0)
      (c := fun q => P (e (B.neckCoord ε q)))
      fun x hx hxA => absurd hxA (notMem_neck hε hδB hε2 hx.1 hx.2)
    have h3 (x) (hx : x ∈ K) (hxS) : w (B.map (ε ^ 2) x) =
        T.transport ε x (frameVector i (f ⟨x, hxS⟩) k) :=
      (h1 x ⟨hx, hxS⟩).trans (congrArg _ (Subtype.val_injective.extend_apply _ _
        (⟨x, hxS⟩ : (𝓡∂ 2).boundary u.carrier)))
    refine ⟨w, h3, fun q hq => (congrArg (C q) (h2 q hq)).trans ((hCi q hq).self_apply_inverse _),
      hC.continuousOn_frameVector hi.contMDiff hu.contMDiff hf
        (fun q => exists_map_eq_of_notMem_neck hδB hδ2) h3 fun q hq => ?_⟩
    have h4 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun q => P (e (B.neckCoord ε q))) q :=
      ContMDiffAt.comp q (g := fun s => P (e s)) ((P.contDiff.comp_contDiffOn
        hN.1.contDiffOn_section).contDiffAt (hΩ.mem_nhds (hneck q hq).2.1)).contMDiffAt
          (contMDiffAt_neckCoord hε hδB hB.contMDiff hq)
    refine (B.isFlatChart.contMDiffAt_inverse (hneck q hq).1 hE (hB.contMDiff q)
      h4).continuousAt.congr ?_
    filter_upwards [(isOpen_neck hε hδB).mem_nhds hq] with q hq
    rw [h2 q hq]
  obtain ⟨w₁, hw₁K, hw₁A, hw₁⟩ := hfield 1 rePart
  obtain ⟨w₂, hw₂K, hw₂A, hw₂⟩ := hfield 2 imPart
  have hcircle (q) (hq : q ∈ B.neck δ (ε ^ 2))
      (hqS : q ∈ (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier) : ∃ b > (0 : ℝ),
        C q (curveDeriv v q (EuclideanSpace.single 1 1)) =
          (b : ℂ) • ![((B.neckCoord ε q).im : ℂ), -(B.neckCoord ε q).re, 0] := by
    refine exists_chartVector_boundary hε hδB hB hq hqS fun a =>
      (hN.1.turn_eq_zero_iff _ (hneck q hq).2.1 _).1 (((hneck q hq).2.2 _).symm.trans ?_)
    rw [((hI.1.2 _ _).1).2 ⟨a, rfl⟩, map_zero]
  obtain ⟨f', hf'⟩ := exists_frames_of_fields (o := o) hi hB.contMDiff hw₁ hw₂ fun p hp => by
    by_cases hpA : p ∈ B.neck δ (ε ^ 2)
    · obtain ⟨b, hb, h1⟩ := hcircle p hpA hp
      obtain ⟨F, hF, h2⟩ := hF' _ (norm_neckCoord hε hδB hpA hp) b hb
      rw [(neckPoint_neckCoord hε hδB hpA).2.2] at hF h2
      have hinj := (hCi p hpA).injective
      exact ⟨F, hF, ⟨1, one_pos, hinj ((h2 0).trans h1.symm)⟩,
        hinj ((h2 1).trans (hw₁A p hpA).symm), hinj ((h2 2).trans (hw₂A p hpA).symm)⟩
    · obtain ⟨x, hx, rfl⟩ := exists_map_eq_of_notMem_neck hδB hδ2 hpA
      have hxK : x ∈ K := interior_subset hx
      have hxS := (hC.mem_boundary_iff x hxK).1 hp
      obtain ⟨F, hF, ⟨r, hr, h0⟩, h1⟩ := hF ⟨x, hxS⟩ hxK
      obtain ⟨r', hr', h2⟩ := exists_curveDeriv_eq (ρ := δ / 2) ⟨hε.1, by linarith [hε'.2, hδ.1]⟩
        (hδ2.le.trans hδB) hB.contMDiff hxK hxS hr
      exact ⟨F, hF.trans (curve_map_eq hε hδB hε2 hxK).symm, ⟨r', hr', h0.trans h2⟩,
        (h1 1 (by simp)).trans (hw₁K x hxK hxS).symm, (h1 2 (by simp)).trans (hw₂K x hxK hxS).symm⟩
  refine ⟨f', n', fun p => (hf' p).1, hC.isAdaptedWith hA hKc ?_
    (fun x hx => mem_interior_or_mem_neck hε hδB hε2 hx hδ2)
    (fun q => exists_map_eq_of_notMem_neck hδB hδ2)
    (fun q => not_disjoint_of_mem_neck hε hδB) hnK
    (fun x hx hxS hx' => ⟨(hf' _).2.1.trans (hw₁K x hx hxS), (hf' _).2.2.trans (hw₂K x hx hxS)⟩)
    (fun q hq => (hsec q hq).1) (fun q hq => (hsec q hq).2) ?_,
    fun x hx hxS hx' k hk => ?_, fun q hq => ?_⟩
  · rw [disjoint_singleton_left]
    exact fun h => h ⟨0, mem_ball_self (half_pos hδ.1), rfl⟩
  · intro q hq
    obtain ⟨c, -, -, -, h1, h2⟩ := exists_section_eq hN (norm_neckCoord hε hδB hq q.2)
    obtain ⟨h3, h4, h5⟩ := hneck q hq
    have h6 := (hN.1.turn_section _ h4).2
    rw [(hf' q).2.1, (hf' q).2.2]
    refine B.isFlatChart.isAdapted_frame h3 h5 ?_ ?_
    · refine (congrArg (N _) (hw₁A q hq)).trans
        (Eq.trans ?_ (congrArg (fun z => -N _ (N _ z)) (hw₂A q hq)).symm)
      rw [h1, h2, map_neg, neg_neg, h1]
    · have h7 : C q (w₁ q) - Complex.I • C q (w₂ q) = e (B.neckCoord ε q) := by
        rw [hw₁A q hq, hw₂A q hq, rePart_sub_imPart]
      refine ((congrArg (C q) (hnA q hq)).trans ((hCi q hq).self_apply_inverse _)).trans
        (Eq.trans ?_ (congrArg (fun z => -N _ (N _ z)) h7).symm)
      rw [h6, map_smul, h6, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  · fin_cases k
    exacts [absurd rfl hk, (hf' _).2.1.trans (hw₁K x hx hxS), (hf' _).2.2.trans (hw₂K x hx hxS)]
  · obtain ⟨b, hb, h1⟩ := hcircle q hq q.2
    obtain ⟨r, hr, h2⟩ := (hf' q).1.2
    refine ⟨⟨r * b, mul_pos hr hb, (congrArg (C q) h2).trans ?_⟩,
      (congrArg _ (hf' q).2.1).trans (hw₁A q hq), (congrArg _ (hf' q).2.2).trans (hw₂A q hq)⟩
    have h3 : (EuclideanSpace.single 1 r : EuclideanSpace ℝ (Fin 2)) =
        r • EuclideanSpace.single 1 1 := by
      ext k
      fin_cases k <;> simp
    rw [h3, map_smul, map_smul, h1, Complex.ofReal_mul, mul_smul]
    rfl

/-- **The rotations along the curves with a hole are adapted to frames.** -/
theorem Hole.Turns.eventually_isAdapted (T : B.Turns N W) (hN : IsHoleModel N W e)
    (hc : IsSpinTest closes) (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    (hp : IsPositiveAt (E := E) o i (B.chart 0) (u.toFun (B.disc 0)))
    {f : C((𝓡∂ 2).boundary u.carrier, OrientedFrameBundle o)} {n : u.carrier → E}
    (hf : IsFrameFor (E := E) i closes u.toFun f)
    (hA : IsAdaptedWith (J' t₀) u.toFun i {B.disc 0} T.limit f n) (hs : B.IsStandard n) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ f : C((𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier, OrientedFrameBundle o),
      IsFrameFor (E := E) i closes (B.curve (ε ^ 2)).toFun f ∧
        IsAdapted (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun i (T.turn ε) f := by
  have hi := hu.isSmoothEmbedding
  -- the section is standard over a disc
  obtain ⟨δ, hδ, hn⟩ : ∃ δ ∈ Ioc 0 T.size, ∀ a ∈ ball (0 : ℂ) δ,
      chartVector (B.chart 0) (u.toFun (B.disc a)) (n (B.disc a)) =
        ![1, Complex.I, -Complex.I] := by
    have h1 : ContinuousAt B.disc 0 :=
      B.contMDiffOn_disc.continuousOn.continuousAt (ball_mem_nhds 0 B.radius_pos)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually hs)
    exact ⟨min δ T.size, ⟨lt_min hδ T.size_pos, min_le_right _ _⟩, fun a ha =>
      h2 a (ball_subset_ball (min_le_left _ _) ha)⟩
  have hδB : δ ≤ B.radius := (hδ.2.trans_lt T.size_lt).le
  have hδ2 : δ / 2 < δ := half_lt_self hδ.1
  have hKc : IsClosed (B.disc '' ball 0 (δ / 2))ᶜ :=
    (B.isOpen_image_disc isOpen_ball (ball_subset_ball (hδ2.le.trans hδB))).isClosed_compl
  obtain ⟨ψ, hC⟩ := T.exists_isCommonPart hu hB (δ := δ / 2) ⟨half_pos hδ.1, hδ2.trans_le hδB⟩
  have hp0 : B.path (0 ^ 2) = u.toFun := by rw [zero_pow two_ne_zero, B.path_zero]
  have hG := ((T.isTransport (δ / 2) (half_pos hδ.1)).mono (K' := (B.disc '' ball 0 (δ / 2))ᶜ)
    fun x hx a ha h => hx ⟨a, ha, h.symm⟩).eventually_frames hKc.isCompact hi (by
      simpa only [hp0] using hu.contMDiff) (f := f) (by simpa only [hp0] using hf.1)
  replace hG := hG.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  -- frames on the new circle close up
  obtain ⟨hx0, hx1⟩ := B.chart_disc (mem_ball_self B.radius_pos)
  obtain ⟨δ₁, hδ₁, hloop⟩ := B.isFlatChart.exists_forall_closes hu.finrank_eq hi hx0 (by
    rw [hx1]
    ext k
    fin_cases k <;> simp) hp hc
  have hε₀ : 0 < min (δ / 2) (min 1 (δ₁ / 2)) :=
    lt_min (half_pos hδ.1) (lt_min one_pos (half_pos hδ₁))
  filter_upwards [hB, hC, eventually_exists_frames T hN hu hB hp (fun p => (hf.1 p).1) hA hδ hn hC
    (hG.mono fun ε h => h.1), hG, Ioo_mem_nhdsGT hε₀] with ε hB hC ⟨f', n', h1, h2, h3, h4⟩ hG hε'
  refine ⟨f', ⟨h1, ?_⟩, h2.isAdapted (empty_subset _)⟩
  have hε2 : ε < δ / 2 := hε'.2.trans_le (min_le_left _ _)
  have hε : ε ∈ Ioo 0 δ := ⟨hε'.1, hε2.trans hδ2⟩
  obtain ⟨s, hs, hcs⟩ := hc.exists_isCocycleOn
  refine (exists_isPotentialAlong_iff hs hcs f').1 ?_
  -- off the new circle
  obtain ⟨m, hm, hm1, hm2⟩ := hC.exists_boundaryMap hKc fun q =>
    exists_map_eq_of_notMem_neck hδB hδ2
  obtain ⟨t, ht⟩ := (exists_isPotentialAlong_iff hs hcs f).2 hf.2
  obtain ⟨G⟩ := hG.2 (f'.comp m) fun p => ⟨(h1 (m p)).1.trans (by
    rw [hm1, curve_map_eq hε hδB hε2.le p.2]), fun k hk => by
      have h5 : m p = ⟨B.map (ε ^ 2) p.1, (hC.mem_boundary_iff _ p.2).2 p.1.2⟩ :=
        Subtype.ext (hm1 p)
      rw [ContinuousMap.comp_apply, h5]
      exact h3 _ p.2 _ _ k hk⟩
  let F : (f.comp ⟨Subtype.val, continuous_subtype_val⟩).Homotopy (f'.comp m) :=
    ContinuousMap.Homotopy.comp (.refl ⟨Prod.snd, continuous_snd⟩) G.toHomotopy
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, VanKampen.IsPotentialAlong s (f'.comp m) t₁ :=
    ⟨_, VanKampen.IsPotentialAlong.of_homotopy hs (ht.comp _) F⟩
  -- on the new circle
  have hz (z : Circle) : 1 ≤ ‖(z : ℂ)‖ ∧ ε * ‖(z : ℂ)‖ < δ := by
    rw [Circle.norm_coe, mul_one]
    exact ⟨le_rfl, hε.2⟩
  let χ : C(Circle, (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier) :=
    ⟨fun z => ⟨B.neckPoint ε z, (neckPoint_mem_boundary_iff hε hδB (hz z).1 (hz z).2).2
      z.norm_coe⟩, Continuous.subtype_mk ((continuousOn_neckPoint hε hδB).comp_continuous
        (f := fun z : Circle => (z : ℂ)) (by fun_prop) hz) _⟩
  have h6 : closes (f'.comp χ) := by
    refine hloop (ε ^ 2) ?_ _ fun z => ?_
    · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (pow_pos hε.1 2)]
      have h7 := hε'.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h8 := hε'.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      nlinarith [hε.1]
    obtain ⟨-, h7, h14⟩ := chart_neckPoint hε hδB (hz z).1 (hz z).2
    obtain ⟨c, hc, h9, h10, -, -⟩ := exists_section_eq hN z.norm_coe
    obtain ⟨⟨b, hb, h11⟩, h12, h13⟩ := h4 (χ z)
      ((mem_neck_iff hε hδB).2 ⟨z, (hz z).1, (hz z).2, rfl⟩)
    have h16 : B.neckCoord ε (χ z) = z := neckCoord_neckPoint hε hδB (hz z).1 (hz z).2
    rw [h16] at h11 h12 h13
    rw [ContinuousMap.comp_apply, (h1 (χ z)).1]
    refine ⟨h7, h14.symm ▸ (pi_norm_lt_iff hδ₁).2 fun k => ?_, b, hb, c, hc, h11, h12.trans h9,
      h13.trans h10⟩
    have h15 {a : ℂ} (ha : ‖a‖ ≤ ‖(z : ℂ)‖ + ‖(z : ℂ)⁻¹‖) : ‖ε * a‖ < δ₁ := by
      rw [norm_inv, Circle.norm_coe, inv_one] at ha
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
      have h8 := hε'.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      nlinarith [hε.1]
    fin_cases k
    · exact h15 (norm_add_le _ _)
    · change ‖-Complex.I * (ε * ((z : ℂ) - (z : ℂ)⁻¹))‖ < δ₁
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact h15 (norm_sub_le _ _)
    · simpa using hδ₁
  obtain ⟨t₂, ht₂⟩ := hs.exists_isPotentialAlong_circle ((hcs _).1 h6)
  refine hs.exists_isPotentialAlong_of_isEmbedding hm
    (W := {q : (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier | q.1 ∈ B.neck δ (ε ^ 2)})
    ((isOpen_neck hε hδB).preimage continuous_subtype_val) hm2
    (t₁ := fun q => t₂ (Circle.exp (B.neckCoord ε q).arg)) (fun {a b} p hp => ?_) ht₁ fun z hz => ?_
  · let z (τ) : Circle :=
      ⟨B.neckCoord ε (p τ), mem_sphere_zero_iff_norm.2 (norm_neckCoord hε hδB (hp τ) (p τ).2)⟩
    have h7 : Continuous z := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun τ =>
      (contMDiffAt_neckCoord hε hδB hB.contMDiff (hp τ)).continuousAt.comp
        (f := fun τ => (p τ).1) (by fun_prop)) _
    have h8 (τ) : Circle.exp (B.neckCoord ε (p τ)).arg = z τ := Circle.exp_arg (z τ)
    have h9 := ht₂ (⟨⟨z, h7⟩, rfl, rfl⟩ : Path (z 0) (z 1))
    have h10 := h8 0
    have h11 := h8 1
    rw [p.source] at h10
    rw [p.target] at h11
    rw [h10, h11]
    exact (VanKampen.congr_of_forall_eq s _ _ fun τ => congrArg f'
      (Subtype.ext (neckPoint_neckCoord hε hδB (hp τ)).2.2.symm : p τ = χ (z τ))).trans h9
  · refine absurd ?_ (notMem_neck hε hδB hε2.le z.2 z.1.2)
    rw [← hm1]
    exact hz

end BareCurves
