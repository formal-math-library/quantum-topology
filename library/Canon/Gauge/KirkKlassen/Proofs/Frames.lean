/-
A function of the parameters which gives the Chern–Simons invariant of a representation.
-/
import Canon.Gauge.KirkKlassen.Proofs.Invariant
import Canon.Lemmas.Gauge.KirkKlassen.BlendConnection
import Canon.Lemmas.Gauge.KirkKlassen.BlendHolonomy
import Canon.Lemmas.Gauge.KirkKlassen.ClosedVariation
import Canon.Lemmas.Gauge.KirkKlassen.FamilyDerivativeTube
import Canon.Lemmas.Gauge.KirkKlassen.FlatModel
import Canon.Manifold3.OrientedSurgery

/-!
# The invariant as a function of the parameters

Let `T` be a tube of a knot in a closed oriented three-manifold `Y`.  There are finitely many
classes `c` of loops of the exterior and a function `Φ` of the parameters `x = (a, b, X)` in
`ℝ / ℤ` such that at the parameters of the representations of the exterior `Φ` is locally the
class of a smooth function with differential `-2 b da`, and, when `a` is an integer, `Φ x` is the
Chern–Simons invariant of the representation of the group of `Y`.

`Φ x` is the class of `CS(A) - 2 a b` for the connection `A` of blended frames at `x`; two choices
of the vectors of the blend give gauge equivalent connections, so the same class.

## Main result

* `Gauge.exists_frameInvariant`.
-/

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator
open Set

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

namespace Gauge

noncomputable section

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- **The invariant as a function of the parameters.** -/
theorem exists_frameInvariant (oY : Manifold.Orientation (𝓡 3) Y) {K : Knot.Link (𝓡 3) Y 1}
    (T : Knot.Tube K) (hT : T.PreservesOrientation oY) {x₀ : T.exterior}
    (h0 : torusPoint T (0, 0) = x₀) :
    ∃ (N : ℕ) (c : Fin N → FundamentalGroup T.exterior x₀)
      (Φ : FrameParam N → AddCircle (1 : ℝ)),
      (∀ σ₁ x₁, IsParamOf h0 c σ₁ x₁ → ∃ (U : Set (FrameParam N)) (F : FrameParam N → ℝ),
        IsOpen U ∧ x₁ ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
        ∀ σ x, IsParamOf h0 c σ x → x ∈ U → Φ x = F x ∧
          fderiv ℝ F x = (-2 * x.2.1) •
            ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin N → Matrix (Fin 2) (Fin 2) ℂ))) ∧
      ∀ σ x (k : ℤ), IsParamOf h0 c σ x → x.1 = k →
        ∀ (incl : C(T.exterior, Y)), (∀ z, incl z = z) →
        ∀ (σY : FundamentalGroup Y (incl x₀) →* specialUnitaryGroup (Fin 2) ℂ)
          (c' : AddCircle (1 : ℝ)),
          σY.comp (FundamentalGroup.map incl x₀) = σ → IsChernSimonsInvariant oY σY c' →
            Φ x = c' := by
  classical
  obtain ⟨C⟩ := nonempty_frameCover T x₀ h0
  obtain ⟨N, c, hc⟩ := C.exists_coversLoops
  let value : (Fin C.size → Fin 2 → ℂ) → FrameParam N → ℝ := fun t x =>
    (chernSimons oY (C.blendConnection c (C.withInner t) x)).re - 2 * x.1 * x.2.1
  let vecs : FrameParam N → Fin C.size → Fin 2 → ℂ := fun x =>
    if h : ∃ t, x ∈ C.blendDomain c (C.withInner t) then h.choose else 0
  have hvecs : ∀ {σ x}, IsParamOf h0 c σ x → x ∈ C.blendDomain c (C.withInner (vecs x)) := by
    intro σ x hx
    have h : ∃ t, x ∈ C.blendDomain c (C.withInner t) :=
      C.exists_forall_blendVector_ne_zero hc hx
    simp only [vecs, dif_pos h]
    exact h.choose_spec
  have hv : ∀ t j, C.inner j → C.withInner t j = ![1, 0] := fun t _ => C.withInner_of_inner t
  -- two choices of the vectors give the same class
  have hwin : ∀ {σ x t t'}, IsParamOf h0 c σ x → x ∈ C.blendDomain c (C.withInner t) →
      x ∈ C.blendDomain c (C.withInner t') →
      (value t x : AddCircle (1 : ℝ)) = (value t' x : AddCircle (1 : ℝ)) := by
    intro σ x t t' hx ht ht'
    obtain ⟨d, hd⟩ := GaugeEquivalent.exists_int_chernSimons
      (FrameCover.gaugeEquivalent_blendConnection hc hx (hv t) (hv t') ht ht') le_rfl oY
    simp only [value, hd, Complex.add_re, Complex.intCast_re]
    rw [add_sub_right_comm, AddCircle.coe_add]
    simp
  refine ⟨N, c, fun x => (value (vecs x) x : AddCircle (1 : ℝ)), fun σ₁ x₁ hx₁ => ?_,
    fun σ x k hx hk incl hincl σY c' hσY hc' => ?_⟩
  · set t₀ := vecs x₁
    set U := C.blendDomain c (C.withInner t₀)
    have hU : IsOpen U := C.isOpen_setOf_forall_blendVector_ne_zero c _
    have hA := C.contDiffOn_formInChart_blendConnection c (C.withInner t₀)
    have hpoly : ContDiff ℝ ∞ fun x : FrameParam N => 2 * x.1 * x.2.1 :=
      (contDiff_const.mul contDiff_fst).mul (contDiff_fst.comp contDiff_snd)
    have hCS : ContDiffOn ℝ ∞
        (fun x => (chernSimons oY (C.blendConnection c (C.withInner t₀) x)).re) U :=
      Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_chernSimons hU hA oY (by simp))
    refine ⟨U, value t₀, hU, hvecs hx₁, hCS.sub hpoly.contDiffOn,
      fun σ x hx hxU => ⟨hwin hx (hvecs hx) hxU, ?_⟩⟩
    let α : FrameParam N →L[ℝ] ℝ :=
      ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin N → Matrix (Fin 2) (Fin 2) ℂ))
    let β : FrameParam N →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (Fin N → Matrix (Fin 2) (Fin 2) ℂ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin N → Matrix (Fin 2) (Fin 2) ℂ)))
    have h1 := fderiv_chernSimons_re_of_tubeNormalForm oY T hT hU
      (fun x => C.blendConnection c (C.withInner t₀) x) hA α β
      (fun z hz s w hw => C.blendConnection_apply_of_norm_le c _ hz hw.le) hxU
      fun y hy => FrameCover.curvature_blendConnection_eq_zero hc hx (hv t₀) hxU hy
    have h2 : HasFDerivAt (fun x : FrameParam N => 2 * x.1 * x.2.1)
        ((2 * x.1) • β + x.2.1 • ((2 : ℝ) • α)) x :=
      ((α.hasFDerivAt (x := x)).const_mul 2).mul (β.hasFDerivAt (x := x))
    have hd := ((hCS.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)).hasFDerivAt
    rw [h1] at hd
    refine (hd.sub h2).fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
    simp [α, β]
    ring
  · set t₀ := vecs x
    have hd := hvecs hx
    set A := C.blendConnection c (C.withInner t₀) x
    obtain ⟨A', hA', hAA', hCS⟩ := exists_isFlat_of_tubeNormalForm oY T hT k x.2.1 A
      (fun s w hw => by
        rw [FrameCover.blendConnection_eq_tubeNormalForm hc hx (hv t₀) hd hw, hk])
      fun y hy => FrameCover.curvature_blendConnection_eq_zero hc hx (hv t₀) hd hy
    have hsub : ∀ {i y}, C.weight i y ≠ 0 → (∀ s w, T 0 (s, w) = y → 4 / 5 < ‖w‖) →
        y ∈ C.blendPart i := fun hi hy =>
      C.mem_blendPart.2 ⟨hi, fun s w he => lt_trans (by norm_num) (hy s w he)⟩
    obtain ⟨g, hg⟩ := C.exists_hasHolonomy_conj hA' σ
      (fun i y => C.blendFrame c (C.withInner t₀) i x y)
      (fun i => by
        have hp := FrameCover.isPrimitiveOn_blendFrame hc hx (hv t₀) hd i
        refine ⟨fun y hy => hp.contMDiffAt y (hsub hy.1 hy.2), fun y hy u => ?_⟩
        rw [hp.deriv_eq y (hsub hy.1 hy.2) u,
          hAA' y fun s w he => lt_trans (by norm_num) (hy.2 s w he)])
      (fun i j y hi hj hy => C.blendFrame_mul hc hx y (subset_tsupport _ hi)
        (subset_tsupport _ hj)
        (hd i y (C.mem_tsupport_inter_of_mem_blendPart (hsub hi hy))))
      incl hincl σY hσY
    refine ((existsUnique_isChernSimonsInvariant oY σY).unique ⟨A', g, hA', hg, ?_⟩ hc')
    simp only [value, hCS, hk, Complex.sub_re, Complex.ofReal_re, A, t₀]

end

end Gauge
