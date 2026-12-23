/-
A dot on a flat stretch is a split followed by the merge back.
-/
import Canon.Bridge.Proofs.Lasagna.Twist.RadiusSaddleNonzero
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.SplitValue
import Canon.Lemmas.Lasagna.Twist.Proofs.Handle.DotCylinder
import Canon.Lemmas.Lasagna.Twist.Proofs.Saddle.DiagramChart
import Canon.Lemmas.Lasagna.Twist.Proofs.Saddle.SplitBall
import Canon.Lemmas.Lasagna.Twist.Proofs.Saddle.SplitSaddle

/-!
# A dot as a split and a merge

On a flat stretch of a drawn link a small oval splits off by a ribbon saddle.  Followed by the
reverse saddle this differs from the product with an interval only inside a small ball, so it is
a multiple of the map of a dot, and as it is not zero, the dot is a multiple of it.

## Main results

* `Lasagna.Theory.IsKhRTwo.exists_dotMap_eq_smul_comp`: the dot as that composite.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Metric Real
open Lasagna.LevelSheet (Slice)
open AlgebraicTopology

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

open Saddle in
/-- **A dot is a split followed by its reverse**, up to a nonzero scalar.  Besides the shells the
chart data of the split are kept: the oval added to the link, the level move, and the points of
the first shell as those of the trace. -/
theorem Theory.IsKhRTwo.exists_dotMap_eq_smul_comp {F : Type} [Field F] [CharZero F]
    {A : Theory.{0} F 2} (hA : A.IsKhRTwo) {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}
    (hx : A.IsDot x) {X : DrawnRecord} {K : SphereLink} (hK : IsVerticalMirror K X.link)
    {P : ℂ → ℝ × ℝ} {U : Set ℂ} {h : ℝ} (hU : IsOpen U)
    (hsq : Icc (-2 : ℝ) 2 ×ℂ Icc (-20 : ℝ) 20 ⊆ U) (hP : ContDiffOn ℝ ∞ P U) (hinj : InjOn P U)
    (hd : ∀ w ∈ U, Injective (fderiv ℝ P w))
    (hax : ∀ y ∈ X.link.carrier, ∀ w ∈ U, (y 0, y 1) = P w → w.im = 0 ∧ y 2 = h)
    (hlev : K.IsPlanarLevel (flatChart P h) {p | p.1 ∈ U} fun w => w.im) :
    ∃ (Y : DrawnRecord) (M L : SphereLink) (S : Knot.LinkCobordism X.link Y.link)
      (E : Diagram (fun _ : Unit => K) K) (D₁ : Diagram (fun _ : Unit => K) L)
      (D₂ : Diagram (fun _ : Unit => L) K) (C : Diagram (fun _ : Unit => K) K)
      (F₀ : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K) (c : F),
      IsVerticalMirror L Y.link ∧ L.tangents = K.tangents ∪ M.tangents ∧
      (∀ v, v ∈ M.tangents ↔ ∃ t, ∃ a : ℝ, 0 < a ∧
        v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) (flatChart P h)
          (⟨(splitOval t, (0 : ℝ)), (a • deriv splitOval t, (0 : ℝ))⟩ :
            TangentBundle 𝓘(ℝ, Slice) Slice)) ∧
      SphereLink.IsLevelMove (flatChart P h) {p | p.1 ∈ U} splitFn K L ∧
      E.surface.carrier = traceCarrier K (flatChart P h) {p | p.1 ∈ U} (1 / 4)
        (fun s => splitFn (splitTime s.2, s.1)) ∧
      (fun y : E4 => (1 / 2 : ℝ) • y) '' D₁.surface.carrier =
        {y | y ∈ E.surface.carrier ∧ ‖y‖ ≤ 1 / 2} ∧
      S.HasRibbonHeight ∧ S.MeetsBottom ∧ eulerCharacteristic S.surface = -1 ∧
      D₁.IsShellOf S ∧ D₂.IsShellOf S.reverse ∧
      (∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = (1 / 4 : ℝ) • p) ∧
      C.surface.carrier = K.cone (1 / 4) ∧ C.surface.normal = K.coneFraming (1 / 4) ∧
      C.IsDottedOn F₀ ∧
      (∃ t : ℝ, 0 < t ∧ (F₀.ball none).toFun 0 = t • (flatChart P h (0, 0) : E4)) ∧
      c ≠ 0 ∧ A.dotMap F₀ x = c • (A.totalMap D₂ ∘ₗ A.totalMap D₁) := by
  set V : Set Slice := {p | p.1 ∈ U}
  have hV : IsOpen V := hU.preimage continuous_fst
  have hsq2 : ∀ w : ℂ, |w.re| ≤ 2 → |w.im| ≤ 20 → ∀ z : ℝ, ((w, z) : Slice) ∈ V :=
    fun w h1 h2 _ => hsq ⟨abs_le.1 h1, abs_le.1 h2⟩
  have hsq1 : ∀ w : ℂ, |w.re| ≤ 1 → |w.im| ≤ 9 → ((w, 0) : Slice) ∈ V :=
    fun w h1 h2 => hsq2 w (by linarith) (by linarith) 0
  -- the oval
  have hgU : range splitOval ⊆ U \ {w | w.im = 0} := by
    rintro _ ⟨t, rfl⟩
    refine ⟨hsq1 _ splitOval_mem.1 splitOval_mem.2, ?_⟩
    show (splitOval t).im ≠ 0
    rw [im_splitOval]
    exact (ovalHeight_pos t).ne'
  obtain ⟨Y, M, L, hL, ht, hf, hMt, hMf⟩ := exists_union_curve hK hU hP hinj hd hax
    contDiff_splitOval periodic_splitOval deriv_splitOval_ne_zero
    (fun s t => splitOval_eq_splitOval) hgU
  have hMt' : ∀ v, v ∈ M.tangents ↔ ∃ t, ∃ a : ℝ, 0 < a ∧
      v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) (flatChart P h)
        (⟨(splitOval t, (0 : ℝ)), (a • deriv splitOval t, (0 : ℝ))⟩ :
          TangentBundle 𝓘(ℝ, Slice) Slice) := by
    have hγ : ∀ t, deriv (fun t => ((splitOval t, (0 : ℝ)) : Slice)) t =
        (deriv splitOval t, (0 : ℝ)) := fun t =>
      (((contDiff_splitOval.differentiable (by simp)) t).hasDerivAt.prodMk
        (hasDerivAt_const t (0 : ℝ))).deriv
    simpa only [hγ, Prod.smul_mk, smul_zero] using hMt
  have hmove := isLevelMove_split hV (contMDiffOn_flatChart hP) (injOn_flatChart hinj)
    (mfderiv_flatChart_injective hU hP hd) hlev hsq1 hMt' hMf ht hf
  -- the shells
  obtain ⟨E, D₁, D₂, S, hEb, hEc, hEf, hEn, hcomp, hc₁, -, hS₁, hS₂⟩ :=
    exists_split_shells A hmove hK hL fun p _ => Knot.stereoInv_apply_three_ne_one _
  obtain ⟨D, y₀, hD, hy₀⟩ := exists_split_radiusSaddle hmove hsq1 hEc hc₁ hS₁
  have hrib := Diagram.IsShellOf.hasRibbonHeight hD hy₀
  have hbot := Diagram.IsShellOf.meetsBottom hD hy₀
  have hχ := Diagram.IsShellOf.eulerCharacteristic_eq_neg_one hD hy₀
  -- the ball
  obtain ⟨C, hCb, hCc, hCn, hCf⟩ := exists_coneDiagram K (show (0 : ℝ) < 1 / 4 by norm_num)
    (by norm_num)
  obtain ⟨F₀, D', hF, hcentre, hins, -⟩ := exists_splitBall hV (contMDiffOn_flatChart hP)
    (injOn_flatChart hinj) (mfderiv_flatChart_injective hU hP hd) hsq2 hlev C E hCb
    (fun p _ => hEb p) hCc hCn hCf hEc hEf hEn
  -- the values
  obtain ⟨c, hc⟩ := hA.exists_totalMap_eq_smul_dotMap (show (0 : ℝ) < 1 / 4 by norm_num)
    (by norm_num) hCc hF hins hcomp
    (hS₁.eulerCharacteristic_eq.trans hχ) ((hS₂.eulerCharacteristic_eq).trans (by
      rw [← hχ, Knot.LinkCobordism.reverse_surface]
      exact (eulerCharacteristic_eq_of_homeomorph (Knot.timeFlip.image S.surface)).symm)) hx
  rw [hcomp] at hc
  obtain ⟨p, v, hv⟩ := hA.exists_evaluate_evaluate_ne_zero_of_ribbon hrib hbot hχ hK hL hS₁ hS₂
  have hc0 : c ≠ 0 := fun h0 => hv (DirectSum.of_injective (β := fun q => A.space K q) _ (by
    have e := LinearMap.congr_fun hc (DirectSum.of (fun q => A.space K q) p v)
    rw [h0, zero_smul, LinearMap.comp_apply, Theory.totalMap_of, Theory.totalMap_of] at e
    rw [map_zero]
    exact e))
  exact ⟨Y, M, L, S, E, D₁, D₂, C, F₀, c⁻¹, hL, ht, hMt', hmove, hEc, hc₁, hrib, hbot, hχ,
    hS₁, hS₂, hCb, hCc, hCn, hF, hcentre, inv_ne_zero hc0,
    by rw [hc, inv_smul_smul₀ hc0]⟩

end Lasagna

end
