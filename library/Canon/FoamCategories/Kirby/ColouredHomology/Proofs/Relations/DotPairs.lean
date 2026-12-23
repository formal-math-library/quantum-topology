/-
Two dots on straight pictures.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Dots
import Canon.Lasagna.SphereProduct.Proofs.DotSlide.Pairs
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two

/-!
# Two dots on parallels

The composite of two dotted straight pictures is the straight picture of depth `2` dotted twice.
So dots on parallels commute, and two dots on one parallel give zero in `KhR₂`.

## Main results

* `FoamCat.KirbyColour.parallelDot_comp_comm`: dots on parallels commute.
* `FoamCat.KirbyColour.parallelDot_comp_self`: two dots on one parallel give zero.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace FoamCat.KirbyColour

attribute [local instance] Lasagna.optionOrder

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
  {m : Fin n → ℕ} {R : Type} [CommRing R] {N : ℕ}

/-- Two dotted straight pictures compose to the straight picture of depth `2` dotted twice. -/
theorem exists_pair_of_parallelDot (A : Lasagna.Theory.{0} R N) (a b : Parallel m) :
    ∃ (D : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m))
      (M : Lasagna.Diagram (fun c : Option Unit => c.elim Lasagna.roundUnknot fun _ =>
        framedCable T m) (framedCable T m))
      (Q : Lasagna.Diagram (fun c : Option (Option Unit) => c.elim Lasagna.roundUnknot
        fun c : Option Unit => c.elim Lasagna.roundUnknot fun _ => framedCable T m)
          (framedCable T m)),
      (∀ q, (D.ball ()).toFun q = levelRadius (1 + 1) 0 • q) ∧
      D.surface.HasShape T.toSphere
        (planarShape (1 + 1) Sigma.fst (straightCurve (m := m) (1 + 1))) ∧
      D.IsDottedOn M ∧ M.IsDottedOn Q ∧
      (M.ball none).toFun 0 ∈ curveSheet T (1 + 1) b.1 (straightCurve (1 + 1) b) ∧
      (Q.ball none).toFun 0 ∈ curveSheet T (1 + 1) a.1 (straightCurve (1 + 1) a) ∧
      ∀ {p q : ℤ × ℤ}, Even p.1 → ∀ (x : A.space Lasagna.roundUnknot p)
        (y : A.space Lasagna.roundUnknot q) (d : ℤ × ℤ) (v : A.space (framedCable T m) d),
        parallelDot T A a x (parallelDot T A b y
            (DirectSum.of (fun c => A.space (framedCable T m) c) d v)) =
          Lasagna.DotSlide.pairValue A (fun _ : Unit => v) Q x y := by
  obtain ⟨F, ⟨D₂, hb₂, hD₂, hDF, hc⟩, e⟩ := exists_sheetDotting A T a
  obtain ⟨F', ⟨D₁, hb₁, hD₁, hDF', hc'⟩, e'⟩ := exists_sheetDotting A T b
  have hs := isStacked_straight (m := m) (d₁ := 1) (d₂ := 1) one_pos one_pos
  have h1 := isPlanar_straight (m := m) (one_pos (α := ℝ))
  obtain ⟨hbD, hD⟩ := ((hs.isPlanar h1 h1 one_pos one_pos).exists_diagram T
    (add_pos one_pos one_pos)).choose_spec
  have hins := Lasagna.Shape.isInsertion hb₁ hb₂ hbD
    (by rw [(IsStacked.levelRadius_add 1 1 0).1, mul_comm]) hD₁ hD₂ hD (hs.planarShape_eq h1 h1)
  obtain ⟨M, hM, hMb, -⟩ := A.exists_dotMap_inner hins hDF'
  obtain ⟨Q, hQ, hQb, hmap⟩ := A.exists_twoDotMap hins hDF' hDF hM hMb
  refine ⟨_, M, Q, hbD, hD, hM, hQ, ?_, ?_, fun {p q} hp x y d v => ?_⟩
  · rw [hMb (mem_closedBall_self zero_le_one), comp_apply, hb₂]
    exact hs.smul_mem_sheet₁ hc'
  · rw [hQb]
    exact hs.mem_sheet₂ hc
  rw [e, e', ← LinearMap.comp_apply, hmap hp x y, Lasagna.Theory.twoDotMap_of]
  refine congrArg (fun w => DirectSum.of (fun c => A.space (framedCable T m) c) _
    (A.evaluate Q (fun c : Option (Option Unit) => c.elim p fun c => c.elim q fun _ => d) w))
    (funext fun c => ?_)
  rcases c with _ | _ | ⟨⟩ <;> rfl

/-- **Dots on parallels commute**, for labels of even homological degree. -/
theorem parallelDot_comp_comm (A : Lasagna.Theory.{0} R N) (a b : Parallel m) {p : ℤ × ℤ}
    (hp : Even p.1) (x : A.space Lasagna.roundUnknot p) :
    parallelDot T A a x ∘ₗ parallelDot T A b x = parallelDot T A b x ∘ₗ parallelDot T A a x := by
  by_cases hab : a = b
  · rw [hab]
  obtain ⟨D, M, Q, hb, hD, hM, hQ, hMc, hQc, hval⟩ := exists_pair_of_parallelDot T A a b
  obtain ⟨D', M', Q', hb', hD', hM', hQ', hMc', hQc', hval'⟩ :=
    exists_pair_of_parallelDot T A b a
  have h := isPlanar_straight (m := m) (d := 1 + 1) (by norm_num)
  have hM'' : D.IsDottedOn M' := hM'.congr (fun _ q _ => (hb' q).trans (hb q).symm)
    (hD.carrier_eq.trans hD'.carrier_eq.symm) (hD.frames_eq.trans hD'.frames_eq.symm)
    (hD.normal_eq.trans hD'.normal_eq.symm)
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
  rw [hval hp x x d v, hval' hp x x d v]
  exact (A.of_evaluate_eq_of_exchange hM hQ hM'' hQ' (h.isPreconnected_sheet a)
    (h.isPreconnected_sheet b) (h.sheet_subset hb hD a) (h.sheet_subset hb hD b)
    (h.disjoint_closure_sheet hab) (h.disjoint_closure_sheet (Ne.symm hab)).symm hQc hMc'
    hMc hQc' hp hp x x fun _ => v).symm

/-- **Two dots on one parallel give zero** in `KhR₂`. -/
theorem parallelDot_comp_self {K : Type} [Field K] [CharZero K] (A : Lasagna.Theory.{0} K 2)
    (hA : A.IsKhRTwo) (a : Parallel m) (x y : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) :
    parallelDot T A a x ∘ₗ parallelDot T A a y = 0 := by
  obtain ⟨D, M, Q, hb, hD, hM, hQ, hMc, hQc, hval⟩ := exists_pair_of_parallelDot T A a a
  have h := isPlanar_straight (m := m) (d := 1 + 1) (by norm_num)
  obtain ⟨O, hO, hZ⟩ := h.exists_isOpen_sheet hD a
  refine DirectSum.linearMap_ext K fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.zero_apply]
  rw [hval Even.zero x y d v]
  exact A.of_evaluate_eq_zero_of_dots hA.hasUnlinkValues hM hQ hO hZ (h.sheet_subset hb hD a)
    (fun z _ => h.isPathConnected_sheet_sdiff a z) hMc hQc x y fun _ => v

end FoamCat.KirbyColour

end
