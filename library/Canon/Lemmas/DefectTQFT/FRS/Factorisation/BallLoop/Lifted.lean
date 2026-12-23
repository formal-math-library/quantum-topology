/-
Loops of an arc ball with depth and framings in space.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BallLoop.Compare
import Canon.Lemmas.DefectTQFT.FRS.Sketch.DepthFraming

/-!
# Loops of an arc ball in space

Curves over the graph of the loop whose projections have the crossing-free order may leave the
plane of the centres between the coupons, and their framings may turn, as long as a framing which
lies over the projected velocity points to the front. They form a diagram with the value of the
loop.

## Main results

* `DefectTQFT.FRS.exists_liftedBallLoop`: the diagram and its value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace DefectTQFT.FRS

/-- The conditions on a loop in space beside the order of its projection: at the coupons it has
no sideways or depthwise velocity and is framed on their fronts, and a framing in the depth
points to the front. -/
structure IsLiftedBallLoop (γ ν : Fin 2 → ℝ → ℝ × ℝ × ℝ) (Q Z : Fin 2 → ℝ → ℝ)
    (x : Fin 2 → Bool → ℝ) : Prop where
  smooth : ∀ r, ContDiff ℝ ∞ (γ r) ∧ ContDiff ℝ ∞ (ν r)
  start : ∀ r, γ r 0 = (1 / 2, Q 0 (x r false), Z 0 1)
  finish : γ 0 1 = (1 / 2, Q 1 (x 0 true), Z 1 0) ∧ γ 1 1 = (1 / 2, Q 1 (x 1 true), Z 1 1)
  place_mem : ∀ r b, x r b ∈ Ioo (0 : ℝ) 1
  flat : ∀ r, (deriv (γ r) 0).1 = 0 ∧ (deriv (γ r) 1).1 = 0
  climb : 0 < (deriv (γ 1) 0).2.2 ∧ (deriv (γ 1) 1).2.2 < 0
  front : ∀ r, 0 < (ν r 0).1 ∧ 0 < (ν r 1).1
  clear : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (depthCoord (deriv (γ r) s) (ν r s)).im = 0 →
    0 < (depthCoord (deriv (γ r) s) (ν r s)).re
  strand_mem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r s ∈ openCube
  box_mem : ∀ c, ∀ q ∈ unitSquare, ((1 / 2 : ℝ), Q c q.1, Z c q.2) ∈ openCube

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {X Y : C}
  {γ ν : Fin 2 → ℝ → ℝ × ℝ × ℝ} {κ : Fin 2 → ℝ × ℝ → ℝ × ℝ × ℝ} {Q Z : Fin 2 → ℝ → ℝ}
  {x : Fin 2 → Bool → ℝ}

/-- **A loop in space is a diagram**, framed by any framings with the conditions. -/
theorem exists_diagram_ballLoop (a : 𝟙_ C ⟶ X ⊗ Y) (e : X ⟶ (Yᘁ : C))
    (hκ : ∀ c, IsUprightBox (κ c) (Q c) (Z c)) (h : IsBallLoopOrdered γ Q Z)
    (hl : IsLiftedBallLoop γ ν Q Z x) :
    ∃ D : Diagram (ballLoopRow (C := C)) ballLoopRow,
      D.shape = ⟨ballLoopGraph, ballLoopColouring a e, γ, ν, κ⟩ := by
  have hd : ∀ r, Differentiable ℝ (γ r) := fun r => (hl.smooth r).1.differentiable (by simp)
  have mono0 : StrictMonoOn (fun s => (γ 0 s).2.2) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) (hd 0).continuous.snd.snd.continuousOn
      fun s hs => by
        rw [← TangleB.Curve.deriv_snd_snd (hd 0 s)]
        exact h.rising s (interior_subset hs)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have mZ := fun c => (hκ c).strictMonoOn.2
  have mQ := fun c => (hκ c).strictMonoOn.1
  have hxlt : x 0 false < x 1 false := by
    have hlt := h.right 0 m0 0 m0 (h.bottom.1.trans h.bottom.2.symm)
    rw [hl.start, hl.start] at hlt
    refine lt_of_not_ge fun hle => not_le.2 hlt ((mQ 0).monotoneOn ?_ ?_ hle)
    exacts [Ioo_subset_Icc_self (hl.place_mem 1 false), Ioo_subset_Icc_self (hl.place_mem 0 false)]
  refine ⟨{
    graph := ballLoopGraph
    colouring := ballLoopColouring a e
    strand := γ
    framing := ν
    plaque := κ
    boundary_covered := fun top p hp => False.elim (by cases top <;> exact hp)
    plaque_upward := fun c q hq => ?_
    strand_contDiff := fun r => (hl.smooth r).1
    framing_contDiff := fun r => (hl.smooth r).2
    plaque_contDiff := fun c => ?_
    framing_independent := fun r s hs =>
      linearIndependent_of_depthCoord_ne_zero fun h0 =>
        (hl.clear r s hs (by rw [h0]; rfl)).ne' (by rw [h0]; rfl)
    plaque_immersion := fun c q hq => ?_
    annular_periodic := fun r hr => Bool.noConfusion hr
    strand_injective := fun r r' s s' hs hs' e' => ?_
    plaque_injective := fun c c' q q' hq hq' e' => ?_
    strand_plaque := fun r c s q hs hq e' => ?_
    legs_attached := fun c top => ?_
    strand_mem_openCube := fun r s hs _ => hl.strand_mem r s hs
    plaque_mem_openCube := fun c q hq => (hκ c).eq q ▸ hl.box_mem c q hq
    free_end := fun b hb => (not_isFree_ballLoop b hb).elim }, rfl⟩
  · rw [(hκ c).fderiv_apply]
    simpa using (hκ c).climbing q.2 hq.2
  · rw [show κ c = fun q => ((1 / 2 : ℝ), Q c q.1, Z c q.2) from funext (hκ c).eq]
    exact contDiff_const.prodMk
      (((hκ c).smooth.1.comp contDiff_fst).prodMk ((hκ c).smooth.2.comp contDiff_snd))
  · refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    rw [(hκ c).fderiv_apply, Prod.ext_iff, Prod.ext_iff] at hw
    exact Prod.ext ((mul_eq_zero.1 hw.2.1).resolve_right ((hκ c).rising q.1 hq.1).ne')
      ((mul_eq_zero.1 hw.2.2).resolve_right ((hκ c).climbing q.2 hq.2).ne')
  · change Fin 2 at r r'
    have hz : (γ r s).2.2 = (γ r' s').2.2 := by rw [e']
    fin_cases r <;> fin_cases r' <;> simp only [Fin.mk_zero, Fin.mk_one] at e' hz ⊢
    · exact ⟨rfl, Or.inl (mono0.injOn hs hs' hz)⟩
    · exact absurd (congrArg (fun p => p.2.1) e') (h.right s hs s' hs' hz).ne
    · exact absurd (congrArg (fun p => p.2.1) e'.symm) (h.right s' hs' s hs hz.symm).ne
    · refine ⟨rfl, Or.inl ?_⟩
      rcases lt_trichotomy s s' with hss | hss | hss
      · exact absurd (congrArg (fun p => p.2.1) e'.symm) (h.order s hs s' hs' hss hz).ne
      · exact hss
      · exact absurd (congrArg (fun p => p.2.1) e') (h.order s' hs' s hs hss hz.symm).ne
  · change Fin 2 at c c'
    have hmid : Z 0 1 < Z 1 0 := h.bottom.1 ▸ h.top.1 ▸ mono0 m0 m1 zero_lt_one
    rw [(hκ c).eq, (hκ c').eq, Prod.ext_iff, Prod.ext_iff] at e'
    obtain ⟨-, eQ, eZ⟩ := e'
    have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, Z 0 t < Z 1 t' := fun t ht t' ht' =>
      ((mZ 0).monotoneOn ht m1 ht.2).trans_lt (hmid.trans_le ((mZ 1).monotoneOn m0 ht' ht'.1))
    have hc : c = c' := by
      fin_cases c <;> fin_cases c' <;> simp only [Fin.mk_zero, Fin.mk_one] at eZ ⊢
      exacts [absurd eZ (key q.2 hq.2 q'.2 hq'.2).ne,
        absurd eZ (key q'.2 hq'.2 q.2 hq.2).ne']
    subst hc
    exact ⟨rfl, Prod.ext ((mQ c).injOn hq.1 hq'.1 eQ) ((mZ c).injOn hq.2 hq'.2 eZ)⟩
  · change Fin 2 at r c
    rw [(hκ c).eq, Prod.ext_iff, Prod.ext_iff] at e'
    obtain ⟨-, eQ, eZ⟩ := e'
    fin_cases r <;> fin_cases c <;> simp only [Fin.mk_zero, Fin.mk_one] at eQ eZ ⊢
    · have hle := (mZ 0).monotoneOn hq.2 m1 hq.2.2
      have hs0 : s = 0 := le_antisymm (not_lt.1 fun hpos => by
        have : (γ 0 0).2.2 < (γ 0 s).2.2 := mono0 m0 hs hpos
        rw [h.bottom.1] at this
        linarith) hs.1
      refine ⟨false, true, (by decide : ((0 : Fin 2), false) ∈ ballLoopLegs 0 true), hs0,
        (mZ 0).injOn hq.2 m1 ?_⟩
      rw [← eZ, hs0, h.bottom.1]
      rfl
    · have hle := (mZ 1).monotoneOn m0 hq.2 hq.2.1
      have hs1 : s = 1 := le_antisymm hs.2 (not_lt.1 fun hlt => by
        have : (γ 0 s).2.2 < (γ 0 1).2.2 := mono0 hs m1 hlt
        rw [h.top.1] at this
        linarith)
      refine ⟨true, false, (by decide : ((0 : Fin 2), true) ∈ ballLoopLegs 1 false), hs1,
        (mZ 1).injOn hq.2 m0 ?_⟩
      rw [← eZ, hs1, h.top.1]
      rfl
    · have hle := (mZ 0).monotoneOn hq.2 m1 hq.2.2
      have hs0 : s = 0 := le_antisymm (not_lt.1 fun hpos => by
        linarith [h.leaving s ⟨hpos, hs.2⟩]) hs.1
      refine ⟨false, true, (by decide : ((1 : Fin 2), false) ∈ ballLoopLegs 0 true), hs0,
        (mZ 0).injOn hq.2 m1 ?_⟩
      rw [← eZ, hs0, h.bottom.2]
      rfl
    · have hs1 : s = 1 := le_antisymm hs.2 (not_lt.1 fun hlt => by
        have := h.beside s ⟨hs.1, hlt⟩
          (eZ ▸ ⟨(mZ 1).monotoneOn m0 hq.2 hq.2.1, (mZ 1).monotoneOn hq.2 m1 hq.2.2⟩)
        linarith [(mQ 1).monotoneOn hq.1 m1 hq.1.2])
      refine ⟨true, true, (by decide : ((1 : Fin 2), true) ∈ ballLoopLegs 1 true), hs1,
        (mZ 1).injOn hq.2 m1 ?_⟩
      rw [← eZ, hs1, h.top.2]
      rfl
  · change Fin 2 at c
    have leg : ∀ (r c : Fin 2) (b top : Bool),
        γ r (level b) = (1 / 2, Q c (x r b), Z c (level top)) →
        0 < outward top * (-outward b * (deriv (γ r) (level b)).2.2) →
        IsLegAt (γ r) (ν r) (κ c) b top (x r b) := by
      intro r c b top hpt hout
      have hq : x r b ∈ Icc (0 : ℝ) 1 ∧ level top ∈ Icc (0 : ℝ) 1 :=
        ⟨Ioo_subset_Icc_self (hl.place_mem r b), by cases top <;> simp [level]⟩
      have hQ := (hκ c).rising _ hq.1
      have hZ := (hκ c).climbing _ hq.2
      have hflat : (deriv (γ r) (level b)).1 = 0 := by
        cases b
        exacts [(hl.flat r).1, (hl.flat r).2]
      have hν : 0 < (ν r (level b)).1 := by
        cases b
        exacts [(hl.front r).1, (hl.front r).2]
      refine ⟨hpt.trans ((hκ c).eq (x r b, level top)).symm,
        ⟨-outward b * (deriv (γ r) (level b)).2.1 / deriv (Q c) (x r b),
          outward top * (-outward b * (deriv (γ r) (level b)).2.2) / deriv (Z c) (level top),
          div_pos hout hZ, ?_⟩, ?_⟩
      · rw [(hκ c).fderiv_apply, (hκ c).fderiv_apply]
        have hsq : outward top * outward top = 1 := by cases top <;> simp [outward]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
            mul_zero, zero_mul, add_zero, one_mul, zero_add, hflat]
        · field_simp
        · field_simp
          linear_combination (outward b * (deriv (γ r) (level b)).2.2) * hsq
      · rw [(hκ c).fderiv_apply, (hκ c).fderiv_apply]
        simpa [det3] using mul_pos hQ (mul_pos hZ hν)
    fin_cases c <;> cases top
    · exact ⟨[], List.Pairwise.sortedLT (by simp), by simp, .nil⟩
    · exact ⟨[x 0 false, x 1 false], List.Pairwise.sortedLT (by simpa using hxlt),
        by simpa using ⟨hl.place_mem 0 false, hl.place_mem 1 false⟩,
        .cons (leg 0 0 false true (hl.start 0) (by simpa [outward, level] using h.rising 0 m0))
          (.cons (leg 1 0 false true (hl.start 1) (by simpa [outward, level] using hl.climb.1))
            .nil)⟩
    · exact ⟨[x 0 true], List.Pairwise.sortedLT (by simp), by simpa using hl.place_mem 0 true,
        .cons (leg 0 1 true false hl.finish.1 (by simpa [outward, level] using h.rising 1 m1))
          .nil⟩
    · exact ⟨[x 1 true], List.Pairwise.sortedLT (by simp), by simpa using hl.place_mem 1 true,
        .cons (leg 1 1 true true hl.finish.2 (by simpa [outward, level] using hl.climb.2)) .nil⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (a : 𝟙_ C ⟶ X ⊗ Y) (e : X ⟶ (Yᘁ : C))
  (k : Type w) [Field k] [Linear k C]

include hθ in
/-- **A loop in space has the value of the loop.** -/
theorem exists_liftedBallLoop (hC : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hκ : ∀ c, IsUprightBox (κ c) (Q c) (Z c)) (h : IsBallLoopOrdered γ Q Z)
    (hl : IsLiftedBallLoop γ ν Q Z x) :
    ∃ D : Diagram (ballLoopRow (C := C)) ballLoopRow,
      D.shape = ⟨ballLoopGraph, ballLoopColouring a e, γ, ν, κ⟩ ∧
      D.presentedVal hθ (RibbonDiagramB.isCentred_boundary _)
          (RibbonDiagramB.isCentred_boundary _) =
        TensorCat.endScalar k (a ≫ e ▷ Y ≫ ε_ Y (Yᘁ : C)) • 𝟙 (ballLoopRow (C := C)).evalObj := by
  have hd : ∀ r, Differentiable ℝ (γ r) := fun r => (hl.smooth r).1.differentiable (by simp)
  have hp : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      0 < (deriv (γ r) s).2.1 ^ 2 + (deriv (γ r) s).2.2 ^ 2 := by
    refine Fin.forall_fin_two.2 ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have := h.rising s hs
      positivity
    · rcases eq_or_ne (deriv (γ 1) s).2.2 0 with h0 | h0
      · have := h.turn s hs h0
        nlinarith
      · positivity
  have hl' : IsLiftedBallLoop γ (fun _ _ => (1, 0, 0)) Q Z x :=
    { hl with
      smooth := fun r => ⟨(hl.smooth r).1, contDiff_const⟩
      front := fun _ => ⟨one_pos, one_pos⟩
      clear := fun r s hs _ => by simpa [re_depthCoord] using hp r s hs }
  obtain ⟨D, hD⟩ := exists_diagram_ballLoop a e hκ h hl
  obtain ⟨D', hD'⟩ := exists_diagram_ballLoop a e hκ h hl'
  refine ⟨D.ofShape _ hD, rfl, ?_⟩
  rw [← presentedVal_of_isBallLoopOrdered hθ a e k hC D' hD' hκ h]
  refine presentedVal_eq_of_depthFramed hθ _ _ (D := D.ofShape _ hD) (D' := D') hD'
    (fun _ => rfl) (fun c q _ v => ?_) fun r => ⟨0, fun s hs him => ?_⟩
  · show (fderiv ℝ (κ c) q v).1 = 0
    rw [(hκ c).fderiv_apply]
  · exact hl.clear r s hs (him.trans (zero_mul _))

end DefectTQFT.FRS

end
