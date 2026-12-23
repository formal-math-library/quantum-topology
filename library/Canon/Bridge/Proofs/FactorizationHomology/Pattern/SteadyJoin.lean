/-
The steady pairs of discs of joints and of the motion at the marked interval.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Steady
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternSlide

/-!
# Steady pairs from joints

For a joint whose disc has its axis running right and whose map moves nothing to the right, the two
halves of the disc and the disc with its image are steady pairs.  So is every stage of the motion of
the two halves at a marked interval all of whose pushes move nothing to the right, in particular at
the marked interval of a gluing pattern.

## Main definitions

* `FactorizationHomology.Bridge.IsTidy`: such joints.

## Main results

* `FactorizationHomology.Bridge.isSteady_precomp_pair`, `isSteady_joinMap_disc`.
* `FactorizationHomology.Bridge.isSteady_motion`, `isSteady_markedInterval_motion`.
-/

open Set Canon Canon.GluingPattern Topology Complex
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

variable {n : ℕ} (Q : Canon.GluingPattern n)

/-- A joint whose disc has its axis running right and whose map moves nothing to the right. -/
def IsTidy (J : Joint Q.orientation) : Prop :=
  IsAxisRightward Q (fun z => J.disc.1 (0, z)) ∧ IsLeftward Q J.map

variable {Q}

/-- The two halves of a disc with its axis running right form a steady pair. -/
theorem isSteady_precomp_pair {d : DiscEmbeddings Q.orientation 1}
    (hd : IsAxisRightward Q fun z => d.1 (0, z)) :
    IsSteady Q ((DiscConfiguration.pair 0).precomp d) := by
  have key : ∀ (i : Fin 2) (z : PlaneDisc), ∃ a : PlaneDisc,
      (a : ℂ) = (DiscConfiguration.pair 0).centre i + (1 / 2 : ℂ) * (z : ℂ) ∧
        ((DiscConfiguration.pair 0).precomp d).1 (i, z) = d.1 (0, a) := fun i z => by
    refine ⟨((DiscConfiguration.pair 0).toFun (i, z)).2, ?_, ?_⟩
    · revert i
      exact Fin.cases rfl (Fin.cases rfl fun i => i.elim0)
    · exact congrArg d.1 (Prod.ext (Fin.eq_zero _) rfl)
  have hc : ∀ i : Fin 2, ((DiscConfiguration.pair 0).centre i).im = 0 :=
    Fin.cases (by simp [DiscConfiguration.pair])
      (Fin.cases (by simp [DiscConfiguration.pair]) fun i => i.elim0)
  refine ⟨fun i z h₁ h₂ => ?_, ?_⟩
  · obtain ⟨a, ha, ea⟩ := key i planeDiscCentre
    obtain ⟨b, hb, eb⟩ := key i z
    obtain ⟨-, h, hle⟩ := hd a b (by simp [ha, hc i, planeDiscCentre]) (by simp [hb, hc i, h₁])
      (by simp [ha, hb, planeDiscCentre]; linarith)
    refine ⟨by rw [eb]; exact h, ?_⟩
    change (Q.position (((DiscConfiguration.pair 0).precomp d).1 (i, planeDiscCentre))).re ≤ _
    rw [ea, eb]
    exact hle
  · obtain ⟨a, ha, ea⟩ := key 0 planeDiscCentre
    obtain ⟨b, hb, eb⟩ := key 1 planeDiscCentre
    change (Q.position (((DiscConfiguration.pair 0).precomp d).1 (0, planeDiscCentre))).re ≤
      (Q.position (((DiscConfiguration.pair 0).precomp d).1 (1, planeDiscCentre))).re
    rw [ea, eb]
    exact (hd a b (by simp [ha, hc, planeDiscCentre]) (by simp [hb, hc, planeDiscCentre])
      (by simp [ha, hb, DiscConfiguration.pair, planeDiscCentre]
          norm_num)).2.2

/-- Pairs made of a moved point and a point of one axis running right are steady. -/
theorem isSteady_of_axis {e : DiscEmbeddings Q.orientation 2} {f : PlaneDisc → Q.Surface}
    {φ : Q.Surface → Q.Surface} (hf : IsAxisRightward Q f) (hφ : IsLeftward Q φ)
    (u v : PlaneDisc → PlaneDisc) (hu : ∀ z : PlaneDisc, (z : ℂ).im = 0 → (u z : ℂ).im = 0)
    (hv : ∀ z : PlaneDisc, (z : ℂ).im = 0 → (v z : ℂ).im = 0)
    (hu' : ∀ z : PlaneDisc, (z : ℂ).im = 0 → 0 ≤ (z : ℂ).re →
      (u planeDiscCentre : ℂ).re ≤ (u z : ℂ).re)
    (hv' : ∀ z : PlaneDisc, (z : ℂ).im = 0 → 0 ≤ (z : ℂ).re →
      (v planeDiscCentre : ℂ).re ≤ (v z : ℂ).re)
    (huv : (u planeDiscCentre : ℂ).re ≤ (v planeDiscCentre : ℂ).re)
    (he₀ : ∀ z, e.1 (0, z) = φ (f (u z))) (he₁ : ∀ z, e.1 (1, z) = f (v z)) : IsSteady Q e := by
  have h0 : (planeDiscCentre : ℂ).im = 0 := by simp [planeDiscCentre]
  have e₀ : e.centres 0 = φ (f (u planeDiscCentre)) := he₀ _
  have e₁ : e.centres 1 = f (v planeDiscCentre) := he₁ _
  refine ⟨fun i z h₁ h₂ => ?_, ?_⟩
  · revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · obtain ⟨a, b, c⟩ := hf _ _ (hu _ h0) (hu _ h₁) (hu' z h₁ h₂)
      rw [he₀, e₀]
      exact ⟨(hφ.1 _ b).1, hφ.2 _ _ a b c⟩
    · obtain ⟨-, b, c⟩ := hf _ _ (hv _ h0) (hv _ h₁) (hv' z h₁ h₂)
      rw [he₁, e₁]
      exact ⟨b, c⟩
  · obtain ⟨a, b, c⟩ := hf _ _ (hu _ h0) (hv _ h0) huv
    rw [e₀, e₁]
    exact (hφ.1 _ a).2.trans c

/-- The disc of a tidy joint and its image form a steady pair. -/
theorem isSteady_joinMap_disc [LocallyCompactSpace Q.Surface] {J : Joint Q.orientation}
    (hJ : IsTidy Q J) :
    IsSteady Q ((DiscConfiguration.relabel (swapFirst 0)).precomp
      (Joint.joinMap 1 (J, J.disc))) := by
  refine isSteady_of_axis hJ.1 hJ.2 id id (fun _ h => h) (fun _ h => h)
    (fun _ _ h => by simpa [planeDiscCentre] using h)
    (fun _ _ h => by simpa [planeDiscCentre] using h) le_rfl (fun z => ?_) fun z => ?_
  · exact congrArg (fun w => J.map (J.disc.1 (0, w)))
      (Subtype.ext (by simp [DiscConfiguration.toFun, DiscConfiguration.relabel]))
  · exact congrArg (fun w => J.disc.1 (0, w))
      (Subtype.ext (by simp [DiscConfiguration.toFun, DiscConfiguration.relabel]))

variable {I₀ : MarkedInterval Q.orientation}

theorem isSteady_motionAt {e : DiscEmbeddings Q.orientation 0}
    (hd : IsAxisRightward Q fun z => I₀.disc.1 (0, z))
    (hp : ∀ t, IsLeftward Q fun x => I₀.pushBy (t, x)) (t : unitInterval) :
    IsSteady Q (I₀.motionAt e t) := by
  refine forall_path_trans (Q := IsSteady Q) _ _ (fun s => ?_) (fun s => ?_) t
  · let u : ℝ → PlaneDisc → PlaneDisc := fun c z =>
      if h : ‖(c : ℂ) + 1 / 2 * (z : ℂ)‖ < 1 then ⟨_, mem_ball_zero_iff.2 h⟩ else z
    have hu : ∀ c : ℝ, |c| ≤ 1 / 2 → ∀ z : PlaneDisc,
        (u c z : ℂ) = (c : ℂ) + 1 / 2 * (z : ℂ) := fun c hc z => by
      have h : ‖(c : ℂ) + 1 / 2 * (z : ℂ)‖ < 1 := by
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        norm_num
        linarith [mem_ball_zero_iff.1 z.2]
      simp only [u, dif_pos h]
    obtain ⟨L, hl⟩ : ∃ L : PlaneDisc → PlaneDisc, ∀ z : PlaneDisc,
        (L z : ℂ) = ((-1 / 2 : ℝ) : ℂ) + 1 / 2 * (z : ℂ) :=
      ⟨_, hu (-1 / 2) (by norm_num [abs_of_neg])⟩
    obtain ⟨R, hr⟩ : ∃ R : PlaneDisc → PlaneDisc, ∀ z : PlaneDisc,
        (R z : ℂ) = ((1 / 2 : ℝ) : ℂ) + 1 / 2 * (z : ℂ) :=
      ⟨_, hu (1 / 2) (by norm_num [abs_of_pos])⟩
    refine isSteady_of_axis (φ := fun x => I₀.pushBy (s, x)) hd (hp s) L R
      (fun z h => by simp [hl, h]) (fun z h => by simp [hr, h])
      (fun z _ h => by simp [hl, planeDiscCentre]; linarith)
      (fun z _ h => by simp [hr, planeDiscCentre]; linarith)
      (by simp [hl, hr, planeDiscCentre]; norm_num) (fun z => ?_) fun z => ?_
    · exact congrArg (fun w => I₀.pushBy (s, I₀.disc.1 (0, w))) (Subtype.ext
        (by rw [hl]; simp [DiscConfiguration.toFun, DiscConfiguration.pair]))
    · refine (I₀.pushBy_zero _).trans (congrArg (fun w => I₀.disc.1 (0, w)) (Subtype.ext ?_))
      rw [hr]
      simp [DiscConfiguration.toFun, DiscConfiguration.pair]
  · let g := (MarkedInterval.growHalves 0).config s
    have hs := s.2.1
    have hs' := s.2.2
    have hg : ∀ (i : Fin 2), (g.centre i).im = 0 ∧ (g.scale i).im = 0 ∧ 0 ≤ (g.scale i).re :=
      Fin.cases ⟨by simp [g, MarkedInterval.growHalves], by simp [g, MarkedInterval.growHalves],
        by simp [g, MarkedInterval.growHalves]; linarith⟩
        (Fin.cases ⟨by simp [g, MarkedInterval.growHalves], by simp [g, MarkedInterval.growHalves],
          by simp [g, MarkedInterval.growHalves]; linarith⟩ fun i => i.elim0)
    refine isSteady_of_axis (φ := fun x => I₀.pushBy (1, x)) hd (hp 1)
      (fun z => (g.toFun (0, z)).2) (fun z => (g.toFun (1, z)).2)
      (fun z h => by simp [DiscConfiguration.toFun, h, (hg 0).1, (hg 0).2.1])
      (fun z h => by simp [DiscConfiguration.toFun, h, (hg 1).1, (hg 1).2.1])
      (fun z h h' => by
        simp [DiscConfiguration.toFun, h, (hg 0).2.1, planeDiscCentre]
        exact mul_nonneg (hg 0).2.2 h')
      (fun z h h' => by
        simp [DiscConfiguration.toFun, h, (hg 1).2.1, planeDiscCentre]
        exact mul_nonneg (hg 1).2.2 h')
      (by
        simp [DiscConfiguration.toFun, g, MarkedInterval.growHalves, planeDiscCentre]
        linarith) (fun z => ?_) fun z => ?_
    · exact congrArg (fun w => I₀.pushBy (1, I₀.disc.1 (0, w)))
        (Subtype.ext (by simp [DiscConfiguration.toFun, DiscConfiguration.relabel, g]))
    · exact congrArg (fun w => I₀.disc.1 (0, w))
        (Subtype.ext (by simp [DiscConfiguration.toFun, DiscConfiguration.relabel, g]))

/-- The motion of the two halves at a marked interval passes through steady pairs when all pushes
move nothing to the right. -/
theorem isSteady_motion (hd : IsAxisRightward Q fun z => I₀.disc.1 (0, z))
    (hp : ∀ t, IsLeftward Q fun x => I₀.pushBy (t, x)) (t : unitInterval) :
    IsSteady Q (I₀.motion t) :=
  isSteady_motionAt hd hp t

variable (Q)

theorem isAxisRightward_markedInterval :
    IsAxisRightward Q fun z => Q.markedInterval.disc.1 (0, z) := fun a b _ _ h => by
  have hpos : ∀ z : PlaneDisc, 0 < (Q.position (Q.markedPush.disc.1 (0, z))).im := fun z => by
    rw [position_markedDisc]
    have := abs_le.1 (Complex.abs_im_le_norm (z : ℂ))
    have := mem_ball_zero_iff.1 z.2
    simp
    linarith
  refine ⟨hpos a, hpos b, ?_⟩
  change (Q.position (Q.markedPush.disc.1 (0, a))).re ≤ (Q.position (Q.markedPush.disc.1 (0, b))).re
  rw [position_markedDisc, position_markedDisc]
  simp
  linarith

theorem isLeftward_markedInterval (t : unitInterval) :
    IsLeftward Q fun x => Q.markedInterval.pushBy (t, x) := by
  constructor
  · exact fun x hx =>
      ⟨hx.trans_le (Q.im_position_le_push t x), (Q.re_position_push t x).le⟩
  · intro x y _ _ h
    exact (Q.re_position_push t x).trans_le (h.trans_eq (Q.re_position_push t y).symm)

/-- The motion at the marked interval of a gluing pattern passes through steady pairs. -/
theorem isSteady_markedInterval_motion (t : unitInterval) :
    IsSteady Q (Q.markedInterval.motion t) :=
  isSteady_motion (isAxisRightward_markedInterval Q) (isLeftward_markedInterval Q) t

end FactorizationHomology.Bridge

end
