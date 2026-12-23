import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Lemmas.Reidemeister.Smooth.MovingCurve
import Canon.Lemmas.Tangle.Curl
import Canon.Lemmas.Tangle.FramedLinking
import Canon.Lemmas.Tangle.FramedTurn

/-!
# Framings shifted by whole turns along an isotopy that keeps the numbers of the components

The framing numbers of the arcs and the self-linking numbers of the circles do not change along
a rescaling, a numbered change of parametrisation or a smooth family. Hence, if the framings at
the two ends of such a chain are both shifted by the same numbers of turns, component by
component, the two shifted framed tangles are isotopic with free ends.

## Main results

* `FiniteTypeFoundations.IsShifted.exists`: every shift of a framing is realised.
* `FiniteTypeFoundations.IsShifted.freeEndIsotopic_of_chain`: shifted ends of a chain.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set FramedTangleB
open scoped ContDiff

variable {a c : ℕ}

/-- The framed tangle `G` is the tangle of `T` with its framing shifted by `n κ` turns on the
component `κ`. -/
structure IsShifted (T : FramedTangleB a c) (n : Fin a ⊕ Fin c → ℤ) (G : FramedTangleB a c) :
    Prop where
  /-- The tangle is the same. -/
  toTangle : G.toTangleB = T.toTangleB
  /-- The framing numbers of the arcs are shifted. -/
  framingNumber : ∀ i, G.framingNumber i = T.framingNumber i + n (Sum.inl i)
  /-- The self-linking numbers of the circles are shifted. -/
  selfLinking : ∀ j, G.selfLinking j = T.selfLinking j + n (Sum.inr j)

/-- The framing of `T` turned at constant speed, `n κ` times on the component `κ`. -/
def constantTurn (T : FramedTangleB a c) (n : Fin a ⊕ Fin c → ℤ) : FramedTangleB a c :=
  T.turn (fun i t => 2 * Real.pi * n (Sum.inl i) * t) (fun j t => 2 * Real.pi * n (Sum.inr j) * t)
    (fun _ => contDiff_const.mul contDiff_id) (fun _ => contDiff_const.mul contDiff_id)
    (fun _ => ⟨0, by simp⟩) (fun i => ⟨n (Sum.inl i), by ring⟩)
    fun j => ⟨n (Sum.inr j), fun t => by ring⟩

theorem isShifted_constantTurn (T : FramedTangleB a c) (n : Fin a ⊕ Fin c → ℤ) :
    IsShifted T n (constantTurn T n) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨rfl, fun i => ?_, fun j => ?_⟩
  · rw [constantTurn, framingNumber_turn]
    field_simp
    ring
  · rw [constantTurn, selfLinking_turn]
    field_simp
    ring

/-- Every shift of a framing is realised. -/
theorem IsShifted.exists (T : FramedTangleB a c) (n : Fin a ⊕ Fin c → ℤ) :
    ∃ G, IsShifted T n G :=
  ⟨_, isShifted_constantTurn T n⟩

/-- Turning at constant speed keeps smooth families smooth. -/
theorem isSmoothFamily_constantTurn {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F)
    (n : Fin a ⊕ Fin c → ℤ) : IsSmoothFamily fun s => constantTurn (F s) n := by
  have hθ : ∀ k : ℤ, ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * Real.pi * k * p.2 := fun _ =>
    contDiff_const.mul contDiff_snd
  refine ⟨hF.1, fun i => ?_, fun j => ?_⟩
  · exact ((Real.contDiff_cos.comp (hθ _)).smul (hF.contDiff_arcFrame i)).add
      ((Real.contDiff_sin.comp (hθ _)).smul (TangleB.Curve.contDiff_cross_comp
        (Reidemeister.Smooth.contDiff_deriv_moving (γ := fun s => (F s).arc i)
          (hF.1.contDiff_arc i)) (hF.contDiff_arcFrame i)))
  · exact ((Real.contDiff_cos.comp (hθ _)).smul (hF.contDiff_circleFrame j)).add
      ((Real.contDiff_sin.comp (hθ _)).smul (TangleB.Curve.contDiff_cross_comp
        (Reidemeister.Smooth.contDiff_deriv_moving (γ := fun s => (F s).circle j)
          (hF.1.contDiff_circle j)) (hF.contDiff_circleFrame j)))

namespace IsShifted

variable {T U G H : FramedTangleB a c} {n : Fin a ⊕ Fin c → ℤ}

/-- Two shifts of one framing by the same numbers are isotopic. -/
theorem freeEndIsotopic (hG : IsShifted T n G) (hH : IsShifted T n H) : G.FreeEndIsotopic H :=
  (fixedEndIsotopic_of_framingNumber_eq_of_selfLinking_eq
    (hG.toTangle.trans hH.toTangle.symm)
    (fun i => (hG.framingNumber i).trans (hH.framingNumber i).symm)
    fun j => (hG.selfLinking j).trans (hH.selfLinking j).symm).isotopic.freeEndIsotopic

/-- Rescaling carries a shift to a shift. -/
theorem freeEndIsotopic_of_isRescaling (hR : T.IsRescaling U) (hG : IsShifted T n G)
    (hH : IsShifted U n H) : G.FreeEndIsotopic H := by
  obtain ⟨f, g, hf, hg, hf0, hg0, rfl⟩ := hR.exists_eq_rescale
  have hG' : IsShifted (T.rescale f g hf hg hf0 hg0) n (G.rescale f g hf hg hf0 hg0) := by
    refine ⟨congrArg (fun S => S.rescale f g hf hg hf0 hg0) hG.toTangle, fun i => ?_,
      fun j => ?_⟩
    · rw [framingNumber_eq_of_rescale hf hg i (fun _ _ => rfl) (fun _ _ => rfl), hG.framingNumber,
        framingNumber_eq_of_rescale (T' := T.rescale f g hf hg hf0 hg0) hf hg i (fun _ _ => rfl)
          (fun _ _ => rfl)]
    · rw [(isRescaling_rescale G hf hg hf0 hg0).selfLinking_eq, hG.selfLinking,
        (isRescaling_rescale T hf hg hf0 hg0).selfLinking_eq]
  exact ((isRescaling_rescale G hf hg hf0 hg0).isotopic.freeEndIsotopic).trans
    (hG'.freeEndIsotopic hH)

/-- A numbered change of parametrisation carries a shift to a shift. -/
theorem freeEndIsotopic_of_isNumberedReparam (hR : IsNumberedReparam T U)
    (hG : IsShifted T n G) (hH : IsShifted U n H) : G.FreeEndIsotopic H := by
  obtain ⟨φ, ψ, h, hA, hC⟩ := hR
  have hA' : G.toTangleB.IsReparamVia U.toTangleB 1 1 φ ψ := by rwa [hG.toTangle]
  have hof : G.IsReparamOf U.width U.height U.arc U.circle
      (fun i t => G.arcFrame i (φ i t)) fun j t => G.circleFrame j (ψ j t) :=
    ⟨1, 1, φ, ψ, hA'.width_eq, hA'.height_eq,
      fun i => ⟨hA'.arc_diffeo i, hA'.arc_zero i, hA'.arc_one i,
        fun t ht => ⟨hA'.arc_eq i ht, rfl⟩⟩,
      fun j => ⟨hA'.circle_diffeo j, hA'.circle_add_one j,
        fun t => ⟨hA'.circle_eq j t, rfl⟩⟩⟩
  let G₀ : FramedTangleB a c := mkOfReparam U.width U.height U.arc U.circle
    (fun i t => G.arcFrame i (φ i t)) (fun j t => G.circleFrame j (ψ j t)) U.arc_contDiff
    (fun i => (G.arcFrame_contDiff i).comp (h.arc_diffeo i).contDiff) ⟨G, hof⟩
  have hG₀ : G.IsReparam G₀ := isReparam_mkOfReparam _ _ _ hof
  have ht : G₀.toTangleB = U.toTangleB := TangleB.ext_of rfl rfl (fun _ _ => rfl) fun _ _ => rfl
  have hS : IsShifted U n G₀ := by
    refine ⟨ht, fun i => ?_, fun j => ?_⟩
    · have e := framingNumber_eq_of_isReparamVia (T := G) (T' := G₀) (ht ▸ hA')
        (fun i t _ => rfl) i
      have e' := framingNumber_eq_of_isReparamVia h hA i
      rw [Equiv.Perm.one_apply] at e e'
      rw [e, e', hG.framingNumber]
    · have e := selfLinking_eq_of_isReparamVia (T := G) (T' := G₀) (ht ▸ hA')
        (fun j t => rfl) j
      have e' := selfLinking_eq_of_isReparamVia h hC j
      rw [Equiv.Perm.one_apply] at e e'
      rw [e, e', hG.selfLinking]
  exact hG₀.fixedEndIsotopic.isotopic.freeEndIsotopic.trans (hS.freeEndIsotopic hH)

/-- A smooth family carries a shift to a shift. -/
theorem freeEndIsotopic_of_family {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F)
    (hG : IsShifted (F 0) n G) (hH : IsShifted (F 1) n H) : G.FreeEndIsotopic H := by
  refine (hG.freeEndIsotopic (isShifted_constantTurn _ n)).trans
    (FreeEndIsotopic.trans ?_ ((isShifted_constantTurn _ n).freeEndIsotopic hH))
  exact ⟨_, IsRescaling.refl _, fun s => constantTurn (F s) n, isSmoothFamily_constantTurn hF n,
    IsReparam.refl _, IsReparam.refl _⟩

/-- **Shifts along a chain.** Shifts by the same numbers at the two ends of a rescaling, followed
by a smooth family between numbered changes of parametrisation, are isotopic with free ends. -/
theorem freeEndIsotopic_of_chain {T₁ L : FramedTangleB a c} {F : ℝ → FramedTangleB a c}
    (hR : T.IsRescaling T₁) (hF : IsSmoothFamily F) (h0 : IsNumberedReparam T₁ (F 0))
    (h1 : IsNumberedReparam (F 1) L) (hG : IsShifted T n G) (hH : IsShifted L n H) :
    G.FreeEndIsotopic H := by
  obtain ⟨G₁, hG₁⟩ := IsShifted.exists T₁ n
  obtain ⟨G₂, hG₂⟩ := IsShifted.exists (F 0) n
  obtain ⟨G₃, hG₃⟩ := IsShifted.exists (F 1) n
  exact (((freeEndIsotopic_of_isRescaling hR hG hG₁).trans
    (freeEndIsotopic_of_isNumberedReparam h0 hG₁ hG₂)).trans
      (freeEndIsotopic_of_family hF hG₂ hG₃)).trans
        (freeEndIsotopic_of_isNumberedReparam h1 hG₃ hH)

end IsShifted

end FiniteTypeFoundations
