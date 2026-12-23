/-
Rigid discs turned by a half turn and their signs.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.Turn
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# The sign of a turned disc

The half turn carries the linearised operator along a disc to that along the turned disc for the
reversed path and reverses the velocity of translation.  So where a system for the turned classes
is a sign times a system for the classes, a turned rigid disc has the opposite of this sign times
the sign of the disc.

## Main results

* `FarFloer.Signs.isLinearization_turnRep`: linearised operators.
* `FarFloer.Signs.isTranslationVelocity_turnRep`: velocities.
* `FarFloer.Signs.hasDiskSign_turn`: the signs of turned discs.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis SingularInstanton
open FloerAnalysis.StripTurn (turn turn_turn turn_mem_strip_iff hasFDerivAt_turn)

noncomputable section

namespace FarFloer.Signs

section Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a turned function, smooth or not. -/
theorem fderiv_comp_turn (g : ℝ × ℝ → F) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q => g (turn q)) p v = -fderiv ℝ g (turn p) v := by
  by_cases h : DifferentiableAt ℝ g (turn p)
  · have := (h.hasFDerivAt.comp p (hasFDerivAt_turn p)).fderiv
    rw [show (fun q => g (turn q)) = g ∘ turn from rfl, this]
    simp
  · have h' : ¬DifferentiableAt ℝ (fun q => g (turn q)) p := fun h' => h <| by
      have he : g = (fun q => g (turn q)) ∘ turn := funext fun q => by simp [turn_turn]
      rw [he]
      exact (turn_turn p).symm ▸ h' |>.comp (turn p) (hasFDerivAt_turn _).differentiableAt
    simp [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']

end Calculus

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- The turn of a point of the open strip lies in it. -/
theorem turn_mem_interior {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    turn p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  refine ⟨?_, mem_univ _⟩
  rw [turn_fst]
  exact ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The turned linearised operator** is that at the turned map for the reversed path. -/
theorem isLinearization_turnRep {r : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (h : r.IsLinearization J) : (turnRep r).IsLinearization (revPath J) := by
  intro ξ hξ p hp
  have hq := h (turnBack d ξ) (turnBack_mem_stripSections hξ) (turn p) (turn_mem_interior hp)
  rw [operator_turnRep r J]
  simp only [map_turnRep, frame_turnRep, turnOut_apply]
  erw [map_neg, hq]
  set g : ℝ × ℝ → Fin d → ℂ := fun p' => r.frameInChart (r.map (turn p)) p' (turnBack d ξ p')
  have hf : (fun p' => (turnRep r).frameInChart (r.map (turn p)) p' (ξ p')) =
      fun p' => g (turn p') := funext fun p' => by simp [g, frameInChart_turnRep, turn_turn]
  rw [hf, fderiv_comp_turn g, fderiv_comp_turn g,
    fderiv_comp_turn (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map (turn p)) (r.map p')),
    turnBack_apply, turn_turn]
  have hs : (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) (revPath J) (r.map (turn p)) (p.1, z)) =
      fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J (r.map (turn p)) ((turn p).1, z) := by
    funext z
    rw [turn_fst]
    rfl
  rw [hs, show (turn p).1 = 1 - p.1 from turn_fst p, map_neg]
  simp only [revPath, Duality.reversePath]
  rw [neg_add]
  exact congrArg₂ (· + ·) ((neg_add _ _).trans (congrArg (_ + ·)
    (map_neg (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from J (1 - p.1) (r.map (turn p))) _).symm)) rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The velocity of translation is reversed**: its turn, with the opposite sign, is the velocity
of the turned map. -/
theorem isTranslationVelocity_turnRep {r : StripRep d X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {v : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripSections d)
    (h : r.IsTranslationVelocity J v) :
    (turnRep r).IsTranslationVelocity (revPath J) (turnOut d v) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [map_turnRep, frame_turnRep, turnOut_apply]
    erw [map_neg, h.1 _ (turn_mem_interior hp)]
    exact (fderiv_comp_turn
      (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map (turn p)) (r.map p')) p (0, 1)).symm
  · have hs : turnOut d v ∈ stripSections d :=
      (Orientation.sectionSubmodule d).neg_mem (turnBack_mem_stripSections hv)
    rw [operator_turnRep r J,
      show turnBack d (turnOut d v) = (-1 : ℝ) • v from funext fun q => by simp [turn_turn]]
    have := (Orientation.isLinearMap_operator r J).map_smul (-1) ⟨v, hv⟩
    simp only [SetLike.val_smul, h.2, smul_zero] at this
    rw [this, map_zero]

/-- The equations of a framing with the opposite signs frame as well. -/
theorem isFraming_negate {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
    {Q0 : Set (U → ℝ)} (hQ0 : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0)
    {m n : ℕ} {ψ : Fin m → T} {Q : U → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    (h : Border.IsFraming (⟨m, n, ψ, Q, M⟩ : Border U T) D U0 T0 Q0) :
    Border.IsFraming (⟨m, n, ψ, fun u => (-1 : Matrix (Fin n) (Fin n) ℝ).mulVec (Q u),
      (-1 : Matrix (Fin n) (Fin n) ℝ) * M⟩ : Border U T) D U0 T0 Q0 := by
  obtain ⟨hψ, hQ, hadd, hsmul, hsol⟩ := h
  have e : ∀ w : Fin n → ℝ, (-1 : Matrix (Fin n) (Fin n) ℝ).mulVec w = -w := fun w => by
    rw [Matrix.neg_mulVec, Matrix.one_mulVec]
  refine ⟨hψ, fun i => ?_, fun u hu v hv => ?_, fun c u hu => ?_, fun f hf y => ?_⟩
  · have := hQ0 _ (hQ i)
    show (fun u => (-1 : Matrix (Fin n) (Fin n) ℝ).mulVec (Q u) i) ∈ Q0
    simp only [e, Pi.neg_apply]
    exact this
  · show (-1 : Matrix (Fin n) (Fin n) ℝ).mulVec (Q (u + v)) = _
    rw [show Q (u + v) = Q u + Q v from hadd u hu v hv, Matrix.mulVec_add]
    rfl
  · show (-1 : Matrix (Fin n) (Fin n) ℝ).mulVec (Q (c • u)) = _
    rw [show Q (c • u) = c • Q u from hsmul c u hu, Matrix.mulVec_smul]
    rfl
  · refine (existsUnique_congr fun x => and_congr_right fun _ => ?_).1 (hsol f hf (-y))
    show (_, Q x.1 + M.mulVec x.2) = (f, -y) ↔
      (_, (-1 : Matrix (Fin n) (Fin n) ℝ).mulVec (Q x.1) +
        ((-1 : Matrix (Fin n) (Fin n) ℝ) * M).mulVec x.2) = (f, y)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, e, Prod.mk.injEq, Prod.mk.injEq,
      neg_eq_iff_eq_neg]
    exact Iff.rfl

/-- The admitted forms with their opposites. -/
theorem neg_mem_stripForms {q : (ℝ × ℝ → Fin d → ℂ) → ℝ} (hq : q ∈ stripForms d) :
    (fun u => -q u) ∈ stripForms d := by
  obtain ⟨p, ℓ, hp, rfl⟩ := hq
  exact ⟨p, -ℓ, hp, rfl⟩

variable {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- The points of the intersection of the two subsets, in either order. -/
def swapPoint (Tα Tβ : Set X) : ↥(Tα ∩ Tβ) ≃ ↥(Tβ ∩ Tα) :=
  Equiv.setCongr (inter_comm _ _)

/-- **The sign of a turned disc.**  Where a system is, after the turn, the sign `c` times another
one over a class, a disc of sign `ε` turns into one of sign `-c ε`. -/
theorem hasDiskSign_turn {o : CoherentOrientation 𝒥 Tα Tβ} {o' : CoherentOrientation 𝒥' Tβ Tα}
    {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ' : revPath J ∈ 𝒥')
    (hm : ∀ r : StripRep d X, r.IsOver φ →
      MapsTo (r.operator J) (stripSections d) (stripTargets d))
    {c : ℤ} (hsign : ∀ (r : StripRep d X) (b : StripBorder d), r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      o'.sign (x := swapPoint Tα Tβ y) (y := swapPoint Tα Tβ x) (Duality.classEquiv φ) (revPath J)
          (turnRep r) (turnBorder b) = c * o.sign φ J r b)
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} {ε : ℤ} (h : o.HasDiskSign J φ O ε) :
    o'.HasDiskSign (x := swapPoint Tα Tβ y) (y := swapPoint Tα Tβ x) (revPath J)
      (Duality.classEquiv φ) (Duality.halfTurn '' O) (-c * ε) := by
  obtain ⟨-, hO, u, hu, r, b, hr, hmap, hlin, hm0, hn1, hb, ⟨v, hv, hvel, hpos⟩, hε⟩ := h
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain rfl : m = 0 := hm0
  obtain rfl : n = 1 := hn1
  have hmr := hm r hr.1
  have hb' := (turnChange d).isFraming (intertwines_turnRep r J hmr) hb
  have hneg := isFraming_negate (fun q hq => neg_mem_stripForms hq) hb'
  have hR : (turnRep r).IsOver (Duality.classEquiv φ) := isOver_turnRep hr.1
  refine ⟨hJ', ?_, Duality.halfTurn u, mem_image_of_mem _ hu, turnRep r, _,
    isSmoothlyOver_turnRep hr, fun p hp => ?_, isLinearization_turnRep hlin, rfl, rfl, hneg,
    ⟨turnOut d v, (Orientation.sectionSubmodule d).neg_mem (turnBack_mem_stripSections hv),
      isTranslationVelocity_turnRep hv hvel, fun i => ?_⟩, ?_⟩
  · show Duality.halfTurn '' O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (revPath J) Tβ Tα
      (y : X) x (Duality.classEquiv φ)
    exact (Duality.unparametrizedModuli_reverse 𝓘(ℝ, Fin d → ℂ)).ge (mem_image_of_mem _ hO)
  · rw [map_turnRep, hmap _ (turn_mem_strip_iff.2 hp), stripPoint_turn hp,
      Duality.diskExtension_halfTurn]
  · show 0 < (-1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec (Q (turnBack d (turnOut d v))) i
    rw [Matrix.neg_mulVec, Matrix.one_mulVec,
      show turnBack d (turnOut d v) = (-1 : ℝ) • v from funext fun q => by simp [turn_turn],
      show Q ((-1 : ℝ) • v) = (-1 : ℝ) • Q v from hb.2.2.2.1 (-1) v hv]
    have hp : 0 < Q v i := hpos i
    simpa using hp
  · have h1 := o'.sign_mul_relSign (x := swapPoint Tα Tβ y) (y := swapPoint Tα Tβ x)
      (Duality.classEquiv φ) (revPath J) (turnRep r) _ _ hJ' hR hneg hb'
    have h2 : relSign ((turnRep r).operator (revPath J)) (stripSections d) (stripTargets d)
        (stripForms d)
        (⟨0, 1, fun j => turnOut d (ψ j),
          fun u => (-1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec (Q (turnBack d u)),
          (-1 : Matrix (Fin 1) (Fin 1) ℝ) * M⟩ : StripBorder d)
        ⟨0, 1, fun j => turnOut d (ψ j), fun u => Q (turnBack d u), M⟩ = -1 := by
      exact (Orientation.relSign_changeRows (U0 := Orientation.sectionSubmodule d)
        (T0 := Orientation.targetSubmodule d) (Orientation.isLinearMap_operator _ _) hneg hb').trans
        (by simp)
    have h3 := hsign r _ hr.1 hb
    rw [hε] at h3
    exact ((congrArg Neg.neg (h3.symm.trans (h1.trans (congrArg (_ * ·) h2)))).trans
      (by ring)).symm.trans (neg_mul c ε).symm

end FarFloer.Signs

end
