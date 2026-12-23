/-
Nested and turned glued borders and potentials.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAssoc
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeLinear
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GlueField
import Canon.Lemmas.FloerAnalysis.Orientation.TransportAppend
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# Nested gluing

Two nestings of three glued pieces with equal gaps differ by a translation and by bracketing,
which changes no sign.  Turns compose and commute with gluing.

## Main results

* `FloerAnalysis.Orientation.glueField_nested`, `FloerAnalysis.Orientation.gluedBorder_nested`:
  the two nestings.
* `FloerAnalysis.Orientation.turnPotential_glueField`, `FloerAnalysis.Orientation.gluedBorder_turn`:
  turns and gluing commute.
-/

open scoped ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {a b c e : Fin d → ℝ} {R : ℝ}

/-- A glued border is carried along piece by piece. -/
theorem transport_gluedBorder (x y : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ)
    (f g : StripBorder d) (T : ℝ) :
    (gluedBorder f g T).transport x y =
      (f.transport (x ∘ stripShift (-T)) (stripShift T ∘ y)).append
        (g.transport (x ∘ stripShift T) (stripShift (-T) ∘ y)) := by
  rw [gluedBorder, transport_append, transport_transport, transport_transport]

/-- Shifts of time compose. -/
theorem stripShift_comp (p q : ℝ) :
    stripShift p ∘ stripShift q = (stripShift (p + q) : (ℝ × ℝ → Fin d → ℂ) → _) :=
  funext fun f => stripShift_stripShift p q f

/-- **The two nestings of borders.**  With equal gaps they are one translation and one bracketing
apart. -/
theorem gluedBorder_nested (f g h : StripBorder d) {T U : ℝ} (hU : 2 * U = 3 * T) :
    ∃ A B C : StripBorder d,
      (gluedBorder (gluedBorder f g T) h U).transport (stripShift T) (stripShift (-T)) =
        (A.append B).append C ∧
      gluedBorder f (gluedBorder g h T) U = A.append (B.append C) := by
  refine ⟨f.transport (stripShift (-U)) (stripShift U),
    g.transport (stripShift (U - T)) (stripShift (-(U - T))),
    h.transport (stripShift (U + T)) (stripShift (-(U + T))), ?_, ?_⟩
  · rw [transport_gluedBorder, transport_gluedBorder]
    simp only [stripShift_comp]
    rw [show T + -U + -T = -U by ring, show T + (U + -T) = U by ring,
      show T + -U + T = U - T by linarith, show -T + (U + -T) = -(U - T) by linarith,
      show T + U = U + T by ring, show -U + -T = -(U + T) by ring]
  · rw [show gluedBorder f (gluedBorder g h T) U =
      (f.transport (stripShift (-U)) (stripShift U)).append
        ((gluedBorder g h T).transport (stripShift U) (stripShift (-U))) from rfl,
      transport_gluedBorder]
    simp only [stripShift_comp]
    rw [show U + -T = U - T by ring, show T + -U = -(U - T) by ring,
      show -T + -U = -(U + T) by ring]

/-- **The two nestings of potentials.**  With equal gaps they are one translation apart. -/
theorem glueField_nested {S₁ S₂ S₃ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h₁ : IsStatic a b R S₁) (h₂ : IsStatic b c R S₂) (h₃ : IsStatic c e R S₃) {T U : ℝ}
    (hU : 2 * U = 3 * T) (hT : 2 * |R| < T) (p : ℝ × ℝ) :
    glueField S₁ (glueField S₂ S₃ T) U p = glueField (glueField S₁ S₂ T) S₃ U (p.1, p.2 - T) := by
  obtain ⟨s, t⟩ := p
  have hR := le_abs_self R
  have hR' := neg_abs_le R
  simp only [glueField]
  split_ifs <;>
    first
      | (refine congrArg _ (Prod.ext rfl ?_); linarith)
      | (exfalso; linarith)
      | rw [(h₁ s _).2 (by linarith), (h₂ s _).1 (by linarith)]
      | rw [(h₂ s _).2 (by linarith), (h₃ s _).1 (by linarith)]

/-- Turns keep static potentials static. -/
theorem IsStatic.turn {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsStatic a b R S) (k : ℤ) :
    IsStatic (shiftEnd k a) (shiftEnd k b) R (turnPotential k S) := fun s t =>
  ⟨fun ht => by rw [turnPotential, (hS s t).1 ht, diagI_shiftEnd],
    fun ht => by rw [turnPotential, (hS s t).2 ht, diagI_shiftEnd]⟩

/-- Turns commute with gluing. -/
theorem turnPotential_glueField (k : ℤ) (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ) :
    turnPotential k (glueField S S' T) =
      glueField (turnPotential k S) (turnPotential k S') T := by
  funext p
  simp only [glueField, turnPotential]
  split_ifs <;> rfl

/-- Turns commute with shifts of time. -/
theorem turnSection_stripShift (k : ℤ) (T : ℝ) (f : ℝ × ℝ → Fin d → ℂ) :
    turnSection k (stripShift T f) = stripShift T (turnSection k f) := rfl

/-- A turned glued border is glued from turned borders. -/
theorem gluedBorder_turn (k l : ℤ) (f g : StripBorder d) (T : ℝ) :
    (gluedBorder f g T).transport (turnSection k) (turnSection l) =
      gluedBorder (f.transport (turnSection k) (turnSection l))
        (g.transport (turnSection k) (turnSection l)) T := by
  rw [transport_gluedBorder, gluedBorder, transport_transport, transport_transport]
  rfl

/-- Turns of sections compose. -/
theorem turnSection_add (k l : ℤ) (f : ℝ × ℝ → Fin d → ℂ) :
    turnSection k (turnSection l f) = turnSection (k + l) f := by
  funext q
  show TR.endRotation _ q.1 (TR.endRotation _ q.1 (f q)) = TR.endRotation _ q.1 (f q)
  rw [endRotation_comp]
  congr 2
  funext i
  simp only [shiftEnd, Pi.add_apply, Pi.zero_apply]
  split <;> push_cast <;> ring

/-- The turn by zero does nothing. -/
theorem turnSection_zero (f : ℝ × ℝ → Fin d → ℂ) : turnSection 0 f = f := by
  funext q
  show TR.endRotation _ q.1 (f q) = f q
  rw [show shiftEnd (-0) (0 : Fin d → ℝ) = 0 from funext fun i => by simp [shiftEnd],
    endRotation_zero_speed]

/-- Shifts of ends compose. -/
theorem shiftEnd_add (k l : ℤ) (a : Fin d → ℝ) : shiftEnd k (shiftEnd l a) = shiftEnd (k + l) a := by
  funext i
  simp only [shiftEnd]
  split <;> push_cast <;> ring

/-- Shifts keep generic ends generic. -/
theorem IsGeneric.shiftEnd (ha : IsGeneric a) (k : ℤ) : IsGeneric (shiftEnd k a) := by
  intro i n h
  simp only [Orientation.shiftEnd] at h
  split_ifs at h
  · exact ha i (n - 2 * k) (by push_cast; linarith)
  · exact ha i n h

/-- A generic vector. -/
theorem isGeneric_halfPi : IsGeneric fun _ : Fin d => Real.pi / 2 := by
  intro i n h
  have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    field_simp at h
    linarith
  have h3 : 2 * n = 1 := Int.cast_injective h2
  omega

/-- The turn by zero keeps a potential. -/
theorem turnPotential_zero (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : turnPotential 0 S = S := by
  funext q
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [turnPotential, add_apply, ContinuousLinearMap.comp_apply,
    show shiftEnd (-0) (0 : Fin d → ℝ) = 0 from funext fun i => by simp [shiftEnd],
    show shiftEnd 0 (0 : Fin d → ℝ) = 0 from shiftEnd_zero 0, endRotation_zero_speed]
  funext i
  simp [diagI]

/-- A rotation commutes with a diagonal end. -/
theorem diagI_endRotation (φ a : Fin d → ℝ) (s : ℝ) (v : Fin d → ℂ) :
    TR.endRotation φ s (diagI a v) = diagI a (TR.endRotation φ s v) := by
  funext i
  simp [diagI, TR.endRotation_apply]
  ring

/-- Turns of potentials compose. -/
theorem turnPotential_add (k l : ℤ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    turnPotential k (turnPotential l S) = turnPotential (k + l) S := by
  funext q
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [turnPotential, add_apply, ContinuousLinearMap.comp_apply, map_add]
  rw [diagI_endRotation, turn_inv, endRotation_comp, endRotation_comp, add_assoc]
  congr 1
  · congr 3 <;>
    · congr 1
      funext i
      simp only [shiftEnd, Pi.add_apply, Pi.zero_apply]
      split <;> push_cast <;> ring
  · funext i
    simp only [diagI, Pi.add_apply, shiftEnd]
    simp
    split <;> push_cast <;> ring

/-- A turned framing frames the turned potential. -/
theorem IsModelFraming.turn (ha : IsGeneric a) (hb : IsGeneric b)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S) {f : StripBorder d}
    (hf : IsModelFraming f S) (k : ℤ) :
    IsModelFraming (f.transport (turnSection k) (turnSection (-k))) (turnPotential k S) := by
  have h := (stripModel d).realises a b S ha hb hS
  have := (turnChange d k).isFraming (D := modelOperator S) (D' := modelOperator (turnPotential k S))
    ⟨h.isLinearMap, fun u hu => h.mapsTo ⟨u, hu⟩, fun u hu => modelOperator_turn S k hu⟩ hf
  rw [(turnChange_maps (d := d) k).1, (turnChange_maps (d := d) k).2] at this
  exact this

/-- A translated framing frames the translated potential. -/
theorem IsModelFraming.translate (ha : IsGeneric a) (hb : IsGeneric b)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S) {f : StripBorder d}
    (hf : IsModelFraming f S) (u : ℝ) :
    IsModelFraming (f.transport (stripShift u) (stripShift (-u)))
      fun q => S (q.1, q.2 - u) := by
  have h := (stripModel d).realises a b S ha hb hS
  exact (shiftChange d u).isFraming (D := modelOperator S)
    ⟨h.isLinearMap, fun v hv => h.mapsTo ⟨v, hv⟩, fun v _ => modelOperator_translate S u v⟩ hf

end FloerAnalysis.Orientation
