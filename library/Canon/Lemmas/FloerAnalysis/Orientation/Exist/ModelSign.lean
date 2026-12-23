/-
Sign functions on normal forms, insertions of zeros and glued borders.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Setting

/-!
# Orientations of normal forms

A sign function for two ends assigns a sign to each framing of each potential with these ends,
by relative signs and continuously.  An insertion is a complex linear map of the bundle that
carries one normal form to another and has finitely many simple positive zeros.

## Main definitions

* `FloerAnalysis.Orientation.IsModelSign`: an orientation of the normal forms with given ends.
* `FloerAnalysis.Orientation.IsInsertion`: an insertion of zeros.
* `FloerAnalysis.Orientation.gluedBorder`: two borders moved apart, one after the other.
* `FloerAnalysis.Orientation.IsSignSystem`: orientations of all normal forms, coherent under gluing
  and invariant under translations and under turning the first coordinate.
-/

open scoped ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- The border `f` frames the normal form with the potential `S`. -/
abbrev IsModelFraming (f : StripBorder d) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  f.IsFraming (modelOperator S) (stripSections d) (stripTargets d) (stripForms d)

/-- The relative sign of two borders for the normal form with the potential `S`. -/
abbrev modelRelSign (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f g : StripBorder d) : ℤ :=
  relSign (modelOperator S) (stripSections d) (stripTargets d) (stripForms d) f g

/-- An orientation of the normal forms with the ends `a` and `b`. -/
structure IsModelSign (a b : Fin d → ℝ)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) : Prop where
  eq_one_or : ∀ S f, IsPotential a b S → IsModelFraming f S → sgn S f = 1 ∨ sgn S f = -1
  mul_relSign : ∀ S f g, IsPotential a b S → IsModelFraming f S → IsModelFraming g S →
    sgn S g = sgn S f * modelRelSign S f g
  transport : ∀ (S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f g : StripBorder d) (σ : ℤ),
    (∀ τ ∈ Icc (0 : ℝ) 1, IsPotential a b (S τ)) → IsSupContinuous S (Icc 0 1) →
    IsModelFraming f (S 0) → IsModelFraming g (S 1) →
    TransportSign (fun τ => modelOperator (S τ)) (stripSections d) (stripTargets d)
        (stripForms d) f g σ →
      sgn (S 1) g = σ * sgn (S 0) f

/-- The map `M`, complex linear and the identity on the edges, carries the normal form of `S`,
with the ends `a` and `b`, to that of `S'`, with the ends `a` and `b` shifted by `n`; its zeros are
the points `p k`, simple, positive and interior, with the coordinates `v k` on the cokernels. -/
structure IsInsertion {n : ℕ} (a b : Fin d → ℝ)
    (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (p : Fin n → ℝ × ℝ) (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) : Prop where
  potential : IsPotential a b S
  potential' : IsPotential a (shiftEnd n b) S'
  contDiffOn : ContDiffOn ℝ ∞ M strip
  map_smul_I : ∀ q ∈ strip, ∀ w, M q (Complex.I • w) = Complex.I • M q w
  edges : ∀ t : ℝ, M (0, t) = ContinuousLinearMap.id ℝ _ ∧ M (1, t) = ContinuousLinearMap.id ℝ _
  left : ConvergesAtEnd M (fun _ => ContinuousLinearMap.id ℝ _) (-1)
  right : ConvergesAtEnd M (fun s => TR.endRotation (shiftEnd (-(n : ℤ)) (0 : Fin d → ℝ)) s) 1
  injective : Function.Injective p
  interior : ∀ k, p k ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  bijective : ∀ q ∈ strip, q ∉ range p → Function.Bijective (M q)
  surjective : ∀ k, Function.Surjective (v k)
  eq_zero_iff : ∀ k w, v k w = 0 ↔ w ∈ range (M (p k))
  simpleZero : ∀ k, ∃ w, M (p k) w = 0 ∧ v k (fderivWithin ℝ M strip (p k) (1, 0) w) ≠ 0 ∧
    v k (fderivWithin ℝ M strip (p k) (0, 1) w) =
      Complex.I * v k (fderivWithin ℝ M strip (p k) (1, 0) w)
  apply_smul_I : ∀ k w, v k (Complex.I • w) = Complex.I * v k w
  operator_comp : ∀ ξ ∈ stripSections d,
    modelOperator S' (fun q => M q (ξ q)) = fun q => M q (modelOperator S ξ q)

/-- The border `f` moved back by `T`, followed by `f'` moved on by `T`. -/
def gluedBorder (f f' : StripBorder d) (T : ℝ) : StripBorder d :=
  (f.transport (stripShift (-T)) (stripShift T)).append
    (f'.transport (stripShift T) (stripShift (-T)))

/-- Multiplication of a section by `exp (-2 π i k s)` in the first coordinate. -/
def turnSection (k : ℤ) : (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) where
  toFun ξ q := TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) q.1 (ξ q)
  map_add' ξ η := by
    funext q
    simp only [Pi.add_apply, map_add]
  map_smul' c ξ := by
    funext q
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

/-- The potential of the normal form turned by `turnSection k`. -/
def turnPotential (k : ℤ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) q.1).comp
      ((S q).comp (TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1)) +
    diagI (shiftEnd k (0 : Fin d → ℝ))

/-- Orientations of all normal forms with generic ends, invariant under translations and turns,
and multiplicative under gluing with the sign of reordering. -/
structure IsSignSystem (sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) : Prop where
  isModelSign : ∀ a b, IsGeneric a → IsGeneric b → IsModelSign a b (sgn a b)
  translate : ∀ a b, IsGeneric a → IsGeneric b → ∀ (S) (f : StripBorder d) (t : ℝ),
    IsPotential a b S → IsModelFraming f S →
      sgn a b (fun q => S (q.1, q.2 - t)) (f.transport (stripShift t) (stripShift (-t))) =
        sgn a b S f
  turn : ∀ a b, IsGeneric a → IsGeneric b → ∀ (S) (f : StripBorder d) (k : ℤ),
    IsPotential a b S → IsModelFraming f S →
      sgn (shiftEnd k a) (shiftEnd k b) (turnPotential k S)
          (f.transport (turnSection k) (turnSection (-k))) = sgn a b S f
  glue : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → ∀ (R : ℝ) (S S')
    (f f' : StripBorder d), IsPotential a b S → IsStatic a b R S → IsPotential b c S' →
    IsStatic b c R S' → IsModelFraming f S → IsModelFraming f' S' →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, IsModelFraming (gluedBorder f f' T) (glueField S S' T) ∧
        sgn a c (glueField S S' T) (gluedBorder f f' T) =
          (-1) ^ (f.m * (f'.m + f'.n)) * (sgn a b S f * sgn b c S' f')

end FloerAnalysis.Orientation
