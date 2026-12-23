/-
Coherent orientations from a system of signs of the normal forms.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilyTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Glue
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Reframe
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.SphereSum
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignSystemNormal

/-!
# Coherent orientations for tamed paths

For framed tori whose frames extend locally, the transported signs of a normalised system of signs
of the normal forms make a coherent orientation of every set of tamed paths.

## Main results

* `FloerAnalysis.Orientation.exists_coherentOrientation_of_isSignSystem`: the transported signs are
  a coherent orientation.
* `FloerAnalysis.Orientation.nonempty_coherentOrientation`: coherent orientations exist.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
  {F : FramedTori (d := d) Tα Tβ}

/-- The transported signs of a system of signs of the normal forms in which insertions of zeros
keep the orientation are a coherent orientation of every set of tamed paths. -/
theorem exists_coherentOrientation_of_isSignSystem (hF : F.ExtendsLocally)
    {P : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (hT : ∀ J ∈ P, IsTamedPath Tα Tβ J)
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
      StripBorder d → ℤ} (hsys : IsSignSystem sgn)
    (hins : ∀ a b, IsGeneric a → IsGeneric b → ∀ (n : ℕ) (S S' M) (p : Fin n → ℝ × ℝ) (v),
      IsInsertion a b S S' M p v →
        IsInsertionSign (sgn a b) (sgn a (shiftEnd n b)) S S' M p v 1) :
    ∃ o : CoherentOrientation P Tα Tβ, ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) J r
      b, o.sign φ J r b = orientationSign sgn F (x : X) y J r b :=
  ⟨{  sign := fun x y _ J r b => orientationSign sgn F (x : X) y J r b
      sign_eq_one_or := fun _ _ _ J _ _ hJ hr hb =>
        orientationSign_eq_one_or (hT J hJ) hF hr hsys.isModelSign hb
      sign_mul_relSign := fun _ _ _ J _ _ _ hJ hr hb hb' =>
        orientationSign_mul_relSign (hT J hJ) hF hr hsys.isModelSign hb hb'
      sign_transport := fun _ _ _ _ _ _ _ _ hJr hJc hc hb hb' hσ =>
        orientationSign_transport hF hsys.isModelSign
          (fun τ hτ => ⟨hT _ (hJr τ hτ).1, (hJr τ hτ).2⟩) hJc hc
          (fun _ _ _ _ _ _ _ h₀ h₁ hf hg hs =>
            gaugeSign_transport (hT _ (hJr 0 (left_mem_Icc.2 zero_le_one)).1).complex hF
              hsys.isModelSign (fun τ hτ => (hJr τ hτ).2) hc h₀ h₁ hf hg hs) hb hb' hσ
      sign_reframe := fun _ _ _ J _ _ _ hJ hr hq hmap hop hb =>
        orientationSign_reframe (hT J hJ) hF hr hq hmap hop hsys.isModelSign hsys.translate hb
      sign_glue := fun _ _ _ _ _ J _ _ _ _ _ hJ hr hr' hst hst' hseam hb hb' =>
        exists_orientationSign_glue (hT J hJ) hF hsys hr hr' hst hst' hseam hb hb'
      sign_sphereSum := fun _ _ _ _ J _ _ _ _ _ _ _ _ hJ hr hr' hsum hQ hb hb' =>
        orientationSign_sphereSum (hT J hJ) hr hr' hsum hF hsys.isModelSign
          (fun a b ha hb => hins a b ha hb _) hQ hb hb' }, fun _ _ _ _ _ _ => rfl⟩

/-- **Coherent orientations exist.**  For framed tori whose frames extend locally, every set of
tamed paths has a coherent orientation. -/
theorem nonempty_coherentOrientation (hF : F.ExtendsLocally)
    {P : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (hT : ∀ J ∈ P, IsTamedPath Tα Tβ J) :
    Nonempty (CoherentOrientation P Tα Tβ) := by
  obtain ⟨sgn, hsys, hins⟩ := exists_isSignSystem_insertion d
  exact ⟨(exists_coherentOrientation_of_isSignSystem hF hT hsys hins).choose⟩

end FloerAnalysis.Orientation
