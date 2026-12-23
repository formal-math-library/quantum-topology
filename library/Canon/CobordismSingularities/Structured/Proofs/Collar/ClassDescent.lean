import Canon.CobordismSingularities.Structured.Proofs.Collar.BaseDescent
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassKan
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassNoPoints

/-!
# Descent for class configurations

A map from the orbits of a diagram and the frames over a CW complex to the class configurations,
or to those without wall, is local as soon as it is so at the points onto whose orbits the frames
over a subset retract and the configurations glue over two open sets and pass along deformations
of the frames.

## Main results

* `CobordismSingularities.Collar.isLocal_classConfigSub_of_descent`.
* `CobordismSingularities.Collar.isLocal_classLowerSub_of_descent`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord Topology Canon.Bordism
open CobordismLow CobordismSingularities.Descent
open scoped unitInterval

noncomputable section

namespace CobordismSingularities.Collar

variable {n k d : ℕ} {X : SingularityShape n (k + 1)} {F : Local.Diagram n}
  [∀ i, ModObj (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.obj i)]
  [∀ (i j : Local.Index n) (f : i ⟶ j),
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.map f)]
  {P Q B : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace B] [T2Space B]
  [CWComplex (univ : Set B)]
  [MulAction (Matrix.orthogonalGroup (Fin d) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin d) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) Q] {π : C(P, B)}
  (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin d) ℝ) π) (base : C((classType X Q).Value, B))

include h in
/-- **Descent for class configurations.** -/
theorem isLocal_classConfigSub_of_descent
    {φ : orbits (d := d) F P ⟶ (classConfigSub X Q).toDiagram}
    (hmaps : ∀ S, Local.Sub.MapsInto φ (orbitsOver F π (extSub S))
      (valuesIn base (classConfigSub X Q) S))
    (hpoint : ∀ (T : Set B) (p₀ : overSet π h.map_smul T)
      (ψ : C(overSet π h.map_smul T, Matrix.orthogonalGroup (Fin d) ℝ))
      (L : C(I × overSet π h.map_smul T, overSet π h.map_smul T)),
      (∀ (g : Matrix.orthogonalGroup (Fin d) ℝ) p, ψ (g • p) = g * ψ p) → ψ p₀ = 1 →
        (∀ t (g : Matrix.orthogonalGroup (Fin d) ℝ) p, L (t, g • p) = g • L (t, p)) →
          (∀ p, L (0, p) = p) → (∀ p, L (1, p) = ψ p • p₀) →
            Local.IsLocal (overPoint hmaps (p₀ := p₀.1) p₀.2))
    (hex : ∀ T U V : Set B, IsOpen U → IsOpen V → T ⊆ U ∪ V →
      Local.IsLocal (Local.Sub.homOfLE (overBase_cover_le base (classConfigSub X Q) U V T)))
    (hdeform : ∀ (A V : Set B) (hAV : A ⊆ V) (L : I × {p : P // π p ∈ V} → P), Continuous L →
      (∀ t (g : Matrix.orthogonalGroup (Fin d) ℝ) (p : P) (hp : π p ∈ V) (hgp : π (g • p) ∈ V),
        L (t, ⟨g • p, hgp⟩) = g • L (t, ⟨p, hp⟩)) →
      (∀ q, π (L q) ∈ V) → (∀ p, L (0, p) = p.1) → (∀ p, π (L (1, p)) ∈ A) →
      (∀ q, π q.2.1 ∈ A → π (L q) ∈ A) →
      Local.IsLocal (Local.Sub.homOfLE (overBase_mono base (classConfigSub X Q) hAV))) :
    Local.IsLocal φ :=
  isLocal_of_base_descent h (fun r _ hx => (isExcisionClass_classConfigSub X Q).trim r hx)
    (valueSub_false_le_classConfigSub X Q) base hmaps hpoint hex hdeform

include h in
/-- **Descent for class configurations without wall.** -/
theorem isLocal_classLowerSub_of_descent
    {φ : orbits (d := d) F P ⟶ (classLowerSub X Q).toDiagram}
    (hmaps : ∀ S, Local.Sub.MapsInto φ (orbitsOver F π (extSub S))
      (valuesIn base (classLowerSub X Q) S))
    (hpoint : ∀ (T : Set B) (p₀ : overSet π h.map_smul T)
      (ψ : C(overSet π h.map_smul T, Matrix.orthogonalGroup (Fin d) ℝ))
      (L : C(I × overSet π h.map_smul T, overSet π h.map_smul T)),
      (∀ (g : Matrix.orthogonalGroup (Fin d) ℝ) p, ψ (g • p) = g * ψ p) → ψ p₀ = 1 →
        (∀ t (g : Matrix.orthogonalGroup (Fin d) ℝ) p, L (t, g • p) = g • L (t, p)) →
          (∀ p, L (0, p) = p) → (∀ p, L (1, p) = ψ p • p₀) →
            Local.IsLocal (overPoint hmaps (p₀ := p₀.1) p₀.2))
    (hex : ∀ T U V : Set B, IsOpen U → IsOpen V → T ⊆ U ∪ V →
      Local.IsLocal (Local.Sub.homOfLE (overBase_cover_le base (classLowerSub X Q) U V T)))
    (hdeform : ∀ (A V : Set B) (hAV : A ⊆ V) (L : I × {p : P // π p ∈ V} → P), Continuous L →
      (∀ t (g : Matrix.orthogonalGroup (Fin d) ℝ) (p : P) (hp : π p ∈ V) (hgp : π (g • p) ∈ V),
        L (t, ⟨g • p, hgp⟩) = g • L (t, ⟨p, hp⟩)) →
      (∀ q, π (L q) ∈ V) → (∀ p, L (0, p) = p.1) → (∀ p, π (L (1, p)) ∈ A) →
      (∀ q, π q.2.1 ∈ A → π (L q) ∈ A) →
      Local.IsLocal (Local.Sub.homOfLE (overBase_mono base (classLowerSub X Q) hAV))) :
    Local.IsLocal φ :=
  isLocal_of_base_descent h (fun r _ hx => (isExcisionClass_classLowerSub X Q).trim r hx)
    (valueSub_false_le_classLowerSub X Q) base hmaps hpoint hex hdeform

end CobordismSingularities.Collar
