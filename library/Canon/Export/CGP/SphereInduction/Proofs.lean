import Canon.Bridge.Proofs.Export.CGP.SphereGluing
import Canon.Export.CGP.SphereInduction.Statements

/-!
# Induction on surgery presentations of the 3-sphere: proof
-/

open Metric Set
open scoped Manifold ContDiff

namespace Export

/-- A property of surgery presentations of the sphere that respects the steps and holds for empty
links holds for every presentation, and every presentation reduces to an empty link.

Route: a presented sphere reduces to the empty link by isotopies and moves of Fenn and Rourke
(`Export.SphereGluing.fennRourkeEquivalent_zero`, by the theorem of Fenn and Rourke of the
bridge); an isotopy and a blow-up carry the gluing along
(`Export.SphereGluing.exists_isSurgeryMap_of_isotopicB`,
`Export.SphereGluing.exists_isSurgeryMap_blowUp`), and so does a blow-down after an isotopy that
fixes the link (`Export.SphereGluing.exists_isSurgeryMap_blowDown`, by uniqueness of framed tubes
and of the result of surgery).  The reduction to the empty link is the induction applied to that
property. -/
theorem sphereSurgery_induction_on_steps_proved :
    (∀ Q : SpherePresentation → Prop,
      (∀ A : SpherePresentation, A.components = 0 → Q A) →
      (∀ A B : SpherePresentation, A.IsIsotopyStep B → Q B → Q A) →
      (∀ A B : SpherePresentation, A.IsUnitCircleStep B → (Q A ↔ Q B)) →
      ∀ A : SpherePresentation, Q A) ∧
    ∀ A : SpherePresentation, ∃ E : SpherePresentation, E.components = 0 ∧
      Relation.EqvGen (fun X Y : SpherePresentation => X.IsIsotopyStep Y ∨ X.IsUnitCircleStep Y)
        A E := by
  have main : ∀ Q : SpherePresentation → Prop,
      (∀ A : SpherePresentation, A.components = 0 → Q A) →
      (∀ A B : SpherePresentation, A.IsIsotopyStep B → Q B → Q A) →
      (∀ A B : SpherePresentation, A.IsUnitCircleStep B → (Q A ↔ Q B)) →
      ∀ A : SpherePresentation, Q A := by
    intro Q hzero hiso hcircle A
    refine SphereGluing.induction_on_moves (fun n L g => ∀ h, Q ⟨n, L, g, h⟩)
      (fun L g _ h => hzero _ rfl) ?_ ?_ A.link A.glue A.exists_isSurgeryAlong _
    · intro m n a b ga gb e ε Φ hΦ ha hb hΦa hfr hglue hQ h
      obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := hΦ.exists_family
      refine hiso _ ⟨n, b, gb, hb⟩ ⟨Ψ, e, hΨ, hΨ0, fun i => ?_, hfr,
        fun x _ => (congrArg gb (hΨ1 x)).trans (hglue x)⟩ (hQ hb)
      rw [show (Ψ 1 : _ → _) = Φ from funext hΨ1, ← range_comp]
      refine (Function.Surjective.range_comp (f := Knot.Link.flip (ε i)) (fun t => ?_) _).symm.trans
        (congrArg range (funext fun t => hΦa i t))
      exact ⟨Knot.Link.flip (ε i) t, by simp [Knot.Link.flip_flip]⟩
    · intro m n a b ga gb k ι ψ ha hb hι hk hψ hψk hba hglue
      have hstep : SpherePresentation.IsBlowDownStep ⟨m, a, ga, ha⟩ ⟨n, b, gb, hb⟩ :=
        ⟨k, ι, ψ, hι, hk, hψ, hψk, hba, fun x hx y hy => by
          rw [show y = Kirby.fullTwistSphere (-a.framing k) (ψ x) from Subtype.ext hy]
          exact hglue x hx⟩
      exact ⟨fun hQ _ => (hcircle _ _ (Or.inl hstep)).1 (hQ ha),
        fun hQ _ => (hcircle _ _ (Or.inl hstep)).2 (hQ hb)⟩
  refine ⟨main, main _ (fun A hA => ⟨A, hA, Relation.EqvGen.refl A⟩) ?_ ?_⟩
  · rintro A B h ⟨E, hE, hBE⟩
    exact ⟨E, hE, .trans _ _ _ (.rel _ _ (Or.inl h)) hBE⟩
  · intro A B h
    exact ⟨fun ⟨E, hE, hAE⟩ => ⟨E, hE, .trans _ _ _ (.symm _ _ (.rel _ _ (Or.inr h))) hAE⟩,
      fun ⟨E, hE, hBE⟩ => ⟨E, hE, .trans _ _ _ (.rel _ _ (Or.inr h)) hBE⟩⟩

end Export
