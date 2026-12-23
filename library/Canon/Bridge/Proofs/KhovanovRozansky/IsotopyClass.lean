import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Bridge.Proofs.KhovanovRozansky.StepClass
import Canon.Bridge.Proofs.Knot.Movie.Isotopy

/-!
# The morphisms of isotopies of the plane

An isotopy of the plane between frames has the morphism of the relabelling that it induces, with
the relations of the step.

## Main results

* `Knot.IsIsotopyStep.isDressedClass`.
-/

noncomputable section

open Canon.LinkHomology
open scoped Manifold

namespace Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y} {n : ℕ} (hn : 0 < n)

/-- An isotopy of the plane has the morphism of the relabelling that it induces. -/
theorem IsIsotopyStep.isDressedClass {E : LinkCobordism F.link G.link} {s : MovieStep X Y}
    (hk : s.kind = .isotopy) (hs : IsIsotopyStep F G E s) :
    _root_.KhovanovRozansky.IsDressedClass s (_root_.KhovanovRozansky.frameClass hn F G E) := by
  obtain ⟨M, hw, hdart, hloop, hld, hdl⟩ := hs.exists_relabelling
  refine _root_.KhovanovRozansky.isDressedClass_frameClass hn
    ⟨_, _, identityRelabelling _, .relabel M, identityRelabelling _⟩ ?_
    (W₀ := F.toDrawing) (W₁ := G.toDrawing)
    ⟨fun _ _ => rfl, fun _ => rfl⟩ ⟨fun _ _ => rfl, fun _ => rfl⟩ (.refl _) hw
  simp only [DressedStep.Underlies, DressedStep.stepRel_of_refl]
  refine ⟨hk.symm, fun x y => ?_, fun k l => ?_, fun k y => iff_of_false (hld _ _) id,
    fun x l => iff_of_false (hdl _ _) id⟩
  · rw [hdart]
    exact ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ => Prod.ext h₁ h₂⟩
  · exact (hloop k l).trans eq_comm

end Knot

end
