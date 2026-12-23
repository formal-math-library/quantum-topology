import Canon.Bridge.Proofs.KhovanovRozansky.Functor
import Canon.Bridge.Proofs.KhovanovRozansky.Parity
import Canon.Lemmas.Algebra.GradedModuleProjCat

/-!
# The objects of the functor are the link homologies

The functor of link homology takes a link, in bidegree zero, to the link homology of each of its
diagrams.

## Main results

* `KhovanovRozansky.exists_iso_linkHomology`: the value of the functor at a link.
-/

noncomputable section

open CategoryTheory GradedModule

namespace KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (homologyObj)

variable {n : ℕ} (hn : 0 < n) {X : Knot.LinkCob} {D : Diagram.PD} {o : D.Orientation}

/-- The value of the functor at a link is, in bidegree zero, the link homology of each diagram of
the link. -/
theorem exists_iso_linkHomology (h : D.IsDiagramOf o X.2) :
    ∃ e : (functor hn).obj X ≅ (fun p : ℤ × ℤ => ModuleCat.of ℚ (linkHomology n D o p.1 p.2)),
      ProjCat.HasDegree e.hom 0 := by
  obtain ⟨e, he⟩ := exists_iso_homologyObj hn h
  obtain ⟨f, hf⟩ := ProjCat.exists_iso_of_linearEquiv
    (M := homologyObj n (D.toLinkDiagram o))
    (N := fun p : ℤ × ℤ => ModuleCat.of ℚ (linkHomology n D o p.1 p.2)) fun p =>
    (Canon.Bridge.KhovanovRozansky.nonempty_linkHomology_linearEquiv n h p.1 p.2).some.symm
  refine ⟨e ≪≫ f, ?_⟩
  have h' := he.comp hf
  rw [add_zero] at h'
  exact h'

end KhovanovRozansky
