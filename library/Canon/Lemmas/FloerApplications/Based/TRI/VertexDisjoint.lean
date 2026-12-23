/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.MultiDiagram
import Canon.Lemmas.FloerApplications.Based.TR.DiskSpace
import Canon.Lemmas.FloerAnalysis.TRI.VertexDisjoint

/-!
# Configurations at different vertices, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.VertexDisjoint`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set HeegaardFloer

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

/-- **No point lies on the tori of three families.** -/
theorem MultiDiagram.notMem_torus_of_mem {n : ℕ} (D : MultiDiagram n) {i j l : Fin n}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : SymmetricProductSpace D.Surface D.d}
    (hi : p ∈ torus (range ∘ D.curve i)) (hj : p ∈ torus (range ∘ D.curve j)) :
    p ∉ torus (range ∘ D.curve l) := fun hl => by
  obtain ⟨a, ha, rfl⟩ := hi
  obtain ⟨b, hb, hab⟩ := hj
  obtain ⟨c, hc, hac⟩ := hl
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff a b).1 hab.symm
  obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff a c).1 hac.symm
  set m : Fin D.d := ⟨0, D.d_pos⟩
  have h₁ : a m ∈ range (D.curve i m) := ha m
  have h₂ : a m ∈ range (D.curve j (σ.symm m)) := by simpa using hb (σ.symm m)
  have h₃ : a m ∈ range (D.curve l (τ.symm m)) := by simpa using hc (τ.symm m)
  exact (D.no_triple_point i j l hij hjl hil m (σ.symm m) (τ.symm m)).le ⟨⟨h₁, h₂⟩, h₃⟩

variable {X : Type*}

end FarFloer.Based
