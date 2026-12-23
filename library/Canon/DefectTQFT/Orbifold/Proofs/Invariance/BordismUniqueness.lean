import Canon.DefectTQFT.Orbifold.Proofs.Family.Extension
import Canon.Lemmas.Triangulation.Amalgam

/-!
# The two ends of a bordism as one boundary

The collars of the two ends make one collar of the boundary, and a triangulation with full ends
restricts on it to the disjoint union of the triangulations of the ends.

Everything here serves the proof that an orbifold does not depend on the triangulation.

## Main results

* `DefectTQFT.boundary_eq_endsCollar`: the boundary.
* `DefectTQFT.FullEndsTriangulation.apply_endsVertex`: the restriction.
-/

open scoped Manifold ContDiff
open Set Function Manifold AbstractSimplicialComplex TriangulationB

noncomputable section

namespace DefectTQFT

/-- Two collars as one collar of the disjoint union. -/
def elimCollar {H X Y Z : Type*} (f : H × X → Z) (g : H × Y → Z) : H × (X ⊕ Y) → Z :=
  Sum.elim f g ∘ Equiv.prodSumDistrib H X Y

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}

/-- The collars of the two ends make one injective collar. -/
theorem injective_endsCollar (W : BordismB M N) :
    Injective (elimCollar W.inCollar W.outCollar) :=
  (W.injective_inCollar.sumElim W.injective_outCollar fun a b h =>
    disjoint_left.1 W.disjoint_range ⟨a, rfl⟩ ⟨b, h.symm⟩).comp
      (Equiv.prodSumDistrib _ _ _).injective

/-- The bottom of the two collars is the boundary. -/
theorem boundary_eq_endsCollar (W : BordismB M N) :
    (𝓡∂ (m + 1)).boundary W.carrier =
      elimCollar W.inCollar W.outCollar '' {p | halfLineCoord p.1 = 0} := by
  rw [W.boundary_eq]
  ext z
  constructor
  · rintro (⟨⟨t, x⟩, ht, rfl⟩ | ⟨⟨t, x⟩, ht, rfl⟩)
    · exact ⟨(t, Sum.inl x), ht, rfl⟩
    · exact ⟨(t, Sum.inr x), ht, rfl⟩
  · rintro ⟨⟨t, x | x⟩, ht, rfl⟩
    · exact Or.inl ⟨(t, x), ht, rfl⟩
    · exact Or.inr ⟨(t, x), ht, rfl⟩

namespace FullEndsTriangulation

variable {W : BordismB M N} {T₀ : TriangulationB M.carrier} {T₁ : TriangulationB N.carrier}

/-- The vertices of both ends together. -/
def endsVertex (A : FullEndsTriangulation W T₀ T₁) :
    Fin (T₀.numVertices + T₁.numVertices) → Fin A.T.numVertices :=
  Fin.addCases (motive := fun _ => Fin A.T.numVertices) A.ι₀ A.ι₁

variable (A : FullEndsTriangulation W T₀ T₁)

/-- The vertices of the incoming end come first. -/
theorem endsVertex_castAdd (v : Fin T₀.numVertices) :
    A.endsVertex (Fin.castAdd T₁.numVertices v) = A.ι₀ v :=
  Fin.addCases_left v

/-- The vertices of the outgoing end come after. -/
theorem endsVertex_natAdd (v : Fin T₁.numVertices) :
    A.endsVertex (Fin.natAdd T₀.numVertices v) = A.ι₁ v :=
  Fin.addCases_right v

/-- The vertices of the ends are distinct. -/
theorem injective_endsVertex : Injective A.endsVertex := by
  intro a b h
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b =>
      simp only [endsVertex_castAdd] at h
      rw [A.strictMono₀.injective h]
    | right b =>
      simp only [endsVertex_castAdd, endsVertex_natAdd] at h
      exact absurd h (A.ne a b)
  | right a =>
    induction b using Fin.addCases with
    | left b =>
      simp only [endsVertex_castAdd, endsVertex_natAdd] at h
      exact absurd h.symm (A.ne b a)
    | right b =>
      simp only [endsVertex_natAdd] at h
      rw [A.strictMono₁.injective h]

/-- Simplices of the ends are simplices. -/
theorem image_endsVertex_mem {s : Finset (Fin (T₀.numVertices + T₁.numVertices))}
    (hs : s ∈ (T₀.sum T₁).faces) : s.image A.endsVertex ∈ A.T.faces := by
  classical
  rcases (T₀.mem_sum_faces T₁).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · rw [Finset.image_image, show A.endsVertex ∘ Fin.castAdd T₁.numVertices = A.ι₀ from
      funext A.endsVertex_castAdd]
    exact (A.mem_iff₀ t).2 ht
  · rw [Finset.image_image, show A.endsVertex ∘ Fin.natAdd T₀.numVertices = A.ι₁ from
      funext A.endsVertex_natAdd]
    exact (A.mem_iff₁ t).2 ht

/-- The ends lie on the boundary as prescribed. -/
theorem apply_endsVertex (y : (T₀.sum T₁).complex.stdRealization)
    (z : A.T.complex.stdRealization)
    (h : ∀ v, (z : Fin A.T.numVertices → ℝ) (A.endsVertex v) = y.1 v) :
    A.T.toHomeomorph z =
      elimCollar W.inCollar W.outCollar (halfLineMk 0, (T₀.sum T₁).toHomeomorph y) := by
  classical
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
  rcases (T₀.mem_sum_faces T₁).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · let x : T₀.complex.stdRealization :=
      ⟨_, mem_iUnion₂.2 ⟨t, ht, (comp_mem_closedFace_image (Fin.castAdd_injective _ _) hy).1⟩⟩
    rw [T₀.sum_toHomeomorph_of_castAdd T₁ x y fun v => rfl]
    exact A.apply₀ x z fun v => (congrArg z.1 (A.endsVertex_castAdd v).symm).trans (h _)
  · let x : T₁.complex.stdRealization :=
      ⟨_, mem_iUnion₂.2 ⟨t, ht, (comp_mem_closedFace_image (Fin.natAdd_injective _ _) hy).1⟩⟩
    rw [T₀.sum_toHomeomorph_of_natAdd T₁ x y fun v => rfl]
    exact A.apply₁ x z fun v => (congrArg z.1 (A.endsVertex_natAdd v).symm).trans (h _)

end FullEndsTriangulation

end DefectTQFT

end
