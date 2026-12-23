/-
The links attached to trivalent graphs in the 3-sphere are admissible and give elements of the
Ohtsuki filtration.
-/
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.TrivalentGraphLink
import Canon.Lemmas.Clasper.GraphLink.Split
import Canon.Lemmas.Manifold3.LinkingClassSymm
import Canon.Lemmas.Manifold3.UnitFramedBracket
import Canon.Lemmas.Manifold3.FiniteTypeAugmentation

/-!
# The links attached to trivalent graphs are admissible

Of two components of such a link one has at most one slot at each node the other visits, so it
can be shrunk in the complement of the other; the linking number being symmetric, the link is
algebraically split.  Its framings are `1`, so it has an alternating sum, which lies in the piece
of the filtration with as many components.

## Main results

* `Clasper.GraphClasper.IsTrivalentGraphLink.isAlgebraicallySplit`
* `Clasper.GraphClasper.IsTrivalentGraphLink.hasUnitFraming`
* `Clasper.GraphClasper.IsTrivalentGraphLink.exists_isLinkBracket`
* `Clasper.GraphClasper.IsTrivalentGraphLink.mem_asFiltration`
* `Manifold3.trivalentGraphLinks_admissible`: the links attached to graphs with `2 n` vertices.
* `Manifold3.sup_span_trivalentGraphLinks_le`: their alternating sums lie in the filtration.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Clasper.GraphClasper.IsTrivalentGraphLink

variable {G : Clasper.GraphClasper (Manifold.sphereOrientation 3)
    (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
  {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
    Fin G.numEdges × Bool} {marked : Fin G.numEdges → Bool}
  {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}

/-- The framings of a link attached to a trivalent graph are unit framings. -/
theorem hasUnitFraming (h : G.IsTrivalentGraphLink ends marked T) : T.HasUnitFraming :=
  ⟨fun _ => 1, fun i => by simpa using h.2.2.2.1 i⟩

/-- The components of a link attached to a trivalent graph are pairwise unlinked. -/
theorem linkingHomology_eq_one (h : G.IsTrivalentGraphLink ends marked T) {i j : Fin m}
    (hij : i ≠ j) :
    Manifold3.linkingHomology L hij = 1 := by
  obtain ⟨-, -, -, -, χ, σ, S, hA, hS, hR⟩ := h
  simp only [← vertexTurn_false] at hR
  rcases separate_or_separate (ends := ends) (σ.injective.ne hij) with hsep | hsep
  · exact linkingHomology_eq_one_of_separate (mirror := fun _ =>
        false) hA hS hij (σ.injective.ne hij) hR hsep
  · exact Manifold3.linkingHomology_eq_one_symm hij (linkingHomology_eq_one_of_separate
        (mirror := fun _ => false) hA
      hS hij.symm (σ.injective.ne hij.symm) hR hsep)

/-- A link attached to a trivalent graph in the 3-sphere is algebraically split. -/
theorem isAlgebraicallySplit (h : G.IsTrivalentGraphLink ends marked T) :
    Manifold3.IsAlgebraicallySplit L :=
  ⟨Manifold3.isIntegralHomologySphere_unitSphere, fun _ _ hij => h.linkingHomology_eq_one hij⟩

/-- A link attached to a trivalent graph in the 3-sphere has an alternating sum. -/
theorem exists_isLinkBracket (R : Type*) [CommRing R] (h : G.IsTrivalentGraphLink ends marked T) :
    ∃ x, Manifold3.IsLinkBracket R
      (M := { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
              orientation := Manifold.sphereOrientation 3 }) T x :=
  Manifold3.exists_isLinkBracket_sphere R h.2.2.1 h.hasUnitFraming
    fun _ _ hij => h.linkingHomology_eq_one hij

/-- The alternating sum of a link attached to a trivalent graph in the 3-sphere lies in the piece
of the filtration with as many components. -/
theorem mem_asFiltration {R : Type*} [CommRing R] (h : G.IsTrivalentGraphLink ends marked T)
    {x : Manifold3.HomologySphereClass →₀ R}
    (hx : Manifold3.IsLinkBracket R
      (M := { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
              orientation := Manifold.sphereOrientation 3 }) T x) :
    x ∈ Manifold3.asFiltration R m :=
  Submodule.subset_span ⟨{ carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                           orientation := Manifold.sphereOrientation 3 }, L, T,
    Manifold3.isIntegralHomologySphere_unitSphere, h.isAlgebraicallySplit, h.hasUnitFraming, hx⟩

end Clasper.GraphClasper.IsTrivalentGraphLink

namespace Manifold3

/-- The links attached to trivalent graphs with `2 n` vertices are admissible and have brackets. -/
theorem trivalentGraphLinks_admissible (n : ℕ)
    (G : Clasper.GraphClasper (Manifold.sphereOrientation 3)
      (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (3 * n))
    (T : Knot.Tube L)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {marked : Fin G.numEdges → Bool}
    (h : G.IsTrivalentGraphLink ends marked T) :
    IsAlgebraicallySplit L ∧ T.HasUnitFraming ∧
      ∃ x, IsLinkBracket ℚ
        (M := { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                orientation := Manifold.sphereOrientation 3 }) T x :=
  ⟨h.isAlgebraicallySplit, h.hasUnitFraming, h.exists_isLinkBracket ℚ⟩

/-- The sum of the next piece and of the span of the brackets of the links attached to trivalent
graphs with `2 n` vertices lies in the piece of index `3 n`. -/
theorem sup_span_trivalentGraphLinks_le (n : ℕ) :
    (⨆ j ≥ 3 * n + 1, asFiltration ℚ j) ⊔
        Submodule.span ℚ {x | ∃
          (G : Clasper.GraphClasper (Manifold.sphereOrientation 3)
            (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
          (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (3 * n))
          (T : Knot.Tube L) (ends : _) (marked : _),
          G.numNodes = 2 * n ∧ G.IsTrivalentGraphLink ends marked T ∧
            IsLinkBracket ℚ
              (M := { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                      orientation := Manifold.sphereOrientation 3 }) T x} ≤
      ⨆ j ≥ 3 * n, asFiltration ℚ j := by
  refine sup_le (iSup₂_le fun j hj => le_iSup₂_of_le j (by omega) le_rfl) ?_
  refine Submodule.span_le.2 ?_
  rintro x ⟨G, L, T, ends, marked, -, hT, hx⟩
  exact le_iSup₂ (f := fun j (_ : j ≥ 3 * n) => asFiltration ℚ j) (3 * n) le_rfl
    (hT.mem_asFiltration hx)

end Manifold3

end
