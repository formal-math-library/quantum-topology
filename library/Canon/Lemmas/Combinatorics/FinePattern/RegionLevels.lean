/-
The surfaces, connectivity and finiteness of the faces of a region.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Levels
import Canon.Lemmas.Combinatorics.FinePattern.RegionSymmetry

/-!
# The faces of a region surface by surface

The lifted surface on which a vertex of a region lies gives the lifted surface of each new face.
The faces of one surface are connected and, with squares at the chosen ideal vertices, simply
connected, and there are finitely many faces and adjacent pairs up to the group.

## Main definitions and results

* `FinePattern.Region.faceLevel` and its compatibility with adjacency, boundary and symmetries.
* `FinePattern.Region.face_reachable`, `FinePattern.Region.face_cocycle`.
* `FinePattern.Region.exists_orbit_faces`.
-/

universe u v w z

namespace FinePattern

namespace Region

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {π : Type z} [Group π] {ι : Type} (R : Region.{u, w, z} π ι)

/-- A function of the vertices that is constant on simplices, as a function of the new faces. -/
noncomputable def faceLevel {A : Type*} (f : R.Vert → A) : R.Face → A :=
  fineLevel (fineLevel (fineLevel f))

section

variable {A : Type*} {f : R.Vert → A} (hf : IsLevel R.faces f)

include hf

/-- Adjacent new faces are on one surface. -/
theorem faceLevel_eq_of_adj {p q : R.Face} (h : R.fineRegion.graph.Adj p q) :
    R.faceLevel f p = R.faceLevel f q :=
  fineLevel_eq_of_adj (isLevel_fineLevel (isLevel_fineLevel hf)) h

/-- The surface of a boundary face is that of its position. -/
theorem faceLevel_faceBoundary (x : R.fineRegion.Pos × Bool) :
    R.faceLevel f (R.faceBoundary x) = f (R.bd x.1.1.1) := by
  refine (fineLevel_fineBoundary (isLevel_fineLevel (isLevel_fineLevel hf)) _ x).trans ?_
  refine (fineLevel_fineBoundary (isLevel_fineLevel hf) R.subdivide.isBoundary x.1).trans ?_
  exact fineLevel_fineBoundary hf R.isBoundary x.1.1

/-- The surface moves with the face. -/
theorem faceLevel_map [MulAction π A] (h : ∀ g a, f (R.act g a) = g • f a) (g : π) (p : R.Face) :
    R.faceLevel f (R.faceHom g p) = g • R.faceLevel f p :=
  fineLevel_map (isLevel_fineLevel (isLevel_fineLevel hf)) R.fineRegion.act R.fineRegion.act_mem
    (fun g p => fineLevel_map (isLevel_fineLevel hf) R.subdivide.act R.subdivide.act_mem
      (fun g p => fineLevel_map hf R.act R.act_mem h g p) g p) g p

/-- The faces of one surface are connected, also after deleting chosen ideal vertices. -/
theorem face_reachable
    (hconn : ∀ a c, f a = f c → Relation.ReflTransGen (EdgeRel R.faces) a c)
    {E : Set (Sym2 R.Face)} (hE : IsSparse E) {p q : R.Face}
    (h : R.faceLevel f p = R.faceLevel f q) :
    (R.fineRegion.graph.deleteEdges E).Reachable p q :=
  deleteEdges_reachable (isClosedComplex_cliques _) hE
    (fineLevel_reachable (isLevel_fineLevel (isLevel_fineLevel hf))
      (fun _ _ e => reflTransGen_cliques (fineLevel_reachable (isLevel_fineLevel hf)
        (fun _ _ e' => reflTransGen_cliques (fineLevel_reachable hf hconn e')) e)) h)

end

/-- A labelling of the new faces that is trivial around triangles and squares is a coboundary. -/
theorem face_cocycle (hc : IsClosedComplex R.faces)
    (hK : IsSimplyConnectedComplex.{u, v} R.faces) {E : Set (Sym2 R.Face)} (hE : IsSparse E)
    {H : Type v} [Group H] {ω : R.Face → R.Face → H}
    (h₂ : ∀ p q, (R.fineRegion.graph.deleteEdges E).Adj p q → ω p q * ω q p = 1)
    (h₃ : ∀ p q r, (R.fineRegion.graph.deleteEdges E).Adj p q →
      (R.fineRegion.graph.deleteEdges E).Adj q r → (R.fineRegion.graph.deleteEdges E).Adj r p →
      ω p q * ω q r * ω r p = 1)
    (h₄ : ∀ p q r s, p ≠ r → q ≠ s → (R.fineRegion.graph.deleteEdges E).Adj p q →
      (R.fineRegion.graph.deleteEdges E).Adj q r → (R.fineRegion.graph.deleteEdges E).Adj r s →
      (R.fineRegion.graph.deleteEdges E).Adj s p → ¬(R.fineRegion.graph.deleteEdges E).Adj p r →
      ¬(R.fineRegion.graph.deleteEdges E).Adj q s → ω p q * ω q r * ω r s * ω s p = 1) :
    ∃ g : R.Face → H, ∀ p q, (R.fineRegion.graph.deleteEdges E).Adj p q →
      ω p q = (g p)⁻¹ * g q :=
  deleteEdges_cocycle (isClosedComplex_cliques _)
    (isSimplyConnectedComplex_cliques (isClosedComplex_cliques _)
      (isSimplyConnectedComplex_cliques hc hK)) hE h₂ h₃ h₄

/-- There are finitely many new faces and finitely many cliques of them up to the group. -/
theorem exists_orbit_faces {E₀ : Finset R.Vert} (hV : ∀ a, ∃ g, R.act g a ∈ E₀)
    {E₁ : Finset (Finset R.Vert)} (hK : ∀ s ∈ R.faces, ∃ g, s.image (R.act g) ∈ E₁) :
    (∃ E : Finset R.Face, ∀ p, ∃ g, R.faceHom g p ∈ E) ∧
      ∃ E : Finset (Finset R.Face), ∀ s ∈ cliques R.fineRegion.graph,
        ∃ g, s.image (R.faceHom g) ∈ E := by
  obtain ⟨A₀, hA₀⟩ := exists_orbit_nodes R.act R.act_mem hV hK
  obtain ⟨A₁, hA₁⟩ := exists_orbit_cliques R.act R.act_mem hV hK
  obtain ⟨B₀, hB₀⟩ := exists_orbit_nodes R.subdivide.act R.subdivide.act_mem hA₀ hA₁
  obtain ⟨B₁, hB₁⟩ := exists_orbit_cliques R.subdivide.act R.subdivide.act_mem hA₀ hA₁
  exact ⟨exists_orbit_nodes R.fineRegion.act R.fineRegion.act_mem hB₀ hB₁,
    exists_orbit_cliques R.fineRegion.act R.fineRegion.act_mem hB₀ hB₁⟩

end Region

end FinePattern
