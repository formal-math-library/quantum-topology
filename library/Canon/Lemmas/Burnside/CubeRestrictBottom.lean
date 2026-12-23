/-
The part of the realisation of a diagram on the cube over the vertex `(0, …, 0)`.
-/
import Canon.Lemmas.Burnside.CubeRestrictCofibre
import Canon.Lemmas.Burnside.RealizationBottom

/-!
# The part of a realisation over the vertex `(0, …, 0)`

Let `G` be a homotopy coherent diagram of pointed spaces on the cube category `2^n`.  No
morphism of `2^n_+` other than the identity leaves the vertex `(0, …, 0)`, and the restriction
of `G` to the set of this vertex alone has one-point spaces at the other vertices.  So the part
of the realisation of `G` over this vertex is the space of `G` at the vertex: the inclusion of
the space is a homeomorphism.  The maps of these parts induced by a family of maps of the
spaces of two diagrams correspond to the map of the spaces at the vertex `(0, …, 0)`.

## Main results

* `Burnside.CubePlus.exists_homeomorph_restrictHocolim_zero`: the part of the realisation over
  the vertex `(0, …, 0)` is the space at that vertex.
* `Burnside.CubePlus.restrictHocolimOfStrictMap_mk_nil_zero`,
  `Burnside.CubePlus.restrictHocolimOfStrictMap_zero`: the induced maps of these parts are the
  maps of the spaces at the vertex.
-/

universe w

open CategoryTheory HomotopyCoherentDiagram Topology

namespace Burnside

namespace CubePlus

variable {n : ℕ} {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}

/-- **The part of a realisation over the vertex `(0, …, 0)`.**  For a homotopy coherent diagram
`G` on the cube, the inclusion of the space of `G` at the vertex `(0, …, 0)` is a homeomorphism
onto the part of the realisation of `G` over the set of this vertex alone, and it sends the
base point to the base point. -/
theorem exists_homeomorph_restrictHocolim_zero (G : HomotopyCoherentDiagram X base)
    (hS : IsConvex ({⟨fun _ => false⟩} : Set (Cube n))) :
    ∃ e : X ⟨fun _ => false⟩ ≃ₜ (restrictHocolim G {⟨fun _ => false⟩} hS).right,
      e (base ⟨fun _ => false⟩) = (restrictHocolim G {⟨fun _ => false⟩} hS).pt ∧
      ∀ a, e a = Hocolim.mk (extend (G.restrict {⟨fun _ => false⟩} hS))
        (Quiver.Path.nil : Quiver.Path (vertex ⟨fun _ => false⟩) (vertex ⟨fun _ => false⟩))
        (fun j => j.elim0) ⟨a, Or.inl rfl⟩ := by
  have hX : ∀ c : CubePlus n, c ≠ vertex ⟨fun _ => false⟩ →
      Subsingleton (Space (RestrictSpace X base {⟨fun _ => false⟩}) c) := by
    intro c hc
    cases c with
    | vertex w =>
      exact RestrictSpace.subsingleton_of_notMem (X := X) (base := base)
        (S := {⟨fun _ => false⟩}) (c := w) fun h => hc (congrArg vertex h)
    | star => exact inferInstanceAs (Subsingleton PUnit)
  obtain ⟨e, he, hmk⟩ := Hocolim.exists_homeomorph_of_forall_eqToHom
    (extend (G.restrict {⟨fun _ => false⟩} hS)) (x₀ := vertex ⟨fun _ => false⟩)
    exists_eq_eqToHom_of_zeroVertex hX
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : X (Cube.mk fun _ => false) ≃ₜ
      Space (RestrictSpace X base ({Cube.mk fun _ => false} : Set (Cube n)))
        (vertex (Cube.mk fun _ => false)),
      ∀ a, e₀ a = ⟨a, Or.inl rfl⟩ :=
    ⟨(RestrictSpace.homeomorphOfMem (X := X) (base := base)
      (S := ({Cube.mk fun _ => false} : Set (Cube n))) (c := Cube.mk fun _ => false) rfl).symm,
      fun _ => rfl⟩
  refine ⟨e₀.trans e, ?_, fun a => ?_⟩
  · rw [Homeomorph.trans_apply, he₀]
    exact he
  · rw [Homeomorph.trans_apply, he₀]
    exact hmk _

variable {X' : Cube n → Type w} [∀ v, TopologicalSpace (X' v)] {base' : ∀ v, X' v}
  {G : HomotopyCoherentDiagram X base} {G' : HomotopyCoherentDiagram X' base'}

/-- The map of the parts of two realisations over the vertex `(0, …, 0)` induced by a family of
maps of the spaces, on the points of the space at that vertex: it is the map of the spaces at
the vertex. -/
theorem restrictHocolimOfStrictMap_mk_nil_zero
    (φ : StrictMapOn ({⟨fun _ => false⟩} : Set (Cube n)) G G')
    (hS : IsConvex ({⟨fun _ => false⟩} : Set (Cube n))) (a : X ⟨fun _ => false⟩) :
    restrictHocolimOfStrictMap φ hS (Hocolim.mk (extend (G.restrict {⟨fun _ => false⟩} hS))
        (Quiver.Path.nil : Quiver.Path (vertex ⟨fun _ => false⟩) (vertex ⟨fun _ => false⟩))
        (fun j => j.elim0) ⟨a, Or.inl rfl⟩) =
      Hocolim.mk (extend (G'.restrict {⟨fun _ => false⟩} hS))
        (Quiver.Path.nil : Quiver.Path (vertex ⟨fun _ => false⟩) (vertex ⟨fun _ => false⟩))
        (fun j => j.elim0) ⟨φ.toFun ⟨fun _ => false⟩ a, Or.inl rfl⟩ :=
  Hocolim.map_mk _ _ _ _

/-- **The induced map of the parts over the vertex `(0, …, 0)`.**  Under the identifications of
the parts of two realisations over the vertex `(0, …, 0)` with the spaces at that vertex, the
map induced by a family of maps of the spaces is the map of the spaces at the vertex. -/
theorem restrictHocolimOfStrictMap_zero
    (φ : StrictMapOn ({⟨fun _ => false⟩} : Set (Cube n)) G G')
    (hS : IsConvex ({⟨fun _ => false⟩} : Set (Cube n)))
    {e : X ⟨fun _ => false⟩ ≃ₜ (restrictHocolim G {⟨fun _ => false⟩} hS).right}
    {e' : X' ⟨fun _ => false⟩ ≃ₜ (restrictHocolim G' {⟨fun _ => false⟩} hS).right}
    (he : ∀ a, e a = Hocolim.mk (extend (G.restrict {⟨fun _ => false⟩} hS))
      (Quiver.Path.nil : Quiver.Path (vertex ⟨fun _ => false⟩) (vertex ⟨fun _ => false⟩))
      (fun j => j.elim0) ⟨a, Or.inl rfl⟩)
    (he' : ∀ a, e' a = Hocolim.mk (extend (G'.restrict {⟨fun _ => false⟩} hS))
      (Quiver.Path.nil : Quiver.Path (vertex ⟨fun _ => false⟩) (vertex ⟨fun _ => false⟩))
      (fun j => j.elim0) ⟨a, Or.inl rfl⟩)
    (a : X ⟨fun _ => false⟩) :
    restrictHocolimOfStrictMap φ hS (e a) = e' (φ.toFun ⟨fun _ => false⟩ a) := by
  rw [he, he', restrictHocolimOfStrictMap_mk_nil_zero]

end CubePlus

end Burnside
