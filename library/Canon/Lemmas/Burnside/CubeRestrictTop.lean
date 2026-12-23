/-
The cohomology of the whole realisation of a diagram on the cube, and of its part over one
vertex compared with the identity diagram.
-/
import Canon.Lemmas.Burnside.CubeConstantPair
import Canon.Lemmas.Burnside.CubeRestrictCohomology
import Canon.Lemmas.Burnside.CubeRestrictHomeomorph
import Canon.Lemmas.RelativeCohomology.Pointed

/-!
# The cohomology of the whole realisation and of the part over one vertex

Let `G` be a homotopy coherent diagram of pointed spaces on the cube category `2^n`.

* The part of the realisation of `G` over a set that contains every vertex is the whole
  realisation, so its cohomology is the cohomology of the homotopy colimit of the extension of
  `G` to `2^n_+`, relative to the base point.
* Over the set of one vertex `v` the maps of the morphisms to `v` are a strict map from `G` to
  the identity diagram of the space of `G` at `v`, and it is the identity at `v`.  Hence it
  induces a bijection of the cohomology of the parts over `{v}`.

## Main results

* `Burnside.CubePlus.nonempty_restrictCohomology_linearEquiv_of_forall_mem`: the cohomology of
  the part over all vertices is the cohomology of the realisation.
* `Burnside.CubePlus.bijective_restrictCohomologyOfStrictMap_coneStrictMapOn`: the part over one
  vertex has the cohomology of the same part of the identity diagram of the space at that
  vertex.
-/

universe w v u

open CategoryTheory HomotopyCoherentDiagram Topology AlgebraicTopology

namespace Burnside

namespace CubePlus

variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
  {n : ℕ} {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}

/-- **The cohomology of the part over all vertices.**  For a convex set `S` that contains every
vertex of the cube, the cohomology of the part of the realisation of `G` over `S` is isomorphic
to the cohomology of the homotopy colimit of the extension of `G` to `2^n_+`, relative to the
base point. -/
theorem nonempty_restrictCohomology_linearEquiv_of_forall_mem
    (G : HomotopyCoherentDiagram X base) (S : Set (Cube n)) (hS : IsConvex S)
    (h : ∀ v, v ∈ S) (q : ℕ) :
    Nonempty (restrictCohomology R M G S hS q ≃ₗ[R]
      relativeCohomology R (Hocolim (extend G)).right M {(Hocolim (extend G)).pt} q) := by
  obtain ⟨e, he⟩ := exists_homeomorph_restrictHocolim G G S hS (fun v _ => Homeomorph.refl _)
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun u hu => absurd (h u) hu)
  exact ⟨(LinearEquiv.ofBijective _
    (relativeCohomology.bijective_pointedMap_of_homeomorph R M q e he)).symm⟩

/-- **The part over one vertex and the identity diagram.**  For a vertex `v` of the cube, the
maps of the morphisms to `v`, a strict map on `{v}` from the diagram `G` to the identity diagram
of the space of `G` at `v`, induce a bijection from the cohomology of the part over `{v}` of the
realisation of the identity diagram to the cohomology of the part over `{v}` of the realisation
of `G`. -/
theorem bijective_restrictCohomologyOfStrictMap_coneStrictMapOn
    (G : HomotopyCoherentDiagram X base) (v : Cube n) (q : ℕ) :
    Function.Bijective (restrictCohomologyOfStrictMap R M
      (Cube.coneStrictMapOn G v {v} (Cube.isConvex_singleton v) fun _ _ _ hy _ _ => hy)
      (Cube.isConvex_singleton v) q) := by
  refine bijective_restrictCohomologyOfStrictMap R M _ (Cube.isConvex_singleton v)
    (fun c hc => Eq.rec (motive := fun w _ => X c ≃ₜ X w) (Homeomorph.refl (X c))
      (show c = v from hc)) (fun c hc a => ?_) q
  obtain rfl : c = v := hc
  exact Cube.coneFun_self G c a

end CubePlus

end Burnside
