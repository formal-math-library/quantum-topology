/-
The action of a principal bundle in the dimensions zero and one.
-/
import Canon.FiniteGauge.CharClass
import Canon.Lemmas.FiniteGauge.ColouringExistence
import Canon.Lemmas.FiniteGauge.Evaluation
import Canon.Lemmas.GroupCohomology.Cocycle
import Canon.Lemmas.GroupCohomology.TuplePrism
import Canon.Lemmas.Triangulation.LowDimension

/-!
# The action of a principal bundle in the dimensions zero and one

The action `FiniteGauge.PrincipalBundleB.action` is defined in every dimension.  Here are its
values in the two lowest ones.

* `FiniteGauge.PrincipalBundleB.action_zero`: in dimension zero the action, for the constant
  `c`, is the product of the factors `c ^ ε` over the vertices with their signs `ε`.
* `FiniteGauge.PrincipalBundleB.action_punit`: over a point it is `c ^ ε`.
* `FiniteGauge.PrincipalBundleB.action_monoidHom`: in dimension one the action, for a
  homomorphism `χ` to the circle, is the product over the edges of `χ` at the transports along
  the edges, raised to their signs.
* `FiniteGauge.PrincipalBundleB.exists_action_simplexBoundary_eq`: over the boundary of a
  triangle, a circle, every value `χ g` is the action of a bundle, one with holonomy `g`.
-/

universe u v

namespace FiniteGauge

namespace PrincipalBundleB

open TriangulationB AlgebraicTopology

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- Points can be chosen in the fibres of a principal bundle over the vertices of a
triangulation. -/
theorem nonempty_vertexPoints (P : PrincipalBundleB Γ X) (T : TriangulationB X) :
    Nonempty (∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :=
  ⟨fun _ => ⟨(P.isQuotientCoveringMap.surjective _).choose,
    (P.isQuotientCoveringMap.surjective _).choose_spec⟩⟩

/-- In dimension zero the action of a principal bundle, for a cochain of degree `0`, an element
`c` of the circle, is the product of the factors `c ^ ε` over the vertices of the triangulation
with their signs `ε`: the bundle plays no role. -/
theorem action_zero (P : PrincipalBundleB Γ X) (ω : (Fin 0 → Γ) → Circle) {T : TriangulationB X}
    (o : T.Orientation 0) :
    P.action ω (groupCohomology.isMulCocycleOf_one_degree_zero ω) o =
      ∏ s : T.Simplex 0, ω ![] ^ ((o.sign s : ℤˣ) : ℤ) := by
  obtain ⟨t⟩ := P.nonempty_vertexPoints T
  rw [action, charNumber, toMul_kronecker_charClass_fundamentalClass T o P
    (groupCohomology.isMulCocycleOf_one_degree_zero ω) t]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Subsingleton.elim (fun i : Fin 0 => P.colouring T t (s.edge i.castSucc i.succ
    Fin.castSucc_lt_succ)) ![]]

/-- Over a point whose vertex has the sign `ε`, the action of a principal bundle for the
constant `c` is `c ^ ε`. -/
theorem action_punit (P : PrincipalBundleB Γ PUnit.{u + 1}) (c : Circle) (ε : ℤˣ) :
    P.action (fun _ : Fin 0 → Γ => c) (groupCohomology.isMulCocycleOf_one_degree_zero _)
      (Orientation.ofSign punit.{u} fun _ => ε) = c ^ (ε : ℤ) := by
  rw [action_zero, Fintype.prod_eq_single punit.vertexSimplex
    fun s hs => absurd (punit.eq_vertexSimplex s) hs]
  rfl

/-- In dimension one the action of a principal bundle, for a homomorphism `χ` from the group to
the circle, is the product over the edges of the triangulation of the values of `χ` at the
transports along the edges, raised to the signs of the edges. -/
theorem action_monoidHom (P : PrincipalBundleB Γ X) (χ : Γ →* Circle) {T : TriangulationB X}
    (o : T.Orientation 1) (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    P.action (fun x : Fin 1 → Γ => χ (x 0)) (groupCohomology.isMulCocycleOf_monoidHom χ) o =
      ∏ s : T.Simplex 1,
        χ (P.colouring T t (s.edge 0 1 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ) :=
  toMul_kronecker_charClass_fundamentalClass T o P (groupCohomology.isMulCocycleOf_monoidHom χ) t

/-- Over the boundary of a triangle, a circle, with the orientation in which the edge omitting
the vertex `a` has the sign `(-1) ^ a`, every value `χ g` of a homomorphism `χ` from a finite
group to the circle is the action of a principal bundle: the bundle whose transport along the
edge from the vertex `1` to the vertex `2` is `g`, the other two being trivial. -/
theorem exists_action_simplexBoundary_eq [Finite Γ] (χ : Γ →* Circle) (g : Γ) :
    ∃ P : PrincipalBundleB Γ (AbstractSimplicialComplex.simplexBoundaryB 1).stdRealization,
      P.action (fun x : Fin 1 → Γ => χ (x 0)) (groupCohomology.isMulCocycleOf_monoidHom χ)
        (simplexBoundaryB.orientation 1) = χ g := by
  obtain ⟨P, t, h⟩ := exists_colouring_eq (TriangulationB.simplexBoundaryB 1)
    (simplexBoundaryB.edgeColouring g)
  refine ⟨P, ?_⟩
  rw [P.action_monoidHom χ _ t, h, ← (simplexBoundaryB.facetEquiv 1).prod_comp,
    Fin.prod_univ_three]
  simp only [simplexBoundaryB.facetEquiv_apply, simplexBoundaryB.edgeColouring_facet,
    simplexBoundaryB.orientation_sign_facet]
  simp

end PrincipalBundleB

end FiniteGauge
