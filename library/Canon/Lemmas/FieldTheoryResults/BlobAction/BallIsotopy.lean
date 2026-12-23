/-
Homeomorphisms of a ball that fix the boundary act trivially modulo local relations.
-/
import Canon.BlobComplex.Action
import Canon.ChainFactorization.HomeoRelBoundary
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Lemmas.TopManifold.Boundary

/-!
# Balls: isotopy to the identity

By the Alexander trick a homeomorphism of a ball that fixes the boundary is isotopic to the
identity relative to the boundary, so it moves a field within its class modulo local relations.

## Main results

* `FieldTheoryResults.BlobAction.isIsotopicRelBoundary_of_isBall`.
* `FieldTheoryResults.BlobAction.mapLinear_sub_self_mem_rel`.
-/

open BlobComplex BlobComplex.SystemOfFields ChainFactorization

universe w

noncomputable section

namespace FieldTheoryResults.BlobAction

variable {n : ℕ}

/-- The Alexander trick: a homeomorphism of a ball fixing the boundary is isotopic to the identity
relative to the boundary. -/
theorem isIsotopicRelBoundary_of_isBall {X : Manifold (n + 1)} (hX : X.IsBall)
    (f : homeoRelBoundary X) : IsIsotopicRelBoundary f.1 := by
  obtain ⟨ψ⟩ := hX
  have hbd : ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 → ψ.symm x ∈ X.boundarySet := fun x hx => by
    show ψ.symm x ∈ TopManifold.boundary (n + 1) X
    rw [← TopManifold.image_boundary ψ.symm, TopManifold.boundary_closedBall]
    exact ⟨x, hx, rfl⟩
  obtain ⟨F, h0, h1, hF, hS⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one
    ((ψ.symm.trans f.1).trans ψ) (fun x hx => by
      show ψ (f.1 (ψ.symm x)) = x
      rw [f.2 _ (hbd x hx), ψ.apply_symm_apply])
  refine ⟨⟨fun p => ψ.symm (F (p.1, ψ p.2)), by fun_prop⟩, fun t => ?_, fun x => ?_, fun x => ?_,
    fun t x => ?_⟩
  · exact ψ.symm.isHomeomorph.comp ((hF t).comp ψ.isHomeomorph)
  · show ψ.symm (F (0, ψ x)) = x
    rw [h0, ψ.symm_apply_apply]
  · show ψ.symm (F (1, ψ x)) = f.1 x
    rw [h1]
    show ψ.symm (ψ (f.1 (ψ.symm (ψ x)))) = _
    rw [ψ.symm_apply_apply, ψ.symm_apply_apply]
  · show ψ.symm (F (t, ψ x.1)) = x.1
    have hx : ‖(ψ x.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
      have : ψ x.1 ∈ ψ '' TopManifold.boundary (n + 1) X := ⟨x.1, x.2, rfl⟩
      rw [TopManifold.image_boundary ψ,
        TopManifold.boundary_closedBall] at this
      exact this
    rw [hS t _ hx, ψ.symm_apply_apply]

variable {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K]

/-- A homeomorphism fixing the boundary keeps the boundary value of a field. -/
theorem bd_map_homeoRelBoundary {X : Manifold (n + 1)} (f : homeoRelBoundary X) (x : S.Field X) :
    S.bd (S.map f.1 x) = S.bd x := by
  rw [S.bd_map, S.map_boundaryMap_eq_self _ f.2]

/-- On a ball a homeomorphism fixing the boundary moves a field by a local relation. -/
theorem single_map_sub_single_mem_rel (U : S.LocalRelations K) {X : Manifold (n + 1)}
    (hX : X.IsBall) (f : homeoRelBoundary X) (x : S.Field X) :
    Finsupp.single (S.map f.1 x) 1 - Finsupp.single x 1 ∈ U.rel X hX (S.bd x) := by
  rw [← neg_sub]
  exact neg_mem (U.sub_mem_of_extendedIsotopic X hX x (S.map f.1 x)
    (Relation.EqvGen.rel _ _ ⟨(bd_map_homeoRelBoundary f x).symm,
      Or.inl ⟨f.1, isIsotopicRelBoundary_of_isBall hX f, rfl⟩⟩))

/-- On a ball a homeomorphism fixing the boundary moves a combination of fields with one boundary
value by a local relation. -/
theorem mapLinear_sub_self_mem_rel (U : S.LocalRelations K) {X : Manifold (n + 1)}
    (hX : X.IsBall) (f : homeoRelBoundary X) {c : S.Field X.boundary} {u : S.LinearFields K X}
    (hu : u ∈ S.withBoundary K X c) :
    S.mapLinear K f.1 u - u ∈ U.rel X hX c := by
  rw [← Finsupp.sum_single u, map_finsuppSum, ← Finsupp.sum_sub]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hc : S.bd x = c := hu hx
  subst hc
  show S.mapLinear K f.1 (Finsupp.single x (u x)) - Finsupp.single x (u x) ∈ _
  rw [show S.mapLinear K f.1 (Finsupp.single x (u x)) = Finsupp.single (S.map f.1 x) (u x) from
    Finsupp.mapDomain_single, ← mul_one (u x), ← smul_eq_mul, ← Finsupp.smul_single,
    ← Finsupp.smul_single, ← smul_sub]
  exact Submodule.smul_mem _ _ (single_map_sub_single_mem_rel U hX f x)

end FieldTheoryResults.BlobAction

end
