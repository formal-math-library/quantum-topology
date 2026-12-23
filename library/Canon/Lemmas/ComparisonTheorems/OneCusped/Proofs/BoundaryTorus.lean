/-
One boundary torus and one torus cusp.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Topology.GraphCoverEuler
import Canon.Bridge.Proofs.TuraevViro.CuspEuler
import Canon.Lemmas.ComparisonTheorems.OneCusped.Boundary
import Canon.Lemmas.FurtherTheory.KnotResurgence.MeridianPeripheral
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.TorusHomeomorph
import Canon.ThreeDIndex.Invariance.Proofs.Peripheral.ImageClass

/-!
# One boundary torus, one cusp

The boundary of a space with an oriented ideal triangulation has the Euler characteristic `2e - 2t`,
for `e` edges and `t` tetrahedra.  It is a torus exactly when all vertices of the tetrahedra are
glued into one class and there are as many edges as tetrahedra.

## Main results

* `ComparisonTheorems.OneCusped.hasEulerChar_boundary`: the Euler characteristic of the boundary.
* `ComparisonTheorems.OneCusped.isOneCusped_iff_nonempty_homeomorph`: torus boundary and one cusp.
-/

open Set Function TuraevViro TuraevViro.GluedTetrahedra SpineCalculus

namespace ComparisonTheorems.OneCusped

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **The Euler characteristic of the boundary** is twice the number of edges less twice the number
of tetrahedra. -/
theorem hasEulerChar_boundary (hT : T.IsOrientedIdeal) :
    Canon.HasEulerChar (TopManifold.boundary 3 M)
      (2 * Fintype.card T.Edge - 2 * Fintype.card T.Tet) := by
  classical
  set G := T.toOtherGluing
  have hM := isTopologicalManifold hT
  have hσ := T.isSigned_one hT.2
  let e : G.GluedSpace ≃ₜ M := T.otherSpaceHomeomorph.symm.trans T.homeo
  have := hM.t2Space
  have : T2Space G.GluedSpace := e.isEmbedding.t2Space
  have hb : e '' G.truncationTriangles = TopManifold.boundary 3 M := by
    rw [hM.boundary_eq_other, ← G.image_truncationTriangles_eq_manifoldBoundary e hM.toOther]
  -- the surfaces at the vertices are open and closed in the boundary
  let A (c : G.Vertex) : Set G.truncationTriangles := Subtype.val ⁻¹' G.cuspSurface c
  have hdisj : Pairwise (Disjoint on A) := fun c d hcd => disjoint_left.2 fun x hc hd => by
    obtain ⟨p, hp⟩ := Quot.exists_rep x.1
    obtain ⟨a, hca, ha⟩ : G.OnCusp c p := by
      have : x.1 ∈ G.cuspSurface c := hc
      rwa [← hp] at this
    obtain ⟨b, hdb, hb⟩ : G.OnCusp d p := by
      have : x.1 ∈ G.cuspSurface d := hd
      rwa [← hp] at this
    exact hcd (hca.symm.trans (Canon.TetrahedralGluing.eq_of_eq_two_thirds p ha hb ▸ hdb))
  have hcov : ⋃ c, A c = univ := eq_univ_of_forall fun ⟨x, p, hp, v, hv, hpv⟩ =>
    mem_iUnion.2 ⟨G.vertex p.1.1 v, by subst hp; exact ⟨v, rfl, hpv⟩⟩
  have hclosed (c) : IsClosed (A c) := (G.isClosed_cuspSurface c).preimage continuous_subtype_val
  have hopen (c) : IsOpen (A c) := by
    rw [← isClosed_compl_iff, show (A c)ᶜ = ⋃ d : {d // d ≠ c}, A d from ?_]
    · exact isClosed_iUnion_of_finite fun d => hclosed d
    ext x
    obtain ⟨d, hd⟩ := mem_iUnion.1 (hcov.superset (mem_univ x))
    refine ⟨fun hx => mem_iUnion.2 ⟨⟨d, fun h => hx (h ▸ hd)⟩, hd⟩, fun hx hc => ?_⟩
    obtain ⟨d, hd⟩ := mem_iUnion.1 hx
    exact disjoint_left.1 (hdisj d.2) hd hc
  have : Fintype G.Vertex := Fintype.ofFinite _
  have fibres {X : Type} [Finite X] (f : X → G.Vertex) :
      ∑ c, Nat.card {x // f x = c} = Nat.card X := by
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv f)]
  choose χ hχ hcount using fun c => G.hasEulerChar_cuspSurface (c := c)
  have hsum := Canon.HasEulerChar.biUnion_finset Finset.univ (fun c _ => hopen c)
    (fun c _ d _ h => hdisj h) fun c _ => (hχ c).of_homeomorph ((Homeomorph.setCongr (by
      rw [Subtype.image_preimage_coe, inter_eq_right.2
        (Canon.TetrahedralGluing.cuspSurface_subset fun t v _ => hT.1 t v)])).trans
      (Topology.IsEmbedding.subtypeVal.homeomorphImage (A c)).symm)
  have hall : (⋃ c ∈ Finset.univ, A c : Set G.truncationTriangles) = univ := by simpa using hcov
  have hχsum := hsum.of_homeomorph ((Homeomorph.setCongr hall).trans ((Homeomorph.Set.univ _).trans
    ((e.image G.truncationTriangles).trans (Homeomorph.setCongr hb))))
  -- counting the ends of the edges and the corners of the tetrahedra
  have hends : ∑ c, Nat.card (G.CuspFlagClass c {2}) = 2 * Fintype.card T.Edge := by
    have : Finite (G.Cell {2, 3}) := Finite.of_equiv _ (G.edgeEndEquiv hσ).symm
    simp only [Canon.TetrahedralGluing.card_cuspFlagClass_two]
    rw [fibres, Nat.card_congr (G.edgeEndEquiv hσ), Nat.card_prod,
      ← Nat.card_congr T.otherEdgeEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_bool, mul_comm]
  have hcorners : ∑ c, Nat.card {x : G.Tetrahedron × Fin 4 // G.vertex x.1 x.2 = c} =
      4 * Fintype.card T.Tet := by
    have : Finite G.Tetrahedron := inferInstanceAs (Finite T.Tet)
    rw [fibres fun x : G.Tetrahedron × Fin 4 => G.vertex x.1 x.2, Nat.card_prod,
      Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin, mul_comm]
    exact congrArg (4 * ·) (Nat.card_eq_fintype_card (α := T.Tet))
  have h := Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) => hcount c
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have hends' : (∑ c, (Nat.card (G.CuspFlagClass c {2}) : ℤ)) = 2 * Fintype.card T.Edge := by
    exact_mod_cast hends
  have hcorners' : (∑ c, (Nat.card {x : G.Tetrahedron × Fin 4 // G.vertex x.1 x.2 = c} : ℤ)) =
      4 * Fintype.card T.Tet := by
    exact_mod_cast hcorners
  rw [hends', hcorners'] at h
  convert hχsum using 1
  linarith

/-- **One boundary torus means one torus cusp**: an oriented ideal triangulation is one-cusped
exactly when the boundary of the manifold is a torus. -/
theorem isOneCusped_iff_nonempty_homeomorph (hT : T.IsOrientedIdeal) :
    T.IsOneCusped ↔ Nonempty (TopManifold.boundary 3 M ≃ₜ Circle × Circle) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_eqvGen_of_isOneCusped h
    obtain ⟨e⟩ := Peripheral.nonempty_homeomorph_cuspTorus
      (FurtherTheory.KnotResurgence.isTorusCusped_of_isOneCusped h) (T.cuspAt x.1 x.2)
    exact ⟨(Homeomorph.setCongr (cuspTorus_eq_boundary hT hx).symm).trans e⟩
  · rintro ⟨e⟩
    have hconn : IsConnected (TopManifold.boundary 3 M) :=
      isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)
    obtain ⟨x, hx⟩ := (isConnected_boundary_iff hT).1 hconn
    have h := (hasEulerChar_boundary hT).unique
      (Canon.hasEulerChar_circle_prod_circle.of_homeomorph e.symm)
    exact isOneCusped_of_eqvGen hT hx (by omega)

end ComparisonTheorems.OneCusped
