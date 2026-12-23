/-
The piecewise linear homeomorphism of two triangulations of a bordism with the same ends.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.BordismUniqueness
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.RelativeChain
import Canon.Lemmas.Manifold.ElimCollar
import Canon.Lemmas.Manifold.Orientation.InteriorClass
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.PushedMap
import Canon.Other.Proofs.Manifold.Triangulation.SingularPL

/-!
# Two triangulations of a bordism with the same ends

Two triangulations of a 3-dimensional bordism, topological ones, that carry the same triangulation
of the boundary as a full subcomplex are piecewise linearly homeomorphic by a map which is the
identity there and, as a map of the bordism, homotopic to the identity through maps keeping the
boundary.

## Main results

* `FieldTheoryResults.Orbifold.exists_plHomeomorph_of_ends`: the homeomorphism.
-/

open Set Function Manifold AbstractSimplicialComplex TriangulationB DefectTQFT
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {Q : TriangulationB (X.carrier ⊕ Y.carrier)} {T S : TriangulationB W.carrier}
  {ι : Fin Q.numVertices → Fin T.numVertices} {κ : Fin Q.numVertices → Fin S.numVertices}

/-- The collar of both ends over the unit interval. -/
theorem exists_unitCollar (W : BordismB X Y) :
    ∃ c : C((X.carrier ⊕ Y.carrier) × I, W.carrier), Injective c ∧
      IsOpen (c '' {p | p.2 < 1}) ∧ c '' {p | p.2 = 0} = (𝓡∂ (2 + 1)).boundary W.carrier := by
  set e := DefectTQFT.elimCollar W.inCollar W.outCollar
  have he : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ e :=
    isLocalDiffeomorph_elimCollar W.isLocalDiffeomorph_inCollar W.isLocalDiffeomorph_outCollar
  have hmk : ∀ t : I, halfLineCoord (halfLineMk (t : ℝ)) = (t : ℝ) := fun t =>
    halfLineCoord_mk_of_nonneg t.2.1
  refine ⟨⟨fun p => e (halfLineMk (p.2 : ℝ), p.1), he.contMDiff.continuous.comp
    ((continuous_halfLineMk.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_fst)⟩, fun p q h => ?_, ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (injective_endsCollar W h)
    have h₁' := congrArg halfLineCoord h₁
    rw [hmk, hmk] at h₁'
    exact Prod.ext h₂ (Subtype.ext h₁')
  · convert he.isLocalHomeomorph.isOpenMap _ (isOpen_Iio.preimage
      (continuous_halfLineCoord.comp continuous_fst) :
      IsOpen {q : EuclideanHalfSpace 1 × (X.carrier ⊕ Y.carrier) | halfLineCoord q.1 < 1}) using 1
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, show halfLineCoord (halfLineMk (p.2 : ℝ)) < 1 by rw [hmk]; exact hp, rfl⟩
    · rintro _ ⟨⟨t, z⟩, ht, rfl⟩
      refine ⟨(z, ⟨halfLineCoord t, halfLineCoord_nonneg t, le_of_lt ht⟩), ht, ?_⟩
      exact congrArg (fun s => e (s, z)) (halfLineMk_coord t)
  · rw [boundary_eq_endsCollar W]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨_, show halfLineCoord (halfLineMk (p.2 : ℝ)) = 0 from ?_, rfl⟩
      rw [hmk, show p.2 = 0 from hp]
      rfl
    · rintro _ ⟨⟨t, z⟩, ht, rfl⟩
      refine ⟨(z, 0), rfl, congrArg (fun s => e (s, z)) ?_⟩
      rw [← halfLineMk_coord t, show halfLineCoord t = 0 from ht]
      rfl

/-- Two triangulations carrying one triangulation of the boundary agree on it. -/
theorem exists_boundaryMatch (hι : Injective ι) (hκ : Injective κ)
    (hfull : ∀ s, s.image ι ∈ T.faces ↔ s ∈ Q.faces)
    (hfull' : ∀ s, s.image κ ∈ S.faces ↔ s ∈ Q.faces)
    (happly : ∀ (y : Q.complex.stdRealization) (z : T.complex.stdRealization),
      (∀ v, (z : Fin T.numVertices → ℝ) (ι v) = (y : Fin Q.numVertices → ℝ) v) →
        T.toHomeomorph z =
          Manifold.elimCollar W.inCollar W.outCollar (halfLineMk 0, Q.toHomeomorph y))
    (happly' : ∀ (y : Q.complex.stdRealization) (z : S.complex.stdRealization),
      (∀ v, (z : Fin S.numVertices → ℝ) (κ v) = (y : Fin Q.numVertices → ℝ) v) →
        S.toHomeomorph z =
          Manifold.elimCollar W.inCollar W.outCollar (halfLineMk 0, Q.toHomeomorph y)) :
    Nonempty (BoundaryMatch T S ((𝓡∂ (2 + 1)).boundary W.carrier)) := by
  have hmem : ∀ {R : TriangulationB W.carrier} {j : Fin Q.numVertices → Fin R.numVertices},
      IsBoundaryVertexSet (m := 2) R (Finset.univ.image j) → ∀ y : R.complex.stdRealization,
      R.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔
        ∀ i, (y : Fin R.numVertices → ℝ) i ≠ 0 → i ∈ range j := fun {R j} h y => by
    refine (h y).trans (forall₂_congr fun i _ => ?_)
    simp
  exact ⟨{
    card := Q.numVertices
    left := ⟨ι, hι⟩
    right := ⟨κ, hκ⟩
    mem_iff := fun s => (hfull s).trans (hfull' s).symm
    mem_left := hmem (isBoundaryVertexSet_range (boundary_eq_endsCollar W) hι hfull happly)
    mem_right := hmem (isBoundaryVertexSet_range (boundary_eq_endsCollar W) hκ hfull' happly')
    apply_eq := fun y z hy _ h => by
      obtain ⟨w, hw, hwy⟩ := exists_eq_extend (S := Q.complex) (U := T.complex) hι hfull y.2 hy
      refine (happly ⟨w, hw⟩ y fun v => ?_).trans
        (happly' ⟨w, hw⟩ z fun v => (h v).symm.trans ?_).symm
      all_goals exact hwy ▸ hι.extend_apply _ _ v }⟩

/-- **The comparison in a bordism.**  Triangulations with one triangulation of the boundary are
piecewise linearly homeomorphic, the identity on the boundary, homotopic to the identity through
maps keeping the boundary. -/
theorem exists_plHomeomorph_of_ends [Nonempty W.carrier]
    (D : BoundaryMatch T S ((𝓡∂ (2 + 1)).boundary W.carrier)) :
    ∃ (g : Canon.PLHomeomorph T.complex S.complex)
      (cc : C(T.complex.stdRealization, S.complex.stdRealization)),
      (∀ y, (cc y : Fin S.numVertices → ℝ) = g.toFun y.1) ∧
        (∀ y, T.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary W.carrier →
          S.toHomeomorph (cc y) = T.toHomeomorph y) ∧
        (T.toHomeomorph : C(T.complex.stdRealization, W.carrier)).HomotopicWith
          ((S.toHomeomorph : C(S.complex.stdRealization, W.carrier)).comp cc)
          fun f => ∀ y, T.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary W.carrier →
            f y ∈ (𝓡∂ (2 + 1)).boundary W.carrier := by
  let : ChartedSpace (EuclideanHalfSpace 3) W.carrier := W.chartedSpace
  have : IsManifold (𝓡∂ 3) 1 W.carrier :=
    have : IsManifold (𝓡∂ 3) ∞ W.carrier := W.isManifold
    IsManifold.of_le (n := ∞) (by simp)
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {v : EuclideanSpace ℝ (Fin 3) // 0 ≤ v 0})
  have : SecondCountableTopology W.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W.carrier
  obtain ⟨μ⟩ := Manifold3.nonempty_rOrientation_compl_boundary (N := W.carrier) ⟨W.orientation⟩
  obtain ⟨c, hc, hopen, hc0⟩ := exists_unitCollar W
  obtain ⟨q, cq, hq, hcq, hfix, hH⟩ := exists_plMap
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
    Canon.manifoldBoundary_eq_boundary.symm μ D hc hopen hc0
  set K := (⟨T.numVertices, T.complex, T.toHomeomorph⟩ :
    Canon.Triangulation W.carrier).geometricComplex
  have hK : K.space = T.complex.stdRealization := Canon.Triangulation.space_geometricComplex _
  obtain ⟨r, hr, hinv⟩ := Canon.Ends.exists_symm_space (L := K)
    (Canon.Triangulation.finite_faces_geometricComplex _) (f := q) (by rw [hK]; exact hq)
  rw [hK] at hr hinv
  refine ⟨⟨q, r, hq.bijOn.mapsTo, hr.bijOn.mapsTo, hinv.1, hinv.2, hq.isPiecewiseAffineOn,
    hr.isPiecewiseAffineOn⟩, cq, hcq, fun y hy => ?_, hH⟩
  rw [hfix y hy, S.toHomeomorph.apply_symm_apply]

end FieldTheoryResults.Orbifold

end
