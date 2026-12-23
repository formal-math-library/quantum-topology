import Canon.Export.Knot.ExistsHomeomorphKnotExterior.Statements
import Canon.Bridge.Proofs.Export.Knot.CollaredTube
import Canon.Lemmas.Export.Knot.TorusInversion
import Canon.Bridge.Proofs.Knot.TubeExterior

/-!
# Uniqueness of Seifert-framed tubes: proof

The restriction of an oriented neighbourhood to the closed solid torus is a tube of the older
part of the library, orientation preserving and Seifert framed, whose uniqueness theorem gives the two
homeomorphisms.
-/

noncomputable section

open Set Topology Metric

namespace Export

-- The lemma files bring further paths to the commutative normed ring of the complex numbers; they
-- get low priority so that the type below is the same term as in the statement.
attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

open Canon in
/-- The restriction of an oriented neighbourhood to the closed solid torus is a tube of the core
and, when its parallel circle is a longitude, one that the older part of the library calls orientation
preserving and Seifert framed. -/
theorem neighbourhood_preferred {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : Knot.IsOrientedNeighbourhood k ν)
    (hS : ∀ h : Knot.IsTube (Set.range k)
        fun x : Circle × closedBall (0 : ℂ) 1 => ν (x.1, (x.2 : ℂ)),
      FundamentalGroup.RepresentsLoop (h.longitude (1, 1))
        (h.boundaryTorus.comp ⟨fun z : Circle => (z, 1), by fun_prop⟩)) :
    let τ : SolidTorus → SphereThree := fun x => ν (x.1, (x.2 : ℂ))
    Canon.IsTube τ ∧ IsOrientationPreservingTube τ ∧ IsSeifertFramed τ ∧
      tubeCore τ = Set.range k := by
  intro τ
  have hc : Canon.IsTube τ := ⟨ν, hν.isOpenEmbedding, fun _ => rfl⟩
  have hcore : tubeCore τ = Set.range k := by
    rw [tubeCore]
    exact congrArg Set.range (funext fun z => hν.core z)
  have ht : Knot.IsTube (Set.range k) τ := by
    refine ⟨hc.isEmbedding, ?_, ?_⟩
    · rw [← hcore, Knot.tubeCore_eq_image]
    · refine mem_nhdsSet_iff_forall.2 ?_
      rintro _ ⟨z, rfl⟩
      refine Filter.mem_of_superset ((hν.isOpenEmbedding.isOpenMap _ (isOpen_lt
        continuous_snd.norm (continuous_const (y := (1 : ℝ))))).mem_nhds
          ⟨(z, 0), by simp, hν.core z⟩) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩), rfl⟩
  have hor : Knot.PreservesOrientation τ := hν.preservesOrientation
  refine ⟨hc, hc.isOrientationPreservingTube_of_isTopologicalTube
    (Knot.isTopologicalTube_of_preservesOrientation ht.1 hor),
    hc.isSeifertFramed_of_parallel ht ?_, hcore⟩
  have hq : FundamentalGroup.circleClass
      (ht.boundaryTorus.comp ⟨fun z : Circle => (z, 1), by fun_prop⟩) = ht.parallel (1, 1) :=
    congrArg (fun γ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (Path.ext (funext fun t => Subtype.ext (congrArg τ (Prod.ext (one_mul _).symm rfl))))
  have hconj : IsConj (FundamentalGroup.circleClass
      (ht.boundaryTorus.comp ⟨fun z : Circle => (z, 1), by fun_prop⟩)) (ht.longitude (1, 1)) :=
    (FundamentalGroup.representsLoop_circleClass _).isConj (hS ht)
  refine ((congrArg Abelianization.of hq).symm.trans (isConj_iff_eq.1 (Abelianization.of.map_isConj hconj))).trans ?_
  unfold Knot.IsTube.longitude
  split
  · exact Classical.choose_spec (ExistsUnique.exists (by assumption))
  · exact map_one _

/-- Two orientation-preserving Seifert-framed tubular neighbourhoods of one knot in the 3-sphere
have exteriors that are homeomorphic by a map that keeps every slope of the boundary torus.

Route: uniqueness of tubular neighbourhoods (Rolfsen, Burde–Zieschang) is the older theorem
`Canon.exists_homeomorph_knotExterior_eq`, whose torus map is the identity or the inversion of
both factors. The translation of the hypotheses is
`Canon.IsTube.isOrientationPreservingTube_of_isTopologicalTube`,
`Knot.isTopologicalTube_of_preservesOrientation` and `Canon.IsTube.isSeifertFramed_of_parallel`;
that inversion keeps every slope is `Export.isCurveOfSlope_inv_image`. -/
theorem exists_homeomorph_knotExterior_proved
    {k k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {ν ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : Knot.IsOrientedNeighbourhood k ν) (hν' : Knot.IsOrientedNeighbourhood k' ν')
    (hcore : Set.range k' = Set.range k)
    (hS : ∀ h : Knot.IsTube (Set.range k)
        fun x : Circle × closedBall (0 : ℂ) 1 => ν (x.1, (x.2 : ℂ)),
      FundamentalGroup.RepresentsLoop (h.longitude (1, 1))
        (h.boundaryTorus.comp ⟨fun z : Circle => (z, 1), by fun_prop⟩))
    (hS' : ∀ h : Knot.IsTube (Set.range k')
        fun x : Circle × closedBall (0 : ℂ) 1 => ν' (x.1, (x.2 : ℂ)),
      FundamentalGroup.RepresentsLoop (h.longitude (1, 1))
        (h.boundaryTorus.comp ⟨fun z : Circle => (z, 1), by fun_prop⟩)) :
    ∃ (e : Knot.neighbourhoodExterior ν ≃ₜ Knot.neighbourhoodExterior ν')
      (ψ : Circle × Circle ≃ₜ Circle × Circle),
      (∀ (p q : ℤ), IsCoprime p q →
        ∀ α : FundamentalGroup (Circle × Circle) (1, 1),
          FundamentalGroup.RepresentsLoop α
              ⟨fun z : Circle => (z ^ q, z ^ p), (continuous_zpow q).prodMk (continuous_zpow p)⟩ →
            ∀ C : Set (Circle × Circle), Manifold3.IsCurveOfSlope α C →
              Manifold3.IsCurveOfSlope α (ψ '' C)) ∧
      ∀ (t : Circle × Circle) (h : ν (t.1, (t.2 : ℂ)) ∈ Knot.neighbourhoodExterior ν),
        (e ⟨ν (t.1, (t.2 : ℂ)), h⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          ν' ((ψ t).1, ((ψ t).2 : ℂ)) := by
  obtain ⟨hc, ho, hs, hk⟩ := neighbourhood_preferred hν hS
  obtain ⟨hc', ho', hs', hk'⟩ := neighbourhood_preferred hν' hS'
  obtain ⟨e, ψ, hψ, he⟩ := Canon.exists_homeomorph_knotExterior_eq hc hc' ho ho' hs hs'
    (hk'.trans (hcore.trans hk.symm))
  have hext : ∀ f : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Canon.knotExterior (fun x : Canon.SolidTorus => f (x.1, (x.2 : ℂ))) =
        Knot.neighbourhoodExterior f := fun f => by
    simp only [Canon.knotExterior, Canon.tubeExterior, iUnion_const, Knot.neighbourhoodExterior]
    refine congrArg compl (Subset.antisymm ?_ ?_)
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, (p.2 : ℂ)), hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩), hp, rfl⟩
  refine ⟨(Homeomorph.setCongr (hext ν).symm).trans (e.trans (Homeomorph.setCongr (hext ν'))), ψ,
    fun p q _ α _ C hC => ?_, fun t _ => (congrArg Subtype.val (he t)).symm⟩
  rcases hψ with rfl | rfl
  · simpa using hC
  · exact isCurveOfSlope_inv_image hC

end Export
end
