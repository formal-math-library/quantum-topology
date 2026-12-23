/-
Integral homology spheres under surgery on graph claspers and under `Y_n`-equivalence.
-/
import Canon.Lemmas.Clasper.SurgeryHomology
import Canon.Lemmas.Clasper.YSurgery
import Canon.Manifold3.HomologySphere
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Manifold.ModelTopology

/-!
# `Y_n`-equivalence and integral homology spheres

Surgery on a connected allowable graph clasper does not change whether the first homology of a
closed 3-manifold is trivial
(`Clasper.GraphClasper.IsSurgeryResult.subsingleton_abelianization_iff`).  So the closed
connected 3-manifolds with trivial first homology, the integral homology spheres
`Manifold3.IsIntegralHomologySphere`, form a union of classes of `Y_n`-equivalence for every
`n`:

* `Clasper.GraphClasper.IsSurgeryResult.isIntegralHomologySphere_iff`,
  `Clasper.IsYSurgery.isIntegralHomologySphere_iff`,
  `Clasper.YEquivalent.isIntegralHomologySphere_iff`: the invariance;
* `Clasper.yEquivalent_iff_eqvGen_isIntegralHomologySphere`: a chain of `Y_n`-surgeries and
  diffeomorphisms between integral homology spheres passes through integral homology spheres;
* `Clasper.not_yEquivalent_of_homeomorph_circle_prod`: a closed oriented 3-manifold
  homeomorphic to `S¹ × S²` is not `Y_n`-equivalent to an integral homology sphere.
-/

open scoped Manifold ContDiff

namespace Clasper

namespace GraphClasper

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {γ : Set M}

/-- **Surgery on a connected allowable graph clasper preserves integral homology spheres.**
Let `G` be a connected allowable graph clasper in a compact oriented 3-manifold `M`, and let
`N` be a result of surgery on `G`.  Then `M` is an integral homology sphere if and only if `N`
is. -/
theorem IsSurgeryResult.isIntegralHomologySphere_iff [CompactSpace M] {G : GraphClasper oM γ}
    {oN : Manifold.Orientation (𝓡 3) N} (hc : IsConnected G.carrier) (ha : G.IsAllowable)
    (hr : G.IsSurgeryResult oN) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M ↔
      Manifold3.IsIntegralHomologySphere (𝓡 3) N := by
  obtain ⟨hT2, hcomp⟩ := hr.t2Space_and_compactSpace
  have := hcomp inferInstance
  have key : ∀ (_ : ConnectedSpace M) (_ : ConnectedSpace N),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M ↔
        Manifold3.IsIntegralHomologySphere (𝓡 3) N := by
    intro hMc hNc
    have hpM : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
    have hpN : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) N
    obtain ⟨x⟩ := hMc.toNonempty
    obtain ⟨y⟩ := hNc.toNonempty
    have h3 := hr.subsingleton_abelianization_iff hc ha x y
    exact ⟨fun hM => ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
        (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv y).mpr
          (h3.1 ((Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv x).mp
            hM.2.2.2.2.2))⟩,
      fun hN => ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
        (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv x).mpr
          (h3.2 ((Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv y).mp
            hN.2.2.2.2.2))⟩⟩
  constructor
  · intro hM
    exact (key hM.2.2.2.2.1 (hr.connectedSpace_iff.1 hM.2.2.2.2.1)).1 hM
  · intro hN
    exact (key (hr.connectedSpace_iff.2 hN.2.2.2.2.1) hN.2.2.2.2.1).2 hN

end GraphClasper

variable {n : ℕ} {P Q : BordismB.ClosedOrientedManifold 3}

/-- A `Y_n`-surgery leads from an integral homology sphere to an integral homology sphere, and
back. -/
theorem IsYSurgery.isIntegralHomologySphere_iff (h : IsYSurgery n P Q) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) P.carrier ↔
      Manifold3.IsIntegralHomologySphere (𝓡 3) Q.carrier := by
  obtain ⟨G, hc, ha, -, hr⟩ := h
  exact hr.isIntegralHomologySphere_iff hc ha

/-- A homeomorphism of closed oriented 3-manifolds carries integral homology spheres to integral
homology spheres. -/
theorem isIntegralHomologySphere_of_homeomorph (e : P.carrier ≃ₜ Q.carrier)
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) P.carrier) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) Q.carrier := by
  have hPc : ConnectedSpace P.carrier := h.2.2.2.2.1
  have hQc : ConnectedSpace Q.carrier := e.surjective.connectedSpace e.continuous
  have hpP : PathConnectedSpace P.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) P.carrier
  have hpQ : PathConnectedSpace Q.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) Q.carrier
  obtain ⟨x⟩ := hPc.toNonempty
  exact ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv (e x)).2
      ((FundamentalGroup.subsingleton_abelianization_iff_of_homeomorph e x).1
        ((Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv x).1 h.2.2.2.2.2))⟩

/-- **Integral homology spheres form a union of classes of `Y_n`-equivalence**: a closed
oriented 3-manifold which is `Y_n`-equivalent to an integral homology sphere is an integral
homology sphere. -/
theorem YEquivalent.isIntegralHomologySphere_iff (h : YEquivalent n P Q) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) P.carrier ↔
      Manifold3.IsIntegralHomologySphere (𝓡 3) Q.carrier := by
  induction h with
  | rel M N h =>
    rcases h with h | ⟨f, -⟩
    · exact h.isIntegralHomologySphere_iff
    · exact ⟨isIntegralHomologySphere_of_homeomorph f.toHomeomorph,
        isIntegralHomologySphere_of_homeomorph f.symm.toHomeomorph⟩
  | refl M => exact Iff.rfl
  | symm M N _ ih => exact ih.symm
  | trans M N P _ _ ih ih' => exact ih.trans ih'

/-- On integral homology spheres `Y_n`-equivalence is the equivalence relation generated among
the integral homology spheres by the `Y_n`-surgeries and the orientation-preserving
diffeomorphisms: a chain between integral homology spheres passes through integral homology
spheres only. -/
theorem yEquivalent_iff_eqvGen_isIntegralHomologySphere
    {M N : {P : BordismB.ClosedOrientedManifold 3 //
      Manifold3.IsIntegralHomologySphere (𝓡 3) P.carrier}} :
    YEquivalent n M.1 N.1 ↔
      Relation.EqvGen
        (fun A B : {P : BordismB.ClosedOrientedManifold 3 //
            Manifold3.IsIntegralHomologySphere (𝓡 3) P.carrier} =>
          IsYSurgery n A.1 B.1 ∨ A.1.orientation.Diffeomorphic B.1.orientation) M N := by
  constructor
  · have key : ∀ P Q : BordismB.ClosedOrientedManifold 3, YEquivalent n P Q →
        ∀ (hP : Manifold3.IsIntegralHomologySphere (𝓡 3) P.carrier)
          (hQ : Manifold3.IsIntegralHomologySphere (𝓡 3) Q.carrier),
          Relation.EqvGen
            (fun A B : {P : BordismB.ClosedOrientedManifold 3 //
                Manifold3.IsIntegralHomologySphere (𝓡 3) P.carrier} =>
              IsYSurgery n A.1 B.1 ∨ A.1.orientation.Diffeomorphic B.1.orientation)
            ⟨P, hP⟩ ⟨Q, hQ⟩ := by
      intro P Q hPQ
      induction hPQ with
      | rel P Q h => exact fun hP hQ => Relation.EqvGen.rel _ _ h
      | refl P => exact fun _ _ => Relation.EqvGen.refl _
      | symm P Q _ ih => exact fun hP hQ => (ih hQ hP).symm
      | trans P Q R hPQ _ ih ih' =>
        exact fun hP hR =>
          (ih hP ((YEquivalent.isIntegralHomologySphere_iff hPQ).1 hP)).trans _ _ _
            (ih' ((YEquivalent.isIntegralHomologySphere_iff hPQ).1 hP) hR)
    exact fun h => key M.1 N.1 h M.2 N.2
  · intro h
    induction h with
    | rel A B h => exact Relation.EqvGen.rel _ _ h
    | refl A => exact YEquivalent.refl n A.1
    | symm A B _ ih => exact ih.symm
    | trans A B C _ _ ih ih' => exact ih.trans ih'

/-- **`S¹ × S²` is not `Y_n`-equivalent to an integral homology sphere.**  A closed oriented
3-manifold which is homeomorphic to `S¹ × S²` is not `Y_n`-equivalent to an integral homology
sphere, for any `n`: its first homology is not trivial. -/
theorem not_yEquivalent_of_homeomorph_circle_prod (n : ℕ)
    (hP : Manifold3.IsIntegralHomologySphere (𝓡 3) P.carrier)
    (e : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ Q.carrier) :
    ¬ YEquivalent n P Q := by
  intro h
  have hQ := h.isIntegralHomologySphere_iff.1 hP
  have hQc : ConnectedSpace Q.carrier := hQ.2.2.2.2.1
  have hpQ : PathConnectedSpace Q.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) Q.carrier
  obtain ⟨p⟩ : Nonempty (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨e.symm hQc.toNonempty.some⟩
  exact FundamentalGroup.not_subsingleton_abelianization_circle_prod p.1 p.2
    ((FundamentalGroup.subsingleton_abelianization_iff_of_homeomorph e p).2
      ((Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv (e p)).1 hQ.2.2.2.2.2))

end Clasper
