/-
A copy in `Type` of a triangulated 3-manifold with a representation of its group.
-/
import Canon.Bridge.Proofs.Skein.Transfer
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Representation
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath

/-!
# The torsion of a representation and small copies of the manifold

A homeomorphism carries a triangulation, the paths to its vertices and a representation of the
fundamental group to ones with the same local system, so with the same torsion.  A closed
oriented 3-manifold of any universe has such a homeomorphism, a diffeomorphism, to one in `Type`.

* `Gauge.SplittingTorsion.twistRepresentation_ofHomeomorph`.
* `Gauge.SplittingTorsion.exists_smallCopy`.
-/

open Set Topology Module
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Gauge.SplittingTorsion

open IsReidemeisterTorsion

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {r : ℕ}

/-- The classes of paths from the base point, carried by a homeomorphism. -/
def pushLifts (e : X ≃ₜ Y) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (y : Y) :
    Path.Homotopic.Quotient (e x₀) y :=
  ((γ (e.symm y)).map (⟨e, e.continuous⟩ : C(X, Y))).cast rfl (e.apply_symm_apply y).symm

/-- The fundamental group of the copy, carried back. -/
def pullGroup (e : X ≃ₜ Y) (x₀ : X) : FundamentalGroup Y (e x₀) →* FundamentalGroup X x₀ :=
  FundamentalGroup.mapOfEq (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) (e.symm_apply_apply x₀)

/-- Pushed forward and pulled back, a loop is itself. -/
theorem pullGroup_map (e : X ≃ₜ Y) (g : FundamentalGroup X x₀) :
    pullGroup e x₀ (FundamentalGroup.map (⟨e, e.continuous⟩ : C(X, Y)) x₀ g) = g := by
  induction g using Path.Homotopic.Quotient.ind with | mk p =>
  rw [pullGroup, FundamentalGroup.mapOfEq_apply]
  refine congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk ?_)
  ext t
  simp

/-- Carrying back is onto. -/
theorem surjective_pullGroup (e : X ≃ₜ Y) (x₀ : X) : Function.Surjective (pullGroup e x₀) :=
  fun g => ⟨_, pullGroup_map e g⟩

/-- The edge loops of a carried triangulation are the carried edge loops. -/
theorem edgeLoop_ofHomeomorph (e : X ≃ₜ Y) (T : TriangulationB X)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (v w : Fin T.numVertices) :
    pullGroup e x₀ ((TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)).edgeLoop
      (pushLifts e γ) v w) = T.edgeLoop γ v w := by
  by_cases h : {v, w} ∈ T.complex.faces
  · rw [TriangulationB.edgeLoop, dif_pos h, TriangulationB.edgeLoop, dif_pos h]
    rw [← pullGroup_map e (FundamentalGroup.fromPath _)]
    refine congrArg (pullGroup e x₀) (congrArg FundamentalGroup.fromPath ?_)
    unfold pushLifts
    have hs : ∀ u, e.symm ((TriangulationB.ofHomeomorph T.complex
        (T.toHomeomorph.trans e)).vertex u) = T.vertex u := fun u => e.symm_apply_apply _
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (γ (T.vertex v))
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (γ (T.vertex w))
    have hγ : ∀ {a b : X} (hab : a = b), γ a = (γ b).cast rfl hab := fun hab => by
      subst hab
      simp
    rw [hγ (hs v), hγ (hs w), ← hp, ← hq]
    refine congrArg Path.Homotopic.Quotient.mk ?_
    ext t
    simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe,
      Function.comp_apply, ContinuousMap.coe_mk]
    split_ifs <;> rfl
  · rw [TriangulationB.edgeLoop, dif_neg h, TriangulationB.edgeLoop, dif_neg h, map_one]

/-- The local system of a carried representation is that of the representation. -/
theorem twistRepresentation_ofHomeomorph (e : X ≃ₜ Y) (T : TriangulationB X)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    twistRepresentation (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e))
        (ρ.comp (pullGroup e x₀)) (pushLifts e γ) = twistRepresentation T ρ γ := by
  funext s s'
  by_cases h : s.Nonempty ∧ s'.Nonempty
  · simp only [twistRepresentation, dif_pos h, MonoidHom.comp_apply]
    exact congrArg (fun g => ((ρ g : Matrix (Fin r) (Fin r) ℝ))ᵀ)
      (edgeLoop_ofHomeomorph e T γ _ _)
  · simp only [twistRepresentation, dif_neg h]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Small copies.**  A closed connected oriented 3-manifold has an oriented copy in `Type`
whose group is carried onto its own, so that every triangulation with paths to its vertices has
one there with the same Laplacians and values of torsion for the carried representations. -/
theorem exists_smallCopy (o : Manifold.Orientation (𝓡 3) M) (x₀ : M) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ConnectedSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : Manifold.Orientation (𝓡 3) N) (y₀ : N)
      (m : FundamentalGroup N y₀ →* FundamentalGroup M x₀), Function.Surjective m ∧
      ∀ (T : TriangulationB M) (γ : ∀ x, Path.Homotopic.Quotient x₀ x),
        ∃ (T' : TriangulationB N) (γ' : ∀ y, Path.Homotopic.Quotient y₀ y),
          ∀ {r : ℕ} (ρ : FundamentalGroup M x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ),
            value (k := fun _ => 0) (faces T') (twistRepresentation T' (ρ.comp m) γ') 0 =
                value (k := fun _ => 0) (faces T) (twistRepresentation T ρ γ) 0 ∧
              ∀ q, (laplacian (faces T') (twistRepresentation T' (ρ.comp m) γ') q).det =
                (laplacian (faces T) (twistRepresentation T ρ γ) q).det := by
  obtain ⟨N, _, _, _, _, _, o', Φ, -⟩ :=
    Skein.OtherBridge.exists_euclidean_model finrank_euclideanSpace_fin o
  have : ConnectedSpace N := Φ.surjective.connectedSpace Φ.continuous
  refine ⟨N, inferInstance, inferInstance, inferInstance, this, inferInstance, inferInstance, o',
    Φ.toHomeomorph x₀, pullGroup Φ.toHomeomorph x₀, surjective_pullGroup _ x₀, fun T γ =>
      ⟨TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans Φ.toHomeomorph),
        pushLifts Φ.toHomeomorph γ, fun ρ => ?_⟩⟩
  rw [twistRepresentation_ofHomeomorph]
  exact ⟨rfl, fun _ => rfl⟩

end Gauge.SplittingTorsion
