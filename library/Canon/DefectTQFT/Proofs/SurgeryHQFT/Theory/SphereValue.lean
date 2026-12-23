/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.SphereNeg
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The surgery invariant of the 3-sphere

A manifold diffeomorphic to the 3-sphere is presented by the empty braid with either orientation,
so its surgery invariant is the inverse of the rank.

## Main results

* `DefectTQFT.SurgeryHQFT.exists_preserves_sphere`: an orientation-preserving diffeomorphism from
  the standard sphere.
* `DefectTQFT.SurgeryHQFT.exists_isXBraidSurgery_of_sphere`: the empty braid presents it.
* `DefectTQFT.SurgeryHQFT.eq_inv_of_sphere`: the invariant is `D⁻¹`.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A manifold diffeomorphic to the 3-sphere is the image of the standard oriented sphere under an
orientation-preserving diffeomorphism. -/
theorem exists_preserves_sphere (o : Manifold.Orientation (𝓡∂ 3) M)
    (e : M ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M,
      (Manifold.sphereOrientation 3).Preserves o ψ := by
  have hpre : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  let ψ := e.symm
  have hbij : ∀ y, Function.Bijective (mfderiv (𝓡 3) (𝓡∂ 3) ψ y) := fun y =>
    (ψ.mfderivToContinuousLinearEquiv (by simp) y).bijective
  have hsm : ∀ y, ContMDiffAt (𝓡 3) (𝓡∂ 3) 1 ψ y := fun y =>
    (ψ.contMDiff.of_le (by simp)).contMDiffAt
  let y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hall : ∀ o' : Manifold.Orientation (𝓡∂ 3) M,
      (Manifold.sphereOrientation 3).PreservesAt o' ψ y₀ →
        (Manifold.sphereOrientation 3).Preserves o' ψ := fun o' h y =>
    Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ (fun z _ => hsm z)
      (fun z _ => hbij z) (Set.mem_univ y₀) h (Set.mem_univ y)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.sphereOrientation 3) o (hbij y₀)
    with h | h
  · exact ⟨ψ, hall o h⟩
  · obtain ⟨R, hR⟩ := Manifold.Orientation.diffeomorphic_neg_sphere (n := 3) (by norm_num)
      (Manifold.sphereOrientation 3)
    refine ⟨R.trans ψ, fun y => ?_⟩
    exact ((Manifold.Orientation.neg_preserves_iff.2 (hall (-o) h)) _).comp (hR y)
      (ψ.mdifferentiable (by simp) _) (R.mdifferentiable (by simp) _)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- The empty braid presents every manifold diffeomorphic to the 3-sphere, with any map. -/
theorem exists_isXBraidSurgery_of_sphere (o : Manifold.Orientation (𝓡∂ 3) M) (g : C(M, X))
    (e : M ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ d : ReshetikhinTuraev.Component ([] : List (Fin (0 - 1) × Bool)) → G,
      IsXBraidSurgery φ ([] : List (Fin (0 - 1) × Bool)) (fun i => i.elim0) d o g := by
  obtain ⟨ψ, hψ⟩ := exists_preserves_sphere o e
  let L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0 :=
    { toFun := fun i => i.elim0
      contMDiff' := fun i => i.elim0
      periodic' := fun i => i.elim0
      mfderiv_ne_zero' := fun i => i.elim0
      injective' := fun i => i.elim0 }
  refine ⟨fun c => Quotient.liftOn' c (fun i => i.elim0) fun i => i.elim0, rfl, 0,
    fun i => i.elim0, L, ?_⟩
  rw [show L.toSphere = CGP.emptyLink from Knot.Link.ext fun i => i.elim0]
  exact ⟨CGP.emptyTube, _, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0,
    CGP.isSurgeryMap_id_emptyTube.comp_diffeomorph ψ hψ, g, ContinuousMap.Homotopic.refl g,
    fun i => i.elim0⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : BraidedGCrossed k G C}

/-- **The surgery invariant of a manifold diffeomorphic to the 3-sphere is `D⁻¹`.** -/
theorem eq_inv_of_sphere [ConnectedSpace M] (hS : S.IsGModular) {D : k} (hD : IsNeutralRank S D)
    {o : Manifold.Orientation (𝓡∂ 3) M} {g : C(M, X)}
    (e : M ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {z : k}
    (hz : IsXSurgeryInvariant k S D φ o g z) : z = D⁻¹ := by
  obtain ⟨d, hd⟩ := exists_isXBraidSurgery_of_sphere φ o g e
  choose N R hR using hS.1.exists_simples
  refine ((hz _).1 ⟨N, R, hR, 0, [], _, d, hd, hS, hD, inferInstance, rfl⟩).symm.trans ?_
  have : IsEmpty (ReshetikhinTuraev.Component ([] : List (Fin (0 - 1) × Bool))) :=
    ⟨fun c => Quotient.inductionOn' c fun i => i.elim0⟩
  have hσ : ReshetikhinTuraev.braidClosureValue.signature ([] : List (Fin (0 - 1) × Bool)) = 0 := by
    rw [ReshetikhinTuraev.braidClosureValue.signature, Subsingleton.elim (Matrix.map _ _) 0]
    simp [Matrix.signature, Matrix.posInertia, Matrix.negInertia]
  unfold xSurgeryValue
  rw [hσ, Fintype.card_eq_zero, Fintype.sum_subsingleton _ (fun c => isEmptyElim c)]
  have ht : ∀ (V : ReshetikhinTuraev.Component ([] : List (Fin (0 - 1) × Bool)) → C) hV h,
      colouredBraidTrace S ([] : List (Fin (0 - 1) × Bool)) (fun i => i.elim0) d V hV h = 1 :=
    fun V hV h => by
      unfold colouredBraidTrace
      change PivotalCategoryB.scalarTrace k (𝟙 (𝟙_ C) ≫ eqToHom rfl) = _
      rw [eqToHom_refl, Category.comp_id]
      exact PivotalCategoryB.scalarDim_unit k hS.1.unit_end
  rw [ht]
  simp [zpow_neg]

end DefectTQFT.SurgeryHQFT

end
