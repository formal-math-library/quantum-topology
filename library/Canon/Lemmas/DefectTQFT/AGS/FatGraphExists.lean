import Canon.DefectTQFT.AGS.FatGraph
import Canon.Lemmas.DefectTQFT.AGS.DiscComplementPuncture
import Canon.Lemmas.DefectTQFT.AGS.HemisphereGraph
import Canon.Lemmas.DefectTQFT.AGS.StandardModelEmbedding
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Surface.Basic

/-!
# Fat graphs with one vertex exist

Every closed oriented surface of genus `g` carries a fat graph with one vertex and the standard
pattern.

The proof: the surface of the pattern and the closed surface less a closed disc are surfaces of
genus `g` with one puncture, so by classification there is an orientation-reversing
diffeomorphism between them; for genus `0` the upper hemisphere is carried over.

## Main results

* `DefectTQFT.AGS.exists_fatGraphEmbedding`
-/

open Set Function Metric Topology FactorizationHomology
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.AGS

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] {g : ℕ}

/-- A sphere of space is a surface of genus zero. -/
theorem isOfType_unitSphere :
    Surface.IsOfType (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 0 0 :=
  Surface.isOfType_of_homeomorph_standard (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  [T2Space S] in
/-- A set that is a closed disc has one component, a plaquette. -/
theorem isPlaquette_of_homeomorph {X : Set S}
    (h : X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∀ x ∈ X, IsPlaquette ↥(connectedComponentIn X x) := fun x hx => by
  have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
  have : PreconnectedSpace X := h.symm.surjective.denseRange.preconnectedSpace h.symm.continuous
  rw [(isPreconnected_iff_preconnectedSpace.2 this).connectedComponentIn hx]
  exact .inl ⟨h⟩

/-- The sphere carries a fat graph with one vertex. -/
theorem exists_fatGraphEmbedding_zero (hS : Surface.IsOfType S 0 0 0)
    (o : Manifold.Orientation (𝓡 2) S) : Nonempty (FatGraph (standardPattern 0) o) := by
  obtain ⟨o₀, e, heo, hed, her, ⟨h⟩⟩ := exists_hemisphereEmbedding (standardPattern 0)
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 2) 1 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (orthantCorners ∅) 1 (GluingPattern.Carrier.{0} (standardPattern 0)) :=
    IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨Ψ, hΨ⟩ := Surface.exists_diffeomorph_of_isOfType (-o₀) (-o) isOfType_unitSphere hS
  refine ⟨⟨(Ψ.toHomeomorph : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, S)).comp e,
    Ψ.toHomeomorph.isOpenEmbedding.comp heo, fun m => ?_, ?_,
      isClosed_closure.isCompact, isPlaquette_of_homeomorph ?_⟩⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡 2) S (hed m) (Ψ.isLocalDiffeomorph _)
  · exact fun x => Manifold.Orientation.PreservesAt.comp (f := ⇑e) (g := ⇑Ψ) (hΨ _) (her x)
      (Ψ.mdifferentiable (by simp) _) (hed.contMDiff.mdifferentiable (by simp) _)
  · refine ((Homeomorph.setCongr ?_).trans (Ψ.toHomeomorph.image (range e)ᶜ).symm).trans h
    rw [ContinuousMap.coe_comp, range_comp]
    exact (Ψ.toHomeomorph.image_compl _).symm

/-- A closed surface of positive genus carries a fat graph with one vertex. -/
theorem exists_fatGraphEmbedding_pos (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (o : Manifold.Orientation (𝓡 2) S) : Nonempty (FatGraph (standardPattern g) o) := by
  obtain ⟨D, H, J, hD, -, -, -, hJ, hJr, -, -⟩ :=
    exists_standardModel hg (isCompact_empty (X := GluingPattern.Carrier.{0} (standardPattern g)))
  obtain ⟨punct⟩ := nonempty_homeomorph_compl_disc_compl_centre hD
  have htype : ∀ {F : Type} [TopologicalSpace F],
      (F ≃ₜ ↥(D '' closedBall 0 1)ᶜ) → Surface.IsOfType F g 0 1 := fun {F} _ h =>
    ⟨Fin.elim0, {D 0}, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, rfl,
      ⟨h.trans (punct.trans (Homeomorph.setCongr (by simp)))⟩⟩
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (orthantCorners ∅) 1 (GluingPattern.Carrier.{0} (standardPattern g)) :=
    IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨_, P, -, -, -, hP, ⟨h⟩⟩ := id hS
  obtain rfl := Finset.card_eq_zero.1 hP
  let m : S ≃ₜ Surface.standard g :=
    h.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))
  let U : TopologicalSpace.Opens S := ⟨m ⁻¹' (D '' closedBall 0 1)ᶜ,
    ((isCompact_closedBall 0 1).image hD.continuous).isClosed.isOpen_compl.preimage m.continuous⟩
  have hC := htype (hJ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hJr))
  have hU : Surface.IsOfType U g 0 1 := htype (m.subtype fun _ => Iff.rfl)
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured
    (Manifold.orientationOfAtlasEq (I := orthantCorners ∅)
      (GluingPattern.atlas_eq_proj.{0} (standardPattern g))
      ((Manifold.Orientation.euclidean 2).toFun 0)) ((-o).restrictOpens U) hC hU
  have hval : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : U → S) := contMDiff_subtype_val
  refine ⟨⟨⟨fun c => (Φ c : S), continuous_subtype_val.comp Φ.continuous⟩,
    U.2.isOpenEmbedding_subtypeVal.comp Φ.toHomeomorph.isOpenEmbedding, fun c => ?_, ?_,
      isClosed_closure.isCompact, isPlaquette_of_homeomorph ?_⟩⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡 2) S (Φ.isLocalDiffeomorph c)
      (Manifold.isLocalDiffeomorph_subtype_val U _)
  · exact fun x => Manifold.Orientation.PreservesAt.comp (f := ⇑Φ) (g := (Subtype.val : U → S))
      ((-o).restrictOpens_preserves U _) (hΦ x) (hval.mdifferentiable (by simp) _)
      (Φ.mdifferentiable (by simp) _)
  · refine (Homeomorph.setCongr ?_).trans ((m.subtype (p := fun s => m s ∈ D '' closedBall 0 1)
      (q := fun y => y ∈ D '' closedBall 0 1) fun _ => Iff.rfl).trans
        (hD.isEmbedding.homeomorphImage (closedBall 0 1)).symm)
    ext s
    refine ⟨fun hs => by_contra fun hn => hs ⟨Φ.symm ⟨s, hn⟩, ?_⟩, fun hs => ?_⟩
    · show (Φ (Φ.symm ⟨s, hn⟩) : S) = s
      rw [Φ.apply_symm_apply]
    · rintro ⟨c, rfl⟩
      exact (Φ c).2 hs

/-- **Fat graphs with one vertex exist.** -/
theorem exists_fatGraphEmbedding (hS : Surface.IsOfType S g 0 0)
    (o : Manifold.Orientation (𝓡 2) S) : Nonempty (FatGraph (standardPattern g) o) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact exists_fatGraphEmbedding_zero hS o
  · exact exists_fatGraphEmbedding_pos hg hS o

end DefectTQFT.AGS
