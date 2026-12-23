/-
The minus complex under a biholomorphism of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.MINUS.RegularPath
import Canon.Lemmas.FloerAnalysis.MINUS.Transport.Regular
import Canon.Lemmas.HeegaardFloer.GradingTransport
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Transport of the minus complex

A biholomorphism of the surfaces that carries the curves and the basepoints of one diagram to
those of another carries good paths of structures to good paths and the minus complex, its
finiteness, its gradings and its equivalence class along.
-/

open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer HeegaardFloer.ModuliTransport Set Filter

noncomputable section

namespace FloerAnalysis

namespace Transport

section Relations

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d : ℕ} {σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}
  {π ρ : Equiv.Perm (Fin d)} (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k))
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace S' d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hJ : Intertwines (realDiffeomorph (symMap σ)) J J') {l : ℕ} {w z : Fin l → S}
  {w' z' : Fin l → S'} (hw : ∀ i, w' i = σ (w i))

/-- The image of a disc has the image class. -/
theorem mk_comp_eq_classMap_iff {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y)
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (hu : IsWhitneyDisk (torus a) (torus b) x y u)
    (hu' : IsWhitneyDisk (torus a') (torus b') (symMap σ x) (symMap σ y)
      (compEquiv (realDiffeomorph (symMap σ)) u)) :
    Quot.mk _ ⟨compEquiv (realDiffeomorph (symMap σ)) u, hu'⟩ = classMap ha hb x y φ ↔
      Quot.mk _ ⟨u, hu⟩ = φ :=
  (classMap ha hb x y).apply_eq_iff_eq (x := Quot.mk _ ⟨u, hu⟩) (y := φ)

include ha hb in
/-- A map is a Whitney disc exactly when its image is one. -/
theorem isWhitneyDisk_compEquiv_iff {x y : SymmetricProductSpace S d}
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    IsWhitneyDisk (torus a') (torus b') (symMap σ x) (symMap σ y)
        (compEquiv (realDiffeomorph (symMap σ)) u) ↔
      IsWhitneyDisk (torus a) (torus b) x y u := by
  refine ⟨fun h => ?_, fun h => MaslovTransport.isWhitneyDisk_comp _ (mapsTo_symMap ha)
    (mapsTo_symMap hb) rfl rfl h⟩
  have h2 := MaslovTransport.isWhitneyDisk_comp
    ((symMap (d := d) σ).symm.toHomeomorph :
      C(SymmetricProductSpace S' d, SymmetricProductSpace S d))
    (mapsTo_symMap_symm ha) (mapsTo_symMap_symm hb) ((symMap σ).symm_apply_apply x)
    ((symMap σ).symm_apply_apply y) h
  have e : ((symMap (d := d) σ).symm.toHomeomorph :
      C(SymmetricProductSpace S' d, SymmetricProductSpace S d)).comp
        (compEquiv (realDiffeomorph (symMap σ)) u) = u :=
    ContinuousMap.ext fun q => (symMap σ).symm_apply_apply (u q)
  rwa [e] at h2

include hJ in
/-- A disc of the image class is the image of a disc of the class. -/
theorem exists_mem_moduliSpace {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y)
    {u' : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S' d)}
    (hu' : u' ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' (torus a') (torus b') (symMap σ x) (symMap σ y)
      (classMap ha hb x y φ)) :
    ∃ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ,
      compEquiv (realDiffeomorph (symMap σ)) u = u' := by
  obtain ⟨u, rfl⟩ := (compEquiv (realDiffeomorph (symMap (d := d) σ))).surjective u'
  exact ⟨u, (compEquiv_mem_moduliSpace_iff hJ (isWhitneyDisk_compEquiv_iff ha hb)
    (mk_comp_eq_classMap_iff ha hb φ) u).1 hu', rfl⟩

include ha in
/-- A point goes into the image torus exactly when it is in the torus. -/
theorem symMap_mem_torus_iff (q : SymmetricProductSpace S d) :
    symMap σ q ∈ torus a' ↔ q ∈ torus a :=
  ⟨fun h => (symMap σ).symm_apply_apply q ▸ mapsTo_symMap_symm ha h, fun h => mapsTo_symMap ha h⟩

end Relations

section Images

variable {D : PointedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] [Nonempty S'] {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'}
  {lo up : Fin D.d → Circle → S'} {π ρ : Equiv.Perm (Fin D.d)}
  (ha : ∀ k, (range ∘ lo) k = σ '' (range ∘ D.lower) (π k))
  (hb : ∀ k, (range ∘ up) k = σ '' (range ∘ D.upper) (ρ k))

include ha hb

/-- **Image data.**  The images of the marked points, of the open set and of the metric are data
for image circles, and the images of paths of the data are paths of them. -/
theorem exists_image_data (A : AnalyticData D) :
    ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S' => TangentSpace 𝓘(ℝ, ℂ) x,
      (∃ F, IsNearlySymmetric (range ∘ lo) (range ∘ up) (σ '' A.marked)
        (symMap σ '' A.nearDiagonal) g F) ∧
      MeetsEveryRegion (range ∘ lo) (range ∘ up) (σ '' A.marked) ∧
      Disjoint (closure (symMap σ '' A.nearDiagonal)) (torus (range ∘ lo) ∪ torus (range ∘ up)) ∧
      ∀ J, A.IsPath J → IsNearlySymmetricPathFor SymmetricProductSpace.mk
        (symMap σ '' A.nearDiagonal) g
        (pullbackPath (realDiffeomorph (symMap (d := D.d) σ)).symm J) := by
  obtain ⟨g, hg⟩ := exists_isImageMetric σ A.metric
  have hU : (⋃ k, range (lo k) ∪ range (up k)) =
      σ '' ⋃ k, range (D.lower k) ∪ range (D.upper k) := by
    simp only [Function.comp_apply] at ha hb
    simp only [iUnion_union_distrib, image_union, image_iUnion, ha, hb]
    rw [π.surjective.iUnion_comp (fun k => σ '' range (D.lower k)),
      ρ.surjective.iUnion_comp (fun k => σ '' range (D.upper k))]
  refine ⟨g, exists_isNearlySymmetric_symMap ha hb rfl rfl hg A.exists_isNearlySymmetric,
    fun x hx => ?_, ?_, fun J hJ => isNearlySymmetricPathFor_symMap hg
      (intertwines_pullbackPath (realDiffeomorph (symMap (d := D.d) σ)).symm J).symm hJ⟩
  · obtain ⟨y, rfl⟩ := σ.surjective x
    obtain ⟨q, hq, hqy⟩ := A.meetsEveryRegion y fun hy => hx (hU ▸ mem_image_of_mem σ hy)
    refine ⟨σ q, mem_image_of_mem σ hq, ?_⟩
    change σ q ∈ connectedComponentIn (⋃ k, range (lo k) ∪ range (up k))ᶜ (σ y)
    rw [hU, ← image_compl_eq (show Function.Bijective (⇑σ) from σ.toEquiv.bijective),
      ← BordismB.image_connectedComponentIn_of_isEmbedding
        (show Topology.IsEmbedding (⇑σ) from σ.toHomeomorph.isEmbedding) rfl]
    exact mem_image_of_mem σ hqy
  · rw [show closure (symMap σ '' A.nearDiagonal) = symMap σ '' closure A.nearDiagonal from
      ((symMap (d := D.d) σ).toHomeomorph.image_closure _).symm, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ (hxT | hxT)
    · exact Set.disjoint_left.1 A.disjoint_closure hx (Or.inl ((symMap_mem_torus_iff ha x).1 hxT))
    · exact Set.disjoint_left.1 A.disjoint_closure hx (Or.inr ((symMap_mem_torus_iff hb x).1 hxT))

/-- **Regularity is carried**: at the image of a path regular for the minus complex every
non-constant disc of the image circles is regular. -/
theorem isRegularDisc_image {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hreg : D.IsMinusRegular p J) {x' y' : ↥(torus (range ∘ lo) ∩ torus (range ∘ up))}
    {φ' : WhitneyClass (torus (range ∘ lo)) (torus (range ∘ up)) x'.1 y'.1}
    {u' : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S' D.d)}
    (hu' : u' ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (pullbackPath (realDiffeomorph (symMap (d := D.d) σ)).symm J) (torus (range ∘ lo))
      (torus (range ∘ up)) x'.1 y'.1 φ')
    (hnc : ∃ z, u' z ≠ x'.1) :
    TR.IsRegularDisc p (pullbackPath (realDiffeomorph (symMap (d := D.d) σ)).symm J)
      (torus (range ∘ lo)) (torus (range ∘ up)) x'.1 y'.1 u' := by
  set Φ := realDiffeomorph (symMap (d := D.d) σ)
  have hJJ : Intertwines Φ J (pullbackPath Φ.symm J) := (intertwines_pullbackPath Φ.symm J).symm
  obtain ⟨x, rfl⟩ := (generatorMap ha hb).surjective x'
  obtain ⟨y, rfl⟩ := (generatorMap ha hb).surjective y'
  obtain ⟨φ, rfl⟩ := (classMap ha hb x.1 y.1).surjective φ'
  obtain ⟨u, hu, rfl⟩ := exists_mem_moduliSpace ha hb hJJ φ hu'
  refine TR.IsRegularDisc.comp_diffeomorph (hreg x y φ u hu ?_) hJJ (symMap_mem_torus_iff ha)
    (symMap_mem_torus_iff hb)
  obtain ⟨q, hq⟩ := hnc
  exact ⟨q, fun hqe => hq (congrArg Φ hqe)⟩

end Images

end Transport

end FloerAnalysis
