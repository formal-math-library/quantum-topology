import Canon.Lemmas.DGGPR.Bichrome.ClosedValue
import Canon.Lemmas.Manifold.MoveBall
import Canon.Lemmas.Manifold.SphereInversion

/-!
# Bichrome graphs in parts of the 3-sphere

A closed bichrome graph of space can be drawn in any open part of the 3-sphere, with the value of
the graph in space up to a factor.

## Main results

* `DGGPR.IsGraphValueAt.exists_drawing`: in a copy of the 3-sphere.
* `DGGPR.IsGraphValueAt.exists_drawing_sphere`: in the 3-sphere as a closed cobordism.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Metric
open scoped Manifold ContDiff

noncomputable section

universe w v u

/-- A drawing of the same graph whose domain is mapped into an open set around the graph. -/
theorem RibbonGraphB.InManifold.Drawing.exists_mapsTo {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    (P : InManifold.Drawing C o) {U : Set M} (hU : IsOpen U)
    (h : MapsTo P.chart P.diagram.support U) :
    ∃ Q : InManifold.Drawing C o, Q.diagram = P.diagram ∧ MapsTo Q.chart Q.nhd U ∧
      Q.graph = P.graph :=
  ⟨P.restrict (P.nhd ∩ P.chart ⁻¹' U) (P.continuousOn_chart.isOpen_inter_preimage P.isOpen_nhd hU)
    (subset_inter P.support_subset_nhd h) inter_subset_left, rfl, fun _ hp => hp.2, rfl⟩

namespace DGGPR

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {θ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i}
  {Λ : 𝟙_ C ⟶ F} {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty} {V : C} {x : k}

/-- A graph drawn in the 3-sphere has the values of the graph in space, divided by `D`. -/
theorem IsGraphValueAt.isRenormalizedValueAt_sphereGraph
    (hN : Lyubashenko.IsRenormalizationPair k θ i Λ D δ) (h : IsGraphValueAt k θ hF Λ t G V x) :
    IsRenormalizedValueAt k θ hF Λ t D δ (sphereGraph G) V (D⁻¹ * x) := by
  refine ⟨hN, 0, CGP.emptyLink, CGP.emptyTube, id, G, _, x,
    CGP.isSurgeryPresentation_sphereGraph G fun j => j.elim0, fun j => j.elim0, h, ?_⟩
  simp [Matrix.signature, Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty]

/-- The unit cube of the 3-sphere is moved into any open set. -/
theorem exists_diffeomorph_mapsTo_cube {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
        ∀ p ∈ openCube, g (Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) ∈ U := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := Knot.stereoInv_injective.nontrivial
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  obtain ⟨g, hg, h⟩ := Manifold.exists_diffeomorph_mapsTo_ball (i := Knot.stereoInv ∘ e)
    (fun v => (e.toDiffeomorph.isLocalDiffeomorph v).comp _ _
      (Manifold.isLocalDiffeomorph_stereoInv _))
    (Knot.stereoInv_injective.comp e.injective) hU <| by
      rw [e.surjective.range_comp, Knot.range_stereoInv_eq_compl_pole]
      exact (dense_compl_singleton _).inter_open_nonempty U hU hne
  refine ⟨g, hg _, fun p hp => ?_⟩
  obtain ⟨⟨⟨h1 : 0 < p.1, h2 : p.1 < 1⟩, h3 : 0 < p.2.1, h4 : p.2.1 < 1⟩, h5 : 0 < p.2.2,
    h6 : p.2.2 < 1⟩ := hp
  have hv : e.symm !₂[p.1, p.2.1, p.2.2] ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, show e.symm !₂[p.1, p.2.1, p.2.2] =
      (2 : ℝ)⁻¹ • !₂[p.1, p.2.1, p.2.2] from rfl, norm_smul, norm_inv, Real.norm_two,
      inv_mul_le_one₀ two_pos, EuclideanSpace.norm_eq, Real.sqrt_le_left two_pos.le]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    show p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 2 ^ 2
    nlinarith
  have := h hv
  rwa [Function.comp_apply, Function.comp_apply, e.apply_symm_apply] at this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A closed bichrome graph is drawn in any open part of a copy of the 3-sphere, with its values in
space divided by `D`. -/
theorem IsGraphValueAt.exists_drawing (hN : Lyubashenko.IsRenormalizationPair k θ i Λ D δ)
    (h : IsGraphValueAt k θ hF Λ t G V x)
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, I⟯ M)
    (hψ : (Manifold.sphereOrientation 3).Preserves o ψ) {U : Set M} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ P : InManifold.Drawing (BichromeColour C) o, P.diagram = G ∧ (∀ p ∈ P.nhd, P.chart p ∈ U) ∧
      IsRenormalizedValueAt k θ hF Λ t D δ P.graph V (D⁻¹ * x) := by
  obtain ⟨g, hg, hgU⟩ := exists_diffeomorph_mapsTo_cube (hU.preimage ψ.continuous)
    (hne.preimage ψ.surjective)
  obtain ⟨Q, hQ, hQU, e⟩ :=
    (((sphereDrawing G).mapDiffeomorph g hg).mapDiffeomorph ψ hψ).exists_mapsTo hU
      fun p hp => hgU p (support_subset_openCube_of_pts_eq_empty G rfl rfl hp)
  refine ⟨Q, hQ, hQU, ?_⟩
  rw [e, InManifold.Drawing.mapDiffeomorph_graph, InManifold.Drawing.mapDiffeomorph_graph]
  exact ((h.isRenormalizedValueAt_sphereGraph hN).mapDiffeomorph g hg).mapDiffeomorph ψ hψ

/-- **Graphs in parts of the 3-sphere**, as a closed cobordism. -/
theorem IsGraphValueAt.exists_drawing_sphere
    (hN : Lyubashenko.IsRenormalizationPair k θ i Λ D δ) (h : IsGraphValueAt k θ hF Λ t G V x)
    {U : Set (BordismB.sphere 2).carrier} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ P : InManifold.Drawing (BichromeColour C) (BordismB.sphere 2).orientation,
      P.diagram = G ∧ (∀ p ∈ P.nhd, P.chart p ∈ U) ∧
        IsRenormalizedValueAt k θ hF Λ t D δ P.graph V (D⁻¹ * x) :=
  h.exists_drawing hN (Manifold.OverHalfSpace.diffeomorph (2 + 1)
    (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞)
    (Manifold.ModelChange.preserves_equiv _ _ _) hU hne

end DGGPR

end
