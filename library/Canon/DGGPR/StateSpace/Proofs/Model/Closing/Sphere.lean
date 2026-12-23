/-
The value of a closed cobordism on the sphere with the graph of a drawing in bent space.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeClosed
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.DGGPR.Proofs.Spanning.Setting
import Canon.DGGPR.Proofs.StateSpace.Model.SphereGluing
import Canon.Lemmas.CGP.Modification.UnknotExample
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.RibbonGraph.AxisGerm
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.RoundGraph
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lyubashenko.Proofs.Bichrome.CutPresentation

/-!
# The sphere with a drawing in bent space

A smooth injective positive map of space agrees on the unit cube with a diffeomorphism of the
sphere.  So a closed cobordism which is the sphere with the image of a closed drawing under such a
map has as value a cut value of the drawing, up to the factors of its weight and of the sphere.

## Main results

* `FieldTheoryResults.DGGPR.exists_sphereDiffeomorph`: the diffeomorphism of the sphere.
* `FieldTheoryResults.DGGPR.exists_cutValue_eq_closed`: the value of the closed cobordism.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Metric DGGPR DGGPR.Spanning
open DGGPR.StateSpace.SphereGluing (near injective_near isLocalDiffeomorph_near)

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

/-- **A positive embedding of space on the cube of the sphere.**  It agrees on the unit cube with
a diffeomorphism of the sphere that preserves the orientation. -/
theorem exists_sphereDiffeomorph {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hinj : Function.Injective Φ)
    (hdet : ∀ p, 0 < det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0))
      (fderiv ℝ Φ p (0, 0, 1))) :
    ∃ g : (BordismB.sphere 2).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (BordismB.sphere 2).carrier,
      (BordismB.sphere 2).orientation.Preserves (BordismB.sphere 2).orientation g ∧
        ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, g (near p) = near (Φ p) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℝ × ℝ :=
    ContinuousLinearEquiv.equivOfInverse Knot.coords3 Skein.ofCoords3 Skein.ofCoords3_coords3
      Skein.coords3_ofCoords3
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℝ × ℝ :=
    e₀.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero))
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => e.symm (Φ (e v))
  have hd : ∀ x, fderiv ℝ f x =
      (e.symm : _ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp ((fderiv ℝ Φ (e x)).comp
        (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ)) := fun x =>
    (e.symm.hasFDerivAt.comp x
      ((hΦ.differentiable (by simp) (e x)).hasFDerivAt.comp x e.hasFDerivAt)).fderiv
  have hdetf : ∀ x, 0 < (fderiv ℝ f x).det := fun x => by
    rw [hd, ContinuousLinearMap.det]
    have h := LinearMap.det_conj (fderiv ℝ Φ (e x) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
      e.symm.toLinearEquiv
    refine lt_of_lt_of_eq (hdet (e x)) ?_
    rw [det3_eq_det, ← h]
    rfl
  obtain ⟨h, K, hK, hout, hball⟩ :=
    Manifold.exists_compactlySupported_diffeomorph_eqOn_ball (f := f) isOpen_univ (subset_univ _)
      ((e.symm.contDiff.comp (hΦ.comp e.contDiff)).contDiffOn)
      (fun a _ b _ hab => e.injective (hinj (e.symm.injective hab)))
      (fun x _ => (LinearMap.equivOfDetNeZero _ (hdetf x).ne').bijective) (hdetf 0)
  obtain ⟨g, hg, hgi, -⟩ := Manifold.exists_diffeomorph_extend_ball
    (M := (BordismB.sphere 2).carrier) (I := 𝓡∂ (2 + 1)) (i := fun v => near (e v))
    (fun v => IsLocalDiffeomorphAt.comp _ _ (e.toDiffeomorph.isLocalDiffeomorph v)
      (isLocalDiffeomorph_near _))
    (injective_near.comp e.injective) h hK hout
  refine ⟨g, hg _, fun p hp => ?_⟩
  have hp' : e.symm p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq,
      Real.sqrt_le_one, Fin.sum_univ_three]
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hp
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
    have he : e.symm p = e₀.symm ((2⁻¹ : ℝ) • p) := e.injective <| by
      rw [e.apply_symm_apply]
      show p = (2 : ℝ) • e₀ (e₀.symm ((2⁻¹ : ℝ) • p))
      rw [e₀.apply_symm_apply, smul_inv_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
    simp [he, e₀, Skein.ofCoords3_apply, abs_of_nonneg, h1, h2, h3]
    nlinarith
  have := hgi (e.symm p)
  rw [hball _ hp'] at this
  simpa [f] using this

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The value of the sphere with a drawing in bent space** is a cut value of the drawing, up to
the factors of the weight and of the sphere. -/
theorem exists_cutValue_eq_closed (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (hI : Lyubashenko.IsNonzeroIntegral hF Λ) (hθ : TensorCat.IsRibbon θ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hX : X.IsAdmissible)
    {ψ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (BordismB.sphere 2).carrier}
    (hψ : X.toBordismB.orientation.Preserves (BordismB.sphere 2).orientation ψ)
    {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hinj : Function.Injective Φ)
    (hdet : ∀ p, 0 < det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0))
      (fderiv ℝ Φ p (0, 0, 1)))
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {r : Fin G.graph.ribbons} (hr : Projective (G.colouring.ribbon r))
    (hfig : X.graph.figure.map ψ = Figure.image (𝓡∂ (2 + 1)) (near ∘ Φ) G.figure) :
    ∃ (κ : Fin 0 → Fin G.graph.ribbons) (x : k),
      Lyubashenko.IsCutValueAt k θ hF Λ t G κ (G.colouring.ribbon r) x ∧
        Z X = (D / dm) ^ X.weight * (D⁻¹ * x) := by
  have hc : ConnectedSpace X.toBordismB.carrier :=
    have : SimplyConnectedSpace (BordismB.sphere 2).carrier :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    ψ.symm.surjective.connectedSpace ψ.symm.continuous
  obtain ⟨T, hT, hst, hval⟩ := hZ.closed X hX hc
  obtain ⟨e, he, hproj⟩ := exists_projective_strand hX hT
  obtain ⟨-, hN, -⟩ := hst e he hproj
  set κ : Fin 0 → Fin G.graph.ribbons := Fin.elim0
  obtain ⟨x, hx⟩ := Lyubashenko.Bichrome.exists_isCutValueAt k hθ hF Λ t
    (κ := κ) (fun a => a.elim0) (fun a => a.elim0) (r := r) (by simp) hr hI ht
  refine ⟨κ, x, hx, hval (G.colouring.ribbon r) (D⁻¹ * x) ?_⟩
  obtain ⟨g, hg, hgΦ⟩ := exists_sphereDiffeomorph hΦ hinj hdet
  let S := (CGP.halfSpaceSphereGraph G).mapDiffeomorph g hg
  have hcube : ∀ p ∈ G.support, p ∈ openCube := fun p hp =>
    RibbonGraphB.support_subset_openCube_of_pts_eq_empty G rfl rfl hp
  have hnear : ∀ p ∈ openCube, g (near p) = near (Φ p) := fun p hp => by
    simp only [openCube, openSquare, mem_prod, mem_Ioo, mem_ofPred_eq] at hp
    exact hgΦ p ⟨⟨hp.1.1.1.le, hp.1.2.1.le, hp.2.1.le⟩, hp.1.1.2.le, hp.1.2.2.le, hp.2.2.le⟩
  have hS : S.figure = X.graph.figure.map ψ := by
    rw [hfig, InManifold.mapDiffeomorph_figure_eq_image
      (CGP.StandingUnknot.figure_halfSpaceSphereGraph G) g hg]
    refine figureImage_congr (fun z hz => ?_) fun w hw q =>
      hnear _ (hcube _ (G.support_eq_figure.symm ▸ Or.inr (mem_biUnion hw ⟨q, rfl⟩)))
    filter_upwards [RibbonGraphB.isOpen_openCube.mem_nhds
      (hcube _ (G.support_eq_figure.symm ▸ Or.inl ⟨z, hz, rfl⟩))] with p hp using hnear p hp
  have hST : S = T.mapDiffeomorph ψ hψ := InManifold.ext_figure
    (hS.trans (congrArg (BordismFigure.map ψ) hT).symm)
  have hback : S.mapDiffeomorph ψ.symm hψ.diffeomorph_symm = T := by
    have c₁ := (InManifold.carries_mapDiffeomorph T ψ hψ).symm
    have c₂ := InManifold.carries_mapDiffeomorph (T.mapDiffeomorph ψ hψ) ψ.symm
      hψ.diffeomorph_symm
    rw [hST]
    exact InManifold.ext_figure (Prod.ext (c₂.1.trans c₁.1.symm)
      ((InManifold.carries_iff.1 c₂).2.trans (InManifold.carries_iff.1 c₁).2.symm))
  refine ⟨hN, 0, CGP.emptyLink, CGP.emptyTube, _, G, κ, x,
    hback ▸ ((CGP.isSurgeryPresentation_halfSpaceSphereGraph G κ).comp_diffeomorph g
      hg).comp_diffeomorph ψ.symm hψ.diffeomorph_symm, hx, ?_⟩
  simp [Matrix.signature, Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty]

end FieldTheoryResults.DGGPR

end
