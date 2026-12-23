/-
The value of a graph on the three-sphere whose copy in space is drawn by a word.
-/
import Canon.DGGPR.Proofs.StateSpace.Model.SphereGluing
import Canon.Homfly.GraphBasis.Proofs.Trade.SurgeryValue

/-!
# The value of a drawn graph on the three-sphere

Space is read in the three-sphere by the stereographic projection.  A graph of space that becomes,
after an isotopy, a drawing of a word has on the three-sphere the value of the word times the
power of the anomaly at the weight, divided by `D`.  Affine charts of space joined by a segment
of affine embeddings give isotopic graphs, so a drawing may be made in any such chart.

## Main results

* `SkeinStructure.GraphBasis.Pairing.isEmbeddingOn_ofCoords3_comp`: a drawing read in coordinates.
* `SkeinStructure.GraphBasis.Pairing.isIsotopic_affineChart`: graphs in affine charts.
* `SkeinStructure.GraphBasis.Pairing.closedValue_eq_of_isDrawing`: the value.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning Set Function
open Canon Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel
open DGGPR.StateSpace.SphereGluing (near)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

universe w v u v' u'

section Affine

/-- An injective affine map embeds space. -/
theorem isEmbeddingOn_affine {L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hL : Injective L)
    (b : EuclideanSpace ℝ (Fin 3)) : IsEmbeddingOn (𝓡 3) (fun p => L p + b) univ where
  isOpen := isOpen_univ
  smooth := (contMDiff_iff_contDiff.2 (L.contDiff.add contDiff_const)).contMDiffOn
  injOn := ((add_left_injective b).comp hL).injOn
  immersed p _ := by
    rw [mfderiv_eq_fderiv, (L.hasFDerivAt.add_const b).fderiv]
    exact hL

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Type u'}
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'}

/-- **Graphs in affine charts.**  Two affine charts of space whose segment of affine maps consists
of embeddings give isotopic graphs of a diagram. -/
theorem isIsotopic_affineChart (R : D.Realisation) (Λ : D.graph.Labelling κ Coupon)
    {L₀ L₁ : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)} {b₀ b₁ : EuclideanSpace ℝ (Fin 3)}
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, Injective ((1 - t) • L₀ + t • L₁))
    (h₀ : IsEmbeddingOn (𝓡 3) (fun p => L₀ p + b₀) univ)
    (h₁ : IsEmbeddingOn (𝓡 3) (fun p => L₁ p + b₁) univ) :
    (R.embedded Λ h₀ (subset_univ _) D.not_isFree_empty).IsIsotopic
      (R.embedded Λ h₁ (subset_univ _) D.not_isFree_empty) := by
  let f : ℝ → ℝ := Real.smoothTransition
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff
  let L : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun s =>
    (1 - f s) • L₀ + f s • L₁
  let χ : ℝ → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun s p =>
    L s p + ((1 - f s) • b₀ + f s • b₁)
  have hχ : ∀ s, IsEmbeddingOn (𝓡 3) (χ s) univ := fun s => isEmbeddingOn_affine
    (hL _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩) _
  let G := fun s => R.embedded Λ (hχ s) (subset_univ _) D.not_isFree_empty
  have hband : ∀ r : Fin D.graph.ribbons, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞
      fun q : ℝ × ℝ => R.band (𝓡 3) (χ q.1) r q.2 := by
    intro r
    have hp : ContDiff ℝ ∞ fun q : ℝ × ℝ => χ q.1 (D.strand r (dirParam (D.graph.dir r) q.2)) := by
      have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => D.strand r (dirParam (D.graph.dir r) q.2) :=
        ((D.strand_contDiff r).comp (contDiff_dirParam _)).comp contDiff_snd
      simp only [χ, L, add_apply, smul_apply]
      fun_prop
    have hv : ContDiff ℝ ∞ fun q : ℝ × ℝ => L q.1 (R.side r (dirParam (D.graph.dir r) q.2)) := by
      have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => R.side r (dirParam (D.graph.dir r) q.2) :=
        ((R.side_contDiff r).comp (contDiff_dirParam _)).comp contDiff_snd
      simp only [L, add_apply, smul_apply]
      fun_prop
    have h3 := hp.contMDiff.prodMk hv.contMDiff
    rw [chartedSpaceSelf_prod] at h3
    refine (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h3).congr fun q => ?_
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (χ q.1) _ _ = _
    rw [mfderiv_eq_fderiv, ((L q.1).hasFDerivAt.add_const _).fderiv]
    rfl
  have hsq : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun q : ℝ × ℝ × ℝ =>
      χ q.1 (D.plaque c (shear (R.g c) q.2)) := fun c => by
    refine contMDiff_iff_contDiff.2 ?_
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => D.plaque c (shear (R.g c) q.2) :=
      ((D.plaque_contDiff c).comp (contDiff_shear (R.isSquareShear.contDiff c))).comp contDiff_snd
    simp only [χ, L, add_apply, smul_apply]
    fun_prop
  have hco : ∀ s c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, R.coupon (hχ s) (subset_univ _) c q =
      χ s (D.plaque c (shear (R.g c) q)) := fun s c q hq =>
    R.coupon_eq (hχ s) _ c ((Icc_prod_eq (0 : ℝ × ℝ) 1).subset hq)
  have hstep : ClosedEmbeddedRibbonGraph.IsotopyStep (G 0) (G 1) := by
    refine ⟨fun i q => R.band (𝓡 3) (χ q.1) (Diagram.Realisation.loopIndex D i).1 q.2,
      fun i q => R.band (𝓡 3) (χ q.1) (Diagram.Realisation.edgeIndex D i).1 q.2,
      fun c q => χ q.1 (D.plaque c (shear (R.g c) q.2)), fun i => hband _,
      fun i => (hband _).contMDiffOn, hsq, fun s => ?_, fun i t => rfl, fun i t _ => rfl,
      fun c q hq => (hco 0 c q hq).symm, ?_⟩
    · exact ⟨G s, Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun i t => rfl, fun i t _ => rfl, hco s⟩
    · exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun i t => rfl, fun i t _ => rfl, hco 1⟩
  have hG : ∀ {ψ ψ' : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (_ : ψ = ψ')
      (hψ : IsEmbeddingOn (𝓡 3) ψ univ) (hψ' : IsEmbeddingOn (𝓡 3) ψ' univ),
      R.embedded Λ hψ (subset_univ _) D.not_isFree_empty =
        R.embedded Λ hψ' (subset_univ _) D.not_isFree_empty := by
    rintro ψ _ rfl _ _
    rfl
  rw [← hG (show χ 0 = fun p => L₀ p + b₀ by
      funext p; simp [χ, L, f, Real.smoothTransition.zero]) (hχ 0) h₀,
    ← hG (show χ 1 = fun p => L₁ p + b₁ by
      funext p; simp [χ, L, f, Real.smoothTransition.one]) (hχ 1) h₁]
  exact Relation.EqvGen.rel _ _ hstep

end Affine

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [IsModularCategory k C]
  [Fintype (Canon.SimpleClass C)] [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] {D : k}
  (hmod : TensorCat.IsModular k (TensorCat.otherTwist C))
  (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  (hD : D ^ 2 = TensorCat.premodularDim k (TensorCat.otherTwist C))

omit [Abelian C] [MonoidalPreadditive C] [BraidedCategory C] [Canon.RibbonCategory C] in
/-- A drawing in space, read in the coordinates of space, embeds. -/
theorem isEmbeddingOn_ofCoords3_comp
    (Q : InManifold.Drawing C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)) :
    IsEmbeddingOn (𝓡 3) (Skein.ofCoords3 ∘ Q.chart) Q.nhd where
  isOpen := Q.isOpen_nhd
  smooth := Skein.ofCoords3.contMDiff.comp_contMDiffOn Q.contMDiffOn_chart
  injOn := injective_ofCoords3.comp_injOn Q.injOn_chart
  immersed p hp := by
    obtain ⟨A, hA, -⟩ := Q.preservesAt_chart p hp
    rw [mfderiv_comp p ((Skein.ofCoords3.contMDiff (n := ∞)).mdifferentiableAt (by simp))
      ((Q.contMDiffOn_chart.contMDiffAt (Q.isOpen_nhd.mem_nhds hp)).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact injective_ofCoords3.comp fun a b h => A.injective ((hA a).trans (h.trans (hA b).symm))

include hmod hS hD in
/-- **The value of a drawn graph.**  If the graph of a closed cobordism on the three-sphere is the
reading of a drawing in space, and this drawing in coordinates is isotopic to a drawing of the
word `d`, its value is the power of the anomaly at the weight times `D⁻¹` times the value of
`d`. -/
theorem closedValue_eq_of_isDrawing
    (g : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := (DecoratedSurface.empty : DecoratedSurface C)) (BordismB.sphere 2)) (n : ℤ)
    (Q : InManifold.Drawing C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation))
    (R : Q.diagram.Realisation)
    (hfig : g.figure = ManifoldFigure.map (𝓡∂ (2 + 1)) near Q.graph.figure)
    {G' : ClosedGraph C}
    (hiso : (R.embedded Q.diagram.colourLabelling (isEmbeddingOn_ofCoords3_comp Q)
      Q.support_subset_nhd Q.diagram.not_isFree_empty).IsIsotopic G')
    {d : ClosedRibbonGraphDiagram C} (hdraw : IsDrawing (RibbonPicture.ofGraph G'.1) d) :
    closedValue k (TensorCat.otherTwist C) D ⟨BordismB.sphere 2, g, n⟩ =
      (D / gaussSumInv k C) ^ n * (D⁻¹ * diagramValue k d) := by
  let X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty :=
    ⟨BordismB.sphere 2, g, n⟩
  have hd : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) near p := fun p =>
    (DGGPR.StateSpace.SphereGluing.isLocalDiffeomorph_near p).mdifferentiableAt (by simp)
  have hQ : ∀ p ∈ Q.nhd,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Q.chart p := fun p hp =>
    (Q.contMDiffOn_chart.contMDiffAt (Q.isOpen_nhd.mem_nhds hp)).mdifferentiableAt (by simp)
  let P : InManifold.Drawing C X.toBordismB.orientation :=
    InManifold.Drawing.mk Q.diagram Q.nhd (near ∘ Q.chart) Q.isOpen_nhd Q.support_subset_nhd
      (DGGPR.StateSpace.SphereGluing.isLocalDiffeomorph_near.contMDiff.comp_contMDiffOn
        Q.contMDiffOn_chart)
      (DGGPR.StateSpace.SphereGluing.injective_near.comp_injOn Q.injOn_chart)
      fun p hp => (DGGPR.StateSpace.SphereGluing.preservesAt_near _).comp
        (Q.preservesAt_chart p hp) (hd _) (hQ p hp)
  have hP : X.HasClosedGraph P.graph :=
    (Figure.image_comp Q.chart near Q.diagram.figure (fun z hz => hQ _
      (Q.support_subset_nhd (Q.diagram.support_eq_figure.superset (Or.inl ⟨z, hz, rfl⟩))))
      fun z _ => hd _).trans hfig.symm
  let S3 : BordismB.ClosedOrientedManifold 3 := BordismB.ClosedOrientedManifold.sphere 3
  let e := (Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm
  have he : X.toBordismB.orientation.Preserves S3.orientation e :=
    CGP.preserves_diffeomorph_overHalfSpace_sphere.diffeomorph_symm
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; simp) (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one)
  have : ConnectedSpace X.toBordismB.carrier :=
    (Manifold.OverHalfSpace.diffeomorph 3
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).surjective.connectedSpace
      (Manifold.OverHalfSpace.diffeomorph 3
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).continuous
  let P' : InManifold.Drawing C S3.orientation := P.mapDiffeomorph e he
  have hchart : P'.chart = toSphereThree ∘ (Skein.ofCoords3 ∘ Q.chart) := funext fun p => by
    show e (near (Q.chart p)) = _
    rw [show near (Q.chart p) = Manifold.OverHalfSpace.diffeomorph 3
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ (CGP.stereoCoords (Q.chart p)) from rfl,
      Diffeomorph.symm_apply_apply, Function.comp_apply, Function.comp_apply,
      Knot.toSphereThree_eq_stereoInv]
    rfl
  let L : SpatialFramedLink := SurgeryExamples.emptyLink
  have hL : L.numComponents = 0 := rfl
  have hτ := Link.isOpenTubeFamily_of_numComponents_eq_zero (L := L.toLink) hL
  have : IsEmpty (Fin L.numComponents) := hL ▸ Fin.isEmpty
  let G := R.embedded Q.diagram.colourLabelling (isEmbeddingOn_ofCoords3_comp Q)
    Q.support_subset_nhd Q.diagram.not_isFree_empty
  have hdisj : Disjoint L.toFramedLink.image G.1.image := by
    rw [show L.toFramedLink.image = ∅ from by
      simp [FramedLink.image, FramedLink.support]; exact fun i => this.false i]
    exact empty_disjoint _
  have hcar : ∀ (χ : ℝ × ℝ × ℝ → S3.carrier) (_ : χ = toSphereThree ∘ (Skein.ofCoords3 ∘ Q.chart))
      (hχ : IsEmbeddingOn (𝓡 3) χ Q.nhd),
      EmbeddedRibbonGraph.IsCarriedBy
        (id ∘ toSphereThree : EuclideanSpace ℝ (Fin 3) → S3.carrier) G.1
        (R.embedded Q.diagram.colourLabelling hχ Q.support_subset_nhd
          Q.diagram.not_isFree_empty).1 := by
    rintro _ rfl hχ
    exact R.isCarriedBy_comp Q.diagram.colourLabelling (isEmbeddingOn_ofCoords3_comp Q)
      Q.support_subset_nhd hχ Q.support_subset_nhd Q.diagram.not_isFree_empty
      fun p _ => (contMDiff_toSphereThree.mdifferentiableAt (by simp))
  have : Infinite C := infinite_obj_of_isFusionCategory k (C := C)
  obtain ⟨ρ, hρ⟩ := (finite_range G.1.loopColour).infinite_compl.nonempty
  simp only [mem_compl_iff, mem_range, not_exists] at hρ
  have hg : L.toLink.IsSurgeryGluing S3.toOther.orientation (fun i => isEmptyElim i) id
      (fun i => isEmptyElim i) := by
    show L.toLink.IsSurgeryGluing (Manifold.sphereOrientation 3).toOther _ _ _
    rw [Manifold.toOther_sphereOrientation]
    exact Link.isSurgeryGluing_id_of_numComponents_eq_zero hL _ _
  refine (closedValue_eq_kirbyValue_of_reading hmod hS hD (X := X) S3 e he hP P'
    (P.mapDiffeomorph_graph e he) R L G hdisj
    ⟨hτ _, fun i => isEmptyElim i⟩ hg (hcar _ hchart P'.isEmbeddingOn) hρ).trans ?_
  rw [redLoops, kirbyValue_withLoops_of_forall_ne hρ,
    valueWithLoops_of_numComponents_eq_zero (G := G) hL, value_eq_of_isDrawing hiso hdraw,
    show L.sigmaPos = L.sigmaNeg from ?_, sub_self, zpow_zero, mul_one, hL, zero_add, pow_one]
  have hp : L.sigmaPos = 0 := Nat.le_zero.1 ((sigPos_le_finrank _).trans (by simp [hL]))
  have hn : L.sigmaNeg = 0 := Nat.le_zero.1 ((sigPos_le_finrank _).trans (by simp [hL]))
  rw [hp, hn]

end SkeinStructure.GraphBasis.Pairing

end
