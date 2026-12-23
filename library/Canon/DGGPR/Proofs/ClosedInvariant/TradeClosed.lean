/-
Closed connected cobordisms that differ by surgery on the core of a tube.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.ClosedTransfer
import Canon.DGGPR.Proofs.ClosedInvariant.CarriedDrawing
import Canon.DGGPR.Proofs.Spanning.Setting
import Canon.Lyubashenko.Proofs.Bichrome.ReadingValue
import Canon.Lyubashenko.Proofs.Bichrome.SurgeryTrade

/-!
# Surgery in a closed connected decorated cobordism

An extension of the invariant takes on a closed connected admissible cobordism the normalised
red value of any presentation that reads its graph, in any model of the manifold.  So if a surgery
along tubes carries a graph off their cores onto the graph of the result, the value of the result
is, up to powers of `D` and `D / dm`, that of a presentation of the first manifold with the cores
in red.

## Main results

* `DGGPR.Spanning.isCarriedBy_of_image_eq`: local diffeomorphisms carry drawings with equal
  figures.
* `DGGPR.Spanning.IsInvariantExtension.eq_redValue_of_reading`.
* `DGGPR.Spanning.IsInvariantExtension.exists_eq_surgeryValue`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function
open Canon TensorCat Lyubashenko.Contraction Lyubashenko.Bichrome

noncomputable section

universe v u

namespace DGGPR.Spanning

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dp dm D : k}
  {hF : IsDualCoend (𝟭 C) F i}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

omit [IsAlgClosed k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [Preadditive C] in
/-- The graph of a closed admissible connected cobordism has a projective colour. -/
theorem exists_projective_strand
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hX : X.IsAdmissible) [ConnectedSpace X.toBordismB.carrier]
    {T : InManifold C X.toBordismB.orientation} (hT : X.HasClosedGraph T) :
    ∃ e ∈ T.strands, Projective e.2.2.2 := by
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  obtain ⟨x⟩ := (inferInstance : ConnectedSpace X.toBordismB.carrier).toNonempty
  obtain ⟨h, ρ, s, hs, -, hp⟩ := hX x (disjoint_right.2 fun _ ⟨p, _⟩ => isEmptyElim p)
  have hm : pushPoint (X.graph.chart h) (X.graph.diagram.strand ρ s,
      (1 * outward (X.graph.diagram.graph.dir ρ)) • deriv (X.graph.diagram.strand ρ) s,
      (1 : ℝ) • X.graph.diagram.framing ρ s + (0 : ℝ) • deriv (X.graph.diagram.strand ρ) s,
      X.graph.diagram.colouring.ribbon ρ) ∈ T.figure.1 := by
    rw [show T.figure = X.graph.figure from hT]
    exact (X.graph.mem_figure_fst_iff _).2 ⟨h, _, ⟨ρ, s, Ioo_subset_Icc_self hs, 1, one_pos, 1,
      one_pos, 0, rfl⟩, X.support_diagram_subset_openCube
        (Or.inl (mem_iUnion.2 ⟨ρ, s, Ioo_subset_Icc_self hs, rfl⟩)), rfl⟩
  exact ⟨_, hm, hp⟩

/-- **An extension of the invariant on a reading.**  Let `f` be an orientation-preserving
diffeomorphism of a closed connected admissible cobordism onto `M` and `Q` a drawing of the image
of the graph.  For all but finitely many red colours, the value is the power of `D / dm` at the
weight times the normalised value of every reading onto `Q`. -/
theorem IsInvariantExtension.eq_redValue_of_reading (hC : IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (hΛ : Λ ≠ 0) (hΛi : IsTwoSidedIntegral m ε Λ)
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    (hd : dp * dm ≠ 0) (hD : D ^ 2 = dp * dm)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hX : X.IsAdmissible) [hc : ConnectedSpace X.toBordismB.carrier]
    (M : BordismB.ClosedOrientedManifold 3)
    (f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
    (hf : X.toBordismB.orientation.Preserves M.orientation f)
    {T : InManifold C X.toBordismB.orientation} (hT : X.HasClosedGraph T)
    (Q : InManifold.Drawing C M.orientation) (hQ : Q.graph = T.mapDiffeomorph f hf)
    (RQ : Q.diagram.Realisation) :
    letI := toOtherRibbonCategory θ hθ
    ∃ S : Set C, S.Finite ∧ ∀ ρ ∉ S, ∀ (L : Canon.SpatialFramedLink)
        (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
        (ψ : Canon.SphereThree → M.toOther.carrier)
        (σ : Fin L.numComponents → ℝ × ℂ → M.toOther.carrier)
        (G : Canon.Skein.RibbonLevel.ClosedGraph C)
        (hd : Disjoint L.toFramedLink.image G.1.image),
      L.toLink.HasTubeFramings τ L.framingNumber →
      L.toLink.IsSurgeryGluing M.toOther.orientation τ ψ σ →
      Canon.EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ Canon.toSphereThree) G.1
        (RQ.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
          Q.diagram.not_isFree_empty).1 →
      IsAdmissibleGraph (fun W => W = ρ) (isProjective C) G →
      Z X = (D / dm) ^ X.weight *
        ((D ^ (L.numComponents + 1))⁻¹ * (dm / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
          graphValue (toRightCoendLeg i) Λ (fun W => W = ρ) (fun P f => t P f)
            (Canon.RibbonValue.redLoops ρ G L hd)) := by
  let _ := toOtherRibbonCategory θ hθ
  have : ConnectedSpace M.carrier := f.surjective.connectedSpace f.continuous
  obtain ⟨T', hT', hex, hval⟩ := hZ.closed X hX hc
  obtain rfl : T' = T := InManifold.ext_figure (hT'.trans hT.symm)
  obtain ⟨a, ha, hP⟩ := exists_projective_strand hX hT
  obtain ⟨z, hz⟩ := hex a ha hP
  have hXz := hval _ z hz
  obtain ⟨hN, n, L₀, Tb, φ, G₀, κ, x, hpres, hcut⟩ := hz
  have hM : Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) (T'.mapDiffeomorph f hf)
      a.2.2.2 z := ⟨hN, n, L₀, Tb, _, G₀, κ, x, hpres.comp_diffeomorph f hf, hcut⟩
  have he : Canon.IsOrientationPreserving M.toOther.orientation M.orientation.toOther
      (Diffeomorph.refl (𝓡 3) M.carrier ∞) :=
    Canon.isOrientationPreserving_id _
  obtain ⟨S, hS, h⟩ := Lyubashenko.eq_redValue_of_reading hC h1 hθ hu hF hm hε hθF hΛ hΛi hdp hdm
    hd hD ht (T'.mapDiffeomorph f hf)
    (InManifold.exists_strand_mapDiffeomorph f hf ⟨a, ha, hP⟩) M.toOther
    (Diffeomorph.refl (𝓡 3) M.carrier ∞) he Q hQ RQ hM
  exact ⟨S, hS, fun ρ hρ L τ ψ σ G hd' hτ hg hc hA => hXz.trans
    (congrArg _ (h ρ hρ L τ ψ σ G hd' hτ hg hc hA))⟩

/-- **The value of a surgery.**  A surgery along tubes in a model of a closed connected
admissible cobordism carries a drawing off the cores onto the graph of `Y`.  Then for all but
finitely many red colours, and every presentation with the cores in its exterior and reading the
drawing, `Y` has the normalised value of the presentation with the cores in red, times a power of
`D⁻¹` and a power of `D / dm` at the weight and the change of signature. -/
theorem IsInvariantExtension.exists_eq_surgeryValue (hC : IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (hΛ : Λ ≠ 0) (hΛi : IsTwoSidedIntegral m ε Λ)
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    (hd : dp * dm ≠ 0) (hD : D ^ 2 = dp * dm)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    {Y : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hY : Y.IsAdmissible) [ConnectedSpace Y.toBordismB.carrier]
    (M N : BordismB.ClosedOrientedManifold 3)
    (f : Y.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier)
    (hf : Y.toBordismB.orientation.Preserves N.orientation f) {n : ℕ}
    {ϑ : Fin n → Circle × ℂ → M.toOther.carrier} {ϑ' : Fin n → Circle × ℂ → N.toOther.carrier}
    {φ : M.toOther.carrier → N.toOther.carrier}
    {T : InManifold C Y.toBordismB.orientation} (hT : Y.HasClosedGraph T)
    (hgl : IsFramedSurgeryGluing M.toOther.orientation N.toOther.orientation ϑ ϑ' φ)
    (P : InManifold.Drawing C M.orientation) (RP : P.diagram.Realisation)
    (hoff : Disjoint (P.chart '' P.diagram.support) (⋃ j, coreCircle (ϑ j)))
    (hfig : RibbonGraphB.Figure.image (𝓡 3) (φ ∘ P.chart) P.diagram.figure =
      (T.mapDiffeomorph f hf).figure) :
    letI := toOtherRibbonCategory θ hθ
    ∃ S : Set C, S.Finite ∧ ∀ ρ ∉ S, ∀ (L : Canon.SpatialFramedLink)
        (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
        (ψ : Canon.SphereThree → M.toOther.carrier)
        (σ : Fin L.numComponents → ℝ × ℂ → M.toOther.carrier)
        (R : Canon.Skein.RibbonLevel.ClosedGraph C)
        (_ : Disjoint L.toFramedLink.image R.1.image),
      L.toLink.HasTubeFramings τ L.framingNumber →
      L.toLink.IsSurgeryGluing M.toOther.orientation τ ψ σ →
      Canon.EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ Canon.toSphereThree) R.1
        (RP.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
          P.diagram.not_isFree_empty).1 →
      IsAdmissibleGraph (fun W => W = ρ) (isProjective C) R →
      (∀ j (t : ℝ), ∃ x ∉ L.toLink.image,
        ψ (toSphereThree x) = ϑ j (Link.tubeCover (t, 0))) →
      ∃ (T : SpatialFramedLink) (e : Fin L.numComponents ⊕ Fin n ≃ Fin T.numComponents)
        (K : SpatialFramedLink) (eK : Fin n ≃ Fin K.numComponents)
        (hK : Disjoint K.toFramedLink.image R.1.image)
        (hL : Disjoint L.toFramedLink.image (RibbonValue.redLoops ρ R K hK).1.image),
        (∀ i i', T.linkingMatrix (e (.inl i)) (e (.inl i')) = L.linkingMatrix i i') ∧
        (∀ u, hgl.link.isEmbeddedTubeFamily.values u ∈
          linkingRelation (T.linkingMatrix.submatrix e e)) ∧
        (∀ j t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
          ⟨K.curve (eK j) t, K.framing (eK j) t⟩ =
            tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (ϑ j ∘ Link.tubeCover)
              ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩) ∧
        Z Y = (D ^ n)⁻¹ * (D / dm) ^ (Y.weight -
            (((T.sigmaPos : ℤ) - T.sigmaNeg) - ((L.sigmaPos : ℤ) - L.sigmaNeg))) *
          ((D ^ (L.numComponents + 1))⁻¹ * (dm / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
            graphValue (toRightCoendLeg i) Λ (fun W => W = ρ) (fun P f => t P f)
              (RibbonValue.redLoops ρ (RibbonValue.redLoops ρ R K hK) L hL)) := by
  let _ := toOtherRibbonCategory θ hθ
  have : ConnectedSpace N.carrier := f.surjective.connectedSpace f.continuous
  obtain ⟨a, ha, hP⟩ := exists_projective_strand hY hT
  obtain ⟨b, hb, hPb⟩ := InManifold.exists_strand_mapDiffeomorph (o' := N.orientation) f hf
    ⟨a, ha, hP⟩
  obtain ⟨Q, hQ⟩ := (T.mapDiffeomorph f hf).exists_graph_eq
  obtain ⟨RQ⟩ := Q.diagram.exists_realisation
  have hgood : ∀ x ∈ (⋃ j, coreCircle (ϑ j))ᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x :=
    fun x hx => hgl.isSurgeryExchange.isLocalDiffeomorphAt x (tubeCores_comp_tubeCover ϑ ▸ hx)
  have hQfig : RibbonGraphB.Figure.image (𝓡 3) Q.chart Q.diagram.figure =
      (T.mapDiffeomorph f hf).figure := by
    rw [← Q.figure_graph, hQ]
  have hclosed : IsClosed (⋃ j, coreCircle (ϑ j)) := by
    rw [← tubeCores_comp_tubeCover]
    exact hgl.isSurgeryExchange.source_tubes.isCompact_tubeCores.isClosed
  have hY' := isCarriedBy_of_image_eq (N := N) hclosed.isOpen_compl hgood hgl.injOn
    (fun x hx => (M.orientation.preservesAt_iff_other N.orientation φ x).2
      (hgl.orientation x fun j hj => hx (mem_iUnion.2 ⟨j, hj⟩))) P RP
    (fun x hx => disjoint_left.1 hoff hx) Q RQ (hfig.trans hQfig.symm)
  obtain ⟨m', Lk, Tb, φ', G', κ', hpres⟩ := CGP.exists_isSurgeryPresentation (T.mapDiffeomorph f hf)
  obtain ⟨R'⟩ := hpres.rest.exists_realisation
  have he : Canon.IsOrientationPreserving N.toOther.orientation N.orientation.toOther
      (Diffeomorph.refl (𝓡 3) N.carrier ∞) :=
    Canon.isOrientationPreserving_id _
  obtain ⟨τ₀, σ₀, hτ₀, hg₀⟩ := hpres.exists_gluing_copy he
  have hc₀ := hpres.isCarriedBy_embedded R' Q hQ RQ (Diffeomorph.refl (𝓡 3) N.carrier ∞)
    hpres.rest.colourLabelling Q.diagram.colourLabelling id (fun _ => rfl) (fun _ => rfl)
    fun c c' hl hb' => Q.diagram.colourLabelling_lab_eq hpres.rest hl hb'
  obtain ⟨S, hS, hval⟩ := hZ.eq_redValue_of_reading hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD ht
    hY N f hf hT Q hQ RQ
  refine ⟨S ∪ range G'.colouring.ribbon, hS.union (finite_range _),
    fun ρ hρ L τ ψ σ R hR hτ hg hc hA hcore => ?_⟩
  simp only [mem_union, mem_range, not_or, not_exists] at hρ
  obtain ⟨T', e, K, eK, hK, hL, hblock, hvals, hband, heq⟩ :=
    (redLaws_of_unimodular hC h1 hθ hu hF hm hε hθF hΛi hdp hdm hd ht
      (red := fun W => W = ρ) (ρ := ρ) rfl).normalised_eq_of_surgeryTrade hgl hτ hg hcore hR hA hc
        (by rwa [RP.image_embedded]) hY' hτ₀ hg₀
        (Lyubashenko.disjoint_framedLink_restGraph hpres R') hc₀ ((sq D).symm.trans hD)
  refine ⟨T', e, K, eK, hK, hL, hblock, hvals, hband, ?_⟩
  rw [hval ρ hρ.1 _ τ₀ _ σ₀ _ (Lyubashenko.disjoint_framedLink_restGraph hpres R') hτ₀ hg₀ hc₀
    (Lyubashenko.isAdmissibleGraph_restGraph hpres R' (fun r _ => hρ.2 r) hb hPb), heq]
  have hD0 : D ≠ 0 := fun h => hd (by rw [← hD, h]; simp)
  rw [zpow_sub₀ (div_ne_zero hD0 fun h => hd (by rw [h, mul_zero])), ← inv_div D dm, inv_zpow,
    div_eq_mul_inv ((D / dm) ^ Y.weight), inv_zpow (D / dm)]
  ring

end DGGPR.Spanning

end
