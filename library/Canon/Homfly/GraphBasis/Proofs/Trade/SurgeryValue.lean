/-
The closed values of the two cobordisms of a surgery trade, read in space.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.CarriedDrawing
import Canon.DGGPR.Proofs.ClosedInvariant.TradeModel
import Canon.Homfly.GraphBasis.Proofs.Closed.Reading
import Canon.Homfly.GraphBasis.Proofs.Closed.Unique
import Canon.Lyubashenko.Proofs.Bichrome.SurgeryTrade

/-!
# The closed values of a surgery trade

The closed value is read from any surgery in space.  Hence, if a presentation of the first
manifold of a trade reads the traded graph off the core so that with the core in the Kirby colour
it has the value of the first cobordism, the value of the second is `D⁻¹` times a power of the
anomaly, at the weights and the change of signature, times that of the first.

## Main results

* `SkeinStructure.GraphBasis.closedValue_eq_kirbyValue_of_reading`
* `SkeinStructure.GraphBasis.exists_closedValue_eq_surgeryValue`
* `SkeinStructure.GraphBasis.closedValue_eq_mul_of_reading`
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning Set Function
open Canon Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel

noncomputable section

namespace SkeinStructure.GraphBasis

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [IsModularCategory k C]
  [Fintype (Canon.SimpleClass C)] [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] {D : k}
  (hmod : TensorCat.IsModular k (TensorCat.otherTwist C))
  (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  (hD : D ^ 2 = TensorCat.premodularDim k (TensorCat.otherTwist C))

include hmod hS hD

/-- **The closed value of a reading.**  Let `f` be an orientation-preserving diffeomorphism of a
connected closed cobordism onto `M` and `Q` a drawing of the image of the graph.  The value is the
power of the anomaly at the weight times the normalised Kirby value of every reading onto `Q` and
of every colour that is on no loop of the reading. -/
theorem closedValue_eq_kirbyValue_of_reading {X : Closed C}
    [hc : ConnectedSpace X.toBordismB.carrier] (M : BordismB.ClosedOrientedManifold 3)
    (f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
    (hf : X.toBordismB.orientation.Preserves M.orientation f)
    {T : InManifold C X.toBordismB.orientation} (hT : X.HasClosedGraph T)
    (Q : InManifold.Drawing C M.orientation) (hQ : Q.graph = T.mapDiffeomorph f hf)
    (RQ : Q.diagram.Realisation) {ρ : C} (L : SpatialFramedLink)
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : SphereThree → M.toOther.carrier} {σ : Fin L.numComponents → ℝ × ℂ → M.toOther.carrier}
    (G : ClosedGraph C) (hd : Disjoint L.toFramedLink.image G.1.image)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing M.toOther.orientation τ ψ σ)
    (hcar : Canon.EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) G.1
      (RQ.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
        Q.diagram.not_isFree_empty).1)
    (hρ : ∀ i, G.1.loopColour i ≠ ρ) :
    closedValue k (TensorCat.otherTwist C) D X = (D / gaussSumInv k C) ^ X.weight *
      ((D ^ (L.numComponents + 1))⁻¹ * (gaussSumInv k C / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
        kirbyValue k ρ (redLoops ρ G L hd)) := by
  obtain ⟨T', hT', ⟨z, hz⟩, hval⟩ :=
    exists_closedValue_eq hmod hS hD (hasUniqueInvariant hmod) X hc
  obtain rfl : T' = T := InManifold.ext_figure (hT'.trans hT.symm)
  have : ConnectedSpace M.carrier := f.surjective.connectedSpace f.continuous
  have : Nonempty M.carrier := ConnectedSpace.toNonempty
  have he : Canon.IsOrientationPreserving M.toOther.orientation M.orientation.toOther
      (Diffeomorph.refl (𝓡 3) M.carrier ∞) :=
    Canon.isOrientationPreserving_id _
  rw [hval z hz, gaussSum_neg_one_eq, redLoops, kirbyValue_withLoops_of_forall_ne hρ]
  exact congrArg _ (eq_valueWithLoops_of_reading (isGraphInvariant_mapDiffeomorph hz f hf)
    M.toOther (Diffeomorph.refl (𝓡 3) M.carrier ∞) he Q hQ RQ L G hd hτ hg
    (by simpa using hcar))

/-- **The value of a surgery.**  A surgery along tubes in a model carries a drawing off the cores
onto the graph of the connected closed cobordism `Y`.  For all but finitely many colours `ρ`, and
every presentation with the cores in its exterior and reading the drawing without loops of colour
`ρ`, `Y` has the normalised Kirby value of the presentation with the cores as further loops, times
powers of `D⁻¹` and of the anomaly. -/
theorem exists_closedValue_eq_surgeryValue {Y : Closed C} [ConnectedSpace Y.toBordismB.carrier]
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
    ∃ S : Set C, S.Finite ∧ ∀ ρ ∉ S, ∀ (L : SpatialFramedLink)
        (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
        (ψ : SphereThree → M.toOther.carrier)
        (σ : Fin L.numComponents → ℝ × ℂ → M.toOther.carrier)
        (R : ClosedGraph C)
        (_ : Disjoint L.toFramedLink.image R.1.image),
      L.toLink.HasTubeFramings τ L.framingNumber →
      L.toLink.IsSurgeryGluing M.toOther.orientation τ ψ σ →
      Canon.EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) R.1
        (RP.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
          P.diagram.not_isFree_empty).1 →
      (∀ j (t : ℝ), ∃ x ∉ L.toLink.image,
        ψ (toSphereThree x) = ϑ j (Link.tubeCover (t, 0))) →
      ∃ (T : SpatialFramedLink) (e : Fin L.numComponents ⊕ Fin n ≃ Fin T.numComponents)
        (K : SpatialFramedLink) (eK : Fin n ≃ Fin K.numComponents)
        (hK : Disjoint K.toFramedLink.image R.1.image)
        (hL : Disjoint L.toFramedLink.image (redLoops ρ R K hK).1.image),
        (∀ i i', T.linkingMatrix (e (.inl i)) (e (.inl i')) = L.linkingMatrix i i') ∧
        (∀ u, hgl.link.isEmbeddedTubeFamily.values u ∈
          linkingRelation (T.linkingMatrix.submatrix e e)) ∧
        (∀ j t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
          ⟨K.curve (eK j) t, K.framing (eK j) t⟩ =
            tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (ϑ j ∘ Link.tubeCover)
              ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩) ∧
        closedValue k (TensorCat.otherTwist C) D Y =
          (D ^ n)⁻¹ * (D / gaussSumInv k C) ^ (Y.weight -
              (((T.sigmaPos : ℤ) - T.sigmaNeg) - ((L.sigmaPos : ℤ) - L.sigmaNeg))) *
            ((D ^ (L.numComponents + 1))⁻¹ *
              (gaussSumInv k C / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
              kirbyValue k ρ (redLoops ρ (redLoops ρ R K hK) L hL)) := by
  have hD' : D ^ 2 = Canon.gaussSum k C * gaussSumInv k C :=
    hD.trans premodularDim_eq_gaussSum_mul
  have : ConnectedSpace N.carrier := f.surjective.connectedSpace f.continuous
  have : Nonempty N.carrier := ConnectedSpace.toNonempty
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
  obtain ⟨m', Lk, Tb, φ', G', κ', hpres⟩ :=
    CGP.exists_isSurgeryPresentation (T.mapDiffeomorph f hf)
  obtain ⟨R'⟩ := hpres.rest.exists_realisation
  have he : Canon.IsOrientationPreserving N.toOther.orientation N.orientation.toOther
      (Diffeomorph.refl (𝓡 3) N.carrier ∞) :=
    Canon.isOrientationPreserving_id _
  obtain ⟨τ₀, σ₀, hτ₀, hg₀⟩ := hpres.exists_gluing_copy he
  have hc₀ := hpres.isCarriedBy_embedded R' Q hQ RQ (Diffeomorph.refl (𝓡 3) N.carrier ∞)
    hpres.rest.colourLabelling Q.diagram.colourLabelling id (fun _ => rfl) (fun _ => rfl)
    fun c c' hl hb' => Q.diagram.colourLabelling_lab_eq hpres.rest hl hb'
  refine ⟨range (Lyubashenko.restGraph hpres R').1.loopColour, finite_range _,
    fun ρ hρ L τ ψ σ R hR hτ hg hc hcore => ?_⟩
  simp only [mem_range, not_exists] at hρ
  obtain ⟨T', e, K, eK, hK, hL, hblock, hvals, hband, heq⟩ :=
    (redLaws_kirbyValue k ρ).normalised_eq_of_surgeryTrade hgl hτ hg hcore hR trivial hc
      (by rwa [RP.image_embedded]) hY' hτ₀ hg₀
      (Lyubashenko.disjoint_framedLink_restGraph hpres R') hc₀ ((sq D).symm.trans hD')
  refine ⟨T', e, K, eK, hK, hL, hblock, hvals, hband, ?_⟩
  rw [closedValue_eq_kirbyValue_of_reading hmod hS hD N f hf hT Q hQ RQ _ _
    (Lyubashenko.disjoint_framedLink_restGraph hpres R') hτ₀ hg₀ hc₀ hρ, heq]
  have hD0 : D ≠ 0 := ne_zero_of_sq_eq hD'
  have hδ : D / gaussSumInv k C ≠ 0 := div_ne_zero hD0
    (gaussSumInv_ne_zero (k := k) (C := C) IsModularCategory.isUnit_sMatrix)
  rw [zpow_sub₀ hδ, ← inv_div D (gaussSumInv k C), inv_zpow,
    div_eq_mul_inv ((D / gaussSumInv k C) ^ Y.weight), inv_zpow (D / gaussSumInv k C)]
  ring

variable {R : FreeMonoidalCategory (C × Bool)}
  {f₀ : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj R} {G : C} {V W : Closed C}
  {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier}
  {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier} {U : Set (ℝ × ℝ × ℝ)}
  {graph rest : BordismFigure C V.toBordismB.carrier}

/-- **The value of a trade from one reading.**  If some presentation of the first manifold reads
every drawing of the traded graph so that with the core in the Kirby colour it has the value of
`V`, then the value of `W` is `D⁻¹ δ ^ (n_W - n_V - Δσ)` times that of `V`, for the anomaly
`δ = D / Δ`. -/
theorem closedValue_eq_mul_of_reading (h : IsSurgeryTrade R f₀ G V W τ σ ψ χ U graph rest)
    [ConnectedSpace V.toBordismB.carrier] (M : BordismB.ClosedOrientedManifold 3)
    (fV : V.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
    (hV : V.toBordismB.orientation.Preserves M.orientation fV)
    (hread : ∀ (P : InManifold.Drawing C M.orientation) (RP : P.diagram.Realisation),
      Disjoint (P.chart '' P.diagram.support) (⋃ j, coreCircle (fV ∘ τ j)) →
      RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (fV.symm ∘ P.chart) P.diagram.figure = graph →
      ∀ S : Set C, S.Finite → ∃ ρ ∉ S, ∃ (L : SpatialFramedLink)
          (t' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
          (p : SphereThree → M.toOther.carrier)
          (s : Fin L.numComponents → ℝ × ℂ → M.toOther.carrier) (G' : ClosedGraph C),
        Disjoint L.toFramedLink.image G'.1.image ∧
        L.toLink.HasTubeFramings t' L.framingNumber ∧
        L.toLink.IsSurgeryGluing M.toOther.orientation t' p s ∧
        Canon.EmbeddedRibbonGraph.IsCarriedBy (p ∘ toSphereThree) G'.1
          (RP.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
            P.diagram.not_isFree_empty).1 ∧
        (∀ j (u : ℝ), ∃ x ∉ L.toLink.image,
          p (toSphereThree x) = fV (τ j (Link.tubeCover (u, 0)))) ∧
        ∀ (K : SpatialFramedLink) (eK : Fin 1 ≃ Fin K.numComponents)
          (hK : Disjoint K.toFramedLink.image G'.1.image)
          (hL : Disjoint L.toFramedLink.image (redLoops ρ G' K hK).1.image),
          (∀ j u, tangentMap (𝓡 3) (𝓡 3) (p ∘ toSphereThree)
            ⟨K.curve (eK j) u, K.framing (eK j) u⟩ =
              tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ((fV ∘ τ j) ∘ Link.tubeCover)
                ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩) →
          closedValue k (TensorCat.otherTwist C) D V = (D / gaussSumInv k C) ^ V.weight *
            ((D ^ (L.numComponents + 1))⁻¹ *
              (gaussSumInv k C / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
              kirbyValue k ρ (redLoops ρ (redLoops ρ G' K hK) L hL))) :
    ∃ (hθ' : IsEmbeddedTubeFamily fun j => fV ∘ τ j) (l : ℕ)
      (A : Matrix (Fin l ⊕ Fin 1) (Fin l ⊕ Fin 1) ℤ), A.IsSymm ∧
      (∀ u, hθ'.values u ∈ linkingRelation A) ∧
      closedValue k (TensorCat.otherTwist C) D W =
        D⁻¹ * (D / gaussSumInv k C) ^ (W.weight - V.weight -
          (IntegralForm.signature A - IntegralForm.signature A.toBlocks₁₁)) *
        closedValue k (TensorCat.otherTwist C) D V := by
  obtain ⟨N, fW, hfW⟩ := exists_closedModel W.toBordismB
  have hgl := h.gluing_models M N fV hV fW hfW
  have : ConnectedSpace M.toOther.carrier := fV.surjective.connectedSpace fV.continuous
  have : ConnectedSpace N.toOther.carrier := hgl.connectedSpace
  have : ConnectedSpace W.toBordismB.carrier :=
    fW.symm.surjective.connectedSpace fW.symm.continuous
  obtain ⟨T, hT, -, -⟩ :=
    exists_closedValue_eq hmod hS hD (hasUniqueInvariant hmod) W inferInstance
  obtain ⟨P, hoff, hfig, hgraph⟩ := h.exists_drawing M N fV hV fW hfW hT
  obtain ⟨RP⟩ := P.diagram.exists_realisation
  obtain ⟨S, hSfin, hval⟩ :=
    exists_closedValue_eq_surgeryValue hmod hS hD M N fW hfW hT hgl P RP hoff hfig
  obtain ⟨ρ, hρ, L, t', p, s, G', hR, hτ, hg, hc, hcore, hK'⟩ := hread P RP hoff hgraph S hSfin
  obtain ⟨T', e, K, eK, hK, hL, hblock, hvals, hband, hY⟩ :=
    hval ρ hρ L t' p s G' hR hτ hg hc hcore
  have hVval := hK' K eK hK hL hband
  refine ⟨hgl.link.isEmbeddedTubeFamily, _, T'.linkingMatrix.submatrix e e,
    T'.isSymm_linkingMatrix.submatrix e, hvals, ?_⟩
  have e₁ : IntegralForm.signature (T'.linkingMatrix.submatrix e e) =
      (T'.sigmaPos : ℤ) - T'.sigmaNeg := IntegralForm.signature_submatrix_equiv e _
  have e₂ : IntegralForm.signature (T'.linkingMatrix.submatrix e e).toBlocks₁₁ =
      (L.sigmaPos : ℤ) - L.sigmaNeg := by
    rw [show (T'.linkingMatrix.submatrix e e).toBlocks₁₁ = L.linkingMatrix from
      Matrix.ext hblock]
    rfl
  have hδ : D / gaussSumInv k C ≠ 0 :=
    div_ne_zero (ne_zero_of_sq_eq (hD.trans premodularDim_eq_gaussSum_mul))
      (gaussSumInv_ne_zero (k := k) (C := C) IsModularCategory.isUnit_sMatrix)
  rw [hY, hVval, e₁, e₂, pow_one,
    show ∀ a b c : ℤ, a - c = a - b - c + b from fun a b c => by ring, zpow_add₀ hδ]
  ring

end SkeinStructure.GraphBasis

end
