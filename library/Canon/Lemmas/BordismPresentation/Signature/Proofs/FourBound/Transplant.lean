/-
Diffeomorphisms of Euclidean space transplanted into the bordism of a representative.
-/
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Charts
import Canon.Lemmas.BordismPresentation.Signature.ClosedUpMap
import Canon.Lemmas.BordismPresentation.Signature.Parts
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.MorseGeneric

/-!
# Transplanting a diffeomorphism into a representative

In every component of the closed-up 3-manifold of a representative of a 2-morphism lies a ball
inside the bordism, off its faces.  A diffeomorphism of three-space with compact support, carried
into this ball, is a diffeomorphism of the bordism fixed near its faces, so it extends to the
closed-up 3-manifold by the identity.

## Main results

* `BordismB.CSig.TwoHom.exists_transplant`.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter

noncomputable section

namespace BordismPresentation.Signature

open Manifold (halfLineMk halfLineCoord)

/-- An interior point of a manifold of dimension three has a ball around it inside any
neighbourhood, made of interior points. -/
theorem exists_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 3) {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {p : M} (hp : p ∈ I.interior M) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ e : EuclideanSpace ℝ (Fin 3) → M, IsLocalDiffeomorph (𝓡 3) I ∞ e ∧ Injective e ∧
      e 0 = p ∧ range e ⊆ U ∩ I.interior M := by
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hE])
  let Φ : EuclideanSpace ℝ (Fin 3) → M := fun v => (extChartAt I p).symm (L v)
  set v₀ := L.symm (extChartAt I p p) with hv₀
  have hN : L ⁻¹' (interior (extChartAt I p).target ∩
      (extChartAt I p).symm ⁻¹' (U ∩ I.interior M)) ∈ 𝓝 v₀ := by
    refine L.continuous.continuousAt.preimage_mem_nhds ?_
    rw [L.apply_symm_apply]
    exact inter_mem (isOpen_interior.mem_nhds ((I.isInteriorPoint_iff).1 hp))
      ((continuousAt_extChartAt_symm p).preimage_mem_nhds (by
        rw [extChartAt_to_inv]
        exact inter_mem hU ((I.isOpen_interior one_ne_zero).mem_nhds hp)))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hN
  let u : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    OpenPartialHomeomorph.univBall v₀ r
  have hu : ∀ v, L (u v) ∈ interior (extChartAt I p).target ∩
      (extChartAt I p).symm ⁻¹' (U ∩ I.interior M) := fun v => hsub (by
    have h : u v ∈ u.target := u.map_source (by simp [u])
    rwa [OpenPartialHomeomorph.univBall_target v₀ hr] at h)
  refine ⟨Φ ∘ u, fun v => ?_, fun v w hvw => ?_, ?_, ?_⟩
  · have hu' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ u v :=
      ⟨{ toPartialEquiv := u.toPartialEquiv
         open_source := u.open_source
         open_target := u.open_target
         contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
         contMDiffOn_invFun := by
           rw [show u.toPartialEquiv.target = ball v₀ r from
             OpenPartialHomeomorph.univBall_target v₀ hr]
           exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn }, by simp [u],
        fun _ _ => rfl⟩
    exact hu'.comp I M ((L.toDiffeomorph.isLocalDiffeomorph (u v)).comp I M
      (Manifold.isLocalDiffeomorphAt_extChartAt_symm p (hu v).1))
  · exact u.injOn (by simp [u]) (by simp [u]) (L.injective
      ((extChartAt I p).symm.injOn (interior_subset (hu v).1) (interior_subset (hu w).1) hvw))
  · show (extChartAt I p).symm (L (OpenPartialHomeomorph.univBall v₀ r 0)) = p
    rw [OpenPartialHomeomorph.univBall_apply_zero, hv₀, L.apply_symm_apply, extChartAt_to_inv]
  · rintro _ ⟨v, rfl⟩
    exact (hu v).2

end BordismPresentation.Signature

namespace BordismB.CSig

variable {A B : Obj} {f g : Hom A B}

/-- The inclusion of the bordism in a closed-up 3-manifold is injective. -/
theorem IsClosedUpBordism.injective_bordism {X : TwoBordism f.bordism g.bordism}
    {C : TwoBordism (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))}
    {iS : f.bounding.carrier → C.carrier}
    {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier} {iX : X.carrier → C.carrier}
    {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
    {iT : g.bounding.carrier → C.carrier}
    (hC : IsClosedUpBordism X C iS iIn iX iOut iT) : Injective iX := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, ⟨-, -, hPs, -⟩,
    ⟨-, -, hQs, -⟩, -, ⟨hRs, -⟩, hn, -, -, rfl, -⟩ := hC
  exact hn.2.1.1.comp (hRs.2.1.2.comp (hQs.2.1.1.comp hPs.2.1.2))

namespace TwoHom

open BordismPresentation.Signature (exists_ball)

/-- The closed-up 3-manifold of a representative is locally connected. -/
theorem locallyConnectedSpace_closed (x : TwoHom f g) :
    LocallyConnectedSpace x.closed.carrier := by
  let J := (𝓡∂ 1).prod (𝓡∂ (1 + 1))
  have : LocallyPathConnectedSpace (range J) := J.convex_range.locallyPathConnectedSpace
  have : LocallyConnectedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) :=
    J.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  exact ChartedSpace.locallyConnectedSpace
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) x.closed.carrier

/-- **Every component of the closed-up 3-manifold has a ball in the bordism into which
diffeomorphisms of three-space with compact support transplant.** -/
theorem exists_transplant (x : TwoHom f g) (q : x.closed.carrier) :
    ∃ e : EuclideanSpace ℝ (Fin 3) → x.closed.carrier,
      IsLocalDiffeomorph (𝓡 3) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ e ∧ Injective e ∧ range e ⊆
          connectedComponent q ∧
      ∀ (h : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (R : ℝ),
        (∀ w, R < ‖w‖ → h w = w) →
        ∃ (χ : x.bordism.carrier ≃ₘ^∞⟮((𝓡∂ 1).prod (𝓡∂ (1 + 1))), ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))⟯
            x.bordism.carrier)
          (χ' : x.closed.carrier ≃ₘ^∞⟮((𝓡∂ 1).prod (𝓡∂ (1 + 1))), ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))⟯
              x.closed.carrier),
          x.bordism.orientation.Preserves x.bordism.orientation χ ∧
          (∃ ε : ℝ, 0 < ε ∧
            (∀ p : EuclideanHalfSpace 1 × f.bordism.carrier, p.1.1 0 < ε →
              χ (x.bordism.sourceCollar p) = x.bordism.sourceCollar p) ∧
            (∀ p : EuclideanHalfSpace 1 × g.bordism.carrier, p.1.1 0 < ε →
              χ (x.bordism.targetCollar p) = x.bordism.targetCollar p) ∧
            (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A.manifold).carrier, p.1.1 0 < ε →
              χ (x.bordism.inCollar p) = x.bordism.inCollar p) ∧
            ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier, p.1.1 0 < ε →
              χ (x.bordism.outCollar p) = x.bordism.outCollar p) ∧
          x.closed.orientation.Preserves x.closed.orientation χ' ∧
          (∀ p, χ' (x.inclBordism p) = x.inclBordism (χ p)) ∧
          ((∀ p, χ' (x.inclSource p) = x.inclSource p) ∧ (∀ p, χ' (x.inclIn p) = x.inclIn p) ∧
            (∀ p, χ' (x.inclOut p) = x.inclOut p) ∧
            ∀ p, χ' (x.inclTarget p) = x.inclTarget p) ∧
          (∀ w, χ' (e w) = e (h w)) ∧ ∀ z ∉ range e, χ' z = z := by
  have := x.locallyConnectedSpace_closed
  obtain ⟨⟨-, -, hX, -, -⟩, hcov⟩ := x.continuous_incl_and_cover
  obtain ⟨p₀, hp₀⟩ := x.exists_inclBordism_mem q
  obtain ⟨p, hpq, hpI⟩ := (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).dense_interior
      (M := x.bordism.carrier)).inter_open_nonempty
    _ (isOpen_connectedComponent.preimage hX) ⟨p₀, hp₀⟩
  obtain ⟨e₀, he₀, he₀i, he₀0, he₀r⟩ := exists_ball (I := ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) (by simp) hpI
    (univ_mem : (univ : Set x.bordism.carrier) ∈ 𝓝 p)
  have hface : ∀ v, e₀ v ∉ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary x.bordism.carrier := fun v hv => by
    rw [← ModelWithCorners.compl_interior] at hv
    exact hv (he₀r (mem_range_self v)).2
  rw [x.bordism.boundary_eq] at hface
  have hzero : ∀ {S : Type} (s : S),
      (Manifold.halfLineMk 0, s) ∈ {z : EuclideanHalfSpace 1 × S | z.1.1 0 = 0} := fun s =>
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hs : ∀ v z, e₀ v ≠ x.bordism.sourceCollar (Manifold.halfLineMk 0, z) := fun v z h =>
    hface v (.inl (.inl ⟨_, hzero z, h.symm⟩))
  have ht : ∀ v z, e₀ v ≠ x.bordism.targetCollar (Manifold.halfLineMk 0, z) := fun v z h =>
    hface v (.inl (.inr ⟨_, hzero z, h.symm⟩))
  have hi : ∀ v z, e₀ v ≠ x.bordism.inCollar (Manifold.halfLineMk 0, z) := fun v z h =>
    hface v (.inr (.inl ⟨_, hzero z, h.symm⟩))
  have ho : ∀ v z, e₀ v ≠ x.bordism.outCollar (Manifold.halfLineMk 0, z) := fun v z h =>
    hface v (.inr (.inr ⟨_, hzero z, h.symm⟩))
  refine ⟨x.inclBordism ∘ e₀, fun v => (he₀ v).comp ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.closed.carrier
    (x.isClosedUp.locally_bordism (hs v) (ht v) (hi v) (ho v)).1, ?_, ?_, fun h R hR => ?_⟩
  · exact x.isClosedUp.injective_bordism.comp he₀i
  · refine (isPreconnected_range (hX.comp he₀.contMDiff.continuous)).subset_connectedComponent
      (x := x.inclBordism p) ⟨0, congrArg x.inclBordism he₀0⟩ |>.trans ?_
    exact (connectedComponent_eq hpq).symm.subset
  have hC : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) := isCompact_closedBall _ _
  obtain ⟨χ, hχo, hχe, hχfix⟩ := Manifold.exists_diffeomorph_extend_ball he₀ he₀i h hC
    fun v hv => hR v (not_le.1 fun hle => hv (mem_closedBall_zero_iff.2 hle))
  have hKc := (hC.image he₀.contMDiff.continuous).isClosed
  obtain ⟨ε₁, hε₁, h₁⟩ := Unoriented.BordismB.exists_forall_coord_lt_notMem
    x.bordism.isLocalDiffeomorph_sourceCollar.contMDiff.continuous hKc
    fun s ⟨v, _, e⟩ => hs v s e
  obtain ⟨ε₂, hε₂, h₂⟩ := Unoriented.BordismB.exists_forall_coord_lt_notMem
    x.bordism.isLocalDiffeomorph_targetCollar.contMDiff.continuous hKc
    fun s ⟨v, _, e⟩ => ht v s e
  obtain ⟨ε₃, hε₃, h₃⟩ := Unoriented.BordismB.exists_forall_coord_lt_notMem
    x.bordism.isLocalDiffeomorph_inCollar.contMDiff.continuous hKc
    fun s ⟨v, _, e⟩ => hi v s e
  obtain ⟨ε₄, hε₄, h₄⟩ := Unoriented.BordismB.exists_forall_coord_lt_notMem
    x.bordism.isLocalDiffeomorph_outCollar.contMDiff.continuous hKc
    fun s ⟨v, _, e⟩ => ho v s e
  set ε := min (min ε₁ ε₂) (min ε₃ ε₄) with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
  have f₁ : ∀ p, p.1.1 0 < ε → χ (x.bordism.sourceCollar p) = x.bordism.sourceCollar p :=
    fun p hp => hχfix _ (h₁ p (hp.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
  have f₂ : ∀ p, p.1.1 0 < ε → χ (x.bordism.targetCollar p) = x.bordism.targetCollar p :=
    fun p hp => hχfix _ (h₂ p (hp.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  have f₃ : ∀ p, p.1.1 0 < ε → χ (x.bordism.inCollar p) = x.bordism.inCollar p :=
    fun p hp => hχfix _ (h₃ p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have f₄ : ∀ p, p.1.1 0 < ε → χ (x.bordism.outCollar p) = x.bordism.outCollar p :=
    fun p hp => hχfix _ (h₄ p (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨χ', hχ'o, gX, gS, gI, gO, gT⟩ :=
    x.isClosedUp.exists_diffeomorph x.isClosedUp χ (hχo _) hε f₁ f₂ f₃ f₄
  refine ⟨χ, χ', hχo _, ⟨ε, hε, f₁, f₂, f₃, f₄⟩, hχ'o, gX, ⟨gS, gI, gO, gT⟩, fun w => ?_,
    fun z hz => ?_⟩
  · rw [comp_apply, gX, hχe, comp_apply]
  · rcases hcov z with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact gS w
    · exact gI w
    · rw [gX, hχfix w fun ⟨v, _, e⟩ => hz ⟨v, congrArg x.inclBordism e⟩]
    · exact gO w
    · exact gT w

end TwoHom

end BordismB.CSig

end
