/-
Surgery along a tube traded for a coupon on the new core.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradePush
import Canon.DGGPR.Proofs.LawsHold.CylinderUnit
import Canon.DefectTQFT.Proofs.Collar.Straighten
import Canon.DefectTQFT.Proofs.RT.Surgery.CoreGraph
import Canon.DefectTQFT.Proofs.RT.Surgery.TradeVector
import Canon.DefectTQFT.Proofs.RT.Surgery.TubeDiffeo

/-!
# Trading a surgery along a tube

Let a surgery along a tube carry a graph off the core so that, together with the new core framed
at some angle to the first axis of the new disc, it shows parallel strands in a column.  Turns of
the two solid tori about their axes bring the angle to zero without changing the vectors, so the
vector of the old filling is `D⁻¹` times that of the new one with the coupon of the Kirby colour
in the column.

## Main definitions

* `DefectTQFT.RT.TubeSurgery.turnedTube Sg a`: the new tube, conjugated, its disc turned by `a`.

## Main results

* `DefectTQFT.RT.TubeSurgery.vector_eq_smul`: the vectors of the two fillings.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DGGPR.Spanning RibbonGraphB Set Function
open Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.RT

section Support

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {P Q : DecoratedSurface C} {W : BordismB P.surface Q.surface}

/-- The coupons of the figure of a graph are in its support. -/
theorem coupon_mem_support (T : CobordismGraph (S := P) (S' := Q) W)
    {w : (unitSquare → W.carrier) × Arrow C} (hw : w ∈ T.figure.2) (q : unitSquare) :
    w.1 q ∈ T.support := by
  obtain ⟨h, _, ⟨c, rfl⟩, -, ρ, hρ, -⟩ := (T.mem_figure_snd_iff w).1 hw
  rw [hρ q]
  exact Or.inl (Or.inl (mem_iUnion.2 ⟨h, mem_image_of_mem _
    ⟨T.diagram.plaque_mem_support c (ρ q).2, T.diagram.plaque_mem_openCube c _ (ρ q).2⟩⟩))

end Support

namespace TubeSurgery

variable {S T : ClosedOrientedManifold 2} {W : BordismB S T} {τ : Circle × ℂ → W.carrier}
  (Sg : TubeSurgery W τ)

/-- The new tube with its disc conjugated and then turned by `a`. -/
def turnedTube (a : ℝ) (q : Circle × ℂ) : Sg.manifold.carrier :=
  Sg.newTube (q.1, Circle.exp a * (starRingEnd ℂ) q.2)

theorem coreCircle_turnedTube (a : ℝ) :
    Canon.coreCircle (Sg.turnedTube a) = Canon.coreCircle Sg.newTube := by
  simp [Canon.coreCircle, turnedTube]

theorem contMDiff_turnedTube (a : ℝ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ (Sg.turnedTube a) :=
  Sg.isLocalDiffeomorph_newTube.contMDiff.comp (contMDiff_fst.prodMk
    ((contDiff_const.mul Complex.conjCLE.contDiff).contMDiff.comp contMDiff_snd))

/-- The inverse of the gluing map is differentiable off the new core. -/
theorem mdifferentiableAt_back {y : Sg.manifold.carrier}
    (hy : y ∉ Canon.coreCircle Sg.newTube) :
    MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Sg.back y := by
  have hp : Sg.manifold.toOtherPoint y ∈ (⋃ _ : Fin 1, Canon.coreCircle
      fun q => Sg.manifold.toOtherPoint (Sg.newTube (Canon.discConj q)))ᶜ := fun hm => by
    obtain ⟨-, z, hz⟩ := mem_iUnion.1 hm
    refine hy ⟨z, Eq.trans (congrArg Sg.newTube ?_) (Sg.manifold.toOtherPoint.injective hz)⟩
    exact Prod.ext rfl (map_zero (starRingEnd ℂ)).symm
  have h := ((Sg.manifold.toOtherDiffeomorph.isLocalDiffeomorph y).comp _ _
    (Sg.isSurgery.isLocalDiffeomorphAt hp)).comp _ _
      (W.toOtherDiffeomorph.symm.isLocalDiffeomorph _) |>.mdifferentiableAt (by simp)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [comp_apply]
  exact ((W.toOtherPoint.symm_apply_apply _).trans
    (congrArg Sg.back (Sg.manifold.toOtherPoint.symm_apply_apply x))).symm

theorem isInteriorPoint_newTube (q : Circle × ℂ) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (Sg.newTube q) :=
  ((Sg.isLocalDiffeomorph_newTube q).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

/-- **The two turns correspond off the cores.** -/
theorem apply_carry_of_twists (ρ a : ℝ) {HW : W.carrier → W.carrier}
    {HV : Sg.manifold.carrier → Sg.manifold.carrier}
    (hWτ : ∀ q, HW (τ q) = τ (circleTwist ρ a q))
    (hVτ : ∀ q, HV (Sg.newTube q) = Sg.newTube (discTwist ρ a q))
    (hW : ∀ x ∉ range τ, HW x = x) (hV : ∀ y ∉ range Sg.newTube, HV y = y)
    (hτ : Injective τ) {x : W.carrier}
    (hx : x ∉ Canon.coreCircle τ) : HV (Sg.carry x) = Sg.carry (HW x) := by
  by_cases h : x ∈ range τ
  · obtain ⟨⟨z, w⟩, rfl⟩ := h
    have hw : w ≠ 0 := fun e => hx ⟨z, by rw [e]⟩
    rw [Sg.carry_tube z w hw, hVτ, hWτ, ← exchangeCircles_circleTwist]
    exact (Sg.carry_tube _ _ hw).symm
  · rw [hW x h, hV]
    rintro ⟨q, hq⟩
    have hy : Sg.carry x ∉ Canon.coreCircle Sg.newTube := Sg.image_carry.le ⟨x, hx, rfl⟩
    have h0 : q.2 ≠ 0 := fun e => hy ⟨q.1, by rw [← hq, ← e]⟩
    have h1 : (Canon.exchangeCircles q).2 ≠ 0 := Canon.exchangeCircles_snd_ne_zero h0
    have h2 : τ (Canon.exchangeCircles q) ∉ Canon.coreCircle τ → False := fun hm => h
      ⟨_, Sg.injOn_carry hm hx (by
        rw [← Prod.mk.eta (p := Canon.exchangeCircles q), Sg.carry_tube _ _ h1, Prod.mk.eta,
          Canon.exchangeCircles_exchangeCircles h0, hq])⟩
    refine h2 ?_
    rintro ⟨c, hc⟩
    exact h1 (congrArg Prod.snd (hτ hc)).symm

end TubeSurgery

section Vector

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [Fintype (TensorCat.SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
  {D : k}

/-- **Surgery along a tube, read on the new core.** -/
theorem TubeSurgery.vector_eq_smul (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {G : C}
    (π : ∀ a : TensorCat.SimpleClass C, G ⟶ a.out) (ι : ∀ a : TensorCat.SimpleClass C, a.out ⟶ G)
    (hιπ : ∀ a, ι a ≫ π a = 𝟙 _) {p : C × Bool} {S : DecoratedSurface C}
    {W : BordismB (DecoratedSurface.empty (C := C)).surface S.surface}
    {τ : Circle × ℂ → W.carrier} (he : Topology.IsOpenEmbedding τ)
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ τ)
    (hint : ∀ q, (𝓡∂ (2 + 1)).IsInteriorPoint (τ q)) (Sg : TubeSurgery W τ)
    (hax : Canon.relationPreimage (Sg.manifold.toOther.exteriorRelation
          Sg.isSurgery.gluing.link.isEmbeddedTubeFamily Sg.isSurgery.range_subset)
          S.toExtendedSurface.toOther.lagrangian =
        LinearMap.ker (LinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) ∨
      Canon.relationPreimage (Sg.manifold.toOther.exteriorRelation
          Sg.isSurgery.gluing.link.isEmbeddedTubeFamily Sg.isSurgery.range_subset)
          S.toExtendedSurface.toOther.lagrangian =
        LinearMap.ker (LinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)))
    (a : ℝ) (n : ℤ)
    (T₀ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S) W)
    (hT₀ : Disjoint (Canon.coreCircle τ) T₀.support)
    (Γ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S) Sg.manifold)
    {χ : ℝ × ℝ × ℝ → Sg.manifold.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hcol : column ⊆ U) (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U)
    (hinj : InjOn χ U)
    (hpos : ∀ q ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      Sg.manifold.orientation χ q)
    {rest : BordismFigure C Sg.manifold.carrier} (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab)
    (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hleft : ∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle Sg.newTube ∧
      χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle Sg.newTube)
    (hcore : T₀.figure.map Sg.carry ⊔ coreFigure (Sg.turnedTube a) G =
      rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ
        (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)))))
    (hΓ : Γ.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ
      (columnFigure (RibbonDiagramB.coupon (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))
        (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))
        ((∑ c : TensorCat.SimpleClass C, TensorCat.ribbonScalarDim k θ c.out • (π c ≫ ι c)) ⊗ₘ
          𝟙 (RibbonDiagramB.signedObj p))))) :
    fillingVector Z.map Z.unit (⟨W, T₀, n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
      D⁻¹ • fillingVector Z.map Z.unit
        (⟨Sg.manifold, Γ, n⟩ : DecoratedCobordism DecoratedSurface.empty S) := by
  obtain ⟨HW, hHW, hWτ, hWoff⟩ := exists_tubeDiffeo he hl hint (contMDiff_circleTwist 1 (-a))
    (bijective_circleTwist 1 (-a)) (bijective_mfderiv_circleTwist 1 (-a))
    (fun q hq => circleTwist_of_ge one_pos (-a) hq)
  obtain ⟨HV, hHV, hVτ, hVoff⟩ := exists_tubeDiffeo Sg.isOpenEmbedding_newTube
    Sg.isLocalDiffeomorph_newTube Sg.isInteriorPoint_newTube (contMDiff_discTwist 1 (-a))
    (bijective_discTwist 1 (-a)) (bijective_mfderiv_discTwist 1 (-a))
    (fun q hq => discTwist_of_ge one_pos (-a) hq)
  have hcomm : ∀ {x}, x ∉ Canon.coreCircle τ → HV (Sg.carry x) = Sg.carry (HW x) := fun hx =>
    Sg.apply_carry_of_twists 1 (-a) hWτ hVτ (fun x hx' => hWoff x fun h =>
      hx' (image_subset_range _ _ h)) (fun y hy => hVoff y fun h =>
      hy (image_subset_range _ _ h)) he.injective hx
  -- the turns keep the cores pointwise
  have hVcore : ∀ y, HV y ∈ Canon.coreCircle Sg.newTube ↔ y ∈ Canon.coreCircle Sg.newTube := by
    have h0 : ∀ z, HV (Sg.newTube (z, 0)) = Sg.newTube (z, 0) := fun z => by
      simp [hVτ, discTwist]
    refine fun y => ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, HV.injective ((h0 z).trans hz)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, (h0 z).symm⟩
  have hWcore : ∀ x, HW x ∈ Canon.coreCircle τ → x ∈ Canon.coreCircle τ := by
    rintro x ⟨z, hz⟩
    refine ⟨z * Circle.exp a, HW.injective (((hWτ _).trans ?_).trans hz)⟩
    simp [circleTwist, turnCutoff_of_le, mul_assoc]
  have hoff : ∀ {x}, x ∈ T₀.support → x ∉ Canon.coreCircle τ := fun hx hx' =>
    hT₀.notMem_of_mem_left hx' hx
  have hfst : ∀ z ∈ T₀.figure.1, z.1 ∉ Canon.coreCircle τ := fun z hz =>
    hoff (T₀.fst_mem_of_mem_figure hz).1
  have hcopen : IsOpen (Canon.coreCircle τ)ᶜ := Sg.isCompact_core.isClosed.isOpen_compl
  have hdc : ∀ {x}, x ∉ Canon.coreCircle τ →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Sg.carry x := fun hx =>
    (Sg.isLocalDiffeomorphAt_carry _ hx).mdifferentiableAt (by simp)
  have hdW : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) HW := HW.mdifferentiable (by simp)
  have hdV : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) HV := HV.mdifferentiable (by simp)
  -- the carried graph after the turns
  have hcarry : (T₀.figure.map HW).map Sg.carry = (T₀.figure.map Sg.carry).map HV := by
    rw [BordismFigure.map_map_of_mem _ _ _ (fun z _ => hdW _)
        (fun z hz => hdc fun h => hfst z hz (hWcore _ h)),
      BordismFigure.map_map_of_mem _ _ _ (fun z hz => hdc (hfst z hz)) (fun z _ => hdV _)]
    exact BordismFigure.map_congr
      (fun z hz => eventually_of_mem (hcopen.mem_nhds (hfst z hz)) fun x hx => (hcomm hx).symm)
      fun w hw q => (hcomm (hoff (coupon_mem_support T₀ hw q))).symm
  -- the core after the turns
  let τ₀ : Circle × ℂ → Sg.manifold.carrier := fun q => Sg.newTube (Canon.discConj q)
  have hdisc : ∀ q, τ₀ q = Sg.newTube (q.1, (starRingEnd ℂ) q.2) := fun _ => rfl
  have hcoreτ₀ : Canon.coreCircle τ₀ = Canon.coreCircle Sg.newTube := by
    simp [hdisc, Canon.coreCircle]
  have hturn : (coreFigure (Sg.turnedTube a) G).map HV = coreFigure τ₀ G := by
    rw [coreFigure_map _ _ _ (fun s => ((Sg.contMDiff_turnedTube a).comp
        (Canon.CircleSurgery.isLocalDiffeomorph_tubeCover.contMDiff)).mdifferentiableAt (by simp))
      (fun s => hdV _)]
    have hd : ∀ s : ℝ, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
        ((fun q => HV (Sg.turnedTube a q)) ∘ Canon.Link.tubeCover) (s, 0) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ₀ ∘ Canon.Link.tubeCover) (s, 0) := fun s => by
      refine EventuallyEq.mfderiv_eq ?_
      filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
        (show ‖((s, 0) : ℝ × ℂ).2‖ < 1 by simp)] with q hq
      replace hq : ‖q.2‖ < 1 := hq
      simp only [Function.comp_apply, TubeSurgery.turnedTube, hdisc, Canon.Link.tubeCover, hVτ,
        discTwist]
      refine congrArg Sg.newTube (Prod.ext rfl ?_)
      rw [turnCutoff_of_le one_pos (by simp; linarith), mul_one, ← mul_assoc, ← Circle.coe_mul,
        ← Circle.exp_add]
      simp
    refine Prod.ext (Set.ext fun z => ?_) rfl
    have h0 : ∀ s : ℝ, HV (Sg.turnedTube a (Canon.Link.tubeCover (s, 0))) =
        τ₀ (Canon.Link.tubeCover (s, 0)) := fun s => by
      simp [TubeSurgery.turnedTube, hdisc, Canon.Link.tubeCover, hVτ, discTwist]
    constructor
    · rintro ⟨s, α, hα, β, hβ, γ, rfl⟩
      refine ⟨s, α, hα, β, hβ, γ, figurePoint_ext (h0 s) ?_ ?_ _⟩
      · exact congrArg (fun L => α • L ((1 : ℝ), (0 : ℂ))) (hd s)
      · exact congrArg (fun L => β • L ((0 : ℝ), (1 : ℂ)) + γ • L ((1 : ℝ), (0 : ℂ))) (hd s)
    · rintro ⟨s, α, hα, β, hβ, γ, rfl⟩
      refine ⟨s, α, hα, β, hβ, γ, figurePoint_ext (h0 s).symm ?_ ?_ _⟩
      · exact congrArg (fun L => α • L ((1 : ℝ), (0 : ℂ))) (hd s).symm
      · exact congrArg (fun L => β • L ((0 : ℝ), (1 : ℂ)) + γ • L ((1 : ℝ), (0 : ℂ))) (hd s).symm
  -- the chart after the turn
  have hdχ : ∀ q ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ q := fun q hq =>
    (hχ.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
  have himage : ∀ (E : Figure C), (∀ z ∈ E.1, z.1 ∈ column) →
      BordismFigure.map HV (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ E) =
        rest.map HV ⊔ Figure.image (𝓡∂ (2 + 1)) (HV ∘ χ) E := fun E hE =>
    map_sup_image (fun z hz => hdχ _ (hcol (hE z hz))) (fun z _ => hdV _)
  have hEcol : ∀ {X Y : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y),
      ∀ z ∈ (columnFigure E).1, z.1 ∈ column := fun E z hz =>
    columnSlab_subset_column hz.2
  let M₁ : DecoratedCobordism DecoratedSurface.empty S := ⟨Sg.manifold, Γ.map HV hHV, n⟩
  let M₂ : DecoratedCobordism DecoratedSurface.empty S := ⟨W, T₀.map HW hHW, n⟩
  have h : IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))
      ((∑ c : TensorCat.SimpleClass C, TensorCat.ribbonScalarDim k θ c.out • (π c ≫ ι c)) ⊗ₘ
        𝟙 (RibbonDiagramB.signedObj p)) G M₁ M₂ (fun _ => τ₀)
      (fun _ q => τ (Canon.coreReversal q)) Sg.back (HV ∘ χ) U
      ((T₀.figure.map HW).map Sg.carry) (rest.map HV) :=
    { surgery := Sg.isSurgery
      isOpen := hU
      column_subset := hcol
      contMDiffOn := HV.contMDiff.comp_contMDiffOn hχ
      injOn := HV.injective.comp_injOn hinj
      preservesAt := fun q hq => (hHV.1 _).comp (hpos q hq) (hdV _) (hdχ q hq)
      rest_ribbons := by
        rintro _ ⟨z, hz, rfl⟩ ⟨q, hq, e⟩
        exact hr₁ z hz ⟨q, hq, HV.injective e⟩
      rest_coupons := by
        rintro _ ⟨w, hw, rfl⟩ q ⟨q', hq', e⟩
        exact hr₂ w hw q ⟨q', hq', HV.injective e⟩
      graph_ribbons := by
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact fun hm => Sg.image_carry.le ⟨_, fun h => hfst z hz (hWcore _ h), rfl⟩ (hcoreτ₀.le hm)
      graph_coupons := by
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ q
        exact fun hm => Sg.image_carry.le
          ⟨_, fun h => hoff (coupon_mem_support T₀ hw q) (hWcore _ h), rfl⟩ (hcoreτ₀.le hm)
      graph_map := by
        show ((T₀.figure.map HW).map Sg.carry).map Sg.back = (T₀.map HW hHW).figure
        rw [T₀.figure_map HW hHW,
          BordismFigure.map_map_of_mem Sg.carry Sg.back _ ?_ ?_,
          BordismFigure.map_congr (f := Sg.back ∘ Sg.carry) (g := id) ?_ ?_, figure_map_id]
        · rintro _ ⟨z, hz, rfl⟩
          exact eventually_of_mem (hcopen.mem_nhds fun h => hfst z hz (hWcore _ h))
            fun x hx => Sg.back_carry x hx
        · rintro _ ⟨w, hw, rfl⟩ q
          exact Sg.back_carry _ fun h => hoff (coupon_mem_support T₀ hw q) (hWcore _ h)
        · rintro _ ⟨z, hz, rfl⟩
          exact hdc fun h => hfst z hz (hWcore _ h)
        · rintro _ ⟨z, hz, rfl⟩
          exact Sg.mdifferentiableAt_back
            (Sg.image_carry.le ⟨_, fun h => hfst z hz (hWcore _ h), rfl⟩)
      graph_core := by
        rw [hcarry, ← hturn, ← himage _ (hEcol _), ← hcore]
        exact (Prod.ext (image_union _ _ _) (image_union _ _ _)).symm
      figure_eq := by
        show (Γ.map HV hHV).figure = _
        rw [Γ.figure_map, hΓ, himage _ (hEcol _)] }
  have key := vector_eq_smul_of_trade hθ hD Z π ι hιπ h
    (fun t ht => by simpa only [Function.comp_apply, hcoreτ₀, hVcore] using hleft t ht) hax rfl
  have hV' := Z.isGraphTQFT.1.map_congr _ _
    (DecoratedCobordism.isDiffeomorphic_map
      (⟨Sg.manifold, Γ, n⟩ : DecoratedCobordism DecoratedSurface.empty S) HV hHV)
  have hW' := Z.isGraphTQFT.1.map_congr _ _
    (DecoratedCobordism.isDiffeomorphic_map
      (⟨W, T₀, n⟩ : DecoratedCobordism DecoratedSurface.empty S) HW hHW)
  simp only [fillingVector] at key hV' hW' ⊢
  rw [show Z.map (⟨W, T₀, n⟩ : DecoratedCobordism DecoratedSurface.empty S) = Z.map M₂ from hW',
    show Z.map (⟨Sg.manifold, Γ, n⟩ : DecoratedCobordism DecoratedSurface.empty S) = Z.map M₁
      from hV']
  exact key

end Vector

end DefectTQFT.RT

end
