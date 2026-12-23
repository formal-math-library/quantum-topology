/-
Surgery trades inside gluings and disjoint unions.
-/
import Canon.Bridge.Proofs.Bordism.SurgeryGluing
import Canon.Bridge.Proofs.Bordism.SurgerySum
import Canon.DGGPR.Proofs.ClosedInvariant.TradePush
import Canon.DGGPR.Proofs.Spanning.Neck.SeamFigure

/-!
# Surgery trades inside gluings and disjoint unions

A surgery trade stays one when both cobordisms are followed or preceded by the same cobordism,
or united with it: the gluing map is the old one on the first piece and the identity on the
other, and the ribbons on the seam follow it.

## Main results

* `DGGPR.Spanning.IsSurgeryTrade.exists_glue_right`,
  `DGGPR.Spanning.IsSurgeryTrade.exists_glue_left`: inside gluings.
* `DGGPR.Spanning.IsSurgeryTrade.exists_union`: inside disjoint unions.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory BordismB RibbonGraphB Set Filter

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' S'' : DecoratedSurface C}

namespace DecoratedCobordism

/-- The figure of a gluing: those of the two pieces and the straight ribbons on the seam. -/
theorem figure_eq_of_isGluing {M : DecoratedCobordism S S'} {N : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : N.toBordismB.carrier → X.toBordismB.carrier}
    (hg : BordismB.IsGluing M.toBordismB N.toBordismB X.toBordismB j₁ j₂)
    (hsupp : X.graph.support = j₁ '' M.graph.support ∪ j₂ '' N.graph.support)
    (hfig₁ : {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ M.toBordismB.outEnd)} =
      (M.graph.figure.map j₁).1 ∪ (N.graph.figure.map j₂).1)
    (hfig₂ : X.graph.figure.2 = (M.graph.figure.map j₁).2 ∪ (N.graph.figure.map j₂).2) :
    X.graph.figure = M.graph.figure.map j₁ ⊔ (N.graph.figure.map j₂ ⊔
      ((ribbonsOver (bicollar M.toBordismB N.toBordismB j₁ j₂) S'.marks {0}, ∅) :
        BordismFigure C X.toBordismB.carrier)) := by
  rw [← sup_assoc]
  refine Prod.ext ?_ (hfig₂.trans (union_empty _).symm)
  refine Eq.trans ?_ (congrArg₂ (· ∪ ·) hfig₁ (figure_seam hg X.graph hsupp hfig₁))
  ext z
  exact ⟨fun hz => (em (z.1 ∈ range (j₁ ∘ M.toBordismB.outEnd))).elim (fun h => Or.inr ⟨hz, h⟩)
    fun h => Or.inl ⟨hz, h⟩, fun hz => hz.elim (·.1) (·.1)⟩

/-- An inner point is on neither end. -/
theorem notMem_end_of_isInteriorPoint (M : DecoratedCobordism S S') {w : M.toBordismB.carrier}
    (hw : (𝓡∂ (2 + 1)).IsInteriorPoint w) :
    w ∉ M.toBordismB.inCollar '' {p | p.1.1 0 = 0} ∧
      w ∉ M.toBordismB.outCollar '' {p | p.1.1 0 = 0} := by
  have hb : w ∉ (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hw
  rw [M.toBordismB.boundary_eq, mem_union, not_or] at hb
  exact hb

end DecoratedCobordism

/-- A map that follows the two halves of a bicollar follows the bicollar near the seam. -/
theorem eventually_bicollar_map {F A B A' B' : ClosedOrientedManifold 2} {W : BordismB A F}
    {U : BordismB F B} {W' : BordismB A' F} {U' : BordismB F B'} {X X' : Type*} {ψ : X → X'}
    {j₁ : W.carrier → X} {j₂ : U.carrier → X} {j₁' : W'.carrier → X'} {j₂' : U'.carrier → X'}
    (y : F.carrier)
    (h₁ : ∀ᶠ p in 𝓝 (Manifold.halfLineMk 0, y), ψ (j₁ (W.outCollar p)) = j₁' (W'.outCollar p))
    (h₂ : ∀ᶠ p in 𝓝 (Manifold.halfLineMk 0, y), ψ (j₂ (U.inCollar p)) = j₂' (U'.inCollar p)) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), y), ψ (bicollar W U j₁ j₂ q) = bicollar W' U' j₁' j₂' q := by
  have hc : Continuous (fun q : ℝ × F.carrier => (Manifold.halfLineMk (-q.1), q.2)) :=
    (Manifold.continuous_halfLineMk.comp continuous_fst.neg).prodMk continuous_snd
  have hc' : Continuous (fun q : ℝ × F.carrier => (Manifold.halfLineMk q.1, q.2)) :=
    (Manifold.continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd
  have e₁ : Tendsto (fun q : ℝ × F.carrier => (Manifold.halfLineMk (-q.1), q.2)) (𝓝 (0, y))
      (𝓝 (Manifold.halfLineMk 0, y)) := by
    simpa using hc.tendsto ((0 : ℝ), y)
  have e₂ : Tendsto (fun q : ℝ × F.carrier => (Manifold.halfLineMk q.1, q.2)) (𝓝 (0, y))
      (𝓝 (Manifold.halfLineMk 0, y)) := hc'.tendsto ((0 : ℝ), y)
  filter_upwards [e₁.eventually h₁, e₂.eventually h₂] with q hq₁ hq₂
  unfold bicollar
  split_ifs
  exacts [hq₁, hq₂]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A map that follows the bicollar carries the ribbons on the seam to those on the seam. -/
theorem map_seamRibbons {F A B A' B' : ClosedOrientedManifold 2} {W : BordismB A F}
    {U : BordismB F B} {W' : BordismB A' F} {U' : BordismB F B'} {X : BordismB A B}
    {X' : BordismB A' B'} {j₁ : W.carrier → X.carrier} {j₂ : U.carrier → X.carrier}
    {j₁' : W'.carrier → X'.carrier} {j₂' : U'.carrier → X'.carrier}
    (hg : BordismB.IsGluing W U X j₁ j₂) (hg' : BordismB.IsGluing W' U' X' j₁' j₂')
    {ψ : X.carrier → X'.carrier} {P : Set (MarkedPoint C F)}
    (hψd : ∀ y, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ
      (bicollar W U j₁ j₂ ((0 : ℝ), y)))
    (he : ∀ y, ∀ᶠ q in 𝓝 ((0 : ℝ), y),
      ψ (bicollar W U j₁ j₂ q) = bicollar W' U' j₁' j₂' q) :
    BordismFigure.map ψ
        ((ribbonsOver (bicollar W U j₁ j₂) P {0}, ∅) : BordismFigure C X.carrier) =
      (ribbonsOver (bicollar W' U' j₁' j₂') P {0}, ∅) := by
  refine Prod.ext ?_ (image_empty _)
  have key : ∀ p : MarkedPoint C F, _ = coreFigure (bicollar W' U' j₁' j₂') p (id (0 : ℝ)) :=
    fun p => image_coreFigure (hψd p.pt)
      ((hg.isLocalDiffeomorphAt_bicollar p.pt).mdifferentiableAt (by simp))
      ((hg'.isLocalDiffeomorphAt_bicollar p.pt).mdifferentiableAt (by simp))
      (hasDerivAt_id _) one_pos (he p.pt)
  refine (image_iUnion₂ _ _).trans (iUnion₂_congr fun p _ => ?_)
  rw [image_iUnion₂]
  simp only [mem_singleton_iff, iUnion_iUnion_eq_left]
  exact key p

end DGGPR

namespace DGGPR.Spanning.IsSurgeryTrade

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' T T' : DecoratedSurface C} {R : FreeMonoidalCategory (C × Bool)}
  {f : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj R} {G : C}
  {V W : DecoratedCobordism S S'} {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
  {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}

/-- The boundary is off the core. -/
theorem notMem_core (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest)
    {w : V.toBordismB.carrier} (hw : ¬(𝓡∂ (2 + 1)).IsInteriorPoint w) :
    w ∉ Canon.coreCircle (τ 0) := by
  rintro ⟨c, rfl⟩
  exact hw (h.isInteriorPoint_tube 0 _)

/-- The points of the two ends are off the core. -/
theorem end_notMem_core (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest) :
    (∀ x, V.toBordismB.inCollar (Manifold.halfLineMk 0, x) ∉ Canon.coreCircle (τ 0)) ∧
      ∀ y, V.toBordismB.outCollar (Manifold.halfLineMk 0, y) ∉ Canon.coreCircle (τ 0) := by
  refine ⟨fun x => h.notMem_core fun hi => (V.notMem_end_of_isInteriorPoint hi).1 ⟨_, ?_, rfl⟩,
    fun y => h.notMem_core fun hi => (V.notMem_end_of_isInteriorPoint hi).2 ⟨_, ?_, rfl⟩⟩ <;>
    simp [Manifold.halfLineMk]

/-- The gluing map follows both collars near the ends. -/
theorem eventually_collar (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest) :
    (∀ x, ∀ᶠ p in 𝓝 (Manifold.halfLineMk 0, x),
        V.toBordismB.inCollar p ∉ Canon.coreCircle (τ 0) ∧
          ψ (V.toBordismB.inCollar p) = W.toBordismB.inCollar p) ∧
      ∀ y, ∀ᶠ p in 𝓝 (Manifold.halfLineMk 0, y),
        V.toBordismB.outCollar p ∉ Canon.coreCircle (τ 0) ∧
          ψ (V.toBordismB.outCollar p) = W.toBordismB.outCollar p := by
  have hz : ∀ {X : Type} [TopologicalSpace X] (x : X),
      Tendsto (Prod.swap : EuclideanHalfSpace 1 × X → X × EuclideanHalfSpace 1)
        (𝓝 (Manifold.halfLineMk 0, x)) (𝓝 (x, 0)) := fun x => by
    simpa [BordismB.halfLineMk_zero] using
      continuous_swap.tendsto (Manifold.halfLineMk 0, x)
  refine ⟨fun x => ?_, fun y => ?_⟩
  · filter_upwards [V.toBordismB.isLocalDiffeomorph_inCollar.contMDiff.continuous.continuousAt
      |>.preimage_mem_nhds (h.isClosed_core.isOpen_compl.mem_nhds (h.end_notMem_core.1 x)),
      (hz x).eventually (h.surgery.comp_inCollar x)] with p hp hp'
    exact ⟨hp, W.toBordismB.toOtherPoint.injective hp'⟩
  · filter_upwards [V.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.continuousAt
      |>.preimage_mem_nhds (h.isClosed_core.isOpen_compl.mem_nhds (h.end_notMem_core.2 y)),
      (hz y).eventually (h.surgery.comp_outCollar y)] with p hp hp'
    exact ⟨hp, W.toBordismB.toOtherPoint.injective hp'⟩

/-- **A trade followed by a cobordism.** -/
theorem exists_glue_right (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest)
    {N : DecoratedCobordism S' T} {V' W' : DecoratedCobordism S T} (hV : V.IsGluing N V')
    (hW : W.IsGluing N W') :
    ∃ (j₁ : V.toBordismB.carrier → V'.toBordismB.carrier)
      (j₂ : N.toBordismB.carrier → V'.toBordismB.carrier)
      (σ' : Fin 1 → Circle × ℂ → W'.toBordismB.carrier)
      (ψ' : V'.toBordismB.carrier → W'.toBordismB.carrier)
      (graph' rest' : BordismFigure C V'.toBordismB.carrier),
      BordismB.IsGluing V.toBordismB N.toBordismB V'.toBordismB j₁ j₂ ∧
      IsSurgeryTrade R f G V' W' (fun i p => j₁ (τ i p)) σ' ψ' (j₁ ∘ χ) U graph' rest' := by
  obtain ⟨j₁, j₂, hg, hs, hf₁, hf₂, -⟩ := hV
  obtain ⟨k₁, k₂, hk, ks, kf₁, kf₂, -⟩ := hW
  obtain ⟨-, σ'', ψ'', -, -, hsurg, hl, hr⟩ := hg.exists_isSurgeryAlong_left hk h.surgery
  let σ' : Fin 1 → Circle × ℂ → W'.toBordismB.carrier := fun i p =>
    W'.toBordismB.toOtherPoint.symm (σ'' i p)
  let ψ' : V'.toBordismB.carrier → W'.toBordismB.carrier := fun x =>
    W'.toBordismB.toOtherPoint.symm (ψ'' (V'.toBordismB.toOtherPoint x))
  have hsurg' : V'.toBordismB.toOther.IsSurgeryAlong W'.toBordismB.toOther
      (fun i p => V'.toBordismB.toOtherPoint (j₁ (τ i p)))
      (fun i p => W'.toBordismB.toOtherPoint (σ' i p))
      (fun x => W'.toBordismB.toOtherPoint (ψ' (V'.toBordismB.toOtherPoint.symm x))) := by
    simpa only [σ', ψ', Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hsurg
  have hψl : ∀ w, w ∉ Canon.coreCircle (τ 0) → ψ' (j₁ w) = k₁ (ψ w) := fun w hw => by
    have hw' : V.toBordismB.toOtherPoint w ∈
        Canon.coresExterior (fun i p => V.toBordismB.toOtherPoint (τ i p)) := fun hm => by
      obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
      rw [Subsingleton.elim i 0] at hc
      exact hw ⟨c, V.toBordismB.toOtherPoint.injective hc⟩
    exact W'.toBordismB.toOtherPoint.symm_apply_eq.2 (by simpa using hl _ hw')
  have hψr : ∀ u, ψ' (j₂ u) = k₂ u := fun u =>
    W'.toBordismB.toOtherPoint.symm_apply_eq.2 (hr u)
  have hseam₀ : ∀ y, bicollar V.toBordismB N.toBordismB j₁ j₂ ((0 : ℝ), y) =
      j₁ (V.toBordismB.outCollar (Manifold.halfLineMk 0, y)) := fun y => by
    simp [bicollar]
  have hψd : ∀ x : V'.toBordismB.carrier, x ∉ j₁ '' Canon.coreCircle (τ 0) →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ' x := fun x hx => by
    have hp : V'.toBordismB.toOtherPoint x ∈
        (⋃ i, Canon.coreCircle fun p => V'.toBordismB.toOtherPoint (j₁ (τ i p)))ᶜ := fun hm => by
      obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
      rw [Subsingleton.elim i 0] at hc
      exact hx ⟨τ 0 (c, 0), ⟨c, rfl⟩, V'.toBordismB.toOtherPoint.injective hc⟩
    exact (((V'.toBordismB.toOtherDiffeomorph.isLocalDiffeomorph x).comp _ _
      (hsurg'.isLocalDiffeomorphAt hp)).comp _ _
        (W'.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph _)).mdifferentiableAt (by simp)
  refine ⟨j₁, j₂, σ', ψ', _, _, hg, h.push hsurg'
    (fun w hw => ⟨hg.isLocalDiffeomorphAt_left w (V.notMem_end_of_isInteriorPoint hw).2,
      hg.preservesAt_left w (V.notMem_end_of_isInteriorPoint hw).2⟩)
    hg.injective_left (fun z hz => (hk.isLocalDiffeomorphAt_left _
      (W.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt (by simp)) hψl ?_ ?_
    (DecoratedCobordism.figure_eq_of_isGluing hg hs hf₁ hf₂) ?_⟩
  · rintro z (⟨z₀, -, rfl⟩ | hz) w hw he
    · obtain ⟨y, rfl, -⟩ := (hg.eq_iff _ _).1 he
      exact (V.notMem_end_of_isInteriorPoint hw).2 ⟨_, by simp [Manifold.halfLineMk], rfl⟩
    · obtain ⟨p, -, _, rfl, hz⟩ := mem_ribbonsOver_iff.1 hz
      rw [fst_of_mem_coreFigure hz, hseam₀] at he
      obtain rfl := hg.injective_left he
      exact (V.notMem_end_of_isInteriorPoint hw).2 ⟨_, by simp [Manifold.halfLineMk], rfl⟩
  · rintro v (⟨v₀, -, rfl⟩ | hv) q w hw he
    · obtain ⟨y, rfl, -⟩ := (hg.eq_iff _ _).1 he
      exact (V.notMem_end_of_isInteriorPoint hw).2 ⟨_, by simp [Manifold.halfLineMk], rfl⟩
    · exact hv.elim
  rw [DecoratedCobordism.figure_eq_of_isGluing hk ks kf₁ kf₂, BordismFigure.map_sup]
  refine congrArg (_ ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ ?_).symm
  · have hd : ∀ z ∈ N.graph.figure.1,
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 := fun z hz =>
      (hg.isLocalDiffeomorphAt_right _ (N.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt
        (by simp)
    rw [BordismFigure.map_map_of_mem j₂ ψ' _ hd fun z hz => hψd _ ?_,
      show ψ' ∘ j₂ = k₂ from funext hψr]
    rintro ⟨w, ⟨c, rfl⟩, he⟩
    obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 he
    exact h.end_notMem_core.2 y ⟨c, hy⟩
  · refine map_seamRibbons hg hk (fun y => hψd _ ?_) fun y => eventually_bicollar_map y
      ((h.eventually_collar.2 y).mono fun p hp => (hψl _ hp.1).trans (congrArg k₁ hp.2))
      (Eventually.of_forall fun p => hψr _)
    rw [hseam₀]
    exact fun hm => h.end_notMem_core.2 y (hg.injective_left.mem_set_image.1 hm)

/-- **A trade preceded by a cobordism.** -/
theorem exists_glue_left (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest)
    {M : DecoratedCobordism T S} {V' W' : DecoratedCobordism T S'} (hV : M.IsGluing V V')
    (hW : M.IsGluing W W') :
    ∃ (j₂ : V.toBordismB.carrier → V'.toBordismB.carrier)
      (σ' : Fin 1 → Circle × ℂ → W'.toBordismB.carrier)
      (ψ' : V'.toBordismB.carrier → W'.toBordismB.carrier)
      (graph' rest' : BordismFigure C V'.toBordismB.carrier),
      Function.Injective j₂ ∧
      IsSurgeryTrade R f G V' W' (fun i p => j₂ (τ i p)) σ' ψ' (j₂ ∘ χ) U graph' rest' := by
  obtain ⟨j₁, j₂, hg, hs, hf₁, hf₂, -⟩ := hV
  obtain ⟨k₁, k₂, hk, ks, kf₁, kf₂, -⟩ := hW
  obtain ⟨σ'', ψ'', hsurg, hr, hl⟩ := hg.exists_isSurgeryAlong_right hk h.surgery
  let σ' : Fin 1 → Circle × ℂ → W'.toBordismB.carrier := fun i p =>
    W'.toBordismB.toOtherPoint.symm (σ'' i p)
  let ψ' : V'.toBordismB.carrier → W'.toBordismB.carrier := fun x =>
    W'.toBordismB.toOtherPoint.symm (ψ'' (V'.toBordismB.toOtherPoint x))
  have hsurg' : V'.toBordismB.toOther.IsSurgeryAlong W'.toBordismB.toOther
      (fun i p => V'.toBordismB.toOtherPoint (j₂ (τ i p)))
      (fun i p => W'.toBordismB.toOtherPoint (σ' i p))
      (fun x => W'.toBordismB.toOtherPoint (ψ' (V'.toBordismB.toOtherPoint.symm x))) := by
    simpa only [σ', ψ', Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hsurg
  have hψr : ∀ w, w ∉ Canon.coreCircle (τ 0) → ψ' (j₂ w) = k₂ (ψ w) := fun w hw => by
    have hw' : V.toBordismB.toOtherPoint w ∈
        (⋃ i, Canon.coreCircle fun p => V.toBordismB.toOtherPoint (τ i p))ᶜ := fun hm => by
      obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
      rw [Subsingleton.elim i 0] at hc
      exact hw ⟨c, V.toBordismB.toOtherPoint.injective hc⟩
    exact W'.toBordismB.toOtherPoint.symm_apply_eq.2 (by simpa using hr _ hw')
  have hψl : ∀ u, ψ' (j₁ u) = k₁ u := fun u =>
    W'.toBordismB.toOtherPoint.symm_apply_eq.2 (hl u)
  have hseam₀ : ∀ y, bicollar M.toBordismB V.toBordismB j₁ j₂ ((0 : ℝ), y) =
      j₂ (V.toBordismB.inCollar (Manifold.halfLineMk 0, y)) := fun y => by
    simpa [bicollar] using (hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hψd : ∀ x : V'.toBordismB.carrier, x ∉ j₂ '' Canon.coreCircle (τ 0) →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ' x := fun x hx => by
    have hp : V'.toBordismB.toOtherPoint x ∈
        (⋃ i, Canon.coreCircle fun p => V'.toBordismB.toOtherPoint (j₂ (τ i p)))ᶜ := fun hm => by
      obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
      rw [Subsingleton.elim i 0] at hc
      exact hx ⟨τ 0 (c, 0), ⟨c, rfl⟩, V'.toBordismB.toOtherPoint.injective hc⟩
    exact (((V'.toBordismB.toOtherDiffeomorph.isLocalDiffeomorph x).comp _ _
      (hsurg'.isLocalDiffeomorphAt hp)).comp _ _
        (W'.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph _)).mdifferentiableAt (by simp)
  refine ⟨j₂, σ', ψ', _, _, hg.injective_right, h.push (extra := M.graph.figure.map j₁ ⊔
      ((ribbonsOver (bicollar M.toBordismB V.toBordismB j₁ j₂) S.marks {0}, ∅) :
        BordismFigure C V'.toBordismB.carrier)) hsurg'
    (fun w hw => ⟨hg.isLocalDiffeomorphAt_right w (V.notMem_end_of_isInteriorPoint hw).1,
      hg.preservesAt_right w (V.notMem_end_of_isInteriorPoint hw).1⟩)
    hg.injective_right (fun z hz => (hk.isLocalDiffeomorphAt_right _
      (W.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt (by simp)) hψr ?_ ?_
    ((DecoratedCobordism.figure_eq_of_isGluing hg hs hf₁ hf₂).trans (sup_left_comm _ _ _)) ?_⟩
  · rintro z (⟨z₀, -, rfl⟩ | hz) w hw he
    · obtain ⟨y, -, rfl⟩ := (hg.eq_iff _ _).1 he.symm
      exact (V.notMem_end_of_isInteriorPoint hw).1 ⟨_, by simp [Manifold.halfLineMk], rfl⟩
    · obtain ⟨p, -, _, rfl, hz⟩ := mem_ribbonsOver_iff.1 hz
      rw [fst_of_mem_coreFigure hz, hseam₀] at he
      obtain rfl := hg.injective_right he
      exact (V.notMem_end_of_isInteriorPoint hw).1 ⟨_, by simp [Manifold.halfLineMk], rfl⟩
  · rintro v (⟨v₀, -, rfl⟩ | hv) q w hw he
    · obtain ⟨y, -, rfl⟩ := (hg.eq_iff _ _).1 he.symm
      exact (V.notMem_end_of_isInteriorPoint hw).1 ⟨_, by simp [Manifold.halfLineMk], rfl⟩
    · exact hv.elim
  rw [DecoratedCobordism.figure_eq_of_isGluing hk ks kf₁ kf₂, BordismFigure.map_sup,
    sup_left_comm]
  refine congrArg (_ ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ ?_).symm
  · have hd : ∀ z ∈ M.graph.figure.1,
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 := fun z hz =>
      (hg.isLocalDiffeomorphAt_left _ (M.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt
        (by simp)
    rw [BordismFigure.map_map_of_mem j₁ ψ' _ hd fun z hz => hψd _ ?_,
      show ψ' ∘ j₁ = k₁ from funext hψl]
    rintro ⟨w, ⟨c, rfl⟩, he⟩
    obtain ⟨y, -, hy⟩ := (hg.eq_iff _ _).1 he.symm
    exact h.end_notMem_core.1 y ⟨c, hy⟩
  · refine map_seamRibbons hg hk (fun y => hψd _ ?_) fun y => eventually_bicollar_map y
      (Eventually.of_forall fun p => hψl _)
      ((h.eventually_collar.1 y).mono fun p hp => (hψr _ hp.1).trans (congrArg k₂ hp.2))
    rw [hseam₀]
    exact fun hm => h.end_notMem_core.1 y (hg.injective_right.mem_set_image.1 hm)

/-- **A trade beside a cobordism.** -/
theorem exists_union (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest)
    {N : DecoratedCobordism T T'} {V' W' : DecoratedCobordism (S.sum T) (S'.sum T')}
    (hV : V.IsDisjointUnion N V') (hW : W.IsDisjointUnion N W') :
    ∃ (j : V.toBordismB.carrier → V'.toBordismB.carrier)
      (σ' : Fin 1 → Circle × ℂ → W'.toBordismB.carrier)
      (ψ' : V'.toBordismB.carrier → W'.toBordismB.carrier)
      (graph' rest' : BordismFigure C V'.toBordismB.carrier),
      Function.Injective j ∧
      IsSurgeryTrade R f G V' W' (fun i p => j (τ i p)) σ' ψ' (j ∘ χ) U graph' rest' := by
  obtain ⟨F, hF, hf₁, hf₂, -⟩ := hV
  obtain ⟨F', hF', kf₁, kf₂, -⟩ := hW
  obtain ⟨σ'', ψ'', hsurg, hl, hr⟩ := exists_isSurgeryAlong_sum F hF F' hF' h.surgery
  let il : V.toBordismB.carrier → (V.toBordismB.sum N.toBordismB).carrier := Sum.inl
  let ir : N.toBordismB.carrier → (V.toBordismB.sum N.toBordismB).carrier := Sum.inr
  let il' : W.toBordismB.carrier → (W.toBordismB.sum N.toBordismB).carrier := Sum.inl
  let ir' : N.toBordismB.carrier → (W.toBordismB.sum N.toBordismB).carrier := Sum.inr
  have hil : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ il :=
    fun x => isLocalDiffeomorphAt_inl x
  have hir : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ir :=
    fun x => isLocalDiffeomorphAt_inr x
  have hil' : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ il' :=
    fun x => isLocalDiffeomorphAt_inl x
  let j : V.toBordismB.carrier → V'.toBordismB.carrier := F ∘ il
  let σ' : Fin 1 → Circle × ℂ → W'.toBordismB.carrier := fun i p =>
    W'.toBordismB.toOtherPoint.symm (σ'' i p)
  let ψ' : V'.toBordismB.carrier → W'.toBordismB.carrier := fun x =>
    W'.toBordismB.toOtherPoint.symm (ψ'' (V'.toBordismB.toOtherPoint x))
  have hsurg' : V'.toBordismB.toOther.IsSurgeryAlong W'.toBordismB.toOther
      (fun i p => V'.toBordismB.toOtherPoint (j (τ i p)))
      (fun i p => W'.toBordismB.toOtherPoint (σ' i p))
      (fun x => W'.toBordismB.toOtherPoint (ψ' (V'.toBordismB.toOtherPoint.symm x))) := by
    rw [show (fun i p => W'.toBordismB.toOtherPoint (σ' i p)) = σ'' from
        funext fun i => funext fun p => Equiv.apply_symm_apply _ _,
      show (fun x => W'.toBordismB.toOtherPoint (ψ' (V'.toBordismB.toOtherPoint.symm x))) = ψ'' from
        funext fun x => (Equiv.apply_symm_apply _ _).trans
          (congrArg ψ'' (Equiv.apply_symm_apply _ _))]
    exact hsurg
  have hψr : ∀ u, ψ' (F (ir u)) = F' (ir' u) := fun u =>
    W'.toBordismB.toOtherPoint.symm_apply_eq.2 (hr u)
  have hψd : ∀ u, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ' (F (ir u)) := fun u => by
    have hp : V'.toBordismB.toOtherPoint (F (ir u)) ∈
        (⋃ i, Canon.coreCircle fun p => V'.toBordismB.toOtherPoint (j (τ i p)))ᶜ := fun hm => by
      obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
      exact Sum.inl_ne_inr (F.injective (V'.toBordismB.toOtherPoint.injective hc))
    exact (((V'.toBordismB.toOtherDiffeomorph.isLocalDiffeomorph _).comp _ _
      (hsurg'.isLocalDiffeomorphAt hp)).comp _ _
        (W'.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph _)).mdifferentiableAt (by simp)
  refine ⟨j, σ', ψ', _, _, F.injective.comp Sum.inl_injective,
    h.push (j' := F' ∘ il') (extra := N.graph.figure.map (F ∘ ir)) hsurg'
    (fun w _ => ⟨(hil w).comp _ _ (F.isLocalDiffeomorph _),
      (hF.1 _).comp (V.toBordismB.orientation.preserves_inl N.toBordismB.orientation w)
        (F.mdifferentiable (by simp) _) ((hil w).mdifferentiableAt (by simp))⟩)
    (F.injective.comp Sum.inl_injective)
    (fun z _ => ((hil' z.1).comp _ _ (F'.isLocalDiffeomorph _)).mdifferentiableAt (by simp))
    (fun w _ => W'.toBordismB.toOtherPoint.symm_apply_eq.2 (hl (V.toBordismB.toOtherPoint w)))
    (by rintro z ⟨z₀, -, rfl⟩ w - he; exact Sum.inl_ne_inr (F.injective he))
    (by rintro v ⟨v₀, -, rfl⟩ q w - he; exact Sum.inl_ne_inr (F.injective he))
    (Prod.ext hf₁ hf₂) ?_⟩
  rw [BordismFigure.map_map_of_mem (F ∘ ir) ψ' _
    (fun z _ => ((hir z.1).comp _ _ (F.isLocalDiffeomorph _)).mdifferentiableAt (by simp))
    fun z _ => hψd _, show ψ' ∘ F ∘ ir = F' ∘ ir' from funext hψr]
  exact Prod.ext kf₁ kf₂

end DGGPR.Spanning.IsSurgeryTrade

end
