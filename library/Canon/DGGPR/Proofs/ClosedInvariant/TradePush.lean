/-
Surgery trades carried along embeddings.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.PartGraph
import Canon.DGGPR.Proofs.ClosedInvariant.TradeData
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.DGGPR.Proofs.Local.ImageFamily
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero

/-!
# Surgery trades carried along embeddings

The data of a surgery trade in a bordism is carried by an embedding that is defined on the whole
bordism and is a local diffeomorphism at its inner points: the trade in the bigger bordism has
the same chart followed by the embedding, and a common figure outside may be added.

## Main results

* `DGGPR.Spanning.IsSurgeryTrade.isLocalDiffeomorphAt`: the gluing map off the core.
* `DGGPR.Spanning.IsSurgeryTrade.push`: the carried trade.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] {X Y : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

/-- Maps equal near the points and on the coupons of a figure carry it alike. -/
theorem BordismFigure.map_congr {f g : X → Y} {T : BordismFigure C X}
    (h₁ : ∀ z ∈ T.1, f =ᶠ[𝓝 z.1] g) (h₂ : ∀ w ∈ T.2, ∀ q, f (w.1 q) = g (w.1 q)) :
    T.map f = T.map g := by
  refine Prod.ext (image_congr fun z hz => ?_)
    (image_congr fun w hw => Prod.ext (funext (h₂ w hw)) rfl)
  have e : (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f z.1 :
      EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g z.1 := (h₁ z hz).mfderiv_eq
  exact figurePoint_ext (h₁ z hz).self_of_nhds (congrArg (fun L => L z.2.1) e)
    (congrArg (fun L => L z.2.2.1) e) _

end DGGPR

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Core

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a core as a ribbon is the core of the carried tube. -/
theorem coreFigure_map (τ : Circle × ℂ → X) (G : C) (j : X → Y)
    (hτ : ∀ s : ℝ,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ ∘ Canon.Link.tubeCover) (s, 0))
    (hj : ∀ s : ℝ,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (τ (Canon.Link.tubeCover (s, 0)))) :
    (coreFigure τ G).map j = coreFigure (fun p => j (τ p)) G := by
  have e : ∀ (s : ℝ) (v : ℝ × ℂ),
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (((fun p => j (τ p))) ∘ Canon.Link.tubeCover) (s, 0) v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (τ (Canon.Link.tubeCover (s, 0)))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ ∘ Canon.Link.tubeCover) (s, 0) v) := fun s v =>
    congrArg (fun L => L v) (mfderiv_comp (s, (0 : ℂ)) (hj s) (hτ s))
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _)
  · rintro ⟨_, ⟨s, a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨s, a, ha, b, hb, c, figurePoint_ext rfl ?_ ?_ _⟩
    · simp only [map_smul, e]
      rfl
    · simp only [map_add, map_smul, e]
      rfl
  · rintro ⟨s, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨s, a, ha, b, hb, c, rfl⟩, figurePoint_ext rfl ?_ ?_ _⟩
    · simp only [map_smul, e]
      rfl
    · simp only [map_add, map_smul, e]
      rfl

end Core

namespace IsSurgeryTrade

variable {S S' T T' : DecoratedSurface C} {R : FreeMonoidalCategory (C × Bool)}
  {f : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj R} {G : C}
  {V W : DecoratedCobordism S S'} {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
  {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}

/-- The core of the tube is closed. -/
theorem isClosed_core (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest) :
    IsClosed (Canon.coreCircle (τ 0)) := by
  have hcl := h.surgery.isClosed_cores
  have he : (⋃ i, Canon.coreCircle fun p => V.toBordismB.toOtherPoint (τ i p)) =
      V.toBordismB.toOtherPoint '' Canon.coreCircle (τ 0) := by
    refine Eq.trans (iUnion_congr fun i => ?_) (iUnion_const _)
    rw [Subsingleton.elim i 0]
    exact range_comp V.toBordismB.toOtherPoint _
  rw [he] at hcl
  have := hcl.preimage V.toBordismB.toOtherDiffeomorph.continuous
  rwa [show ⇑V.toBordismB.toOtherDiffeomorph = ⇑V.toBordismB.toOtherPoint from rfl,
    V.toBordismB.toOtherPoint.injective.preimage_image] at this

/-- Off the core the gluing map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest)
    {x : V.toBordismB.carrier} (hx : x ∉ Canon.coreCircle (τ 0)) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ψ x := by
  have hp : V.toBordismB.toOtherPoint x ∈
      (⋃ i, Canon.coreCircle fun p => V.toBordismB.toOtherPoint (τ i p))ᶜ := fun hm => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    rw [Subsingleton.elim i 0] at hz
    exact hx ⟨z, V.toBordismB.toOtherPoint.injective hz⟩
  exact ((V.toBordismB.toOtherDiffeomorph.isLocalDiffeomorph x).comp _ _
    (h.surgery.isLocalDiffeomorphAt hp)).comp _ _
      (W.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph _)

/-- The points of the tube are inner points. -/
theorem isInteriorPoint_tube (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest) (i : Fin 1)
    (p : Circle × ℂ) : (𝓡∂ (2 + 1)).IsInteriorPoint (τ i p) :=
  ((V.toBordismB.toOtherDiffeomorph.isLocalDiffeomorph (τ i p)).isInteriorPoint_iff (by simp)).2
    (h.surgery.range_subset i ⟨p, rfl⟩)

/-- The tube followed by the covering of the solid torus is differentiable. -/
theorem mdifferentiableAt_tube (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest) (i : Fin 1)
    (q : ℝ × ℂ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ i ∘ Canon.Link.tubeCover) q :=
  (((Canon.CircleSurgery.isLocalDiffeomorph_tubeCover q).comp _ _
    ((h.surgery.gluing.link.tube i).isLocalDiffeomorph _)).comp _ _
      (V.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph _)).mdifferentiableAt (by simp)

/-- The chart has inner points as values. -/
theorem isInteriorPoint_chart (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) : (𝓡∂ (2 + 1)).IsInteriorPoint (χ p) := by
  obtain ⟨A, hA, -⟩ := h.preservesAt p hp
  refine MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
    ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)) ?_
    BoundarylessManifold.isInteriorPoint
  have e : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ p : ℝ × ℝ × ℝ → _) = A :=
    funext fun v => (hA v).symm
  rw [e]
  exact A.surjective

/-- The coloured points of a column figure are in the domain of the chart. -/
theorem fst_mem (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest)
    {A B : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (columnFigure E).1) :
    z.1 ∈ U :=
  h.column_subset (columnSlab_subset_column hz.2)

/-- The ribbons of the graph and of the common figure are at inner points. -/
theorem isInteriorPoint_fst (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest)
    {z : Σ x : V.toBordismB.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ graph.1 ∪ rest.1) : (𝓡∂ (2 + 1)).IsInteriorPoint z.1 := by
  have hrest : z ∈ rest.1 → (𝓡∂ (2 + 1)).IsInteriorPoint z.1 := fun hz => by
    have hf := V.graph.fst_mem_of_mem_figure
      ((congrArg Prod.fst h.figure_eq).ge (Or.inl hz))
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    have hb' : z.1 ∈ (𝓡∂ (2 + 1)).boundary V.toBordismB.carrier := hb
    rw [V.toBordismB.boundary_eq] at hb'
    exact hb'.elim hf.2.1 hf.2.2
  rcases hz with hz | hz
  · rcases (congrArg Prod.fst h.graph_core).le (Or.inl hz) with hz | ⟨w, hw, rfl⟩
    · exact hrest hz
    · exact h.isInteriorPoint_chart (h.fst_mem _ hw)
  · exact hrest hz

/-- **A trade carried along an embedding.**  An embedding `j` that is a local diffeomorphism at
inner points and a gluing map compatible with it carry a trade, with a figure `extra` off the
image of the inner points added to both sides. -/
theorem push (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest)
    {V' W' : DecoratedCobordism T T'} {j : V.toBordismB.carrier → V'.toBordismB.carrier}
    {j' : W.toBordismB.carrier → W'.toBordismB.carrier}
    {σ' : Fin 1 → Circle × ℂ → W'.toBordismB.carrier}
    {ψ' : V'.toBordismB.carrier → W'.toBordismB.carrier}
    (hsurg : V'.toBordismB.toOther.IsSurgeryAlong W'.toBordismB.toOther
      (fun i p => V'.toBordismB.toOtherPoint (j (τ i p)))
      (fun i p => W'.toBordismB.toOtherPoint (σ' i p))
      (fun x => W'.toBordismB.toOtherPoint (ψ' (V'.toBordismB.toOtherPoint.symm x))))
    (hjd : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j w ∧
        V.toBordismB.orientation.PreservesAt V'.toBordismB.orientation j w)
    (hji : Function.Injective j)
    (hj' : ∀ z ∈ W.graph.figure.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j' z.1)
    (hψ' : ∀ w, w ∉ Canon.coreCircle (τ 0) → ψ' (j w) = j' (ψ w))
    {extra : BordismFigure C V'.toBordismB.carrier}
    (hext₁ : ∀ z ∈ extra.1, ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w → j w ≠ z.1)
    (hext₂ : ∀ v ∈ extra.2, ∀ q, ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w → j w ≠ v.1 q)
    (hV : V'.graph.figure = V.graph.figure.map j ⊔ extra)
    (hW : W'.graph.figure = W.graph.figure.map j' ⊔ extra.map ψ') :
    IsSurgeryTrade R f G V' W' (fun i p => j (τ i p)) σ' ψ' (j ∘ χ) U (graph.map j ⊔ extra)
      (rest.map j ⊔ extra) := by
  have hχd : ∀ p ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ p := fun p hp =>
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hjm : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w := fun w hw =>
    (hjd w hw).1.mdifferentiableAt (by simp)
  have himg : ∀ {A B : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C A B),
      BordismFigure.map j (Figure.image (𝓡∂ (2 + 1)) χ (columnFigure E)) =
        Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (columnFigure E) := fun E =>
    map_figureImage χ j _ (fun z hz => hχd _ (h.fst_mem E hz))
      fun z hz => hjm _ (h.isInteriorPoint_chart (h.fst_mem E hz))
  have hcore : (coreFigure (τ 0) G).map j = coreFigure (fun p => j (τ 0 p)) G :=
    coreFigure_map _ G j (fun s => h.mdifferentiableAt_tube 0 _)
      fun s => hjm _ (h.isInteriorPoint_tube 0 _)
  have hcore' : Canon.coreCircle (fun p => j (τ 0 p)) = j '' Canon.coreCircle (τ 0) :=
    range_comp j _
  refine ⟨hsurg, h.isOpen, h.column_subset, fun p hp => ?_, fun p hp p' hp' he =>
    h.injOn hp hp' (hji he), fun p hp => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((hjd _ (h.isInteriorPoint_chart hp)).1.contMDiffAt).comp p
      (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp))).contMDiffWithinAt
  · exact (hjd _ (h.isInteriorPoint_chart hp)).2.comp (h.preservesAt p hp)
      (hjm _ (h.isInteriorPoint_chart hp)) (hχd p hp)
  · rintro z (⟨z₀, hz₀, rfl⟩ | hz) ⟨p, hp, he⟩
    · exact h.rest_ribbons z₀ hz₀ ⟨p, hp, hji he⟩
    · exact hext₁ z hz _
        (h.isInteriorPoint_chart (h.column_subset (columnSlab_subset_column hp))) he
  · rintro v (⟨v₀, hv₀, rfl⟩ | hv) q ⟨p, hp, he⟩
    · exact h.rest_coupons v₀ hv₀ q ⟨p, hp, hji he⟩
    · exact hext₂ v hv q _ (h.isInteriorPoint_chart (h.column_subset hp)) he
  · rintro z (⟨z₀, hz₀, rfl⟩ | hz) hm <;> rw [hcore'] at hm <;> obtain ⟨w, ⟨c, rfl⟩, he⟩ := hm
    · exact h.graph_ribbons z₀ hz₀ ⟨c, hji he⟩
    · exact hext₁ z hz _ (h.isInteriorPoint_tube 0 _) he
  · rintro v (⟨v₀, hv₀, rfl⟩ | hv) q hm <;> rw [hcore'] at hm <;> obtain ⟨w, ⟨c, rfl⟩, he⟩ := hm
    · exact h.graph_coupons v₀ hv₀ q ⟨c, hji he⟩
    · exact hext₂ v hv q _ (h.isInteriorPoint_tube 0 _) he
  · rw [BordismFigure.map_sup, hW, ← h.graph_map]
    refine congrArg (· ⊔ _) ?_
    have hoff : ∀ w, w ∉ Canon.coreCircle (τ 0) → j w ∉ Canon.coreCircle (fun p => j (τ 0 p)) :=
      fun w hw hm => hw (by rw [hcore'] at hm; exact hji.mem_set_image.1 hm)
    rw [BordismFigure.map_map_of_mem j ψ' _ (fun z hz => hjm _ (h.isInteriorPoint_fst (.inl hz)))
      fun z hz => ?_, BordismFigure.map_map_of_mem ψ j' _ (fun z hz =>
        (h.isLocalDiffeomorphAt (h.graph_ribbons z hz)).mdifferentiableAt (by simp))
      fun z hz => hj' _ ((congrArg Prod.fst h.graph_map).le ⟨z, hz, rfl⟩)]
    · exact BordismFigure.map_congr (fun z hz => eventually_of_mem
        (h.isClosed_core.isOpen_compl.mem_nhds (h.graph_ribbons z hz)) fun w hw => hψ' w hw)
        fun v hv q => hψ' _ (h.graph_coupons v hv q)
    · have hp : V'.toBordismB.toOtherPoint (j z.1) ∈
          (⋃ i, Canon.coreCircle fun p => V'.toBordismB.toOtherPoint (j (τ i p)))ᶜ := fun hm => by
        obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
        rw [Subsingleton.elim i 0] at hc
        exact hoff _ (h.graph_ribbons z hz) ⟨c, V'.toBordismB.toOtherPoint.injective hc⟩
      exact (((V'.toBordismB.toOtherDiffeomorph.isLocalDiffeomorph (j z.1)).comp _ _
        (hsurg.isLocalDiffeomorphAt hp)).comp _ _
          (W'.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph _)).mdifferentiableAt (by simp)
  · rw [← hcore, ← himg, sup_right_comm _ _ (coreFigure _ _ |>.map j), ← BordismFigure.map_sup,
      h.graph_core, BordismFigure.map_sup, sup_right_comm]
  · rw [hV, h.figure_eq, BordismFigure.map_sup, himg, sup_right_comm]

end IsSurgeryTrade

end DGGPR.Spanning

end
