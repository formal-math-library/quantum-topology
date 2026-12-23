/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.CoreColumn

/-!
# One surgery adds the core with a coupon

In a graph theory with the law of the trade for the unit colour, the vector of a filling of a
surgered manifold is a multiple of that of a filling of the manifold before the surgery whose graph
is the old one, moved and carried back, and the core of the tube with one coupon on it.

## Main definitions

* `ShortProofs.SurgeryHQFT.coreCouponFigure`: the core with a coupon on it.

## Main results

* `ShortProofs.SurgeryHQFT.exists_coreCoupon_of_surgery`: the step.
-/

open scoped Manifold ContDiff Topology Real
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Function
open SkeinStructure.GraphBasis
open DGGPR.Spanning (IsSurgeryTrade IsCubeFamilyIn IsCubeFamily columnFigure columnSlab column
  strandPoints)

noncomputable section

universe w v u

namespace ShortProofs.SurgeryHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The core of a tube with a coupon on it: the coupon in the column about the core, the core
elsewhere. -/
def coreCouponFigure {M N : ClosedOrientedManifold 2} {V : BordismB M N}
    (τ : Circle × ℂ → V.toOther.carrier) (r : ℝ) {G : C} (g : G ⟶ G) :
    BordismFigure C V.carrier :=
  ({z ∈ (DGGPR.Spanning.coreFigure (fun q => V.toOtherPoint.symm (τ q)) G).1 |
      z.1 ∉ coreColumn τ r '' columnSlab}, ∅) ⊔
    Figure.image (𝓡∂ (2 + 1)) (coreColumn τ r) (columnFigure (RibbonDiagramB.coupon
      (FreeMonoidalCategory.of (G, true)) (FreeMonoidalCategory.of (G, true)) g))

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a union of figures is the union of their images. -/
theorem image_sup {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (φ : ℝ × ℝ × ℝ → X) (F F' : Figure C) :
    Figure.image (𝓡∂ (2 + 1)) φ (F ⊔ F') =
      Figure.image (𝓡∂ (2 + 1)) φ F ⊔ Figure.image (𝓡∂ (2 + 1)) φ F' := by
  refine Prod.ext (image_union _ _ _) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨w₀, h₀ | h₀, h⟩
    exacts [Or.inl ⟨w₀, h₀, h⟩, Or.inr ⟨w₀, h₀, h⟩]
  · rintro (⟨w₀, h₀, h⟩ | ⟨w₀, h₀, h⟩)
    exacts [⟨w₀, Or.inl h₀, h⟩, ⟨w₀, Or.inr h₀, h⟩]

/-- An expression from one point to itself shows only points over the open square. -/
theorem mem_slab_of_columnFigure {a : C × Bool}
    (E : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a))
    (F : Diagram (RibbonDiagramB.point a) (RibbonDiagramB.point a)) (hF : F.figure = E.figure) :
    (∀ z ∈ (columnFigure E).1, z.1 ∈ columnSlab ∧ z.1.2.1 < 1) ∧
      ∀ w ∈ (columnFigure E).2, ∀ q, w.1 q ∈ columnSlab ∧ (w.1 q).2.1 < 1 := by
  rw [DGGPR.Spanning.columnFigure_point E F hF]
  constructor
  · rintro z (⟨t, ht, x, -, y, -, w, rfl⟩ | ⟨r, s, hs, x, -, y, -, w, rfl⟩)
    · refine ⟨DGGPR.Spanning.axis_mem_columnSlab ?_, by norm_num⟩
      rcases ht with ht | ht <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · obtain ⟨hc, hsq⟩ := DGGPR.Spanning.mem_closedCube_of_mem_figure F (F.strand_mem_support r hs)
      exact ⟨DGGPR.Spanning.closedCube_subset_columnSlab hc, hsq.2.2⟩
  · rintro _ ⟨c, rfl⟩ q
    have h := F.plaque_mem_openCube c q.1 q.2
    show F.plaque c q ∈ columnSlab ∧ (F.plaque c q).2.1 < 1
    exact ⟨⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩, by linarith [h.2.1],
      by linarith [h.2.2]⟩, h.1.2.2⟩

variable {k : Type w} [Field k] [BraidedCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Cobordisms on one bordism that show two expressions of one value in a column, and one figure
elsewhere, have one vector. -/
theorem fillingVector_eq_of_eval_eq (hT : IsLocalTheory θ obj map μ u) {S : DecoratedSurface C}
    {X Y : FreeMonoidalCategory (C × Bool)}
    {W : Fin 2 → DecoratedCobordism DecoratedSurface.empty S}
    {E : Fin 2 → RibbonDiagramB C X Y} (h : IsCubeFamily W E)
    (he : RibbonDiagramB.eval θ (E 0) = RibbonDiagramB.eval θ (E 1)) :
    fillingVector map u (W 0) = fillingVector map u (W 1) := by
  have hsub := hT.substitution ![1, -1] (by simp [Fin.sum_univ_two, he]) _ h
  simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using hsub

/-- **One surgery.**  The vector of a filling of the surgered manifold is a multiple of that of
the filling of the manifold before the surgery by the moved graph, carried back, and the core
with one coupon. -/
theorem exists_coreCoupon_of_surgery (hT : IsLocalTheory θ obj map μ u) {G : C}
    (htrade : HasTradeLaw map u G (𝟙_ C)) {a : k} (ha : a ≠ 0)
    (hloop : RibbonDiagramB.eval θ (loopExpr (𝟙_ C)) =
      a • RibbonDiagramB.eval θ (RibbonDiagramB.id FreeMonoidalCategory.unit))
    {S : DecoratedSurface C}
    {V V' : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
    {τ : Circle × ℂ → V.toOther.carrier} {σ : Circle × ℂ → V'.toOther.carrier}
    {f : V.toOther.carrier → V'.toOther.carrier}
    (h : V.toOther.IsSurgeryAlong V'.toOther (fun _ : Fin 1 => τ) (fun _ => σ) f)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) V') (n : ℤ) :
    ∃ (e : V'.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier)
      (_ : CGP.IsBordismEquiv V' V' e)
      (T₀ N : CobordismGraph (S := DecoratedSurface.empty) (S' := S) V) (r : ℝ) (g : G ⟶ G)
      (c : k), 0 < r ∧
      T₀.figure.map (surgeryMap (V := V) (V' := V') f) = T.figure.map e ∧
      (∀ z ∈ T₀.figure.1, z.1 ∉ tubeBox τ r) ∧ (∀ w ∈ T₀.figure.2, ∀ q, w.1 q ∉ tubeBox τ r) ∧
      N.figure = T₀.figure ⊔ coreCouponFigure τ r g ∧
      fillingVector map u (⟨V', T, n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
        c • fillingVector map u (⟨V, N, n⟩ : DecoratedCobordism DecoratedSurface.empty S) := by
  obtain ⟨g, htrade⟩ := htrade
  have hτ := isOrientedTube_of_surgery h
  have : Nonempty V.carrier := ⟨V.toOtherPoint.symm (τ (1, 0))⟩
  set ψ := surgeryMap (V := V) (V' := V') f with hψdef
  -- the graph is moved off the new core and carried back
  set κ : ℝ → V'.carrier := fun s => V'.toOtherPoint.symm (σ (Circle.exp s, 0)) with hκdef
  have hκc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ κ :=
    V'.toOtherDiffeomorph.symm.contMDiff.comp
      ((h.gluing.newTube_isLocalDiffeomorph 0).contMDiff.comp
      (contMDiff_circleExp.prodMk contMDiff_const))
  have hrange : range κ = coreSet σ := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨Complex.arg z, by simp [hκdef, Circle.exp_arg]⟩
  have hσint : ∀ x ∈ coreSet σ, (𝓡∂ (2 + 1)).IsInteriorPoint x := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact isInteriorPoint_newTube h _
  have hσc : IsCompact (coreSet σ) := (isCompact_range ((h.gluing.newTube_isOpenEmbedding
    0).continuous.comp (continuous_id.prodMk continuous_const))).image
      V'.toOtherDiffeomorph.symm.continuous
  obtain ⟨e, he, hd⟩ := exists_bordismEquiv_disjoint_range T hκc (hrange ▸ hσc)
    fun s => hσint _ (hrange ▸ mem_range_self s)
  rw [hrange, ← T.support_map e he] at hd
  obtain ⟨T₂, hT₂, hav₂⟩ := exists_chart_notMem (T.map e he) hσc.isClosed hσint hd
  obtain ⟨T₀, hT₀, -, hT₀O⟩ := exists_pullback (S := DecoratedSurface.empty) (S' := S) (ψ := ψ)
    (O := (coreSet τ)ᶜ) (A := coreSet σ) (isClosed_coreSet h).isOpen_compl
    (fun x hx => isLocalDiffeomorphAt_surgeryMap h hx) (injOn_surgeryMap h)
    (fun x hx => preservesAt_surgeryMap h hx) (image_surgeryMap h)
    (boundaryMap_notMem_coreSet h) (surgeryMap_inCollar h) (surgeryMap_outCollar h) T₂ hav₂
  obtain ⟨h₀1, h₀2⟩ := figure_notMem_of_chart T₀ (A := coreSet τ) hT₀O
  obtain ⟨r, hr, hKd⟩ := exists_tubeBox_disjoint hτ T₀.isClosed_support
    (disjoint_support_of_figure T₀ (fun x hx => isInteriorPoint_of_mem_coreSet h hx) h₀1 h₀2)
  set K := tubeBox τ r with hKdef
  have hKint : ∀ x ∈ K, (𝓡∂ (2 + 1)).IsInteriorPoint x := by
    rintro _ ⟨q, -, rfl⟩
    exact isInteriorPoint_tube h _
  have hcoreK : coreSet τ ⊆ K := coreSet_subset_tubeBox hτ hr.le
  obtain ⟨T₃, hT₃, hT₃K⟩ := exists_chart_notMem T₀ (isCompact_tubeBox hτ r).isClosed hKint hKd
  obtain ⟨h₃1, h₃2⟩ := figure_notMem_of_chart T₃ hT₃K
  -- the loop of the unit colour and the core
  set Bx : Set (ℝ × ℝ × ℝ) := Ioo (-1 / 4) (5 / 4) ×ˢ (Ioo (-1 / 8) (5 / 4) ×ˢ Ioo (-2) 3)
  have hBx : ∀ p ∈ Bx, loopMap τ r p ∈ K ∧ loopMap τ r p ∉ coreSet τ := fun p hp => by
    obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, -⟩ := hp
    refine ⟨tubeCoord_mem_tubeBox hτ (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩), fun hm => ?_⟩
    iterate 4 (show _ ≤ _; nlinarith)
    have h0 := congrArg Prod.snd ((tubeCoord_mem_coreSet_iff hτ _).1 hm)
    simp only [Prod.snd_zero] at h0
    nlinarith
  have hcube : openCube ⊆ Bx := fun p ⟨⟨⟨hx, hx'⟩, hy, hy'⟩, ht, ht'⟩ =>
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  set Q : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)
  have hQBx : Q ⊆ Bx := fun p ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, ht, ht'⟩ =>
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hQc : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcubeQ : openCube ⊆ Q := fun p hp =>
    ⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2, Ioo_subset_Icc_self hp.2⟩
  have hBt : ∀ p ∈ Bx, p ∈ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo (-2 : ℝ) 3} := fun p hp => hp.2.2
  obtain ⟨Tc, hTc, hTcK⟩ := exists_coreGraph (S := DecoratedSurface.empty) (S' := S) hτ G
    (show 0 < r / 24 by positivity)
  obtain ⟨T₄, hT₄1, hT₄2⟩ := CobordismGraph.exists_union T₃ Tc fun h₁ h₂ p hp q hq heq => by
    obtain ⟨b, hb, hb1, hb2⟩ := hTcK h₂ q hq
    exact hT₃K h₁ p hp (heq.trans hb ▸ tubeCoord_mem_tubeBox hτ
      (hb1.le.trans (by linarith)) (hb2.le.trans (by linarith)))
  set KL := loopMap τ r '' Q with hKL
  have hKLc : IsCompact KL := hQc.image (contMDiff_loopMap hτ).continuous
  have hKLK : KL ⊆ K := image_subset_iff.2 fun p hp => (hBx p (hQBx hp)).1
  obtain ⟨T₅, hT₅, hT₅L⟩ := exists_chart_notMem T₄ hKLc.isClosed (fun x hx => hKint x (hKLK hx))
    (disjoint_support_of_figure T₄ (fun x hx => hKint x (hKLK hx))
      (fun z hz hzL => by
        rw [hT₄1, hTc] at hz
        rcases hz with hz | hz
        · exact h₃1 z hz (hKLK hzL)
        · obtain ⟨p, hp, hpe⟩ := hzL
          obtain ⟨_, ⟨y, rfl⟩, hy⟩ : z.1 ∈ coreSet τ := by
            obtain ⟨s, -, -, -, -, -, rfl⟩ := hz
            exact ⟨_, ⟨_, rfl⟩, rfl⟩
          exact (hBx p (hQBx hp)).2 (hpe ▸ ⟨_, ⟨y, rfl⟩, hy⟩))
      (fun w hw q hqL => by
        rw [hT₄2, hTc] at hw
        exact hw.elim (fun hw => h₃2 w hw q (hKLK hqL)) (notMem_empty w)))
  obtain ⟨TL, hTL, hTLc⟩ := exists_loopGraph (S := DecoratedSurface.empty) (S' := S) (W := V)
    (𝟙_ C) (φ := loopMap τ r) (contMDiff_loopMap hτ).contMDiffOn
    ((injOn_loopMap hτ hr.ne').mono fun p hp => hBt p (hcube hp))
    fun p _ => preservesAt_loopMap hτ hr.ne' p
  obtain ⟨T₆, hT₆1, hT₆2⟩ := CobordismGraph.exists_union T₅ TL fun h₁ h₂ p hp q hq heq =>
    hT₅L h₁ p hp (heq ▸ image_mono hcubeQ (hTLc h₂ q hq))
  -- the loop in the surgered manifold
  set φ := ψ ∘ loopMap τ r with hφdef
  have hφd : ∀ p ∈ Bx, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ p := fun p hp =>
    (isLocalDiffeomorphAt_surgeryMap h (hBx p hp).2).contMDiffAt.comp p
      (contMDiff_loopMap hτ).contMDiffAt
  have hφo : ∀ p ∈ Bx, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt V'.orientation φ p := fun p hp =>
    (preservesAt_surgeryMap h (hBx p hp).2).comp (preservesAt_loopMap hτ hr.ne' p)
      ((isLocalDiffeomorphAt_surgeryMap h (hBx p hp).2).mdifferentiableAt (by simp))
      ((contMDiff_loopMap hτ).mdifferentiableAt (by simp))
  have hφi : InjOn φ Bx := fun p hp q hq e' => injOn_loopMap hτ hr.ne' (hBt p hp) (hBt q hq)
    (injOn_surgeryMap h (hBx p hp).2 (hBx q hq).2 e')
  have hfig₂ : T₂.figure = T₃.figure.map ψ := by rw [hT₃, hT₀]
  have h₂1 : ∀ z ∈ T₂.figure.1, ∀ x ∈ K, x ∉ coreSet τ → z.1 ≠ ψ x := fun z hz x hx hxc e' => by
    rw [hfig₂] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    exact h₃1 z' hz' (injOn_surgeryMap h (fun hm => h₃1 z' hz' (hcoreK hm)) hxc e' ▸ hx)
  have h₂2 : ∀ w ∈ T₂.figure.2, ∀ q, ∀ x ∈ K, x ∉ coreSet τ → w.1 q ≠ ψ x :=
    fun w hw q x hx hxc e' => by
      rw [hfig₂] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      exact h₃2 w' hw' q (injOn_surgeryMap h (fun hm => h₃2 w' hw' q (hcoreK hm)) hxc e' ▸ hx)
  have hψKc : IsCompact (ψ '' KL) := hKLc.image_of_continuousOn fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hx
    exact (isLocalDiffeomorphAt_surgeryMap h
      (hBx p (hQBx hp)).2).contMDiffAt.continuousAt.continuousWithinAt
  have hψKint : ∀ x ∈ ψ '' KL, (𝓡∂ (2 + 1)).IsInteriorPoint x := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ((isLocalDiffeomorphAt_surgeryMap h (hBx p (hQBx hp)).2).isInteriorPoint_iff
      (by simp)).1 (hKint _ (hBx p (hQBx hp)).1)
  obtain ⟨T₂', hT₂', hav'⟩ := exists_chart_notMem T₂ hψKc.isClosed hψKint
    (disjoint_support_of_figure T₂ hψKint
      (fun z hz ⟨x, ⟨p, hp, hpx⟩, hx⟩ => h₂1 z hz x (hpx ▸ (hBx p (hQBx hp)).1)
        (hpx ▸ (hBx p (hQBx hp)).2) hx.symm)
      fun w hw q ⟨x, ⟨p, hp, hpx⟩, hx⟩ => h₂2 w hw q x (hpx ▸ (hBx p (hQBx hp)).1)
        (hpx ▸ (hBx p (hQBx hp)).2) hx.symm)
  obtain ⟨TL', hTL', hTLc'⟩ := exists_loopGraph (S := DecoratedSurface.empty) (S' := S) (W := V')
    (𝟙_ C) (φ := φ) (fun p hp => (hφd p (hcube hp)).contMDiffWithinAt) (hφi.mono hcube)
    fun p hp => hφo p (hcube hp)
  obtain ⟨T₇, hT₇1, hT₇2⟩ := CobordismGraph.exists_union T₂' TL' fun h₁ h₂ p hp q hq heq => by
    obtain ⟨x, hx, hxe⟩ := hTLc' h₂ q hq
    exact hav' h₁ p hp (heq.trans hxe.symm ▸
      mem_image_of_mem ψ (mem_image_of_mem _ (hcubeQ hx)))
  set L₀ := (Figure.image (𝓡∂ (2 + 1)) (loopMap τ r) (loopExpr (𝟙_ C)).figure).1 with hL₀
  have hL2 : ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
      (χ : ℝ × ℝ × ℝ → Y) (E : Figure C), E.2 = ∅ → (Figure.image (𝓡∂ (2 + 1)) χ E).2 = ∅ :=
    fun χ E hE => eq_empty_iff_forall_notMem.2 fun z ⟨w, hw, _⟩ => notMem_empty w (hE ▸ hw)
  have hfig₇ : T₇.figure = BordismFigure.map ψ (T₃.figure.1 ∪ L₀, T₃.figure.2) := by
    refine Prod.ext ?_ ?_
    · rw [hT₇1, hT₂', hfig₂, hTL']
      show _ = (fun z => _) '' (T₃.figure.1 ∪ L₀)
      rw [image_union]
      refine congrArg₂ (· ∪ ·) rfl ?_
      simp only [L₀, Figure.image, image_image]
      refine image_congr fun w hw => (map_pushPoint w ?_ ?_).symm
      · exact (isLocalDiffeomorphAt_surgeryMap h
          (hBx _ (hcube (loopExpr_mem_openCube (𝟙_ C) hw))).2).mdifferentiableAt (by simp)
      · exact (contMDiff_loopMap hτ).mdifferentiableAt (by simp)
    · rw [hT₇2, hT₂', hfig₂, hTL', hL2 _ _ (loopExpr_figure_snd (𝟙_ C)), union_empty]
      rfl
  -- the column of the trade
  set χ := tradeColumn τ r with hχdef
  set core := DGGPR.Spanning.coreFigure (fun q => V.toOtherPoint.symm (τ q)) G with hcoredef
  let R := (FreeMonoidalCategory.of (G, true)).tensor (FreeMonoidalCategory.of (𝟙_ C, true))
  let rest : BordismFigure C V.carrier :=
    ({z ∈ T₃.figure.1 ∪ L₀ ∪ core.1 | z.1 ∉ χ '' columnSlab}, T₃.figure.2)
  have hcol : ∀ p ∈ tradeDomain, χ p ∈ K := fun p hp => by
    obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, -⟩ := hp
    refine tubeCoord_mem_tubeBox hτ (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩)
    iterate 4 (show _ ≤ _; nlinarith)
  have hdom : ∀ {p : ℝ × ℝ × ℝ}, p ∈ columnSlab → p ∈ tradeDomain := fun hp =>
    column_subset_tradeDomain (DGGPR.Spanning.columnSlab_subset_column hp)
  have hcol' : ∀ p ∈ tradeDomain, coreColumn τ r p ∈ K := fun p hp =>
    hcol _ (leftHalf_mem_tradeDomain hp)
  have hidfig : T₃.figure.1 ∪ L₀ ∪ core.1 =
      rest.1 ∪ (Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (RibbonDiagramB.id R))).1 := by
    ext z
    constructor
    · intro hz
      by_cases hzc : z.1 ∈ χ '' columnSlab
      · refine Or.inr ((mem_tradeColumn_iff hτ hr G (𝟙_ C) z).1 ⟨?_, hzc⟩)
        rcases hz with (hz | hz) | hz
        · obtain ⟨p, hp, hpe⟩ := hzc
          exact (h₃1 z hz (hpe ▸ hcol p (hdom hp))).elim
        · exact Or.inr hz
        · exact Or.inl hz
      · exact Or.inl ⟨hz, hzc⟩
    · rintro (hz | hz)
      · exact hz.1
      · rcases ((mem_tradeColumn_iff hτ hr G (𝟙_ C) z).2 hz).1 with hz | hz
        · exact Or.inr hz
        · exact Or.inl (Or.inr hz)
  have hid2 : (Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (RibbonDiagramB.id R))).2 = ∅ :=
    hL2 _ _ (congrArg Prod.snd (DGGPR.Spanning.columnFigure_id R))
  have hrestc : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column := fun w hw q ⟨p, hp, hpe⟩ =>
    h₃2 w hw q (hpe ▸ hcol p (column_subset_tradeDomain hp))
  have hfamR : IsCubeFamilyIn (fun _ : Unit => (⟨V, T₆, n⟩ : DecoratedCobordism _ S))
      (fun _ => RibbonDiagramB.id R) V χ tradeDomain rest n := by
    refine ⟨isOpen_tradeDomain, column_subset_tradeDomain, (contMDiff_tradeColumn hτ).contMDiffOn,
      injOn_tradeColumn hτ hr.ne', fun p _ => preservesAt_tradeColumn hτ hr.ne' p,
      fun z hz => hz.2, hrestc, fun _ => ⟨_, CGP.isBordismEquiv_refl V, rfl, ?_⟩⟩
    rw [Diffeomorph.coe_refl, BordismFigure.map_id_eq]
    refine Prod.ext ?_ ?_
    · rw [hT₆1, hT₅, hT₄1, hTc, hTL]
      exact (union_right_comm _ _ _).trans hidfig
    · rw [hT₆2, hT₅, hT₄2, hTc, hTL, hL2 _ _ (loopExpr_figure_snd (𝟙_ C)), union_empty]
      show T₃.figure.2 ∪ ∅ = rest.2 ∪ _
      rw [hid2]
  -- the coupon is the coupon on the core beside the strand
  let g' : G ⟶ G := (ρ_ G).inv ≫ g ≫ (ρ_ G).hom
  let E₁ : RibbonDiagramB C (FreeMonoidalCategory.of (G, true))
      (FreeMonoidalCategory.of (G, true)) := RibbonDiagramB.coupon _ _ g'
  obtain ⟨Wrow, hWrow, -⟩ := DGGPR.Spanning.exists_isCubeFamilyIn_of_row hfamR
    (ι := Bool) fun b => if b then E₁.tensor (RibbonDiagramB.id _) else RibbonDiagramB.coupon R R g
  have hrow : fillingVector map u (Wrow false) = fillingVector map u (Wrow true) := by
    refine fillingVector_eq_of_eval_eq hT ((IsCubeFamily.comp ⟨_, _, _, _, _, hWrow⟩
      ![some false, some true])) ?_
    have hx : ∀ x : G ⊗ 𝟙_ C ⟶ G ⊗ 𝟙_ C, x = ((ρ_ G).inv ≫ x ≫ (ρ_ G).hom) ⊗ₘ 𝟙 (𝟙_ C) :=
      fun x => by simp [MonoidalCategory.whiskerRight_id]
    exact hx g
  obtain ⟨e₁, he₁, hw₁, hN₁⟩ : ∃ e₁ : (Wrow false).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1),
      𝓡∂ (2 + 1)⟯ V.carrier, CGP.IsBordismEquiv (Wrow false).toBordismB V e₁ ∧
      (Wrow false).weight = n ∧ (Wrow false).graph.figure.map e₁ = rest ⊔
        Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (RibbonDiagramB.coupon R R g)) :=
    hWrow.member (some false)
  obtain ⟨e₂, he₂, hw₂, hN₂⟩ : ∃ e₂ : (Wrow true).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1),
      𝓡∂ (2 + 1)⟯ V.carrier, CGP.IsBordismEquiv (Wrow true).toBordismB V e₂ ∧
      (Wrow true).weight = n ∧ (Wrow true).graph.figure.map e₂ = rest ⊔
        Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E₁.tensor (RibbonDiagramB.id _))) :=
    hWrow.member (some true)
  have hcore : Canon.coreCircle (fun q => V.toOtherPoint.symm (τ q)) = coreSet τ := by
    rw [coreSet, Canon.coreCircle, Canon.coreCircle, ← range_comp]
    rfl
  have htr : IsSurgeryTrade R g G
      (⟨V, (Wrow false).graph.map e₁ he₁, n⟩ : DecoratedCobordism _ S)
      (⟨V', T₇, n⟩ : DecoratedCobordism _ S) (fun _ q => V.toOtherPoint.symm (τ q))
      (fun _ q => V'.toOtherPoint.symm (σ q)) ψ χ tradeDomain
      (T₃.figure.1 ∪ L₀, T₃.figure.2) rest := by
    refine ⟨?_, isOpen_tradeDomain, column_subset_tradeDomain,
      (contMDiff_tradeColumn hτ).contMDiffOn, injOn_tradeColumn hτ hr.ne',
      fun p _ => preservesAt_tradeColumn hτ hr.ne' p, fun z hz => hz.2, hrestc, ?_, ?_,
      hfig₇.symm, Prod.ext ?_ ?_, ((Wrow false).graph.figure_map e₁ he₁).trans hN₁⟩
    · simpa [hψdef, surgeryMap] using h
    · intro z hz
      rw [hcore]
      rcases hz with hz | hz
      · exact fun hm => h₃1 z hz (hcoreK hm)
      · obtain ⟨w, hw, rfl⟩ := hz
        exact (hBx _ (hcube (loopExpr_mem_openCube (𝟙_ C) hw))).2
    · intro w hw q
      rw [hcore]
      exact fun hm => h₃2 w hw q (hcoreK hm)
    · exact hidfig
    · show T₃.figure.2 ∪ core.2 = rest.2 ∪ _
      rw [hid2, show core.2 = ∅ from rfl]
  obtain ⟨c, hc⟩ := htrade _ _ _ _ _ _ _ _ _ htr fun t _ => by
    rw [hcore]
    exact ⟨(tradeColumn_mem_coreSet_iff hτ hr.ne' _ t).2 rfl, fun hm => by
      have := (tradeColumn_mem_coreSet_iff hτ hr.ne' _ t).1 hm
      norm_num at this⟩
  -- the core with the coupon alone
  let rest' : BordismFigure C V.carrier :=
    ({z ∈ T₃.figure.1 ∪ core.1 | z.1 ∉ coreColumn τ r '' columnSlab}, T₃.figure.2)
  have hfamC : IsCubeFamilyIn (fun _ : Unit => (⟨V, T₄, n⟩ : DecoratedCobordism _ S))
      (fun _ => RibbonDiagramB.id (FreeMonoidalCategory.of (G, true))) V (coreColumn τ r)
      tradeDomain rest' n := by
    refine ⟨isOpen_tradeDomain, column_subset_tradeDomain, (contMDiff_coreColumn hτ).contMDiffOn,
      injOn_coreColumn hτ hr.ne', fun p _ => preservesAt_coreColumn hτ hr.ne' p,
      fun z hz => hz.2, fun w hw q ⟨p, hp, hpe⟩ =>
        h₃2 w hw q (hpe ▸ hcol' p (column_subset_tradeDomain hp)),
      fun _ => ⟨_, CGP.isBordismEquiv_refl V, rfl, ?_⟩⟩
    rw [Diffeomorph.coe_refl, BordismFigure.map_id_eq]
    refine Prod.ext (Set.ext fun z => ?_) ?_
    · rw [hT₄1, hTc]
      constructor
      · intro hz
        by_cases hzc : z.1 ∈ coreColumn τ r '' columnSlab
        · rcases hz with hz | hz
          · obtain ⟨p, hp, hpe⟩ := hzc
            exact (h₃1 z hz (hpe ▸ hcol' p (hdom hp))).elim
          · exact Or.inr ((mem_coreColumn_iff hτ hr G z).1 ⟨hz, hzc⟩)
        · exact Or.inl ⟨hz, hzc⟩
      · rintro (hz | hz)
        · exact hz.1
        · exact Or.inr ((mem_coreColumn_iff hτ hr G z).2 hz).1
    · rw [hT₄2, hTc]
      show T₃.figure.2 ∪ ∅ = rest'.2 ∪ _
      rw [hL2 _ _ (congrArg Prod.snd (DGGPR.Spanning.columnFigure_id _))]
  obtain ⟨Wcore, hWcore, -⟩ := DGGPR.Spanning.exists_isCubeFamilyIn_of_id hfamC
    (ι := Unit) fun _ => E₁
  obtain ⟨e₃, he₃, hw₃, hN₃⟩ := hWcore.member (some ())
  set N := (Wcore ()).graph.map e₃ he₃ with hNdef
  have hNfig : N.figure = rest' ⊔ Figure.image (𝓡∂ (2 + 1)) (coreColumn τ r) (columnFigure E₁) :=
    ((Wcore ()).graph.figure_map e₃ he₃).trans hN₃
  obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn E₁
  obtain ⟨hE₁, hE₂⟩ := mem_slab_of_columnFigure E₁ F hF
  -- the points of the right line are the loop's, those of the left one the core's
  have hright : ∀ t : ℝ, χ (1 / 2, 3 / 4, t) ∉ coreSet τ := fun t hm => by
    have := (tradeColumn_mem_coreSet_iff hτ hr.ne' _ t).1 hm
    norm_num at this
  have hcoreS : ∀ z ∈ core.1, z.1 ∈ coreSet τ := by
    rintro _ ⟨s, -, -, -, -, -, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  have hloopS : ∀ z ∈ L₀, z.1 ∉ coreSet τ := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hBx _ (hcube (loopExpr_mem_openCube (𝟙_ C) hw))).2
  have hsplit : rest.1 ∪ pushPoint χ '' strandPoints (3 / 4) true (𝟙_ C) = rest'.1 ∪ L₀ := by
    have hpair : ∀ z, z ∈ (Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (RibbonDiagramB.id R))).1 ↔
        z ∈ pushPoint χ '' strandPoints (1 / 4) true G ∨
          z ∈ pushPoint χ '' strandPoints (3 / 4) true (𝟙_ C) := fun z => by
      rw [DGGPR.Spanning.columnFigure_id_pair]
      exact Iff.of_eq (congrArg (z ∈ ·) (image_union _ _ _))
    have honR : ∀ z ∈ pushPoint χ '' strandPoints (3 / 4) true (𝟙_ C), z.1 ∉ coreSet τ := by
      rintro _ ⟨_, ⟨t, -, a', -, b', -, c', rfl⟩, rfl⟩
      exact hright t
    ext z
    constructor
    · rintro (⟨(hz | hz) | hz, hzc⟩ | hz)
      · exact Or.inl ⟨Or.inl hz, fun ⟨p, hp, hpe⟩ => h₃1 z hz (hpe ▸ hcol' p (hdom hp))⟩
      · exact Or.inr hz
      · exact Or.inl ⟨Or.inr hz, fun ⟨p, hp, hpe⟩ =>
          hzc ⟨leftHalf p, leftHalf_mem_columnSlab hp, hpe⟩⟩
      · rcases ((mem_tradeColumn_iff hτ hr G (𝟙_ C) z).2 ((hpair z).2 (Or.inr hz))).1 with h' | h'
        · exact (honR z hz (hcoreS z h')).elim
        · exact Or.inr h'
    · intro hz
      by_cases hzc : z.1 ∈ χ '' columnSlab
      · rcases hz with ⟨hz | hz, hz'⟩ | hz
        · obtain ⟨p, hp, hpe⟩ := hzc
          exact (h₃1 z hz (hpe ▸ hcol p (hdom hp))).elim
        · rcases (hpair z).1 ((mem_tradeColumn_iff hτ hr G (𝟙_ C) z).1 ⟨Or.inl hz, hzc⟩) with
            h' | h'
          · refine (hz' ((mem_coreColumn_iff hτ hr G z).2 ?_).2).elim
            rw [DGGPR.Spanning.columnFigure_id_point]
            show z ∈ pushPoint (coreColumn τ r) '' _
            rw [image_axisPoints hτ]
            exact h'
          · exact (honR z h' (hcoreS z hz)).elim
        · rcases (hpair z).1 ((mem_tradeColumn_iff hτ hr G (𝟙_ C) z).1 ⟨Or.inr hz, hzc⟩) with
            h' | h'
          · obtain ⟨_, ⟨t, -, a', -, b', -, c', rfl⟩, rfl⟩ := h'
            exact (hloopS _ hz ((tradeColumn_mem_coreSet_iff hτ hr.ne' _ t).2 rfl)).elim
          · exact Or.inr h'
      · rcases hz with ⟨hz | hz, -⟩ | hz
        · exact Or.inl ⟨Or.inl (Or.inl hz), hzc⟩
        · exact Or.inl ⟨Or.inr hz, hzc⟩
        · exact Or.inl ⟨Or.inl (Or.inr hz), hzc⟩
  have hN₂' : (Wrow true).graph.figure.map e₂ =
      N.figure ⊔ Figure.image (𝓡∂ (2 + 1)) (loopMap τ r) (loopExpr (𝟙_ C)).figure := by
    refine hN₂.trans ?_
    show rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E₁.tensor (RibbonDiagramB.id
      (FreeMonoidalCategory.of (𝟙_ C, true))))) = _
    rw [columnFigure_tensor_id E₁ F hF, image_sup, image_map_leftHalf hτ, hNfig]
    refine Prod.ext ?_ ?_
    · show rest.1 ∪ (_ ∪ pushPoint χ '' strandPoints (3 / 4) true (𝟙_ C)) = rest'.1 ∪ _ ∪ L₀
      rw [union_left_comm, hsplit, ← union_assoc, union_comm _ rest'.1]
    · show T₃.figure.2 ∪ (_ ∪ (Figure.image (𝓡∂ (2 + 1)) χ
        ((strandPoints (3 / 4) true (𝟙_ C), ∅) : Figure C)).2) = T₃.figure.2 ∪ _ ∪ _
      rw [hL2 χ ((strandPoints (3 / 4) true (𝟙_ C), ∅) : Figure C) rfl,
        hL2 _ _ (loopExpr_figure_snd (𝟙_ C))]
      simp
  -- the loop disappears in both manifolds
  have hcolBx : column ⊆ Bx := fun p ⟨⟨⟨hx, hx'⟩, hy, hy'⟩, ht, ht'⟩ =>
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hfam : IsCubeFamily
      (![(⟨V', T₂', n⟩ : DecoratedCobordism _ S), ⟨V', T₇, n⟩] : Fin 2 → _)
      ![RibbonDiagramB.id FreeMonoidalCategory.unit, loopExpr (𝟙_ C)] := by
    refine ⟨V', φ, Bx, T₂.figure, n, isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo), hcolBx,
      fun p hp => (hφd p hp).contMDiffWithinAt, hφi, hφo, ?_, ?_, fun i => ?_⟩
    · rintro z hz ⟨p, hp, hpe⟩
      have hp' := hcolBx (DGGPR.Spanning.columnSlab_subset_column hp)
      exact h₂1 z hz _ (hBx p hp').1 (hBx p hp').2 hpe.symm
    · rintro w hw q ⟨p, hp, hpe⟩
      exact h₂2 w hw q _ (hBx p (hcolBx hp)).1 (hBx p (hcolBx hp)).2 hpe.symm
    · match i with
      | 0 =>
        refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl V', rfl, ?_⟩
        refine (BordismFigure.map_id_eq T₂'.figure).trans ?_
        rw [hT₂']
        show _ = T₂.figure ⊔ Figure.image (𝓡∂ (2 + 1)) φ (columnFigure (RibbonDiagramB.id _))
        rw [columnFigure_id_unit]
        refine Prod.ext ?_ ?_
        · simp [Figure.image]
        · simp [Figure.image]
      | 1 =>
        refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl V', rfl, ?_⟩
        refine (BordismFigure.map_id_eq T₇.figure).trans ?_
        show _ = T₂.figure ⊔ Figure.image (𝓡∂ (2 + 1)) φ (columnFigure (loopExpr (𝟙_ C)))
        rw [columnFigure_loopExpr]
        exact Prod.ext (by rw [hT₇1, hT₂', hTL']; rfl) (by rw [hT₇2, hT₂', hTL']; rfl)
  have hfamN : IsCubeFamily (![(⟨V, N, n⟩ : DecoratedCobordism _ S),
      ⟨V, (Wrow true).graph.map e₂ he₂, n⟩] : Fin 2 → _)
      ![RibbonDiagramB.id FreeMonoidalCategory.unit, loopExpr (𝟙_ C)] := by
    have hpt : ∀ {p q : ℝ × ℝ × ℝ}, p ∈ columnSlab → p.2.1 < 1 → q ∈ column →
        loopMap τ r q ≠ coreColumn τ r p := fun {p q} hp hp1 hq e' => by
      simp only [coreColumn, Function.comp_apply, leftHalf_apply, tradeColumn] at e'
      have ht := hdom hp
      have := (injOn_loopMap hτ hr.ne' (hBt q (hcolBx hq)) (tradeHeight_mem ht.2.2) e')
      have h2 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) this
      simp only at h2
      linarith [hq.1.2.1]
    refine ⟨V, loopMap τ r, Bx, N.figure, n, isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo), hcolBx,
      (contMDiff_loopMap hτ).contMDiffOn, (injOn_loopMap hτ hr.ne').mono hBt,
      fun p _ => preservesAt_loopMap hτ hr.ne' p, ?_, ?_, fun i => ?_⟩
    · rintro z hz ⟨p, hp, hpe⟩
      have hp' := hcolBx (DGGPR.Spanning.columnSlab_subset_column hp)
      rw [hNfig] at hz
      rcases hz with ⟨hz | hz, -⟩ | ⟨v, hv, rfl⟩
      · exact h₃1 z hz (hpe ▸ (hBx p hp').1)
      · exact (hBx p hp').2 (hpe ▸ hcoreS z hz)
      · exact hpt (hE₁ v hv).1 (hE₁ v hv).2 (DGGPR.Spanning.columnSlab_subset_column hp) hpe
    · rintro w hw q ⟨p, hp, hpe⟩
      rw [hNfig] at hw
      rcases hw with hw | ⟨v, hv, -, ρ, hρ, -⟩
      · exact h₃2 w hw q (hpe ▸ (hBx p (hcolBx hp)).1)
      · exact hpt (hE₂ v hv (ρ q)).1 (hE₂ v hv (ρ q)).2 hp (hpe.trans (hρ q))
    · match i with
      | 0 =>
        refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl V, rfl, ?_⟩
        refine (BordismFigure.map_id_eq N.figure).trans ?_
        show _ = N.figure ⊔ Figure.image (𝓡∂ (2 + 1)) (loopMap τ r)
          (columnFigure (RibbonDiagramB.id _))
        rw [columnFigure_id_unit]
        refine Prod.ext ?_ ?_
        · simp [Figure.image]
        · simp [Figure.image]
      | 1 =>
        refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl V, rfl, ?_⟩
        refine (BordismFigure.map_id_eq _).trans ?_
        show _ = N.figure ⊔ Figure.image (𝓡∂ (2 + 1)) (loopMap τ r)
          (columnFigure (loopExpr (𝟙_ C)))
        rw [columnFigure_loopExpr]
        exact ((Wrow true).graph.figure_map e₂ he₂).trans hN₂'
  have hloop' : ∀ {W : Fin 2 → DecoratedCobordism DecoratedSurface.empty S},
      IsCubeFamily W ![RibbonDiagramB.id FreeMonoidalCategory.unit, loopExpr (𝟙_ C)] →
      fillingVector map u (W 1) = a • fillingVector map u (W 0) := fun {W} hW => by
    have hsub := hT.substitution ![a, -1] (by simp [Fin.sum_univ_two, hloop]) W hW
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul,
      ← sub_eq_add_neg, sub_eq_zero] at hsub
    exact hsub.symm
  -- the vectors
  have hmap : ∀ (W : DecoratedCobordism DecoratedSurface.empty S)
      (e' : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier)
      (he' : CGP.IsBordismEquiv W.toBordismB V e'), W.weight = n →
      fillingVector map u W = fillingVector map u
        (⟨V, W.graph.map e' he', n⟩ : DecoratedCobordism DecoratedSurface.empty S) :=
    fun W e' he' hw => congrArg (fun m => (u.hom ≫ m).hom (1 : k))
      (hT.functor.map_congr _ _ ⟨e', he', (W.graph.figure_map e' he').symm, hw⟩)
  have hW : fillingVector map u (⟨V', T, n⟩ : DecoratedCobordism _ S) =
      fillingVector map u (⟨V', T₂', n⟩ : DecoratedCobordism _ S) :=
    congrArg (fun m => (u.hom ≫ m).hom (1 : k)) (hT.functor.map_congr _ _
      ⟨e, he, by show T.figure.map e = T₂'.figure; rw [hT₂', hT₂, T.figure_map e he], rfl⟩)
  refine ⟨e, he, T₃, N, r, g', c, hr, by rw [← hfig₂, hT₂, T.figure_map e he], h₃1, h₃2, ?_, ?_⟩
  · rw [hNfig]
    refine Prod.ext ?_ ?_
    · show rest'.1 ∪ _ = T₃.figure.1 ∪ (_ ∪ _)
      rw [← union_assoc]
      refine congrArg (· ∪ _) (Set.ext fun z => ⟨?_, ?_⟩)
      · rintro ⟨hz | hz, hzc⟩
        exacts [Or.inl hz, Or.inr ⟨hz, hzc⟩]
      · rintro (hz | ⟨hz, hzc⟩)
        exacts [⟨Or.inl hz, fun ⟨p, hp, hpe⟩ => h₃1 z hz (hpe ▸ hcol' p (hdom hp))⟩,
          ⟨Or.inr hz, hzc⟩]
    · show T₃.figure.2 ∪ _ = T₃.figure.2 ∪ (∅ ∪ _)
      rw [empty_union]
  · have h1 : a • fillingVector map u (⟨V', T₂', n⟩ : DecoratedCobordism _ S) =
        c • a • fillingVector map u (⟨V, N, n⟩ : DecoratedCobordism _ S) := by
      refine (hloop' hfam).symm.trans ((?_ : _ = c • _).trans (congrArg (c • ·) (hloop' hfamN)))
      show fillingVector map u (⟨V', T₇, n⟩ : DecoratedCobordism _ S) = c • _
      rw [hc, ← hmap _ e₁ he₁ hw₁, hrow, hmap _ e₂ he₂ hw₂]
      rfl
    rw [hW]
    have := congrArg (fun x => a⁻¹ • x) h1
    simpa [smul_smul, inv_mul_cancel₀ ha, mul_comm c, ← mul_assoc] using this

end ShortProofs.SurgeryHQFT

end
