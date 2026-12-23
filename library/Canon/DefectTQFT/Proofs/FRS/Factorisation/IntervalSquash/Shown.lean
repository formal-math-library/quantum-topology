/-
Figures which over a part of the sheet are planar lines and coupons.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Collars
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Planar

/-!
# Figures shown by lines

A figure in `X × ℝ` is shown over a part of the sheet by oriented lines and rectangles in the
plane, under a parametrisation of that part, when there it consists of the planar ribbons of the
lines and of the rectangles in the slice, and no coupon crosses the border of the part.  A figure
shown in a band around an interval by a planar drawing, continued by the lines of the two modules,
splits into its part off a column over the band and the column figure of the drawing.

## Main definitions

* `DefectTQFT.FRS.figureOver S F`, `DefectTQFT.FRS.planarCoupons Φ B`: parts and coupons.
* `DefectTQFT.FRS.bandLines M N a`: the lines of the modules in the band of half width `a`.
* `DefectTQFT.FRS.bandRest M N a Γ F`: the part of a figure off the column.
* `DefectTQFT.FRS.capSquare r b`, `DefectTQFT.FRS.capWindow w b`: what is seen in a cap.
* `DefectTQFT.FRS.IsShownOver S F Φ D B`: the figure is shown over `S` by `D` and `B`.

## Main results

* `DefectTQFT.FRS.IsShownOver.eq_bandRest_sup`: the splitting.
* `DefectTQFT.FRS.IntervalCut.IsSquashData.pushRead_rest`: the squash off the band.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Function Manifold
open DefectTQFT.FlatDisc
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.RT (drawingColumn)
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The part of a figure over a part of the sheet. -/
def figureOver (S : Set X.carrier)
    (F : Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → X.carrier × ℝ) × Arrow C)) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → X.carrier × ℝ) × Arrow C) :=
  ({z ∈ F.1 | z.1.1 ∈ S}, {x ∈ F.2 | ∀ q, (x.1 q).1 ∈ S})

/-- The coupons in the slice of rectangles in the plane, with all their parametrisations. -/
def planarCoupons (Φ : ℝ × ℝ → X.carrier) (B : Set ((unitSquare → ℝ × ℝ) × Arrow C)) :
    Set ((unitSquare → X.carrier × ℝ) × Arrow C) :=
  {x | ∃ β ∈ B, x.2 = β.2 ∧ IsSameCoupon (fun q => (Φ (β.1 q), (0 : ℝ))) x.1}

/-- The figure is shown over `S` by the lines `D` and the rectangles `B` under `Φ`. -/
structure IsShownOver (S : Set X.carrier)
    (F : Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → X.carrier × ℝ) × Arrow C))
    (Φ : ℝ × ℝ → X.carrier) (D : Set ((ℝ × ℝ) × (ℝ × ℝ) × C))
    (B : Set ((unitSquare → ℝ × ℝ) × Arrow C)) : Prop where
  lines : (figureOver S F).1 = planarRibbons Φ D
  coupons : (figureOver S F).2 = planarCoupons Φ B
  split : ∀ x ∈ F.2, (∀ q, (x.1 q).1 ∈ S) ∨ ∀ q, (x.1 q).1 ∉ S

/-- The lines of the modules at distance at most `a` from the interval and off the open square. -/
def bandLines (M N : C) (a : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ) × C) :=
  {e ∈ moduleLines M N | |e.1.2 - 1 / 2| ≤ a ∧ (e.1.2 ≤ 0 ∨ 1 ≤ e.1.2)}

/-- The part of a figure off the column: what is off `S`, and the lines of the modules in the band
beyond the slab. -/
def bandRest (S : Set X.carrier) (Φ : ℝ × ℝ → X.carrier) (M N : C) (a : ℝ)
    (F : Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → X.carrier × ℝ) × Arrow C)) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → X.carrier × ℝ) × Arrow C) :=
  figureOver Sᶜ F ⊔ (planarRibbons Φ {e ∈ bandLines M N a | e.1.2 ∉ Ioo (-1 : ℝ) 2}, ∅)

/-- The rectangle of the field in the cap `b`, in the coordinates of the column. -/
def capSquare (r : ℝ → ℝ) (b : Bool) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((pictureBox r 0 0 (if b then 2 else 0)).left / 40 +
      (pictureBox r 0 0 (if b then 2 else 0)).width / 40 * q.1,
    (pictureBox r 0 0 (if b then 2 else 0)).bottom / 40 +
      (pictureBox r 0 0 (if b then 2 else 0)).height / 40 * q.2)

/-- The part `-w ≤ side b * ζ` of the open half disc, in the coordinates of the column. -/
def capWindow (w : ℝ) (b : Bool) : Set (ℝ × ℝ) :=
  {p | (capPlanePoint b p).1 ^ 2 + (capPlanePoint b p).2 ^ 2 < 1 ∧
    -w ≤ side b * (capPlanePoint b p).2}

omit [RightRigidCategory C] in
/-- Pushing respects unions. -/
theorem pushRead_sup {X Y : WorldSheet k A} (g : Y.carrier × ℝ → X.carrier × ℝ)
    (F F' : Set (Σ x : Y.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → Y.carrier × ℝ) × Arrow C)) :
    pushRead g (F ⊔ F') = pushRead g F ⊔ pushRead g F' :=
  Prod.ext (image_union _ _ _) (image_union _ _ _)

omit [RightRigidCategory C] in
/-- A figure shown over each of two parts is shown over both. -/
theorem eq_sup_of_shownOver {S : Bool → Set X.carrier}
    {F : Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → X.carrier × ℝ) × Arrow C)}
    {Φ : Bool → ℝ × ℝ → X.carrier} {D : Bool → Set ((ℝ × ℝ) × (ℝ × ℝ) × C)}
    {B : Bool → Set ((unitSquare → ℝ × ℝ) × Arrow C)}
    (h : ∀ b, IsShownOver (S b) F (Φ b) (D b) (B b)) :
    F = figureOver (⋃ b, S b)ᶜ F ⊔
      (⋃ b, planarRibbons (Φ b) (D b), ⋃ b, planarCoupons (Φ b) (B b)) := by
  simp only [← (h _).lines, ← (h _).coupons]
  refine Prod.ext (Set.ext fun z => ⟨fun hz => ?_, ?_⟩) (Set.ext fun x => ⟨fun hx => ?_, ?_⟩)
  · refine (em (z.1.1 ∈ ⋃ b, S b)).symm.imp (fun h' => ⟨hz, h'⟩) fun h' => ?_
    obtain ⟨b, hb⟩ := mem_iUnion.1 h'
    exact mem_iUnion.2 ⟨b, hz, hb⟩
  · rintro (h' | h')
    exacts [h'.1, (mem_iUnion.1 h').choose_spec.1]
  · by_cases h' : ∃ b, ∀ q, (x.1 q).1 ∈ S b
    · obtain ⟨b, hb⟩ := h'
      exact Or.inr (mem_iUnion.2 ⟨b, hx, hb⟩)
    · refine Or.inl ⟨hx, fun q hq => ?_⟩
      obtain ⟨b, hb⟩ := mem_iUnion.1 hq
      exact ((h b).split x hx).elim (fun h'' => h' ⟨b, h''⟩) fun h'' => h'' q hb
  · rintro (h' | h')
    exacts [h'.1, (mem_iUnion.1 h').choose_spec.1]

section Band

variable {S : Set X.carrier} {Γ : ColumnChart X} {M N : C} {a δ : ℝ}
  {F : Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
    Set ((unitSquare → X.carrier × ℝ) × Arrow C)}

omit [RightRigidCategory C] in
/-- A figure shown over a part splits there. -/
theorem IsShownOver.eq_sup {Φ : ℝ × ℝ → X.carrier} {D : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)}
    {B : Set ((unitSquare → ℝ × ℝ) × Arrow C)} (h : IsShownOver S F Φ D B) :
    F = figureOver Sᶜ F ⊔ (planarRibbons Φ D, planarCoupons Φ B) := by
  rw [← h.lines, ← h.coupons]
  refine Prod.ext (Set.ext fun z => ⟨fun hz => ?_, ?_⟩) (Set.ext fun x => ⟨fun hx => ?_, ?_⟩)
  · exact (em (z.1.1 ∈ S)).symm.imp (fun h' => ⟨hz, h'⟩) fun h' => ⟨hz, h'⟩
  · rintro (h' | h') <;> exact h'.1
  · exact (h.split x hx).symm.imp (fun h' => ⟨hx, h'⟩) fun h' => ⟨hx, h'⟩
  · rintro (h' | h') <;> exact h'.1

omit [RightRigidCategory C] in
/-- The image of a point of the plane of the centres is in the slice. -/
theorem columnMap_half (p : ℝ × ℝ) : columnMap Γ δ (1 / 2, p) = (Γ p, (0 : ℝ)) :=
  Prod.ext rfl (by norm_num [columnMap])

omit [RightRigidCategory C] in
/-- A column over a band is inside it. -/
theorem fst_mem_of_mem_image_column (hS : ∀ p ∈ columnRect, Γ p ∈ S) {y : X.carrier × ℝ}
    (hy : y ∈ columnMap Γ δ '' column) : y.1 ∈ S := by
  obtain ⟨p, hp, rfl⟩ := hy
  exact hS _ ⟨hp.1.2, hp.2⟩

omit [RightRigidCategory C] in
/-- The part off the column misses it. -/
theorem bandRest_notMem (hS : ∀ p ∈ columnRect, Γ p ∈ S)
    (hdom : ∀ e ∈ bandLines M N a, e.1 ∈ Γ.dom) :
    (∀ z ∈ (bandRest S Γ M N a F).1, z.1 ∉ columnMap Γ δ '' columnSlab) ∧
      ∀ x ∈ (bandRest S Γ M N a F).2, ∀ q, x.1 q ∉ columnMap Γ δ '' column := by
  refine ⟨?_, ?_⟩
  · rintro z (⟨-, hz⟩ | ⟨e, ⟨he, hv⟩, β, -, c, rfl⟩) hmem
    · exact hz (fst_mem_of_mem_image_column hS
        (image_mono DGGPR.Spanning.columnSlab_subset_column hmem))
    · obtain ⟨p, hp, hpe⟩ := hmem
      have h2 : p.2 = e.1 := Γ.injOn (Γ.rect_subset ⟨hp.1.2, Ioo_subset_Icc_self hp.2⟩)
        (hdom e he) (congrArg Prod.fst hpe)
      exact hv (h2 ▸ hp.2)
  · rintro x (⟨-, hx⟩ | hx) q hq
    · exact hx q (fst_mem_of_mem_image_column hS hq)
    · exact hx

/-- The coupons of the column of a planar drawing are the planar coupons of its rectangles. -/
theorem image_columnMap_coupons {G : Diagram (stripEnds M N) (stripEnds M N)}
    {sq : Fin G.graph.coupons → ℝ × ℝ → ℝ × ℝ}
    (hsq : ∀ c, ∀ q ∈ unitSquare, G.plaque c q = (1 / 2, sq c q)) :
    (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (columnMap Γ δ)
        (drawingColumn (stripEnds M N) (stripEnds M N) G.figure)).2 =
      planarCoupons Γ (range fun c =>
        ((fun q : unitSquare => sq c q), Arrow.mk (G.colouring.coupon c))) := by
  have e : ∀ c, columnMap Γ δ ∘ unitSquare.domRestrict (G.plaque c) =
      fun q : unitSquare => (Γ (sq c q), (0 : ℝ)) := fun c => funext fun q => by
    simp only [comp_apply, Set.domRestrict_apply, hsq c q q.2, columnMap_half]
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨c, rfl⟩, hc, hx⟩
    exact ⟨_, ⟨c, rfl⟩, hc, e c ▸ hx⟩
  · rintro ⟨_, ⟨c, rfl⟩, hc, hx⟩
    exact ⟨_, ⟨c, rfl⟩, hc, (e c).symm ▸ hx⟩

/-- **The splitting.**  A figure shown in a band by a planar drawing between the ends of a strip
and the lines of the two modules is its part off the column and the column of the drawing. -/
theorem IsShownOver.eq_bandRest_sup {G : Diagram (stripEnds M N) (stripEnds M N)}
    {sq : Fin G.graph.coupons → ℝ × ℝ → ℝ × ℝ} {D : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)}
    (hsq : ∀ c, ∀ q ∈ unitSquare, G.plaque c q = (1 / 2, sq c q))
    (hG : G.strandFigure = spaceRibbons D) (hDs : ∀ e ∈ D, e.1 ∈ unitSquare)
    (hδ : 0 < δ) (ha : 3 / 2 ≤ a)
    (h : IsShownOver S F Γ (D ∪ bandLines M N a)
      (range fun c => ((fun q : unitSquare => sq c q), Arrow.mk (G.colouring.coupon c)))) :
    F = bandRest S Γ M N a F ⊔ Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (columnMap Γ δ)
      (drawingColumn (stripEnds M N) (stripEnds M N) G.figure) := by
  set F' := Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (columnMap Γ δ)
    (drawingColumn (stripEnds M N) (stripEnds M N) G.figure)
  have hc := image_columnMap_coupons (Γ := Γ) (δ := δ) hsq
  have hsplit : D ∪ bandLines M N a = {e ∈ bandLines M N a | e.1.2 ∉ Ioo (-1 : ℝ) 2} ∪
      {e ∈ D ∪ {e ∈ moduleLines M N | e.1.2 ∈ Icc (-1 : ℝ) 0 ∪ Icc 1 2} |
        (1 / 2, e.1) ∈ columnSlab} := by
    have hslab : ∀ e : (ℝ × ℝ) × (ℝ × ℝ) × C, e.1.1 ∈ Icc (0 : ℝ) 1 → e.1.2 ∈ Ioo (-1 : ℝ) 2 →
        ((1 / 2 : ℝ), e.1) ∈ columnSlab := fun e h1 h2 =>
      ⟨⟨⟨by norm_num, by norm_num⟩, h1⟩, h2⟩
    have hu : ∀ e ∈ moduleLines M N, e.1.1 ∈ Icc (0 : ℝ) 1 := fun e he => by
      rcases he.2 with ⟨hu, -⟩ | ⟨hu, -⟩ <;> rw [hu] <;> norm_num
    refine Set.ext fun e => ⟨?_, ?_⟩
    · rintro (he | he)
      · exact Or.inr ⟨Or.inl he, hslab e (hDs e he).1
          ⟨by linarith [(hDs e he).2.1], by linarith [(hDs e he).2.2]⟩⟩
      · by_cases hv : e.1.2 ∈ Ioo (-1 : ℝ) 2
        · exact Or.inr ⟨Or.inr ⟨he.1, he.2.2.imp (fun h0 => ⟨hv.1.le, h0⟩)
            fun h1 => ⟨h1, hv.2.le⟩⟩, hslab e (hu e he.1) hv⟩
        · exact Or.inl ⟨he, hv⟩
    · rintro (⟨he, -⟩ | ⟨he | ⟨he, hv⟩, hs⟩)
      · exact Or.inr he
      · exact Or.inl he
      · refine Or.inr ⟨he, ?_, hv.imp And.right And.left⟩
        have hv' : e.1.2 ∈ Ioo (-1 : ℝ) 2 := hs.2
        rw [abs_le]
        constructor <;> linarith [hv'.1, hv'.2]
  have hl : F'.1 = planarRibbons Γ
      {e ∈ D ∪ {e ∈ moduleLines M N | e.1.2 ∈ Icc (-1 : ℝ) 0 ∪ Icc 1 2} |
        (1 / 2, e.1) ∈ columnSlab} := by
    rw [← image_columnMap_spaceRibbons Γ hδ (fun e he => Γ.rect_subset
      ⟨he.2.1.2, Ioo_subset_Icc_self he.2.2⟩) (∅ : Set _)]
    show _ '' _ = _ '' _
    refine congrArg _ ((drawingColumn_of_strandFigure hG).trans (Set.ext fun z => ?_))
    constructor
    · rintro ⟨⟨e, he, β, hβ, c, rfl⟩, hz⟩
      exact ⟨e, ⟨he, hz⟩, β, hβ, c, rfl⟩
    · rintro ⟨e, ⟨he, hz⟩, β, hβ, c, rfl⟩
      exact ⟨⟨e, he, β, hβ, c, rfl⟩, hz⟩
  conv_lhs => rw [h.eq_sup, hsplit, planarRibbons_union, ← hl, ← hc]
  refine Prod.ext ?_ ?_
  · exact (union_assoc _ _ _).symm
  · show _ ∪ F'.2 = (_ ∪ ∅) ∪ F'.2
    rw [union_empty]

end Band

namespace IntervalCut.IsSquashData

variable {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'} {Y : IntervalCut X f r M N U U' ψ ψ'} {D : Double X}
  {D' : Double Y.sheet} {c : ℝ} {S : ℝ → ℝ} {κ : Carrier → ℝ} {κ' : Bool → Carrier → ℝ}
  {m : X.carrier → ℝ} (hd : Y.IsSquashData D.height D'.height c S κ κ' m)

include hd

omit [RightRigidCategory C] in
/-- **The squash brings back the part off the band.** -/
theorem pushRead_rest (he : ∀ x ∉ f '' chord, D'.height (Y.rest x) = D.height x) {B : Set X.carrier}
    (hB : f '' closedBand c ⊆ B)
    {F : Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → X.carrier × ℝ) × Arrow C)}
    (hF₁ : ∀ z ∈ F.1, z.1.2 ^ 2 < D.height z.1.1) (hF₂ : ∀ x ∈ F.2, ∀ q, (x.1 q).2 = 0) :
    pushRead (Y.squashRegion S κ κ' m)
        (pushRead (fun p : X.carrier × ℝ => (Y.rest p.1, p.2)) (figureOver Bᶜ F)) =
      figureOver Bᶜ F := by
  set g := Y.squashRegion S κ κ' m
  set R : X.carrier × ℝ → Y.sheet.carrier × ℝ := fun p => (Y.rest p.1, p.2)
  have hband : ∀ x ∉ f '' closedBand c, x ∉ f '' chord ∧
      ∀ p ∈ discStrip r, |p.2| < c → f p ≠ x := fun x hx => hd.notMem_band hx
  have hval : ∀ p : X.carrier × ℝ, p.1 ∉ f '' closedBand c → p.2 ^ 2 ≤ D.height p.1 → g (R p) = p :=
    fun p hp ht => hd.squashRegion_rest_eq (hband _ hp).1 (hband _ hp).2
      (he _ (hband _ hp).1) ht
  have hdiff : ∀ p : X.carrier × ℝ, p.1 ∉ f '' closedBand c → p.2 ^ 2 < D.height p.1 →
      ∀ v : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p,
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (R p)
          (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) R p v) = v := by
    intro p hp ht v
    have hch := (hband _ hp).1
    have hR : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) R p :=
      (((Y.rest_smooth _ hch).1.comp p contMDiffAt_fst).prodMk contMDiffAt_snd).mdifferentiableAt
        (by simp)
    have hg : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (R p) := by
      refine (hd.isLocalDiffeomorphAt_squashRegion ?_).contMDiffAt.mdifferentiableAt (by simp)
      show p.2 ^ 2 < D'.height (Y.rest p.1)
      rwa [he _ hch]
    have hnhd : ∀ᶠ y in 𝓝 p, g (R y) = y := by
      have hcl := (hd.collar.isClosed_band hd.lt_width).isOpen_compl
      have h1 : ∀ᶠ y in 𝓝 p, y.1 ∉ f '' closedBand c :=
        (hcl.preimage continuous_fst).mem_nhds hp
      have h2 : ∀ᶠ y in 𝓝 p, y.2 ^ 2 < D.height y.1 :=
        (isOpen_lt (continuous_snd.pow 2)
          (hd.defining.contMDiff.continuous.comp continuous_fst)).mem_nhds ht
      filter_upwards [h1, h2] with y h1 h2 using hval y h1 h2.le
    rw [← mfderiv_comp_apply p hg hR,
      EventuallyEq.mfderiv_eq (show g ∘ R =ᶠ[𝓝 p] id from hnhd), mfderiv_id]
    rfl
  have hoff : ∀ x : X.carrier, x ∈ Bᶜ → x ∉ f '' closedBand c := fun x hx hc => hx (hB hc)
  refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ?_⟩) (Set.ext fun x => ⟨?_, fun hx => ?_⟩)
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    convert hz using 1
    exact Network.figurePoint_ext (hval _ (hoff _ hz.2) (hF₁ z hz.1).le)
      (hdiff _ (hoff _ hz.2) (hF₁ z hz.1) _) (hdiff _ (hoff _ hz.2) (hF₁ z hz.1) _)
  · refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
    exact Network.figurePoint_ext (hval _ (hoff _ hz.2) (hF₁ z hz.1).le)
      (hdiff _ (hoff _ hz.2) (hF₁ z hz.1) _) (hdiff _ (hoff _ hz.2) (hF₁ z hz.1) _)
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    convert hx using 1
    refine Prod.ext (funext fun q => ?_) rfl
    refine hval _ (hoff _ (hx.2 q)) ?_
    rw [hF₂ x hx.1 q, zero_pow two_ne_zero]
    exact hd.defining.nonneg _
  · refine ⟨_, ⟨x, hx, rfl⟩, Prod.ext (funext fun q => ?_) rfl⟩
    refine hval _ (hoff _ (hx.2 q)) ?_
    rw [hF₂ x hx.1 q, zero_pow two_ne_zero]
    exact hd.defining.nonneg _

end IntervalCut.IsSquashData

end DefectTQFT.FRS

end
