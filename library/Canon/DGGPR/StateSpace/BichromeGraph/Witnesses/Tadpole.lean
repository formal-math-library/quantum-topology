import Canon.DGGPR.StateSpace.BichromeGraph.Witnesses.OneArc

/-!
# A red cycle through a bichrome coupon beside a strand

A closed ribbon graph: an arc ends with both ends at the bottom of a coupon, an edge goes from its
top to a coupon on a strand, and the strand is closed. With a red arc and a bichrome coupon it is a
bichrome graph with one red cycle, whose value is computed.

## Main definitions

* `DGGPR.tadpole`: the graph, opened at the arc and at the strand.
* `DGGPR.closedTadpole`: the closed graph.
* `DGGPR.redTadpole`: the closed bichrome graph.

## Main results

* `DGGPR.couponRows_closedTadpole`, `DGGPR.strandColours_closedTadpole`: its coupons and colours.
* `Supplements.hangs_tadpole`: the arc is connected.
* `Supplements.recolour_tadpole`: the graph with other colours.
* `DGGPR.isGraphValueAt_redTadpole`: the value of the bichrome graph.
-/

open CategoryTheory Supplements MonoidalCategory RibbonDiagramB RibbonGraphB Set

universe w v' u' v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A coupon `f` with two ends of the colour `R` below and an edge of the colour `F` above, which
ends at a coupon `g` on a strand of the colour `V`. -/
def tadpole {R F V : C} (f : (Rᘁ : C) ⊗ R ⟶ F) (g : F ⊗ V ⟶ V) :
    RibbonDiagramB C (Lyubashenko.bottomRow 1 (fun _ => R) V) (.of (V, true)) :=
  ((RibbonDiagramB.coupon (.tensor (.of (R, false)) (.of (R, true))) (.of (F, true)) f).tensor
    (.id (.of (V, true)))).comp
      (.coupon (.tensor (.of (F, true)) (.of (V, true))) (.of (V, true)) g)

/-- The same, with an arc of the colour `R` between the two ends and the strand closed. -/
def closedTadpole {R F V : C} (f : (Rᘁ : C) ⊗ R ⟶ F) (g : F ⊗ V ⟶ V) :
    RibbonDiagramB C .unit .unit :=
  platTrace (tadpole f g)

/-- The colour of a coupon with two ends below and one above. -/
theorem arrow_rowIso_pair (a b c : C × Bool) (f : signedObj a ⊗ signedObj b ⟶ signedObj c) :
    Arrow.mk ((rowIso (.tensor (.of a) (.of b))).hom ≫ f ≫ (rowIso (.of c)).inv) = Arrow.mk f := by
  refine congrArg Arrow.mk (?_ : (𝟙 _ ≫ (𝟙 (signedObj a) ⊗ₘ 𝟙 (signedObj b))) ≫ f ≫
    𝟙 (signedObj c) = f)
  simp

section

variable {R F V : C} (f : (Rᘁ : C) ⊗ R ⟶ F) (g : F ⊗ V ⟶ V)

/-- Its coupons. -/
theorem couponRows_closedTadpole :
    couponRows (closedTadpole f g) = {([(R, false), (R, true)], [(F, true)], Arrow.mk f),
      ([(F, true), (V, true)], [(V, true)], Arrow.mk g)} := by
  simp only [closedTadpole, platTrace, RibbonDiagramB.closure, nestedCup, nestedCap, tadpole,
    Lyubashenko.bottomArcs, couponRows, union_empty, empty_union, singleton_union]
  exact congrArg₂ (fun f g => {([(R, false), (R, true)], [(F, true)], f),
    ([(F, true), (V, true)], [(V, true)], g)}) (arrow_rowIso_pair (R, false) (R, true) (F, true) f)
      (arrow_rowIso_pair (F, true) (V, true) (V, true) g)

/-- Its colours. -/
theorem strandColours_closedTadpole : strandColours (closedTadpole f g) ⊆ {R, F, V} := by
  simp only [closedTadpole, platTrace, RibbonDiagramB.closure, nestedCup, nestedCap, tadpole,
    dualRow, Lyubashenko.bottomArcs, strandColours, endColours_tensor, endColours_of]
  intro W
  simp only [mem_union, mem_singleton_iff, mem_insert_iff]
  tauto

end

/-- Every point of a leg below a coupon is joined to its end below. -/
theorem hangs_coupon {X Y : FreeMonoidalCategory (C × Bool)} {f : obj X ⟶ obj Y} {V : C}
    (hY : V ∉ endColours Y) : Hangs V ∅ false (RibbonDiagramB.coupon X Y f) := by
  intro p hp
  rcases mem_shade_coupon.1 hp with ⟨⟨m, a⟩, hz, hV, s, hs, rfl⟩ | ⟨z, hz, hV, -⟩ | ⟨h, -⟩
  · have h0 : leg false (m.app (1 / 2, 1 / 2)).2 0 =
        ((m.app (1 / 2, 1 / 2)).1, (m.app (1 / 2, 1 / 2)).2, level false) := by
      rw [leg_apply, legStep_of_free false (by simp),
        (app_lin_of_mem_places X (List.of_mem_zip hz).1).1]
      simp [level]
    refine ⟨_, (hV ▸ mem_face_of_mem_zip hz (level false) :), ?_⟩
    rw [← h0]
    have h1 : leg false (m.app (1 / 2, 1 / 2)).2 '' Icc 0 1 ⊆
        shade V ∅ (RibbonDiagramB.coupon X Y f).figure := image_subset_iff.2 fun s hs =>
      mem_shade_coupon.2 (.inl ⟨(m, a), hz, hV, s, hs, rfl⟩)
    exact ((((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩).image
      (contDiff_leg false _).continuous).joinedIn _ ⟨s, hs, rfl⟩ _ ⟨0, by simp, rfl⟩).mono h1
  · exact (hY ⟨z.2, (List.of_mem_zip (a := z.1) (b := z.2) hz).2, hV⟩).elim
  · exact h.elim

/-- All points of the colour of the arc are joined to the bottom, if no other edge has it. -/
theorem _root_.Supplements.hangs_tadpole {R F V : C} (hF : F ≠ R) (hV : V ≠ R)
    (f : (Rᘁ : C) ⊗ R ⟶ F) (g : F ⊗ V ⟶ V) : Hangs R ∅ false (tadpole f g) :=
  have hf : R ∉ endColours (.of (F, true)) := notMem_of hF
  have hv : R ∉ endColours (.of (V, true)) := notMem_of hV
  ((hangs_coupon hf).tensor (hangs_id _ _)).comp (hangs_of_eq_empty
    (shade_coupon_eq_empty (notMem_tensor hf hv) hv (notMem_empty _)))

/-- The graph with other colours. -/
theorem _root_.Supplements.recolour_tadpole {C' : Type u'} [Category.{v'} C']
    [MonoidalCategory C'] [RightRigidCategory C'] (φ : C' → C) (ψ : Arrow C' → Arrow C) {R F V : C'}
    {f : (Rᘁ : C') ⊗ R ⟶ F} {g : F ⊗ V ⟶ V} {f' : ((φ R)ᘁ : C) ⊗ φ R ⟶ φ F}
    {g' : φ F ⊗ φ V ⟶ φ V} (hf : Arrow.mk f' = ψ (Arrow.mk f)) (hg : Arrow.mk g' = ψ (Arrow.mk g)) :
    (tadpole f' g').figure = recolour φ ψ (tadpole f g).figure :=
  have h1 := recolour_coupon φ ψ (X := .tensor (.of (R, false)) (.of (R, true)))
    (Y := .of (F, true)) (f := f') (f' := f)
    ((arrow_rowIso_pair (φ R, false) (φ R, true) (φ F, true) f').trans
      (hf.trans (congrArg ψ (arrow_rowIso_pair (R, false) (R, true) (F, true) f).symm)))
  have h2 := recolour_coupon φ ψ (X := .tensor (.of (F, true)) (.of (V, true)))
    (Y := .of (V, true)) (f := g') (f' := g)
    ((arrow_rowIso_pair (φ F, true) (φ V, true) (φ V, true) g').trans
      (hg.trans (congrArg ψ (arrow_rowIso_pair (F, true) (V, true) (V, true) g).symm)))
  recolour_comp (recolour_tensor h1 (recolour_id φ ψ (.of (V, true)))) h2

section Red

open BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {V : C}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}

variable (i) in
/-- A red cycle through a bichrome coupon, joined by a blue edge to a coupon `g` on a strand. -/
def redTadpole (g : F ⊗ V ⟶ V) : RibbonDiagramB (BichromeColour C) .unit .unit :=
  closedTadpole (R := red C) (F := blue F) (V := blue V)
    (Discrete.natTrans fun X => TensorCat.toRightCoendLeg i X.as) (Discrete.natTrans fun _ => g)

/-- It is a bichrome graph. -/
theorem isBichrome_redTadpole {g : F ⊗ V ⟶ V} (hG : G.figure = (redTadpole i g).figure) :
    IsBichrome i G where
  ribbon r := by
    have h : G.colouring.ribbon r ∈ strandColours (redTadpole i g) :=
      colours_figure_subset_strandColours _
        (hG ▸ ⟨_, ⟨r, 0, by simp, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩)
    rcases strandColours_closedTadpole _ _ h with h | h | h
    exacts [.inl h, .inr ⟨F, h⟩, .inr ⟨V, h⟩]
  boundary b hb := by
    obtain ⟨top, a, ha, -⟩ := G.free_end b hb
    cases top <;> exact ha.elim
  coupon c := by
    have h : G.couponRow c ∈ couponRows (redTadpole i g) :=
      couponRow_mem_couponRows (X := .unit) (Y := .unit) _ hG c
    rw [redTadpole, couponRows_closedTadpole] at h
    rcases h with h | h
    · exact .inr (.inl ⟨congrArg Prod.fst h, congrArg (fun w => w.2.1) h,
        congrArg (fun w => w.2.2) h⟩)
    · refine .inl ⟨fun top b hb => ?_, Arrow.mk g, fun X =>
        congrArg (fun w => Arrow.mk (w.2.2.hom.app X)) h⟩
      have hb' : (G.colouring.ribbon b.1, G.graph.upward b !top) ∈ G.legRow c top :=
        List.mem_map_of_mem hb
      cases top
      · rw [show G.legRow c false = _ from congrArg Prod.fst h] at hb'
        rcases List.mem_pair.1 hb' with h | h
        exacts [⟨F, congrArg Prod.fst h⟩, ⟨V, congrArg Prod.fst h⟩]
      · rw [show G.legRow c true = _ from congrArg (fun w => w.2.1) h] at hb'
        exact ⟨V, congrArg Prod.fst (List.mem_singleton.1 hb')⟩

/-- It has one red cycle. -/
theorem areCycles_redTadpole [Nontrivial C] {g : F ⊗ V ⟶ V}
    (hG : G.figure = (redTadpole i g).figure) :
    AreCycles G.figure fun _ : Fin 1 => redPart G.figure := by
  refine areCycles_redPart (isPathConnected_redPart ?_).isConnected
  rw [hG]
  exact isPathConnected_platTrace (red_ne_blue V).symm
    (hangs_tadpole (red_ne_blue F).symm (red_ne_blue V).symm _ _)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]

/-- **A value through a bichrome coupon**: a red cycle through a bichrome coupon, joined by a blue
edge to a coupon `g` on a strand of the projective colour `V`, has the value `t_V (g ∘ (Λ ⊗ V))`. -/
theorem isGraphValueAt_redTadpole [Nontrivial C] {θ : 𝟭 C ≅ 𝟭 C}
    {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : Lyubashenko.IsNonzeroIntegral hF Λ) (hV : isProjective C V) (g : F ⊗ V ⟶ V)
    (hG : G.figure = (redTadpole i g).figure) :
    IsGraphValueAt k θ hF Λ t G V (t ⟨V, hV⟩ ((λ_ V).inv ≫ Λ ▷ V ≫ g)) :=
  have hB := isBichrome_redTadpole hG
  isGraphValueAt_of_hangs k ht hΛ hV (hangs_tadpole (red_ne_blue F).symm (red_ne_blue V).symm _ _)
    (T' := fun Y => tadpole (TensorCat.toRightCoendLeg i Y) g) (fun Y => recolour_tadpole
      (fun c : BichromeColour C => c.obj ⟨Y⟩) (fun f => Arrow.mk (f.hom.app ⟨Y⟩)) (R := red C)
        (F := blue F) (V := blue V) rfl rfl) hG hB hB (.refl _) fun _ =>
          congrArg (· ≫ g) (MonoidalCategory.tensorHom_id _ _).symm

/-- **Example**: there is a bichrome graph with one red cycle, through a bichrome coupon, that has
this value. -/
theorem exists_isGraphValueAt [Nontrivial C] {θ : 𝟭 C ≅ 𝟭 C}
    {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : Lyubashenko.IsNonzeroIntegral hF Λ) (hV : isProjective C V) (g : F ⊗ V ⟶ V) :
    ∃ G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty,
      G.figure = (redTadpole i g).figure ∧ AreCycles G.figure (fun _ : Fin 1 => redPart G.figure) ∧
        IsGraphValueAt k θ hF Λ t G V (t ⟨V, hV⟩ ((λ_ V).inv ≫ Λ ▷ V ≫ g)) := by
  obtain ⟨G, hG⟩ : ∃ G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty,
    G.figure = (redTadpole i g).figure := (redTadpole i g).isDrawn
  exact ⟨G, hG, areCycles_redTadpole hG, isGraphValueAt_redTadpole k ht hΛ hV g hG⟩

end Red

end DGGPR

end
