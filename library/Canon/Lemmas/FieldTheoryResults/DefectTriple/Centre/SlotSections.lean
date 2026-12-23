/-
Sections on the slots of an action are objects over the module colour.
-/
import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ComparisonChains
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SectionPieces

/-!
# Sections on the slots of an action

The pair with its legs and the edge from the pushforward to the end of the action generate the
slots of an action by an inner anodyne extension.  So the sections on the slots that are `b` on
the module colour are, up to a trivial fibration, the objects over `b` along the pushforward of
pairs (Lurie, *Higher algebra*, 5.3.1).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.slotSections`: the sections on the slots of an action.
* `FieldTheoryResults.DefectTriple.exists_trivialFibration_slotSections`: they are the objects over `b`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

namespace ActionSlot

/-- A slot as a place of an action. -/
def toNode : ActionSlot.{u} →o ActionNode.{u} where
  toFun := WithBot.some
  monotone' _ _ h := WithBot.coe_le_coe.2 h

/-- The index of a slot, on nerves. -/
abbrev index : nerve ActionSlot.{u} ⟶ NFin.{u} :=
  nerveMap toNode.monotone.functor ≫ ActionNode.indexNerve

/-- The chains of slots of the module colour. -/
abbrev moduleChains : (nerve ActionSlot.{u}).Subcomplex :=
  InfinityCat.fullSubcomplex _ {x | (toNode (nerveEquiv x)).IsModule}

/-- The index is constant on the edge from the pushforward to the end of the action. -/
theorem actEdge_index : actEdge.{u} ≫ index = SSet.const (NFin.pt 1) := by
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, actEdge, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl (funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- A chain of slots of the module colour is constant. -/
theorem eq_of_mem_moduleChains {d : SimplexCategoryᵒᵖ} {x : (nerve ActionSlot.{u}).obj d}
    (hx : x ∈ moduleChains.obj d) (i : Fin (d.unop.len + 1)) :
    x.obj i = x.obj 0 ∧ (x.obj 0 = projected ∨ x.obj 0 = acted) := by
  have hm : ∀ j, (toNode (x.obj j)).IsModule := fun j => hx (SimplexCategory.const ⦋0⦌ d.unop j)
  have key : ∀ a b : ActionSlot.{u}, a ≤ b → (a ≠ pair ∧ a ≠ pushed) → (b ≠ pair ∧ b ≠ pushed) →
      b = a ∧ (a = projected ∨ a = acted) := by
    decide
  have hs : ∀ j, x.obj j ≠ pair ∧ x.obj j ≠ pushed := fun j =>
    ⟨fun e => (hm j).1 (congrArg WithBot.some e), fun e => (hm j).2 (congrArg WithBot.some e)⟩
  exact key _ _ (leOfHom (x.map (homOfLE (Fin.zero_le i)))) (hs 0) (hs i)

end ActionSlot

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {Alg : Set (V _⦋0⦌)} {b : V _⦋0⦌}

/-- A section on the slots is one of actions when its pair is. -/
def IsSlotSection (q : V ⟶ NFin.{u}) (Alg : Set (V _⦋0⦌)) (f : nerve ActionSlot.{u} ⟶ V) :
    Prop :=
  IsActionPair q Alg (ActionSlot.legs ≫ f)

variable (q Alg b) in
/-- The sections on the slots of an action that are `b` on the module colour. -/
abbrev slotSections : ((ihom (nerve ActionSlot.{u})).obj V).Subcomplex :=
  relativeSections q ActionSlot.index (IsSlotSection q Alg) ActionSlot.moduleChains.ι
    (SSet.const b)

/-- The universal family of sections on the slots is `b` on the module colour. -/
theorem slotSections_app_of_mem {d : SimplexCategoryᵒᵖ} {x : (nerve ActionSlot.{u}).obj d}
    (hx : x ∈ ActionSlot.moduleChains.obj d) (y : (slotSections q Alg b : SSet.{u}).obj d) :
    (uncurry (slotSections q Alg b).ι).app d (x, y) = (SSet.const b : _ ⟶ V).app d y :=
  congrArg (fun φ => φ.app d
      ((⟨x, hx⟩ : (ActionSlot.moduleChains.{u} : SSet.{u}).obj d), y))
    (whiskerRight_uncurry_relativeSections (q := q) (v := ActionSlot.index)
      (P := IsSlotSection q Alg) (m := ActionSlot.moduleChains.{u}.ι) (B := SSet.const b))

/-- The universal value of a family of sections, restricted along a map of parameters. -/
theorem uncurry_lift_curry {W T T' : SSet.{u}} {Z : ((ihom W).obj V).Subcomplex} (f : W ⊗ T ⟶ V)
    (h : Subcomplex.range (curry f) ≤ Z) (i : T' ⟶ T) :
    uncurry ((i ≫ Subcomplex.lift (curry f) h) ≫ Z.ι) = W ◁ i ≫ f := by
  rw [Category.assoc, Subcomplex.lift_ι, uncurry_natural_left, uncurry_curry]

/-- **Sections on the slots are objects over `b`.** -/
theorem exists_trivialFibration_slotSections [InnerFibration q] (hb : q.app _ b = NFin.pt 1) :
    ∃ ρ : (slotSections q Alg b : SSet.{u}) ⟶
        overObjects (actionPairs.tensor q Alg b) ⟨b, (vertex_mem_fibre_iff q _ b).2 hb⟩,
      SSet.trivialFibrations ρ := by
  let Y := slotSections q Alg b
  let X := actionPairs q Alg b
  let D := InfinityCat.fibre q (NFin.pt.{u} 1)
  let UY := uncurry Y.ι
  let hYb {d : SimplexCategoryᵒᵖ} (x : (nerve ActionSlot.{u}).obj d) (y : (Y : SSet.{u}).obj d)
      (hx : x ∈ ActionSlot.moduleChains.obj d) := slotSections_app_of_mem hx y
  let base : (Y : SSet.{u}) ⟶ (X : SSet.{u}) := Subcomplex.lift
    (curry (ActionSlot.legs ▷ _ ≫ UY)) (range_curry_le_relativeSections _
      (by rw [Category.assoc, uncurry_relativeSections_comp, whiskerRight_fst_assoc]; rfl)
      (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => hYb _ y fun φ =>
        ⟨nofun, nofun⟩)
      fun y => by
        refine (congrArg (IsActionPair q Alg) ?_).mp (relativeSections_vertex y).1
        ext d x; rfl)
  let R₀ : (Y : SSet.{u}) ⊗ Δ[1] ⟶ V := lift (snd _ _ ≫ ActionSlot.actEdge) (fst _ _) ≫ UY
  have hR₀ : R₀ ≫ q = SSet.const (NFin.pt 1) := by
    simp only [R₀, UY]
    rw [Category.assoc, uncurry_relativeSections_comp, lift_fst_assoc, Category.assoc,
      ActionSlot.actEdge_index, comp_const]
  let R : (Y : SSet.{u}) ⊗ Δ[1] ⟶ (D : SSet.{u}) := Subcomplex.lift R₀ (range_le_fibre _ _ _ hR₀)
  let ρ := overObjects.mk (F := actionPairs.tensor q Alg b)
    (d := ⟨b, (vertex_mem_fibre_iff q _ b).2 hb⟩) base R
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext (by
      refine congrArg (fun x => UY.app d (x, y))
        (CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _)
      exact (ActionSlot.actEdge_obj _ i).trans rfl))
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext (by
      refine (hYb _ y fun φ => ?_).trans rfl
      exact ⟨nofun, nofun⟩))
  have hρb : ρ ≫ overObjects.base _ _ = base := overObjects.mk_base _ _ _ _
  have hρR : overObjects.homotopy ρ = R := overObjects.homotopy_mk _ _ _ _
  refine ⟨ρ, fun {T₀ T} i hi => ⟨fun {σ τ} sq => ?_⟩⟩
  have : Mono i := hi
  let g : Δ[1] ⊗ T ⟶ V := lift (snd _ _) (fst _ _) ≫ overObjects.homotopy τ ≫ D.ι
  let f : nerve ActionLeg.{u} ⊗ T ⟶ V := uncurry ((τ ≫ overObjects.base _ _) ≫ X.ι)
  let f₀ : nerve ActionSlot.{u} ⊗ T₀ ⟶ V := uncurry (σ ≫ Y.ι)
  have hf₀q : f₀ ≫ q = fst _ T₀ ≫ ActionSlot.index := by
    simp only [f₀]
    rw [uncurry_natural_left, Category.assoc, uncurry_relativeSections_comp, whiskerLeft_fst_assoc]
  have hfq : f ≫ q = fst _ T ≫ ActionLeg.index := by
    simp only [f]
    rw [uncurry_natural_left, Category.assoc, uncurry_relativeSections_comp, whiskerLeft_fst_assoc]
  have hfb : (SSet.const (nerveEquiv.symm ActionLeg.projected) : Δ[0] ⟶ nerve ActionLeg.{u}) ▷ T ≫
      f = fst _ T ≫ SSet.const b := by
    simp only [f]
    rw [uncurry_natural_left, ← whisker_exchange_assoc, whiskerRight_uncurry_relativeSections,
      whiskerLeft_fst_assoc]
  have hσbase : ActionSlot.legs ▷ T₀ ≫ f₀ = nerve ActionLeg.{u} ◁ i ≫ f := by
    have e : σ ≫ base = i ≫ τ ≫ overObjects.base _ _ := by
      refine (congrArg (σ ≫ ·) hρb).symm.trans ?_
      exact (Category.assoc σ ρ _).symm.trans
        ((congrArg (· ≫ overObjects.base _ _) sq.w).trans (Category.assoc _ _ _))
    have := congrArg (fun φ => uncurry (φ ≫ X.ι)) e
    simp only [base] at this
    rw [uncurry_lift_curry, Category.assoc, uncurry_natural_left] at this
    simp only [f₀, UY] at this ⊢
    rw [uncurry_natural_left, ← whisker_exchange_assoc]
    exact this
  have hσact : ActionSlot.actEdge ▷ T₀ ≫ f₀ = Δ[1] ◁ i ≫ g := by
    have e : σ ▷ Δ[1] ≫ R = i ▷ Δ[1] ≫ overObjects.homotopy τ :=
      ((congrArg (σ ▷ Δ[1] ≫ ·) hρR).symm.trans
        (overObjects.homotopy_comp σ ρ).symm).trans
          ((congrArg overObjects.homotopy sq.w).trans (overObjects.homotopy_comp i τ))
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨t, y⟩ => ?_
    exact congrArg (fun φ => (φ.app d (y, t)).1) e
  obtain ⟨F, hFq, hFf, hFg, hFi⟩ := exists_extension_of_pieces (q := q) ActionSlot.legs
    ActionSlot.actEdge ActionSlot.innerAnodyneExtensions_legs_sup_act ActionSlot.index i f g f₀
    (fun d x t y h => by
      have hx : ∀ j, x.obj j = ActionLeg.pushed := fun j => Subtype.ext (by
        have hj := congrArg (fun z : (nerve ActionSlot.{u}).obj d => z.obj j) h
        refine hj.trans ?_
        refine (ActionSlot.actEdge_obj t j).trans ?_
        split_ifs with h'
        · rfl
        · exact absurd ((congrArg (fun z : (nerve ActionSlot.{u}).obj d => z.obj j) h).trans
            ((ActionSlot.actEdge_obj t j).trans (if_neg h'))) (x.obj j).2)
      have ht : ∀ j, stdSimplex.asOrderHom t j = 0 := fun j => by
        by_contra h'
        exact (x.obj j).2 ((congrArg (fun z : (nerve ActionSlot.{u}).obj d => z.obj j) h).trans
          ((ActionSlot.actEdge_obj t j).trans (if_neg h')))
      obtain rfl : t = endSimplex d 0 := SSet.stdSimplex.ext _ _ ht
      obtain rfl : x = (SSet.const (nerveEquiv.symm ActionLeg.pushed) :
          (T : SSet.{u}) ⟶ _).app d y :=
        CategoryTheory.Functor.ext hx fun _ _ _ => Subsingleton.elim _ _
      exact (congrArg (fun φ => (φ.app d y).1) (overObjects.ι₀_homotopy τ)).symm)
    hσbase hσact (by rw [hfq]; rfl) (by
      have e : D.ι ≫ q = SSet.const (NFin.pt 1) := fibre_ι_comp _ _
      simp only [g]
      rw [Category.assoc, Category.assoc, e, comp_const, comp_const, ActionSlot.actEdge_index,
        comp_const]) hf₀q
  have hFb : ActionSlot.moduleChains.ι ▷ T ≫ F = fst _ T ≫ SSet.const b := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩, y⟩ => ?_
    have hx' := ActionSlot.eq_of_mem_moduleChains hx
    rcases (hx' 0).2 with h | h
    · obtain rfl : x = ActionSlot.legs.app d ((SSet.const (nerveEquiv.symm ActionLeg.projected) :
          (T : SSet.{u}) ⟶ _).app d y) :=
        CategoryTheory.Functor.ext (fun j => (hx' j).1.trans h) fun _ _ _ => Subsingleton.elim _ _
      exact (congrArg (fun φ => φ.app d
          ((SSet.const (nerveEquiv.symm ActionLeg.projected) : (T : SSet.{u}) ⟶ _).app d y, y))
            hFf :).trans
        (congrArg (fun φ => φ.app d (stdSimplex.const 0 0 d, y)) hfb :)
    · obtain rfl : x = ActionSlot.actEdge.app d (endSimplex d 1) :=
        CategoryTheory.Functor.ext (fun j => ((hx' j).1.trans h).trans
          ((ActionSlot.actEdge_obj (endSimplex d 1) j).trans (if_neg (show (1 : Fin 2) ≠ 0 by
            decide))).symm) fun _ _ _ => Subsingleton.elim _ _
      exact (congrArg (fun φ => φ.app d (endSimplex d 1, y)) hFg :).trans
        (congrArg (fun φ => (φ.app d y).1) (overObjects.ι₁_homotopy τ) :)
  have hFP : ∀ t, IsSlotSection q Alg (lift (𝟙 _) (SSet.const t) ≫ F) := fun t => by
    refine (congrArg (IsActionPair q Alg) ?_).mp
      (relativeSections_vertex ((τ ≫ overObjects.base _ _).app _ t)).1
    refine Eq.trans ?_ (Eq.trans (congrArg (fun φ => lift (𝟙 _) (SSet.const t) ≫ φ) hFf.symm) ?_)
    · simp only [f]
      rw [uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]
    · ext d x; rfl
  let l : T ⟶ (Y : SSet.{u}) :=
    Subcomplex.lift (curry F) (range_curry_le_relativeSections F hFq hFb hFP)
  refine ⟨⟨l, (cancel_mono Y.ι).1 (uncurry_injective ((uncurry_lift_curry _ _ i).trans hFi)),
    overObjects.hom_ext ?_ ?_⟩⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) hρb).trans
      ((cancel_mono X.ι).1 (uncurry_injective ?_)))
    simp only [base]
    rw [uncurry_lift_curry]
    refine Eq.trans ?_ hFf
    simp only [UY]
    rw [whisker_exchange_assoc, ← uncurry_natural_left, Subcomplex.lift_ι, uncurry_curry]
  · refine (overObjects.homotopy_comp l ρ).trans
      ((congrArg (l ▷ Δ[1] ≫ ·) hρR).trans ?_)
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => Subtype.ext ?_
    have := congrArg (fun φ => φ.app d (t, y)) hFg
    refine Eq.trans ?_ this
    have hl : (nerve ActionSlot.{u}) ◁ l ≫ UY = F := by
      simp only [l, UY]
      rw [← uncurry_natural_left, Subcomplex.lift_ι, uncurry_curry]
    exact congrArg (fun φ => φ.app d (ActionSlot.actEdge.app d t, y)) hl

end FieldTheoryResults.DefectTriple

end
