import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.WellOrderContinuous
import Mathlib.Order.SuccPred.CompleteLinearOrder
import Mathlib.SetTheory.Cardinal.Order

/-!
# Coproducts out of pushouts and transfinite compositions

A class of morphisms that is stable under pushouts and transfinite compositions is stable
under coproducts: well-order the index type and replace the sources by the targets one at a
time.

## Main statements

* `CategoryTheory.MorphismProperty.isStableUnderCoproductsOfShape_of_transfiniteComposition`.
-/

universe w v u

namespace CategoryTheory.MorphismProperty

open Limits

variable {C : Type u} [Category.{v} C]

namespace CoproductTransfinite

variable {J : Type w} [LinearOrder J] {X Y : J → C} (f : ∀ j, X j ⟶ Y j)

/-- The stage of the component at `i`: it has been replaced strictly after `i`. -/
def step (i : J) (k : WithTop J) : Fin 2 :=
  if (i : WithTop J) < k then 1 else 0

lemma step_monotone (i : J) : Monotone (step i) := fun a b h => by
  unfold step
  split_ifs with ha hb
  · exact le_rfl
  · exact absurd (ha.trans_le h) hb
  · exact Fin.zero_le _
  · exact le_rfl

/-- The component at `i` as a functor of the stage. -/
def component (i : J) : WithTop J ⥤ C :=
  (step_monotone i).functor ⋙ ComposableArrows.mk₁ (f i)

lemma isIso_component_map (i : J) {a b : WithTop J} (g : a ⟶ b)
    (h : step i a = step i b) : IsIso ((component f i).map g) := by
  have : IsIso ((step_monotone i).functor.map g) :=
    ⟨⟨homOfLE h.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact Functor.map_isIso (ComposableArrows.mk₁ (f i)) ((step_monotone i).functor.map g)

lemma mk₁_map_arrow {A B : C} (φ : A ⟶ B) {a b : Fin 2} (g : a ⟶ b) (ha : a = 0) (hb : b = 1) :
    ∃ (e : (ComposableArrows.mk₁ φ).obj a ≅ A) (e' : (ComposableArrows.mk₁ φ).obj b ≅ B),
      (ComposableArrows.mk₁ φ).map g ≫ e'.hom = e.hom ≫ φ := by
  subst ha hb
  obtain rfl : g = homOfLE (Fin.zero_le _) := Subsingleton.elim _ _
  exact ⟨Iso.refl _, Iso.refl _, (Category.comp_id _).trans (Category.id_comp _).symm⟩

variable [HasCoproductsOfShape J C]

/-- The coproduct with the components before the stage replaced by their targets. -/
noncomputable abbrev stages : WithTop J ⥤ C where
  obj k := ∐ fun i => (component f i).obj k
  map g := Limits.Sigma.map fun i => (component f i).map g
  map_id k := by ext i; simp
  map_comp g g' := by ext i; simp

lemma ι_stages_map {a b : WithTop J} (g : a ⟶ b) (i : J) :
    Sigma.ι (fun i => (component f i).obj a) i ≫ (stages f).map g =
      (component f i).map g ≫ Sigma.ι (fun i => (component f i).obj b) i := by
  simp [stages]

/-- Passing the stage of one index is a pushout of its component. -/
lemma isPushout_stages {j : J} {b : WithTop J} (g : (j : WithTop J) ⟶ b)
    (hb : ∀ i : J, i ≠ j → step i (j : WithTop J) = step i b) :
    IsPushout (Sigma.ι (fun i => (component f i).obj (j : WithTop J)) j)
      ((component f j).map g) ((stages f).map g)
      (Sigma.ι (fun i => (component f i).obj b) j) := by
  classical
  refine ⟨⟨ι_stages_map f g j⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => Limits.Sigma.desc fun i =>
      if h : j = i then eqToHom (by rw [h]) ≫ s.inr
      else haveI := isIso_component_map f i g (hb i (Ne.symm h))
        inv ((component f i).map g) ≫ Sigma.ι (fun i => (component f i).obj (j : WithTop J)) i ≫
          s.inl)
    (fun s => ?_) (fun s => ?_) (fun s m hl hr => ?_)⟩⟩
  · refine Limits.Sigma.hom_ext _ _ fun i => ?_
    rw [← Category.assoc, ι_stages_map, Category.assoc, Sigma.ι_desc]
    split_ifs with h
    · subst h
      simpa using s.condition.symm
    · simp
  · simp
  · refine Limits.Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_desc]
    split_ifs with h
    · subst h
      simpa using hr
    · have := isIso_component_map f i g (hb i (Ne.symm h))
      rw [← hl, IsIso.eq_inv_comp, ← Category.assoc, ← ι_stages_map, Category.assoc]

lemma exists_stage {m : WithTop J} [OrderBot (WithTop J)] [SuccOrder (WithTop J)]
    (hm : Order.IsSuccLimit m) (i : J) : ∃ l < m, step i l = step i m := by
  by_cases h : (i : WithTop J) < m
  · refine ⟨Order.succ (i : WithTop J), hm.succ_lt h, ?_⟩
    have h' : (i : WithTop J) < Order.succ (i : WithTop J) :=
      Order.lt_succ_of_not_isMax fun hi => (hi h.le).not_gt h
    simp [step, h, h']
  · refine ⟨⊥, hm.bot_lt, ?_⟩
    simp [step, h]

lemma existsUnique_of_compatible [OrderBot (WithTop J)] [SuccOrder (WithTop J)]
    {m : WithTop J} (hm : Order.IsSuccLimit m) {T : C}
    (t : ∀ k, k < m → ((stages f).obj k ⟶ T))
    (ht : ∀ a b (hb : b < m) (hab : a ≤ b),
      (stages f).map (homOfLE hab) ≫ t b hb = t a (hab.trans_lt hb)) :
    ∃! φ : (stages f).obj m ⟶ T,
      ∀ k (hk : k < m), (stages f).map (homOfLE hk.le) ≫ φ = t k hk := by
  choose l hl hs using exists_stage hm
  have hiso : ∀ i, IsIso ((component f i).map (homOfLE (hl i).le)) :=
    fun i => isIso_component_map f i _ (hs i)
  refine ⟨Limits.Sigma.desc fun i =>
    @inv _ _ _ _ ((component f i).map (homOfLE (hl i).le)) (hiso i) ≫
      Sigma.ι (fun j => (component f j).obj (l i)) i ≫ t (l i) (hl i), ?_, ?_⟩
  · intro k hk
    refine Limits.Sigma.hom_ext _ _ fun i => ?_
    have := hiso i
    rw [← Category.assoc, ι_stages_map, Category.assoc, Sigma.ι_desc]
    rcases le_total k (l i) with hkl | hlk
    · have e : (component f i).map (homOfLE hk.le) =
          (component f i).map (homOfLE hkl) ≫ (component f i).map (homOfLE (hl i).le) := by
        rw [← Functor.map_comp]; rfl
      rw [e, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, ← ι_stages_map,
        Category.assoc, ht]
    · have : IsIso ((component f i).map (homOfLE hlk)) :=
        isIso_component_map f i _ (le_antisymm (step_monotone i hlk)
          ((step_monotone i hk.le).trans (hs i).ge))
      rw [← cancel_epi ((component f i).map (homOfLE hlk)), ← Category.assoc,
        ← Functor.map_comp, homOfLE_comp, IsIso.hom_inv_id_assoc, ← Category.assoc
          ((component f i).map (homOfLE hlk)), ← ι_stages_map, Category.assoc, ht]
  · intro φ hφ
    refine Limits.Sigma.hom_ext _ _ fun i => ?_
    have := hiso i
    rw [Sigma.ι_desc, IsIso.eq_inv_comp, ← Category.assoc, ← ι_stages_map, Category.assoc, hφ]

lemma isWellOrderContinuous_stages [OrderBot (WithTop J)] [SuccOrder (WithTop J)] :
    (stages f).IsWellOrderContinuous where
  nonempty_isColimit m hm := by
    have key : ∀ c : Cocone ((Set.principalSegIio m).monotone.functor ⋙ stages f),
        ∃! φ : (stages f).obj m ⟶ c.pt,
          ∀ k (hk : k < m), (stages f).map (homOfLE hk.le) ≫ φ = c.ι.app ⟨k, hk⟩ :=
      fun c => existsUnique_of_compatible f hm (fun k hk => c.ι.app ⟨k, hk⟩)
        fun a b hb hab => c.w (homOfLE
          (show (⟨a, hab.trans_lt hb⟩ : Set.Iio m) ≤ ⟨b, hb⟩ from hab))
    exact ⟨{
      desc := fun c => (key c).choose
      fac := fun c k => (key c).choose_spec.1 k.1 k.2
      uniq := fun c φ hφ => (key c).choose_spec.2 φ fun k hk => hφ ⟨k, hk⟩ }⟩

variable [WellFoundedLT J] (W : MorphismProperty C) [W.IsStableUnderCobaseChange]
  [IsStableUnderTransfiniteComposition.{w} W]

lemma sigmaMap_mem (hf : ∀ j, W (f j)) : W (Limits.Sigma.map f) := by
  classical
  let : OrderBot (WithTop J) := WellFoundedLT.toOrderBot (WithTop J)
  let : SuccOrder (WithTop J) := SuccOrder.ofLinearWellFoundedLT (WithTop J)
  have := isWellOrderContinuous_stages f
  let c : W.TransfiniteCompositionOfShape (WithTop J)
      ((stages f).map (homOfLE (bot_le : (⊥ : WithTop J) ≤ ⊤))) :=
    { F := stages f
      isoBot := Iso.refl _
      incl := (coconeOfDiagramTerminal isTerminalTop (stages f)).ι
      isColimit := colimitOfDiagramTerminal isTerminalTop (stages f)
      fac := by
        simp only [Iso.refl_inv, Category.id_comp, coconeOfDiagramTerminal_ι_app]
        congr 1
      map_mem := fun k hk => by
        obtain ⟨j, rfl⟩ : ∃ j : J, (j : WithTop J) = k := by
          cases k with
          | top => exact absurd isMax_top hk
          | coe j => exact ⟨j, rfl⟩
        have hsucc : (j : WithTop J) < Order.succ (j : WithTop J) :=
          Order.lt_succ_of_not_isMax hk
        refine W.of_isPushout (isPushout_stages f _ fun i hij => ?_) ?_
        · by_cases h : (i : WithTop J) < (j : WithTop J)
          · simp [step, h, h.trans hsucc]
          · have h' : ¬(i : WithTop J) < Order.succ (j : WithTop J) := by
              rw [Order.lt_succ_iff_of_not_isMax hk]
              exact fun hle => h (lt_of_le_of_ne hle fun e => hij (WithTop.coe_inj.1 e))
            simp [step, h, h']
        · obtain ⟨e, e', he⟩ := mk₁_map_arrow (f j)
            ((step_monotone j).functor.map (homOfLE (Order.le_succ (j : WithTop J))))
            (by simp [step]) (by simp [step, hsucc])
          exact (W.arrow_mk_iso_iff (Arrow.isoMk e e' he.symm)).2 (hf j) }
  have h := W.transfiniteCompositionsOfShape_le (WithTop J) _ c.mem
  have H : ∀ i, ∃ (e : (component f i).obj ⊥ ≅ X i) (e' : (component f i).obj ⊤ ≅ Y i),
      (component f i).map (homOfLE (bot_le : (⊥ : WithTop J) ≤ ⊤)) ≫ e'.hom = e.hom ≫ f i :=
    fun i => mk₁_map_arrow (f i)
      ((step_monotone i).functor.map (homOfLE (bot_le : (⊥ : WithTop J) ≤ ⊤)))
      (by simp [step]) (by simp [step])
  choose e e' he using H
  refine (W.arrow_mk_iso_iff (Arrow.isoMk
    (Limits.Sigma.mapIso e) (Limits.Sigma.mapIso e') ?_)).1 h
  refine Limits.Sigma.hom_ext _ _ fun i => ?_
  change Sigma.ι _ i ≫ (Limits.Sigma.mapIso e).hom ≫ Limits.Sigma.map f =
    Sigma.ι _ i ≫ (Limits.Sigma.map fun i =>
      (component f i).map (homOfLE (bot_le : (⊥ : WithTop J) ≤ ⊤))) ≫ (Limits.Sigma.mapIso e').hom
  simp only [Limits.Sigma.ι_mapIso_hom_assoc, Limits.Sigma.ι_mapIso_hom, Limits.Sigma.ι_map_assoc,
    Limits.Sigma.ι_map]
  rw [← Category.assoc, ← Category.assoc, he]

end CoproductTransfinite

/-- A class of morphisms stable under pushouts and under transfinite compositions is stable
under coproducts of the same size. -/
theorem isStableUnderCoproductsOfShape_of_transfiniteComposition (W : MorphismProperty C)
    [W.IsStableUnderCobaseChange] [IsStableUnderTransfiniteComposition.{w} W]
    (J : Type w) [HasCoproductsOfShape J C] : W.IsStableUnderCoproductsOfShape J := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT J
  exact IsStableUnderCoproductsOfShape.mk _ _ fun _ _ _ _ f hf =>
    CoproductTransfinite.sigmaMap_mem f W hf

end CategoryTheory.MorphismProperty
