/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Fillers.Chosen
import Canon.Lemmas.HigherCat.GammaOfFun

/-!
# Lifts of fillings

Let `R` be an injectively fibrant diagram of multiple Segal spaces over Segal's category, with a
point as its value at `⟨0⟩`. A map to the fillings of a chain `s` is a map to the cells of `R` with
prescribed faces, and such maps extend along monomorphisms, with given further faces.

## Main definitions and results

* `AdditionalLemmas.CircleCore.constHom s W`: the constant map to the degeneracies of an object.
* `AdditionalLemmas.CircleCore.fillingsLift`: maps to fillings.
* `AdditionalLemmas.CircleCore.exists_lift_fillings`: fillings with given faces.
* `AdditionalLemmas.CircleCore.exists_lift_members`: fillings with given members.
* `AdditionalLemmas.CircleCore.exists_filling_two`: two bordisms under a state.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ}

section Constant

variable {X Y : NUpleSimplicialSpace.{u} n} {V W : NUpleSimplicialSpace.{u} n}

/-- The constant map to the degeneracies of an object. -/
def constHom (s : X.Obj) (W : NUpleSimplicialSpace.{u} n) : W ⟶ X where
  app k := SSet.const ((X.map (toZero k.unop).op).app _ s)
  naturality k k' φ := by
    have h : (toZero k.unop).op ≫ φ = (toZero k'.unop).op :=
      Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    refine (SSet.comp_const _ _).trans
      (Eq.trans (congrArg SSet.const ?_) (SSet.const_comp _ _).symm)
    rw [← h, X.map_comp]
    rfl

theorem comp_constHom (f : V ⟶ W) (s : X.Obj) : f ≫ constHom s W = constHom s V := by
  ext k : 2
  exact SSet.comp_const _ _

theorem constHom_comp (s : X.Obj) (p : X ⟶ Y) : constHom s W ≫ p = constHom (objMap p s) W := by
  ext k : 2
  exact (SSet.const_comp _ _).trans (congrArg SSet.const
    (congrArg (fun t => t.app _ s) (p.naturality (toZero k.unop).op)))

/-- The constant maps are those whose values are degeneracies of the object. -/
theorem eq_constHom_iff (s : X.Obj) (f : W ⟶ X) :
    f = constHom s W ↔ ∀ k l w, (f.app k).app l w ∈ (constCells s k).obj l := by
  constructor
  · rintro rfl k l w
    exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩
  · intro h
    ext k l w
    obtain ⟨t, ht⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 (h k l w)
    obtain rfl : t = l.unop.const ⦋0⦌ 0 := Subsingleton.elim _ _
    exact ht.symm

/-- Constant maps take the value they are made of. -/
theorem objMap_constHom (s : X.Obj) (w : W.Obj) : objMap (constHom s W) w = s := by
  have h : toZero (zeroIndex n) = 𝟙 _ := hom_zeroIndex_ext _ _
  have h₁ : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ := Subsingleton.elim _ _
  change (X.obj _).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    ((X.map (toZero (zeroIndex n)).op).app _ s) = s
  rw [h, h₁, op_id, op_id, X.map_id, (X.obj _).map_id]
  rfl

/-- **Objects with given images exist** if maps with given images extend along monomorphisms. -/
theorem exists_objMap_eq {ι : Type} {Y : ι → NUpleSimplicialSpace.{u} n} (p : ∀ j, X ⟶ Y j)
    (x : ∀ j, (Y j).Obj) (h : ∀ {A B : NUpleSimplicialSpace.{u} n} (i : A ⟶ B) [Mono i] (q : A ⟶ X),
      (∀ j, q ≫ p j = i ≫ constHom (x j) B) →
        ∃ l : B ⟶ X, i ≫ l = q ∧ ∀ j, l ≫ p j = constHom (x j) B) :
    ∃ y : X.Obj, ∀ j, objMap (p j) y = x j := by
  let B : NUpleSimplicialSpace.{u} n := (Functor.const _).obj Δ[0]
  let i : (Functor.const _).obj ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ B :=
    (Functor.const _).map (SSet.Subcomplex.ι ⊥)
  have : Mono i :=
    have (k : (Fin n → SimplexCategory)ᵒᵖ) : Mono (i.app k) :=
      inferInstanceAs (Mono (SSet.Subcomplex.ι ⊥))
    NatTrans.mono_of_mono_app _
  obtain ⟨l, -, hl⟩ := h i
    { app k := SSet.Subcomplex.isInitialBot.to _
      naturality _ _ _ := SSet.Subcomplex.isInitialBot.hom_ext _ _ }
    fun j => NatTrans.ext (funext fun k => SSet.Subcomplex.isInitialBot.hom_ext _ _)
  let w : B.Obj := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  exact ⟨objMap l w, fun j => (congrArg (objMap · w) (hl j)).trans (objMap_constHom _ _)⟩

end Constant

section Unit

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))

/-- The cell over `⟨0⟩`. -/
def pointObj (b : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) :
    ((grids R).obj ((0 : ℕ), b)).Obj :=
  (h₀ _ _).some.default

include h₀ in
theorem grids_zero_ext {b : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {k l}
    (x y : (((grids R).obj ((0 : ℕ), b)).obj k).obj l) : x = y :=
  ((h₀ _ _).some.eq_default _).trans ((h₀ _ _).some.eq_default _).symm

/-- The cell of the unit. -/
def unitObj (j : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) : ((grids R).obj j).Obj :=
  objMap ((grids R).map (SegalGamma.unitHom j.1 ×ₘ 𝟙 j.2)) (pointObj h₀ j.2)

/-- The constant maps to the unit are those whose values are cells of the unit. -/
theorem eq_constHom_unitObj_iff {j} {W : NUpleSimplicialSpace.{u} n} (f : W ⟶ (grids R).obj j) :
    f = constHom (unitObj h₀ j) W ↔ ∀ k l w, (f.app k).app l w ∈ (unitCells R j k).obj l := by
  unfold unitObj
  rw [← constHom_comp]
  constructor
  · rintro rfl k l w
    exact ⟨_, rfl⟩
  · intro h
    ext k l w
    obtain ⟨x, hx⟩ := h k l w
    exact hx.symm.trans (congrArg (((grids R).map (SegalGamma.unitHom j.1 ×ₘ 𝟙 j.2)).app k |>.app l)
      (grids_zero_ext h₀ _ _))

/-- Structure maps send the unit to the unit. -/
theorem objMap_unitObj {i j} (φ : i ⟶ j) :
    objMap ((grids R).map φ) (unitObj h₀ i) = unitObj h₀ j := by
  have h : (SegalGamma.unitHom i.1 ×ₘ 𝟙 i.2) ≫ φ =
      (𝟙 _ ×ₘ φ.2) ≫ (SegalGamma.unitHom j.1 ×ₘ 𝟙 j.2) :=
    Prod.ext (SegalGamma.hom_zero_ext _ _) ((Category.id_comp _).trans (Category.comp_id _).symm)
  have h' := congrArg (fun t => objMap ((grids R).map t) (pointObj h₀ i.2)) h
  rw [Functor.map_comp, Functor.map_comp] at h'
  exact h'.trans (congrArg (objMap ((grids R).map (SegalGamma.unitHom j.1 ×ₘ 𝟙 j.2)))
    (grids_zero_ext h₀ _ _))

/-- A change of labels that forgets all of them gives the unit. -/
theorem comp_map_eq_constHom {m m' : SegalGamma} {c c' : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    {W : NUpleSimplicialSpace.{u} n} (g : W ⟶ (grids R).obj (m, c)) (γ : m ⟶ m')
    (hγ : ∀ x, γ.hom.toFun x = 0) (t : c ⟶ c') :
    g ≫ (grids R).map (γ ×ₘ t) = constHom (unitObj h₀ _) W := by
  let z : m ⟶ ((0 : ℕ) : SegalGamma) := SegalGamma.ofFun fun _ => 0
  have h : γ ×ₘ t = (z ×ₘ t) ≫ (SegalGamma.unitHom m' ×ₘ 𝟙 c') :=
    Prod.ext (SegalGamma.hom_ext hγ) (Category.comp_id _).symm
  rw [h, Functor.map_comp, ← Category.assoc]
  exact (eq_constHom_unitObj_iff h₀ _).2 fun k l w => ⟨_, rfl⟩

variable {m : SegalGamma} {a : ℕ} (s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj)
  {W : NUpleSimplicialSpace.{u} n}

/-- Fillings are cells. -/
def fillingsι : Fillings s ⟶ (grids R).obj (m, op ⦋1⦌, op ⦋a + 1⦌) where
  app _ := SSet.Subcomplex.ι _
  naturality _ _ _ := rfl

instance : Mono (fillingsι s) :=
  have (k : (Fin n → SimplexCategory)ᵒᵖ) : Mono ((fillingsι s).app k) :=
    inferInstanceAs (Mono (SSet.Subcomplex.ι _))
  NatTrans.mono_of_mono_app _

theorem fillingsι_face :
    fillingsι s ≫ gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin (a + 2))) = constHom s _ :=
  (eq_constHom_iff _ _).2 fun _ _ T => T.2.1

theorem fillingsι_row :
    fillingsι s ≫ gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) =
      constHom (unitObj h₀ _) _ :=
  (eq_constHom_unitObj_iff h₀ _).2 fun _ _ T => T.2.2.1

theorem fillingsι_side (i : Fin 2) :
    fillingsι s ≫ gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋a + 1⦌) =
      constHom (unitObj h₀ _) _ :=
  (eq_constHom_unitObj_iff h₀ _).2 fun _ _ T => T.2.2.2 i

variable {s}

/-- Maps to fillings are maps to cells with the given faces. -/
def fillingsLift (f : W ⟶ (grids R).obj (m, op ⦋1⦌, op ⦋a + 1⦌))
    (h : f ≫ gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin (a + 2))) = constHom s _)
    (h' : f ≫ gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) =
      constHom (unitObj h₀ _) _)
    (h'' : ∀ i : Fin 2, f ≫ gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋a + 1⦌) =
      constHom (unitObj h₀ _) _) : W ⟶ Fillings s where
  app k := SSet.Subcomplex.lift (f.app k) (by
    rintro l _ ⟨w, rfl⟩
    exact ⟨(eq_constHom_iff _ _).1 h k l w, (eq_constHom_unitObj_iff h₀ _).1 h' k l w,
      fun i => (eq_constHom_unitObj_iff h₀ _).1 (h'' i) k l w⟩)
  naturality k k' φ := by
    ext l w
    exact Subtype.ext (congrArg (fun t => t.app l w) (f.naturality φ))

theorem fillingsLift_ι (f : W ⟶ (grids R).obj (m, op ⦋1⦌, op ⦋a + 1⦌)) (h) (h') (h'') :
    fillingsLift (s := s) h₀ f h h' h'' ≫ fillingsι s = f :=
  rfl

/-- The maps of fillings are structure maps. -/
theorem fillingsMap_ι {m' : SegalGamma} {b : ℕ} {s' : ((grids R).obj (m', op ⦋1⦌, op ⦋b⦌)).Obj}
    (γ : m ⟶ m') {β : ⦋b + 1⦌ ⟶ ⦋a + 1⦌} {β' : ⦋b⦌ ⟶ ⦋a⦌} (h₀) (h)
    (hs : objMap (gridsMap γ (𝟙 _) β') s = s') :
    Fillings.map γ (β := β) h₀ h hs ≫ fillingsι s' = fillingsι s ≫ gridsMap γ (𝟙 _) β :=
  rfl

end Unit

section Lifts

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) {m : SegalGamma} {a : ℕ}

/-- The sides of a chain are the unit. -/
def HasUnitSides (s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj) : Prop :=
  ∀ i : Fin 2, objMap (gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)) s = unitObj h₀ _

variable (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hS : ∀ m, IsNUpleSegal (R.obj m))
  {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a + 1⦌)).Obj} (hs : HasUnitSides h₀ s)
  {ι : Type} {v : ι → Fin (a + 2)} {s' : ι → ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
  (hv : ∀ j, objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ (v j))) s = s' j)

/-- The map of fillings that forgets a vertex of the chain. -/
abbrev fillingsFace (i : Fin (a + 2)) {s' : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    (h : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ i)) s = s') : Fillings s ⟶ Fillings s' :=
  Fillings.map (𝟙 m) (β := SimplexCategory.δ i.succ)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Fin.succ_succAbove_zero i)))
    (SimplexCategory.δ_comp_δ (Fin.zero_le i)) h

include hR hS hs in
/-- **Fillings with given faces**: those opposite to some vertices of the chain, the last one but
not all among them. -/
theorem exists_lift_fillings (h₁ : ∃ j, v j = Fin.last _) {p : Fin (a + 2)} (hp : ∀ j, v j ≠ p)
    {A B : NUpleSimplicialSpace.{u} n} (i : A ⟶ B) [Mono i] (w : ∀ j, B ⟶ Fillings (s' j))
    (hw : ∀ {j j'} {d : SimplexCategoryᵒᵖ} (t t' : op ⦋a + 1⦌ ⟶ d),
      (SimplexCategory.δ (v j).succ).op ≫ t = (SimplexCategory.δ (v j').succ).op ≫ t' →
        (w j ≫ fillingsι _) ≫ (grids R).map (𝟙 m ×ₘ 𝟙 _ ×ₘ t) =
          (w j' ≫ fillingsι _) ≫ (grids R).map (𝟙 m ×ₘ 𝟙 _ ×ₘ t'))
    (q : A ⟶ Fillings s) (hq : ∀ j, q ≫ fillingsFace (v j) (hv j) = i ≫ w j) :
    ∃ l : B ⟶ Fillings s, i ≫ l = q ∧ ∀ j, l ≫ fillingsFace (v j) (hv j) = w j := by
  let v' : Option ι → Fin (a + 3) := fun o => o.elim 0 fun j => (v j).succ
  have hrlp := rlp_toFaces_secondFaces (m := m) (a := op ⦋1⦌) hR hS (v := v') ⟨none, rfl⟩
    (h₁.imp' some fun j h => (congrArg Fin.succ h).trans (Fin.succ_last _)) (p := p.succ)
    (by
      rintro (_ | j)
      · exact (Fin.succ_ne_zero p).symm
      · exact fun h => hp j (Fin.succ_injective _ h)) (fun i : Fin 2 => 𝟙 m ×ₘ vertices 1 i) i ‹_›
  -- the opposite face and the given ones meet in a part of the chain
  have key {j} {d : SimplexCategoryᵒᵖ} (t t' : op ⦋a + 1⦌ ⟶ d)
      (h : (SimplexCategory.δ (v j).succ).op ≫ t = (SimplexCategory.δ (0 : Fin (a + 3))).op ≫ t') :
      (w j ≫ fillingsι _) ≫ (grids R).map (𝟙 m ×ₘ 𝟙 _ ×ₘ t) =
        constHom s B ≫ (grids R).map (𝟙 m ×ₘ 𝟙 _ ×ₘ t') := by
    obtain ⟨g, rfl, rfl⟩ := exists_comp_eq_of_le (i := 0) (Fin.zero_le _) h
    refine comp_map_eq_comp_map (s := 𝟙 m ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op)
      (s' := 𝟙 m ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ (v j)).op) ?_ (𝟙 m ×ₘ 𝟙 _ ×ₘ g)
      (Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _) rfl))
      (Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _) rfl))
    rw [constHom_comp, Category.assoc]
    refine (congrArg (w j ≫ ·) (fillingsι_face _)).trans ((comp_constHom _ _).trans ?_)
    rw [← hv j]
    rfl
  let b : B ⟶ faces (grids R) (secondFaces v' fun i : Fin 2 => 𝟙 m ×ₘ vertices 1 i) :=
    secondFaces.lift (Option.rec (constHom s B) fun j => w j ≫ fillingsι _)
      (fun i => constHom (unitObj h₀ _) B) (by
        rintro (_ | j) (_ | j') d t t' h
        · rw [(cancel_epi _).1 h]
        · exact (key t' t h.symm).symm
        · exact key t t' h
        · exact hw t t' h) (by
        rintro (_ | j) k
        · refine (constHom_comp _ _).trans (Eq.trans ?_ ((constHom_comp _ _).trans
            (congrArg (constHom · B) (objMap_unitObj h₀ _))).symm)
          exact congrArg (constHom · B) (hs k)
        · refine (Category.assoc _ _ _).trans ((congrArg (w j ≫ ·) (fillingsι_side h₀ _ k)).trans
            ((comp_constHom _ _).trans ((constHom_comp _ _).trans
              (congrArg (constHom · B) (objMap_unitObj h₀ _))).symm))) fun {k k' d} t t' h =>
      ((constHom_comp _ _).trans (congrArg (constHom · B) (objMap_unitObj h₀ _))).trans
        ((constHom_comp _ _).trans (congrArg (constHom · B) (objMap_unitObj h₀ _))).symm
  have sq : CommSq (q ≫ fillingsι s) i (toFaces (grids R) _) b := ⟨faces.hom_ext (by
    rintro ((_ | j) | k)
    · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsι_face s)).trans
        ((comp_constHom _ _).trans (comp_constHom i s).symm))
    · exact congrArg (· ≫ fillingsι _) (hq j)
    · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsι_side h₀ s k)).trans
        ((comp_constHom _ _).trans (comp_constHom i (unitObj h₀ _)).symm)))⟩
  obtain ⟨⟨l, hl, hl'⟩⟩ := (hrlp.sq_hasLift sq).exists_lift
  have hl' (j) := congrArg (· ≫ faces.proj (grids R) _ j) hl'
  refine ⟨fillingsLift h₀ l (hl' (.inl none)) ?_ (fun k => hl' (.inr k)), ?_, fun j => ?_⟩
  · obtain ⟨j, -⟩ := h₁
    have e : SimplexCategory.const ⦋0⦌ ⦋a + 1 + 1⦌ 0 =
        SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0 ≫ SimplexCategory.δ (v j).succ :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
        (Fin.succ_succAbove_zero (v j)).symm))
    have e' : gridsMap (R := R) (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋a + 1 + 1⦌ 0) =
        gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.δ (v j).succ) ≫
          gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) := by
      rw [← Functor.map_comp, e]
      exact congrArg (grids R).map (Prod.ext (Category.id_comp _).symm
        (Prod.ext (Category.id_comp _).symm rfl))
    rw [e', ← Category.assoc]
    refine (congrArg (· ≫ _) (hl' (.inl (some j)))).trans ((Category.assoc _ _ _).trans
      ((congrArg (w j ≫ ·) (fillingsι_row h₀ _)).trans (comp_constHom _ _)))
  · exact (cancel_mono (fillingsι s)).1 hl
  · exact (cancel_mono (fillingsι _)).1 (hl' (.inl (some j)))

include hR hS hs in
/-- **The last bordism of a chain can be added to a filling**, relative to any part. -/
theorem rlp_fillingsFace_last {s₁ : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    (h : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ (Fin.last (a + 1)))) s = s₁) :
    (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp (fillingsFace (Fin.last (a + 1)) h) := by
  refine fun A B i hi => ⟨fun {q w} sq => ?_⟩
  have : Mono i := hi
  obtain ⟨l, hl, hl'⟩ := exists_lift_fillings h₀ hR hS hs (ι := Unit) (fun _ => h) ⟨(), rfl⟩
    (p := 0) (fun _ h => by simpa using congrArg Fin.val h) i (fun _ => w) (fun t t' e => by
      rw [(cancel_epi _).1 e]) q fun _ => sq.w
  exact ⟨⟨⟨l, hl, hl' ()⟩⟩⟩

include hR hS in
/-- **Two bordisms under a state**: the state together with the first bordism, and with both of them
taken as one, fit together in a filling. -/
theorem exists_filling_two {s : ((grids R).obj (m, op ⦋1⦌, op ⦋2⦌)).Obj} (hs : HasUnitSides h₀ s)
    {s₁ s₂ : ((grids R).obj (m, op ⦋1⦌, op ⦋1⦌)).Obj}
    {s₁₂ : ((grids R).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj}
    (h₁ : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 1)) s = s₁)
    (h₂ : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 2)) s = s₂)
    (h₁' : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 1)) s₁ = s₁₂)
    (h₂' : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 1)) s₂ = s₁₂) (x₁ : (Fillings s₁).Obj)
    (x₂ : (Fillings s₂).Obj)
    (hx : objMap (fillingsFace 1 h₁') x₁ = objMap (fillingsFace 1 h₂') x₂) :
    ∃ y : (Fillings s).Obj,
      objMap (fillingsFace 1 h₁) y = x₁ ∧ objMap (fillingsFace 2 h₂) y = x₂ := by
  let s' : Bool → ((grids R).obj (m, op ⦋1⦌, op ⦋1⦌)).Obj := Bool.rec s₁ s₂
  let v : Bool → Fin 3 := Bool.rec 1 2
  have hv (j) : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ (v j))) s = s' j :=
    Bool.rec h₁ h₂ j
  let x : ∀ j, (Fillings (s' j)).Obj := Bool.rec x₁ x₂
  have key (B : NUpleSimplicialSpace.{u} n) :
      (constHom x₁ B ≫ fillingsι _) ≫ gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 2) =
        (constHom x₂ B ≫ fillingsι _) ≫ gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 2) := by
    have e := congrArg (fun x => constHom x B ≫ fillingsι _) hx
    rw [← constHom_comp, ← constHom_comp] at e
    exact e
  have id_id {d : SimplexCategoryᵒᵖ} (g : op ⦋1⦌ ⟶ d) : (𝟙 m ×ₘ 𝟙 (op ⦋1⦌) ×ₘ
      (SimplexCategory.δ (2 : Fin 3)).op) ≫ (𝟙 m ×ₘ 𝟙 (op ⦋1⦌) ×ₘ g) =
        𝟙 m ×ₘ 𝟙 (op ⦋1⦌) ×ₘ (SimplexCategory.δ (2 : Fin 3)).op ≫ g :=
    Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _) rfl)
  obtain ⟨y, hy⟩ := exists_objMap_eq (fun j => fillingsFace (v j) (hv j)) x fun {A B} i _ q hq =>
    exists_lift_fillings h₀ hR hS hs hv ⟨true, rfl⟩ (p := 0) (by decide) i _ (by
      rintro (_ | _) (_ | _) d t t' e
      · rw [(cancel_epi _).1 e]
      · obtain ⟨g, rfl, rfl⟩ := exists_comp_eq_of_le (i := 2) (j := 2) le_rfl e.symm
        exact comp_map_eq_comp_map (key B) _ (id_id g) (id_id g)
      · obtain ⟨g, rfl, rfl⟩ := exists_comp_eq_of_le (i := 2) (j := 2) le_rfl e
        exact comp_map_eq_comp_map (key B).symm _ (id_id g) (id_id g)
      · rw [(cancel_epi _).1 e]) q hq
  exact ⟨y, hy false, hy true⟩

/-- Changing the labels of a chain keeps its sides. -/
theorem HasUnitSides.map {a : ℕ} {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    (hs : HasUnitSides h₀ s) {m' : SegalGamma} (γ : m ⟶ m') {b : ℕ} (β : ⦋b⦌ ⟶ ⦋a⦌) :
    HasUnitSides h₀ (objMap (gridsMap γ (𝟙 _) β) s) := fun i => by
  have h := congrArg (fun t => objMap ((grids R).map t) s)
    (show (γ ×ₘ 𝟙 (op ⦋1⦌) ×ₘ β.op) ≫ (𝟙 m' ×ₘ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ×ₘ 𝟙 _) =
      (𝟙 m ×ₘ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ×ₘ 𝟙 _) ≫ (γ ×ₘ 𝟙 _ ×ₘ β.op) from
    Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h.trans ((congrArg (objMap ((grids R).map (γ ×ₘ 𝟙 _ ×ₘ β.op))) (hs i)).trans
    (objMap_unitObj h₀ _))

end Lifts

section Members

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) {m a : ℕ}
  (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hR' : IsSymmetricMonoidal R)
  {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj} (hs : HasUnitSides h₀ s)
  {s' : Fin m → ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋a⦌)).Obj}
  (hv : ∀ j, objMap (gridsMap (SegalGamma.segalMorphism m j) (𝟙 _) (𝟙 _)) s = s' j)

/-- The map of fillings that changes the labels. -/
abbrev fillingsFold {m m' : SegalGamma} (γ : m ⟶ m') {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    {s' : ((grids R).obj (m', op ⦋1⦌, op ⦋a⦌)).Obj} (h : objMap (gridsMap γ (𝟙 _) (𝟙 _)) s = s') :
    Fillings s ⟶ Fillings s' :=
  Fillings.map γ (β := 𝟙 _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) h

include hR hR' hs in
/-- **Fillings with given members.** -/
theorem exists_lift_members {A B : NUpleSimplicialSpace.{u} n} (i : A ⟶ B) [Mono i]
    (w : ∀ j, B ⟶ Fillings (s' j)) (q : A ⟶ Fillings s)
    (hq : ∀ j, q ≫ fillingsFold (SegalGamma.segalMorphism m j) (hv j) = i ≫ w j) :
    ∃ l : B ⟶ Fillings s, i ≫ l = q ∧
      ∀ j, l ≫ fillingsFold (SegalGamma.segalMorphism m j) (hv j) = w j := by
  -- the opposite face, the lowest row and the sides
  let d (k : Bool ⊕ Fin 2) : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ :=
    k.elim (fun b => (op ⦋1⦌, op (Bool.rec ⦋a⦌ ⦋0⦌ b))) fun _ => (op ⦋0⦌, op ⦋a + 1⦌)
  let f : ∀ k, (op ⦋1⦌, op ⦋a + 1⦌) ⟶ d k := Sum.rec
    (Bool.rec (𝟙 _ ×ₘ (SimplexCategory.δ (0 : Fin (a + 2))).op)
      (𝟙 _ ×ₘ (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0).op)) fun i => vertices 1 i ×ₘ 𝟙 _
  have hrlp := rlp_toFaces_members (m := m) hR hR' (fun K L => (h₀ K L).elim fun _ => inferInstance)
    f i ‹_›
  let M : SegalGamma := m
  let u : ∀ k, ((grids R).obj (M, d k)).Obj :=
    Sum.rec (Bool.rec s (unitObj h₀ _)) fun _ => unitObj h₀ _
  have hu {k k'} {e : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} (t : d k ⟶ e) (t' : d k' ⟶ e)
      (h : f k ≫ t = f k' ≫ t') : objMap ((grids R).map (𝟙 M ×ₘ t)) (u k) =
        objMap ((grids R).map (𝟙 M ×ₘ t')) (u k') := by
    have key {k : Bool ⊕ Fin 2} (hk : k ≠ .inl false) (t : d (.inl false) ⟶ e) (t' : d k ⟶ e)
        (h : f (.inl false) ≫ t = f k ≫ t') :
        objMap ((grids R).map (𝟙 M ×ₘ t)) s = unitObj h₀ _ := by
      obtain (_ | _) | i := k
      · exact (hk rfl).elim
      · exact (Fin.succ_ne_zero _ (congrArg (fun g => g.2.unop.toOrderHom 0) h)).elim
      · have e' : 𝟙 M ×ₘ t = (𝟙 M ×ₘ vertices 1 i ×ₘ 𝟙 _) ≫ (𝟙 M ×ₘ t'.1 ×ₘ t.2) :=
          Prod.ext (Category.comp_id _).symm (Prod.ext ((Category.id_comp _).symm.trans
            (congrArg (fun g => g.1) h)) (Category.id_comp _).symm)
        exact (congrArg (fun g => objMap ((grids R).map g) s) e').trans
          ((congrArg (objMap · s) ((grids R).map_comp _ _)).trans
            ((congrArg (objMap ((grids R).map (𝟙 M ×ₘ t'.1 ×ₘ t.2))) (hs i)).trans
              (objMap_unitObj h₀ _)))
    have unit {k : Bool ⊕ Fin 2} (hk : k ≠ .inl false) (t : d k ⟶ e) :
        objMap ((grids R).map (𝟙 M ×ₘ t)) (u k) = unitObj h₀ _ := by
      obtain (_ | _) | i := k
      · exact (hk rfl).elim
      · exact objMap_unitObj h₀ _
      · exact objMap_unitObj h₀ _
    by_cases hk : k = .inl false <;> by_cases hk' : k' = .inl false
    · subst hk hk'
      obtain rfl : t = t' := by
        refine Prod.ext ?_ ?_
        · exact (Category.id_comp _).symm.trans ((congrArg (fun g => g.1) h).trans
            (Category.id_comp _))
        · exact (cancel_epi (SimplexCategory.δ (0 : Fin (a + 2))).op).1 (congrArg (fun g => g.2) h)
      rfl
    · subst hk
      exact (key hk' t t' h).trans (unit hk' t').symm
    · subst hk'
      exact (unit hk t).trans (key hk t' t h.symm).symm
    · exact (unit hk t).trans (unit hk' t').symm
  let y : ∀ k : Fin m ⊕ (Bool ⊕ Fin 2), B ⟶ (grids R).obj
      (k.elim (fun _ => ((1 : ℕ), (op ⦋1⦌, op ⦋a + 1⦌))) fun k => (M, d k)) :=
    Sum.rec (fun j => w j ≫ fillingsι _) fun k => constHom (u k) B
  let b : B ⟶ faces (grids R) (prodFaces (SegalGamma.segalMorphism m) f) := faces.lift y
    (comp_map_eq_of_prodFaces y (fun {j j' e} t t' h => by
      have h' (x) : t.hom.toFun ((SegalGamma.segalMorphism m j).hom.toFun x) =
          t'.hom.toFun ((SegalGamma.segalMorphism m j').hom.toFun x) :=
        congrArg (fun g => g.hom.toFun x) h
      by_cases hj : j = j'
      · subst hj
        rw [show t = t' from SegalGamma.hom_ext fun x => by
          obtain ⟨x, rfl⟩ := surjective_segalMorphism j x
          exact h' x]
      · have ht {j j'} (hj : j ≠ j') (t t' : @Quiver.Hom SegalGamma _ (1 : ℕ) e)
            (h' : ∀ x, t.hom.toFun ((SegalGamma.segalMorphism m j).hom.toFun x) =
              t'.hom.toFun ((SegalGamma.segalMorphism m j').hom.toFun x)) (x) :
            t.hom.toFun x = 0 := by
          obtain ⟨x, rfl⟩ := surjective_segalMorphism j x
          obtain hx | hx := segalMorphism_eq_zero x hj
          · rw [hx]
            exact t.hom.map_point
          · rw [h', hx]
            exact t'.hom.map_point
        exact (comp_map_eq_constHom h₀ _ _ (ht hj t t' h') _).trans
          (comp_map_eq_constHom h₀ _ _ (ht (Ne.symm hj) t' t fun x => (h' x).symm) _).symm)
      (fun j k => by
        obtain (_ | _) | k := k
        · exact (Category.assoc _ _ _).trans ((congrArg (w j ≫ ·) (fillingsι_face _)).trans
            ((comp_constHom _ _).trans (Eq.trans (congrArg (constHom · B) (hv j).symm)
              (constHom_comp _ _).symm)))
        · exact (Category.assoc _ _ _).trans ((congrArg (w j ≫ ·) (fillingsι_row h₀ _)).trans
            ((comp_constHom _ _).trans (Eq.trans
              (congrArg (constHom · B) (objMap_unitObj h₀ _).symm) (constHom_comp _ _).symm)))
        · exact (Category.assoc _ _ _).trans ((congrArg (w j ≫ ·) (fillingsι_side h₀ _ k)).trans
            ((comp_constHom _ _).trans (Eq.trans
              (congrArg (constHom · B) (objMap_unitObj h₀ _).symm) (constHom_comp _ _).symm))))
      fun {k k' e} t t' h => (constHom_comp _ _).trans
        ((congrArg (constHom · B) (hu t t' h)).trans (constHom_comp _ _).symm))
  have sq : CommSq (q ≫ fillingsι s) i (toFaces (grids R) _) b := ⟨faces.hom_ext (by
    rintro (j | (_ | _) | k)
    · exact congrArg (· ≫ fillingsι _) (hq j)
    · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsι_face s)).trans
        ((comp_constHom _ _).trans (comp_constHom i s).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsι_row h₀ s)).trans
        ((comp_constHom _ _).trans (comp_constHom i (unitObj h₀ _)).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsι_side h₀ s k)).trans
        ((comp_constHom _ _).trans (comp_constHom i (unitObj h₀ _)).symm)))⟩
  obtain ⟨⟨l, hl, hl'⟩⟩ := (hrlp.sq_hasLift sq).exists_lift
  have hl' (j) := congrArg (· ≫ faces.proj (grids R) _ j) hl'
  exact ⟨fillingsLift h₀ l (hl' (.inr (.inl false))) (hl' (.inr (.inl true)))
    fun k => hl' (.inr (.inr k)), (cancel_mono (fillingsι s)).1 hl,
    fun j => (cancel_mono (fillingsι _)).1 (hl' (.inl j))⟩

end Members

end AdditionalLemmas.CircleCore

end
