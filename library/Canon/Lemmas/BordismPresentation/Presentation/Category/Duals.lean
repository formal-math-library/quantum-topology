/-
Duals in the category of a modular object, from the left Frobeniusator.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.SplitZigzag
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Squares
import Mathlib.CategoryTheory.Monoidal.Linear
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Adjunctions
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Duals from the Frobeniusators

Let `A` be the braided category of cells `K` with adjunctions `m ⊣ Δ` and `Δ ⊣ m`.

* `CategoryOfModularObject.mate_comp_transposedMate_left` and its three variants: the Rigidity
  relations say that the transposed mates of the squares of `m` invert their mates.
* `CategoryOfModularObject.exists_rightDual`: the left one gives every object a right dual.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace CategoryOfModularObject

open FinSemisimpleLinCat DeligneSymMonBicat LinearTrace ModularObjectOfCategory

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  (K : V.BraidedCells A) {Δ : A ⟶ V.monoidal.tensorObj A A} (adjm : K.m.functor ⊣ Δ.functor)
  (adjd : Δ.functor ⊣ K.m.functor)

/-- Morphisms whose conjugates are inverse on one side are so. -/
theorem eq_id_of_conj {C : Type u} [Category.{v} C] {X Y Z : C} (e : X ≅ Y) {a : Y ⟶ Z}
    {b : Z ⟶ Y} (h : (e.hom ≫ a) ≫ b ≫ e.inv = 𝟙 X) : a ≫ b = 𝟙 Y := by
  rw [← cancel_epi e.hom, ← cancel_mono e.inv]
  simpa using h

/-- Morphisms whose conjugates are inverse on the other side are so. -/
theorem eq_id_of_conj' {C : Type u} [Category.{v} C] {X Y Z : C} (e : X ≅ Y) {a : Y ⟶ Z}
    {b : Z ⟶ Y} (h : (b ≫ e.inv) ≫ e.hom ≫ a = 𝟙 Z) : b ≫ a = 𝟙 Z := by
  simpa using h

/-- The left Rigidity relation: the transposed mate is a left inverse to the mate. -/
theorem mate_comp_transposedMate_left (h : frobLeft K adjm ≫ frobLeftInvOf K adjd = 𝟙 _)
    (x y : A.carrier) :
    mateApp adjm (leftSquare K x) y ≫ transposedMate adjd (leftSquare K x) y =
      𝟙 ((leftAct K x).obj (Δ.functor.obj y)) := by
  have h' := congrArg (fun η => NatTrans.app η (V.box.pure x y)) h
  have e := ((app_comp _ _ _).symm.trans h')
  erw [app_frobeniusatorLeft, app_frobLeftInvOf] at e
  let i := (V.monoidal.tensorHom K.m (𝟙 A)).functor.mapIso
    ((V.monoidal.assocInvApp A A A).functor.mapIso (V.box.mapPure (𝟙 A) Δ x y))
  have e' : (i.hom ≫ mateApp adjm (leftSquare K x) y) ≫
      transposedMate adjd (leftSquare K x) y ≫ i.inv = 𝟙 _ := e
  exact eq_id_of_conj i e'

/-- The left Rigidity relation: the transposed mate is a right inverse to the mate. -/
theorem transposedMate_comp_mate_left (h : frobLeftInvOf K adjd ≫ frobLeft K adjm = 𝟙 _)
    (x y : A.carrier) :
    transposedMate adjd (leftSquare K x) y ≫ mateApp adjm (leftSquare K x) y =
      𝟙 (Δ.functor.obj ((fixLeft K.m x).obj y)) := by
  have h' := congrArg (fun η => NatTrans.app η (V.box.pure x y)) h
  have e := ((app_comp _ _ _).symm.trans h')
  erw [app_frobeniusatorLeft, app_frobLeftInvOf] at e
  let i := (V.monoidal.tensorHom K.m (𝟙 A)).functor.mapIso
    ((V.monoidal.assocInvApp A A A).functor.mapIso (V.box.mapPure (𝟙 A) Δ x y))
  have e' : (transposedMate adjd (leftSquare K x) y ≫ i.inv) ≫ i.hom ≫
      mateApp adjm (leftSquare K x) y = 𝟙 _ := e
  exact eq_id_of_conj' i e'

include adjd in
/-- A property of morphisms `z ⊗ w ⟶ x ⊗ y` which holds for those factored through the
associator and is stable under sums holds for all of them. -/
theorem lift_induction (h : frobLeftInvOf K adjd ≫ frobLeft K adjm = 𝟙 _) {x y z w : A.carrier}
    {motive : (z ⊗ w ⟶ x ⊗ y) → Prop} (zero : motive 0)
    (basic : ∀ {j l : A.carrier} (f : z ⟶ x ⊗ j) (g : w ⟶ l) (q : j ⊗ l ⟶ y),
      motive ((f ⊗ₘ g) ≫ (α_ x j l).hom ≫ x ◁ q))
    (add : ∀ φ ψ, motive φ → motive ψ → motive (φ + ψ)) (r : z ⊗ w ⟶ x ⊗ y) : motive r := by
  classical
  obtain ⟨c, hc⟩ := exists_lift_square adjm adjd (leftSquare K x)
    (transposedMate_comp_mate_left K adjm adjd h x) (P := V.box.pure z w) (y := y)
    ((K.μ z w).inv ≫ r ≫ (K.μ x y).hom)
  obtain ⟨n, j, pr, sc, hps⟩ := V.box.generates_pure (Δ.functor.obj y)
  let q : ∀ i, (j i).1 ⊗ (j i).2 ⟶ y := fun i =>
    (K.μ (j i).1 (j i).2).hom ≫ K.m.functor.map (sc i) ≫ adjm.counit.app y
  let d : ∀ i, V.box.pure z w ⟶ V.box.pure (x ⊗ (j i).1) (j i).2 := fun i =>
    c ≫ (leftAct K x).map (pr i) ≫ (leftActPure K x (j i).1 (j i).2).hom
  have key : ∀ i, K.m.functor.map (c ≫ (leftAct K x).map (pr i ≫ sc i)) ≫
      (leftSquare K x).hom.app (Δ.functor.obj y) ≫ (fixLeft K.m x).map (adjm.counit.app y) =
      K.m.functor.map (d i) ≫ (K.μ (x ⊗ (j i).1) (j i).2).inv ≫
        ((α_ x (j i).1 (j i).2).hom ≫ x ◁ q i) ≫ (K.μ x y).hom := by
    intro i
    have hn := (leftSquare K x).hom.naturality (sc i)
    have hl := congrArg Iso.hom (leftSquare_app K x (j i).1 (j i).2)
    simp only [Iso.app_hom] at hl
    simp only [Functor.comp_map, Functor.comp_obj] at hn
    simp only [Functor.map_comp, Category.assoc, d]
    rw [reassoc_of% hn, ← Functor.map_comp, hl]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, pureIso, Iso.refl_hom]
    change _ ≫ _ ≫ (_ ≫ _) ≫ K.mulMap (𝟙 x) (K.m.functor.map (sc i) ≫ adjm.counit.app y) = _
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (K.m.functor.map_comp _ _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)))
    change (K.μ x ((j i).1 ⊗ (j i).2)).hom ≫ K.mulMap (𝟙 x) (K.μ (j i).1 (j i).2).hom ≫
      K.mulMap (𝟙 x) (K.m.functor.map (sc i) ≫ adjm.counit.app y) = x ◁ q i ≫ (K.μ x y).hom
    rw [← id_tensorHom, ← reassoc_of% K.μ_natural, ← K.μ_natural]
    simp only [q, id_tensorHom]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    rfl
  have hr : r = ∑ i, (K.μ z w).hom ≫ K.m.functor.map (d i) ≫
      (K.μ (x ⊗ (j i).1) (j i).2).inv ≫ (α_ x (j i).1 (j i).2).hom ≫ x ◁ q i := by
    rw [← cancel_epi (K.μ z w).inv, ← cancel_mono (K.μ x y).hom, Category.assoc]
    refine hc.symm.trans ?_
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
      Iso.inv_hom_id_assoc]
    calc K.m.functor.map c ≫ (leftSquare K x).hom.app _ ≫ (fixLeft K.m x).map _
        = ∑ i, K.m.functor.map (c ≫ (leftAct K x).map (pr i ≫ sc i)) ≫
            (leftSquare K x).hom.app (Δ.functor.obj y) ≫
              (fixLeft K.m x).map (adjm.counit.app y) := by
          rw [← Preadditive.sum_comp, ← K.m.functor.map_sum, ← Preadditive.comp_sum,
            ← (leftAct K x).map_sum, hps, CategoryTheory.Functor.map_id, Category.comp_id]
      _ = _ := Finset.sum_congr rfl fun i _ => (key i).trans (by simp only [Category.assoc]; rfl)
  rw [hr]
  refine Finset.sum_induction _ motive add zero fun i _ => ?_
  generalize d i = di
  induction di using V.box.pure_induction with
  | zero => simpa using zero
  | pure f g =>
    have h1 := (K.μ_natural f g).symm
    rw [reassoc_of% h1, Iso.hom_inv_id_assoc]
    exact basic f g (q i)
  | add φ ψ hφ hψ =>
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    exact add _ _ hφ hψ

variable [MonoidalPreadditive A.carrier]

include K adjm adjd in
/-- The left Frobeniusator being invertible gives every object a right dual. -/
theorem exists_rightDual [IsAlgClosed k] [MonoidalLinear k A.carrier]
    (h : frobLeftInvOf K adjd ≫ frobLeft K adjm = 𝟙 _) (b : A.carrier) :
    ∃ b' : A.carrier, Nonempty (ExactPairing b b') := by
  obtain ⟨_, _⟩ := ModularObjectOfCategory.isFiniteAbelian_and_isSemisimple_carrier A
  let _ := TensorCat.IsLocallyFinite.toAbelian k A.carrier
  let P : (𝟙_ A.carrier ⊗ b ⟶ b ⊗ 𝟙_ A.carrier) → Prop := fun r =>
    ∃ (j : A.carrier) (c : 𝟙_ A.carrier ⟶ b ⊗ j) (e : j ⊗ b ⟶ 𝟙_ A.carrier),
      c ▷ b ≫ (α_ b j b).hom ≫ b ◁ e = r
  obtain ⟨j, c, e, he⟩ : P ((λ_ b).hom ≫ (ρ_ b).inv) := by
    refine lift_induction K adjm adjd h (motive := P) ⟨b, 0, 0, by simp⟩
      (fun {j l} f g q => ⟨j, f, j ◁ g ≫ q, ?_⟩) ?_ _
    · rw [tensorHom_def', Category.assoc, MonoidalCategory.whiskerLeft_comp,
        ← associator_naturality_right_assoc]
      simp only [← Category.assoc]
      rw [← whisker_exchange]
    · rintro φ ψ ⟨j, c, e, rfl⟩ ⟨j', c', e', rfl⟩
      refine ⟨j ⊞ j', c ≫ b ◁ Limits.biprod.inl + c' ≫ b ◁ Limits.biprod.inr,
        Limits.biprod.fst ▷ b ≫ e + Limits.biprod.snd ▷ b ≫ e', ?_⟩
      simp only [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
        Preadditive.add_comp, Preadditive.comp_add, comp_whiskerRight,
        MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ← associator_naturality_middle_assoc]
      simp [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight]
  exact exists_exactPairing_of_zigzag c e he

end CategoryOfModularObject

end BordismPresentation
