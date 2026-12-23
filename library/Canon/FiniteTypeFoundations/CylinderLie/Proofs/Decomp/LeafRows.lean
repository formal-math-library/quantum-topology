/-
One arc of a row of clasped arcs by itself.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Plat

/-!
# One arc of a clasped row

Arcs with a morphism of their first legs, clasped with further arcs, are seen as: the first legs
of the other arcs are born with the other further arcs and die at the end, and the arc at the
place `i` runs through the morphism by itself, is clasped, and its further arc then passes to its
place.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.rowMap`: a clasped row beside an object.
* `FiniteTypeFoundations.LinkedRings.passLeaf`, `insArc`: the passes of one arc.

## Main results

* `FiniteTypeFoundations.LinkedRings.exists_rowMap_isolate`: the arc at a place by itself.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- A row of arcs with `f` on an object and their first legs, clasped. -/
def rowMap (X : C) (n : ℕ)
    (f : X ⊗ prodList (List.replicate n s) ⟶ X ⊗ prodList (List.replicate n s)) :
    X ⟶ X ⊗ arcsObj s s' n :=
  (ρ_ X).inv ≫ X ◁ cupsMany η n ≫ legsMap s s' n f ≫ X ◁ claspMany η ev n

/-- Clasped arcs are such a row beside the unit. -/
theorem clasped_eq_rowMap (n : ℕ)
    (h : prodList (List.replicate n s) ⟶ prodList (List.replicate n s)) :
    clasped η ev n h = rowMap η ev (𝟙_ C) n (𝟙_ C ◁ h) ≫ (λ_ (arcsObj s s' n)).hom := by
  simp only [clasped, rowMap]
  monoidal

/-- An arc passes one object over and the next one under. -/
def passLeaf (s s' D E : C) : (s ⊗ s') ⊗ (D ⊗ E) ⟶ (D ⊗ E) ⊗ (s ⊗ s') :=
  (α_ _ D E).inv ≫ (β_ (s ⊗ s') D).hom ▷ E ≫ (α_ D _ E).hom ≫ D ◁ (β_ E (s ⊗ s')).inv ≫
    (α_ D E _).inv

/-- An arc passes to the place `i` of a row, under those before it. -/
def insArc (s s' : C) : ∀ {n : ℕ}, Fin (n + 1) →
    ((s ⊗ s') ⊗ arcsObj s s' n ⟶ arcsObj s s' (n + 1))
  | _, ⟨0, _⟩ => 𝟙 _
  | n + 1, ⟨i + 1, h⟩ =>
    show (s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' n) ⟶ (s ⊗ s') ⊗ arcsObj s s' (n + 1) from
    (α_ _ _ _).inv ≫ (β_ (s ⊗ s') (s ⊗ s')).inv ▷ arcsObj s s' n ≫ (α_ _ _ _).hom ≫
      (s ⊗ s') ◁ insArc s s' (⟨i, by omega⟩ : Fin (n + 1))

/-- An arc which has passed to its place meets its cap. -/
theorem insArc_capsList : ∀ {n : ℕ} (i : Fin (n + 1)) (κ : Fin (n + 1) → (s ⊗ s' ⟶ 𝟙_ C)),
    insArc s s' i ≫ capsList κ = (κ i ⊗ₘ capsList fun j => κ (i.succAbove j)) ≫ (λ_ _).hom
  | n, ⟨0, h⟩, κ => by
    rw [show insArc s s' (⟨0, h⟩ : Fin (n + 1)) = 𝟙 ((s ⊗ s') ⊗ arcsObj s s' n) by
      cases n <;> rfl]
    show 𝟙 ((s ⊗ s') ⊗ arcsObj s s' n) ≫
        (κ 0 ⊗ₘ capsList fun j => κ j.succ) ≫ (λ_ (𝟙_ C)).hom =
      (κ 0 ⊗ₘ capsList fun j => κ ((0 : Fin (n + 1)).succAbove j)) ≫ (λ_ (𝟙_ C)).hom
    simp
  | n + 1, ⟨i + 1, h⟩, κ => by
    have hi' : i < n + 1 := by omega
    obtain ⟨J, hJ⟩ : ∃ J : (s ⊗ s') ⊗ arcsObj s s' n ⟶ arcsObj s s' (n + 1),
        J = insArc s s' (⟨i, hi'⟩ : Fin (n + 1)) := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = capsList fun j : Fin (n + 1) => κ j.succ := ⟨_, rfl⟩
    obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = capsList fun j : Fin n =>
        κ ((⟨i, hi'⟩ : Fin (n + 1)).succAbove j).succ := ⟨_, rfl⟩
    have ih : J ≫ K = (κ ⟨i + 1, h⟩ ⊗ₘ K₂) ≫ (λ_ (𝟙_ C)).hom := by
      subst hJ hK hK₂
      exact insArc_capsList (⟨i, hi'⟩ : Fin (n + 1)) fun j => κ j.succ
    have hsa : ∀ j : Fin n, (⟨i + 1, h⟩ : Fin (n + 1 + 1)).succAbove j.succ =
        ((⟨i, hi'⟩ : Fin (n + 1)).succAbove j).succ := fun j =>
      Fin.succ_succAbove_succ (⟨i, hi'⟩ : Fin (n + 1)) j
    have h0 : (⟨i + 1, h⟩ : Fin (n + 1 + 1)).succAbove 0 = 0 :=
      Fin.succ_succAbove_zero (⟨i, hi'⟩ : Fin (n + 1))
    have hb : (β_ (s ⊗ s') (s ⊗ s')).inv ≫ (κ 0 ⊗ₘ κ ⟨i + 1, h⟩) =
        (κ ⟨i + 1, h⟩ ⊗ₘ κ 0) := by
      rw [← cancel_epi (β_ (s ⊗ s') (s ⊗ s')).hom, Iso.hom_inv_id_assoc,
        ← BraidedCategory.braiding_naturality]
      simp [← unitors_equal]
    show ((α_ _ _ _).inv ≫ (β_ (s ⊗ s') (s ⊗ s')).inv ▷ arcsObj s s' n ≫ (α_ _ _ _).hom ≫
      (s ⊗ s') ◁ insArc s s' (⟨i, hi'⟩ : Fin (n + 1))) ≫
        (κ 0 ⊗ₘ capsList fun j => κ j.succ) ≫ (λ_ (𝟙_ C)).hom =
      (κ ⟨i + 1, h⟩ ⊗ₘ
        ((κ ((⟨i + 1, h⟩ : Fin (n + 1 + 1)).succAbove 0) ⊗ₘ
          capsList fun j => κ ((⟨i + 1, h⟩ : Fin (n + 1 + 1)).succAbove j.succ)) ≫
            (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom
    simp only [h0, hsa, ← hK₂, ← hK, ← hJ, Category.assoc]
    calc _ = (α_ _ _ _).inv ≫ (β_ (s ⊗ s') (s ⊗ s')).inv ▷ arcsObj s s' n ≫ (α_ _ _ _).hom ≫
          (κ 0 ⊗ₘ J ≫ K) ≫ (λ_ (𝟙_ C)).hom := by
          rw [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]
      _ = 𝟙 _ ⊗≫ ((β_ (s ⊗ s') (s ⊗ s')).inv ≫ (κ 0 ⊗ₘ κ ⟨i + 1, h⟩)) ▷ arcsObj s s' n ⊗≫
          K₂ := by
          rw [ih]; simp only [MonoidalCategory.tensorHom_def]; monoidal
      _ = _ := by
          rw [hb]; simp only [MonoidalCategory.tensorHom_def]; monoidal

/-- The clasped arc is born on the partner leg. -/
private def bornOn : s' ⟶ s' ⊗ (s ⊗ s') :=
  (ρ_ s').inv ≫ s' ◁ η ≫ (α_ s' s s').inv ≫ Pivotal.monodromy s' s ▷ s' ≫ (α_ s' s s').hom

private theorem claspArcs_bornOn :
    claspArcs η ev = 𝟙 _ ⊗≫ s ◁ bornOn η ⊗≫ ev ▷ (s ⊗ s') ≫ (λ_ (s ⊗ s')).hom := by
  simp only [claspArcs, bornOn]
  monoidal

/-- The partner leg with its clasped arc returns past others. -/
private def bornPast (A : C) : A ⊗ s' ⟶ s' ⊗ ((s ⊗ s') ⊗ A) :=
  A ◁ bornOn η ≫ (β_ (s' ⊗ (s ⊗ s')) A).inv ≫ (α_ s' (s ⊗ s') A).hom

private theorem returnArc (A : C) :
    s ◁ (β_ s' A).inv ⊗≫ claspArcs η ev ▷ A =
      s ◁ bornPast η A ⊗≫ ev ▷ ((s ⊗ s') ⊗ A) ⊗≫ 𝟙 ((s ⊗ s') ⊗ A) := by
  have h : (β_ s' A).inv ≫ bornOn η ▷ A = A ◁ bornOn η ≫ (β_ (s' ⊗ (s ⊗ s')) A).inv :=
    (BraidedCategory.braiding_inv_naturality_right A (bornOn η)).symm
  calc _ = 𝟙 _ ⊗≫ s ◁ ((β_ s' A).inv ≫ bornOn η ▷ A) ⊗≫ ev ▷ ((s ⊗ s') ⊗ A) ⊗≫
        𝟙 ((s ⊗ s') ⊗ A) := by
        rw [claspArcs_bornOn]; monoidal
    _ = _ := by rw [h]; simp only [bornPast]; monoidal

/-- One more arc. -/
theorem rowMap_succ (X : C) (n : ℕ)
    (f : X ⊗ prodList (List.replicate (n + 1) s) ⟶ X ⊗ prodList (List.replicate (n + 1) s)) :
    rowMap η ev X (n + 1) f = ((ρ_ X).inv ≫ X ◁ η) ⊗≫
      rowMap η ev (X ⊗ s) n ((α_ X s (prodList (List.replicate n s))).hom ≫ f ≫
        (α_ X s (prodList (List.replicate n s))).inv) ▷ s' ⊗≫
      X ◁ s ◁ (β_ s' (arcsObj s s' n)).inv ⊗≫ X ◁ (claspArcs η ev ▷ arcsObj s s' n) ⊗≫
        𝟙 (X ⊗ ((s ⊗ s') ⊗ arcsObj s s' n)) := by
  have h₁ : s' ◁ cupsMany η n ≫ (β_ s' (arcsObj s s' n)).hom =
      (ρ_ s').hom ≫ (λ_ s').inv ≫ cupsMany η n ▷ s' := by
    rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
    simp
  have h₂ : (β_ s' (arcsObj s s' n)).inv ≫ s' ◁ claspMany η ev n =
      claspMany η ev n ▷ s' ≫ (β_ s' (arcsObj s s' n)).inv :=
    (BraidedCategory.braiding_inv_naturality_left (claspMany η ev n) s').symm
  generalize hu : legsMap s s' n ((α_ X s (prodList (List.replicate n s))).hom ≫ f ≫
    (α_ X s (prodList (List.replicate n s))).inv) = u
  refine Eq.trans (b := ((ρ_ X).inv ≫ X ◁ η) ⊗≫
      (X ⊗ s) ◁ (s' ◁ cupsMany η n ≫ (β_ s' (arcsObj s s' n)).hom) ⊗≫
      u ▷ s' ⊗≫ X ◁ s ◁ ((β_ s' (arcsObj s s' n)).inv ≫ s' ◁ claspMany η ev n) ⊗≫
      X ◁ (claspArcs η ev ▷ arcsObj s s' n) ⊗≫
        𝟙 (X ⊗ ((s ⊗ s') ⊗ arcsObj s s' n))) ?_ ?_
  · subst hu
    show (ρ_ X).inv ≫ X ◁ ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η n)) ≫
      (X ◁ ((α_ s s' (arcsObj s s' n)).hom ≫ s ◁ (β_ s' (arcsObj s s' n)).hom) ⊗≫
        legsMap s s' n ((α_ X s (prodList (List.replicate n s))).hom ≫ f ≫
          (α_ X s (prodList (List.replicate n s))).inv) ▷ s' ⊗≫
        X ◁ (s ◁ (β_ s' (arcsObj s s' n)).inv ≫ (α_ s s' (arcsObj s s' n)).inv)) ≫
      X ◁ (claspArcs η ev ⊗ₘ claspMany η ev n) = _
    rw [MonoidalCategory.tensorHom_def η, MonoidalCategory.tensorHom_def' (claspArcs η ev)]
    monoidal
  · rw [h₁, h₂]
    subst hu
    simp only [rowMap]
    monoidal

/-- All arcs: their first legs are born with the further arcs and die at the end. -/
theorem exists_rowMap_global : ∀ n : ℕ, ∃ (D : C)
    (a : 𝟙_ C ⟶ prodList (List.replicate n s) ⊗ (D ⊗ arcsObj s s' n))
    (δ : prodList (List.replicate n s) ⊗ D ⟶ 𝟙_ C),
    ∀ (X : C) (f : X ⊗ prodList (List.replicate n s) ⟶ X ⊗ prodList (List.replicate n s)),
      rowMap η ev X n f = ((ρ_ X).inv ≫ X ◁ a) ⊗≫ f ▷ (D ⊗ arcsObj s s' n) ⊗≫
        X ◁ (δ ▷ arcsObj s s' n) ⊗≫ 𝟙 (X ⊗ arcsObj s s' n)
  | 0 => by
    refine ⟨𝟙_ C, show 𝟙_ C ⟶ 𝟙_ C ⊗ (𝟙_ C ⊗ 𝟙_ C) from
      (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv,
      show 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C from (λ_ (𝟙_ C)).hom, fun X f => ?_⟩
    show (ρ_ X).inv ≫ X ◁ 𝟙 (𝟙_ C) ≫ f ≫ X ◁ 𝟙 (𝟙_ C) = _
    change X ⊗ 𝟙_ C ⟶ X ⊗ 𝟙_ C at f
    simp only [arcsObj, List.replicate, prodList]
    monoidal
  | n + 1 => by
    obtain ⟨D, a, δ, h⟩ := exists_rowMap_global n
    let S := prodList (List.replicate n s)
    let A := arcsObj s s' n
    refine ⟨D ⊗ s', η ⊗≫ s ◁ (a ▷ s') ⊗≫ ((s ⊗ S) ⊗ D) ◁ bornPast η A ⊗≫
        𝟙 ((s ⊗ S) ⊗ ((D ⊗ s') ⊗ ((s ⊗ s') ⊗ A))),
      𝟙 ((s ⊗ S) ⊗ (D ⊗ s')) ⊗≫ s ◁ (δ ▷ s') ⊗≫ ev, fun X f => ?_⟩
    have hret : ∀ {W : C} (g : W ⟶ X ⊗ (s ⊗ (A ⊗ s'))),
        g ⊗≫ X ◁ s ◁ (β_ s' A).inv ⊗≫ X ◁ (claspArcs η ev ▷ A) ⊗≫ 𝟙 (X ⊗ ((s ⊗ s') ⊗ A)) =
        g ⊗≫ X ◁ s ◁ bornPast η A ⊗≫ X ◁ (ev ▷ ((s ⊗ s') ⊗ A)) ⊗≫
          𝟙 (X ⊗ ((s ⊗ s') ⊗ A)) := fun g => by
      calc _ = g ⊗≫ X ◁ (s ◁ (β_ s' A).inv ⊗≫ claspArcs η ev ▷ A) ⊗≫
            𝟙 (X ⊗ ((s ⊗ s') ⊗ A)) := by monoidal
        _ = _ := by rw [returnArc]; monoidal
    rw [rowMap_succ, h]
    generalize hf' : (α_ X s (prodList (List.replicate n s))).hom ≫ f ≫
      (α_ X s (prodList (List.replicate n s))).inv = f'
    calc _ = ((ρ_ X).inv ≫ X ◁ η ⊗≫ (X ⊗ s) ◁ (a ▷ s') ⊗≫ f' ▷ (D ⊗ A) ▷ s' ⊗≫
          X ◁ s ◁ δ ▷ (A ⊗ s') ⊗≫ 𝟙 (X ⊗ (s ⊗ (A ⊗ s')))) ⊗≫
          X ◁ s ◁ (β_ s' A).inv ⊗≫ X ◁ (claspArcs η ev ▷ A) ⊗≫
            𝟙 (X ⊗ ((s ⊗ s') ⊗ A)) := by monoidal
      _ = (ρ_ X).inv ≫ X ◁ η ⊗≫ (X ⊗ s) ◁ (a ▷ s') ⊗≫ f' ▷ (D ⊗ (A ⊗ s')) ⊗≫
          X ◁ s ◁ (δ ▷ (A ⊗ s') ≫ 𝟙_ C ◁ bornPast η A) ⊗≫
            X ◁ (ev ▷ ((s ⊗ s') ⊗ A)) ⊗≫ 𝟙 (X ⊗ ((s ⊗ s') ⊗ A)) := by
        rw [hret]; monoidal
      _ = (ρ_ X).inv ≫ X ◁ η ⊗≫ (X ⊗ s) ◁ (a ▷ s') ⊗≫
          (f' ▷ (D ⊗ (A ⊗ s')) ≫ ((X ⊗ s) ⊗ S) ◁ (D ◁ bornPast η A)) ⊗≫
          X ◁ s ◁ δ ▷ (s' ⊗ ((s ⊗ s') ⊗ A)) ⊗≫
            X ◁ (ev ▷ ((s ⊗ s') ⊗ A)) ⊗≫ 𝟙 (X ⊗ ((s ⊗ s') ⊗ A)) := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by
        rw [← whisker_exchange, ← hf']
        simp only [S, A, arcsObj, List.replicate_succ, prodList]
        monoidal

/-- A first band clasped negatively with the others. -/
theorem exists_crossTo_clasp (a : C) : ∀ V : List C, ∃ w,
    crossTo w (a :: V) = ⟨a :: V, clasp false a (prodList V)⟩
  | [] => ⟨[], Sigma.ext rfl (heq_of_eq (by
      show 𝟙 (a ⊗ 𝟙_ C) = (β_ (𝟙_ C) a).inv ≫ (β_ a (𝟙_ C)).inv
      simp))⟩
  | b :: V => by
    obtain ⟨w, hw⟩ := exists_crossTo_clasp a V
    refine ⟨(0, false) :: (shiftBy [b].length w ++ [(0, false)]), ?_⟩
    show afterTo (crossList false 0 (a :: b :: V))
      (crossTo (shiftBy [b].length w ++ [(0, false)]) ([b] ++ a :: V)) = _
    rw [crossTo_append]
    have h := (crossTo_shiftBy [b] w (a :: V)).trans (congrArg (preTo [b]) hw)
    have k := congrArg (fun y : Σ M : List C, prodList (b :: a :: V) ⟶ prodList M =>
      afterTo (crossList false 0 (a :: b :: V))
        (afterTo y.2 (crossTo [(0, false)] y.1))) h
    refine k.trans (Sigma.ext rfl (heq_of_eq ?_))
    show ((α_ a b (prodList V)).inv ≫ (β_ b a).inv ▷ prodList V ≫ (α_ b a (prodList V)).hom) ≫
        ((b ◁ (λ_ (a ⊗ prodList V)).inv ≫ (α_ b (𝟙_ C) (a ⊗ prodList V)).inv) ≫
          (b ⊗ 𝟙_ C) ◁ clasp false a (prodList V) ≫
            ((α_ b (𝟙_ C) (a ⊗ prodList V)).hom ≫ b ◁ (λ_ (a ⊗ prodList V)).hom)) ≫
          ((α_ b a (prodList V)).inv ≫ (β_ a b).inv ▷ prodList V ≫ (α_ a b (prodList V)).hom) ≫
            𝟙 (a ⊗ (b ⊗ prodList V)) = clasp false a (b ⊗ prodList V)
    simp only [clasp, BraidedCategory.braiding_tensor_left_inv,
      BraidedCategory.braiding_tensor_right_inv]
    monoidal

/-- **The arc at the place `i` by itself.** -/
theorem exists_rowMap_isolate : ∀ {n : ℕ} (i : Fin (n + 1)), ∃ (D E : C)
    (a : 𝟙_ C ⟶ prodList (List.replicate n s) ⊗ ((D ⊗ E) ⊗ arcsObj s s' n))
    (δ : prodList (List.replicate n s) ⊗ (D ⊗ E) ⟶ 𝟙_ C)
    (κ : prodList (List.replicate n s) ⊗ s ≅ prodList (List.replicate (n + 1) s))
    (w : List (ℕ × Bool)),
    crossTo w (List.replicate (n + 1) s) = ⟨List.replicate (n + 1) s,
      (β_ (prodList (List.replicate n s)) s).inv ≫ κ.hom⟩ ∧
    ∀ (X : C) (f : X ⊗ prodList (List.replicate (n + 1) s) ⟶
        X ⊗ prodList (List.replicate (n + 1) s)),
      rowMap η ev X (n + 1) f = ((ρ_ X).inv ≫ X ◁ a) ⊗≫
        (X ⊗ prodList (List.replicate n s)) ◁ (η ▷ ((D ⊗ E) ⊗ arcsObj s s' n)) ⊗≫
        (X ◁ κ.hom ≫ f ≫ X ◁ κ.inv) ▷ (s' ⊗ ((D ⊗ E) ⊗ arcsObj s s' n)) ⊗≫
        (X ⊗ prodList (List.replicate n s)) ◁
          (claspArcs η ev ▷ ((D ⊗ E) ⊗ arcsObj s s' n)) ⊗≫
        (X ⊗ prodList (List.replicate n s)) ◁ (passLeaf s s' D E ▷ arcsObj s s' n) ⊗≫
        X ◁ (δ ▷ ((s ⊗ s') ⊗ arcsObj s s' n)) ⊗≫ X ◁ insArc s s' i
  | n, ⟨0, h0⟩ => by
    obtain ⟨D, a, δ, h⟩ := exists_rowMap_global η ev n
    obtain ⟨w, hw⟩ := exists_crossTo_clasp s (List.replicate n s)
    let S := prodList (List.replicate n s)
    let A := arcsObj s s' n
    refine ⟨D, 𝟙_ C, a ⊗≫ 𝟙 _, 𝟙 _ ⊗≫ δ, (β_ s S).symm, w, ?_, fun X f => ?_⟩
    · exact hw
    -- the tail
    have hδ : S ◁ (β_ (s ⊗ s') D).hom ⊗≫ δ ▷ (s ⊗ s') =
        (𝟙 (S ⊗ ((s ⊗ s') ⊗ D)) ⊗≫ (β_ (s ⊗ s') S).inv ▷ D ⊗≫ (s ⊗ s') ◁ δ) ⊗≫
          𝟙 (𝟙_ C ⊗ (s ⊗ s')) := by
      have hn : (s ⊗ s') ◁ δ ≫ (β_ (s ⊗ s') (𝟙_ C)).hom =
          (β_ (s ⊗ s') (S ⊗ D)).hom ≫ δ ▷ (s ⊗ s') :=
        BraidedCategory.braiding_naturality_right _ δ
      symm
      calc _ = 𝟙 _ ⊗≫ (β_ (s ⊗ s') S).inv ▷ D ⊗≫
            ((s ⊗ s') ◁ δ ≫ (β_ (s ⊗ s') (𝟙_ C)).hom) ⊗≫ 𝟙 _ := by
            rw [braiding_tensorUnit_right]; monoidal
        _ = 𝟙 _ ⊗≫ ((β_ (s ⊗ s') S).inv ≫ (β_ (s ⊗ s') S).hom) ▷ D ⊗≫
            S ◁ (β_ (s ⊗ s') D).hom ⊗≫ δ ▷ (s ⊗ s') := by
            rw [hn, BraidedCategory.braiding_tensor_right_hom]; monoidal
        _ = _ := by rw [Iso.inv_hom_id]; monoidal
    have hback : (β_ s S).hom ▷ s' ⊗≫ S ◁ claspArcs η ev ⊗≫ (β_ (s ⊗ s') S).inv =
        𝟙 _ ⊗≫ s ◁ (β_ s' S).inv ⊗≫ claspArcs η ev ▷ S ⊗≫ 𝟙 ((s ⊗ s') ⊗ S) := by
      calc _ = (β_ s S).hom ▷ s' ⊗≫ (S ◁ claspArcs η ev ≫ (β_ (s ⊗ s') S).inv) := by monoidal
        _ = 𝟙 _ ⊗≫ ((β_ s S).hom ≫ (β_ s S).inv) ▷ s' ⊗≫ s ◁ (β_ s' S).inv ⊗≫
            claspArcs η ev ▷ S ⊗≫ 𝟙 ((s ⊗ s') ⊗ S) := by
            rw [BraidedCategory.braiding_inv_naturality_right,
              BraidedCategory.braiding_tensor_left_inv]
            monoidal
        _ = _ := by rw [Iso.hom_inv_id]; monoidal
    have hleft : s ◁ δ ▷ (A ⊗ s') ⊗≫ s ◁ (β_ s' A).inv ⊗≫ claspArcs η ev ▷ A =
        𝟙 _ ⊗≫ (s ⊗ S) ◁ (β_ s' (D ⊗ A)).inv ⊗≫ s ◁ (β_ s' S).inv ▷ (D ⊗ A) ⊗≫
          claspArcs η ev ▷ (S ⊗ (D ⊗ A)) ⊗≫ (s ⊗ s') ◁ δ ▷ A ⊗≫ 𝟙 ((s ⊗ s') ⊗ A) := by
      have hn : δ ▷ A ▷ s' ≫ (β_ s' (𝟙_ C ⊗ A)).inv =
          (β_ s' ((S ⊗ D) ⊗ A)).inv ≫ s' ◁ (δ ▷ A) :=
        BraidedCategory.braiding_inv_naturality_left (δ ▷ A) s'
      calc _ = 𝟙 _ ⊗≫ s ◁ (δ ▷ A ▷ s' ≫ (β_ s' (𝟙_ C ⊗ A)).inv) ⊗≫
            claspArcs η ev ▷ A ⊗≫ 𝟙 _ := by
            rw [BraidedCategory.braiding_tensor_right_inv s' (𝟙_ C) A,
              braiding_inv_tensorUnit_right]
            monoidal
        _ = 𝟙 _ ⊗≫ (s ⊗ S) ◁ (β_ s' (D ⊗ A)).inv ⊗≫ s ◁ (β_ s' S).inv ▷ (D ⊗ A) ⊗≫
            ((s ⊗ s') ◁ (δ ▷ A) ≫ claspArcs η ev ▷ (𝟙_ C ⊗ A)) ⊗≫ 𝟙 _ := by
            rw [hn]
            simp only [BraidedCategory.braiding_tensor_right_inv]
            monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    -- the head
    have hhead : η ⊗≫ s ◁ (a ▷ s') ⊗≫ (s ⊗ S) ◁ (β_ s' (D ⊗ A)).inv =
        a ⊗≫ S ◁ η ▷ (D ⊗ A) ⊗≫ (β_ s S).inv ▷ (s' ⊗ (D ⊗ A)) ⊗≫
          𝟙 ((s ⊗ S) ⊗ (s' ⊗ (D ⊗ A))) := by
      have ha : a ▷ s' = (λ_ s').hom ≫ (ρ_ s').inv ≫ s' ◁ a ≫
          (β_ s' (S ⊗ (D ⊗ A))).hom := by
        rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        simp
      have hη : S ◁ η ⊗≫ (β_ s S).inv ▷ s' =
          (ρ_ S).hom ≫ (λ_ S).inv ≫ η ▷ S ⊗≫ s ◁ (β_ s' S).hom ⊗≫ 𝟙 ((s ⊗ S) ⊗ s') := by
        have hn : η ▷ S ≫ (β_ (s ⊗ s') S).hom = (β_ (𝟙_ C) S).hom ≫ S ◁ η :=
          BraidedCategory.braiding_naturality_left η S
        rw [braiding_tensorUnit_left] at hn
        calc _ = 𝟙 _ ⊗≫ ((λ_ S).hom ≫ (ρ_ S).inv ≫ S ◁ η) ⊗≫ (β_ s S).inv ▷ s' := by monoidal
          _ = 𝟙 _ ⊗≫ η ▷ S ⊗≫ s ◁ (β_ s' S).hom ⊗≫
              ((β_ s S).hom ≫ (β_ s S).inv) ▷ s' ⊗≫ 𝟙 _ := by
              rw [show (λ_ S).hom ≫ (ρ_ S).inv ≫ S ◁ η =
                η ▷ S ≫ (β_ (s ⊗ s') S).hom by rw [hn]; simp,
                BraidedCategory.braiding_tensor_left_hom]
              monoidal
          _ = _ := by rw [Iso.hom_inv_id]; monoidal
      symm
      calc _ = a ⊗≫ (S ◁ η ⊗≫ (β_ s S).inv ▷ s') ▷ (D ⊗ A) ⊗≫
            𝟙 ((s ⊗ S) ⊗ (s' ⊗ (D ⊗ A))) := by monoidal
        _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ a ≫ η ▷ (S ⊗ (D ⊗ A))) ⊗≫ s ◁ (β_ s' S).hom ▷ (D ⊗ A) ⊗≫
            𝟙 ((s ⊗ S) ⊗ (s' ⊗ (D ⊗ A))) := by rw [hη]; monoidal
        _ = 𝟙 _ ⊗≫ η ▷ 𝟙_ C ⊗≫ s ◁ (s' ◁ a) ⊗≫ s ◁ (β_ s' S).hom ▷ (D ⊗ A) ⊗≫
            (s ⊗ S) ◁ ((β_ s' (D ⊗ A)).hom ≫ (β_ s' (D ⊗ A)).inv) ⊗≫
            𝟙 ((s ⊗ S) ⊗ (s' ⊗ (D ⊗ A))) := by
            rw [whisker_exchange, Iso.hom_inv_id]; monoidal
        _ = _ := by
            rw [ha, BraidedCategory.braiding_tensor_right_hom s' S (D ⊗ A)]
            monoidal
    rw [rowMap_succ, h]
    generalize hf' : (α_ X s (prodList (List.replicate n s))).hom ≫ f ≫
      (α_ X s (prodList (List.replicate n s))).inv = f'
    calc _ = (ρ_ X).inv ≫ X ◁ η ⊗≫ (X ⊗ s) ◁ (a ▷ s') ⊗≫ f' ▷ ((D ⊗ A) ⊗ s') ⊗≫
          X ◁ (s ◁ δ ▷ (A ⊗ s') ⊗≫ s ◁ (β_ s' A).inv ⊗≫ claspArcs η ev ▷ A) ⊗≫
            𝟙 (X ⊗ ((s ⊗ s') ⊗ A)) := by monoidal
      _ = (ρ_ X).inv ≫ X ◁ η ⊗≫ (X ⊗ s) ◁ (a ▷ s') ⊗≫
          (f' ▷ ((D ⊗ A) ⊗ s') ≫ ((X ⊗ s) ⊗ S) ◁ (β_ s' (D ⊗ A)).inv) ⊗≫
          X ◁ s ◁ (β_ s' S).inv ▷ (D ⊗ A) ⊗≫
          X ◁ claspArcs η ev ▷ (S ⊗ (D ⊗ A)) ⊗≫ X ◁ (s ⊗ s') ◁ δ ▷ A ⊗≫
            𝟙 (X ⊗ ((s ⊗ s') ⊗ A)) := by
        rw [hleft]; monoidal
      _ = (ρ_ X).inv ≫ X ◁ (η ⊗≫ s ◁ (a ▷ s') ⊗≫ (s ⊗ S) ◁ (β_ s' (D ⊗ A)).inv) ⊗≫
          f' ▷ (s' ⊗ (D ⊗ A)) ⊗≫
          X ◁ (𝟙 ((s ⊗ S) ⊗ s') ⊗≫ s ◁ (β_ s' S).inv ⊗≫ claspArcs η ev ▷ S ⊗≫
            𝟙 ((s ⊗ s') ⊗ S)) ▷ (D ⊗ A) ⊗≫
          X ◁ (s ⊗ s') ◁ δ ▷ A ⊗≫ 𝟙 (X ⊗ ((s ⊗ s') ⊗ A)) := by
        rw [← whisker_exchange]; monoidal
      _ = (ρ_ X).inv ≫ X ◁ a ⊗≫ (X ⊗ S) ◁ η ▷ (D ⊗ A) ⊗≫
          X ◁ (β_ s S).inv ▷ (s' ⊗ (D ⊗ A)) ⊗≫ f' ▷ (s' ⊗ (D ⊗ A)) ⊗≫
          X ◁ (β_ s S).hom ▷ (s' ⊗ (D ⊗ A)) ⊗≫ (X ⊗ S) ◁ claspArcs η ev ▷ (D ⊗ A) ⊗≫
          X ◁ (𝟙 (S ⊗ ((s ⊗ s') ⊗ D)) ⊗≫ (β_ (s ⊗ s') S).inv ▷ D ⊗≫ (s ⊗ s') ◁ δ) ▷ A ⊗≫
            𝟙 (X ⊗ ((s ⊗ s') ⊗ A)) := by
        rw [hhead, ← hback]; monoidal
      _ = (ρ_ X).inv ≫ X ◁ a ⊗≫ (X ⊗ S) ◁ η ▷ (D ⊗ A) ⊗≫
          X ◁ (β_ s S).inv ▷ (s' ⊗ (D ⊗ A)) ⊗≫ f' ▷ (s' ⊗ (D ⊗ A)) ⊗≫
          X ◁ (β_ s S).hom ▷ (s' ⊗ (D ⊗ A)) ⊗≫ (X ⊗ S) ◁ claspArcs η ev ▷ (D ⊗ A) ⊗≫
          X ◁ (S ◁ (β_ (s ⊗ s') D).hom ⊗≫ δ ▷ (s ⊗ s')) ▷ A ⊗≫
            𝟙 (X ⊗ ((s ⊗ s') ⊗ A)) := by
        rw [hδ]; monoidal
      _ = _ := by
        rw [← hf']
        simp only [passLeaf, braiding_inv_tensorUnit_left, insArc, S, A, arcsObj, Iso.symm_hom,
          Iso.symm_inv, List.replicate_succ, prodList]
        monoidal
  | n + 1, ⟨i + 1, hi⟩ => by
    have hi' : i < n + 1 := by omega
    obtain ⟨D, E, a, δ, κ, w, hw, h⟩ :=
      exists_rowMap_isolate (⟨i, hi'⟩ : Fin (n + 1))
    let S := prodList (List.replicate n s)
    let A := arcsObj s s' n
    refine ⟨D, E ⊗ s',
      η ⊗≫ s ◁ (a ▷ s') ⊗≫ ((s ⊗ S) ⊗ (D ⊗ E)) ◁ bornPast η A ⊗≫
        𝟙 ((s ⊗ S) ⊗ ((D ⊗ (E ⊗ s')) ⊗ ((s ⊗ s') ⊗ A))),
      𝟙 ((s ⊗ S) ⊗ (D ⊗ (E ⊗ s'))) ⊗≫ s ◁ (δ ▷ s') ⊗≫ ev,
      α_ s S s ≪≫ whiskerLeftIso s κ, (0, false) :: shiftBy [s].length w, ?_, fun X f => ?_⟩
    · show afterTo (crossList false 0 (s :: s :: List.replicate n s))
        (crossTo (shiftBy [s].length w) ([s] ++ List.replicate (n + 1) s)) = _
      rw [crossTo_shiftBy [s] w, hw]
      refine Sigma.ext rfl (heq_of_eq ?_)
      show ((α_ s s S).inv ≫ (β_ s s).inv ▷ S ≫ (α_ s s S).hom) ≫
          ((s ◁ (λ_ _).inv ≫ (α_ s (𝟙_ C) _).inv) ≫
            (s ⊗ 𝟙_ C) ◁ ((β_ S s).inv ≫ κ.hom) ≫
              ((α_ s (𝟙_ C) _).hom ≫ s ◁ (λ_ _).hom)) =
        (β_ (s ⊗ S) s).inv ≫ (α_ s S s).hom ≫ s ◁ κ.hom
      rw [BraidedCategory.braiding_tensor_left_inv]
      monoidal
    have hins : (insArc s s' (⟨i, hi'⟩ : Fin (n + 1))) ▷ s' ≫
        (β_ s' (arcsObj s s' (n + 1))).inv =
        (β_ s' ((s ⊗ s') ⊗ A)).inv ≫ s' ◁ insArc s s' (⟨i, hi'⟩ : Fin (n + 1)) :=
      BraidedCategory.braiding_inv_naturality_left _ s'
    have htail : s ◁ δ ▷ ((s ⊗ s') ⊗ A) ▷ s' ⊗≫
        s ◁ (insArc s s' (⟨i, hi'⟩ : Fin (n + 1))) ▷ s' ⊗≫
          s ◁ (β_ s' (arcsObj s s' (n + 1))).inv ⊗≫
          claspArcs η ev ▷ arcsObj s s' (n + 1) =
        𝟙 _ ⊗≫ (((s ⊗ S) ⊗ (D ⊗ E)) ⊗ (s ⊗ s')) ◁ bornPast η A ⊗≫
          ((s ⊗ S) ⊗ (D ⊗ E)) ◁ (β_ s' (s ⊗ s')).inv ▷ ((s ⊗ s') ⊗ A) ⊗≫
          s ◁ δ ▷ (s' ⊗ (s ⊗ s') ⊗ (s ⊗ s') ⊗ A) ⊗≫
          ev ▷ ((s ⊗ s') ⊗ (s ⊗ s') ⊗ A) ⊗≫
          (β_ (s ⊗ s') (s ⊗ s')).inv ▷ A ⊗≫
            (s ⊗ s') ◁ insArc s s' (⟨i, hi'⟩ : Fin (n + 1)) := by
      generalize hI : insArc s s' (⟨i, hi'⟩ : Fin (n + 1)) = I at hins ⊢
      have hb : (β_ s' ((s ⊗ s') ⊗ A)).inv ⊗≫ bornOn η ▷ ((s ⊗ s') ⊗ A) =
          𝟙 _ ⊗≫ (s ⊗ s') ◁ bornPast η A ⊗≫ (β_ s' (s ⊗ s')).inv ▷ ((s ⊗ s') ⊗ A) ⊗≫
            s' ◁ (β_ (s ⊗ s') (s ⊗ s')).inv ▷ A ⊗≫
              𝟙 ((s' ⊗ (s ⊗ s')) ⊗ ((s ⊗ s') ⊗ A)) := by
        calc _ = (β_ s' ((s ⊗ s') ⊗ A)).inv ≫ bornOn η ▷ ((s ⊗ s') ⊗ A) := by monoidal
          _ = _ := by
            rw [← BraidedCategory.braiding_inv_naturality_right,
              BraidedCategory.braiding_tensor_right_inv]
            simp only [bornPast, BraidedCategory.braiding_tensor_left_inv]
            monoidal
      calc _ = 𝟙 _ ⊗≫ s ◁ δ ▷ (((s ⊗ s') ⊗ A) ⊗ s') ⊗≫
            s ◁ (I ▷ s' ≫ (β_ s' (arcsObj s s' (n + 1))).inv) ⊗≫
            claspArcs η ev ▷ arcsObj s s' (n + 1) := by monoidal
        _ = 𝟙 _ ⊗≫ s ◁ δ ▷ (((s ⊗ s') ⊗ A) ⊗ s') ⊗≫
            s ◁ (β_ s' ((s ⊗ s') ⊗ A)).inv ⊗≫
            ((s ⊗ s') ◁ I ≫ claspArcs η ev ▷ arcsObj s s' (n + 1)) := by
            rw [hins]; monoidal
        _ = 𝟙 _ ⊗≫ s ◁ δ ▷ (((s ⊗ s') ⊗ A) ⊗ s') ⊗≫
            s ◁ ((β_ s' ((s ⊗ s') ⊗ A)).inv ⊗≫ bornOn η ▷ ((s ⊗ s') ⊗ A)) ⊗≫
            ev ▷ ((s ⊗ s') ⊗ (s ⊗ s') ⊗ A) ⊗≫ (s ⊗ s') ◁ I := by
            rw [whisker_exchange, claspArcs_bornOn]; monoidal
        _ = 𝟙 _ ⊗≫ s ◁ (δ ▷ ((s ⊗ s') ⊗ (A ⊗ s')) ≫
              𝟙_ C ◁ ((s ⊗ s') ◁ bornPast η A ⊗≫
                (β_ s' (s ⊗ s')).inv ▷ ((s ⊗ s') ⊗ A))) ⊗≫
            ((s ⊗ s') ◁ (β_ (s ⊗ s') (s ⊗ s')).inv ▷ A ≫
              ev ▷ (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ A)) ⊗≫ (s ⊗ s') ◁ I := by
            rw [hb]; monoidal
        _ = _ := by
            rw [← whisker_exchange, whisker_exchange (f := ev)]
            monoidal
    rw [rowMap_succ, h]
    generalize hf' : (α_ X s (prodList (List.replicate (n + 1) s))).hom ≫ f ≫
      (α_ X s (prodList (List.replicate (n + 1) s))).inv = f'
    calc _ = (ρ_ X).inv ≫ X ◁ η ⊗≫ (X ⊗ s) ◁ a ▷ s' ⊗≫
          ((X ⊗ s) ⊗ S) ◁ (η ▷ ((D ⊗ E) ⊗ A)) ▷ s' ⊗≫
          ((X ⊗ s) ◁ κ.hom ≫ f' ≫ (X ⊗ s) ◁ κ.inv) ▷ ((s' ⊗ ((D ⊗ E) ⊗ A)) ⊗ s') ⊗≫
          ((X ⊗ s) ⊗ S) ◁ (claspArcs η ev ▷ ((D ⊗ E) ⊗ A)) ▷ s' ⊗≫
          ((X ⊗ s) ⊗ S) ◁ (passLeaf s s' D E ▷ A) ▷ s' ⊗≫
          X ◁ (s ◁ δ ▷ ((s ⊗ s') ⊗ A) ▷ s' ⊗≫
            s ◁ (insArc s s' (⟨i, hi'⟩ : Fin (n + 1))) ▷ s' ⊗≫
              s ◁ (β_ s' (arcsObj s s' (n + 1))).inv ⊗≫
              claspArcs η ev ▷ arcsObj s s' (n + 1)) ⊗≫
            𝟙 (X ⊗ ((s ⊗ s') ⊗ arcsObj s s' (n + 1))) := by monoidal
      _ = (ρ_ X).inv ≫ X ◁ η ⊗≫ (X ⊗ s) ◁ a ▷ s' ⊗≫
          ((X ⊗ s) ⊗ S) ◁ (η ▷ ((D ⊗ E) ⊗ (A ⊗ s'))) ⊗≫
          ((X ⊗ s) ◁ κ.hom ≫ f' ≫ (X ⊗ s) ◁ κ.inv) ▷ (s' ⊗ ((D ⊗ E) ⊗ (A ⊗ s'))) ⊗≫
          ((X ⊗ s) ⊗ S) ◁ (claspArcs η ev ▷ ((D ⊗ E) ⊗ (A ⊗ s'))) ⊗≫
          ((X ⊗ s) ⊗ S) ◁ (passLeaf s s' D E ▷ (A ⊗ s') ≫
            ((D ⊗ E) ⊗ (s ⊗ s')) ◁ bornPast η A) ⊗≫
          (X ⊗ s ⊗ S ⊗ (D ⊗ E)) ◁ (β_ s' (s ⊗ s')).inv ▷ ((s ⊗ s') ⊗ A) ⊗≫
          X ◁ s ◁ δ ▷ (s' ⊗ (s ⊗ s') ⊗ (s ⊗ s') ⊗ A) ⊗≫
          X ◁ ev ▷ ((s ⊗ s') ⊗ (s ⊗ s') ⊗ A) ⊗≫
          X ◁ ((β_ (s ⊗ s') (s ⊗ s')).inv ▷ A ⊗≫
            (s ⊗ s') ◁ insArc s s' (⟨i, hi'⟩ : Fin (n + 1))) := by
        rw [htail]; monoidal
      _ = (ρ_ X).inv ≫ X ◁ η ⊗≫ (X ⊗ s) ◁ a ▷ s' ⊗≫
          ((X ⊗ s) ⊗ S) ◁ (η ▷ ((D ⊗ E) ⊗ (A ⊗ s'))) ⊗≫
          ((X ⊗ s) ◁ κ.hom ≫ f' ≫ (X ⊗ s) ◁ κ.inv) ▷ (s' ⊗ ((D ⊗ E) ⊗ (A ⊗ s'))) ⊗≫
          ((X ⊗ s) ⊗ S) ◁ (claspArcs η ev ▷ ((D ⊗ E) ⊗ (A ⊗ s')) ≫
            (s ⊗ s') ◁ ((D ⊗ E) ◁ bornPast η A)) ⊗≫
          ((X ⊗ s) ⊗ S) ◁ passLeaf s s' D E ▷ (s' ⊗ ((s ⊗ s') ⊗ A)) ⊗≫
          (X ⊗ s ⊗ S ⊗ (D ⊗ E)) ◁ (β_ s' (s ⊗ s')).inv ▷ ((s ⊗ s') ⊗ A) ⊗≫
          X ◁ s ◁ δ ▷ (s' ⊗ (s ⊗ s') ⊗ (s ⊗ s') ⊗ A) ⊗≫
          X ◁ ev ▷ ((s ⊗ s') ⊗ (s ⊗ s') ⊗ A) ⊗≫
          X ◁ ((β_ (s ⊗ s') (s ⊗ s')).inv ▷ A ⊗≫
            (s ⊗ s') ◁ insArc s s' (⟨i, hi'⟩ : Fin (n + 1))) := by
        rw [← whisker_exchange (f := passLeaf s s' D E)]; monoidal
      _ = (ρ_ X).inv ≫ X ◁ η ⊗≫ (X ⊗ s) ◁ a ▷ s' ⊗≫
          ((X ⊗ s) ⊗ S) ◁ (η ▷ ((D ⊗ E) ⊗ (A ⊗ s'))) ⊗≫
          (((X ⊗ s) ◁ κ.hom ≫ f' ≫ (X ⊗ s) ◁ κ.inv) ▷ (s' ⊗ ((D ⊗ E) ⊗ (A ⊗ s'))) ≫
            ((X ⊗ s) ⊗ (S ⊗ s)) ◁ (s' ◁ ((D ⊗ E) ◁ bornPast η A))) ⊗≫
          ((X ⊗ s) ⊗ S) ◁ claspArcs η ev ▷ ((D ⊗ E) ⊗ (s' ⊗ ((s ⊗ s') ⊗ A))) ⊗≫
          ((X ⊗ s) ⊗ S) ◁ passLeaf s s' D E ▷ (s' ⊗ ((s ⊗ s') ⊗ A)) ⊗≫
          (X ⊗ s ⊗ S ⊗ (D ⊗ E)) ◁ (β_ s' (s ⊗ s')).inv ▷ ((s ⊗ s') ⊗ A) ⊗≫
          X ◁ s ◁ δ ▷ (s' ⊗ (s ⊗ s') ⊗ (s ⊗ s') ⊗ A) ⊗≫
          X ◁ ev ▷ ((s ⊗ s') ⊗ (s ⊗ s') ⊗ A) ⊗≫
          X ◁ ((β_ (s ⊗ s') (s ⊗ s')).inv ▷ A ⊗≫
            (s ⊗ s') ◁ insArc s s' (⟨i, hi'⟩ : Fin (n + 1))) := by
        rw [← whisker_exchange (f := claspArcs η ev)]; monoidal
      _ = (ρ_ X).inv ≫ X ◁ η ⊗≫ (X ⊗ s) ◁ a ▷ s' ⊗≫
          ((X ⊗ s) ⊗ S) ◁ (η ▷ ((D ⊗ E) ⊗ (A ⊗ s')) ≫
            (s ⊗ s') ◁ ((D ⊗ E) ◁ bornPast η A)) ⊗≫
          ((X ⊗ s) ◁ κ.hom ≫ f' ≫ (X ⊗ s) ◁ κ.inv) ▷
            (s' ⊗ ((D ⊗ E) ⊗ (s' ⊗ ((s ⊗ s') ⊗ A)))) ⊗≫
          ((X ⊗ s) ⊗ S) ◁ claspArcs η ev ▷ ((D ⊗ E) ⊗ (s' ⊗ ((s ⊗ s') ⊗ A))) ⊗≫
          ((X ⊗ s) ⊗ S) ◁ passLeaf s s' D E ▷ (s' ⊗ ((s ⊗ s') ⊗ A)) ⊗≫
          (X ⊗ s ⊗ S ⊗ (D ⊗ E)) ◁ (β_ s' (s ⊗ s')).inv ▷ ((s ⊗ s') ⊗ A) ⊗≫
          X ◁ s ◁ δ ▷ (s' ⊗ (s ⊗ s') ⊗ (s ⊗ s') ⊗ A) ⊗≫
          X ◁ ev ▷ ((s ⊗ s') ⊗ (s ⊗ s') ⊗ A) ⊗≫
          X ◁ ((β_ (s ⊗ s') (s ⊗ s')).inv ▷ A ⊗≫
            (s ⊗ s') ◁ insArc s s' (⟨i, hi'⟩ : Fin (n + 1))) := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by
        rw [← whisker_exchange (f := η), ← hf']
        simp only [passLeaf, BraidedCategory.braiding_tensor_left_inv E s', insArc, S, A, arcsObj,
          List.replicate_succ, prodList]
        dsimp only [whiskerLeftIso, Iso.trans]
        monoidal

end FiniteTypeFoundations.LinkedRings

end
