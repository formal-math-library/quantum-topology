/-
Crossed arcs under a row of clasped arcs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.EndsPlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.CrossedBlocks
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.SlotRows
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeepBands
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeletesClasp
import Canon.Lemmas.Braid.Magnus.LowerCentral
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DeepSubstitution

/-!
# Crossed arcs

A word of crossings of arcs carries their legs, so it passes cups, clasps and caps.  A row of
clasped arcs which carries the conjugate of a pure braid by the braid of such a word is, up to one
step more in depth, the row of the braid with its arcs crossed: both put braids on the legs which
agree in degree zero.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.crossArcs`: arcs crossed by a word.
* `FiniteTypeFoundations.LinkedRings.legsWord`: the word on the legs.

## Main results

* `FiniteTypeFoundations.LinkedRings.slotEq_clasped_conj`: the conjugate in a row.
* `FiniteTypeFoundations.LinkedRings.crossArcs_leafPlat`: a plat absorbs crossed arcs.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

open Braid.BraidGroup (toPerm)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The arc at `i` crossed with the next one. -/
def crossArc (s s' : C) (p : Bool) : ∀ {m : ℕ}, ℕ → (arcsObj s s' m ⟶ arcsObj s s' m)
  | 0, _ => 𝟙 _
  | 1, _ => 𝟙 _
  | m + 2, 0 =>
    show (s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' m) ⟶ (s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' m) from
    (α_ _ _ _).inv ≫ crossPair p (s ⊗ s') (s ⊗ s') ▷ arcsObj s s' m ≫ (α_ _ _ _).hom
  | m + 2, i + 1 =>
    show (s ⊗ s') ⊗ arcsObj s s' (m + 1) ⟶ (s ⊗ s') ⊗ arcsObj s s' (m + 1) from
    (s ⊗ s') ◁ crossArc s s' p i

/-- Arcs crossed by a word, the last letter first. -/
def crossArcs (s s' : C) {m : ℕ} :
    List (Fin (m - 1) × Bool) → (arcsObj s s' m ⟶ arcsObj s s' m)
  | [] => 𝟙 _
  | c :: v => crossArcs s s' v ≫ crossArc s s' c.2 c.1.val

/-- The word of crossed arcs on their legs. -/
def legsWord {m : ℕ} : List (Fin (m - 1) × Bool) → List (Fin (2 * m - 1) × Bool)
  | [] => []
  | c :: v => braidWordOf (2 * m) (shiftBy (2 * c.1.val) (blockWord c.2 2 2)) ++ legsWord v

variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

omit η ev in
/-- A crossing is natural in both bands. -/
theorem crossPair_natural (p : Bool) {a a' b b' : C} (f : a ⟶ a') (g : b ⟶ b') :
    (f ⊗ₘ g) ≫ crossPair p a' b' = crossPair p a b ≫ (g ⊗ₘ f) := by
  cases p <;> simp [crossPair]

omit η ev in
/-- Empty bands cross trivially. -/
theorem crossPair_unit (p : Bool) : crossPair p (𝟙_ C) (𝟙_ C) = 𝟙 _ := by
  cases p <;> simp [crossPair, ← unitors_equal, ← unitors_inv_equal]

/-- Cups pass a crossing of arcs. -/
theorem cupsMany_crossArc (p : Bool) : ∀ (m i : ℕ),
    cupsMany η m ≫ crossArc s s' p i = cupsMany η m
  | 0, _ => Category.comp_id _
  | 1, _ => Category.comp_id _
  | m + 2, i + 1 => by
    show ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η (m + 1))) ≫ (s ⊗ s') ◁ crossArc s s' p i =
      (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η (m + 1))
    rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      cupsMany_crossArc p (m + 1) i]
  | m + 2, 0 => by
    have hx : ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η)) ≫ crossPair p (s ⊗ s') (s ⊗ s') =
        (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η) := by
      rw [Category.assoc, crossPair_natural, crossPair_unit, Category.id_comp]
    show ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η m)))) ≫
        (α_ _ _ _).inv ≫ crossPair p (s ⊗ s') (s ⊗ s') ▷ arcsObj s s' m ≫ (α_ _ _ _).hom =
      (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η m)))
    calc _ = (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η)) ≫
          crossPair p (s ⊗ s') (s ⊗ s') ⊗ₘ cupsMany η m) ≫ (α_ _ _ _).hom := by
          simp only [MonoidalCategory.tensorHom_def', unitors_inv_equal]; monoidal
      _ = _ := by
          rw [hx]
          simp only [MonoidalCategory.tensorHom_def', unitors_inv_equal]; monoidal

/-- Clasps pass a crossing of arcs. -/
theorem crossArc_claspMany (p : Bool) : ∀ (m i : ℕ),
    crossArc s s' p i ≫ claspMany η ev m = claspMany η ev m ≫ crossArc s s' p i
  | 0, _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | 1, _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | m + 2, i + 1 => by
    show (s ⊗ s') ◁ crossArc s s' p i ≫ (claspArcs η ev ⊗ₘ claspMany η ev (m + 1)) =
      (claspArcs η ev ⊗ₘ claspMany η ev (m + 1)) ≫ (s ⊗ s') ◁ crossArc s s' p i
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      crossArc_claspMany p (m + 1) i, Category.id_comp, Category.comp_id]
  | m + 2, 0 => by
    have hx : crossPair p (s ⊗ s') (s ⊗ s') ≫ (claspArcs η ev ⊗ₘ claspArcs η ev) =
        (claspArcs η ev ⊗ₘ claspArcs η ev) ≫ crossPair p (s ⊗ s') (s ⊗ s') :=
      (crossPair_natural p _ _).symm
    show ((α_ _ _ _).inv ≫ crossPair p (s ⊗ s') (s ⊗ s') ▷ arcsObj s s' m ≫ (α_ _ _ _).hom) ≫
        (claspArcs η ev ⊗ₘ (claspArcs η ev ⊗ₘ claspMany η ev m)) =
      (claspArcs η ev ⊗ₘ (claspArcs η ev ⊗ₘ claspMany η ev m)) ≫
        (α_ _ _ _).inv ≫ crossPair p (s ⊗ s') (s ⊗ s') ▷ arcsObj s s' m ≫ (α_ _ _ _).hom
    rw [Category.assoc, Category.assoc, ← associator_naturality,
      associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, hx, Category.id_comp, Category.comp_id]

omit η ev in
/-- Two neighbours change caps when the arcs cross. -/
theorem crossArc_capsList (p : Bool) : ∀ {m i : ℕ} (hi : i + 1 < m)
    (κ : Fin m → (s ⊗ s' ⟶ 𝟙_ C)),
    crossArc s s' p i ≫ capsList κ =
      capsList (κ ∘ Equiv.swap (⟨i, by omega⟩ : Fin m) ⟨i + 1, hi⟩)
  | m + 2, 0, _, κ => by
    have h0 : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
    have h1 : (⟨0 + 1, by omega⟩ : Fin (m + 2)) = 1 := rfl
    have hj : ∀ j : Fin m, Equiv.swap (0 : Fin (m + 2)) 1 j.succ.succ = j.succ.succ := fun j =>
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])
    have e0 : Equiv.swap (0 : Fin (m + 2)) 1 0 = 1 := Equiv.swap_apply_left _ _
    have e1 : Equiv.swap (0 : Fin (m + 2)) 1 (Fin.succ (0 : Fin (m + 1))) = 0 :=
      Equiv.swap_apply_right _ _
    have hx : crossPair p (s ⊗ s') (s ⊗ s') ≫ ((κ 0 ⊗ₘ κ 1) ≫ (λ_ (𝟙_ C)).hom) =
        (κ 1 ⊗ₘ κ 0) ≫ (λ_ (𝟙_ C)).hom := by
      rw [← Category.assoc, ← crossPair_natural, crossPair_unit, Category.comp_id]
    show ((α_ _ _ _).inv ≫ crossPair p (s ⊗ s') (s ⊗ s') ▷ arcsObj s s' m ≫ (α_ _ _ _).hom) ≫
        (κ 0 ⊗ₘ (κ 1 ⊗ₘ capsList fun j => κ j.succ.succ) ≫ (λ_ (𝟙_ C)).hom) ≫ (λ_ _).hom =
      (κ (Equiv.swap (0 : Fin (m + 2)) 1 0) ⊗ₘ
        (κ (Equiv.swap (0 : Fin (m + 2)) 1 (Fin.succ 0)) ⊗ₘ
          capsList fun j => κ (Equiv.swap (0 : Fin (m + 2)) 1 j.succ.succ)) ≫
            (λ_ (𝟙_ C)).hom) ≫ (λ_ _).hom
    simp only [hj, e0, e1]
    obtain ⟨K, hK⟩ : ∃ K, K = capsList fun j : Fin m => κ j.succ.succ := ⟨_, rfl⟩
    rw [← hK]
    calc _ = (α_ _ _ _).inv ≫ (crossPair p (s ⊗ s') (s ⊗ s') ≫ ((κ 0 ⊗ₘ κ 1) ≫
          (λ_ (𝟙_ C)).hom) ⊗ₘ K) ≫ (λ_ (𝟙_ C)).hom := by
          simp only [MonoidalCategory.tensorHom_def]; monoidal
      _ = _ := by rw [hx]; simp only [MonoidalCategory.tensorHom_def]; monoidal
  | m + 2, i + 1, hi, κ => by
    have hs : ∀ j : Fin (m + 1),
        Equiv.swap (⟨i + 1, by omega⟩ : Fin (m + 2)) ⟨i + 1 + 1, hi⟩ j.succ =
          (Equiv.swap (⟨i, by omega⟩ : Fin (m + 1)) ⟨i + 1, by omega⟩ j).succ := fun j => by
      rw [show (⟨i + 1, by omega⟩ : Fin (m + 2)) = Fin.succ (⟨i, by omega⟩ : Fin (m + 1)) from rfl,
        show (⟨i + 1 + 1, hi⟩ : Fin (m + 2)) = Fin.succ (⟨i + 1, by omega⟩ : Fin (m + 1)) from rfl]
      exact (Fin.succ_injective _).swap_apply _ _ _
    have hz : Equiv.swap (⟨i + 1, by omega⟩ : Fin (m + 2)) ⟨i + 1 + 1, hi⟩ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    show (s ⊗ s') ◁ crossArc s s' p i ≫
        (κ 0 ⊗ₘ capsList fun j => κ j.succ) ≫ (λ_ (𝟙_ C)).hom =
      (κ (Equiv.swap _ _ 0) ⊗ₘ capsList fun j => κ (Equiv.swap _ _ j.succ)) ≫ (λ_ (𝟙_ C)).hom
    simp only [hz, hs]
    have ih := crossArc_capsList p (show i + 1 < m + 1 by omega) fun j => κ j.succ
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, ih]
    rfl

/-- Cups pass crossed arcs. -/
theorem cupsMany_crossArcs {m : ℕ} : ∀ v : List (Fin (m - 1) × Bool),
    cupsMany η m ≫ crossArcs s s' v = cupsMany η m
  | [] => Category.comp_id _
  | c :: v => by
    rw [crossArcs, reassoc_of% (cupsMany_crossArcs v), cupsMany_crossArc]

/-- Clasps pass crossed arcs. -/
theorem crossArcs_claspMany {m : ℕ} : ∀ v : List (Fin (m - 1) × Bool),
    crossArcs s s' v ≫ claspMany η ev m = claspMany η ev m ≫ crossArcs s s' v
  | [] => (Category.id_comp _).trans (Category.comp_id _).symm
  | c :: v => by
    rw [crossArcs, Category.assoc, crossArc_claspMany, reassoc_of% (crossArcs_claspMany v)]

/-- The permutation of one letter. -/
theorem toPerm_letter {m : ℕ} (c : Fin (m - 1) × Bool) :
    toPerm m (BraidGroup.mk m (FreeGroup.mk [c])) =
      Equiv.swap (⟨c.1.val, by omega⟩ : Fin m) ⟨c.1.val + 1, by omega⟩ := by
  obtain ⟨i, p⟩ := c
  cases p
  · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv, BraidGroup.mk_of,
      BraidGroup.toPerm_σ_inv]
    rfl
  · rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl, BraidGroup.mk_of,
      BraidGroup.toPerm_σ]
    rfl

omit η ev in
/-- Crossed arcs renumber their caps. -/
theorem crossArcs_capsList {m : ℕ} : ∀ (v : List (Fin (m - 1) × Bool))
    (κ : Fin m → (s ⊗ s' ⟶ 𝟙_ C)),
    crossArcs s s' v ≫ capsList κ =
      capsList (κ ∘ toPerm m (BraidGroup.mk m (FreeGroup.mk v)))
  | [], κ => by
    rw [show FreeGroup.mk ([] : List (Fin (m - 1) × Bool)) = 1 from rfl, map_one, map_one]
    exact Category.id_comp _
  | c :: v, κ => by
    rw [crossArcs, Category.assoc, crossArc_capsList _ (show c.1.val + 1 < m by omega),
      crossArcs_capsList v,
      show FreeGroup.mk (c :: v) = FreeGroup.mk [c] * FreeGroup.mk v from rfl, map_mul, map_mul,
      toPerm_letter]
    rfl

omit [BraidedCategory C] η ev in
/-- Two bands before others. -/
private theorem appendIso_pair_hom (a b : C) (M : List C) : (appendIso [a, b] M).hom =
    (α_ a (b ⊗ 𝟙_ C) (prodList M)).hom ≫
      a ◁ ((α_ b (𝟙_ C) (prodList M)).hom ≫ b ◁ (λ_ (prodList M)).hom) := rfl

omit [BraidedCategory C] η ev in
/-- Two bands before others, undone. -/
private theorem appendIso_pair_inv (a b : C) (M : List C) : (appendIso [a, b] M).inv =
    a ◁ (b ◁ (λ_ (prodList M)).inv ≫ (α_ b (𝟙_ C) (prodList M)).inv) ≫
      (α_ a (b ⊗ 𝟙_ C) (prodList M)).inv :=
  rfl

omit η ev in
/-- One crossing of arcs, on the legs. -/
theorem crossTo_crossArc (p : Bool) : ∀ {m i : ℕ}, i + 1 < m →
    crossTo (shiftBy (2 * i) (blockWord p 2 2)) (legsList s s' m) =
      ⟨legsList s s' m, (legsIso s s' m).hom ≫ crossArc s s' p i ≫ (legsIso s s' m).inv⟩
  | m + 2, 0, _ => by
    rw [Nat.mul_zero, shiftBy_zero]
    refine (crossTo_blockWord p [s, s'] [s, s'] (legsList s s' m)).trans
      (Sigma.ext rfl (heq_of_eq ?_))
    have hx : crossPair p (prodList [s, s']) (prodList [s, s']) =
        (s ◁ (ρ_ s').hom ⊗ₘ s ◁ (ρ_ s').hom) ≫ crossPair p (s ⊗ s') (s ⊗ s') ≫
          (s ◁ (ρ_ s').inv ⊗ₘ s ◁ (ρ_ s').inv) := by
      rw [← Category.assoc, crossPair_natural, Category.assoc, tensorHom_comp_tensorHom,
        ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
        id_tensorHom_id]
      exact (Category.comp_id _).symm
    rw [hx]
    show _ = (s ◁ s' ◁ (s ◁ s' ◁ (legsIso s s' m).hom ≫ (α_ s s' _).inv) ≫ (α_ s s' _).inv) ≫
      ((α_ _ _ _).inv ≫ crossPair p (s ⊗ s') (s ⊗ s') ▷ arcsObj s s' m ≫ (α_ _ _ _).hom) ≫
        ((α_ s s' _).hom ≫ s ◁ s' ◁ ((α_ s s' _).hom ≫ s ◁ s' ◁ (legsIso s s' m).inv))
    obtain ⟨J, hJ⟩ : ∃ J : arcsObj s s' m ≅ prodList (legsList s s' m),
        J = (legsIso s s' m).symm := ⟨_, rfl⟩
    rw [show (legsIso s s' m).hom = J.inv by rw [hJ]; rfl,
      show (legsIso s s' m).inv = J.hom by rw [hJ]; rfl]
    symm
    calc _ = 𝟙 _ ⊗≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁ J.inv ⊗≫
          (crossPair p (s ⊗ s') (s ⊗ s') ▷ arcsObj s s' m ≫
            ((s ⊗ s') ⊗ (s ⊗ s')) ◁ J.hom) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁ (J.inv ≫ J.hom) ⊗≫
          crossPair p (s ⊗ s') (s ⊗ s') ▷ prodList (legsList s s' m) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by
          rw [Iso.inv_hom_id]
          simp only [MonoidalCategory.tensorHom_def]
          simp only [appendIso_pair_hom, appendIso_pair_inv]
          dsimp only [prodList, List.cons_append, List.nil_append, List.append]
          monoidal
  | m + 2, i + 1, hi => by
    have ih := crossTo_crossArc p (show i + 1 < m + 1 by omega)
    rw [show 2 * (i + 1) = 2 + 2 * i by omega]
    have e : shiftBy (2 + 2 * i) (blockWord p 2 2) =
        shiftBy [s, s'].length (shiftBy (2 * i) (blockWord p 2 2)) := by
      simp [shiftBy, List.map_map, Function.comp_def, add_comm, add_left_comm]
    rw [e]
    refine ((crossTo_shiftBy [s, s'] _ (legsList s s' (m + 1))).trans
      (congrArg (preTo [s, s']) ih)).trans (Sigma.ext rfl (heq_of_eq ?_))
    show (appendIso [s, s'] _).inv ≫ prodList [s, s'] ◁
        ((legsIso s s' (m + 1)).hom ≫ crossArc s s' p i ≫ (legsIso s s' (m + 1)).inv) ≫
          (appendIso [s, s'] _).hom =
      (s ◁ s' ◁ (legsIso s s' (m + 1)).hom ≫ (α_ s s' _).inv) ≫
        (s ⊗ s') ◁ crossArc s s' p i ≫ ((α_ s s' _).hom ≫ s ◁ s' ◁ (legsIso s s' (m + 1)).inv)
    obtain ⟨J, hJ⟩ : ∃ J, J = crossArc s s' p i (m := m + 1) := ⟨_, rfl⟩
    rw [← hJ]
    simp only [appendIso_pair_hom, appendIso_pair_inv]
    dsimp only [prodList, List.cons_append, List.nil_append]
    monoidal

omit η ev in
/-- **Crossed arcs on their legs.** -/
theorem crossTo_legsWord {m : ℕ} : ∀ v : List (Fin (m - 1) × Bool),
    crossTo (positions (legsWord v)) (legsList s s' m) =
      ⟨legsList s s' m, (legsIso s s' m).hom ≫ crossArcs s s' v ≫ (legsIso s s' m).inv⟩
  | [] => Sigma.ext rfl (heq_of_eq (by
      show 𝟙 _ = _ ≫ 𝟙 _ ≫ _
      simp))
  | c :: v => by
    have hc := (crossTo_positions_braidWordOf (n := 2 * m)
      (shiftBy (2 * c.1.val) (blockWord c.2 2 2)) (legsList s s' m) (length_legsList s s' m)).trans
        (crossTo_crossArc (s := s) (s' := s') c.2 (show c.1.val + 1 < m by omega))
    have hpos : positions (legsWord (c :: v)) = positions (legsWord v) ++
        positions (braidWordOf (2 * m) (shiftBy (2 * c.1.val) (blockWord c.2 2 2))) := by
      simp [legsWord, positions]
    rw [hpos, crossTo_append]
    have k := congrArg (fun y : Σ M : List C, prodList (legsList s s' m) ⟶ prodList M =>
      afterTo y.2 (crossTo (positions (braidWordOf (2 * m)
        (shiftBy (2 * c.1.val) (blockWord c.2 2 2)))) y.1)) (crossTo_legsWord v)
    refine k.trans ?_
    show afterTo _ (crossTo _ (legsList s s' m)) = _
    rw [hc]
    refine Sigma.ext rfl (heq_of_eq ?_)
    show (_ ≫ crossArcs s s' v ≫ _) ≫ _ ≫ crossArc s s' c.2 c.1.val ≫ _ =
      _ ≫ (crossArcs s s' v ≫ crossArc s s' c.2 c.1.val) ≫ _
    simp

/-- **Crossed arcs move both legs of each arc along its permutation.** -/
theorem toPerm_legsWord {m : ℕ} : ∀ (v : List (Fin (m - 1) × Bool)) (j : Fin m) (d : ℕ)
    (hd : d < 2), (toPerm (2 * m) (BraidGroup.mk _ (FreeGroup.mk (legsWord v)))
      ⟨2 * j.val + d, by omega⟩).val =
        2 * (toPerm m (BraidGroup.mk m (FreeGroup.mk v)) j).val + d
  | [], j, d, hd => by
    rw [show legsWord ([] : List (Fin (m - 1) × Bool)) = [] from rfl,
      show FreeGroup.mk ([] : List (Fin (2 * m - 1) × Bool)) = 1 from rfl,
      show FreeGroup.mk ([] : List (Fin (m - 1) × Bool)) = 1 from rfl]
    simp
  | c :: v, j, d, hd => by
    have hb : ∀ e ∈ shiftBy (2 * c.1.val) (blockWord c.2 2 2), e.1 + 1 < 2 * m := fun e he => by
      simp [shiftBy, blockWord, moveWord, List.range_succ] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp <;> omega
    have hp := toPerm_blockWord (n := 2 * m) (o := 2 * c.1.val) (a := 2) (b := 2) (p := c.2)
      (positions_braidWordOf hb) (by omega)
    have ih := toPerm_legsWord v j d hd
    rw [legsWord, ← FreeGroup.mul_mk,
      show FreeGroup.mk (c :: v) = FreeGroup.mk [c] * FreeGroup.mk v from rfl]
    simp only [map_mul, Equiv.Perm.mul_apply, hp, toPerm_letter, ih]
    generalize toPerm m (BraidGroup.mk m (FreeGroup.mk v)) j = t
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

omit η ev in
/-- The legs of arcs are gathered by a word of crossings. -/
theorem exists_gatherWord (s s' : C) : ∀ m : ℕ, ∃ w : List (ℕ × Bool),
    crossTo w (legsList s s' m) = ⟨List.replicate m s ++ List.replicate m s',
      (legsIso s s' m).hom ≫ (gatherIso s s' m).hom ≫ (appendIso _ _).hom⟩ ∧
    ∀ l : List (ℕ × ℕ), l.length = m →
      permuteBy w (l.flatMap fun p => [p.1, p.2]) = l.map Prod.fst ++ l.map Prod.snd
  | 0 => ⟨[], Sigma.ext rfl (heq_of_eq (by
      show 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom
      simp)), fun l hl => by rw [List.eq_nil_of_length_eq_zero hl]; rfl⟩
  | m + 1 => by
    obtain ⟨w, hw, hl⟩ := exists_gatherWord s s' m
    refine ⟨shiftBy 2 w ++ shiftBy 1 (blockWord true 1 m), ?_, fun l hlm => ?_⟩
    · have hb := crossTo_blockWord true [s'] (List.replicate m s) (List.replicate m s')
      rw [List.length_replicate, List.length_singleton] at hb
      have h₂ : crossTo (shiftBy [s].length (blockWord true 1 m))
          ([s] ++ ([s'] ++ (List.replicate m s ++ List.replicate m s'))) = _ :=
        (crossTo_shiftBy [s] _ _).trans (congrArg (preTo [s]) hb)
      have h₁ : crossTo (shiftBy [s, s'].length w) ([s, s'] ++ legsList s s' m) = _ :=
        (crossTo_shiftBy [s, s'] w _).trans (congrArg (preTo [s, s']) hw)
      rw [crossTo_append]
      refine (congrArg (fun y : Σ M : List C, prodList (legsList s s' (m + 1)) ⟶ prodList M =>
        afterTo y.2 (crossTo (shiftBy 1 (blockWord true 1 m)) y.1)) h₁).trans ?_
      refine (congrArg (afterTo _) h₂).trans (Sigma.ext rfl (heq_of_eq ?_))
      obtain ⟨G, hG⟩ : ∃ G, G = (gatherIso s s' m).hom := ⟨_, rfl⟩
      obtain ⟨I, hI⟩ : ∃ I, I = (legsIso s s' m).hom := ⟨_, rfl⟩
      show ((appendIso [s, s'] _).inv ≫ prodList [s, s'] ◁ ((legsIso s s' m).hom ≫
          (gatherIso s s' m).hom ≫ (appendIso _ _).hom) ≫ (appendIso [s, s'] _).hom) ≫
        ((appendIso [s] _).inv ≫ prodList [s] ◁ ((appendIso [s'] _).inv ≫
          prodList [s'] ◁ (appendIso (List.replicate m s) (List.replicate m s')).inv ≫
          (α_ _ _ _).inv ≫
          crossPair true (prodList [s']) (prodList (List.replicate m s)) ▷
            prodList (List.replicate m s') ≫ (α_ _ _ _).hom ≫
          prodList (List.replicate m s) ◁ (appendIso [s'] (List.replicate m s')).hom ≫
            (appendIso (List.replicate m s) ([s'] ++ List.replicate m s')).hom) ≫
          (appendIso [s] _).hom) =
        (s ◁ s' ◁ (legsIso s s' m).hom ≫ (α_ s s' _).inv) ≫
          ((s ⊗ s') ◁ (gatherIso s s' m).hom ≫ (α_ s s' _).hom ≫
            s ◁ ((α_ s' _ _).inv ≫ (β_ s' (prodList (List.replicate m s))).hom ▷ _ ≫
              (α_ _ s' _).hom) ≫ (α_ s _ _).inv) ≫
          ((α_ s _ _).hom ≫ s ◁
            (appendIso (List.replicate m s) (s' :: List.replicate m s')).hom)
      rw [← hG, ← hI]
      have hx : crossPair true (prodList [s']) (prodList (List.replicate m s)) =
          (ρ_ s').hom ▷ _ ≫ (β_ s' (prodList (List.replicate m s))).hom ≫ _ ◁ (ρ_ s').inv := by
        show (β_ (s' ⊗ 𝟙_ C) _).hom = _
        rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
          Category.comp_id]
      have h1 : ∀ (a : C) (M : List C), (appendIso [a] M).hom =
          (α_ a (𝟙_ C) (prodList M)).hom ≫ a ◁ (λ_ (prodList M)).hom := fun _ _ => rfl
      have h1' : ∀ (a : C) (M : List C), (appendIso [a] M).inv =
          a ◁ (λ_ (prodList M)).inv ≫ (α_ a (𝟙_ C) (prodList M)).inv := fun _ _ => rfl
      rw [hx]
      simp only [appendIso_pair_hom, appendIso_pair_inv, h1, h1']
      dsimp only [prodList, List.cons_append, List.nil_append, List.append]
      obtain ⟨A₂, hA₂⟩ : ∃ A₂ : prodList (List.replicate m s) ⊗
          (s' ⊗ prodList (List.replicate m s')) ⟶
            prodList (List.replicate m s ++ s' :: List.replicate m s'),
          A₂ = (appendIso (List.replicate m s) (s' :: List.replicate m s')).hom :=
        ⟨(appendIso (List.replicate m s) (s' :: List.replicate m s')).hom, rfl⟩
      rw [← hA₂]
      calc _ = 𝟙 _ ⊗≫ s ◁ s' ◁ (I ≫ G ≫
            (appendIso (List.replicate m s) (List.replicate m s')).hom ≫
              (appendIso (List.replicate m s) (List.replicate m s')).inv) ⊗≫
            s ◁ (β_ s' (prodList (List.replicate m s))).hom ▷ prodList (List.replicate m s') ⊗≫
            s ◁ A₂ ⊗≫ 𝟙 _ := by
            monoidal
        _ = _ := by rw [Iso.hom_inv_id, Category.comp_id]; monoidal
    · match l, hlm with
      | p :: l, hlm =>
        have hlen : l.length = m := by simpa using hlm
        have h₁ : permuteBy (shiftBy [p.1, p.2].length w)
            ([p.1, p.2] ++ l.flatMap fun p => [p.1, p.2]) = _ :=
          (permuteBy_shiftBy _ _ _).trans (congrArg ([p.1, p.2] ++ ·) (hl l hlen))
        have hb := permuteBy_blockWord true [p.2] (l.map Prod.fst) (l.map Prod.snd)
        rw [List.length_map, hlen, List.length_singleton] at hb
        have h₂ : permuteBy (shiftBy [p.1].length (blockWord true 1 m))
            ([p.1] ++ ([p.2] ++ (l.map Prod.fst ++ l.map Prod.snd))) = _ :=
          (permuteBy_shiftBy _ _ _).trans (congrArg ([p.1] ++ ·) hb)
        rw [permuteBy_append]
        show permuteBy (shiftBy [p.1].length _) (permuteBy (shiftBy [p.1, p.2].length w)
          ([p.1, p.2] ++ l.flatMap fun p => [p.1, p.2])) = _
        rw [h₁]
        exact h₂

/-- A conjugate of a twist has the linking of the renumbered one. -/
theorem conjNormal_pureA_mem {N : ℕ} (g : BraidGroup N) (a b : Fin N) :
    MulAut.conjNormal g (pureA a b) * (pureA (toPerm N g a) (toPerm N g b))⁻¹ ∈ pureLCS N 1 := by
  obtain ⟨q, hq, e⟩ := Combing.exists_conj_A g a b
  have e' : MulAut.conjNormal g (pureA a b) =
      ⟨q, hq⟩ * pureA (toPerm N g a) (toPerm N g b) * (⟨q, hq⟩ : ↥(PureBraidGroup N))⁻¹ :=
    Subtype.ext ((MulAut.conjNormal_apply g _).trans e)
  rw [e', ← commutatorElement_def, pureLCS, Subgroup.top_lowerCentralSeries_one]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

omit η ev in
/-- **The gathered legs of a row carry pure braids as braids of all legs**, which in degree zero
are those of the first legs. -/
theorem exists_legsHom (s s' : C) (m : ℕ) :
    ∃ ℓ : ↥(PureBraidGroup m) →* ↥(PureBraidGroup (2 * m)),
      (∀ c, braidMap (legsList s s' m) (length_legsList s s' m) (ℓ c) =
        (legsIso s s' m).hom ≫ (gatherIso s s' m).hom ≫
          braidMap (List.replicate m s) List.length_replicate c ▷
            prodList (List.replicate m s') ≫ (gatherIso s s' m).inv ≫ (legsIso s s' m).inv) ∧
      ∀ i j : Fin m, ℓ (pureA i j) * (pureA (⟨2 * i.val, by omega⟩ : Fin (2 * m))
        ⟨2 * j.val, by omega⟩)⁻¹ ∈ pureLCS (2 * m) 1 := by
  obtain ⟨w, hw, hperm⟩ := exists_gatherWord s s' m
  let u := braidWordOf (2 * m) w
  let U := BraidGroup.mk (2 * m) (FreeGroup.mk u)
  have hκ : crossTo (positions u) (legsList s s' m) = _ :=
    (crossTo_positions_braidWordOf w _ (length_legsList s s' m)).trans hw
  have hm : m ≤ 2 * m := by omega
  refine ⟨(MulAut.conjNormal U⁻¹).toMonoidHom.comp (PureBraidGroup.inclLE hm), fun c => ?_,
    fun i j => ?_⟩
  · have hlen : (List.replicate m s ++ List.replicate m s').length = 2 * m := by simp; omega
    have h := bandsHom_conj (length_legsList s s' m) hlen hκ
      (w := MulAut.conjNormal U⁻¹ (PureBraidGroup.inclLE hm c)) (z := PureBraidGroup.inclLE hm c)
      (by rw [MulAut.conjNormal_apply, inv_inv, mul_assoc, mul_inv_cancel_left])
    have hb : braidMap (List.replicate m s ++ List.replicate m s') hlen
        (PureBraidGroup.inclLE hm c) = (appendIso _ _).inv ≫
          braidMap (List.replicate m s) List.length_replicate c ▷
            prodList (List.replicate m s') ≫ (appendIso _ _).hom :=
      braidMap_inclLE hm _ _ List.length_replicate hlen c
    change _ ≫ braidMap _ _ _ = braidMap _ _ _ ≫ _ at h
    rw [hb] at h
    show braidMap _ _ (MulAut.conjNormal U⁻¹ (PureBraidGroup.inclLE hm c)) = _
    rw [← cancel_mono ((legsIso s s' m).hom ≫ (gatherIso s s' m).hom ≫ (appendIso _ _).hom), ← h]
    simp
  · have hi : PureBraidGroup.inclLE hm (pureA i j) = pureA (Fin.castLE hm i) (Fin.castLE hm j) :=
      PureBraidGroup.inclLE_mk_A hm i j
    have hU : ∀ i : Fin m, (toPerm (2 * m) U⁻¹ (Fin.castLE hm i)).val = 2 * i.val := fun i => by
      have h := hperm ((List.range m).map fun a => (2 * a, 2 * a + 1)) (by simp)
      have h2 : ∀ m : ℕ, ((List.range m).map fun a => (2 * a, 2 * a + 1)).flatMap
          (fun p => [p.1, p.2]) = List.ofFn fun a : Fin (2 * m) => a.val := fun m => by
        rw [List.ofFn_eq_map, List.map_coe_finRange_eq_range]
        induction m with
        | zero => rfl
        | succ m ih => simp [List.range_succ, ih, Nat.mul_succ, List.flatMap_append]
      rw [h2 m, ← permuteBy_braidWordOf w (List.length_ofFn (n := 2 * m)),
        permuteBy_positions_ofFn] at h
      have hv := congrArg (fun l : List ℕ => l[i.val]?) h
      simp only [List.getElem?_ofFn, show i.val < 2 * m by omega, dite_true,
        List.getElem?_append, List.length_map, List.length_range, i.isLt, if_true,
        List.getElem?_map, List.getElem?_range, Option.map_some, Option.some.injEq,
        Function.comp_apply] at hv
      rw [map_inv, Equiv.Perm.inv_def]
      exact hv
    have h := conjNormal_pureA_mem U⁻¹ (Fin.castLE hm i) (Fin.castLE hm j)
    rw [show toPerm (2 * m) U⁻¹ (Fin.castLE hm i) = ⟨2 * i.val, by omega⟩ from Fin.ext (hU i),
      show toPerm (2 * m) U⁻¹ (Fin.castLE hm j) = ⟨2 * j.val, by omega⟩ from Fin.ext (hU j),
      ← hi] at h
    exact h

variable {v₀ w₀ : C} {α : Type*} {Ψ : (v₀ ⟶ w₀) → α}

/-- **A conjugate in a row of clasped arcs crosses the arcs**, up to one step more in depth. -/
theorem slotEq_clasped_conj {k : ℕ}
    (hdeep : ∀ (L : List C) f, IsDeepMap (k + 1) L f → SlotEq Ψ f (𝟙 _)) {m : ℕ}
    {c : ↥(PureBraidGroup m)} (hc : c ∈ pureLCS m k) (v : List (Fin (m - 1) × Bool)) :
    SlotEq Ψ
      (clasped η ev m (braidMap (List.replicate m s) List.length_replicate
        (MulAut.conjNormal (BraidGroup.mk m (FreeGroup.mk v)) c)))
      (clasped η ev m (braidMap (List.replicate m s) List.length_replicate c) ≫
        crossArcs s s' v) := by
  obtain ⟨ℓ, hℓ, hℓ0⟩ := exists_legsHom s s' m
  set B := BraidGroup.mk m (FreeGroup.mk v)
  set U := BraidGroup.mk (2 * m) (FreeGroup.mk (legsWord v))
  let φ₁ : ↥(PureBraidGroup m) →* ↥(PureBraidGroup (2 * m)) :=
    (MulAut.conjNormal U).toMonoidHom.comp ℓ
  let φ₂ : ↥(PureBraidGroup m) →* ↥(PureBraidGroup (2 * m)) :=
    ℓ.comp (MulAut.conjNormal B).toMonoidHom
  have hgen : ∀ x, φ₁ x * (φ₂ x)⁻¹ ∈ pureLCS (2 * m) 1 := by
    refine Subgroup.map_mul_inv_map_mem_lowerCentralSeries (closure_pureA m) ?_
    rintro _ ⟨i, j, -, rfl⟩
    let π := QuotientGroup.mk' (pureLCS (2 * m) 1)
    have key : ∀ {x y : ↥(PureBraidGroup (2 * m))},
        x * y⁻¹ ∈ pureLCS (2 * m) 1 ↔ π x = π y := fun {x y} => by
      rw [← mul_inv_eq_one, ← π.map_inv, ← π.map_mul, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
    refine key.2 ?_
    have hperm : ∀ a : Fin m, toPerm (2 * m) U ⟨2 * a.val, by omega⟩ =
        ⟨2 * (toPerm m B a).val, by omega⟩ := fun a => Fin.ext
      (by simpa using toPerm_legsWord v a 0 Nat.two_pos)
    have h₁ : π (φ₁ (pureA i j)) = π (pureA (⟨2 * (toPerm m B i).val, by omega⟩ : Fin (2 * m))
        ⟨2 * (toPerm m B j).val, by omega⟩) := by
      have hm : MulAut.conjNormal U (ℓ (pureA i j) *
          (pureA (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ⟨2 * j.val, by omega⟩)⁻¹) ∈
          pureLCS (2 * m) 1 :=
        Subgroup.map_mem_lowerCentralSeries (MulAut.conjNormal U).toMonoidHom le_top (hℓ0 i j)
      rw [map_mul, map_inv] at hm
      refine (key.1 hm).trans ?_
      rw [key.1 (conjNormal_pureA_mem U _ _), hperm, hperm]
    have h₂ : π (φ₂ (pureA i j)) = π (ℓ (pureA (toPerm m B i) (toPerm m B j))) := by
      refine key.1 ?_
      show ℓ (MulAut.conjNormal B (pureA i j)) * _ ∈ _
      rw [← map_inv, ← map_mul]
      exact Subgroup.map_mem_lowerCentralSeries ℓ le_top (conjNormal_pureA_mem B i j)
    rw [h₁, h₂, key.1 (hℓ0 _ _)]
  have hd : φ₁ c * (φ₂ c)⁻¹ ∈ pureLCS (2 * m) (k + 1) := by
    have h := Subgroup.map_mul_inv_map_mem_lowerCentralSeries_add hgen k c hc
    rwa [Nat.add_comm] at h
  set L := legsList s s' m
  set I := legsIso s s' m
  have hrow : ∀ d : ↥(PureBraidGroup m),
      clasped η ev m (braidMap (List.replicate m s) List.length_replicate d) =
        cupsMany η m ≫ I.inv ≫ braidMap L (length_legsList s s' m) (ℓ d) ≫ I.hom ≫
          claspMany η ev m := fun d => by
    rw [clasped_eq_gather, hℓ]
    simp [I]
  have hdeep' : SlotEq Ψ (braidMap L (length_legsList s s' m) (φ₁ c * (φ₂ c)⁻¹)) (𝟙 _) :=
    hdeep _ _ (isDeepMap_bandsHom _ hd)
  have hsplit : braidMap L (length_legsList s s' m) (φ₁ c) =
      braidMap L (length_legsList s s' m) (φ₂ c) ≫
        braidMap L (length_legsList s s' m) (φ₁ c * (φ₂ c)⁻¹) := by
    rw [← braidMap_mul, inv_mul_cancel_right]
  have hfix : cupsMany η m ≫ I.inv ≫ braidMap L (length_legsList s s' m) (φ₁ c) =
      cupsMany η m ≫ I.inv ≫ braidMap L (length_legsList s s' m) (ℓ c) ≫
        I.hom ≫ crossArcs s s' v ≫ I.inv := by
    have h := bandsHom_conj (length_legsList s s' m) (length_legsList s s' m)
      (crossTo_legsWord (s := s) (s' := s') v) (w := ℓ c) (z := φ₁ c) (by
        show U * _ = MulAut.conjNormal U (ℓ c) * U
        rw [MulAut.conjNormal_apply, inv_mul_cancel_right])
    change _ ≫ braidMap L _ _ = braidMap L _ _ ≫ _ at h
    rw [← h]
    simp [I, reassoc_of% (cupsMany_crossArcs (s' := s') η v)]
  rw [hrow, hrow, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    ← crossArcs_claspMany η ev v]
  refine (((hdeep'.comp_right (I.hom ≫ claspMany η ev m)).comp_left
    (cupsMany η m ≫ I.inv ≫ braidMap L (length_legsList s s' m) (φ₂ c))).trans
      (.of_eq ?_)).symm.trans (.of_eq ?_)
  · rw [Category.id_comp]
    simp [φ₂]
  · rw [Category.assoc, Category.assoc, ← reassoc_of% hsplit, reassoc_of% hfix,
      Iso.inv_hom_id_assoc]

variable {Z T : C}

omit η ev in
/-- **A plat absorbs crossed arcs**: its braid is conjugated and its caps renumbered. -/
theorem crossArcs_leafPlat {L : List C} {m N : ℕ}
    (hN : (L ++ legsList s s' m).length = N) (h : L.length + 2 * m ≤ N)
    (v : List (Fin (m - 1) × Bool)) (ι : Z ⟶ prodList L) (x : ↥(PureBraidGroup N))
    (τ : prodList L ⟶ T) (κ : Fin m → (s ⊗ s' ⟶ 𝟙_ C)) :
    Z ◁ crossArcs s s' v ≫ leafPlat hN ι x τ κ =
      leafPlat hN ι (MulAut.conjNormal
        (BraidGroup.shiftHom L.length h (BraidGroup.mk _ (FreeGroup.mk (legsWord v))))⁻¹ x) τ
        (κ ∘ toPerm m (BraidGroup.mk m (FreeGroup.mk v))) := by
  set X := crossArcs s s' v
  set I := legsIso s s' m
  set A := appendIso L (legsList s s' m)
  let u := (legsWord v).map (shiftLetter L.length h)
  have hu : BraidGroup.mk N (FreeGroup.mk u) =
      BraidGroup.shiftHom L.length h (BraidGroup.mk _ (FreeGroup.mk (legsWord v))) :=
    mk_map_shiftLetter ..
  have hκ : crossTo (positions u) (L ++ legsList s s' m) = ⟨L ++ legsList s s' m,
      A.inv ≫ prodList L ◁ (I.hom ≫ X ≫ I.inv) ≫ A.hom⟩ := by
    have hp : positions u = shiftBy L.length (positions (legsWord v)) := by
      simp [u, positions, shiftBy, ← List.map_reverse, shiftLetter, Function.comp_def, add_comm]
    rw [hp, crossTo_shiftBy, crossTo_legsWord]
    rfl
  rw [← hu]
  set x' := MulAut.conjNormal (BraidGroup.mk N (FreeGroup.mk u))⁻¹ x
  have hc := bandsHom_conj hN hN hκ (w := x') (z := x) (by
    rw [MulAut.conjNormal_apply, inv_inv, mul_assoc, mul_inv_cancel_left])
  change _ ≫ braidMap _ hN x = braidMap _ hN x' ≫ _ at hc
  have e₁ : Z ◁ X ≫ (ι ⊗ₘ I.inv) ≫ A.hom =
      (ι ⊗ₘ I.inv) ≫ A.hom ≫ A.inv ≫ prodList L ◁ (I.hom ≫ X ≫ I.inv) ≫ A.hom := by
    rw [Iso.hom_inv_id_assoc, ← id_tensorHom Z, tensorHom_comp_tensorHom_assoc,
      ← id_tensorHom (prodList L), tensorHom_comp_tensorHom_assoc]
    simp
  simp only [leafPlat]
  rw [reassoc_of% e₁, reassoc_of% hc]
  simp only [A, I, Iso.hom_inv_id_assoc]
  rw [← id_tensorHom (prodList L), tensorHom_comp_tensorHom_assoc, Category.id_comp,
    show (I.hom ≫ X ≫ I.inv) ≫ I.hom ≫ capsList κ = I.hom ≫ capsList (κ ∘ _) by
      rw [← crossArcs_capsList v κ]; simp [X]]

end FiniteTypeFoundations.LinkedRings

end
