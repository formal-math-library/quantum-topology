/-
The braid of two slots side by side on one row of arcs, and the braid of a slot seen from one
place among its strands.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LegsGather
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.BesideRows
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.ClaspedPair

/-!
# Slots in rows of arcs

A row of clasped arcs which carries two pure braids side by side on its first legs is the two
rows side by side.  A pure braid on equal strands, seen from a place among them, is a family in
the strand there, given by a pure word of the same depth.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.rowsIso`: two rows of arcs as one.

## Main results

* `FiniteTypeFoundations.LinkedRings.clasped_besideBraid`: the rows side by side.
* `FiniteTypeFoundations.LinkedRings.exists_braidMap_slot`: the family in one strand.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

omit [Category.{v} C] [MonoidalCategory C] in
/-- The legs of two rows are those of one. -/
theorem legsList_add (s s' : C) : ∀ m n,
    legsList s s' (m + n) = legsList s s' m ++ legsList s s' n
  | 0, n => by rw [Nat.zero_add]; rfl
  | m + 1, n => by
    rw [Nat.succ_add]
    exact congrArg (fun L => s :: s' :: L) (legsList_add s s' m n)

/-- Two rows of arcs as one. -/
def rowsIso (s s' : C) (m n : ℕ) : arcsObj s s' m ⊗ arcsObj s s' n ≅ arcsObj s s' (m + n) :=
  tensorIso (legsIso s s' m).symm (legsIso s s' n).symm ≪≫ appendIso _ _ ≪≫
    eqToIso (congrArg prodList (legsList_add s s' m n).symm) ≪≫ legsIso s s' (m + n)

/-- Strands of one colour side by side. -/
def strandsAppend (a : C) (m n : ℕ) :
    prodList (List.replicate m a) ⊗ prodList (List.replicate n a) ≅
      prodList (List.replicate (m + n) a) :=
  appendIso _ _ ≪≫ eqToIso (congrArg prodList (List.replicate_add m n a).symm)

private theorem rowsIso_cast (s s' : C) {m n N : ℕ} (h : m + n = N)
    (e : legsList s s' m ++ legsList s s' n = legsList s s' N) :
    (rowsIso s s' m n).hom ≫ eqToHom (congrArg (arcsObj s s') h) =
      ((legsIso s s' m).inv ⊗ₘ (legsIso s s' n).inv) ≫ (appendIso _ _).hom ≫
        eqToHom (congrArg prodList e) ≫ (legsIso s s' N).hom := by
  subst h
  simp [rowsIso]

/-- No arcs beside a row. -/
theorem rowsIso_zero (s s' : C) {n : ℕ} (h : 0 + n = n) :
    (rowsIso s s' 0 n).hom ≫ eqToHom (congrArg (arcsObj s s') h) = (λ_ (arcsObj s s' n)).hom := by
  rw [rowsIso_cast s s' h rfl]
  show (𝟙 (𝟙_ C) ⊗ₘ (legsIso s s' n).inv) ≫ (λ_ _).hom ≫ 𝟙 (prodList (legsList s s' n)) ≫
    (legsIso s s' n).hom = _
  simp [MonoidalCategory.tensorHom_def]

/-- A first arc before two rows. -/
theorem rowsIso_succ (s s' : C) {m n N : ℕ} (h : m + n = N) (h' : m + 1 + n = N + 1) :
    (rowsIso s s' (m + 1) n).hom ≫ eqToHom (congrArg (arcsObj s s') h') =
      (α_ (s ⊗ s') (arcsObj s s' m) (arcsObj s s' n)).hom ≫ (s ⊗ s') ◁
        ((rowsIso s s' m n).hom ≫ eqToHom (congrArg (arcsObj s s') h)) := by
  have e : legsList s s' m ++ legsList s s' n = legsList s s' N :=
    (legsList_add s s' m n).symm.trans (congrArg (legsList s s') h)
  have e₂ : eqToHom (congrArg prodList (congrArg (List.cons s) (congrArg (List.cons s') e))) =
      s ◁ s' ◁ eqToHom (congrArg prodList e) := by
    rw [whiskerLeft_eqToHom, whiskerLeft_eqToHom]
    rfl
  rw [rowsIso_cast s s' h' (congrArg (List.cons s) (congrArg (List.cons s') e)),
    rowsIso_cast s s' h e]
  refine Eq.trans (congrArg (fun f => ((legsIso s s' (m + 1)).inv ⊗ₘ (legsIso s s' n).inv) ≫
    (appendIso _ _).hom ≫ f ≫ (legsIso s s' (N + 1)).hom) e₂) ?_
  show (((α_ s s' (arcsObj s s' m)).hom ≫ s ◁ (s' ◁ (legsIso s s' m).inv)) ⊗ₘ
      (legsIso s s' n).inv) ≫
    ((α_ s _ _).hom ≫ s ◁ ((α_ s' _ _).hom ≫ s' ◁ (appendIso _ _).hom)) ≫
      s ◁ s' ◁ eqToHom _ ≫
        (s ◁ (s' ◁ (legsIso s s' N).hom) ≫ (α_ s s' _).inv) =
    (α_ (s ⊗ s') _ _).hom ≫ (s ⊗ s') ◁ (((legsIso s s' m).inv ⊗ₘ (legsIso s s' n).inv) ≫
      (appendIso _ _).hom ≫ eqToHom _ ≫ (legsIso s s' N).hom)
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

private theorem strandsAppend_cast (a : C) {m n N : ℕ} (h : m + n = N)
    (e : List.replicate m a ++ List.replicate n a = List.replicate N a) :
    (strandsAppend a m n).hom ≫
        eqToHom (congrArg (fun i => prodList (List.replicate i a)) h) =
      (appendIso _ _).hom ≫ eqToHom (congrArg prodList e) := by
  subst h
  simp [strandsAppend]

/-- No strands beside others. -/
theorem strandsAppend_zero (a : C) {n : ℕ} (h : 0 + n = n) :
    (strandsAppend a 0 n).hom ≫
        eqToHom (congrArg (fun i => prodList (List.replicate i a)) h) =
      (λ_ (prodList (List.replicate n a))).hom := by
  rw [strandsAppend_cast a h rfl]
  show (λ_ _).hom ≫ 𝟙 (prodList (List.replicate n a)) = _
  simp

/-- A first strand before others. -/
theorem strandsAppend_succ (a : C) {m n N : ℕ} (h : m + n = N) (h' : m + 1 + n = N + 1) :
    (strandsAppend a (m + 1) n).hom ≫
        eqToHom (congrArg (fun i => prodList (List.replicate i a)) h') =
      (α_ a (prodList (List.replicate m a)) (prodList (List.replicate n a))).hom ≫
        a ◁ ((strandsAppend a m n).hom ≫
          eqToHom (congrArg (fun i => prodList (List.replicate i a)) h)) := by
  have e : List.replicate m a ++ List.replicate n a = List.replicate N a :=
    (List.replicate_add m n a).symm.trans (congrArg (List.replicate · a) h)
  rw [strandsAppend_cast a h' (congrArg (List.cons a) e), strandsAppend_cast a h e]
  refine Eq.trans (congrArg (fun f => (appendIso _ _).hom ≫ f)
    (whiskerLeft_eqToHom a (congrArg prodList e)).symm) ?_
  show ((α_ a _ _).hom ≫ a ◁ (appendIso _ _).hom) ≫ a ◁ eqToHom _ = _
  simp

variable [BraidedCategory C] {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

omit [BraidedCategory C] in
/-- The cups of two rows are those of one. -/
theorem cupsMany_rowsIso : ∀ (m n N : ℕ) (h : m + n = N),
    (λ_ (𝟙_ C)).inv ≫ (cupsMany η m ⊗ₘ cupsMany η n) ≫ (rowsIso s s' m n).hom ≫
      eqToHom (congrArg (arcsObj s s') h) = cupsMany η N
  | 0, n, N, h => by
    obtain rfl : n = N := by omega
    rw [rowsIso_zero s s' h]
    show (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ cupsMany η n) ≫ (λ_ _).hom = _
    simp [MonoidalCategory.tensorHom_def]
  | m + 1, n, 0, h => absurd h (by omega)
  | m + 1, n, N + 1, h => by
    have h0 : m + n = N := by omega
    rw [rowsIso_succ s s' h0 h]
    show (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η m)) ⊗ₘ cupsMany η n) ≫
      (α_ _ _ _).hom ≫ (s ⊗ s') ◁ _ = (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η N)
    rw [← cupsMany_rowsIso m n N h0]
    simp only [MonoidalCategory.tensorHom_def]
    monoidal

/-- The clasps of two rows are those of one. -/
theorem claspMany_rowsIso : ∀ (m n N : ℕ) (h : m + n = N),
    ((rowsIso s s' m n).hom ≫ eqToHom (congrArg (arcsObj s s') h)) ≫ claspMany η ev N =
      (claspMany η ev m ⊗ₘ claspMany η ev n) ≫ (rowsIso s s' m n).hom ≫
        eqToHom (congrArg (arcsObj s s') h)
  | 0, n, N, h => by
    obtain rfl : n = N := by omega
    rw [rowsIso_zero s s' h]
    show (λ_ _).hom ≫ _ = (𝟙 (𝟙_ C) ⊗ₘ claspMany η ev n) ≫ (λ_ _).hom
    simp [MonoidalCategory.tensorHom_def]
  | m + 1, n, 0, h => absurd h (by omega)
  | m + 1, n, N + 1, h => by
    have h0 : m + n = N := by omega
    rw [rowsIso_succ s s' h0 h]
    obtain ⟨J, hJ⟩ : ∃ J, J = (rowsIso s s' m n).hom ≫
        eqToHom (congrArg (arcsObj s s') h0) := ⟨_, rfl⟩
    have ih : J ≫ claspMany η ev N = (claspMany η ev m ⊗ₘ claspMany η ev n) ≫ J :=
      hJ ▸ claspMany_rowsIso m n N h0
    rw [← hJ]
    show ((α_ _ _ _).hom ≫ (s ⊗ s') ◁ J) ≫ (claspArcs η ev ⊗ₘ claspMany η ev N) =
      ((claspArcs η ev ⊗ₘ claspMany η ev m) ⊗ₘ claspMany η ev n) ≫
        (α_ _ _ _).hom ≫ (s ⊗ s') ◁ J
    rw [Category.assoc, associator_naturality_assoc, MonoidalCategory.tensorHom_def' _
      (claspMany η ev N), ← MonoidalCategory.whiskerLeft_comp_assoc, ih,
      ← id_tensorHom, ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom]
    simp

/-- The first pair of two pairs, and the second, crosswise. -/
def pairsShuffle (S T S' T' : C) : (S ⊗ T) ⊗ (S' ⊗ T') ≅ (S ⊗ S') ⊗ (T ⊗ T') :=
  α_ S T (S' ⊗ T') ≪≫ whiskerLeftIso S ((α_ T S' T').symm ≪≫ whiskerRightIso (β_ T S') T' ≪≫
    α_ S' T T') ≪≫ (α_ S S' (T ⊗ T')).symm

/-- One more arc in the gathering of two rows. -/
theorem gather_step {a a' A B A' S T U V S' T' : C} (J : A ⊗ B ⟶ A') (G₁ : A ⟶ S ⊗ T)
    (G₂ : B ⟶ U ⊗ V) (μ : S ⊗ U ⟶ S') (ν : T ⊗ V ⟶ T') (G : A' ⟶ S' ⊗ T')
    (ih : J ≫ G = (G₁ ⊗ₘ G₂) ≫ (pairsShuffle S T U V).hom ≫ (μ ⊗ₘ ν)) :
    ((α_ (a ⊗ a') A B).hom ≫ (a ⊗ a') ◁ J) ≫ ((a ⊗ a') ◁ G ≫ (α_ a a' _).hom ≫
        a ◁ ((α_ a' S' T').inv ≫ (β_ a' S').hom ▷ T' ≫ (α_ S' a' T').hom) ≫
        (α_ a S' _).inv) =
      (((a ⊗ a') ◁ G₁ ≫ (α_ a a' _).hom ≫
          a ◁ ((α_ a' S T).inv ≫ (β_ a' S).hom ▷ T ≫ (α_ S a' T).hom) ≫ (α_ a S _).inv) ⊗ₘ G₂) ≫
        (pairsShuffle (a ⊗ S) (a' ⊗ T) U V).hom ≫
          (((α_ a S U).hom ≫ a ◁ μ) ⊗ₘ ((α_ a' T V).hom ≫ a' ◁ ν)) := by
  calc _ = (α_ (a ⊗ a') A B).hom ≫ (a ⊗ a') ◁ (J ≫ G) ≫ (α_ a a' _).hom ≫
        a ◁ ((α_ a' S' T').inv ≫ (β_ a' S').hom ▷ T' ≫ (α_ S' a' T').hom) ≫
        (α_ a S' _).inv := by simp
    _ = 𝟙 _ ⊗≫ (a ⊗ a') ◁ (G₁ ⊗ₘ G₂) ⊗≫ (a ⊗ a' ⊗ S) ◁ (β_ T U).hom ▷ V ⊗≫
        a ◁ ((a' ◁ μ ≫ (β_ a' S').hom) ▷ (T ⊗ V)) ⊗≫ (a ⊗ S' ⊗ a') ◁ ν ⊗≫ 𝟙 _ := by
      rw [ih]
      simp only [pairsShuffle, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.symm_hom, MonoidalCategory.tensorHom_def μ]
      calc _ = 𝟙 _ ⊗≫ (a ⊗ a') ◁ (G₁ ⊗ₘ G₂) ⊗≫ (a ⊗ a' ⊗ S) ◁ (β_ T U).hom ▷ V ⊗≫
            a ◁ ((a' ◁ μ) ▷ (T ⊗ V) ≫ (a' ⊗ S') ◁ ν ≫ (β_ a' S').hom ▷ T') ⊗≫ 𝟙 _ := by
            monoidal
        _ = _ := by rw [whisker_exchange (β_ a' S').hom ν]; monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ a') ◁ (G₁ ⊗ₘ G₂) ⊗≫
        a ◁ (((a' ⊗ S) ◁ (β_ T U).hom ≫ (β_ a' S).hom ▷ (U ⊗ T)) ▷ V) ⊗≫
        (a ⊗ S) ◁ (β_ a' U).hom ▷ (T ⊗ V) ⊗≫ a ◁ (μ ▷ (a' ⊗ (T ⊗ V))) ⊗≫
        (a ⊗ S' ⊗ a') ◁ ν ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
      monoidal
    _ = _ := by
      rw [whisker_exchange, show
        ((((a ⊗ a') ◁ G₁ ≫ (α_ a a' (S ⊗ T)).hom ≫
            a ◁ ((α_ a' S T).inv ≫ (β_ a' S).hom ▷ T ≫ (α_ S a' T).hom) ≫
              (α_ a S _).inv)) ⊗ₘ G₂) =
          ((a ⊗ a') ◁ G₁ ⊗ₘ G₂) ≫ ((α_ a a' (S ⊗ T)).hom ≫
            a ◁ ((α_ a' S T).inv ≫ (β_ a' S).hom ▷ T ≫ (α_ S a' T).hom) ≫
              (α_ a S _).inv) ▷ (U ⊗ V) by
        simp only [MonoidalCategory.tensorHom_def']; monoidal]
      simp only [pairsShuffle, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.symm_hom, MonoidalCategory.tensorHom_def, BraidedCategory.braiding_tensor_left_hom]
      monoidal

/-- Two gathered rows are one. -/
theorem gatherIso_rowsIso (s s' : C) : ∀ (m n N : ℕ) (h : m + n = N),
    ((rowsIso s s' m n).hom ≫ eqToHom (congrArg (arcsObj s s') h)) ≫ (gatherIso s s' N).hom =
      ((gatherIso s s' m).hom ⊗ₘ (gatherIso s s' n).hom) ≫ (pairsShuffle _ _ _ _).hom ≫
        (((strandsAppend s m n).hom ≫
            eqToHom (congrArg (fun i => prodList (List.replicate i s)) h)) ⊗ₘ
          ((strandsAppend s' m n).hom ≫
            eqToHom (congrArg (fun i => prodList (List.replicate i s')) h)))
  | 0, n, N, h => by
    obtain rfl : n = N := by omega
    rw [rowsIso_zero s s' h, strandsAppend_zero s h, strandsAppend_zero s' h]
    obtain ⟨G, hG⟩ : ∃ G, G = (gatherIso s s' n).hom := ⟨_, rfl⟩
    rw [← hG]
    show (λ_ _).hom ≫ G = ((λ_ (𝟙_ C)).inv ⊗ₘ G) ≫ (pairsShuffle (𝟙_ C) (𝟙_ C) _ _).hom ≫
      ((λ_ _).hom ⊗ₘ (λ_ _).hom)
    simp only [pairsShuffle, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.symm_hom, MonoidalCategory.tensorHom_def, braiding_tensorUnit_left]
    monoidal
  | m + 1, n, 0, h => absurd h (by omega)
  | m + 1, n, N + 1, h => by
    have h0 : m + n = N := by omega
    rw [rowsIso_succ s s' h0 h, strandsAppend_succ s h0 h, strandsAppend_succ s' h0 h]
    exact gather_step _ _ _ _ _ _ (gatherIso_rowsIso s s' m n N h0)

/-- A clasped row on gathered legs. -/
theorem clasped_eq_gather (m : ℕ)
    (f : prodList (List.replicate m s) ⟶ prodList (List.replicate m s)) :
    clasped η ev m f = cupsMany η m ≫ (gatherIso s s' m).hom ≫
      f ▷ prodList (List.replicate m s') ≫ (gatherIso s s' m).inv ≫ claspMany η ev m := by
  rw [clasped, legsMap_eq]
  monoidal

/-- Morphisms of the first legs of two gathered rows are one of the first legs of one. -/
theorem gathered_beside {A B A' S T U V S' T' : C} (c₁ : 𝟙_ C ⟶ A) (c₂ : 𝟙_ C ⟶ B)
    (k₁ : A ⟶ A) (k₂ : B ⟶ B) (f : S ⟶ S) (g : U ⟶ U) (G₁ : A ≅ S ⊗ T) (G₂ : B ≅ U ⊗ V)
    (G : A' ≅ S' ⊗ T') (J : A ⊗ B ≅ A') (μ : S ⊗ U ≅ S') (ν : T ⊗ V ≅ T') (c : 𝟙_ C ⟶ A')
    (k : A' ⟶ A') (hc : c = (λ_ (𝟙_ C)).inv ≫ (c₁ ⊗ₘ c₂) ≫ J.hom)
    (hk : J.hom ≫ k = (k₁ ⊗ₘ k₂) ≫ J.hom)
    (hG : J.hom ≫ G.hom = (G₁.hom ⊗ₘ G₂.hom) ≫ (pairsShuffle S T U V).hom ≫ (μ.hom ⊗ₘ ν.hom)) :
    c ≫ G.hom ≫ (μ.inv ≫ (f ⊗ₘ g) ≫ μ.hom) ▷ T' ≫ G.inv ≫ k =
      (λ_ (𝟙_ C)).inv ≫ ((c₁ ≫ G₁.hom ≫ f ▷ T ≫ G₁.inv ≫ k₁) ⊗ₘ
        (c₂ ≫ G₂.hom ≫ g ▷ V ≫ G₂.inv ≫ k₂)) ≫ J.hom := by
  have e₁ : (μ.hom ⊗ₘ ν.hom) ≫ (μ.inv ≫ (f ⊗ₘ g) ≫ μ.hom) ▷ T' =
      (f ⊗ₘ g) ▷ (T ⊗ V) ≫ (μ.hom ⊗ₘ ν.hom) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Iso.hom_inv_id_assoc, Category.comp_id, Category.id_comp]
  have e₂ : (pairsShuffle S T U V).hom ≫ (f ⊗ₘ g) ▷ (T ⊗ V) =
      (f ▷ T ⊗ₘ g ▷ V) ≫ (pairsShuffle S T U V).hom := by
    simp only [pairsShuffle, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.symm_hom, MonoidalCategory.tensorHom_def]
    calc _ = 𝟙 _ ⊗≫ (S ◁ (β_ T U).hom ▷ V ≫ f ▷ ((U ⊗ T) ⊗ V)) ⊗≫
          S ◁ g ▷ (T ⊗ V) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ f ▷ ((T ⊗ U) ⊗ V) ⊗≫
          S ◁ (((β_ T U).hom ≫ g ▷ T) ▷ V) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [← BraidedCategory.braiding_naturality_right]; monoidal
  have hG' : (pairsShuffle S T U V).hom ≫ (μ.hom ⊗ₘ ν.hom) ≫ G.inv =
      (G₁.inv ⊗ₘ G₂.inv) ≫ J.hom := by
    rw [← cancel_epi (G₁.hom ⊗ₘ G₂.hom), ← cancel_mono G.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hG]
    simp
  subst hc
  simp only [Category.assoc]
  rw [reassoc_of% hG, reassoc_of% e₁, reassoc_of% e₂, reassoc_of% hG', hk]
  simp

private theorem braidMap_besideBraid' {m n : ℕ} (A B L : List C) (hA : A.length = m)
    (hB : B.length = n) (h : A ++ B = L) (hL : L.length = m + n) (c : ↥(PureBraidGroup m))
    (d : ↥(PureBraidGroup n)) :
    braidMap L hL (besideBraid c d) =
      (appendIso A B ≪≫ eqToIso (congrArg prodList h)).inv ≫
        (braidMap A hA c ⊗ₘ braidMap B hB d) ≫
        (appendIso A B ≪≫ eqToIso (congrArg prodList h)).hom := by
  subst hA hB h
  simpa using braidMap_besideBraid A B c d

/-- **The clasped row of two braids side by side is the two rows side by side.** -/
theorem clasped_besideBraid {m n : ℕ} (c : ↥(PureBraidGroup m)) (d : ↥(PureBraidGroup n)) :
    clasped η ev (m + n)
        (braidMap (List.replicate (m + n) s) List.length_replicate (besideBraid c d)) =
      (λ_ (𝟙_ C)).inv ≫
        (clasped η ev m (braidMap (List.replicate m s) List.length_replicate c) ⊗ₘ
          clasped η ev n (braidMap (List.replicate n s) List.length_replicate d)) ≫
        (rowsIso s s' m n).hom := by
  rw [braidMap_besideBraid' (List.replicate m s) (List.replicate n s) _ List.length_replicate
    List.length_replicate (List.replicate_add m n s).symm]
  simp only [clasped_eq_gather]
  refine gathered_beside _ _ _ _ _ _ _ _ _ _ (strandsAppend s m n) (strandsAppend s' m n) _ _
    ?_ ?_ ?_
  · simpa using (cupsMany_rowsIso η m n _ rfl).symm
  · simpa using claspMany_rowsIso η ev m n _ rfl
  · simpa using gatherIso_rowsIso s s' m n _ rfl

/-- **The braid of a slot seen from a place among its strands**, to which a word of crossings
carries the strands from that of the first. -/
theorem exists_braidMap_slot {i m : ℕ}
    {κ : prodList (List.replicate m s) ⊗ s ≅ prodList (List.replicate (m + 1) s)}
    {w : List (ℕ × Bool)}
    (hw : crossTo w (List.replicate (m + 1) s) = ⟨List.replicate (m + 1) s,
      (β_ (prodList (List.replicate m s)) s).inv ≫ κ.hom⟩)
    {c : ↥(PureBraidGroup (m + 1))} (hc : c ∈ pureLCS (m + 1) i) :
    ∃ (v : List (Fin (m + 1 - 1) × Bool))
      (hv : BraidGroup.mk (m + 1) (FreeGroup.mk v) ∈ PureBraidGroup (m + 1)),
      (⟨_, hv⟩ : ↥(PureBraidGroup (m + 1))) ∈ pureLCS (m + 1) i ∧
      κ.hom ≫ braidMap (List.replicate (m + 1) s) List.length_replicate c ≫ κ.inv =
        headFamily (positions v) (List.replicate m s) s := by
  let γ := BraidGroup.mk (m + 1) (FreeGroup.mk (braidWordOf (m + 1) w))
  have hz : MulAut.conjNormal γ⁻¹ c ∈ pureLCS (m + 1) i :=
    Subgroup.map_mem_lowerCentralSeries (MulAut.conjNormal γ⁻¹).toMonoidHom le_top hc
  obtain ⟨q, hq⟩ := BraidGroup.mk_surjective (m + 1) (MulAut.conjNormal γ⁻¹ c).1
  have hv : BraidGroup.mk (m + 1) (FreeGroup.mk q.toWord) = (MulAut.conjNormal γ⁻¹ c).1 := by
    rw [FreeGroup.mk_toWord, hq]
  refine ⟨q.toWord, hv ▸ (MulAut.conjNormal γ⁻¹ c).2, ?_, ?_⟩
  · rwa [show (⟨_, _⟩ : ↥(PureBraidGroup (m + 1))) = MulAut.conjNormal γ⁻¹ c from Subtype.ext hv]
  have h := bandsHom_conj (L := List.replicate (m + 1) s) List.length_replicate
    List.length_replicate ((crossTo_positions_braidWordOf w _ List.length_replicate).trans hw)
    (w := MulAut.conjNormal γ⁻¹ c) (z := c) (by
      rw [MulAut.conjNormal_apply, inv_inv, mul_assoc, mul_inv_cancel_left])
  have hW : braidMap (List.replicate (m + 1) s) List.length_replicate
      (MulAut.conjNormal γ⁻¹ c) = wordMap (positions q.toWord) (List.replicate (m + 1) s) := by
    rw [← show (⟨_, hv ▸ (MulAut.conjNormal γ⁻¹ c).2⟩ : ↥(PureBraidGroup (m + 1))) = _ from
      Subtype.ext hv]
    exact bandsHom_mk _ _ _ _
  change _ ≫ braidMap _ _ _ = braidMap _ _ _ ≫ _ at h
  rw [hW] at h
  have key : ∀ {P Q R : C} (e : P ≅ Q) (b : P ≅ R) (W : R ⟶ R) (B : Q ⟶ Q),
      (b.inv ≫ e.hom) ≫ B = W ≫ b.inv ≫ e.hom →
        e.hom ≫ B ≫ e.inv = b.hom ≫ W ≫ b.inv := fun e b W B h => by
    rw [← cancel_epi b.inv, ← cancel_mono e.hom]
    simpa using h
  exact key κ _ _ _ h

end FiniteTypeFoundations.LinkedRings

end
