/-
Operations on single bands as event families.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.CrossList
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Plat

/-!
# Twisted bands

When framed rings are twists, a twist of one band is an event family in that band.  So operations
made of twists, one on each band of a list, are an event family in each band; on the legs of a row
of arcs they are passed to the caps.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.bandOps`: one operation on each band of a list.
* `FiniteTypeFoundations.LinkedRings.pairOps`: operations for the first legs of a row of arcs.

## Main results

* `FiniteTypeFoundations.LinkedRings.isEventFamily_twistSign`,
  `FiniteTypeFoundations.LinkedRings.isEventFamilyEach_bandOps`.
* `FiniteTypeFoundations.LinkedRings.bandOps_pairOps_capsList`.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- One operation on each band of a list. -/
def bandOps : List (∀ a : C, a ⟶ a) → ∀ P : List C, prodList P ⟶ prodList P
  | [], P => 𝟙 (prodList P)
  | _ :: _, [] => 𝟙 (prodList [])
  | ψ :: ψs, a :: P => ψ a ⊗ₘ bandOps ψs P

/-- Operations for the first legs of a row of arcs, nothing for the others. -/
def pairOps : ∀ {n : ℕ}, (Fin n → ∀ a : C, a ⟶ a) → List (∀ a : C, a ⟶ a)
  | 0, _ => []
  | _ + 1, ψ => ψ 0 :: (fun a => 𝟙 a) :: pairOps fun i => ψ i.succ

/-- On the legs, the operations go to the caps. -/
theorem bandOps_pairOps_capsList {s s' : C} : ∀ {n : ℕ} (ψ : Fin n → ∀ a : C, a ⟶ a)
    (κ : Fin n → (s ⊗ s' ⟶ 𝟙_ C)),
    bandOps (pairOps ψ) (legsList s s' n) ≫ (legsIso s s' n).hom ≫ capsList κ =
      (legsIso s s' n).hom ≫ capsList fun i => ψ i s ▷ s' ≫ κ i
  | 0, ψ, κ => Category.id_comp (X := prodList ([] : List C)) _
  | n + 1, ψ, κ => by
    have ih := bandOps_pairOps_capsList (fun i => ψ i.succ) fun i => κ i.succ
    obtain ⟨K, hK⟩ : ∃ K, K = (legsIso s s' n).hom ≫ capsList fun i => κ i.succ := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = bandOps (pairOps fun i => ψ i.succ) (legsList s s' n) := ⟨_, rfl⟩
    show (ψ 0 s ⊗ₘ (𝟙 s' ⊗ₘ bandOps (pairOps fun i => ψ i.succ) (legsList s s' n))) ≫
        ((s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' (arcsObj s s' n)).inv) ≫
          (κ 0 ⊗ₘ capsList fun i => κ i.succ) ≫ (λ_ (𝟙_ C)).hom) =
      (s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' (arcsObj s s' n)).inv) ≫
        (ψ 0 s ▷ s' ≫ κ 0 ⊗ₘ capsList fun i => ψ i.succ s ▷ s' ≫ κ i.succ) ≫ (λ_ (𝟙_ C)).hom
    have e₁ : ∀ {A : C} (f : prodList (legsList s s' n) ⟶ A) (g : A ⟶ 𝟙_ C)
        (k : s ⊗ s' ⟶ 𝟙_ C),
        (s ◁ s' ◁ f ≫ (α_ s s' A).inv) ≫ (k ⊗ₘ g) =
          (α_ s s' _).inv ≫ (k ⊗ₘ f ≫ g) := fun f g k => by
      simp only [tensorHom_def', Category.assoc]
      monoidal
    simp only [Category.assoc] at e₁ ⊢
    rw [reassoc_of% (e₁ (legsIso s s' n).hom (capsList fun i => κ i.succ) (κ 0)),
      reassoc_of% (e₁ (legsIso s s' n).hom (capsList fun i => ψ i.succ s ▷ s' ≫ κ i.succ)
        (ψ 0 s ▷ s' ≫ κ 0)), ← ih, ← hT, ← hK, associator_inv_naturality_assoc,
      tensorHom_id, tensorHom_comp_tensorHom_assoc]

variable [BraidedCategory C] {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}

/-- Families in each band compose. -/
theorem IsEventFamilyEach.comp {X Y Z : C} {m : ℕ}
    {F : ∀ P : List C, X ⊗ prodList P ⟶ Y ⊗ prodList P}
    {G : ∀ P : List C, Y ⊗ prodList P ⟶ Z ⊗ prodList P}
    (hF : IsEventFamilyEach Ψ m F) (hG : IsEventFamilyEach Ψ m G) :
    IsEventFamilyEach Ψ m fun P : List C => F P ≫ G P :=
  fun l r hm => ((hF l r hm).comp (hG l r hm)).congr fun a => by simp

/-- **One operation on each band is an event family in each band**, if each of them is one. -/
theorem isEventFamilyEach_bandOps (ψs : List (∀ a : C, a ⟶ a))
    (hψ : ∀ ψ ∈ ψs, ∀ X : C, IsEventFamily Ψ fun a => X ◁ ψ a) (X : C) (m : ℕ) :
    IsEventFamilyEach Ψ m fun P : List C => X ◁ bandOps ψs P := by
  intro l r hm
  clear hm
  induction ψs generalizing l X with
  | nil =>
    exact (isEventFamily_whiskerRight (𝟙 (X ⊗ prodList (l ++ r)))).congr fun a => by
      dsimp only
      simp [bandOps]
  | cons ψ ψs ih =>
    cases l with
    | nil =>
      refine ((hψ ψ List.mem_cons_self (X ⊗ prodList r)).comp
        (isEventFamily_whiskerRight (X ◁ bandOps ψs r))).congr fun a => ?_
      show _ = (α_ X (prodList r) a).hom ≫ X ◁ (β_ (prodList r) a).hom ≫
        X ◁ (ψ a ⊗ₘ bandOps ψs r) ≫ X ◁ (β_ (prodList r) a).inv ≫ (α_ X (prodList r) a).inv
      rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
        ← BraidedCategory.braiding_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        tensorHom_def']
      monoidal
    | cons b l =>
      refine ((isEventFamily_whiskerRight (X ◁ (ψ b ▷ prodList (l ++ r)))).comp
        (((isEventFamily_whiskerRight ((α_ X b (prodList (l ++ r))).inv)).comp
          (ih (fun φ h => hψ φ (List.mem_cons_of_mem _ h)) (X ⊗ b) l)).comp
            (isEventFamily_whiskerRight ((α_ X b (prodList (l ++ r))).hom)))).congr fun a => ?_
      obtain ⟨f, hf⟩ : ∃ f : prodList (l ++ a :: r) ⟶ prodList (l ++ a :: r),
          f = bandOps ψs (l ++ a :: r) := ⟨_, rfl⟩
      show _ = (α_ X (b ⊗ prodList (l ++ r)) a).hom ≫
        X ◁ ((α_ b (prodList (l ++ r)) a).hom ≫ b ◁ (bandAt l r a).hom) ≫
          X ◁ (ψ b ⊗ₘ bandOps ψs (l ++ a :: r)) ≫
          X ◁ (b ◁ (bandAt l r a).inv ≫ (α_ b (prodList (l ++ r)) a).inv) ≫
            (α_ X (b ⊗ prodList (l ++ r)) a).inv
      dsimp only
      rw [← hf, tensorHom_def (ψ b)]
      calc _ = 𝟙 _ ⊗≫ X ◁ (ψ b ▷ (prodList (l ++ r) ⊗ a) ≫ b ◁ (bandAt l r a).hom) ⊗≫
            X ◁ b ◁ f ⊗≫ X ◁ b ◁ (bandAt l r a).inv ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal

variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C) {θ : 𝟭 C ≅ 𝟭 C}

/-- **A twist of the variable is an event family**, when framed rings are twists. -/
theorem isEventFamily_twistSign
    (hring : ∀ e σ X, SlotEq Ψ (closeLoop η ev (clasp σ X s ≫ X ◁ twistSign θ e s))
      (twistSign θ (!e) X)) (e : Bool) (X : C) :
    IsEventFamily Ψ fun a => X ◁ twistSign θ e a := by
  have hc : IsEventFamily Ψ fun a =>
      chain η ev (Pivotal.monodromy (𝟙_ C) s ≫ 𝟙_ C ◁ twistSign θ (!e) s) (clasp false s' a) :=
    ⟨_, _, _, _, fun a => .of_eq (chain_clasp_false_eq_eventForm η ev _ a)⟩
  have h : IsEventFamily Ψ fun a => twistSign θ e (𝟙_ C ⊗ a) := by
    obtain ⟨Q', Q, U, c, hU⟩ := hc
    refine ⟨Q', Q, U, c, fun a => ?_⟩
    have h := (hring (!e) true (𝟙_ C ⊗ a)).symm
    rw [Bool.not_not] at h
    exact h.trans ((SlotEq.of_eq
      (closeLoop_monodromy_tensor η ev (𝟙_ C) a (twistSign θ (!e) s))).trans (hU a))
  refine (((isEventFamily_whiskerRight (ρ_ X).inv).comp (h.whiskerLeft X)).comp
    (isEventFamily_whiskerRight (ρ_ X).hom)).congr fun a => ?_
  have h := twistSign_naturality (θ := θ) e (λ_ a).hom
  rw [show twistSign θ e (𝟙_ C ⊗ a) = ((λ_ a).hom ≫ twistSign θ e a) ≫ (λ_ a).inv by
    rw [h, Category.assoc, Iso.hom_inv_id, Category.comp_id]]
  monoidal

end FiniteTypeFoundations.LinkedRings

end
