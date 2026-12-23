/-
A leaf at the front of a plat inside the event of its arc.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.LeafSlot

/-!
# A leaf inside an event

An arc is born on a deep family, clasped, and its further arc is the first two bands of a pure
braid, twisted and capped.  The twist goes over to two more bands, the leg which meets the clasp
is straightened, and the object of the event form of the family takes its place: what is left is
a pure braid with that object as first band, and twists of it for those of the first band.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.leafArc`: an arc born on a family, clasped.

## Main results

* `FiniteTypeFoundations.LinkedRings.leafArc_slotEq_inEvent`: the object takes the leg.
* `FiniteTypeFoundations.LinkedRings.exists_absorbTwist`: the twist goes over to more bands.
* `FiniteTypeFoundations.LinkedRings.exists_leafEvent`: the leaf inside the event.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

/-- An arc whose first leg runs through `F`, clasped with a further arc. -/
def leafArc (X : C) (F : X ⊗ s ⟶ X ⊗ s) : X ⟶ X ⊗ (s ⊗ s') :=
  (ρ_ X).inv ≫ X ◁ η ≫ (α_ X s s').inv ≫ F ▷ s' ≫ (α_ X s s').hom ≫ X ◁ claspArcs η ev

include hpair in
/-- **The object of an event takes the leg of the further arc.** -/
theorem leafArc_slotEq_inEvent {X Q' Q : C} {F : X ⊗ s ⟶ X ⊗ s} (U : X ⟶ X ⊗ (Q' ⊗ Q))
    (cc : Q' ⊗ Q ⟶ 𝟙_ C) (hF : SlotEq Ψ F (eventForm U cc s)) (M : List C)
    (y : ↥(PureBraidGroup (M.length + 2))) :
    SlotEq Ψ (leafArc η ev X F ▷ prodList M ≫ (α_ X (s ⊗ s') (prodList M)).hom ≫
        X ◁ ((β_ (prodList M) (s ⊗ s')).inv ≫ pairBands M y s s' ≫ prodList M ◁ ev ≫
          (ρ_ (prodList M)).hom))
      (inEvent U cc ((β_ (prodList M) Q).inv ≫ straightLeg η ev (pairBands M y) Q ≫
        (β_ (prodList M) Q).hom)) := by
  let P := prodList M
  have h₁ := isEventFamily_pairBands_fst η ev hpair M y (Ψ := Ψ) (s := s)
  have h₂ := isEventFamily_pairBands_snd η ev hpair M y (Ψ := Ψ)
  obtain ⟨σs, hσs⟩ : ∃ σs, σs = straightLeg η ev (pairBands M y) s := ⟨_, rfl⟩
  obtain ⟨σQ, hσQ⟩ : ∃ σQ, σQ = straightLeg η ev (pairBands M y) Q := ⟨_, rfl⟩
  rw [← hσQ]
  -- the family is its event, and the leg meets the cap
  have hstep : SlotEq Ψ (leafArc η ev X F ▷ P ≫ (α_ X (s ⊗ s') P).hom ≫
      X ◁ ((β_ P (s ⊗ s')).inv ≫ pairBands M y s s' ≫ P ◁ ev ≫ (ρ_ P).hom))
      (leafArc η ev X (eventForm U cc s) ▷ P ≫ (α_ X (s ⊗ s') P).hom ≫
        X ◁ ((β_ P (s ⊗ s')).inv ≫ (α_ P s s').inv ≫ σs ▷ s' ≫ (α_ P s s').hom ≫
          P ◁ ev ≫ (ρ_ P).hom)) := by
    refine SlotEq.comp ((((((hF.whiskerRight s').comp_right _).comp_left _).comp_left _).comp_left
      _).whiskerRight P) ((SlotEq.comp_left ?_ _).whiskerLeft X |>.comp_left _)
    refine ((SlotEq.of_eq (Category.assoc _ _ _).symm).trans
      ((straightLeg_slotEq η ev hpair h₂ s s' ev).comp_right (ρ_ P).hom)).trans (.of_eq ?_)
    rw [hσs]; simp only [Category.assoc]; rfl
  refine hstep.trans ?_
  -- the hook which is born on the object
  let N : Q ⟶ Q ⊗ (s ⊗ s') := (ρ_ Q).inv ≫ Q ◁ η ≫ (α_ Q s s').inv ≫
    Pivotal.monodromy Q s ▷ s' ≫ (α_ Q s s').hom ≫ Q ◁ claspArcs η ev
  let Y : (s ⊗ s') ⊗ P ⟶ P := (β_ P (s ⊗ s')).inv ≫ (α_ P s s').inv ≫ σs ▷ s' ≫
    (α_ P s s').hom ≫ P ◁ ev ≫ (ρ_ P).hom
  let W : P ⊗ (s ⊗ s') ⟶ P := (α_ P s s').inv ≫ σs ▷ s' ≫ (α_ P s s').hom ≫ P ◁ ev ≫ (ρ_ P).hom
  let J : Q ⟶ (s ⊗ s') ⊗ Q := cohookBand η Q ≫ claspArcs η ev ▷ Q
  have hN : N = J ≫ (β_ (s ⊗ s') Q).hom := by
    have hη : η ▷ Q = (λ_ Q).hom ≫ (ρ_ Q).inv ≫ Q ◁ η ≫ (β_ Q (s ⊗ s')).hom := by
      rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
      simp
    have e : cohookBand η Q ≫ (β_ (s ⊗ s') Q).hom = (ρ_ Q).inv ≫ Q ◁ η ≫ (α_ Q s s').inv ≫
        Pivotal.monodromy Q s ▷ s' ≫ (α_ Q s s').hom := by
      calc _ = (λ_ Q).inv ≫ η ▷ Q ⊗≫ s ◁ ((β_ Q s').inv ≫
            ((β_ s' Q).inv ≫ (β_ s' Q).hom)) ⊗≫ (β_ s Q).hom ▷ s' ⊗≫ 𝟙 (Q ⊗ (s ⊗ s')) := by
            simp only [cohookBand, clasp,
              BraidedCategory.braiding_tensor_left_hom]
            monoidal
        _ = (ρ_ Q).inv ≫ Q ◁ η ⊗≫ (β_ Q s).hom ▷ s' ⊗≫
            s ◁ ((β_ Q s').hom ≫ (β_ Q s').inv) ⊗≫ (β_ s Q).hom ▷ s' ⊗≫
              𝟙 (Q ⊗ (s ⊗ s')) := by
            rw [Iso.inv_hom_id, hη, BraidedCategory.braiding_tensor_right_hom]
            monoidal
        _ = _ := by rw [Iso.hom_inv_id, Pivotal.monodromy]; monoidal
    simp only [N, J, Category.assoc, BraidedCategory.braiding_naturality_left]
    rw [reassoc_of% e]
  have hswap : (N ▷ P) ≫ (α_ Q (s ⊗ s') P).hom ≫ Q ◁ Y =
      (β_ P Q).inv ≫ (P ◁ J ⊗≫ W ▷ Q) ≫ (β_ P Q).hom := by
    have h₃ : W ▷ Q ≫ (β_ P Q).hom = (β_ (P ⊗ (s ⊗ s')) Q).hom ≫ Q ◁ W :=
      BraidedCategory.braiding_naturality_left W Q
    have h₄ : P ◁ N ≫ (β_ P (Q ⊗ (s ⊗ s'))).hom = (β_ P Q).hom ≫ N ▷ P :=
      BraidedCategory.braiding_naturality_right P N
    rw [← cancel_epi (β_ P Q).hom, Iso.hom_inv_id_assoc, ← reassoc_of% h₄, hN]
    simp only [Category.assoc, monoidalComp, h₃]
    rw [BraidedCategory.braiding_tensor_left_hom P (s ⊗ s') Q,
      BraidedCategory.braiding_tensor_right_hom P Q (s ⊗ s')]
    simp only [Y, W]
    symm
    calc _ = 𝟙 _ ⊗≫ P ◁ (J ≫ (β_ (s ⊗ s') Q).hom) ⊗≫ (β_ P Q).hom ▷ (s ⊗ s') ⊗≫
          Q ◁ W := by simp only [W]; monoidal
      _ = 𝟙 _ ⊗≫ P ◁ (J ≫ (β_ (s ⊗ s') Q).hom) ⊗≫ (β_ P Q).hom ▷ (s ⊗ s') ⊗≫
          Q ◁ (((β_ P (s ⊗ s')).hom ≫ (β_ P (s ⊗ s')).inv) ≫ W) := by
            rw [Iso.hom_inv_id, Category.id_comp]
      _ = _ := by simp only [W]; monoidal
  have hG := isEventFamily_straightLeg η ev hpair h₁
  have hcore : SlotEq Ψ (N ▷ P ≫ (α_ Q (s ⊗ s') P).hom ≫ Q ◁ Y)
      ((β_ P Q).inv ≫ σQ ≫ (β_ P Q).hom) := by
    rw [hswap, hσQ]
    refine (((SlotEq.of_eq ?_).trans (hG.cohookClasp η ev hpair Q)).comp_right _).comp_left _
    simp only [J, W, hσs]
    monoidal
  refine (SlotEq.of_eq ?_).trans (SlotEq.inEvent U cc hcore)
  -- the arc inside the event
  let Y' := claspArcs η ev ▷ P ≫ Y
  calc _ = 𝟙 _ ⊗≫ (X ◁ η ≫ U ▷ (s ⊗ s')) ▷ P ⊗≫
        X ◁ Q' ◁ Pivotal.monodromy Q s ▷ (s' ⊗ P) ⊗≫
        X ◁ (cc ▷ ((s ⊗ s') ⊗ P) ≫ 𝟙_ C ◁ Y') ⊗≫ 𝟙 (X ⊗ P) := by
        simp only [leafArc, eventForm, Y', Y]; monoidal
    _ = 𝟙 _ ⊗≫ (U ▷ 𝟙_ C ≫ (X ⊗ (Q' ⊗ Q)) ◁ η) ▷ P ⊗≫
        X ◁ Q' ◁ Pivotal.monodromy Q s ▷ (s' ⊗ P) ⊗≫
        X ◁ ((Q' ⊗ Q) ◁ Y' ≫ cc ▷ P) ⊗≫ 𝟙 (X ⊗ P) := by
        rw [whisker_exchange, whisker_exchange]
    _ = _ := by simp only [inEvent, N, Y']; monoidal

/-- **The twist of the first band goes over to two more bands.** -/
theorem exists_absorbTwist {ψ : s ⟶ s} {Q' Q : C} (U : 𝟙_ C ⟶ 𝟙_ C ⊗ (Q' ⊗ Q))
    (c : Q' ⊗ Q ⟶ 𝟙_ C) (hψ : SlotEq Ψ (𝟙_ C ◁ ψ) (eventForm U c s)) (M : List C) :
    ∃ (φ : ↥(PureBraidGroup (M.length + 2)) →* ↥(PureBraidGroup ((Q' :: Q :: M).length + 2)))
      (u : ↥(PureBraidGroup ((Q' :: Q :: M).length + 2)))
      (e : prodList M ⟶ prodList (Q' :: Q :: M)) (d : prodList (Q' :: Q :: M) ⟶ prodList M),
      (∀ x, PureBraid.IsTwistAt 0 x → PureBraid.IsTwistAt 0 (φ x)) ∧
      ∀ y, SlotEq Ψ
        ((α_ s s' _).hom ≫ braidMap (s :: s' :: M) rfl y ≫ (α_ s s' _).inv ≫
          (ψ ▷ s' ≫ ev) ▷ prodList M ≫ (λ_ _).hom)
        ((s ⊗ s') ◁ e ≫ (α_ s s' _).hom ≫
          braidMap (s :: s' :: Q' :: Q :: M) rfl (u * φ y) ≫ (α_ s s' _).inv ≫
            ev ▷ prodList (Q' :: Q :: M) ≫ (λ_ _).hom ≫ d) := by
  let m := M.length + 2
  let g := carryBraid (m + 1 + 1) (blockWord true 2 [Q', Q].length)
  let cj : ↥(PureBraidGroup (m + 1 + 1)) →* ↥(PureBraidGroup (m + 1 + 1)) :=
    (MulAut.conjNormal (H := PureBraidGroup (m + 1 + 1)) g⁻¹).toMonoidHom
  let i₀ : Fin (m + 1 - 1) := ⟨0, by omega⟩
  let u₁ : ↥(PureBraidGroup (m + 1 + 1)) :=
    PureBraid.shiftHomPure (m + 1) ⟨BraidGroup.σ i₀ ^ 2, PureBraidGroup.σ_sq_mem i₀⟩
  let P := prodList M
  let e : P ⟶ Q' ⊗ (Q ⊗ P) := (λ_ P).inv ≫ (U ≫ (λ_ _).hom) ▷ P ≫ (α_ Q' Q P).hom
  let d : Q' ⊗ (Q ⊗ P) ⟶ P := (α_ Q' Q P).inv ≫ c ▷ P ≫ (λ_ P).hom
  refine ⟨cj.comp ((PureBraid.shiftHomPure (m + 1)).comp (PureBraid.shiftHomPure m)), cj u₁,
    e, d, fun x hx => ?_, fun y => ?_⟩
  · have hg : BraidGroup.toPerm (m + 1 + 1) g ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
      refine toPerm_carryBraid ?_
      have hr : List.range (m + 1 + 1) = List.range 2 ++ ((List.range 2).map (2 + ·) ++
          ((List.range M.length).map (2 + ·)).map (2 + ·)) := by
        rw [show m + 1 + 1 = 2 + (2 + M.length) by omega, List.range_add, List.range_add,
          List.map_append]
      rw [hr, show permuteBy (blockWord true 2 [Q', Q].length) _ = _ from
        permuteBy_blockWord true (List.range 2) ((List.range 2).map (2 + ·))
          (((List.range M.length).map (2 + ·)).map (2 + ·))]
      rfl
    have hs : PureBraid.IsTwistAt ((⟨2, by omega⟩ : Fin (m + 1 + 1)) : ℕ)
        (PureBraid.shiftHomPure (m + 1) (PureBraid.shiftHomPure m x)) := hx.shift.shift
    have h' := hs.conj g⁻¹
    rw [← hg, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h'
    exact h'
  · obtain ⟨ρy, hρy⟩ : ∃ ρy : s ⊗ (s' ⊗ P) ⟶ s ⊗ (s' ⊗ P),
        ρy = braidMap (s :: s' :: M) rfl y := ⟨_, rfl⟩
    obtain ⟨ρz, hρz⟩ : ∃ ρz : s ⊗ (s' ⊗ (Q' ⊗ (Q ⊗ P))) ⟶ s ⊗ (s' ⊗ (Q' ⊗ (Q ⊗ P))),
        ρz = braidMap (s :: s' :: Q' :: Q :: M) rfl
          (cj (u₁ * PureBraid.shiftHomPure (m + 1) (PureBraid.shiftHomPure m y))) := ⟨_, rfl⟩
    let κ : s ⊗ (s' ⊗ (Q' ⊗ (Q ⊗ P))) ⟶ Q' ⊗ (Q ⊗ (s ⊗ (s' ⊗ P))) :=
      𝟙 _ ⊗≫ (β_ (s ⊗ s') (Q' ⊗ Q)).hom ▷ P ⊗≫ 𝟙 _
    let Z : Q' ⊗ (Q ⊗ (s ⊗ (s' ⊗ P))) ⟶ Q' ⊗ (Q ⊗ (s ⊗ (s' ⊗ P))) :=
      Q' ◁ Q ◁ ρy ≫ Q' ◁ ((α_ Q s _).inv ≫ Pivotal.monodromy Q s ▷ (s' ⊗ P) ≫ (α_ Q s _).hom)
    have hcarry : κ ≫ Z = ρz ≫ κ := by
      have hw : crossTo (blockWord true 2 [Q', Q].length) (s :: s' :: Q' :: Q :: M) =
          ⟨Q' :: Q :: s :: s' :: M, κ⟩ := by
        refine (crossTo_pairBlock true s s' [Q', Q] M).trans (Sigma.ext rfl (heq_of_eq ?_))
        show s ◁ s' ◁ (Q' ◁ (Q ◁ (λ_ P).inv ≫ (α_ Q (𝟙_ C) P).inv) ≫ (α_ Q' _ P).inv) ≫
            (α_ s s' _).inv ≫ (α_ (s ⊗ s') (Q' ⊗ (Q ⊗ 𝟙_ C)) P).inv ≫
              (β_ (s ⊗ s') (Q' ⊗ (Q ⊗ 𝟙_ C))).hom ▷ P ≫
                (α_ (Q' ⊗ (Q ⊗ 𝟙_ C)) (s ⊗ s') P).hom ≫
                  (Q' ⊗ (Q ⊗ 𝟙_ C)) ◁ (α_ s s' P).hom ≫
                    ((α_ Q' _ _).hom ≫ Q' ◁ ((α_ Q (𝟙_ C) _).hom ≫ Q ◁ (λ_ _).hom)) = κ
        simp only [κ, BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right]
        monoidal
      have hc := comp_braidMap_carry (L := s :: s' :: Q' :: Q :: M)
        (M := Q' :: Q :: s :: s' :: M) (N := m + 1 + 1) rfl rfl hw
        (u₁ * PureBraid.shiftHomPure (m + 1) (PureBraid.shiftHomPure m y))
      have hZ : braidMap (Q' :: Q :: s :: s' :: M) rfl
          (u₁ * PureBraid.shiftHomPure (m + 1) (PureBraid.shiftHomPure m y)) = Z := by
        rw [braidMap_mul, braidMap_shift Q' (L := Q :: s :: s' :: M) (N := m + 1) rfl
            (p := PureBraid.shiftHomPure m y) (PureBraid.coe_shiftHomPure _),
          braidMap_shift Q (L := s :: s' :: M) (N := m) rfl (p := y)
            (PureBraid.coe_shiftHomPure _),
          braidMap_shift Q' (L := Q :: s :: s' :: M) (N := m + 1) rfl
            (p := (⟨BraidGroup.σ i₀ ^ 2, PureBraidGroup.σ_sq_mem i₀⟩ :
              ↥(PureBraidGroup (m + 1)))) (PureBraid.coe_shiftHomPure _),
          braidMap_σ_sq Q s (s' :: M) rfl i₀ rfl, ← hρy]
        rfl
      rw [hZ] at hc
      rw [hρz]
      exact hc
    show SlotEq Ψ ((α_ s s' P).hom ≫ braidMap (s :: s' :: M) rfl y ≫ (α_ s s' P).inv ≫
        (ψ ▷ s' ≫ ev) ▷ P ≫ (λ_ P).hom)
      ((s ⊗ s') ◁ e ≫ (α_ s s' _).hom ≫
        braidMap (s :: s' :: Q' :: Q :: M) rfl (cj u₁ * cj _) ≫ (α_ s s' _).inv ≫
          ev ▷ (Q' ⊗ (Q ⊗ P)) ≫ (λ_ _).hom ≫ d)
    rw [← map_mul, ← hρy]
    erw [← hρz]
    refine (((((((((SlotEq.of_eq
      (show ψ = ((λ_ s).inv ≫ 𝟙_ C ◁ ψ) ≫ (λ_ s).hom by simp)).trans
        ((hψ.comp_left (λ_ s).inv).comp_right (λ_ s).hom)).whiskerRight s').comp_right
          ev).whiskerRight P).comp_right _).comp_left _).comp_left _).comp_left _).trans
            (.of_eq ?_)
    have hκ : (s ⊗ s') ◁ e ≫ (α_ s s' _).hom ≫ κ =
        (λ_ _).inv ≫ (U ≫ (λ_ _).hom) ▷ ((s ⊗ s') ⊗ P) ⊗≫ 𝟙 _ := by
      have hn : (s ⊗ s') ◁ (U ≫ (λ_ _).hom) ≫ (β_ (s ⊗ s') (Q' ⊗ Q)).hom =
          (β_ (s ⊗ s') (𝟙_ C)).hom ≫ (U ≫ (λ_ _).hom) ▷ (s ⊗ s') :=
        BraidedCategory.braiding_naturality_right _ _
      calc _ = 𝟙 _ ⊗≫ ((s ⊗ s') ◁ (U ≫ (λ_ _).hom) ≫ (β_ (s ⊗ s') (Q' ⊗ Q)).hom) ▷ P ⊗≫
            𝟙 _ := by simp only [e, κ]; monoidal
        _ = _ := by rw [hn, braiding_tensorUnit_right]; monoidal
    let κ' : Q' ⊗ (Q ⊗ (s ⊗ (s' ⊗ P))) ⟶ s ⊗ (s' ⊗ (Q' ⊗ (Q ⊗ P))) :=
      𝟙 _ ⊗≫ (β_ (s ⊗ s') (Q' ⊗ Q)).inv ▷ P ⊗≫ 𝟙 _
    have hz : ρz = κ ≫ Z ≫ κ' := by
      rw [reassoc_of% hcarry]
      calc ρz = ρz ⊗≫ ((β_ (s ⊗ s') (Q' ⊗ Q)).hom ≫ (β_ (s ⊗ s') (Q' ⊗ Q)).inv) ▷ P ⊗≫
            𝟙 _ := by rw [Iso.hom_inv_id]; monoidal
        _ = _ := by simp only [κ, κ']; monoidal
    have hκ' : κ' ≫ (α_ s s' _).inv ≫ ev ▷ (Q' ⊗ (Q ⊗ P)) ≫ (λ_ _).hom =
        Q' ◁ Q ◁ ((α_ s s' P).inv ≫ ev ▷ P ≫ (λ_ P).hom) := by
      have hn : (β_ (s ⊗ s') (Q' ⊗ Q)).inv ≫ ev ▷ (Q' ⊗ Q) =
          (Q' ⊗ Q) ◁ ev ≫ (β_ (𝟙_ C) (Q' ⊗ Q)).inv :=
        (BraidedCategory.braiding_inv_naturality_right (Q' ⊗ Q) ev).symm
      calc _ = 𝟙 _ ⊗≫ ((β_ (s ⊗ s') (Q' ⊗ Q)).inv ≫ ev ▷ (Q' ⊗ Q)) ▷ P ⊗≫ 𝟙 _ := by
            simp only [κ']; monoidal
        _ = _ := by rw [hn, braiding_inv_tensorUnit_left]; monoidal
    rw [hz]
    show (α_ s s' P).hom ≫ ρy ≫ (α_ s s' P).inv ≫
        ((((λ_ s).inv ≫ eventForm U c s) ≫ (λ_ s).hom) ▷ s' ≫ ev) ▷ P ≫ (λ_ P).hom =
      (s ⊗ s') ◁ e ≫ (α_ s s' (Q' ⊗ (Q ⊗ P))).hom ≫ (κ ≫ Z ≫ κ') ≫
        (α_ s s' (Q' ⊗ (Q ⊗ P))).inv ≫ ev ▷ (Q' ⊗ (Q ⊗ P)) ≫ (λ_ (Q' ⊗ (Q ⊗ P))).hom ≫ d
    rw [show ∀ {T : C} (x : s ⊗ (s' ⊗ (Q' ⊗ (Q ⊗ P))) ⟶ T),
      (κ ≫ Z ≫ κ') ≫ x = κ ≫ Z ≫ κ' ≫ x from fun x => by simp, reassoc_of% hκ']
    simp only [Category.assoc]
    rw [reassoc_of% hκ]
    simp only [Z, d, eventForm]
    calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ρy ≫ (U ≫ (λ_ _).hom) ▷ (s ⊗ (s' ⊗ P))) ⊗≫
          Q' ◁ Pivotal.monodromy Q s ▷ (s' ⊗ P) ⊗≫
          (c ▷ ((s ⊗ s') ⊗ P) ≫ 𝟙_ C ◁ (ev ▷ P)) ⊗≫ 𝟙 P := by monoidal
      _ = _ := by
          rw [whisker_exchange, ← whisker_exchange c]
          monoidal

include hpair in
/-- **The leaf inside the event**: a pure braid with the object as first band. -/
theorem exists_leafEvent {X Q' Q : C} {F : X ⊗ s ⟶ X ⊗ s} (U : X ⟶ X ⊗ (Q' ⊗ Q))
    (cc : Q' ⊗ Q ⟶ 𝟙_ C) (hF : SlotEq Ψ F (eventForm U cc s)) {ψ : ∀ a : C, a ⟶ a}
    (hψ : IsEventFamily Ψ fun a => 𝟙_ C ◁ ψ a) (M : List C) :
    ∃ (R : List C) (φ : ↥(PureBraidGroup (M.length + 2)) →* ↥(PureBraidGroup (R.length + 1)))
      (u : ↥(PureBraidGroup (R.length + 1))) (pre : prodList M ⟶ prodList R)
      (post : prodList R ⟶ prodList M),
      (∀ x, PureBraid.IsTwistAt 0 x → PureBraid.IsTwistAt 0 (φ x)) ∧
      ∀ y, SlotEq Ψ
        (leafArc η ev X F ▷ prodList M ≫ (α_ X (s ⊗ s') _).hom ≫
          X ◁ ((α_ s s' _).hom ≫ braidMap (s :: s' :: M) rfl y ≫ (α_ s s' _).inv ≫
            (ψ s ▷ s' ≫ ev) ▷ prodList M ≫ (λ_ _).hom))
        (X ◁ pre ≫ inEvent U cc (braidMap (Q :: R) rfl (u * φ y)) ≫ X ◁ post) := by
  obtain ⟨P', P, U₂, c₂, hψ⟩ := hψ
  obtain ⟨φ₂, u₁, e, d, hφ₂, h₂⟩ := exists_absorbTwist ev U₂ c₂ (hψ s) M (ψ := ψ s) (s' := s')
  obtain ⟨R, φ₀, u₀, pre, post, hφ₀, h₀⟩ :=
    exists_straightLeg_pairBands s s' η ev (P' :: P :: M)
  refine ⟨R, φ₀.comp φ₂, u₀ * φ₀ u₁, e ≫ pre, post ≫ d, fun x hx => hφ₀ _ (hφ₂ _ hx),
    fun y => ?_⟩
  let y' := u₁ * φ₂ y
  let M' := P' :: P :: M
  have hpb : (β_ (prodList M') (s ⊗ s')).inv ≫ pairBands M' y' s s' ≫ prodList M' ◁ ev ≫
      (ρ_ (prodList M')).hom = (α_ s s' _).hom ≫ braidMap (s :: s' :: M') rfl y' ≫
        (α_ s s' _).inv ≫ ev ▷ prodList M' ≫ (λ_ _).hom := by
    obtain ⟨ρ', hρ'⟩ : ∃ ρ' : s ⊗ (s' ⊗ prodList M') ⟶ s ⊗ (s' ⊗ prodList M'),
        ρ' = braidMap (s :: s' :: M') rfl y' := ⟨_, rfl⟩
    have he : (β_ (prodList M') (s ⊗ s')).inv ≫ prodList M' ◁ ev ≫ (ρ_ (prodList M')).hom =
        ev ▷ prodList M' ≫ (λ_ (prodList M')).hom := by
      rw [← BraidedCategory.braiding_inv_naturality_left_assoc, braiding_inv_tensorUnit_right]
      simp
    rw [← he, ← hρ']
    show (β_ (prodList M') (s ⊗ s')).inv ≫ ((β_ (prodList M') (s ⊗ s')).hom ≫
      (α_ s s' (prodList M')).hom ≫ braidMap (s :: s' :: M') rfl y' ≫
        (α_ s s' (prodList M')).inv ≫ (β_ (prodList M') (s ⊗ s')).inv) ≫ _ = _
    erw [← hρ']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    erw [Category.assoc, Category.assoc]
  refine ((((h₂ y).whiskerLeft X).comp_left _).comp_left _).trans ?_
  rw [show φ₀.comp φ₂ y = φ₀ (φ₂ y) from rfl, mul_assoc, ← map_mul]
  have k := leafArc_slotEq_inEvent η ev hpair U cc hF M' y'
  rw [hpb, h₀ y' Q] at k
  erw [inEvent_whiskerLeft_comp, inEvent_comp_whiskerLeft] at k
  refine (SlotEq.of_eq ?_).trans (((k.comp_left (X ◁ e)).comp_right (X ◁ d)).trans (.of_eq ?_))
  · simp only [M', y', MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc (leafArc η ev X F), associator_naturality_right_assoc]
    repeat erw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
  · simp only [M', y', MonoidalCategory.whiskerLeft_comp, Category.assoc]

end FiniteTypeFoundations.LinkedRings

end
