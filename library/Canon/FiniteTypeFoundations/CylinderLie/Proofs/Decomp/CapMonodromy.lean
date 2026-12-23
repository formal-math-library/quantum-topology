/-
The twist of the two legs of a leaf under its cap.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.MovesSound
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.TwistPowers

/-!
# The twist of the two legs of a leaf under its cap

In a row of caps a double crossing of the two legs of one arc goes into the cap of that arc.  In
the ribbon category it changes the framing of the cap by two.

## Main results

* `FiniteTypeFoundations.LinkedRings.exists_negTwist_capsList`: the crossings go into the cap.
* `FiniteTypeFoundations.clasp_twistPowApp_cap`: under the cap they are a framing.
* `FiniteTypeFoundations.framedPlat_legsTwist`: the twists of the two legs of a leaf in a plat.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

open PureBraid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {s s' : C}

/-- **Two crossings of the legs of an arc go into its cap.** -/
theorem exists_negTwist_capsList : ∀ {n : ℕ} (κ : Fin n → (s ⊗ s' ⟶ 𝟙_ C)) (a : Fin n),
    ∃ f : prodList (legsList s s' n) ⟶ prodList (legsList s s' n),
      crossTo (shiftBy (2 * a.val) [(0, false), (0, false)]) (legsList s s' n) = ⟨_, f⟩ ∧
        f ≫ (legsIso s s' n).hom ≫ capsList κ =
          (legsIso s s' n).hom ≫ capsList (Function.update κ a (clasp false s s' ≫ κ a))
  | n + 1, κ, ⟨0, _⟩ => by
    have h0 : Function.update κ ⟨0, Nat.succ_pos n⟩ (clasp false s s' ≫ κ ⟨0, Nat.succ_pos n⟩) 0 =
        clasp false s s' ≫ κ 0 := Function.update_self ..
    have hs : (fun i : Fin n => Function.update κ ⟨0, Nat.succ_pos n⟩
        (clasp false s s' ≫ κ ⟨0, Nat.succ_pos n⟩) i.succ) = fun i => κ i.succ := funext fun i =>
      Function.update_of_ne (fun e => Nat.succ_ne_zero i.val (congrArg Fin.val e)) _ _
    refine ⟨(α_ s s' (prodList (legsList s s' n))).inv ≫
      clasp false s s' ▷ prodList (legsList s s' n) ≫ (α_ s s' _).hom,
      Sigma.ext rfl (heq_of_eq ?_), ?_⟩
    · show ((α_ s s' _).inv ≫ crossPair false s s' ▷ _ ≫ (α_ s' s _).hom) ≫
          ((α_ s' s _).inv ≫ crossPair false s' s ▷ _ ≫ (α_ s s' _).hom) ≫ 𝟙 _ = _
      simp [crossPair, clasp]
      exact congrArg _ (Category.assoc _ _ _).symm
    · show ((α_ s s' _).inv ≫ clasp false s s' ▷ _ ≫ (α_ s s' _).hom) ≫
          (s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' (arcsObj s s' n)).inv) ≫
            (κ 0 ⊗ₘ capsList fun i => κ i.succ) ≫ (λ_ (𝟙_ C)).hom =
        (s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' (arcsObj s s' n)).inv) ≫
          (Function.update κ ⟨0, Nat.succ_pos n⟩ (clasp false s s' ≫ κ ⟨0, Nat.succ_pos n⟩) 0 ⊗ₘ
            capsList fun i : Fin n => Function.update κ ⟨0, Nat.succ_pos n⟩
              (clasp false s s' ≫ κ ⟨0, Nat.succ_pos n⟩) i.succ) ≫ (λ_ (𝟙_ C)).hom
      rw [h0, hs]
      simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc,
        associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc]
      rw [← whisker_exchange_assoc]
  | n + 1, κ, ⟨a + 1, ha⟩ => by
    obtain ⟨f, hf, he⟩ := exists_negTwist_capsList (fun i => κ i.succ) (⟨a, by omega⟩ : Fin n)
    refine ⟨s ◁ s' ◁ f, ?_, ?_⟩
    · show crossTo (shiftBy (2 * (a + 1)) _) (s :: s' :: legsList s s' n) = _
      rw [show 2 * (a + 1) = 2 * a + 1 + 1 by omega, shiftBy_succ, shiftBy_succ,
        crossTo_shift, crossTo_shift, hf]
      rfl
    · have hrest : (fun i : Fin n => Function.update κ ⟨a + 1, ha⟩
          (clasp false s s' ≫ κ ⟨a + 1, ha⟩) i.succ) =
          Function.update (fun i => κ i.succ) ⟨a, by omega⟩
            (clasp false s s' ≫ κ (⟨a, by omega⟩ : Fin n).succ) := funext fun i => by
        rcases eq_or_ne i ⟨a, by omega⟩ with rfl | hi
        · simp
        · rw [Function.update_of_ne hi, Function.update_of_ne fun e => hi (Fin.ext (Nat.succ_injective (congrArg Fin.val e)))]
      show (s ◁ s' ◁ f) ≫ (s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' (arcsObj s s' n)).inv) ≫
          (κ 0 ⊗ₘ capsList fun i => κ i.succ) ≫ (λ_ (𝟙_ C)).hom =
        (s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' (arcsObj s s' n)).inv) ≫
          (_ ⊗ₘ capsList fun i : Fin n => _) ≫ (λ_ (𝟙_ C)).hom
      rw [hrest, Function.update_of_ne (fun e => Nat.succ_ne_zero a (congrArg Fin.val e).symm)]
      simp only [MonoidalCategory.tensorHom_def', Category.assoc,
        associator_inv_naturality_right_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        Category.assoc, he, MonoidalCategory.whiskerLeft_comp_assoc]

variable {Z T : C} (ev : s ⊗ s' ⟶ 𝟙_ C) (L : List C) {ℓ : ℕ} (hℓ : L.length = ℓ)
variable (ι : Z ⟶ prodList L) (τ : prodList L ⟶ T) (θ : ℤ → ∀ a : C, a ⟶ a)

/-- A negative twist of the two legs of a leaf changes the framing, when it does so under the
cap. -/
theorem framedPlat_legsTwist_of_clasp {d : ℤ}
    (hd : ∀ t, clasp false s s' ≫ θ t s ▷ s' ≫ ev = θ (t + d) s ▷ s' ≫ ev) {n : ℕ}
    (x : ↥(PureBraidGroup (ℓ + 2 * n))) (t : Fin n → ℤ) {u v : Fin (ℓ + 2 * n)} {a : Fin n}
    (hu : u.val = ℓ + 2 * a.val) (hv : v.val = u.val + 1) :
    framedPlat ev L hℓ ι τ θ ((pureA u v)⁻¹ * x) t =
      framedPlat ev L hℓ ι τ θ x (Function.update t a (t a + d)) := by
  have hP : (L ++ legsList s s' n).length = ℓ + 2 * n := by simp [length_legsList, hℓ]
  obtain ⟨f, hf, he⟩ := exists_negTwist_capsList (fun a => θ (t a) s ▷ s' ≫ ev) a
  have hκ : Function.update (fun a => θ (t a) s ▷ s' ≫ ev) a
      (clasp false s s' ≫ θ (t a) s ▷ s' ≫ ev) =
      fun i => θ (Function.update t a (t a + d) i) s ▷ s' ≫ ev := funext fun i => by
    rcases eq_or_ne i a with rfl | hi
    · simp [hd]
    · simp [Function.update_of_ne hi]
  rw [hκ] at he
  have hw : braidMap (L ++ legsList s s' n) hP (pureA u v)⁻¹ =
      (appendIso L (legsList s s' n)).inv ≫ prodList L ◁ f ≫
        (appendIso L (legsList s s' n)).hom := by
    rw [braidMap_inv_pureA _ hP (Fin.lt_def.2 (by omega))]
    refine wordMap_eq ?_
    have hc : claspAt u.val v.val = shiftBy L.length (shiftBy (2 * a.val) [(0, false), (0, false)])
        := by
      simp [claspAt, hv, hu, hℓ, shiftBy, undoCrossings]
      omega
    rw [hc, crossTo_shiftBy, hf]
    rfl
  simp only [framedPlat, leafPlat, braidMap_mul, hw, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← id_tensorHom (prodList L), tensorHom_comp_tensorHom_assoc, Category.id_comp, he]

end FiniteTypeFoundations.LinkedRings

namespace FiniteTypeFoundations

open TangleB TangleB.RibbonCat LinkedRings PureBraid

/-- Powers of the twist compose. -/
theorem twistPowApp_add (m n : ℤ) (a : RibbonCat) :
    twistPowApp (m + n) a = twistPowApp m a ≫ twistPowApp n a := by
  have h : ∀ x : Aut a, (x ^ (m + n)).hom = (x ^ m).hom ≫ (x ^ n).hom := fun x => by
    rw [add_comm m n, zpow_add]
    rfl
  exact h _

/-- **Under a cap two negative crossings of its legs are two twists.** -/
theorem clasp_twistPowApp_cap (t : ℤ) :
    clasp false (pt true) (pt false) ≫ twistPowApp t (pt true) ▷ pt false ≫ cap' true =
      twistPowApp (t + 2) (pt true) ▷ pt false ≫ cap' true := by
  have hcap : cap' true = RibbonCat.cap false := cap'_true
  have h2 : Pivotal.monodromy (pt true) (pt false) ≫
      twistPowApp 2 (pt true) ▷ pt false ≫ cap' true = cap' true := by
    rw [hcap, show (2 : ℤ) = 1 + 1 from rfl, twistPowApp_add, twistPowApp_pt, zpow_one,
      comp_whiskerRight, Category.assoc]
    conv_rhs => rw [← RibbonCat.twist_comp_cap false]
    rw [MonoidalCategory.tensorHom_def, Category.assoc]
    congr 2
    exact twist_whiskerRight_comp_cap false
  rw [twistPowApp_add, comp_whiskerRight, Category.assoc, ← tensorHom_id, ← Category.assoc,
    ← clasp_naturality, Category.assoc]
  congr 1
  conv_lhs => rw [← h2]
  rw [← Category.assoc, show clasp false (pt true) (pt false) ≫ Pivotal.monodromy _ _ = 𝟙 _ from
    clasp_comp_not false _ _, Category.id_comp]

variable {Z T : RibbonCat} (L : List RibbonCat) {ℓ : ℕ} (hℓ : L.length = ℓ)
variable (ι : Z ⟶ prodList L) (τ : prodList L ⟶ T)

/-- **Twists of the two legs of a leaf are a change of its framing by two.** -/
theorem framedPlat_legsTwist {n : ℕ} (x : ↥(PureBraidGroup (ℓ + 2 * n))) (t : Fin n → ℤ)
    {u v : Fin (ℓ + 2 * n)} {a : Fin n} (hu : u.val = ℓ + 2 * a.val) (hv : v.val = u.val + 1)
    (e : ℤ) :
    framedPlat (s' := pt false) (cap' true) L hℓ ι τ twistPowApp ((pureA u v) ^ e * x) t =
      framedPlat (s' := pt false) (cap' true) L hℓ ι τ twistPowApp x
        (Function.update t a (t a - 2 * e)) := by
  have step := fun (y : ↥(PureBraidGroup (ℓ + 2 * n))) (t : Fin n → ℤ) =>
    framedPlat_legsTwist_of_clasp (s' := pt false) (cap' true) L hℓ ι τ twistPowApp
      clasp_twistPowApp_cap y t hu hv
  have step' : ∀ (y : ↥(PureBraidGroup (ℓ + 2 * n))) (t : Fin n → ℤ),
      framedPlat (s' := pt false) (cap' true) L hℓ ι τ twistPowApp (pureA u v * y) t =
        framedPlat (s' := pt false) (cap' true) L hℓ ι τ twistPowApp y
          (Function.update t a (t a - 2)) := fun y t => by
    have h := step (pureA u v * y) (Function.update t a (t a - 2))
    rw [inv_mul_cancel_left, Function.update_idem, Function.update_self, sub_add_cancel,
      Function.update_eq_self] at h
    exact h.symm
  induction e using Int.induction_on generalizing t with
  | zero => simp
  | succ k ih =>
    rw [show (pureA u v) ^ ((k : ℤ) + 1) * x = pureA u v * ((pureA u v) ^ (k : ℤ) * x) by group,
      step', ih, Function.update_idem, Function.update_self]
    ring_nf
  | pred k ih =>
    rw [show (pureA u v) ^ (-(k : ℤ) - 1) * x = (pureA u v)⁻¹ * ((pureA u v) ^ (-(k : ℤ)) * x) by
      group, step, ih, Function.update_idem, Function.update_self]
    ring_nf

end FiniteTypeFoundations

end
