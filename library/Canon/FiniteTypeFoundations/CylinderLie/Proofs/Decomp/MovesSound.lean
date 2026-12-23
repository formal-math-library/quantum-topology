/-
Moves of the twists of leaves on plats.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.PairPlaces
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Split
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.TwistCaps

/-!
# Moves on plats

A sequence of moves of the twists of leaves does not change a plat with a braid plugged on its
leaves, the braid being cabled along the moves.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.framedPlat`: a plat with framed caps.

## Main results

* `FiniteTypeFoundations.LinkedRings.framedPlat_split`: a leaf split, exactly.
* `FiniteTypeFoundations.LinkedRings.slotEq_gadgets_framedPlat`: gadgets are absorbed.
* `FiniteTypeFoundations.LinkedRings.slotEq_plug_of_leafMoves`: moves.
-/

open CategoryTheory MonoidalCategory Braid
open scoped commutatorElement

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

open PureBraid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C) (η' : 𝟙_ C ⟶ s' ⊗ s)
variable (hsnake : (ρ_ s).inv ≫ s ◁ η' ⊗≫ ev ▷ s ≫ (λ_ s).hom = 𝟙 s)

omit [BraidedCategory C] in
include hsnake in
/-- **Pieces of a split arc under their caps**: the framings of the pieces add up. -/
theorem splitArc_capsList : ∀ {n : ℕ} (κ : Fin n → (s ⊗ s' ⟶ 𝟙_ C))
    (κ' : Fin (n + 1) → (s ⊗ s' ⟶ 𝟙_ C)) (i : Fin n) (f f' : s ⟶ s),
    κ i = (f ≫ f') ▷ s' ≫ ev → κ' i.castSucc = f ▷ s' ≫ ev → κ' i.succ = f' ▷ s' ≫ ev →
    (∀ j, j ≠ i → κ' (i.succ.succAbove j) = κ j) →
    splitArc η' i ≫ capsList κ' = capsList κ
  | n + 1, κ, κ', ⟨0, _⟩, f, f', hf, h₀, h₁, h => by
    have h2 : (fun j : Fin n => κ' j.succ.succ) = fun j => κ j.succ := funext fun j => by
      simpa [Fin.succAbove, Fin.lt_def] using h j.succ (Fin.succ_ne_zero j)
    show ((s ◁ ((λ_ s').inv ≫ η' ▷ s')) ▷ arcsObj s s' n ⊗≫
        𝟙 ((s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' n))) ≫
      (κ' 0 ⊗ₘ (κ' (Fin.succ 0) ⊗ₘ capsList fun j => κ' j.succ.succ) ≫ (λ_ (𝟙_ C)).hom) ≫
        (λ_ (𝟙_ C)).hom = (κ 0 ⊗ₘ capsList fun i => κ i.succ) ≫ (λ_ (𝟙_ C)).hom
    rw [h2, show κ' 0 = f ▷ s' ≫ ev from h₀, show κ' (Fin.succ 0) = f' ▷ s' ≫ ev from h₁]
    obtain ⟨K, hK⟩ : ∃ K, K = capsList fun i => κ i.succ := ⟨_, rfl⟩
    rw [← hK, show κ 0 = (f ≫ f') ▷ s' ≫ ev from hf]
    have hpiece : (s ◁ ((λ_ s').inv ≫ η' ▷ s')) ⊗≫ (f ▷ s' ≫ ev) ▷ (s ⊗ s') ⊗≫
        (f' ▷ s' ≫ ev) = (f ≫ f') ▷ s' ≫ ev := by
      calc _ = 𝟙 _ ⊗≫ ((s ◁ η' ▷ s') ≫ f ▷ ((s' ⊗ s) ⊗ s')) ⊗≫ ev ▷ (s ⊗ s') ⊗≫
            (f' ▷ s' ≫ ev) := by monoidal
        _ = 𝟙 _ ⊗≫ f ▷ s' ⊗≫ ((ρ_ s).inv ≫ s ◁ η' ⊗≫ ev ▷ s ≫ (λ_ s).hom) ▷ s' ≫
            f' ▷ s' ≫ ev := by
            rw [whisker_exchange]; monoidal
        _ = _ := by rw [hsnake]; monoidal
    conv_rhs => rw [← hpiece]
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  | n + 1, κ, κ', ⟨i + 1, hi⟩, f, f', hf, h₀, h₁, h => by
    have ih := splitArc_capsList (fun k => κ k.succ) (fun k => κ' k.succ)
      (⟨i, by omega⟩ : Fin n) f f' hf h₀ h₁ fun j hj => by
        have := h j.succ fun e => hj (Fin.succ_injective _ e)
        rwa [show (⟨i + 1, hi⟩ : Fin (n + 1)) = (⟨i, by omega⟩ : Fin n).succ from rfl,
          Fin.succ_succAbove_succ] at this
    have h0 : κ' 0 = κ 0 := by
      simpa [Fin.succAbove, Fin.lt_def] using h 0 (by simp [Fin.ext_iff])
    show ((s ⊗ s') ◁ splitArc η' (⟨i, by omega⟩ : Fin n)) ≫
        (κ' 0 ⊗ₘ capsList fun k => κ' k.succ) ≫ (λ_ (𝟙_ C)).hom =
      (κ 0 ⊗ₘ capsList fun i => κ i.succ) ≫ (λ_ (𝟙_ C)).hom
    rw [h0, ← ih, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

variable {Z T : C} (L : List C) {ℓ : ℕ} (hℓ : L.length = ℓ) (ι : Z ⟶ prodList L)
variable (τ : prodList L ⟶ T) (θ : ℤ → ∀ a : C, a ⟶ a)

/-- A plat with the framings `t` on its caps. -/
def framedPlat {n : ℕ} (x : ↥(PureBraidGroup (ℓ + 2 * n))) (t : Fin n → ℤ) :
    Z ⊗ arcsObj s s' n ⟶ T :=
  leafPlat (show (L ++ legsList s s' n).length = ℓ + 2 * n by simp [length_legsList, hℓ]) ι x τ
    fun a => θ (t a) s ▷ s' ≫ ev

include hsnake in
/-- **A split leaf**, exactly: its twists move to the places after the split and the framings of
its pieces add up. -/
theorem framedPlat_split {n : ℕ} (l : List (Fin (ℓ + 2 * n) × Fin (ℓ + 2 * n) × Bool))
    (t : Fin n → ℤ) (t' : Fin (n + 1) → ℤ) (i : Fin n)
    (hi : θ (t i) s = θ (t' i.castSucc) s ≫ θ (t' i.succ) s)
    (hne : ∀ j, j ≠ i → t' (i.succ.succAbove j) = t j) :
    framedPlat ev L hℓ ι τ θ (twists l) t =
      Z ◁ splitArc η' i ≫ framedPlat ev L hℓ ι τ θ
        (twists (l.map fun z => (splitPlace ℓ i z.1, splitPlace ℓ i z.2.1, z.2.2))) t' := by
  have hs := splitArc_capsList ev η' hsnake (fun a => θ (t a) s ▷ s' ≫ ev)
    (fun a => θ (t' a) s ▷ s' ≫ ev) i _ _ (by rw [hi]) rfl rfl fun j hj => by rw [hne j hj]
  simp only [leafPlat, framedPlat]
  generalize (fun a => θ (t' a) s ▷ s' ≫ ev : Fin (n + 1) → _) = κ' at hs ⊢
  rw [← hs]
  obtain ⟨ins, hins⟩ : ∃ ins, ins = (appendIso L (legsList s s' n)).inv ≫
      prodList L ◁ ((legsIso s s' n).hom ≫ splitArc η' i ≫ (legsIso s s' (n + 1)).inv) ≫
        (appendIso L (legsList s s' (n + 1))).hom := ⟨_, rfl⟩
  have hp := ((putsPairAt_splitArc η' i).append L).braidMap_twists
    (show (L ++ legsList s s' n).length = ℓ + 2 * n by simp [length_legsList, hℓ])
    (show (L ++ legsList s s' (n + 1)).length = ℓ + 2 * (n + 1) by simp [length_legsList, hℓ])
    (f := splitPlace ℓ i) (fun x => by
      simp only [splitPlace, hℓ]
      split_ifs <;> omega) l
  rw [← hins] at hp
  have e₁ : Z ◁ splitArc η' i ≫ (ι ⊗ₘ (legsIso s s' (n + 1)).inv) ≫
      (appendIso L (legsList s s' (n + 1))).hom =
      (ι ⊗ₘ (legsIso s s' n).inv) ≫ (appendIso L (legsList s s' n)).hom ≫ ins := by
    rw [hins, Iso.hom_inv_id_assoc, ← id_tensorHom Z, tensorHom_comp_tensorHom_assoc,
      ← id_tensorHom (prodList L), tensorHom_comp_tensorHom_assoc]
    simp
  have e₂ : (appendIso L (legsList s s' n)).inv ≫
      (τ ⊗ₘ ((legsIso s s' n).hom ≫ splitArc η' i ≫ capsList κ')) =
      ins ≫ (appendIso L (legsList s s' (n + 1))).inv ≫
        (τ ⊗ₘ ((legsIso s s' (n + 1)).hom ≫ capsList κ')) := by
    rw [hins, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← id_tensorHom (prodList L),
      tensorHom_comp_tensorHom]
    simp
  rw [reassoc_of% e₁, reassoc_of% e₂, ← reassoc_of% hp]

/-- The twists of a strand with both legs of a leaf are absorbed by its cap. -/
theorem framedPlat_legs {n : ℕ} (x : ↥(PureBraidGroup (ℓ + 2 * n))) (t : Fin n → ℤ)
    {u v w : Fin (ℓ + 2 * n)} {a : ℕ} (hu : u.val = ℓ + 2 * a) (hv : v.val = u.val + 1)
    (hwu : w ≠ u) (hwv : w ≠ v) (e : ℤ) :
    framedPlat ev L hℓ ι τ θ ((pureA u w * pureA v w) ^ e * x) t =
      framedPlat ev L hℓ ι τ θ x t := by
  have hP : (L ++ legsList s s' n).length = ℓ + 2 * n := by simp [length_legsList, hℓ]
  have ha : a < n := by have := v.isLt; omega
  have hcap := (((hasCapAt_capsList (fun a => θ (t a) s ▷ s' ≫ ev) ⟨a, ha⟩).append L).comp
    (τ ▷ 𝟙_ C ≫ (ρ_ T).hom)).absorbs hP (u := u) (v := v) (w := w)
    (by simp only [hℓ]; omega) (by simp only [hℓ]; omega) hwu hwv e
  simp only [framedPlat, leafPlat, braidMap_mul, MonoidalCategory.tensorHom_def' τ,
    Category.assoc] at hcap ⊢
  rw [hcap]

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] in
/-- Inserted twists may be moved from the bottom to the top. -/
theorem sameLinking_mul_comm {N : ℕ} {x d : ↥(PureBraidGroup N)}
    (hd : ∀ r : ↥(PureBraidGroup N) →* ↥(PureBraidGroup N),
      (∀ a b : Fin N, ∀ z : ↥(PureBraidGroup N), (z : BraidGroup N) = PureBraidGroup.A a b →
        r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z) → r d = 1) :
    SameLinking ℓ (x * d) (d * x) := by
  refine ⟨?_, fun r hr => by rw [map_mul, map_mul, hd r hr, one_mul, mul_one]⟩
  rw [show (x * d)⁻¹ * (d * x) = ⁅d⁻¹, x⁻¹⁆ by group, pureLCS,
    Subgroup.top_lowerCentralSeries_one]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- **A plat with framed caps absorbs gadgets on its leaves.** -/
theorem slotEq_gadgets_framedPlat (hθfam : ∀ e X, IsEventFamily Ψ fun a => X ◁ θ e a)
    {n : ℕ} (x : ↥(PureBraidGroup (ℓ + 2 * n))) (t : Fin n → ℤ) :
    SlotEq Ψ (Z ◁ tensorMany (bandGadget η ev ≫ claspArcs η ev) n ≫
        framedPlat ev L hℓ ι τ θ x t)
      (framedPlat ev L hℓ ι τ θ x t) := by
  have hK : IsEventFamilyEach Ψ (2 * n) fun P : List C =>
      prodList L ◁ bandOps (pairOps fun a => θ (t a)) P := by
    refine isEventFamilyEach_bandOps _ (fun φ hφ X => ?_) _ _
    have : ∀ (k : ℕ) (ψ : Fin k → ∀ a : C, a ⟶ a), ∀ φ ∈ pairOps ψ,
        (∃ j, φ = ψ j) ∨ φ = fun a => 𝟙 a := by
      intro k
      induction k with
      | zero => simp [pairOps]
      | succ k ih =>
        intro ψ φ hφ
        simp only [pairOps, List.mem_cons] at hφ
        rcases hφ with rfl | rfl | hφ
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inr rfl
        · rcases ih _ φ hφ with ⟨j, rfl⟩ | rfl
          exacts [Or.inl ⟨j.succ, rfl⟩, Or.inr rfl]
    rcases this _ _ φ hφ with ⟨j, rfl⟩ | rfl
    · exact hθfam _ X
    · exact (isEventFamily_whiskerRight (𝟙 X)).congr fun a => by simp
  have hconst : ∀ k : ℕ, capsList (fun _ : Fin k => ev) = capsMany ev k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [capsList, capsMany, ih]
  have hκ := bandOps_pairOps_capsList (s := s) (s' := s') (fun a => θ (t a)) (fun _ => ev)
  rw [hconst] at hκ
  exact slotEq_gadgets_leafPlat η ev hpair
    (show (L ++ legsList s s' n).length = ℓ + 2 * n by simp [length_legsList, hℓ]) ι x τ
    (κ := fun a => θ (t a) s ▷ s' ≫ ev) hK hκ.symm

include hsnake hpair in
/-- **A split arc under a plat** is a row of arcs with the split strand of the plugged braid
doubled. -/
theorem slotEq_plug_splitArc (hθfam : ∀ e X, IsEventFamily Ψ fun a => X ◁ θ e a) {n : ℕ}
    (i : Fin n) (c : ↥(PureBraidGroup n)) (x : ↥(PureBraidGroup (ℓ + 2 * (n + 1))))
    (t : Fin (n + 1) → ℤ) :
    SlotEq Ψ (plug η ev c (Z ◁ splitArc η' i ≫ framedPlat ev L hℓ ι τ θ x t))
      (plug η ev (doubleAt i c) (framedPlat ev L hℓ ι τ θ x t)) := by
  have hW := slotEq_gadgets_framedPlat η ev L hℓ ι τ θ hpair hθfam x t
  have hP := ((hooksAs_clasped η ev hpair c).split ev η' hsnake i).slotEq_plug η ev hW
  refine (SlotEq.of_eq ?_).trans hP
  rw [MonoidalCategory.whiskerLeft_comp_assoc]
  rfl

include hsnake hpair in
/-- **Moves do not change a plat under a plugged braid**, cabled along them. -/
theorem slotEq_plug_of_leafMoves {pairs : Set (ℕ × ℕ)} (hθ : θ 0 s = 𝟙 s)
    (hθfam : ∀ e X, IsEventFamily Ψ fun a => X ◁ θ e a)
    (adm : ∀ n, ↥(PureBraidGroup n) → Prop)
    (hadm : ∀ n (c : ↥(PureBraidGroup n)) (i : Fin n), adm n c → adm (n + 1) (doubleAt i c))
    (hlin : ∀ n (c : ↥(PureBraidGroup n)) (x y : ↥(PureBraidGroup (ℓ + 2 * n))) t, adm n c →
      SameLinking ℓ x y → SlotEq Ψ (plug η ev c (framedPlat ev L hℓ ι τ θ x t))
        (plug η ev c (framedPlat ev L hℓ ι τ θ y t)))
    (hslide : ∀ n (c : ↥(PureBraidGroup n)) (x : ↥(PureBraidGroup (ℓ + 2 * n))) t
      (u v w : Fin (ℓ + 2 * n)) (e : ℤ), adm n c → (u.val, v.val) ∈ pairs → w ≠ u → w ≠ v →
      (ℓ ≤ w.val ∨ (ℓ ≤ u.val ∧ ℓ ≤ v.val)) →
      SlotEq Ψ (plug η ev c (framedPlat ev L hℓ ι τ θ (x * (pureA u w * pureA v w) ^ e) t))
        (plug η ev c (framedPlat ev L hℓ ι τ θ x t)))
    {n n' : ℕ} {x : ↥(PureBraidGroup (ℓ + 2 * n))} {t : Fin n → ℤ}
    {y : ↥(PureBraidGroup (ℓ + 2 * n'))} {t' : Fin n' → ℤ}
    {ψ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n')} {π : Fin n' → Fin n}
    (h : LeafMoves ℓ pairs x t y t' ψ π) :
    ∀ c, adm n c → adm n' (ψ c) ∧ SlotEq Ψ (plug η ev c (framedPlat ev L hℓ ι τ θ x t))
      (plug η ev (ψ c) (framedPlat ev L hℓ ι τ θ y t')) := by
  induction h with
  | @same n x y t h => exact fun c hc => ⟨hc, hlin _ c x y t hc h⟩
  | @slide n x t u v w e h hu hv hleg =>
    intro c hc
    refine ⟨hc, ?_⟩
    rcases h with h | ⟨a, ha, hb⟩
    · exact (hslide _ c x t u v w e hc h hu hv hleg).symm
    · refine (SlotEq.of_eq ?_).trans (hlin _ c _ _ t hc
        (sameLinking_mul_comm (ℓ := ℓ) (x := x) (d := (pureA u w * pureA v w) ^ e)
          fun r hr => ?_)).symm
      · rw [framedPlat_legs ev L hℓ ι τ θ x t ha hb hu hv e]
      · have hz : ∀ p : Fin (ℓ + 2 * n), ℓ ≤ p.val → r (pureA p w) = 1 := fun p hp => by
          rw [hr p w _ rfl, if_pos (Or.inl hp)]
        rw [map_zpow, map_mul, hz u (by omega), hz v (by omega), one_mul, one_zpow]
  | @split n l t i =>
    intro c hc
    refine ⟨hadm _ c i hc, ?_⟩
    rw [framedPlat_split ev η' hsnake L hℓ ι τ θ l t (splitFraming i t) i ?_ fun j _ => by
      simp [splitFraming]]
    · exact slotEq_plug_splitArc η ev η' hsnake L hℓ ι τ θ hpair hθfam i c _ _
    · rw [← Fin.succAbove_succ_self i]
      simp [splitFraming, hθ, -Fin.succAbove_succ_self]
  | trans _ _ ih ih' =>
    intro c hc
    obtain ⟨h1, h2⟩ := ih c hc
    obtain ⟨h3, h4⟩ := ih' _ h1
    exact ⟨h3, h2.trans h4⟩

end FiniteTypeFoundations.LinkedRings

end
