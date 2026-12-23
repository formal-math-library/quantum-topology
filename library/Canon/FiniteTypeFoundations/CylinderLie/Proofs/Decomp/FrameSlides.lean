/-
Slides over the cups and caps of a plat, and of a frame.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.MovesSound
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FramePlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FrameUnits
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.TwistPowers

/-!
# Slides over the pairs of a plat

Where the bottom of a plat ends with a cup or its top begins with a cap, the twists of a strand
with both ends of that pair are absorbed.  In the plat of a frame each pair of neighbouring bands
is of one of these kinds.

## Main results

* `FiniteTypeFoundations.LinkedRings.slotEq_plug_slide`: slides over a cup or a cap.
* `FiniteTypeFoundations.CylinderLie.slotEq_plug_slide_frame`: the slides of a frame.
* `FiniteTypeFoundations.CylinderLie.leafPlat_frame_eq`: the plat of a frame with its framings.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

open PureBraid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable {Z T : C} (L : List C) {ℓ : ℕ} (hℓ : L.length = ℓ) (ι : Z ⟶ prodList L)
variable (τ : prodList L ⟶ T) (θ : ℤ → ∀ a : C, a ⟶ a)
variable {n : ℕ} (x : ↥(PureBraidGroup (ℓ + 2 * n))) (t : Fin n → ℤ)
variable {M : ℕ} {u v w : Fin (ℓ + 2 * n)} (hu : u.val = M) (hv : v.val = M + 1)
variable (hwu : w ≠ u) (hwv : w ≠ v)

include hu hv hwu hwv in
/-- A cup of the bottom absorbs the twists of a strand with both its ends. -/
theorem framedPlat_cup (hι : HasCupAt ι M) (e : ℤ) :
    framedPlat ev L hℓ ι τ θ (x * (pureA u w * pureA v w) ^ e) t =
      framedPlat ev L hℓ ι τ θ x t := by
  have hP : (L ++ legsList s s' n).length = ℓ + 2 * n := by simp [length_legsList, hℓ]
  have h := ((hι.appendRight (legsList s s' n)).comp
    (Z ◁ (legsIso s s' n).inv)).absorbs hP hu hv hwu hwv e
  simp only [framedPlat, leafPlat, braidMap_mul, MonoidalCategory.tensorHom_def' ι,
    Category.assoc] at h ⊢
  rw [reassoc_of% h]

include hu hv hwu hwv in
/-- A cap of the top absorbs the twists of a strand with both its ends. -/
theorem framedPlat_cap (hτ : HasCapAt τ M) (e : ℤ) :
    framedPlat ev L hℓ ι τ θ ((pureA u w * pureA v w) ^ e * x) t =
      framedPlat ev L hℓ ι τ θ x t := by
  have hP : (L ++ legsList s s' n).length = ℓ + 2 * n := by simp [length_legsList, hℓ]
  have h := ((hτ.appendRight (legsList s s' n)).comp
    (T ◁ ((legsIso s s' n).hom ≫ capsList fun a => θ (t a) s ▷ s' ≫ ev) ≫ (ρ_ T).hom)).absorbs hP
      hu hv hwu hwv e
  simp only [framedPlat, leafPlat, braidMap_mul, MonoidalCategory.tensorHom_def τ,
    Category.assoc] at h ⊢
  rw [h]

variable {v₀ w₀ : C} {α : Type*} {Ψ : (v₀ ⟶ w₀) → α}

include hu hv hwu hwv in
/-- **Slides over a cup or a cap** do not change a plugged plat. -/
theorem slotEq_plug_slide (hM : HasCupAt ι M ∨ HasCapAt τ M) (hw : ℓ ≤ w.val)
    (c : ↥(PureBraidGroup n))
    (hlin : ∀ y z : ↥(PureBraidGroup (ℓ + 2 * n)), SameLinking ℓ y z →
      SlotEq Ψ (plug η ev c (framedPlat ev L hℓ ι τ θ y t))
        (plug η ev c (framedPlat ev L hℓ ι τ θ z t))) (e : ℤ) :
    SlotEq Ψ (plug η ev c (framedPlat ev L hℓ ι τ θ (x * (pureA u w * pureA v w) ^ e) t))
      (plug η ev c (framedPlat ev L hℓ ι τ θ x t)) := by
  rcases hM with hι | hτ
  · rw [framedPlat_cup ev L hℓ ι τ θ x t hu hv hwu hwv hι e]
    exact SlotEq.of_eq rfl
  · refine (hlin _ _ (sameLinking_mul_comm (ℓ := ℓ) (x := x)
      (d := (pureA u w * pureA v w) ^ e) fun r hr => ?_)).trans (SlotEq.of_eq ?_)
    · rw [map_zpow, map_mul, hr u w _ rfl, hr v w _ rfl, if_pos (Or.inr hw), if_pos (Or.inr hw),
        one_mul, one_zpow]
    · rw [framedPlat_cap ev L hℓ ι τ θ x t hu hv hwu hwv hτ e]

end FiniteTypeFoundations.LinkedRings

namespace FiniteTypeFoundations.CylinderLie

open TangleB TangleB.RibbonCat LinkedRings PureBraid

/-- The bottom of a frame ends with a cup on each pair of the cups. -/
theorem hasCupAt_frameEnds {g i : ℕ} (hg : g ≤ i) (hi : i < g + g) :
    HasCupAt (frameEnds g) (2 * i) := by
  have h := ((hasCupAt_cupsMany (s := pt true) (s' := pt false) (RibbonCat.cup true)
    (⟨i - g, by omega⟩ : Fin g)).append (legsList (pt true) (pt false) g)).comp
      ((ρ_ (ofList (pairSigns g))).inv ≫
        ((arcsIso g).inv ≫ (legsIso (pt true) (pt false) g).inv) ▷ 𝟙_ RibbonCat)
  rw [length_legsList, show 2 * g + 2 * (i - g) = 2 * i by omega] at h
  refine (congrArg (fun f => HasCupAt (P := frameBands g) f _) ?_).mp h
  rw [frameEnds, MonoidalCategory.tensorHom_def]
  exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)

/-- The top of a frame begins with a cap on each pair of the bottom arcs. -/
theorem hasCapAt_frameTops {g i : ℕ} (hi : i < g) : HasCapAt (frameTops g) (2 * i) := by
  have h := ((hasCapAt_capsList (s := pt true) (s' := pt false) (fun _ : Fin g => cap' true)
    ⟨i, hi⟩).appendRight
    (legsList (pt true) (pt false) g)).comp
      (𝟙_ RibbonCat ◁ ((legsIso (pt true) (pt false) g).hom ≫ (arcsIso g).hom) ≫ (λ_ _).hom)
  simp only [Category.assoc] at h
  simp only [frameTops, MonoidalCategory.tensorHom_def, Category.assoc]
  exact h

variable {g : ℕ}

/-- The plat of the leaves of a frame, with its framings. -/
theorem leafPlat_frame_eq {n : ℕ} (hℓ : (frameBands g).length = 2 * (g + g))
    (col : Fin n → LeafSite g n) :
    leafPlat (length_frameBands g n) (frameEnds g) (frameLegsBraid col) (frameTops g)
        (frameCap col) =
      framedPlat (cap' true) (frameBands g) hℓ (frameEnds g) (frameTops g) twistPowApp
        (two_mul_frame g n ▸ frameLegsBraid col) fun a => frameTwists col (Fin.natAdd g a) := by
  have hcap : frameCap col =
      fun a => twistPowApp (frameTwists col (Fin.natAdd g a)) (pt true) ▷ pt false ≫ cap' true := by
    funext a
    simp [frameCap, framedCap, twistPowApp_pt]
  rw [framedPlat, hcap]
  have cast : ∀ {N N' : ℕ} (e : N = N')
      (h : (frameBands g ++ legsList (pt true) (pt false) n).length = N)
      (h' : (frameBands g ++ legsList (pt true) (pt false) n).length = N')
      (x : ↥(PureBraidGroup N)) (κ : Fin n → (pt true ⊗ pt false ⟶ 𝟙_ RibbonCat)),
      leafPlat h (frameEnds g) x (frameTops g) κ =
        leafPlat h' (frameEnds g) (e ▸ x) (frameTops g) κ := by
    intro N N' e h h' x κ
    subst e
    rfl
  exact cast (two_mul_frame g n) _ _ _ _

variable {v₀ w₀ : RibbonCat} {α : Type*} {Ψ : (v₀ ⟶ w₀) → α}

/-- **The slides of a frame**, over each pair of neighbouring bands. -/
theorem slotEq_plug_slide_frame (θ : ℤ → ∀ a : RibbonCat, a ⟶ a)
    (hℓ : (frameBands g).length = 2 * (g + g))
    {adm : ∀ n, ↥(PureBraidGroup n) → Prop}
    (hlin : ∀ n (c : ↥(PureBraidGroup n)) (x y : ↥(PureBraidGroup (2 * (g + g) + 2 * n))) t,
      adm n c → SameLinking (2 * (g + g)) x y →
      SlotEq Ψ (plug (RibbonCat.cup true) (cap' true) c
          (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g) (frameTops g) θ x t))
        (plug (RibbonCat.cup true) (cap' true) c
          (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g) (frameTops g) θ y t)))
    (n : ℕ) (c : ↥(PureBraidGroup n)) (x : ↥(PureBraidGroup (2 * (g + g) + 2 * n)))
    (t : Fin n → ℤ) (u v w : Fin (2 * (g + g) + 2 * n)) (e : ℤ) (hc : adm n c)
    (huv : (u.val, v.val) ∈ {p : ℕ × ℕ | ∃ i < g + g, p = (2 * i, 2 * i + 1)}) (hwu : w ≠ u)
    (hwv : w ≠ v) (hleg : 2 * (g + g) ≤ w.val ∨ (2 * (g + g) ≤ u.val ∧ 2 * (g + g) ≤ v.val)) :
    SlotEq Ψ (plug (RibbonCat.cup true) (cap' true) c
        (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g) (frameTops g) θ
          (x * (pureA u w * pureA v w) ^ e) t))
      (plug (RibbonCat.cup true) (cap' true) c
        (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g) (frameTops g) θ x t)) := by
  obtain ⟨i, hi, he⟩ := huv
  simp only [Prod.mk.injEq] at he
  refine slotEq_plug_slide (RibbonCat.cup true) (cap' true) (frameBands g) hℓ (frameEnds g)
    (frameTops g) θ x t he.1 he.2 hwu hwv ?_ (by omega) c (fun y z h => hlin n c y z t hc h) e
  rcases Nat.lt_or_ge i g with h | h
  exacts [Or.inr (hasCapAt_frameTops h), Or.inl (hasCupAt_frameEnds h hi)]

end FiniteTypeFoundations.CylinderLie

end
