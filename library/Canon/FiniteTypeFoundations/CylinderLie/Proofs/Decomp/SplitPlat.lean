/-
Split arcs under plats of leaves, for the presented classes.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Split
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.TwistPowers
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.StackCongr
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.IteratedDoubling

/-!
# Split rows of leaves

A row of clasped arcs split by middle cups hooks bands as the braid cabled along the splitting,
and this cabling keeps every term of the lower central series.  In the ribbon category a middle
cup and a cap straighten out, and a power of the twist is an event family up to `Y_k`-equivalence.

## Main results

* `FiniteTypeFoundations.LinkedRings.IsSplitting.exists_hooksAs`.
* `FiniteTypeFoundations.isEventFamily_presentedUpTo_twistPowApp`.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

open PureBraid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C) (η' : 𝟙_ C ⟶ s' ⊗ s)
variable {v₀ w₀ : C} {α : Type*}

omit [BraidedCategory C] in
/-- A zigzag with the unitors cancelled. -/
theorem snake_of_zigzag
    (h : s ◁ η' ≫ (α_ s s' s).inv ≫ ev ▷ s = (ρ_ s).hom ≫ (λ_ s).inv) :
    (ρ_ s).inv ≫ s ◁ η' ⊗≫ ev ▷ s ≫ (λ_ s).hom = 𝟙 s := by
  calc _ = (ρ_ s).inv ≫ (s ◁ η' ≫ (α_ s s' s).inv ≫ ev ▷ s) ≫ (λ_ s).hom := by monoidal
    _ = _ := by rw [h]; simp

/-- **A split row hooks as the cabled braid**, the same for every replacement. -/
theorem IsSplitting.exists_hooksAs
    (hsnake : (ρ_ s).inv ≫ s ◁ η' ⊗≫ ev ▷ s ≫ (λ_ s).hom = 𝟙 s)
    {m n : ℕ} {j : arcsObj s s' m ⟶ arcsObj s s' n} (hj : IsSplitting η' j) :
    ∃ (ψ : ↥(PureBraidGroup m) →* ↥(PureBraidGroup n)) (π : Fin n → Fin m),
      IsDoublings ψ π ∧ ∀ Ψ : (v₀ ⟶ w₀) → α,
        (∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E)) → ∀ c, HooksAs ev Ψ
        (clasped η ev m (braidMap (List.replicate m s) List.length_replicate c) ≫ j) (ψ c) := by
  induction hj with
  | refl =>
    refine ⟨_, _, .refl _, fun Ψ hpair c => ?_⟩
    rw [Category.comp_id]
    exact hooksAs_clasped η ev hpair c
  | step _ i ih =>
    obtain ⟨ψ, π, hψ, h⟩ := ih
    refine ⟨_, _, hψ.step i, fun Ψ hpair c => ?_⟩
    rw [← Category.assoc]
    exact (h Ψ hpair c).split ev η' hsnake i

end FiniteTypeFoundations.LinkedRings

namespace FiniteTypeFoundations

open TangleB TangleB.RibbonCat LinkedRings

/-- A middle cup and a cap straighten out. -/
theorem cup_false_cap'_true :
    pt true ◁ RibbonCat.cup false ≫ (α_ (pt true) (pt false) (pt true)).inv ≫
        cap' true ▷ pt true = (ρ_ (pt true)).hom ≫ (λ_ (pt true)).inv :=
  @ExactPairing.coevaluation_evaluation _ _ _ (pt false) (pt true) (RibbonCat.pairing false)

/-- No twist is nothing. -/
theorem twistPowApp_zero (a : RibbonCat) : twistPowApp 0 a = 𝟙 a := by
  simp [twistPowApp]; rfl

/-- A power of the twist is an event family up to `Y_k`-equivalence. -/
theorem isEventFamily_presentedUpTo_twistPowApp {g f k : ℕ} {v u : List Bool} (t : ℤ)
    (X : RibbonCat) :
    IsEventFamily (presentedUpTo g f k (v := v) (u := u)) fun a => X ◁ twistPowApp t a := by
  obtain ⟨Q', Q, U, e, he⟩ :=
    isEventFamily_twistPowApp (g := g) (f := f) (v := v) (u := u) t X
  exact ⟨Q', Q, U, e, fun b => slotEq_presentedUpTo_of_presentsHom _ (he b)⟩

end FiniteTypeFoundations

end
