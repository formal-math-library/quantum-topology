import Canon.ClassicalLanglands.BeilinsonDrinfeld

/-!
# Induction on the powers of a scheme

The power `X^I` is built from the point by repeatedly multiplying by `X`.

## Main results

* `AlgebraicGeometry.BeilinsonDrinfeld.power_induction`: a property invariant under isomorphism
  that holds for the point and passes from `T` to `X × T` holds for all powers of `X`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace AlgebraicGeometry.BeilinsonDrinfeld

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

/-- A property of schemes over `k` invariant under isomorphism that holds for the point and
passes from `T` to `X × T` holds for the powers of `X`. -/
theorem power_induction {P : Over (Spec k) → Prop} (hiso : ∀ {a b}, (a ≅ b) → P a → P b)
    (hunit : P (𝟙_ _)) (hstep : ∀ {T}, P T → P (X ⊗ T)) (I : Type u) [Finite I] :
    P (power X I) := by
  refine Finite.induction_empty_option (P := fun J => ∀ [Finite J], P (power X J))
    (fun {J J'} e ih => ?_) ?_ (fun {J} _ ih => ?_) I
  · intro
    have := Finite.of_equiv _ e.symm
    refine hiso ⟨powerMap X e.symm, powerMap X e, ?_, ?_⟩ ih <;>
      exact power_hom_ext fun i => by
        rw [coord_comp_powerMap, powerMap, coord_tuple]
        simp
  · intro
    let e : 𝟙_ (Over (Spec k)) ≅ power X PEmpty.{u + 1} :=
      ⟨tuple fun i => i.elim, toUnit _, toUnit_unique _ _, power_hom_ext fun i => i.elim⟩
    exact hiso e hunit
  · intro
    let e : X ⊗ power X J ≅ power X (Option J) :=
      ⟨tuple fun o => o.elim (fst _ _) fun a => coord (snd _ _) a,
        lift (coord (𝟙 _) none) (tuple fun a => coord (𝟙 _) (some a)), by
          apply CartesianMonoidalCategory.hom_ext
          · simp [← coord_comp]
          · rw [Category.assoc, lift_snd, Category.id_comp]
            exact power_hom_ext fun a => by
              rw [coord_comp, coord_tuple, ← coord_comp, Category.comp_id, coord_tuple]
              rfl,
        power_hom_ext fun o => by
          cases o
          · rw [coord_comp, coord_tuple, Option.elim_none, lift_fst]
          · rw [coord_comp, coord_tuple, Option.elim_some, ← coord_comp, lift_snd, coord_tuple]⟩
    exact hiso e (hstep ih)

end AlgebraicGeometry.BeilinsonDrinfeld
