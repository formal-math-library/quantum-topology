import Canon.Anyon.MeasurementOnly
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor

/-!
# States of all total charges and circuits of braids

## Main results

* `Anyon.eq_stateInner_iff`: the inner product of two states of one charge.
* `Anyon.existsUnique_applyTotal`: the operations that keep the total charge are the morphisms.
* `Anyon.range_chargePreservingBraid`: the charge-preserving braids are a stabiliser.
* `Anyon.exists_circuitMor_eq_prod`: a circuit acts by the product of its braids.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Braid (BraidGroup)
open Braid.BraidGroup (toPerm)

namespace Anyon

section States

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- **The inner product of two states** `u`, `v` of charge `t` is the scalar by which `u† ∘ v`
multiplies `t`. -/
theorem eq_stateInner_iff [IsFusion ℂ C] {t X : C} [Simple t] (u v : t ⟶ X) (r : ℂ) :
    r = stateInner u v ↔ v ≫ dagger u = r • 𝟙 t := by
  rw [stateInner, comp_dagger_eq_daggerInner_smul]
  exact ⟨fun h => h ▸ rfl, fun h => (smul_left_injective ℂ (id_nonzero t) h).symm⟩

/-- **The operations on states that keep the total charge are the morphisms**: a family of linear
maps between the states of each charge is composition with exactly one morphism. -/
theorem existsUnique_applyTotal [IsFusion ℂ C] [IsCStarFusion C] {X Y : C}
    (T : ∀ c : SimpleClass C, (c.out ⟶ X) →ₗ[ℂ] (c.out ⟶ Y)) :
    ∃! f : X ⟶ Y, ∀ Φ : TotalState X, applyTotal f Φ = fun c => T c (Φ c) := by
  classical
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  have hv (g : X ⟶ Y) (hg : ∀ Φ : TotalState X, applyTotal g Φ = fun c => T c (Φ c)) (a : d.J) :
      d.v a ≫ g = T (d.cls a) (d.v a) := by
    simpa [applyTotal] using congrFun (hg (Function.update 0 (d.cls a) (d.v a))) (d.cls a)
  have hf (Φ : TotalState X) :
      applyTotal (∑ a, dagger (d.v a) ≫ T (d.cls a) (d.v a)) Φ = fun c => T c (Φ c) := by
    funext c
    have key (a : d.J) : Φ c ≫ dagger (d.v a) ≫ T (d.cls a) (d.v a) =
        T c (Φ c ≫ dagger (d.v a) ≫ d.v a) := by
      by_cases h : c = d.cls a
      · subst h
        rw [← Category.assoc, ← Category.assoc, comp_dagger_eq_daggerInner_smul,
          Linear.smul_comp, Linear.smul_comp, Category.id_comp, Category.id_comp, map_smul]
      · rw [← Category.assoc, ← Category.assoc, SimpleClass.hom_out_eq_zero_of_ne h (_ ≫ _),
          Limits.zero_comp, Limits.zero_comp, map_zero]
    rw [applyTotal, Preadditive.comp_sum, Finset.sum_congr rfl fun a _ => key a, ← map_sum,
      ← Preadditive.comp_sum, d.sum_dagger_comp, Category.comp_id]
  exact ⟨_, hf, fun g hg => d.hom_ext fun a => (hv g hg a).trans (hv _ hf a).symm⟩

end States

section Braids

variable {n : ℕ}

/-- **The charge-preserving braids are the stabiliser of the colouring** `b`, when a braid carries
the colour of each point to where it takes the point. -/
theorem range_chargePreservingBraid {C : Type u} [MulAction (BraidGroup n) (Fin n → C)]
    (hact : ∀ (g : BraidGroup n) (x : Fin n → C) i, (g • x) (toPerm n g i) = x i)
    (b : Fin n → C) :
    Set.range (fun g : ChargePreservingBraid b => g.1) = MulAction.stabilizer (BraidGroup n) b := by
  ext g
  refine Iff.trans ⟨?_, fun h => ⟨⟨g, h⟩, rfl⟩⟩ (?_ : (∀ i, b (toPerm n g i) = b i) ↔ g • b = b)
  · rintro ⟨g, rfl⟩
    exact g.2
  · refine ⟨fun h => funext fun i => ?_, fun h i => ?_⟩
    · obtain ⟨i, rfl⟩ := (toPerm n g).surjective i
      rw [hact, h]
    · rw [← hact g b i, h]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **A circuit acts by the product of its braids**, in which the last one stands first. -/
theorem exists_circuitMor_eq_prod (b : Fin n → C) : ∀ w : List (ChargePreservingBraid b),
    ∃ h, circuitMor b w = braidMor (w.map fun g => g.1).reverse.prod b b h
  | [] => ⟨fun i => by simp, (braidMor_one b _).symm⟩
  | g :: w => by
    obtain ⟨h, e⟩ := exists_circuitMor_eq_prod b w
    have hp : ((g :: w).map fun g => g.1).reverse.prod =
        (w.map fun g => g.1).reverse.prod * g.1 := by simp
    have hg : ∀ i, b (toPerm n ((w.map fun g => g.1).reverse.prod * g.1) i) = b i := fun i => by
      rw [map_mul, Equiv.Perm.mul_apply, h, g.2]
    refine ⟨fun i => hp ▸ hg i, ?_⟩
    rw [circuitMor, e, braidMor_congr hp, braidMor_mul _ g.1 b b b g.2 h hg]

end Braids

end Anyon
