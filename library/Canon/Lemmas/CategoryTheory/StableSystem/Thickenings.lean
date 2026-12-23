/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.CohomologyNotions.StableColimit
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# Modules on the infinitesimal neighbourhoods of a closed subscheme

The modules over `A ⧸ I ^ n`, restricted to `A ⧸ I ^ (n + 1)`, are a sequence of categories.  The
stable systems along it are the `A`-modules that are killed by a power of `I`.

## Main results

* `CategoryTheory.StableSystemCat.faithful_lift`, `CategoryTheory.StableSystemCat.full_lift`: fully
  faithful functors on the levels give a fully faithful functor on stable systems.
* `CategoryTheory.StableSystemCat.exists_killed_system`,
  `CategoryTheory.StableSystemCat.nonempty_equivalence_killedByPower`: the `A`-modules killed by a
  power of `I`.
-/

noncomputable section

universe w v u v' u'

namespace CategoryTheory.StableSystemCat

section Lift

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
  {F : ∀ n, C n ⥤ C (n + 1)} [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  {D : Type u'} [Category.{v'} D] {G : ∀ n, C n ⥤ D} (θ : ∀ n, G n ≅ F n ⋙ G (n + 1))

set_option backward.isDefEq.respectTransparency false in
/-- Faithful functors on the levels give a faithful functor on stable systems. -/
theorem faithful_lift [∀ n, (G n).Faithful] : (lift (R := R) θ).Faithful where
  map_injective {A B} f f' h := by
    obtain ⟨m, hm⟩ := exists_eq_extendHom f
    obtain ⟨m', hm'⟩ := exists_eq_extendHom f'
    obtain ⟨n, hn, hn', hA, hB⟩ : ∃ n, m ≤ n ∧ m' ≤ n ∧ StableSystem.start A ≤ n ∧
      StableSystem.start B ≤ n := ⟨m + m' + StableSystem.start A + StableSystem.start B, by omega⟩
    obtain ⟨g, rfl⟩ := hm n hn hA hB
    obtain ⟨g', rfl⟩ := hm' n hn' hA hB
    rw [lift_map_extendHom, lift_map_extendHom, valueMap, valueMap, cancel_epi, cancel_mono] at h
    rw [(G n).map_injective h]

set_option backward.isDefEq.respectTransparency false in
/-- Full functors on the levels give a full functor on stable systems. -/
theorem full_lift [∀ n, (G n).Full] : (lift (R := R) θ).Full where
  map_surjective {A B} φ := by
    obtain ⟨n, hA, hB⟩ : ∃ n, StableSystem.start A ≤ n ∧ StableSystem.start B ≤ n :=
      ⟨_, le_max_left _ _, le_max_right _ _⟩
    refine ⟨extendHom hA hB
      ((G n).preimage ((valueIso θ A hA).inv ≫ φ ≫ (valueIso θ B hB).hom)), ?_⟩
    rw [lift_map_extendHom, valueMap, Functor.map_preimage]
    simp

end Lift

/-- Restriction along a surjective homomorphism is full. -/
theorem full_restrictScalars {S T : Type*} [Ring S] [Ring T] {f : S →+* T}
    (hf : Function.Surjective f) : (ModuleCat.restrictScalars.{v} f).Full where
  map_surjective {M N} g := ⟨ModuleCat.ofHom
    { toFun := g
      map_add' := g.hom.map_add
      map_smul' := fun t x => by
        obtain ⟨s, rfl⟩ := hf t
        exact g.hom.map_smul s x }, rfl⟩

variable {A : Type u} [CommRing A] (I : Ideal A)

variable {I} in
/-- A module killed by an ideal is a module over the quotient. -/
theorem exists_restrictScalars_iso (M : ModuleCat.{v} A) (hM : I ≤ Module.annihilator A M) :
    ∃ N, Nonempty ((ModuleCat.restrictScalars.{v} (Ideal.Quotient.mk I)).obj N ≅ M) := by
  let _ := Module.IsTorsionBySet.module (R := A) (M := M) (I := I)
    fun x a => Module.mem_annihilator.1 (hM a.2) x
  exact ⟨ModuleCat.of _ M, ⟨(AddEquiv.toLinearEquiv
    (M := ↑((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj (ModuleCat.of _ M))) (M₂ := M)
    (AddEquiv.refl M) fun _ _ => rfl).toModuleIso⟩⟩

/-- A module killed by a power of `I` gives a stable system. -/
theorem exists_killed_system (M : ModuleCat.{v} A) {m : ℕ}
    (hM : I ^ m ≤ Module.annihilator A M) :
    ∃ X : StableSystem (C := fun n => ModuleCat.{v} (A ⧸ I ^ n))
      (fun n => ModuleCat.restrictScalars (Ideal.Quotient.factorPow I n.le_succ)),
      X.start = m ∧ ∀ n, m ≤ n →
        Nonempty ((ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ n))).obj (X.obj n) ≅ M) := by
  obtain ⟨N, ⟨e⟩⟩ := exists_restrictScalars_iso M hM
  let F (n : ℕ) := ModuleCat.restrictScalars.{v} (Ideal.Quotient.factorPow I n.le_succ)
  have hF (n : ℕ) : (F n).Additive := inferInstanceAs (ModuleCat.restrictScalars _).Additive
  let X : StableSystem F := spreadSystem ℤ F m N
  refine ⟨X, rfl, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact ⟨(ModuleCat.restrictScalars _).mapIso (spreadSystemIso ℤ F m N) ≪≫ e⟩
  | succ n hn ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(ModuleCat.restrictScalars _).mapIso (X.iso n hn).symm ≪≫
      ((ModuleCat.restrictScalarsComp' _ _ _ rfl).app (X.obj n)).symm ≪≫ e⟩

/-- **The modules on the infinitesimal neighbourhoods.** The colimit of the categories of modules
over `A ⧸ I ^ n` is the category of the `A`-modules killed by a power of `I`. -/
theorem nonempty_equivalence_killedByPower :
    Nonempty (StableSystemCat ℤ (C := fun n => ModuleCat.{v} (A ⧸ I ^ n))
        (fun n => ModuleCat.restrictScalars (Ideal.Quotient.factorPow I n.le_succ)) ≌
      ObjectProperty.FullSubcategory fun M : ModuleCat.{v} A =>
        ∃ n, I ^ n ≤ Module.annihilator A M) := by
  let G (n : ℕ) : ModuleCat.{v} (A ⧸ I ^ n) ⥤ ModuleCat.{v} A :=
    ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ n))
  let F (n : ℕ) := ModuleCat.restrictScalars.{v} (Ideal.Quotient.factorPow I n.le_succ)
  let θ (n : ℕ) : G n ≅ F n ⋙ G (n + 1) := ModuleCat.restrictScalarsComp' _ _ _ rfl
  have hG (n : ℕ) : (G n).Full := full_restrictScalars Ideal.Quotient.mk_surjective
  have hG' (n : ℕ) : (G n).Faithful := inferInstanceAs (ModuleCat.restrictScalars _).Faithful
  have hF (n : ℕ) : (F n).Additive := inferInstanceAs (ModuleCat.restrictScalars _).Additive
  let P : ObjectProperty (ModuleCat.{v} A) := fun M => ∃ n, I ^ n ≤ Module.annihilator A M
  let L : StableSystemCat ℤ F ⥤ ModuleCat.{v} A := lift θ
  have : L.Full := full_lift θ
  have : L.Faithful := faithful_lift θ
  have hL X : P (L.obj X) := by
    refine ⟨StableSystem.start X, fun a ha => Module.mem_annihilator.2 fun x => ?_⟩
    let M := StableSystem.obj X (StableSystem.start X)
    exact (congrArg (fun b => b • (show M from x)) (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans
      (zero_smul _ _)
  have : (P.lift L hL).EssSurj := ⟨fun ⟨M, n, hn⟩ => by
    obtain ⟨N, ⟨e⟩⟩ := exists_restrictScalars_iso M hn
    exact ⟨(ofLevel ℤ F n).obj N, ⟨P.isoMk ((ofLevelLift θ n).app N ≪≫ e)⟩⟩⟩
  have : (P.lift L hL).IsEquivalence := { }
  exact ⟨(P.lift L hL).asEquivalence⟩

end CategoryTheory.StableSystemCat

end
