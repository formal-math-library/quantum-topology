/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.StableSystem.Extend
import Mathlib.Algebra.BigOperators.Fin

/-!
# Extension of maps from a level as a homomorphism

For two stable systems stable from a level on, sending a map of their members there to the map of
systems it extends to is additive and respects identities and composition; every map of systems
arises so at all high enough levels.

## Main results

* `CategoryTheory.StableSystemCat.extendHom`, `extendHom_id`, `extendHom_comp`
* `CategoryTheory.StableSystemCat.exists_eq_extendHom`
* `CategoryTheory.StableSystemCat.extendHom_injective`
* `CategoryTheory.StableSystemCat.total_extendHom`
-/

noncomputable section

universe w v u

namespace CategoryTheory.StableSystemCat

open StableSystem

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
  {F : ∀ n, C n ⥤ C (n + 1)} [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  {A B D : StableSystemCat R F} {n : ℕ}

/-- The map of systems that extends a map at a level where both are stable. -/
def extendHom (hA : StableSystem.start A ≤ n) (hB : StableSystem.start B ≤ n) :
    (StableSystem.obj A n ⟶ StableSystem.obj B n) →+ (A ⟶ B) where
  toFun g := germ (exists_germ_extend (R := R) hA hB g).choose
  map_zero' := germ_eq_of_eq (g := 0) hA hB (exists_germ_extend hA hB 0).choose_spec.2
    (fun _ _ _ _ => by simp) (exists_germ_extend hA hB 0).choose_spec.1
  map_add' g g' := by
    have h := (exists_germ_extend (R := R) hA hB g).choose_spec
    have h' := (exists_germ_extend (R := R) hA hB g').choose_spec
    refine germ_eq_of_eq (g := (exists_germ_extend hA hB g).choose +
      (exists_germ_extend hA hB g').choose) hA hB (exists_germ_extend hA hB _).choose_spec.2
      (fun i hi hA' hB' => ?_) ?_
    · simp [h.2 i hi hA' hB', h'.2 i hi hA' hB']
    · exact (exists_germ_extend hA hB _).choose_spec.1.trans
        (congrArg₂ (· + ·) h.1.symm h'.1.symm)

/-- A family compatible from a level is the extension of its member there. -/
theorem germ_eq_extendHom (hA : StableSystem.start A ≤ n) (hB : StableSystem.start B ≤ n)
    {f : compatibleFamilies R A B} (hf : StableSystem.CompatibleFrom A B n f.1) :
    germ f = extendHom hA hB (f.1 n) :=
  germ_eq_of_eq hA hB hf (exists_germ_extend hA hB _).choose_spec.2
    (exists_germ_extend hA hB _).choose_spec.1.symm

theorem extendHom_id (hA : StableSystem.start A ≤ n) :
    extendHom (R := R) hA hA (𝟙 (StableSystem.obj A n)) = 𝟙 A :=
  (germ_eq_extendHom hA hA (f := ⟨fun _ => 𝟙 _, n, fun _ _ _ _ => by simp⟩)
    fun _ _ _ _ => by simp).symm

theorem extendHom_comp (hA : StableSystem.start A ≤ n) (hB : StableSystem.start B ≤ n)
    (hD : StableSystem.start D ≤ n) (g : StableSystem.obj A n ⟶ StableSystem.obj B n)
    (g' : StableSystem.obj B n ⟶ StableSystem.obj D n) :
    extendHom (R := R) hA hB g ≫ extendHom hB hD g' = extendHom hA hD (g ≫ g') := by
  obtain ⟨f, hf, hfc⟩ := exists_germ_extend (R := R) hA hB g
  obtain ⟨f', hf', hfc'⟩ := exists_germ_extend (R := R) hB hD g'
  subst hf hf'
  rw [← germ_eq_extendHom hA hB hfc, ← germ_eq_extendHom hB hD hfc', germ_comp_germ]
  exact germ_eq_extendHom hA hD (compatibleFrom_comp hB hfc hfc')

/-- **Every map of systems extends its members at all high enough levels.** -/
theorem exists_eq_extendHom (f : A ⟶ B) :
    ∃ m, ∀ n, m ≤ n → ∀ (hA : StableSystem.start A ≤ n) (hB : StableSystem.start B ≤ n),
      ∃ g, f = extendHom hA hB g := by
  obtain ⟨φ, rfl⟩ := exists_germ_eq f
  obtain ⟨m, hm⟩ := φ.2
  exact ⟨m, fun n hn hA hB =>
    ⟨_, germ_eq_extendHom hA hB fun i hi => hm i (hn.trans hi)⟩⟩

/-- With faithful functors a map is determined by the map it extends to. -/
theorem extendHom_injective [∀ i, (F i).Faithful] (hA : StableSystem.start A ≤ n)
    (hB : StableSystem.start B ≤ n) : Function.Injective (extendHom (R := R) hA hB) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg => by_contra fun hne => ?_
  obtain ⟨f, hf, hfc⟩ := exists_germ_extend (R := R) hA hB g
  subst hf
  exact germ_ne_zero hA hB hfc hne ((germ_eq_extendHom hA hB hfc).trans hg)

/-- A decomposition of the identity of a member extends to one of the system. -/
theorem total_extendHom {r : ℕ} {T : Fin r → StableSystemCat R F}
    (hA : StableSystem.start A ≤ n) (hT : ∀ i, StableSystem.start (T i) ≤ n)
    (p : ∀ i, StableSystem.obj A n ⟶ StableSystem.obj (T i) n)
    (q : ∀ i, StableSystem.obj (T i) n ⟶ StableSystem.obj A n) (h : ∑ i, p i ≫ q i = 𝟙 _) :
    ∑ i, extendHom hA (hT i) (p i) ≫ extendHom (hT i) hA (q i) = 𝟙 A := by
  simp only [extendHom_comp]
  rw [← map_sum, h, extendHom_id]

end CategoryTheory.StableSystemCat

end
