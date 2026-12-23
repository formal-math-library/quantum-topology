/-
The calculus of a second pair.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PairCalculus

/-!
# The calculus of a second pair

When surgeries factor through a pair and its difference lies in the first step of the filtration
by differences of a second pair, the two filtrations agree.  So the calculus may be run with the
second pair as soon as the brackets of the first lie in the Y-filtration and the relations hold
for the second.

## Main results

* `FiniteTypeFoundations.SurgeriesFactor.pairVec_mem`: the difference of any two classes without
  bottom genus lies in the first step.
* `FiniteTypeFoundations.PairRelations.pairCalculus`: the calculus of the second pair.
-/

noncomputable section

namespace FiniteTypeFoundations

variable {E Y E' B : LagrangianClass 3 0} (hL : LinkingCalculus)

include hL

/-- **Any two classes without bottom genus differ by a member of the first step**, being joined
by surgeries along Y-graphs. -/
theorem SurgeriesFactor.pairVec_mem (hfac : SurgeriesFactor E Y) (a b : LagrangianClass 3 0) :
    pairVec a b ∈ pairFiltration E Y 3 0 1 := by
  obtain ⟨A, C, -, ha⟩ := hL.shape a
  obtain ⟨A', C', -, hb⟩ := hL.shape b
  obtain rfl : A = A' := Matrix.ext fun _ j => j.elim0
  obtain rfl : C = C' := Matrix.ext fun j => j.elim0
  have h := hfac.filtrationFactors (single_sub_single_mem_yFiltration_one (M₀ := a)
    ⟨a, Relation.EqvGen.refl _⟩ ⟨b, (hL.classify ha).mpr hb⟩ (hL.reach ha hb))
  rw [map_sub] at h
  simpa only [ofYClass, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] using h

/-- Surgeries factor through a second pair whose first step holds the difference of the first. -/
theorem SurgeriesFactor.filtrationFactors_of_mem (hfac : SurgeriesFactor E Y)
    (hunit : ∀ {g f : ℕ} (c : LagrangianClass g f), LagrangianClass.tensor c (idClass 0) = c)
    (hY : pairVec E Y ∈ pairFiltration E' B 3 0 1) : FiltrationFactors E' B :=
  fun {g f k} _ _ hx => pairFiltration_mono E' B hunit hY g f k (hfac.filtrationFactors hx)

/-- The brackets of a second pair lie in the Y-filtration when those of the first do. -/
theorem SurgeriesFactor.pairBracket_mem_of_mem (hfac : SurgeriesFactor E Y)
    (hunit : ∀ {g f : ℕ} (c : LagrangianClass g f), LagrangianClass.tensor c (idClass 0) = c)
    (hbr : ∀ {g f k : ℕ} (M₀ : LagrangianClass g f) (R : LagrangianClass g (f + 3 * k)),
      pairBracket E Y M₀ R ∈ yFiltration M₀ k) {g f k : ℕ} (M₀ : LagrangianClass g f)
    (R : LagrangianClass g (f + 3 * k)) : pairBracket E' B M₀ R ∈ yFiltration M₀ k := by
  rw [← hL.toYClass_compL_pairPower]
  exact hL.toYClass_mem_yFiltration (fun R' => hbr M₀ R')
    (pairFiltration_mono E Y hunit (hfac.pairVec_mem hL E' B) g f k (compL_pairPower_mem E' B _))

/-- **The calculus of the second pair.** -/
theorem PairRelations.pairCalculus (hrel : PairRelations E' B)
    (hunit : ∀ {g f : ℕ} (c : LagrangianClass g f), LagrangianClass.tensor c (idClass 0) = c)
    (hfac : SurgeriesFactor E Y)
    (hbr : ∀ {g f k : ℕ} (M₀ : LagrangianClass g f) (R : LagrangianClass g (f + 3 * k)),
      pairBracket E Y M₀ R ∈ yFiltration M₀ k)
    (hY : pairVec E Y ∈ pairFiltration E' B 3 0 1) : PairCalculus E' B where
  toPairRelations := hrel
  linking := hL
  tensor_idClass_zero := hunit
  factors := hfac.filtrationFactors_of_mem hL hunit hY
  bracket_mem M₀ R _ := hfac.pairBracket_mem_of_mem hL hunit hbr M₀ R

end FiniteTypeFoundations
