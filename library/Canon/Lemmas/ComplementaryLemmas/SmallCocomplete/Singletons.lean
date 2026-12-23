import Canon.Lemmas.ComplementaryLemmas.SmallCocomplete.Multilinear

/-!
# Maps of several variables in ordered sets

A map from a product of nerves of ordered sets to a small quasicategory with small colimits, which
preserves small colimits in each variable, preserves least upper bounds in each variable.  When the
ordered sets are those of the subsets of sets, its values are the least upper bounds of those at
families of singletons.

## Main results

* `ComplementaryLemmas.SmallCocomplete.isLUB_valuesAt`
* `ComplementaryLemmas.SmallCocomplete.isLUB_valuesAt_singletons`
* `ComplementaryLemmas.SmallCocomplete.exists_isLUB`: all least upper bounds exist.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open SSet hiding fullSubcomplex
open InfinityCat

noncomputable section

namespace ComplementaryLemmas.SmallCocomplete

section Variables

variable {ι : Type} {L : ι → Type u} [∀ i, Preorder (L i)] {E : SSet.{u}} [Quasicategory E]

/-- The object of the value of a map of several variables in ordered sets. -/
def valuesAt (g : piSSet (fun i => nerve (L i)) ⟶ E) (s : ∀ i, L i) : Objects E :=
  .of (g.app (op ⦋0⦌) fun i => nerveEquiv.symm (s i))

/-- The values are ordered. -/
theorem valuesAt_mono (g : piSSet (fun i => nerve (L i)) ⟶ E) : Monotone (valuesAt g) :=
  fun _ _ h => ⟨Edge.map (X := piSSet fun i => nerve (L i))
    ⟨fun i => (nerve.homEquiv.symm (homOfLE (h i))).edge,
      funext fun i => (nerve.homEquiv.symm (homOfLE (h i))).src_eq,
      funext fun i => (nerve.homEquiv.symm (homOfLE (h i))).tgt_eq⟩ g⟩

variable [DecidableEq ι]

omit [Quasicategory E] in
/-- The value when one variable varies. -/
theorem valueAt_insert (g : piSSet (fun i => nerve (L i)) ⟶ E) (s : ∀ i, L i) (i : ι) (b : L i) :
    valueAt
        (piSSetInsert (X := fun i => nerve (L i)) i (fun i' _ => nerveEquiv.symm (s i')) ≫ g) b =
      valuesAt g (Function.update s i b) := by
  refine congrArg (fun v => Objects.of (g.app (op ⦋0⦌) v)) (funext fun i' => ?_)
  by_cases h : i' = i
  · subst h
    rw [Function.update_self]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm b))
      (piSSetInsert_proj_self (X := fun i => nerve (L i)) i' fun i' _ => nerveEquiv.symm (s i'))
  · rw [Function.update_of_ne h]
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm b)) (piSSetInsert_proj_of_ne
      (X := fun i => nerve (L i)) i (fun i' _ => nerveEquiv.symm (s i')) h)).trans
        (InfinityCat.const_app_vertex _ _)

/-- Maps that preserve colimits separately preserve least upper bounds in each variable. -/
theorem isLUB_valuesAt (hE : ∀ K : SSet.{u}, HasColimitsOfShape K E)
    {g : piSSet (fun i => nerve (L i)) ⟶ E} (hg : PreservesColimitsSeparately.{u} g)
    (s : ∀ i, L i) (i : ι) {S : Set (L i)} {b : L i} (hb : IsLUB S b) :
    IsLUB ((fun c => valuesAt g (Function.update s i c)) '' S)
      (valuesAt g (Function.update s i b)) := by
  have h := (preservesSmallColimits_iff_isLUB hE _).1
    (hg i fun i' _ => nerveEquiv.symm (s i')) S b hb
  rw [valueAt_insert, show valueAt _ = _ from funext fun c => valueAt_insert g s i c] at h
  exact h

end Variables

/-- A set is the union of its singletons. -/
theorem isLUB_singletons {A : Type u} (t : Set A) : IsLUB ((fun a => ({a} : Set A)) '' t) t :=
  ⟨by
    rintro _ ⟨a, ha, rfl⟩
    exact Set.singleton_subset_iff.2 ha,
  fun _ hc a ha => Set.singleton_subset_iff.1 (hc ⟨a, ha, rfl⟩)⟩

variable {ι : Type} [Finite ι] [DecidableEq ι] {A : ι → Type u} {E : SSet.{u}} [Quasicategory E]
  (hE : ∀ K : SSet.{u}, HasColimitsOfShape K E)

include hE in
/-- Maps of sets that preserve colimits separately are determined by their values at singletons. -/
theorem isLUB_valuesAt_singletons {g : piSSet (fun i => nerve (Set (A i))) ⟶ E}
    (hg : PreservesColimitsSeparately.{u} g) (s : ∀ i, Set (A i)) :
    IsLUB ((fun a : ∀ i, A i => valuesAt g fun i => ({a i} : Set (A i))) '' {a | ∀ i, a i ∈ s i})
      (valuesAt g s) := by
  cases nonempty_fintype ι
  refine ⟨?_, fun z hz => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact valuesAt_mono g fun i => Set.singleton_subset_iff.2 (ha i)
  suffices h : ∀ T : Finset ι, (∀ s' : ∀ i, Set (A i), (∀ i ∈ T, ∃ a ∈ s i, s' i = {a}) →
      (∀ i ∉ T, s' i = s i) → valuesAt g s' ≤ z) → valuesAt g s ≤ z by
    refine h Finset.univ fun s' h₁ _ => ?_
    choose a ha ha' using fun i => h₁ i (Finset.mem_univ i)
    obtain rfl : s' = fun i => {a i} := funext ha'
    exact hz ⟨a, ha, rfl⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun h => h s (fun i hi => absurd hi (Finset.notMem_empty i)) fun _ _ => rfl
  | insert i T hi ih =>
    refine fun h => ih fun s' h₁ h₂ => ?_
    have h₃ := isLUB_valuesAt hE hg s' i (isLUB_singletons (s' i))
    rw [Function.update_eq_self] at h₃
    refine h₃.2 ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine h _ (fun j hj => ?_) fun j hj => ?_
    · by_cases hji : j = i
      · subst hji
        exact ⟨a, h₂ j hi ▸ ha, Function.update_self ..⟩
      · obtain ⟨b, hb, hb'⟩ := h₁ j (Finset.mem_of_mem_insert_of_ne hj hji)
        exact ⟨b, hb, (Function.update_of_ne hji _ _).trans hb'⟩
    · rw [Finset.mem_insert, not_or] at hj
      exact (Function.update_of_ne hj.1 _ _).trans (h₂ j hj.2)

/-- Every object is the value at itself. -/
theorem valueAt_trivialFibrationSection (b : Objects E) :
    valueAt (trivialFibrationSection (trivialFibrations_toOrder hE)) b = b :=
  (toOrder_app _).symm.trans ((congrArg (fun φ : nerve (Objects E) ⟶ nerve (Objects E) =>
    nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm b)))
      (trivialFibrationSection_comp (trivialFibrations_toOrder hE))).trans
        (nerveEquiv.apply_symm_apply b))

include hE in
/-- Sets of objects have least upper bounds. -/
theorem exists_isLUB (S : Set (Objects E)) : ∃ x, IsLUB S x := by
  let σ := trivialFibrationSection (trivialFibrations_toOrder hE)
  let i : nerve {x // x ∈ S} ⟶ nerve (Objects E) :=
    nerveMap (Monotone.functor (f := fun x : {x // x ∈ S} => x.1) fun _ _ h => h)
  obtain ⟨h, x, h₁, h₂⟩ := hE _ (i ≫ σ)
  have h₃ := (isColimitCocone_iff_isLUB hE h x h₂.1).1 h₂
  have e : (fun k : (nerve {x // x ∈ S}) _⦋0⦌ => Objects.of ((ι₀ ≫ h).app _ k)) =
      fun k => (nerveEquiv k).1 := by
    rw [h₁]
    exact funext fun k => (congrArg (fun w => Objects.of (σ.app _ w))
      (nerveEquiv.symm_apply_apply (i.app _ k)).symm).trans (valueAt_trivialFibrationSection hE _)
  rw [e] at h₃
  refine ⟨.of x, cast (congrArg (IsLUB · _) (Set.ext fun y => ⟨?_, fun hy => ?_⟩)) h₃⟩
  · rintro ⟨k, rfl⟩
    exact (nerveEquiv k).2
  · exact ⟨nerveEquiv.symm ⟨y, hy⟩, rfl⟩

end ComplementaryLemmas.SmallCocomplete
