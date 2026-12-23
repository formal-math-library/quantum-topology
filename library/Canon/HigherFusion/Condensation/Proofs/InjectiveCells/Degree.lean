import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The total degree of a multi-index

A map of multi-indices of total degree at most `d` either factors through one of smaller degree or
is an identity, and a map of multi-indices which is surjective in each entry is determined by its
sections.

## Main definitions

* `HigherFusion.Condensation.degree c`: the total degree.

## Main results

* `HigherFusion.Condensation.factorsBelow_or_eq`
* `HigherFusion.Condensation.exists_surjective_fac`
* `HigherFusion.Condensation.eq_of_sections`
-/

open CategoryTheory Simplicial Limits

namespace HigherFusion.Condensation

open Canon

variable {n : ℕ} {c c' : MultiSimplex n}

/-- The total degree of a multi-index. -/
def degree (c : MultiSimplex n) : ℕ :=
  ∑ i, (c i).len

/-- A map of multi-indices factors through one of degree below `d`. -/
def FactorsBelow (d : ℕ) (g : c ⟶ c') : Prop :=
  ∃ (e : MultiSimplex n) (a : c ⟶ e) (b : e ⟶ c'), degree e < d ∧ a ≫ b = g

/-- A map between indices of degree at most `d` factors below `d` or is an identity. -/
theorem factorsBelow_or_eq {d : ℕ} (g : c ⟶ c') (hc : degree c ≤ d) (hc' : degree c' ≤ d) :
    FactorsBelow d g ∨ ∃ h : c = c', g = eqToHom h := by
  let e : MultiSimplex n := fun i => image (g i)
  let a : c ⟶ e := fun i => factorThruImage (g i)
  let b : e ⟶ c' := fun i => image.ι (g i)
  have hab : a ≫ b = g := funext fun i => image.fac (g i)
  have h₁ : ∀ i, (e i).len ≤ (c i).len := fun i => SimplexCategory.len_le_of_epi (a i)
  have h₂ : ∀ i, (e i).len ≤ (c' i).len := fun i => SimplexCategory.len_le_of_mono (image.ι (g i))
  by_cases hd : degree e < d
  · exact .inl ⟨e, a, b, hd, hab⟩
  have hs₁ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h₁ i
  have hs₂ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h₂ i
  have e₁ : ∀ i, (e i).len = (c i).len := fun i =>
    (Finset.sum_eq_sum_iff_of_le fun j _ => h₁ j).1
      (le_antisymm hs₁ (hc.trans (not_lt.1 hd))) i (Finset.mem_univ i)
  have e₂ : ∀ i, (e i).len = (c' i).len := fun i =>
    (Finset.sum_eq_sum_iff_of_le fun j _ => h₂ j).1
      (le_antisymm hs₂ (hc'.trans (not_lt.1 hd))) i (Finset.mem_univ i)
  have hm : ∀ {x y : SimplexCategory} (f : x ⟶ y) [Mono f] (h : x = y), f = eqToHom h :=
    fun f _ h => by subst h; exact SimplexCategory.eq_id_of_mono f
  have hce : ∀ i, c i = e i := fun i => SimplexCategory.ext (e₁ i).symm
  have hec : ∀ i, e i = c' i := fun i => SimplexCategory.ext (e₂ i)
  refine .inr ⟨funext fun i => (hce i).trans (hec i), funext fun i => ?_⟩
  rw [← congrFun hab i, Functor.eqToHom_proj]
  change factorThruImage (g i) ≫ image.ι (g i) = _
  have : IsIso (factorThruImage (g i)) :=
    (SimplexCategory.isIso_iff_of_epi _).2 (e₁ i).symm
  rw [hm (factorThruImage (g i)) (hce i), hm (image.ι (g i)) (hec i)]
  exact eqToHom_trans _ _

/-- A map into an index of degree at most `d` is surjective in each entry or factors below `d`. -/
theorem exists_surjective_fac {d : ℕ} (g : c ⟶ c') (hc' : degree c' ≤ d) :
    FactorsBelow d g ∨ ∀ i, Function.Surjective (g i).toOrderHom := by
  by_cases hd : degree (fun i => image (g i)) < d
  · exact .inl ⟨_, fun i => factorThruImage (g i), fun i => image.ι (g i), hd,
      funext fun i => image.fac (g i)⟩
  refine .inr fun i => ?_
  have h₂ : ∀ j, (image (g j)).len ≤ (c' j).len := fun j =>
    SimplexCategory.len_le_of_mono (image.ι (g j))
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h₂ j
  have e₂ := (Finset.sum_eq_sum_iff_of_le fun j _ => h₂ j).1
    (le_antisymm hs (hc'.trans (not_lt.1 hd))) i (Finset.mem_univ i)
  have : IsIso (image.ι (g i)) := (SimplexCategory.isIso_iff_of_mono _).2 e₂
  rw [← SimplexCategory.epi_iff_surjective, ← image.fac (g i)]
  infer_instance

/-- A surjective map of finite ordinals has a section through any point. -/
theorem exists_section_through {a b : SimplexCategory} (e : a ⟶ b)
    (he : Function.Surjective e.toOrderHom) (p : Fin (a.len + 1)) :
    ∃ s : b ⟶ a, s ≫ e = 𝟙 b ∧ s.toOrderHom (e.toOrderHom p) = p := by
  classical
  let s : Fin (b.len + 1) → Fin (a.len + 1) := fun j =>
    if j = e.toOrderHom p then p else (he j).choose
  have hs : ∀ j, e.toOrderHom (s j) = j := fun j => by
    by_cases h : j = e.toOrderHom p
    · rw [h]; simp [s]
    · simp only [s, if_neg h]; exact (he j).choose_spec
  have hmono : Monotone s := fun j j' hj => by
    by_contra h
    have h' := e.toOrderHom.monotone (le_of_lt (not_le.1 h))
    rw [hs, hs] at h'
    exact h (congrArg s (le_antisymm hj h')).le
  exact ⟨SimplexCategory.Hom.mk ⟨s, hmono⟩,
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hs)), if_pos rfl⟩

/-- A surjective map of multi-indices has a section. -/
theorem exists_section (e : c ⟶ c') (he : ∀ i, Function.Surjective (e i).toOrderHom) :
    ∃ s : c' ⟶ c, s ≫ e = 𝟙 c' := by
  choose s hs using fun i => exists_section_through (e i) (he i) 0
  exact ⟨s, funext fun i => (hs i).1⟩

/-- Surjective maps of multi-indices of which each section of the first is one of the second are
equal. -/
theorem eq_of_sections {e e' : c ⟶ c'} (he : ∀ i, Function.Surjective (e i).toOrderHom)
    (h : ∀ s : c' ⟶ c, s ≫ e = 𝟙 c' → s ≫ e' = 𝟙 c') : e = e' := by
  classical
  funext i
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p => ?_))
  obtain ⟨s₀, hs₀⟩ := exists_section e he
  obtain ⟨s, hs, hp⟩ := exists_section_through (e i) (he i) p
  let t : c' ⟶ c := Function.update s₀ i s
  have ht : t ≫ e = 𝟙 c' := funext fun j => by
    change t j ≫ e j = 𝟙 (c' j)
    by_cases hj : j = i
    · subst hj
      simpa [t] using hs
    · simpa [t, Function.update_of_ne hj] using congrFun hs₀ j
  have h' := congrArg (fun f : c' i ⟶ c' i => f.toOrderHom ((e i).toOrderHom p))
    (congrFun (h t ht) i)
  change (e' i).toOrderHom ((t i).toOrderHom ((e i).toOrderHom p)) = (e i).toOrderHom p at h'
  rw [show t i = s from Function.update_self i s s₀, hp] at h'
  exact h'.symm

end HigherFusion.Condensation
