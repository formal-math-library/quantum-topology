/-
Non-degenerate traces on linear categories, and their extension from generating families.
-/
import Canon.Lemmas.LinearGenerators.Basic
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# Non-degenerate traces on linear categories

A `BordismPresentation.LinearTrace k C` is a cyclic family of linear forms on the endomorphism
spaces of `C` whose pairings between opposite morphism spaces are non-degenerate.

* `LinearTrace.existsUnique_rep`: with finite-dimensional morphism spaces, every linear form on
  `x ⟶ y` is `f ↦ tr (f ≫ g)` for exactly one `g : y ⟶ x`.
* `LinearTrace.finrank_hom_comm`: opposite morphism spaces have the same dimension.
* `LinearTrace.exists_of_generates`: a cyclic family of forms with non-degenerate pairings on a
  generating family extends to a trace.
-/

universe w v u t

open CategoryTheory CategoryTheory.Limits

namespace BordismPresentation

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- A cyclic family of linear forms on the endomorphism spaces whose pairings
`(f, g) ↦ tr (f ≫ g)` are non-degenerate. -/
structure LinearTrace where
  /-- The form on the endomorphisms of an object. -/
  tr (x : C) : (x ⟶ x) →ₗ[k] k
  comm {x y : C} (f : x ⟶ y) (g : y ⟶ x) : tr x (f ≫ g) = tr y (g ≫ f)
  eq_zero {x y : C} (g : y ⟶ x) (h : ∀ f : x ⟶ y, tr x (f ≫ g) = 0) : g = 0

namespace LinearTrace

variable {k C} (t : LinearTrace k C)

/-- Two morphisms with the same pairings against all morphisms in the other direction are
equal. -/
theorem ext_left {x y : C} {g g' : y ⟶ x}
    (h : ∀ f : x ⟶ y, t.tr x (f ≫ g) = t.tr x (f ≫ g')) : g = g' :=
  sub_eq_zero.1 (t.eq_zero (g - g') fun f => by rw [Preadditive.comp_sub, map_sub, h, sub_self])

/-- The pairing of `y ⟶ x` with `x ⟶ y`, as a map into the dual space. -/
def toDual (x y : C) : (y ⟶ x) →ₗ[k] Module.Dual k (x ⟶ y) where
  toFun g := (t.tr x).comp (Linear.rightComp k x g)
  map_add' g g' := by
    ext f
    simp
  map_smul' a g := by
    ext f
    simp

/-- The value of the pairing. -/
theorem toDual_apply {x y : C} (g : y ⟶ x) (f : x ⟶ y) :
    t.toDual x y g f = t.tr x (f ≫ g) :=
  rfl

/-- The pairing is injective. -/
theorem toDual_injective (x y : C) : Function.Injective (t.toDual x y) := fun _ _ h =>
  t.ext_left fun f => LinearMap.congr_fun h f

variable [Linear.HomFinite k C]

include t in
/-- Opposite morphism spaces have the same dimension. -/
theorem finrank_hom_comm (x y : C) : Module.finrank k (x ⟶ y) = Module.finrank k (y ⟶ x) := by
  have := Linear.HomFinite.finiteDimensional_hom (k := k) (C := C)
  refine le_antisymm ?_ ?_
  · exact (LinearMap.finrank_le_finrank_of_injective (t.toDual_injective y x)).trans_eq
      Subspace.dual_finrank_eq
  · exact (LinearMap.finrank_le_finrank_of_injective (t.toDual_injective x y)).trans_eq
      Subspace.dual_finrank_eq

/-- Every linear form on `x ⟶ y` is the pairing with exactly one morphism `y ⟶ x`. -/
theorem existsUnique_rep {x y : C} (φ : Module.Dual k (x ⟶ y)) :
    ∃! g : y ⟶ x, ∀ f : x ⟶ y, t.tr x (f ≫ g) = φ f := by
  have := Linear.HomFinite.finiteDimensional_hom (k := k) (C := C)
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((t.finrank_hom_comm y x).trans Subspace.dual_finrank_eq.symm)).1 (t.toDual_injective x y) φ
  exact ⟨g, LinearMap.congr_fun hg,
    fun g' hg' => t.ext_left fun f => (hg' f).trans (LinearMap.congr_fun hg f).symm⟩

omit [Linear.HomFinite k C] in
/-- A cyclic family of forms on the endomorphisms of a generating family, with non-degenerate
pairings, extends to a trace. -/
theorem exists_of_generates {J : Type t} {G : J → C} (hG : GeneratesSummands G)
    (φ : ∀ a, (G a ⟶ G a) →ₗ[k] k)
    (hcomm : ∀ a b (f : G a ⟶ G b) (g : G b ⟶ G a), φ a (f ≫ g) = φ b (g ≫ f))
    (hnd : ∀ a b (g : G b ⟶ G a), (∀ f : G a ⟶ G b, φ a (f ≫ g) = 0) → g = 0) :
    ∃ t : LinearTrace k C, ∀ a (h : G a ⟶ G a), t.tr (G a) h = φ a h := by
  choose n j p s hps using hG
  let tr : ∀ x : C, (x ⟶ x) →ₗ[k] k := fun x => ∑ i, (φ (j x i)).comp
    ((Linear.leftComp k (G (j x i)) (s x i)).comp (Linear.rightComp k x (p x i)))
  have htr : ∀ (x : C) (h : x ⟶ x), tr x h = ∑ i, φ (j x i) (s x i ≫ h ≫ p x i) := fun x h => by
    simp [tr]
  have hins : ∀ (x y z : C) (f : x ⟶ y) (g : y ⟶ z),
      f ≫ g = ∑ l, f ≫ p y l ≫ s y l ≫ g := fun x y z f g => by
    calc f ≫ g = f ≫ (∑ l, p y l ≫ s y l) ≫ g := by rw [hps, Category.id_comp]
      _ = _ := by simp [Preadditive.sum_comp, Preadditive.comp_sum]
  have hcyc : ∀ {x y : C} (f : x ⟶ y) (g : y ⟶ x), tr x (f ≫ g) = tr y (g ≫ f) := by
    intro x y f g
    have key : ∀ {x y : C} (f : x ⟶ y) (g : y ⟶ x), tr x (f ≫ g) =
        ∑ i, ∑ l, φ (j x i) ((s x i ≫ f ≫ p y l) ≫ s y l ≫ g ≫ p x i) := by
      intro x y f g
      rw [htr, hins x y x f g]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, map_sum, Category.assoc]
    rw [key, key, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => hcomm _ _ _ _
  have hpure : ∀ a (h : G a ⟶ G a), tr (G a) h = φ a h := by
    intro a h
    calc tr (G a) h = ∑ i, φ (j (G a) i) (s (G a) i ≫ h ≫ p (G a) i) := htr _ _
      _ = ∑ i, φ a ((h ≫ p (G a) i) ≫ s (G a) i) :=
        Finset.sum_congr rfl fun i _ => hcomm _ _ _ _
      _ = φ a (h ≫ 𝟙 (G a)) := by rw [← hps]; simp [Preadditive.comp_sum]
      _ = φ a h := by rw [Category.comp_id]
  refine ⟨⟨tr, hcyc, fun {x y} g hg => ?_⟩, hpure⟩
  have hblock : ∀ i l, s y l ≫ g ≫ p x i = 0 := fun i l => hnd _ _ _ fun f => by
    rw [← hpure]
    have h1 := hg (p x i ≫ f ≫ s y l)
    rw [Category.assoc, hcyc] at h1
    simpa only [Category.assoc] using h1
  calc g = (∑ l, p y l ≫ s y l) ≫ g ≫ ∑ i, p x i ≫ s x i := by
        rw [hps, hps, Category.id_comp, Category.comp_id]
    _ = ∑ i, ∑ l, p y l ≫ (s y l ≫ g ≫ p x i) ≫ s x i := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 0 := by simp [hblock]

end LinearTrace

end BordismPresentation
