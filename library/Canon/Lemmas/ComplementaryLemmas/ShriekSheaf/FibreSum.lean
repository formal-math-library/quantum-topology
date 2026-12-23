import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Sums over the fibres of a map

The direct image with compact supports of a function is its sum over the fibres. For maps with
finite fibres it respects composition; base change and the projection formula hold for all maps.
-/

universe u

open CategoryTheory

namespace ComplementaryLemmas.ShriekSheaf

/-- The maps of sets with finite fibres. -/
def finiteFibres : MorphismProperty (Type u) := fun X Y f => ∀ y : Y, {x : X | f x = y}.Finite

/-- The sum of a function over the fibres of a map. -/
noncomputable def fibreSum {X Y : Type*} {R : Type*} [AddCommMonoid R] (f : X → Y) (φ : X → R) :
    Y → R := fun y => ∑ᶠ x ∈ {x | f x = y}, φ x

/-- Sums over the fibres of a composite, for maps with finite fibres. -/
lemma fibreSum_comp {X Y Z R : Type*} [AddCommMonoid R] {f : X → Y} {g : Y → Z}
    (hf : ∀ y, {x | f x = y}.Finite) (hg : ∀ z, {y | g y = z}.Finite) (φ : X → R) :
    fibreSum (g ∘ f) φ = fibreSum g (fibreSum f φ) := by
  classical
  funext z
  have h : {x | (g ∘ f) x = z} = ⋃ y ∈ {y | g y = z}, {x | f x = y} := by
    ext x
    simp
  simp only [fibreSum]
  rw [h, finsum_mem_biUnion ?_ (hg z) fun y _ => hf y]
  intro a _ b _ hab
  exact Set.disjoint_left.2 fun x hx hx' => hab (hx.symm.trans hx')

/-- Base change for sums over the fibres: a cartesian square identifies the fibres. -/
lemma fibreSum_baseChange {X' X Y' Y : Type u} {R : Type*} [AddCommMonoid R] {g' : X' ⟶ X}
    {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g) (φ : X → R) (y : Y') :
    fibreSum f φ (g y) = fibreSum f' (fun x => φ (g' x)) y := by
  refine (finsum_mem_eq_of_bijOn g' ⟨fun x hx => ?_, fun a ha b hb h => ?_, fun x hx => ?_⟩
    fun _ _ => rfl).symm
  · exact (ConcreteCategory.congr_hom sq.w x).trans (congrArg g (show f' x = y from hx))
  · exact Limits.Types.ext_of_isPullback sq h (ha.trans hb.symm)
  · obtain ⟨a, ha, hb⟩ := Limits.Types.exists_of_isPullback sq x y hx
    exact ⟨a, hb, ha⟩

/-- The projection formula for sums over finite fibres. -/
lemma fibreSum_mul {X Y R : Type*} [NonUnitalNonAssocSemiring R] {f : X → Y}
    (hf : ∀ y, {x | f x = y}.Finite) (φ : X → R) (ψ : Y → R) :
    fibreSum f (fun x => φ x * ψ (f x)) = fun y => fibreSum f φ y * ψ y := by
  funext y
  simp only [fibreSum]
  rw [finsum_mem_eq_finite_toFinset_sum _ (hf y), finsum_mem_eq_finite_toFinset_sum _ (hf y),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [((hf y).mem_toFinset.1 hx : f x = y)]

/-- The projection formula for sums over finite fibres, with the other factor on the left. -/
lemma fibreSum_mul_left {X Y R : Type*} [NonUnitalNonAssocSemiring R] {f : X → Y}
    (hf : ∀ y, {x | f x = y}.Finite) (φ : X → R) (ψ : Y → R) :
    fibreSum f (fun x => ψ (f x) * φ x) = fun y => ψ y * fibreSum f φ y := by
  funext y
  simp only [fibreSum]
  rw [finsum_mem_eq_finite_toFinset_sum _ (hf y), finsum_mem_eq_finite_toFinset_sum _ (hf y),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [((hf y).mem_toFinset.1 hx : f x = y)]

lemma finiteFibres_comp {X Y Z : Type u} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : finiteFibres f)
    (hg : finiteFibres g) : finiteFibres (f ≫ g) := fun z => by
  refine ((hg z).biUnion fun y _ => hf y).subset fun x hx => ?_
  exact Set.mem_biUnion (show f x ∈ {y | g y = z} from hx) rfl

lemma finiteFibres_baseChange {X' X Y' Y : Type u} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {g : Y' ⟶ Y} (sq : IsPullback g' f' f g) (hf : finiteFibres f) : finiteFibres f' := by
  refine fun y => Set.Finite.of_finite_image (f := g') ((hf (g y)).subset ?_) fun a ha b hb h =>
    Limits.Types.ext_of_isPullback sq h (ha.trans hb.symm)
  rintro _ ⟨x, hx, rfl⟩
  exact (ConcreteCategory.congr_hom sq.w x).trans (congrArg g (show f' x = y from hx))

lemma finiteFibres_section {X Y : Type u} {s : Y ⟶ X} {f : X ⟶ Y} (hs : s ≫ f = 𝟙 Y) :
    finiteFibres s := fun x => Set.Subsingleton.finite fun a ha b hb => by
  have h (y : Y) : f (s y) = y := ConcreteCategory.congr_hom hs y
  rw [← h a, ← h b, (ha : s a = x), (hb : s b = x)]

end ComplementaryLemmas.ShriekSheaf
