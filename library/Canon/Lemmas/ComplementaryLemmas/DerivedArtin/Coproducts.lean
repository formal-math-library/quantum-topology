import Canon.Lemmas.InfinityCat.LeftLocalizationExistence
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Maps out of disjoint unions of simplicial sets

Maps `a i : A i ⟶ X` make `X` the disjoint union of the simplicial sets `A i` if every simplex of
`X` comes from exactly one simplex of one of them.  Then maps out of `X` are families of maps out of
the `A i`, and restriction along a map of disjoint unions over a base is a trivial fibration if it
is one for each part.

## Main results

* `ComplementaryLemmas.DerivedArtin.bijective_sigma_ι`: coproducts are disjoint unions.
* `ComplementaryLemmas.DerivedArtin.exists_desc_of_bijective`: maps out of a disjoint union.
* `ComplementaryLemmas.DerivedArtin.restricts_of_bijective`: restriction along a map of disjoint unions.
-/

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory InfinityCat.LeftLocalization

namespace ComplementaryLemmas.DerivedArtin

/-- A coproduct of simplicial sets is their disjoint union. -/
theorem bijective_sigma_ι {ι : Type w} (A : ι → SSet.{u}) [HasColimitsOfShape (Discrete ι) (Type u)]
    (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun p : Σ i, (A i).obj n => (Sigma.ι A p.1).app n p.2 := by
  have h := isColimitCofanMkObjOfIsColimit ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n)
    (fun i => A i) (fun i => Sigma.ι A i) (coproductIsCoproduct A)
  exact (Cofan.nonempty_isColimit_iff_bijective_fromSigma _).1 ⟨h⟩

section

variable {ι : Type w} {A : ι → SSet.{u}} {X Z : SSet.{u}} {a : ∀ i, A i ⟶ X}

/-- Maps out of a disjoint union agree if they agree on its parts. -/
theorem hom_ext_of_surjective
    (ha : ∀ n, Function.Surjective fun p : Σ i, (A i).obj n => (a p.1).app n p.2) {f g : X ⟶ Z}
    (h : ∀ i, a i ≫ f = a i ≫ g) : f = g := by
  ext n x
  obtain ⟨⟨i, y⟩, rfl⟩ := ha n x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) n) y

/-- A family of maps out of the parts of a disjoint union gives a map out of it. -/
theorem exists_desc_of_bijective
    (ha : ∀ n, Function.Bijective fun p : Σ i, (A i).obj n => (a p.1).app n p.2)
    (g : ∀ i, A i ⟶ Z) : ∃ f : X ⟶ Z, ∀ i, a i ≫ f = g i := by
  let e := fun n => Equiv.ofBijective _ (ha n)
  refine ⟨⟨fun n => ↾fun x => (g ((e n).symm x).1).app n ((e n).symm x).2, fun n m φ => ?_⟩,
    fun i => ?_⟩
  · ext x
    obtain ⟨⟨i, y⟩, rfl⟩ := (e n).surjective x
    have h : X.map φ (e n ⟨i, y⟩) = e m ⟨i, (A i).map φ y⟩ :=
      (NatTrans.naturality_apply (a i) φ y).symm
    change (g ((e m).symm (X.map φ (e n ⟨i, y⟩))).1).app m ((e m).symm (X.map φ (e n ⟨i, y⟩))).2 =
      Z.map φ ((g ((e n).symm (e n ⟨i, y⟩)).1).app n ((e n).symm (e n ⟨i, y⟩)).2)
    rw [h, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact NatTrans.naturality_apply (g i) φ y
  · ext n x
    change (g ((e n).symm (e n ⟨i, x⟩)).1).app n ((e n).symm (e n ⟨i, x⟩)).2 = (g i).app n x
    rw [Equiv.symm_apply_apply]

end

/-- **Restriction along a map of disjoint unions** is a trivial fibration if it is one for each
part. -/
theorem restricts_of_bijective {B : SSet.{u}} {W X Y : Over B} {j : X ⟶ Y} {ι : Type w}
    {A A' : ι → Over B} {f : ∀ i, A i ⟶ A' i} (a : ∀ i, A i ⟶ X) (a' : ∀ i, A' i ⟶ Y)
    (h : ∀ i, f i ≫ a' i = a i ≫ j)
    (ha : ∀ n, Function.Surjective fun p : Σ i, (A i).left.obj n => (a p.1).left.app n p.2)
    (ha' : ∀ n, Function.Bijective fun p : Σ i, (A' i).left.obj n => (a' p.1).left.app n p.2)
    (hf : ∀ i, Restricts (f i) W) : Restricts j W := by
  intro P Q b hb
  refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
  have h' : ∀ i, (f i).left ≫ (a' i).left = (a i).left ≫ j.left := fun i =>
    congrArg CommaMorphism.left (h i)
  -- the parts times a simplicial set
  have hA : ∀ (T : SSet.{u}) n, Function.Surjective fun p : Σ i, ((A i).left ⊗ T).obj n =>
      ((a p.1).left ▷ T).app n p.2 := fun T n x => by
    obtain ⟨⟨i, y⟩, hy⟩ := ha n x.1
    exact ⟨⟨i, y, x.2⟩, Prod.ext hy rfl⟩
  have hA' : ∀ (T : SSet.{u}) n, Function.Bijective fun p : Σ i, ((A' i).left ⊗ T).obj n =>
      ((a' p.1).left ▷ T).app n p.2 := fun T n => by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨i, y, t⟩ ⟨i', y', t'⟩ h
      have h₁ : (⟨i, y⟩ : Σ i, (A' i).left.obj n) = ⟨i', y'⟩ := (ha' n).1 (congrArg Prod.fst h :)
      obtain rfl : t = t' := (congrArg Prod.snd h :)
      cases h₁
      rfl
    · obtain ⟨⟨i, y⟩, hy⟩ := (ha' n).2 x.1
      exact ⟨⟨i, y, x.2⟩, Prod.ext hy rfl⟩
  choose w hw hwu hwv using fun i => exists_extension (hf i b hb) (((a' i).left ▷ P) ≫ u)
    (((a i).left ▷ Q) ≫ v) (by rw [Category.assoc, hu, whiskerRight_fst_assoc, Over.w])
    (by rw [Category.assoc, hv, whiskerRight_fst_assoc, Over.w]) (by
      rw [← comp_whiskerRight_assoc, h', comp_whiskerRight_assoc, huv, whisker_exchange_assoc])
  obtain ⟨g, hg⟩ := exists_desc_of_bijective (a := fun i => (a' i).left ▷ Q) (hA' Q) w
  refine ⟨g, hom_ext_of_surjective (a := fun i => (a' i).left ▷ Q) (fun n => (hA' Q n).2)
    fun i => ?_, hom_ext_of_surjective (a := fun i => (a' i).left ▷ P) (fun n => (hA' P n).2)
    fun i => ?_, hom_ext_of_surjective (a := fun i => (a i).left ▷ Q) (hA Q) fun i => ?_⟩
  · rw [reassoc_of% hg, hw, whiskerRight_fst_assoc, Over.w]
  · rw [← whisker_exchange_assoc, hg, hwu]
  · rw [← comp_whiskerRight_assoc, ← h', comp_whiskerRight_assoc, hg, hwv]

end ComplementaryLemmas.DerivedArtin
