import Canon.Lemmas.ComplementaryLemmas.BrauerCategory.Matching
import Canon.Lemmas.CategoryTheory.PartitionDiagram.Model
import Mathlib.CategoryTheory.Monoidal.Widesubcategory

/-!
# The subcategory of perfect matchings

The linear combinations of perfect matchings form a symmetric monoidal subcategory of the
partition category with parameter `t`.
-/

universe u

namespace ComplementaryLemmas

open CategoryTheory MonoidalCategory DeligneCategory

variable (k : Type u) [CommRing k] (t : k)

/-- The morphisms of the partition category that are linear combinations of perfect matchings. -/
def matchingMorphisms : MorphismProperty (Pre k t) := fun X Y f =>
  (show PartitionDiagram X.n Y.n →₀ k from f) ∈ Finsupp.supported k k {p | IsMatching p}

variable {k t}

/-- A property of the linear combinations of perfect matchings holds for all of them when it holds
for zero, for sums and for the multiples of a perfect matching. -/
theorem matchingMorphisms_induction {X Y : Pre k t} {motive : (X ⟶ Y) → Prop} (zero : motive 0)
    (add : ∀ f g, motive f → motive g → motive (f + g))
    (single : ∀ (p : PartitionDiagram X.n Y.n) (a : k), IsMatching p → motive (Finsupp.single p a))
    {f : X ⟶ Y} (hf : matchingMorphisms k t f) : motive f := by
  classical
  have hf' : (show PartitionDiagram X.n Y.n →₀ k from f) ∈
      Finsupp.supported k k {p | IsMatching p} := hf
  rw [Finsupp.mem_supported] at hf'
  have h := Finsupp.sum_single (show PartitionDiagram X.n Y.n →₀ k from f)
  rw [← show _ = f from h]
  exact Finset.sum_induction _ motive add zero fun p hp => single p _ (hf' hp)

theorem matchingMorphisms_single {X Y : Pre k t} {p : PartitionDiagram X.n Y.n} (hp : IsMatching p)
    (a : k) : matchingMorphisms k t (X := X) (Y := Y) (Finsupp.single p a) :=
  Finsupp.single_mem_supported k a hp

theorem matchingMorphisms_zero {X Y : Pre k t} : matchingMorphisms k t (0 : X ⟶ Y) :=
  Submodule.zero_mem _

theorem matchingMorphisms_add {X Y : Pre k t} {f g : X ⟶ Y} (hf : matchingMorphisms k t f)
    (hg : matchingMorphisms k t g) : matchingMorphisms k t (f + g) :=
  Submodule.add_mem _ hf hg

theorem matchingMorphisms_smul {X Y : Pre k t} {f : X ⟶ Y} (c : k) (hf : matchingMorphisms k t f) :
    matchingMorphisms k t (c • f) :=
  Submodule.smul_mem _ c hf

instance : (matchingMorphisms k t).IsMultiplicative where
  id_mem X := matchingMorphisms_single (isMatching_identity X.n) 1
  comp_mem {X Y Z} f g hf hg := by
    refine matchingMorphisms_induction (motive := fun f => matchingMorphisms k t (f ≫ g)) ?_
      (fun f f' h h' => ?_) (fun p a hp => ?_) hf
    · rw [Limits.zero_comp]
      exact matchingMorphisms_zero
    · rw [Preadditive.add_comp]
      exact matchingMorphisms_add h h'
    refine matchingMorphisms_induction
      (motive := fun g => matchingMorphisms k t ((Finsupp.single p a : X ⟶ Y) ≫ g)) ?_
      (fun g g' h h' => ?_) (fun q b hq => ?_) hg
    · rw [Limits.comp_zero]
      exact matchingMorphisms_zero
    · rw [Preadditive.comp_add]
      exact matchingMorphisms_add h h'
    · rw [Pre.single_comp_single]
      exact matchingMorphisms_single (hp.comp hq) _

/-- The identifications of objects are linear combinations of perfect matchings. -/
theorem matchingMorphisms_eqToHom {X Y : Pre k t} (h : X = Y) :
    matchingMorphisms k t (eqToHom h) := by
  subst h
  exact (matchingMorphisms k t).id_mem X

theorem matchingMorphisms_whiskerLeft (X : Pre k t) {Y Z : Pre k t} {f : Y ⟶ Z}
    (hf : matchingMorphisms k t f) : matchingMorphisms k t (X ◁ f) := by
  refine matchingMorphisms_induction (motive := fun f => matchingMorphisms k t (X ◁ f)) ?_
    (fun f f' h h' => ?_) (fun p a hp => ?_) hf
  · rw [MonoidalPreadditive.whiskerLeft_zero]
    exact matchingMorphisms_zero
  · rw [MonoidalPreadditive.whiskerLeft_add]
    exact matchingMorphisms_add h h'
  · rw [Pre.whiskerLeft_single]
    exact matchingMorphisms_single ((isMatching_identity _).tensor hp) a

theorem matchingMorphisms_whiskerRight {X Y : Pre k t} {f : X ⟶ Y} (hf : matchingMorphisms k t f)
    (Z : Pre k t) : matchingMorphisms k t (f ▷ Z) := by
  refine matchingMorphisms_induction (motive := fun f => matchingMorphisms k t (f ▷ Z)) ?_
    (fun f f' h h' => ?_) (fun p a hp => ?_) hf
  · rw [MonoidalPreadditive.zero_whiskerRight]
    exact matchingMorphisms_zero
  · rw [MonoidalPreadditive.add_whiskerRight]
    exact matchingMorphisms_add h h'
  · rw [Pre.single_whiskerRight]
    exact matchingMorphisms_single (hp.tensor (isMatching_identity _)) a

instance : (matchingMorphisms k t).IsMonoidalStable where
  whiskerLeft X _ _ _ hf := matchingMorphisms_whiskerLeft X hf
  whiskerRight _ hf Y := matchingMorphisms_whiskerRight hf Y
  associator_hom_mem X Y Z := matchingMorphisms_eqToHom
    (congrArg WeightedPartitionCategory.mk (Nat.add_assoc X.n Y.n Z.n))
  associator_inv_mem X Y Z := matchingMorphisms_eqToHom
    (congrArg WeightedPartitionCategory.mk (Nat.add_assoc X.n Y.n Z.n).symm)
  leftUnitor_hom_mem X := matchingMorphisms_eqToHom
    (congrArg WeightedPartitionCategory.mk (Nat.zero_add X.n))
  leftUnitor_inv_mem X := matchingMorphisms_eqToHom
    (congrArg WeightedPartitionCategory.mk (Nat.zero_add X.n).symm)
  rightUnitor_hom_mem X := matchingMorphisms_eqToHom
    (congrArg WeightedPartitionCategory.mk (Nat.add_zero X.n))
  rightUnitor_inv_mem X := matchingMorphisms_eqToHom
    (congrArg WeightedPartitionCategory.mk (Nat.add_zero X.n).symm)

variable (k t) in
/-- The category of perfect matchings: the objects are the natural numbers and the morphisms
`[n] ⟶ [m]` are the linear combinations of perfect matchings of `n + m` points, a closed loop of a
composite counting as the scalar `t`. -/
abbrev MatchingCategory : Type :=
  WideSubcategory (matchingMorphisms k t)

namespace MatchingCategory

/-- The morphisms as a submodule of the morphisms of the partition category. -/
def homEquiv (X Y : MatchingCategory k t) : (X ⟶ Y) ≃
    (Finsupp.supported k k {p | IsMatching p} : Submodule k (PartitionDiagram X.obj.n Y.obj.n →₀ k))
    where
  toFun f := ⟨f.hom, f.property⟩
  invFun f := ⟨f.1, f.2⟩

noncomputable instance preadditive : Preadditive (MatchingCategory k t) where
  homGroup X Y := (homEquiv X Y).addCommGroup
  add_comp _ _ _ f f' g := WideSubcategory.hom_ext _ (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := WideSubcategory.hom_ext _ (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

noncomputable instance linear : Linear k (MatchingCategory k t) where
  homModule X Y := (homEquiv X Y).module k
  smul_comp _ _ _ c f g := WideSubcategory.hom_ext _ (Linear.smul_comp _ _ _ c f.hom g.hom)
  comp_smul _ _ _ f c g := WideSubcategory.hom_ext _ (Linear.comp_smul _ _ _ f.hom c g.hom)

@[simp] theorem zero_hom (X Y : MatchingCategory k t) : (0 : X ⟶ Y).hom = 0 := rfl

@[simp] theorem add_hom {X Y : MatchingCategory k t} (f g : X ⟶ Y) :
    (f + g).hom = f.hom + g.hom := rfl

@[simp] theorem smul_hom {X Y : MatchingCategory k t} (c : k) (f : X ⟶ Y) :
    (c • f).hom = c • f.hom := rfl

instance monoidalPreadditive : MonoidalPreadditive (MatchingCategory k t) where
  whiskerLeft_zero {X Y Z} := WideSubcategory.hom_ext _
    (MonoidalPreadditive.whiskerLeft_zero (X := X.obj) (Y := Y.obj) (Z := Z.obj))
  zero_whiskerRight {X Y Z} := WideSubcategory.hom_ext _
    (MonoidalPreadditive.zero_whiskerRight (X := X.obj) (Y := Y.obj) (Z := Z.obj))
  whiskerLeft_add f g := WideSubcategory.hom_ext _ (MonoidalPreadditive.whiskerLeft_add f.hom g.hom)
  add_whiskerRight f g := WideSubcategory.hom_ext _
    (MonoidalPreadditive.add_whiskerRight f.hom g.hom)

instance monoidalLinear : MonoidalLinear k (MatchingCategory k t) where
  whiskerLeft_smul X _ _ c f := WideSubcategory.hom_ext _
    (MonoidalLinear.whiskerLeft_smul X.obj c f.hom)
  smul_whiskerRight c _ _ f X := WideSubcategory.hom_ext _
    (MonoidalLinear.smul_whiskerRight c f.hom X.obj)

/-- The inclusion of the category of perfect matchings in the partition category. -/
noncomputable abbrev inclusion (k : Type u) [CommRing k] (t : k) : MatchingCategory k t ⥤ Pre k t :=
  wideSubcategoryInclusion (matchingMorphisms k t)

end MatchingCategory

end ComplementaryLemmas
