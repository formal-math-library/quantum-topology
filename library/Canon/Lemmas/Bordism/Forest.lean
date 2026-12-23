/-
Forests: the normal form of the planar classes of bordisms with empty incoming end.
-/
import Canon.Lemmas.Bordism.Spider
import Canon.Lemmas.Bordism.PlanarClass

/-!
# Forests in the bordism category

A *forest* (`BordismB.IsForest`) is a class `∅ ⟶ X` of oriented surfaces built from the empty
class by disjoint unions with spiders (spheres with several outgoing circles) and by relabelling
the outgoing end along orientation-preserving diffeomorphisms.  Forests are the normal form of
the planar classes with empty incoming end: this file shows that they are stable under the four
elementary pieces of a Morse decomposition attached to the last circles of the outgoing end, as
long as the result is planar, and that a forest with one outgoing circle is the disc.

## Main results

* `BordismB.IsForest.exists_leg`: a marked circle of the outgoing end of a forest is the first
  leg of one of its spiders.
* `BordismB.IsForest.comp_whiskerLeft_disc`, `BordismB.IsForest.comp_whiskerLeft_copants`,
  `BordismB.IsForest.comp_whiskerLeft_cap`, `BordismB.IsForest.comp_whiskerLeft_pants`: a forest
  followed by a disc, a reversed pair of pants, a reversed disc or a pair of pants is a forest;
  for the last two, provided the composite is planar.
* `BordismB.IsForest.eq_mk_disc`: a forest with outgoing end the circle is the class of the
  disc.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {M N L : ClosedOrientedManifold 1}

/-- The forests: the classes `∅ → X` built from the empty class by disjoint unions with
spiders and by relabelling the outgoing end along orientation-preserving diffeomorphisms. -/
inductive IsForest : ∀ {X : ClosedOrientedManifold 1}, (𝟙_ (ClosedOrientedManifold 1) ⟶ X) → Prop
  | unit : IsForest (𝟙 (𝟙_ (ClosedOrientedManifold 1)))
  | tree {Y : ClosedOrientedManifold 1} (g : 𝟙_ (ClosedOrientedManifold 1) ⟶ Y) (k : ℕ) :
      IsForest g → IsForest ((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g ⊗ₘ spider k))
  | iso {X X' : ClosedOrientedManifold 1} (f : 𝟙_ (ClosedOrientedManifold 1) ⟶ X) (φ : X ≅ X') :
      IsGeometric φ → IsForest f → IsForest (f ≫ φ.hom)

/-! ### The marked circle of a forest -/

section Unit

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of the unit object with itself is the identity. -/
theorem braiding_tensorUnit_tensorUnit :
    (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]

/-- Three morphisms from the unit object, tensored in the order `a`, `b`, `c` and carried by
the exchange of the last two factors, are the same morphisms tensored in the order `a`, `c`,
`b`. -/
theorem unit_tensorHom_swap {A B D : C} (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B) (c : 𝟙_ C ⟶ D) :
    (ρ_ (𝟙_ C)).inv ≫ (((ρ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) ⊗ₘ c) ≫ (α_ A B D).hom ≫
      (A ◁ (β_ B D).hom) ≫ (α_ A D B).inv =
    (ρ_ (𝟙_ C)).inv ≫ (((ρ_ (𝟙_ C)).inv ≫ (a ⊗ₘ c)) ⊗ₘ b) := by
  have h1 : (((ρ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) ⊗ₘ c) =
      ((ρ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ ((a ⊗ₘ b) ⊗ₘ c) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : (((ρ_ (𝟙_ C)).inv ≫ (a ⊗ₘ c)) ⊗ₘ b) =
      ((ρ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ ((a ⊗ₘ c) ⊗ₘ b) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have h3 : ((a ⊗ₘ b) ⊗ₘ c) ≫ (α_ A B D).hom ≫ (A ◁ (β_ B D).hom) ≫ (α_ A D B).inv =
      ((a ⊗ₘ c) ⊗ₘ b) := by
    rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, BraidedCategory.braiding_naturality, braiding_tensorUnit_tensorUnit,
      Category.id_comp, associator_inv_naturality, Iso.hom_inv_id_assoc]
  rw [h1, h2, Category.assoc, h3]

end Unit

/-- The two ways of carrying the marked circle of a first spider to the last place past a
second tree agree: an identity between the classes attached to diffeomorphisms. -/
theorem leg_tail_eq {Y₁ X' M₁ T₀ T₁ : ClosedOrientedManifold 1}
    (d₁ : (Y₁ ⊗ T₁).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X'.carrier)
    (hd₁ : (Y₁ ⊗ T₁).orientation.Preserves X'.orientation d₁)
    (d' : (X' ⊗ T₀).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M₁.carrier)
    (hd' : (X' ⊗ T₀).orientation.Preserves M₁.orientation d') :
    (((Y₁ ◁ (β_ circle T₁).hom) ≫ (α_ Y₁ T₁ circle).inv ≫
        ((isoOfDiffeo d₁ hd₁).hom ▷ circle)) ▷ T₀) ≫ (α_ X' circle T₀).hom ≫
      (X' ◁ (β_ circle T₀).hom) ≫ (α_ X' T₀ circle).inv ≫
        ((isoOfDiffeo d' hd').hom ▷ circle) =
    (α_ Y₁ (circle ⊗ T₁) T₀).hom ≫ (Y₁ ◁ (β_ (circle ⊗ T₁) T₀).hom) ≫
      (α_ Y₁ T₀ (circle ⊗ T₁)).inv ≫ ((Y₁ ⊗ T₀) ◁ (β_ circle T₁).hom) ≫
        (α_ (Y₁ ⊗ T₀) T₁ circle).inv ≫
          (((α_ Y₁ T₀ T₁).hom ≫ (Y₁ ◁ (β_ T₀ T₁).hom) ≫ (α_ Y₁ T₁ T₀).inv ≫
            ((isoOfDiffeo d₁ hd₁).hom ▷ T₀) ≫ (isoOfDiffeo d' hd').hom) ▷ circle) := by
  simp only [associator_eq, braiding_eq, isoOfDiffeo_hom, isoOfDiffeo_inv, whiskerLeft_ofDiffeo,
    whiskerRight_ofDiffeo, ofDiffeo_comp_ofDiffeo']
  refine Hom.ofDiffeo_congr _ _ ?_
  rintro ((y | (z | t)) | t₀) <;> rfl

/-- When the marked circle lies on a spider `s₁` of the forest in front of the last tree `s₀`:
carrying it to the last place and then past the last tree is the same as adding the last tree
to the forest first and then carrying the circle to the last place. -/
theorem leg_of_left {Y₁ X' M₁ T₀ T₁ : ClosedOrientedManifold 1}
    (g₁ : 𝟙_ (ClosedOrientedManifold 1) ⟶ Y₁)
    (s₁ : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle ⊗ T₁)
    (s₀ : 𝟙_ (ClosedOrientedManifold 1) ⟶ T₀)
    (d₁ : (Y₁ ⊗ T₁).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X'.carrier)
    (hd₁ : (Y₁ ⊗ T₁).orientation.Preserves X'.orientation d₁)
    (d' : (X' ⊗ T₀).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M₁.carrier)
    (hd' : (X' ⊗ T₀).orientation.Preserves M₁.orientation d') :
    (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫
        (((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g₁ ⊗ₘ s₁) ≫
          (Y₁ ◁ (β_ circle T₁).hom) ≫ (α_ Y₁ T₁ circle).inv ≫
            ((isoOfDiffeo d₁ hd₁).hom ▷ circle)) ⊗ₘ s₀) ≫ (α_ X' circle T₀).hom ≫
          (X' ◁ (β_ circle T₀).hom) ≫ (α_ X' T₀ circle).inv ≫
            ((isoOfDiffeo d' hd').hom ▷ circle) =
      (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫
        (((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g₁ ⊗ₘ s₀)) ⊗ₘ s₁) ≫
          ((Y₁ ⊗ T₀) ◁ (β_ circle T₁).hom) ≫ (α_ (Y₁ ⊗ T₀) T₁ circle).inv ≫
            (((α_ Y₁ T₀ T₁).hom ≫ (Y₁ ◁ (β_ T₀ T₁).hom) ≫ (α_ Y₁ T₁ T₀).inv ≫
              ((isoOfDiffeo d₁ hd₁).hom ▷ T₀) ≫ (isoOfDiffeo d' hd').hom) ▷ circle) := by
  have e1 : (((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g₁ ⊗ₘ s₁) ≫
      (Y₁ ◁ (β_ circle T₁).hom) ≫ (α_ Y₁ T₁ circle).inv ≫
        ((isoOfDiffeo d₁ hd₁).hom ▷ circle)) ⊗ₘ s₀) =
      (((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g₁ ⊗ₘ s₁)) ⊗ₘ s₀) ≫
        (((Y₁ ◁ (β_ circle T₁).hom) ≫ (α_ Y₁ T₁ circle).inv ≫
          ((isoOfDiffeo d₁ hd₁).hom ▷ circle)) ▷ T₀) := by
    rw [tensorHom_comp_whiskerRight, Category.assoc]
  rw [e1, ← Category.assoc ((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv)
    (((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g₁ ⊗ₘ s₀)) ⊗ₘ s₁),
    ← unit_tensorHom_swap g₁ s₁ s₀]
  simp only [Category.assoc]
  rw [leg_tail_eq d₁ hd₁ d' hd']

section Front

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The marked circle of the last tree of a forest, moved to the first leg of its spider by a
relabelling that the spider absorbs, is carried to the last place by the braiding. -/
theorem leg_of_right {Y c T R' M : C} (g : 𝟙_ C ⟶ Y) (s : 𝟙_ C ⟶ c ⊗ T) (π : c ⊗ T ⟶ c ⊗ T)
    (hπ : s ≫ π = s) (σ' : T ⟶ R') (ψ' : Y ⊗ R' ⟶ M) :
    ((ρ_ (𝟙_ C)).inv ≫ (g ⊗ₘ s)) ≫ (Y ◁ (π ≫ (c ◁ σ') ≫ (β_ c R').hom)) ≫
        (α_ Y R' c).inv ≫ (ψ' ▷ c) =
      (ρ_ (𝟙_ C)).inv ≫ (g ⊗ₘ s) ≫ (Y ◁ (β_ c T).hom) ≫ (α_ Y T c).inv ≫
        (((Y ◁ σ') ≫ ψ') ▷ c) := by
  have e : s ≫ π ≫ (c ◁ σ') ≫ (β_ c R').hom = s ≫ (β_ c T).hom ≫ (σ' ▷ c) := by
    rw [← Category.assoc, hπ, BraidedCategory.braiding_naturality_right]
  have h1 : (g ⊗ₘ s) ≫ (Y ◁ (π ≫ (c ◁ σ') ≫ (β_ c R').hom)) =
      (g ⊗ₘ s) ≫ (Y ◁ (β_ c T).hom) ≫ (Y ◁ (σ' ▷ c)) := by
    rw [tensorHom_comp_whiskerLeft, e, ← tensorHom_comp_whiskerLeft,
      MonoidalCategory.whiskerLeft_comp]
  rw [Category.assoc, ← Category.assoc (g ⊗ₘ s), h1]
  simp only [Category.assoc, comp_whiskerRight, associator_inv_naturality_middle_assoc]

end Front

/-- A forest followed by a relabelling of its end as a one-manifold with a marked circle is a
forest and a spider whose first leg is carried to the marked circle. -/
theorem IsForest.exists_leg_comp {X : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ X} (hf : IsForest f) :
    ∀ {M₁ : ClosedOrientedManifold 1} (φ : X ≅ M₁ ⊗ circle), IsGeometric φ →
      ∃ (Y : ClosedOrientedManifold 1) (g : 𝟙_ (ClosedOrientedManifold 1) ⟶ Y) (k : ℕ)
        (ψ : Y ⊗ BraidRep.tensorPow circle k ≅ M₁), IsForest g ∧ IsGeometric ψ ∧
          f ≫ φ.hom = (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g ⊗ₘ spider k) ≫
            (Y ◁ (β_ circle (BraidRep.tensorPow circle k)).hom) ≫
              (α_ Y (BraidRep.tensorPow circle k) circle).inv ≫ (ψ.hom ▷ circle) := by
  induction hf with
  | unit =>
    intro M₁ φ hφ
    exact (hφ.isEmpty_of_unit.false (Sum.inr (1 : Circle))).elim
  | tree g₀ k₀ hg₀ ih =>
    intro M₁ φ hφ
    rcases hφ.exists_split with ⟨X', σ, ψ', hσ, hψ', hφeq⟩ | ⟨R', σ, ψ', hσ, hψ', hφeq⟩
    · obtain ⟨Y₁, g₁, k₁, ψ₁, hg₁, hψ₁, hg₀σ⟩ := ih σ hσ
      refine ⟨Y₁ ⊗ BraidRep.tensorPow circle (k₀ + 1),
        (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g₁ ⊗ₘ spider k₀), k₁,
        α_ Y₁ (BraidRep.tensorPow circle (k₀ + 1)) (BraidRep.tensorPow circle k₁) ≪≫
          whiskerLeftIso Y₁ (β_ (BraidRep.tensorPow circle (k₀ + 1))
            (BraidRep.tensorPow circle k₁)) ≪≫
          (α_ Y₁ (BraidRep.tensorPow circle k₁) (BraidRep.tensorPow circle (k₀ + 1))).symm ≪≫
          whiskerRightIso ψ₁ (BraidRep.tensorPow circle (k₀ + 1)) ≪≫ ψ',
        IsForest.tree g₁ k₀ hg₁, ?_, ?_⟩
      · exact (isGeometric_associator _ _ _).trans
          (((isGeometric_braiding _ _).whiskerLeft Y₁).trans
            ((isGeometric_associator _ _ _).symm.trans ((hψ₁.whiskerRight _).trans hψ')))
      · obtain ⟨d₁, hd₁, rfl⟩ := hψ₁
        obtain ⟨d', hd', rfl⟩ := hψ'
        rw [hφeq, Category.assoc, tensorHom_comp_whiskerRight_assoc, hg₀σ]
        exact leg_of_left g₁ (spider k₁) (spider k₀) d₁ hd₁ d' hd'
    · obtain ⟨π, σ', hπ, hσ', hσeq⟩ := hσ.exists_front
      refine ⟨_, g₀, k₀, whiskerLeftIso _ σ' ≪≫ ψ', hg₀, (hσ'.whiskerLeft _).trans hψ', ?_⟩
      rw [hφeq, hσeq]
      exact leg_of_right g₀ (spider k₀) π.hom (spider_comp_hom_of_isGeometric k₀ hπ) σ'.hom
        ψ'.hom
  | iso f φ' hφ' hf ih =>
    intro M₁ φ hφ
    obtain ⟨Y, g, k, ψ, hg, hψ, h⟩ := ih (φ' ≪≫ φ) (hφ'.trans hφ)
    exact ⟨Y, g, k, ψ, hg, hψ, by rw [Category.assoc]; exact h⟩

/-- A forest whose end has a marked last circle is a smaller forest together with one spider,
the first leg of that spider being carried to the marked circle and the other circles being
relabelled by an orientation-preserving diffeomorphism. -/
theorem IsForest.exists_leg {M₁ : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ M₁ ⊗ circle} (hf : IsForest f) :
    ∃ (Y : ClosedOrientedManifold 1) (g : 𝟙_ (ClosedOrientedManifold 1) ⟶ Y) (k : ℕ)
      (ψ : Y ⊗ BraidRep.tensorPow circle k ≅ M₁), IsForest g ∧ IsGeometric ψ ∧
        f = (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g ⊗ₘ spider k) ≫
          (Y ◁ (β_ circle (BraidRep.tensorPow circle k)).hom) ≫
            (α_ Y (BraidRep.tensorPow circle k) circle).inv ≫ (ψ.hom ▷ circle) := by
  obtain ⟨Y, g, k, ψ, hg, hψ, h⟩ := hf.exists_leg_comp (Iso.refl _) (isGeometric_refl _)
  exact ⟨Y, g, k, ψ, hg, hψ, by rw [← h, Iso.refl_hom, Category.comp_id]⟩

/-! ### Disc, reversed pair of pants and cap -/

section Push

variable {A B R X Y T c c' M₁ : ClosedOrientedManifold 1}

/-- A morphism applied to the last factor, after the first leg of the second piece has been moved
to the last place, can be applied to that leg first. -/
theorem tensorHom_comp_leg_comp_whiskerLeft (g : A ⟶ Y) (s : B ⟶ c ⊗ T) (ψ : Y ⊗ T ⟶ M₁)
    (u : c ⟶ c') :
    (g ⊗ₘ s) ≫ (Y ◁ (β_ c T).hom) ≫ (α_ Y T c).inv ≫ (ψ ▷ c) ≫ (M₁ ◁ u) =
      (g ⊗ₘ (s ≫ (u ▷ T))) ≫ (Y ◁ (β_ c' T).hom) ≫ (α_ Y T c').inv ≫ (ψ ▷ c') := by
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← BraidedCategory.braiding_naturality_left,
    MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc (g ⊗ₘ s), ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id]

/-- A morphism applied to the marked circle of a disjoint union whose second piece has the circle
as its first leg: if on that piece it gives `s'` followed by `a`, the composite is the disjoint
union with `s'` followed by a rearrangement of the end. -/
theorem comp_leg_comp_whiskerLeft (r : R ⟶ A ⊗ B) (g : A ⟶ Y) (s : B ⟶ c ⊗ T)
    (ψ : Y ⊗ T ⟶ M₁) (u : c ⟶ c') (s' : B ⟶ X) (a : X ⟶ c' ⊗ T) (h : s ≫ (u ▷ T) = s' ≫ a) :
    (r ≫ (g ⊗ₘ s) ≫ (Y ◁ (β_ c T).hom) ≫ (α_ Y T c).inv ≫ (ψ ▷ c)) ≫ (M₁ ◁ u) =
      (r ≫ (g ⊗ₘ s')) ≫ (Y ◁ a) ≫ (Y ◁ (β_ c' T).hom) ≫ (α_ Y T c').inv ≫ (ψ ▷ c') := by
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    tensorHom_comp_leg_comp_whiskerLeft, h, ← Category.comp_id g, ← tensorHom_comp_tensorHom,
    id_tensorHom, Category.comp_id, Category.assoc]

/-- A morphism out of the empty last factor of a disjoint union is the disjoint union with the
morphism, up to the unit isomorphisms. -/
theorem comp_whiskerLeft_eq_tensorHom (f : A ⟶ M₁ ⊗ 𝟙_ (ClosedOrientedManifold 1))
    (d : 𝟙_ (ClosedOrientedManifold 1) ⟶ c) :
    f ≫ M₁ ◁ d = ((ρ_ A).inv ≫ ((f ≫ (ρ_ M₁).hom) ⊗ₘ (d ≫ (ρ_ c).inv))) ≫ M₁ ◁ (ρ_ c).hom := by
  rw [tensorHom_def, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, ← rightUnitor_inv_naturality_assoc,
    Category.assoc, Iso.hom_inv_id_assoc]

end Push

/-- The spider followed by the reversed pair of pants on its first leg is the spider with one
more leg, up to the associativity isomorphism. -/
theorem spider_comp_copants (k : ℕ) :
    spider k ≫ (Hom.mk copants ▷ BraidRep.tensorPow circle k) =
      spider (k + 1) ≫ (α_ circle circle (BraidRep.tensorPow circle k)).inv :=
  (Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans (spider_succ k).symm)

/-- A forest followed by a disc on a new last circle is a forest: the disc is one more tree, a
spider with a single leg. -/
theorem IsForest.comp_whiskerLeft_disc {M₁ : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ M₁ ⊗ 𝟙_ (ClosedOrientedManifold 1)} (hf : IsForest f) :
    IsForest (f ≫ M₁ ◁ (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)) := by
  have h := IsForest.iso _ (whiskerLeftIso M₁ (ρ_ circle))
    ((isGeometric_rightUnitor circle).whiskerLeft M₁)
    (IsForest.tree _ 0 (IsForest.iso f (ρ_ M₁) (isGeometric_rightUnitor M₁) hf))
  exact (congrArg IsForest (comp_whiskerLeft_eq_tensorHom f (Hom.mk disc))).mpr h

/-- A forest followed by a reversed pair of pants on its last circle is a forest: the tree which
carries that circle gets one more leg. -/
theorem IsForest.comp_whiskerLeft_copants {M₁ : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ M₁ ⊗ circle} (hf : IsForest f) :
    IsForest (f ≫ M₁ ◁ (Hom.mk copants : circle ⟶ circle ⊗ circle)) := by
  obtain ⟨Y, g, k, ψ, hg, hψ, rfl⟩ := hf.exists_leg
  have hΦ : IsGeometric (whiskerLeftIso Y (α_ circle circle (BraidRep.tensorPow circle k)).symm ≪≫
      whiskerLeftIso Y (β_ (circle ⊗ circle) (BraidRep.tensorPow circle k)) ≪≫
      (α_ Y (BraidRep.tensorPow circle k) (circle ⊗ circle)).symm ≪≫
      whiskerRightIso ψ (circle ⊗ circle)) :=
    ((isGeometric_associator _ _ _).symm.whiskerLeft Y).trans
      (((isGeometric_braiding _ _).whiskerLeft Y).trans
        ((isGeometric_associator _ _ _).symm.trans (hψ.whiskerRight _)))
  have h := IsForest.iso _ _ hΦ (IsForest.tree g (k + 1) hg)
  exact (congrArg IsForest (comp_leg_comp_whiskerLeft _ g (spider k) ψ.hom (Hom.mk copants)
    (spider (k + 1)) _ (spider_comp_copants k))).mpr h

/-- A forest followed by a cap on its last circle is a forest, provided the result is planar: the
tree which carries that circle loses a leg, and it has another leg, since otherwise the capped
tree would be a closed sphere. -/
theorem IsForest.comp_whiskerLeft_cap {M₁ : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ M₁ ⊗ circle} (hf : IsForest f)
    (hp : Hom.IsPlanar (f ≫ M₁ ◁ (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)))) :
    IsForest (f ≫ M₁ ◁ (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1))) := by
  obtain ⟨Y, g, k, ψ, hg, hψ, rfl⟩ := hf.exists_leg
  cases k with
  | zero =>
    have e := comp_leg_comp_whiskerLeft (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv g (spider 0)
      ψ.hom (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) _ _ spider_zero_comp_cap
    exact absurd (Hom.IsPlanar.of_comp ((congrArg Hom.IsPlanar e).mp hp))
      (Hom.not_isPlanar_tensor_sphere g)
  | succ k =>
    have hΦ : IsGeometric
        (whiskerLeftIso Y (λ_ (BraidRep.tensorPow circle (k + 1))).symm ≪≫
          whiskerLeftIso Y
            (β_ (𝟙_ (ClosedOrientedManifold 1)) (BraidRep.tensorPow circle (k + 1))) ≪≫
          (α_ Y (BraidRep.tensorPow circle (k + 1)) (𝟙_ (ClosedOrientedManifold 1))).symm ≪≫
          whiskerRightIso ψ (𝟙_ (ClosedOrientedManifold 1))) :=
      ((isGeometric_leftUnitor _).symm.whiskerLeft Y).trans
        (((isGeometric_braiding _ _).whiskerLeft Y).trans
          ((isGeometric_associator _ _ _).symm.trans (hψ.whiskerRight _)))
    have h := IsForest.iso _ _ hΦ (IsForest.tree g k hg)
    exact (congrArg IsForest (comp_leg_comp_whiskerLeft _ g (spider (k + 1)) ψ.hom
      (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) (spider k) _
      (spider_succ_comp_cap k))).mpr h

/-! ### Pair of pants -/

section Pants

variable {X Y Z A B C R S T : ClosedOrientedManifold 1}

/-! #### Sliding morphisms through the structure isomorphisms -/

/-- Conjugating a right whiskering by braidings turns it into a left whiskering. -/
theorem whiskerLeft_whiskerRight_eq_conj (X T : ClosedOrientedManifold 1) (u : A ⟶ B) :
    X ◁ (u ▷ T) = (X ◁ (β_ A T).hom) ≫ (α_ X T A).inv ≫ ((X ⊗ T) ◁ u) ≫ (α_ X T B).hom ≫
      (X ◁ (β_ T B).hom) := by
  rw [tensor_whiskerLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← BraidedCategory.braiding_naturality_left_assoc,
    SymmetricCategory.symmetry, Category.comp_id]

/-- Moving a disjoint summand to the last place, after a morphism has been attached to an
object `Y`, is natural in `Y`. -/
@[reassoc]
theorem leg_naturality (u : Y ⟶ Z) (v : 𝟙_ (ClosedOrientedManifold 1) ⟶ B ⊗ T) :
    (ρ_ Y).inv ≫ (Y ◁ v) ≫ (Y ◁ (β_ B T).hom) ≫ (α_ Y T B).inv ≫ ((u ▷ T) ▷ B) =
      u ≫ (ρ_ Z).inv ≫ (Z ◁ v) ≫ (Z ◁ (β_ B T).hom) ≫ (α_ Z T B).inv := by
  rw [← associator_inv_naturality_left, whisker_exchange_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- A morphism applied to the first of three summands slides past a morphism that merges the
last two. -/
theorem whiskerRight_whiskerRight_comp_whiskerLeft (w : X ⟶ Z) (p : A ⊗ B ⟶ C) :
    ((w ▷ A) ▷ B) ≫ (α_ Z A B).hom ≫ (Z ◁ p) = (α_ X A B).hom ≫ (X ◁ p) ≫ (w ▷ C) := by
  rw [associator_naturality_left_assoc, ← whisker_exchange]

/-- A morphism applied to the middle of three summands, followed by the exchange of the last
two, is the exchange followed by the morphism on the last summand. -/
@[reassoc]
theorem whiskerLeft_whiskerRight_comp_braiding (X R : ClosedOrientedManifold 1) (p : A ⟶ C) :
    (X ◁ (p ▷ R)) ≫ (X ◁ (β_ C R).hom) ≫ (α_ X R C).inv =
      (X ◁ (β_ A R).hom) ≫ (α_ X R A).inv ≫ ((X ⊗ R) ◁ p) := by
  rw [← whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_left, whiskerLeft_comp_assoc,
    associator_inv_naturality_right]

/-- A morphism applied to the middle summand after the exchange of the last two summands is
the morphism applied to the last summand before the exchange. -/
@[reassoc]
theorem whiskerLeft_braiding_comp_whiskerLeft_whiskerRight (Y A : ClosedOrientedManifold 1)
    (π : S ⟶ T) :
    (Y ◁ (β_ A S).hom) ≫ (α_ Y S A).inv ≫ ((Y ◁ π) ▷ A) =
      (Y ◁ (A ◁ π)) ≫ (Y ◁ (β_ A T).hom) ≫ (α_ Y T A).inv := by
  rw [← associator_inv_naturality_middle, ← whiskerLeft_comp_assoc,
    ← BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc]

/-! #### Two identities between relabellings -/

/-- Two ways of bringing the summands `A` and `B` of `X ⊔ (A ⊔ (B ⊔ T))` to the last two
places, keeping their order, agree. -/
theorem relabel_last_two (X A B T : ClosedOrientedManifold 1) :
    (α_ X A (B ⊗ T)).inv ≫ ((X ⊗ A) ◁ (β_ B T).hom) ≫ (α_ (X ⊗ A) T B).inv ≫
      ((α_ X A T).hom ▷ B) ≫ ((X ◁ (β_ A T).hom) ▷ B) ≫ ((α_ X T A).inv ▷ B) ≫
        (α_ (X ⊗ T) A B).hom =
      ((X ◁ (α_ A B T).inv) ≫ (X ◁ (β_ (A ⊗ B) T).hom) ≫ (α_ X T (A ⊗ B)).inv :
        X ⊗ (A ⊗ (B ⊗ T)) ⟶ (X ⊗ T) ⊗ (A ⊗ B)) := by
  simp only [associator_eq, braiding_eq, isoOfDiffeo_hom, isoOfDiffeo_inv, whiskerLeft_ofDiffeo,
    whiskerRight_ofDiffeo, ofDiffeo_comp_ofDiffeo']
  refine Hom.ofDiffeo_congr _ _ ?_
  rintro (x | a | b | t) <;> rfl

/-- Bringing the summands `A` and `B` of `Y ⊔ (A ⊔ (B ⊔ T))` to the last two places one after
the other, while relabelling `T`, exchanges them: followed by their exchange, it is the
relabelling that keeps their order. -/
theorem relabel_last_two_swap (Y A B : ClosedOrientedManifold 1) {σ : T ≅ R}
    (hσ : IsGeometric σ) :
    (Y ◁ (β_ A (B ⊗ T)).hom) ≫ (α_ Y (B ⊗ T) A).inv ≫ ((Y ◁ (B ◁ σ.hom)) ▷ A) ≫
      ((Y ◁ (β_ B R).hom) ▷ A) ≫ ((α_ Y R B).inv ▷ A) ≫ (α_ (Y ⊗ R) B A).hom ≫
        ((Y ⊗ R) ◁ (β_ B A).hom) =
      ((Y ◁ (α_ A B T).inv) ≫ (Y ◁ ((A ⊗ B) ◁ σ.hom)) ≫ (Y ◁ (β_ (A ⊗ B) R).hom) ≫
        (α_ Y R (A ⊗ B)).inv : Y ⊗ (A ⊗ (B ⊗ T)) ⟶ (Y ⊗ R) ⊗ (A ⊗ B)) := by
  obtain ⟨e, he, rfl⟩ := hσ
  simp only [associator_eq, braiding_eq, isoOfDiffeo_hom, isoOfDiffeo_inv, whiskerLeft_ofDiffeo,
    whiskerRight_ofDiffeo, ofDiffeo_comp_ofDiffeo']
  refine Hom.ofDiffeo_congr _ _ ?_
  rintro (y | a | b | t) <;> rfl

/-! #### Splitting a circle of a forest -/

/-- A forest stays a forest when one of its circles, followed by further circles, is split
by the reversed pair of pants. -/
theorem IsForest.comp_whiskerLeft_whiskerRight_copants
    {h : 𝟙_ (ClosedOrientedManifold 1) ⟶ X ⊗ (circle ⊗ T)} (hh : IsForest h) :
    IsForest (h ≫ X ◁ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ T)) := by
  rw [whiskerLeft_whiskerRight_eq_conj]
  have h₁ : IsForest (h ≫ (whiskerLeftIso X (β_ circle T) ≪≫ (α_ X T circle).symm).hom) :=
    IsForest.iso h _ (((isGeometric_braiding circle T).whiskerLeft X).trans
      (isGeometric_associator X T circle).symm) hh
  have h₂ := IsForest.iso _ (α_ X T (circle ⊗ circle) ≪≫ whiskerLeftIso X (β_ T (circle ⊗ circle)))
    ((isGeometric_associator _ _ _).trans ((isGeometric_braiding _ _).whiskerLeft X))
    h₁.comp_whiskerLeft_copants
  simpa only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc] using h₂

/-- A forest stays a forest when its last circle is replaced by `k + 1` circles through the
iterated reversed pair of pants. -/
theorem IsForest.comp_whiskerLeft_coprodIter
    {h : 𝟙_ (ClosedOrientedManifold 1) ⟶ X ⊗ circle} (hh : IsForest h) (k : ℕ) :
    IsForest (h ≫ X ◁ coprodIter k) := by
  induction k with
  | zero =>
    exact IsForest.iso h (whiskerLeftIso X (ρ_ circle).symm)
      ((isGeometric_rightUnitor circle).symm.whiskerLeft X) hh
  | succ k ih =>
    have e : h ≫ X ◁ coprodIter (k + 1) =
        ((h ≫ X ◁ coprodIter k) ≫ X ◁ (Hom.mk copants ▷ BraidRep.tensorPow circle k)) ≫
          X ◁ (α_ circle circle (BraidRep.tensorPow circle k)).hom :=
      (congrArg (CategoryStruct.comp h) ((whiskerLeft_comp X (coprodIter k) _).trans
        (congrArg (CategoryStruct.comp (X ◁ coprodIter k)) (whiskerLeft_comp X _ _)))).trans
          ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
    rw [e]
    exact IsForest.iso _ (whiskerLeftIso X (α_ circle circle (BraidRep.tensorPow circle k)))
      ((isGeometric_associator _ _ _).whiskerLeft X) ih.comp_whiskerLeft_whiskerRight_copants

/-! #### The pair of pants on the last leg of a tree and another circle -/

/-- The pair of pants `p` merges a circle `A` of the rest `g` of a forest with the first leg
`B` of a tree `s`.  The result is the rest of the forest, with the circle `A` replaced by the
legs `q` of the merged tree, up to relabelling. -/
theorem leg_comp_pants_of_left {Y Y' M₁ : ClosedOrientedManifold 1}
    (g : 𝟙_ (ClosedOrientedManifold 1) ⟶ Y) (s : 𝟙_ (ClosedOrientedManifold 1) ⟶ B ⊗ T)
    (p : A ⊗ B ⟶ C) (σ : Y ⟶ Y' ⊗ A) (ψ' : Y' ⊗ T ⟶ M₁)
    (f : 𝟙_ (ClosedOrientedManifold 1) ⟶ (M₁ ⊗ A) ⊗ B) (ψ : Y ⊗ T ⟶ M₁ ⊗ A)
    (hf : f = (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g ⊗ₘ s) ≫ (Y ◁ (β_ B T).hom) ≫
      (α_ Y T B).inv ≫ (ψ ▷ B))
    (hψ : ψ = (σ ▷ T) ≫ (α_ Y' A T).hom ≫ (Y' ◁ (β_ A T).hom) ≫ (α_ Y' T A).inv ≫ (ψ' ▷ A))
    (q : A ⟶ C ⊗ T) (hq : (ρ_ A).inv ≫ (A ◁ s) ≫ (α_ A B T).inv ≫ (p ▷ T) = q) :
    f ≫ (α_ M₁ A B).hom ≫ (M₁ ◁ p) =
      ((g ≫ σ) ≫ (Y' ◁ q)) ≫ (Y' ◁ (β_ C T).hom) ≫ (α_ Y' T C).inv ≫ (ψ' ▷ C) := by
  subst hf hψ hq
  have e₁ : (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g ⊗ₘ s) = g ≫ (ρ_ Y).inv ≫ (Y ◁ s) := by
    rw [tensorHom_def, ← rightUnitor_inv_naturality_assoc]
  have e₂ : (ρ_ (Y' ⊗ A)).inv ≫ ((Y' ⊗ A) ◁ s) =
      (Y' ◁ (ρ_ A).inv) ≫ (Y' ◁ (A ◁ s)) ≫ (α_ Y' A (B ⊗ T)).inv := by
    rw [tensor_whiskerLeft, rightUnitor_tensor_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% e₁, leg_naturality_assoc, whiskerRight_whiskerRight_comp_whiskerLeft,
    reassoc_of% e₂, whiskerLeft_whiskerRight_comp_braiding_assoc,
    reassoc_of% (relabel_last_two Y' A B T)]

/-- The pair of pants `p` merges the first leg of a tree `s₂` with another leg of the same
tree, the second one after a relabelling `π` of the legs that the tree absorbs.  The result is
the forest in which the tree is replaced by the tree `s₁` with one leg less, followed by a
handle `u` on its first leg, up to relabelling. -/
theorem leg_comp_pants_of_right {Y M₁ : ClosedOrientedManifold 1}
    (g : 𝟙_ (ClosedOrientedManifold 1) ⟶ Y) (s₂ : 𝟙_ (ClosedOrientedManifold 1) ⟶ A ⊗ (A ⊗ T))
    (s₁ : 𝟙_ (ClosedOrientedManifold 1) ⟶ A ⊗ T) (p : A ⊗ A ⟶ A) (u : A ⟶ A)
    (hp : (β_ A A).hom ≫ p = p) (hs : s₂ ≫ (α_ A A T).inv ≫ (p ▷ T) = s₁ ≫ (u ▷ T))
    {σ : T ≅ R} (hσ : IsGeometric σ) (ψ' : Y ⊗ R ⟶ M₁)
    (f : 𝟙_ (ClosedOrientedManifold 1) ⟶ (M₁ ⊗ A) ⊗ A) (ψ : Y ⊗ (A ⊗ T) ⟶ M₁ ⊗ A)
    (hf : f = (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g ⊗ₘ s₂) ≫
      (Y ◁ (β_ A (A ⊗ T)).hom) ≫ (α_ Y (A ⊗ T) A).inv ≫ (ψ ▷ A))
    (π : A ⊗ T ⟶ A ⊗ T) (hπ : s₂ ≫ (A ◁ π) = s₂) (σ₀ : A ⊗ T ⟶ R ⊗ A)
    (hψ : ψ = (Y ◁ σ₀) ≫ (α_ Y R A).inv ≫ (ψ' ▷ A))
    (hσ₀ : σ₀ = π ≫ (A ◁ σ.hom) ≫ (β_ A R).hom) :
    f ≫ (α_ M₁ A A).hom ≫ (M₁ ◁ p) =
      (((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g ⊗ₘ s₁)) ≫ (Y ◁ (u ▷ T))) ≫
        (Y ◁ (A ◁ σ.hom)) ≫ (Y ◁ (β_ A R).hom) ≫ (α_ Y R A).inv ≫ (ψ' ▷ A) := by
  subst hf hψ hσ₀
  have e₁ : (g ⊗ₘ s₁) ≫ (Y ◁ (u ▷ T)) = (g ⊗ₘ s₂) ≫ (Y ◁ (α_ A A T).inv) ≫ (Y ◁ (p ▷ T)) := by
    rw [tensorHom_comp_whiskerLeft, ← hs, ← whiskerLeft_comp, tensorHom_comp_whiskerLeft]
  have e₂ : (g ⊗ₘ s₂) ≫ (Y ◁ (A ◁ π)) = g ⊗ₘ s₂ := by
    rw [tensorHom_comp_whiskerLeft, hπ]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [whiskerLeft_braiding_comp_whiskerLeft_whiskerRight_assoc, reassoc_of% e₂,
    whiskerRight_whiskerRight_comp_whiskerLeft, reassoc_of% e₁,
    ← whiskerLeft_comp_assoc Y (p ▷ T) (A ◁ σ.hom), ← whisker_exchange, whiskerLeft_comp_assoc,
    whiskerLeft_whiskerRight_comp_braiding_assoc]
  conv_lhs => rw [← hp]
  rw [whiskerLeft_comp_assoc, reassoc_of% (relabel_last_two_swap Y A A hσ)]

end Pants

/-- A forest stays a forest when two circles of its end are merged by the pair of pants,
provided the result is planar: the two circles then lie on different trees, and the pants
join these into one tree. -/
theorem IsForest.comp_whiskerLeft_pants {M₁ : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ M₁ ⊗ (circle ⊗ circle)} (hf : IsForest f)
    (hp : Hom.IsPlanar (f ≫ M₁ ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle))) :
    IsForest (f ≫ M₁ ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle)) := by
  obtain ⟨Y, g, k, ψ, hg, hψ, hfg⟩ := (IsForest.iso f (α_ M₁ circle circle).symm
    (isGeometric_associator M₁ circle circle).symm hf).exists_leg
  have hfp : f ≫ M₁ ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle) =
      (f ≫ (α_ M₁ circle circle).inv) ≫ (α_ M₁ circle circle).hom ≫
        M₁ ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rcases hψ.exists_split with ⟨Y', σ, ψ', hσ, hψ', hψe⟩ | ⟨R', σ, ψ', hσ, hψ', hψe⟩
  · -- the first circle of the pants lies on the rest of the forest
    rw [hfp.trans (leg_comp_pants_of_left g (spider k)
      (Hom.mk pants : circle ⊗ circle ⟶ circle) σ.hom ψ'.hom _ ψ.hom hfg hψe (coprodIter k)
      (whiskerLeft_spider_comp_pants k))]
    exact IsForest.iso _ (whiskerLeftIso Y' (β_ circle (BraidRep.tensorPow circle k)) ≪≫
      (α_ Y' (BraidRep.tensorPow circle k) circle).symm ≪≫ whiskerRightIso ψ' circle)
      (((isGeometric_braiding _ _).whiskerLeft Y').trans
        ((isGeometric_associator _ _ _).symm.trans (hψ'.whiskerRight circle)))
      ((IsForest.iso g σ hσ hg).comp_whiskerLeft_coprodIter k)
  · -- the first circle of the pants is another leg of the same tree: a handle appears
    exfalso
    cases k with
    | zero =>
      exact hσ.isEmpty_of_unit.elim (Sum.inr (1 : Circle))
    | succ k =>
      obtain ⟨π, σ', hπ, hσ', hσe⟩ := hσ.exists_front
      rw [hfp.trans (leg_comp_pants_of_right g (spider (k + 1)) (spider k)
        (Hom.mk pants : circle ⊗ circle ⟶ circle) _ braiding_hom_comp_mk_pants
        (spider_succ_comp_pants k) hσ' ψ'.hom _ ψ.hom hfg π.hom
        (spider_comp_hom_of_isGeometric (k + 1) (hπ.whiskerLeft circle)) σ.hom hψe hσe)] at hp
      exact Hom.not_isPlanar_comp_handle Y (BraidRep.tensorPow circle k) _ hp.of_comp

/-! ### Forests with one outgoing circle -/

/-- The disjoint union of the classes attached to two diffeomorphisms is the class attached to
the disjoint union of the diffeomorphisms. -/
theorem tensorHom_ofDiffeo {M N M' N' : ClosedOrientedManifold 1}
    (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (g : M'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N'.carrier) (hg : M'.orientation.Preserves N'.orientation g) :
    ((Hom.ofDiffeo f hf : M ⟶ N) ⊗ₘ (Hom.ofDiffeo g hg : M' ⟶ N') : M ⊗ M' ⟶ N ⊗ N') =
      Hom.ofDiffeo (sumCongr f g) (preserves_sumCongr hf hg) :=
  Hom.ofDiffeo_tensor_ofDiffeo f hf g hg

/-- A forest whose outgoing end is empty is the class attached to a diffeomorphism between empty
manifolds. -/
theorem IsForest.exists_isGeometric_of_isEmpty {X : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ X} (hf : IsForest f) (hX : IsEmpty X.carrier) :
    ∃ ψ : 𝟙_ (ClosedOrientedManifold 1) ≅ X, IsGeometric ψ ∧ f = ψ.hom := by
  induction hf with
  | unit => exact ⟨Iso.refl _, isGeometric_refl _, rfl⟩
  | tree g k hg ih => exact (hX.false (Sum.inr (Sum.inl (1 : Circle)))).elim
  | iso f φ hφ hf ih =>
    obtain ⟨d, hd, rfl⟩ := hφ
    obtain ⟨ψ, hψ, rfl⟩ := ih d.toEquiv.isEmpty
    exact ⟨ψ ≪≫ isoOfDiffeo d hd, hψ.trans (isGeometric_isoOfDiffeo d hd), rfl⟩

/-- In a monoidal category, a tensor product of two morphisms out of the unit, the second of
which is a composite, begins with the first factor of the composite. -/
theorem rightUnitor_inv_comp_tensorHom_comp {C : Type*} [Category C] [MonoidalCategory C]
    {X Y Z : C} (a : 𝟙_ C ⟶ Y) (b : 𝟙_ C ⟶ X) (c : X ⟶ Z) :
    (ρ_ (𝟙_ C)).inv ≫ (a ⊗ₘ (b ≫ c)) = b ≫ (λ_ X).inv ≫ (a ⊗ₘ c) := by
  calc (ρ_ (𝟙_ C)).inv ≫ (a ⊗ₘ (b ≫ c))
      = (λ_ (𝟙_ C)).inv ≫ ((𝟙 (𝟙_ C) ≫ a) ⊗ₘ (b ≫ c)) := by
        rw [unitors_inv_equal, Category.id_comp]
    _ = ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ b)) ≫ (a ⊗ₘ c) := by
        rw [← tensorHom_comp_tensorHom, id_tensorHom, Category.assoc]
    _ = b ≫ (λ_ X).inv ≫ (a ⊗ₘ c) := by
        rw [← leftUnitor_inv_naturality, Category.assoc]

/-- A morphism from the empty manifold to the circle, placed beside the class of a
diffeomorphism between empty manifolds and relabelled back to the circle, is unchanged: the
relabelling is an orientation-preserving diffeomorphism of the circle. -/
theorem rightUnitor_inv_comp_tensorHom_comp_ofDiffeo {Y T : ClosedOrientedManifold 1}
    (e : (𝟙_ (ClosedOrientedManifold 1)).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
    (he : (𝟙_ (ClosedOrientedManifold 1)).orientation.Preserves Y.orientation e)
    (r : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ T.carrier)
    (hr : circle.orientation.Preserves T.orientation r)
    (d : (Y ⊗ T).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hd : (Y ⊗ T).orientation.Preserves circle.orientation d)
    (b : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) :
    ((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫
      ((Hom.ofDiffeo e he : 𝟙_ (ClosedOrientedManifold 1) ⟶ Y) ⊗ₘ
        (b ≫ (Hom.ofDiffeo r hr : circle ⟶ T)))) ≫ (Hom.ofDiffeo d hd : Y ⊗ T ⟶ circle) = b := by
  have key : (λ_ circle).inv ≫ ((Hom.ofDiffeo e he : 𝟙_ (ClosedOrientedManifold 1) ⟶ Y) ⊗ₘ
      (Hom.ofDiffeo r hr : circle ⟶ T)) ≫ (Hom.ofDiffeo d hd : Y ⊗ T ⟶ circle) = 𝟙 circle := by
    rw [leftUnitor_eq, isoOfDiffeo_inv, tensorHom_ofDiffeo, ofDiffeo_comp_ofDiffeo',
      ofDiffeo_comp_ofDiffeo']
    exact Hom.ofDiffeo_circle _ _
  rw [rightUnitor_inv_comp_tensorHom_comp, Category.assoc, Category.assoc, key, Category.comp_id]

/-- A forest whose outgoing end is identified with the circle by an orientation-preserving
diffeomorphism is, after this relabelling, the class of the disc. -/
theorem IsForest.comp_ofDiffeo_eq_mk_disc {X : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ X} (hf : IsForest f)
    (d : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hd : X.orientation.Preserves circle.orientation d) :
    f ≫ (Hom.ofDiffeo d hd : X ⟶ circle) = Hom.mk disc := by
  induction hf with
  | unit => exact isEmptyElim (d.symm (1 : Circle))
  | iso f φ hφ hf ih =>
    obtain ⟨e, he, rfl⟩ := hφ
    rw [Category.assoc, isoOfDiffeo_hom, ofDiffeo_comp_ofDiffeo']
    exact ih _ _
  | @tree Y g k hg ih =>
    have hc : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
    have hconn : ConnectedSpace (Y.carrier ⊕ (circle.carrier ⊕
        (BraidRep.tensorPow circle k).carrier)) :=
      d.symm.surjective.connectedSpace d.symm.continuous
    have hmiss : ∀ s : Set (Y.carrier ⊕ (circle.carrier ⊕
        (BraidRep.tensorPow circle k).carrier)), IsClopen s →
        Sum.inr (Sum.inl (1 : Circle)) ∉ s → s = ∅ := by
      intro s hs h1
      rcases isClopen_iff.1 hs with h | h
      · exact h
      · exact absurd (h ▸ Set.mem_univ _) h1
    have hY : IsEmpty Y.carrier := by
      refine Set.range_eq_empty_iff.1 (hmiss _ ⟨isClosed_range_inl, isOpen_range_inl⟩ ?_)
      rintro ⟨y, hy⟩
      cases hy
    have hT : IsEmpty (BraidRep.tensorPow circle k).carrier := by
      refine Set.range_eq_empty_iff.1 (hmiss (Set.range (Sum.inr ∘ Sum.inr))
        ⟨(Topology.IsClosedEmbedding.inr.comp Topology.IsClosedEmbedding.inr).isClosed_range,
          (Topology.IsOpenEmbedding.inr.comp Topology.IsOpenEmbedding.inr).isOpen_range⟩ ?_)
      rintro ⟨y, hy⟩
      cases hy
    obtain ⟨ψ, hψ, rfl⟩ := hg.exists_isGeometric_of_isEmpty hY
    obtain ⟨e, he, rfl⟩ := hψ
    cases k with
    | succ k => exact (hT.false (Sum.inl (1 : Circle))).elim
    | zero =>
      exact rightUnitor_inv_comp_tensorHom_comp_ofDiffeo e he (sumEmpty circle).symm
        (preserves_symm _ (preserves_sumEmpty circle)) d hd (Hom.mk disc)

/-- A forest whose outgoing end is the circle is the class of the disc. -/
theorem IsForest.eq_mk_disc {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle} (hf : IsForest f) :
    f = Hom.mk disc := by
  have h := hf.comp_ofDiffeo_eq_mk_disc (Diffeomorph.refl (𝓡 1) circle.carrier ∞)
    (preserves_refl circle)
  rw [← h]
  exact (Category.comp_id f).symm

end BordismB
