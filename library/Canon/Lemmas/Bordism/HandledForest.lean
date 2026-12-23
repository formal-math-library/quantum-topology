/-
Handled forests: the normal form of the classes of bordisms with empty incoming end.
-/
import Canon.Lemmas.Bordism.Handle
import Canon.Lemmas.Bordism.PlanarDisc

/-!
# Handled forests in the bordism category

A *handled forest* (`BordismB.IsHandledForest`) is a class `∅ ⟶ X` of oriented surfaces built
from the empty class by disjoint unions with handled spiders (connected surfaces of some genus
with several outgoing circles), by disjoint unions with closed surfaces, and by relabelling the
outgoing end along orientation-preserving diffeomorphisms.  Handled forests are the normal form
of all classes with empty incoming end: this file shows that they are stable under the four
elementary pieces of a Morse decomposition attached to the last circles of the outgoing end, and
hence that the class of every two-dimensional bordism with empty incoming end is a handled
forest.

Compared with the forests of `Canon/Lemmas/Bordism/Forest.lean`, which are the normal form of
the planar classes, two cases are new: a pair of pants on two legs of the same tree adds a
handle to the tree, and a reversed disc on the only leg of a tree closes it.

## Main results

* `BordismB.IsHandledForest.exists_leg`: a marked circle of the outgoing end of a handled
  forest is the first leg of one of its handled spiders.
* `BordismB.IsHandledForest.comp_whiskerLeft_disc`,
  `BordismB.IsHandledForest.comp_whiskerLeft_copants`,
  `BordismB.IsHandledForest.comp_whiskerLeft_cap`,
  `BordismB.IsHandledForest.comp_whiskerLeft_pants`: a handled forest followed by a disc, a
  reversed pair of pants, a reversed disc or a pair of pants is a handled forest.
* `BordismB.isHandledForest_mk`: the class of every two-dimensional bordism with empty incoming
  end is a handled forest.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {M N L : ClosedOrientedManifold 1}

/-- The handled forests: the classes `∅ → X` built from the empty class by disjoint unions with
handled spiders and with closed surfaces, and by relabelling the outgoing end along
orientation-preserving diffeomorphisms. -/
inductive IsHandledForest :
    ∀ {X : ClosedOrientedManifold 1}, (𝟙_ (ClosedOrientedManifold 1) ⟶ X) → Prop
  | unit : IsHandledForest (𝟙 (𝟙_ (ClosedOrientedManifold 1)))
  | tree {Y : ClosedOrientedManifold 1} (g : 𝟙_ (ClosedOrientedManifold 1) ⟶ Y) (h k : ℕ) :
      IsHandledForest g →
        IsHandledForest ((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g ⊗ₘ hspider h k))
  | closed {Y : ClosedOrientedManifold 1} (g : 𝟙_ (ClosedOrientedManifold 1) ⟶ Y) (h : ℕ) :
      IsHandledForest g → IsHandledForest (closedSurface h ≫ g)
  | iso {X X' : ClosedOrientedManifold 1} (f : 𝟙_ (ClosedOrientedManifold 1) ⟶ X) (φ : X ≅ X') :
      IsGeometric φ → IsHandledForest f → IsHandledForest (f ≫ φ.hom)

/-! ### The marked circle of a handled forest -/

section Unit

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- An endomorphism of the unit object in front of the first of two morphisms out of the unit
object, tensored, can be put in front of the tensor product. -/
@[reassoc]
theorem rightUnitor_inv_comp_comp_tensorHom {Y T : C} (z : 𝟙_ C ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ Y)
    (s : 𝟙_ C ⟶ T) :
    (ρ_ (𝟙_ C)).inv ≫ ((z ≫ g) ⊗ₘ s) = z ≫ (ρ_ (𝟙_ C)).inv ≫ (g ⊗ₘ s) := by
  have e : (z ≫ g) ⊗ₘ s = (z ▷ 𝟙_ C) ≫ (g ⊗ₘ s) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [e, ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc]

/-- The tensor product of a morphism out of the unit object with an endomorphism of the unit
object is the endomorphism followed by the morphism, up to the right unitor. -/
theorem rightUnitor_inv_comp_tensorHom_endo {Y : C} (g : 𝟙_ C ⟶ Y) (z : 𝟙_ C ⟶ 𝟙_ C) :
    (ρ_ (𝟙_ C)).inv ≫ (g ⊗ₘ z) = z ≫ g ≫ (ρ_ Y).inv := by
  have e : g ⊗ₘ z = (𝟙_ C ◁ z) ≫ (g ▷ 𝟙_ C) := by
    rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
  rw [e, ← unitors_inv_equal, ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc,
    unitors_inv_equal, ← rightUnitor_inv_naturality]

/-- A morphism applied to the second of two morphisms out of the unit object, tensored, is the
tensor product with the composite. -/
theorem rightUnitor_inv_comp_tensorHom_comp_whiskerLeft {Y T T' : C} (g : 𝟙_ C ⟶ Y)
    (s : 𝟙_ C ⟶ T) (u : T ⟶ T') (s' : 𝟙_ C ⟶ T') (hs : s ≫ u = s') :
    ((ρ_ (𝟙_ C)).inv ≫ (g ⊗ₘ s)) ≫ (Y ◁ u) = (ρ_ (𝟙_ C)).inv ≫ (g ⊗ₘ s') := by
  rw [Category.assoc, tensorHom_comp_whiskerLeft, hs]

end Unit

/-- A handled forest followed by a relabelling of its end as a one-manifold with a marked
circle is a handled forest and a handled spider whose first leg is carried to the marked
circle. -/
theorem IsHandledForest.exists_leg_comp {X : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ X} (hf : IsHandledForest f) :
    ∀ {M₁ : ClosedOrientedManifold 1} (φ : X ≅ M₁ ⊗ circle), IsGeometric φ →
      ∃ (Y : ClosedOrientedManifold 1) (g : 𝟙_ (ClosedOrientedManifold 1) ⟶ Y) (h k : ℕ)
        (ψ : Y ⊗ BraidRep.tensorPow circle k ≅ M₁), IsHandledForest g ∧ IsGeometric ψ ∧
          f ≫ φ.hom = (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g ⊗ₘ hspider h k) ≫
            (Y ◁ (β_ circle (BraidRep.tensorPow circle k)).hom) ≫
              (α_ Y (BraidRep.tensorPow circle k) circle).inv ≫ (ψ.hom ▷ circle) := by
  induction hf with
  | unit =>
    intro M₁ φ hφ
    exact (hφ.isEmpty_of_unit.false (Sum.inr (1 : Circle))).elim
  | tree g₀ h₀ k₀ hg₀ ih =>
    intro M₁ φ hφ
    rcases hφ.exists_split with ⟨X', σ, ψ', hσ, hψ', hφeq⟩ | ⟨R', σ, ψ', hσ, hψ', hφeq⟩
    · obtain ⟨Y₁, g₁, h₁, k₁, ψ₁, hg₁, hψ₁, hg₀σ⟩ := ih σ hσ
      refine ⟨Y₁ ⊗ BraidRep.tensorPow circle (k₀ + 1),
        (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g₁ ⊗ₘ hspider h₀ k₀), h₁, k₁,
        α_ Y₁ (BraidRep.tensorPow circle (k₀ + 1)) (BraidRep.tensorPow circle k₁) ≪≫
          whiskerLeftIso Y₁ (β_ (BraidRep.tensorPow circle (k₀ + 1))
            (BraidRep.tensorPow circle k₁)) ≪≫
          (α_ Y₁ (BraidRep.tensorPow circle k₁) (BraidRep.tensorPow circle (k₀ + 1))).symm ≪≫
          whiskerRightIso ψ₁ (BraidRep.tensorPow circle (k₀ + 1)) ≪≫ ψ',
        IsHandledForest.tree g₁ h₀ k₀ hg₁, ?_, ?_⟩
      · exact (isGeometric_associator _ _ _).trans
          (((isGeometric_braiding _ _).whiskerLeft Y₁).trans
            ((isGeometric_associator _ _ _).symm.trans ((hψ₁.whiskerRight _).trans hψ')))
      · obtain ⟨d₁, hd₁, rfl⟩ := hψ₁
        obtain ⟨d', hd', rfl⟩ := hψ'
        rw [hφeq, Category.assoc, tensorHom_comp_whiskerRight_assoc, hg₀σ]
        exact leg_of_left g₁ (hspider h₁ k₁) (hspider h₀ k₀) d₁ hd₁ d' hd'
    · obtain ⟨π, σ', hπ, hσ', hσeq⟩ := hσ.exists_front
      refine ⟨_, g₀, h₀, k₀, whiskerLeftIso _ σ' ≪≫ ψ', hg₀, (hσ'.whiskerLeft _).trans hψ', ?_⟩
      rw [hφeq, hσeq]
      exact leg_of_right g₀ (hspider h₀ k₀) π.hom (hspider_comp_hom_of_isGeometric h₀ k₀ hπ)
        σ'.hom ψ'.hom
  | closed g h₀ hg ih =>
    intro M₁ φ hφ
    obtain ⟨Y, g', h, k, ψ, hg', hψ, e⟩ := ih φ hφ
    refine ⟨Y, closedSurface h₀ ≫ g', h, k, ψ, IsHandledForest.closed g' h₀ hg', hψ, ?_⟩
    rw [Category.assoc, e]
    exact (rightUnitor_inv_comp_comp_tensorHom_assoc (closedSurface h₀) g' (hspider h k) _).symm
  | iso f φ' hφ' hf ih =>
    intro M₁ φ hφ
    obtain ⟨Y, g, h, k, ψ, hg, hψ, e⟩ := ih (φ' ≪≫ φ) (hφ'.trans hφ)
    exact ⟨Y, g, h, k, ψ, hg, hψ, by rw [Category.assoc]; exact e⟩

/-- A handled forest whose end has a marked last circle is a smaller handled forest together
with one handled spider, the first leg of that spider being carried to the marked circle and the
other circles being relabelled by an orientation-preserving diffeomorphism. -/
theorem IsHandledForest.exists_leg {M₁ : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ M₁ ⊗ circle} (hf : IsHandledForest f) :
    ∃ (Y : ClosedOrientedManifold 1) (g : 𝟙_ (ClosedOrientedManifold 1) ⟶ Y) (h k : ℕ)
      (ψ : Y ⊗ BraidRep.tensorPow circle k ≅ M₁), IsHandledForest g ∧ IsGeometric ψ ∧
        f = (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g ⊗ₘ hspider h k) ≫
          (Y ◁ (β_ circle (BraidRep.tensorPow circle k)).hom) ≫
            (α_ Y (BraidRep.tensorPow circle k) circle).inv ≫ (ψ.hom ▷ circle) := by
  obtain ⟨Y, g, h, k, ψ, hg, hψ, e⟩ := hf.exists_leg_comp (Iso.refl _) (isGeometric_refl _)
  exact ⟨Y, g, h, k, ψ, hg, hψ, by rw [← e, Iso.refl_hom, Category.comp_id]⟩

/-! ### Disc, reversed pair of pants, handle and cap -/

/-- A handled forest followed by a disc on a new last circle is a handled forest: the disc is
one more tree, a spider with a single leg and no handle. -/
theorem IsHandledForest.comp_whiskerLeft_disc {M₁ : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ M₁ ⊗ 𝟙_ (ClosedOrientedManifold 1)}
    (hf : IsHandledForest f) :
    IsHandledForest (f ≫ M₁ ◁ (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)) := by
  have h₀ := IsHandledForest.tree _ 0 0
    (IsHandledForest.iso f (ρ_ M₁) (isGeometric_rightUnitor M₁) hf)
  rw [hspider_zero] at h₀
  have h := IsHandledForest.iso _ (whiskerLeftIso M₁ (ρ_ circle))
    ((isGeometric_rightUnitor circle).whiskerLeft M₁) h₀
  exact (congrArg IsHandledForest (comp_whiskerLeft_eq_tensorHom f (Hom.mk disc))).mpr h

/-- A handled forest followed by a reversed pair of pants on its last circle is a handled
forest: the tree which carries that circle gets one more leg. -/
theorem IsHandledForest.comp_whiskerLeft_copants {M₁ : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ M₁ ⊗ circle} (hf : IsHandledForest f) :
    IsHandledForest (f ≫ M₁ ◁ (Hom.mk copants : circle ⟶ circle ⊗ circle)) := by
  obtain ⟨Y, g, h, k, ψ, hg, hψ, rfl⟩ := hf.exists_leg
  have hΦ : IsGeometric (whiskerLeftIso Y (α_ circle circle (BraidRep.tensorPow circle k)).symm ≪≫
      whiskerLeftIso Y (β_ (circle ⊗ circle) (BraidRep.tensorPow circle k)) ≪≫
      (α_ Y (BraidRep.tensorPow circle k) (circle ⊗ circle)).symm ≪≫
      whiskerRightIso ψ (circle ⊗ circle)) :=
    ((isGeometric_associator _ _ _).symm.whiskerLeft Y).trans
      (((isGeometric_braiding _ _).whiskerLeft Y).trans
        ((isGeometric_associator _ _ _).symm.trans (hψ.whiskerRight _)))
  have h' := IsHandledForest.iso _ _ hΦ (IsHandledForest.tree g h (k + 1) hg)
  exact (congrArg IsHandledForest (comp_leg_comp_whiskerLeft _ g (hspider h k) ψ.hom
    (Hom.mk copants) (hspider h (k + 1)) _ (hspider_comp_copants h k))).mpr h'

/-- A handled forest followed by a handle on its last circle is a handled forest: the tree which
carries that circle gets one more handle. -/
theorem IsHandledForest.comp_whiskerLeft_handle {M₁ : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ M₁ ⊗ circle} (hf : IsHandledForest f) :
    IsHandledForest (f ≫ M₁ ◁ handle) := by
  obtain ⟨Y, g, h, k, ψ, hg, hψ, rfl⟩ := hf.exists_leg
  have hΦ : IsGeometric
      (whiskerLeftIso Y (Iso.refl (circle ⊗ BraidRep.tensorPow circle k)) ≪≫
        whiskerLeftIso Y (β_ circle (BraidRep.tensorPow circle k)) ≪≫
        (α_ Y (BraidRep.tensorPow circle k) circle).symm ≪≫ whiskerRightIso ψ circle) :=
    ((isGeometric_refl _).whiskerLeft Y).trans
      (((isGeometric_braiding _ _).whiskerLeft Y).trans
        ((isGeometric_associator _ _ _).symm.trans (hψ.whiskerRight _)))
  have h' := IsHandledForest.iso _ _ hΦ (IsHandledForest.tree g (h + 1) k hg)
  exact (congrArg IsHandledForest (comp_leg_comp_whiskerLeft _ g (hspider h k) ψ.hom handle
    (hspider (h + 1) k) (𝟙 _)
    ((hspider_comp_handle h k).trans (Category.comp_id _).symm))).mpr h'

/-- A handled forest followed by several handles on its last circle is a handled forest. -/
theorem IsHandledForest.comp_whiskerLeft_handlePow {M₁ : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ M₁ ⊗ circle} (hf : IsHandledForest f) (h : ℕ) :
    IsHandledForest (f ≫ M₁ ◁ handlePow h) := by
  induction h with
  | zero => rwa [handlePow_zero, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  | succ h ih =>
    rw [handlePow_succ, MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
    exact ih.comp_whiskerLeft_handle

/-- A handled forest followed by a cap on its last circle is a handled forest: the tree which
carries that circle loses a leg, and if it was its only leg the tree becomes a closed surface. -/
theorem IsHandledForest.comp_whiskerLeft_cap {M₁ : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ M₁ ⊗ circle} (hf : IsHandledForest f) :
    IsHandledForest (f ≫ M₁ ◁ (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1))) := by
  obtain ⟨Y, g, h, k, ψ, hg, hψ, rfl⟩ := hf.exists_leg
  cases k with
  | zero =>
    have e := comp_leg_comp_whiskerLeft (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv g (hspider h 0)
      ψ.hom (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) _ _ (hspider_zero_comp_cap h)
    have hΦ : IsGeometric ((ρ_ Y).symm ≪≫
        whiskerLeftIso Y (ρ_ (𝟙_ (ClosedOrientedManifold 1))).symm ≪≫
        whiskerLeftIso Y
          (β_ (𝟙_ (ClosedOrientedManifold 1)) (BraidRep.tensorPow circle 0)) ≪≫
        (α_ Y (BraidRep.tensorPow circle 0) (𝟙_ (ClosedOrientedManifold 1))).symm ≪≫
        whiskerRightIso ψ (𝟙_ (ClosedOrientedManifold 1))) :=
      (isGeometric_rightUnitor Y).symm.trans
        (((isGeometric_rightUnitor _).symm.whiskerLeft Y).trans
          (((isGeometric_braiding _ _).whiskerLeft Y).trans
            ((isGeometric_associator _ _ _).symm.trans (hψ.whiskerRight _))))
    have h' := IsHandledForest.closed _ h (IsHandledForest.iso g _ hΦ hg)
    refine (congrArg IsHandledForest (e.trans ?_)).mpr h'
    rw [rightUnitor_inv_comp_tensorHom_endo]
    simp only [Category.assoc, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
      whiskerRightIso_hom]
    rfl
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
    have h' := IsHandledForest.iso _ _ hΦ (IsHandledForest.tree g h k hg)
    exact (congrArg IsHandledForest (comp_leg_comp_whiskerLeft _ g (hspider h (k + 1)) ψ.hom
      (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) (hspider h k) _
      (hspider_succ_comp_cap h k))).mpr h'

/-! ### Pair of pants -/

section Pants

variable {X T : ClosedOrientedManifold 1}

/-- A handled forest stays a handled forest when one of its circles, followed by further
circles, is split by the reversed pair of pants. -/
theorem IsHandledForest.comp_whiskerLeft_whiskerRight_copants
    {h : 𝟙_ (ClosedOrientedManifold 1) ⟶ X ⊗ (circle ⊗ T)} (hh : IsHandledForest h) :
    IsHandledForest (h ≫ X ◁ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ T)) := by
  rw [whiskerLeft_whiskerRight_eq_conj]
  have h₁ : IsHandledForest
      (h ≫ (whiskerLeftIso X (β_ circle T) ≪≫ (α_ X T circle).symm).hom) :=
    IsHandledForest.iso h _ (((isGeometric_braiding circle T).whiskerLeft X).trans
      (isGeometric_associator X T circle).symm) hh
  have h₂ := IsHandledForest.iso _
    (α_ X T (circle ⊗ circle) ≪≫ whiskerLeftIso X (β_ T (circle ⊗ circle)))
    ((isGeometric_associator _ _ _).trans ((isGeometric_braiding _ _).whiskerLeft X))
    h₁.comp_whiskerLeft_copants
  simpa only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc] using h₂

/-- A handled forest stays a handled forest when its last circle is replaced by `k + 1` circles
through the iterated reversed pair of pants. -/
theorem IsHandledForest.comp_whiskerLeft_coprodIter
    {h : 𝟙_ (ClosedOrientedManifold 1) ⟶ X ⊗ circle} (hh : IsHandledForest h) (k : ℕ) :
    IsHandledForest (h ≫ X ◁ coprodIter k) := by
  induction k with
  | zero =>
    exact IsHandledForest.iso h (whiskerLeftIso X (ρ_ circle).symm)
      ((isGeometric_rightUnitor circle).symm.whiskerLeft X) hh
  | succ k ih =>
    have e : h ≫ X ◁ coprodIter (k + 1) =
        ((h ≫ X ◁ coprodIter k) ≫ X ◁ (Hom.mk copants ▷ BraidRep.tensorPow circle k)) ≫
          X ◁ (α_ circle circle (BraidRep.tensorPow circle k)).hom :=
      (congrArg (CategoryStruct.comp h) ((whiskerLeft_comp X (coprodIter k) _).trans
        (congrArg (CategoryStruct.comp (X ◁ coprodIter k)) (whiskerLeft_comp X _ _)))).trans
          ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
    rw [e]
    exact IsHandledForest.iso _
      (whiskerLeftIso X (α_ circle circle (BraidRep.tensorPow circle k)))
      ((isGeometric_associator _ _ _).whiskerLeft X) ih.comp_whiskerLeft_whiskerRight_copants

end Pants

/-- A handled forest stays a handled forest when two circles of its end are merged by the pair
of pants: if the two circles lie on different trees, the pants join these into one tree; if they
lie on the same tree, the tree gets a handle. -/
theorem IsHandledForest.comp_whiskerLeft_pants {M₁ : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ M₁ ⊗ (circle ⊗ circle)} (hf : IsHandledForest f) :
    IsHandledForest (f ≫ M₁ ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle)) := by
  obtain ⟨Y, g, h, k, ψ, hg, hψ, hfg⟩ := (IsHandledForest.iso f (α_ M₁ circle circle).symm
    (isGeometric_associator M₁ circle circle).symm hf).exists_leg
  have hfp : f ≫ M₁ ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle) =
      (f ≫ (α_ M₁ circle circle).inv) ≫ (α_ M₁ circle circle).hom ≫
        M₁ ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rcases hψ.exists_split with ⟨Y', σ, ψ', hσ, hψ', hψe⟩ | ⟨R', σ, ψ', hσ, hψ', hψe⟩
  · -- the first circle of the pants lies on the rest of the forest
    rw [hfp.trans (leg_comp_pants_of_left g (hspider h k)
      (Hom.mk pants : circle ⊗ circle ⟶ circle) σ.hom ψ'.hom _ ψ.hom hfg hψe
      (handlePow h ≫ coprodIter k) (whiskerLeft_hspider_comp_pants h k))]
    have h₁ : IsHandledForest ((g ≫ σ.hom) ≫ (Y' ◁ (handlePow h ≫ coprodIter k))) := by
      rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
      exact ((IsHandledForest.iso g σ hσ hg).comp_whiskerLeft_handlePow
        h).comp_whiskerLeft_coprodIter k
    exact IsHandledForest.iso _ (whiskerLeftIso Y' (β_ circle (BraidRep.tensorPow circle k)) ≪≫
      (α_ Y' (BraidRep.tensorPow circle k) circle).symm ≪≫ whiskerRightIso ψ' circle)
      (((isGeometric_braiding _ _).whiskerLeft Y').trans
        ((isGeometric_associator _ _ _).symm.trans (hψ'.whiskerRight circle))) h₁
  · -- the first circle of the pants is another leg of the same tree: a handle appears
    cases k with
    | zero =>
      exact (hσ.isEmpty_of_unit.elim (Sum.inr (1 : Circle)))
    | succ k =>
      obtain ⟨π, σ', hπ, hσ', hσe⟩ := hσ.exists_front
      rw [hfp.trans (leg_comp_pants_of_right g (hspider h (k + 1)) (hspider h k)
        (Hom.mk pants : circle ⊗ circle ⟶ circle) handle braiding_hom_comp_mk_pants
        ((hspider_succ_comp_pants h k).trans (hspider_comp_handle h k).symm) hσ' ψ'.hom _ ψ.hom
        hfg π.hom (hspider_comp_hom_of_isGeometric h (k + 1) (hπ.whiskerLeft circle)) σ.hom hψe
        hσe)]
      have h₁ : IsHandledForest (((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫
          (g ⊗ₘ hspider h k)) ≫ (Y ◁ (handle ▷ BraidRep.tensorPow circle k))) := by
        have e : ((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g ⊗ₘ hspider h k)) ≫
            (Y ◁ (handle ▷ BraidRep.tensorPow circle k)) =
            (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g ⊗ₘ hspider (h + 1) k) :=
          rightUnitor_inv_comp_tensorHom_comp_whiskerLeft g (hspider h k) _ _
            (hspider_comp_handle h k)
        exact (congrArg IsHandledForest e).mpr (IsHandledForest.tree g (h + 1) k hg)
      exact IsHandledForest.iso _ (whiskerLeftIso Y (whiskerLeftIso circle σ') ≪≫
        whiskerLeftIso Y (β_ circle R') ≪≫ (α_ Y R' circle).symm ≪≫ whiskerRightIso ψ' circle)
        (((hσ'.whiskerLeft circle).whiskerLeft Y).trans
          (((isGeometric_braiding _ _).whiskerLeft Y).trans
            ((isGeometric_associator _ _ _).symm.trans (hψ'.whiskerRight circle)))) h₁

/-! ### The class of every bordism with empty incoming end is a handled forest -/

/-- A handled forest followed by the class of an elementary bordism, the disjoint union of a
cylinder and a disc, a reversed disc, a pair of pants or a reversed pair of pants with relabelled
incoming end, is a handled forest. -/
theorem IsHandledForest.comp_mk_of_isElementaryModel {p : 𝟙_ (ClosedOrientedManifold 1) ⟶ M}
    (hp : IsHandledForest p) {ε₁ ε₂ : ℝ} {E : BordismB M L} {pE : E.carrier}
    (hE : IsElementaryModel ε₁ ε₂ E pE) : IsHandledForest (p ≫ (Hom.mk E : M ⟶ L)) := by
  obtain ⟨hP, φ, hφ, pP⟩ := hE
  rw [mk_relabelIn_cylinder_sum, ← Category.assoc]
  have hq := IsHandledForest.iso p _ (isGeometric_isoOfDiffeo φ hφ) hp
  cases hP with
  | disc => exact hq.comp_whiskerLeft_disc
  | cap => exact hq.comp_whiskerLeft_cap
  | pants => exact hq.comp_whiskerLeft_pants
  | copants => exact hq.comp_whiskerLeft_copants

/-- **The normal form of the bordisms with empty incoming end**, inductive step over the
critical points of a Morse function: a handled forest followed by a bordism with an adapted
Morse function with `n` critical points is a handled forest. -/
theorem IsMorseOn.isHandledForest_comp (n : ℕ) :
    ∀ {L : ClosedOrientedManifold 1} {W : BordismB L N} {f : W.carrier → ℝ} {a b : ℝ},
      IsMorseOn W f a b → (criticalSet W f).ncard = n → Set.InjOn f (criticalSet W f) →
      ∀ p : 𝟙_ (ClosedOrientedManifold 1) ⟶ L, IsHandledForest p →
        IsHandledForest (p ≫ (Hom.mk W : L ⟶ N)) := by
  induction n with
  | zero =>
    intro L W f a b h hn _ p hp
    obtain ⟨ψ, hψ, e⟩ := h.exists_equiv_ofDiffeo ((Set.ncard_eq_zero h.finite_criticalSet).1 hn)
    rw [Hom.mk_eq_mk e]
    exact IsHandledForest.iso p (isoOfDiffeo ψ hψ) (isGeometric_isoOfDiffeo ψ hψ) hp
  | succ n ih =>
    intro L W f a b h hn hinj p hp
    obtain ⟨L', E, W', j₁, j₂, f', t, ε₁, ε₂, pE, hglue, hE, hf', hn', hinj'⟩ :=
      h.exists_isGluing_isElementaryModel hn hinj
    have hcomp : (Hom.mk W : L ⟶ N) = ((Hom.mk E : L ⟶ L') ≫ (Hom.mk W' : L' ⟶ N) : L ⟶ N) :=
      (Hom.mk_comp_mk_eq_of_isGluing hglue).symm
    rw [hcomp, ← Category.assoc]
    exact ih hf' hn' hinj' _ (hp.comp_mk_of_isElementaryModel hE)

/-- **The normal form of the bordisms with empty incoming end.**  The class of every
two-dimensional oriented bordism from the empty manifold is a handled forest: a disjoint union
of handled spiders and closed surfaces, up to relabelling of the outgoing end. -/
theorem isHandledForest_mk (W : BordismB (ClosedOrientedManifold.empty 1) N) :
    IsHandledForest (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ N) := by
  obtain ⟨f₀, hf₀⟩ := exists_isMorseOn W
  obtain ⟨f, hf, -, hinj⟩ := hf₀.exists_injOn
  have key := hf.isHandledForest_comp _ rfl hinj (𝟙 (𝟙_ (ClosedOrientedManifold 1)))
    IsHandledForest.unit
  rwa [Category.id_comp] at key

end BordismB
