/-
Comparison isomorphisms of a functor on the bordism category and symmetric monoidal structures.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Comparison isomorphisms and symmetric monoidal structures

* `CategoryTheory.Functor.Monoidal.ext_of_μ_ε`, `CategoryTheory.Functor.Braided.ext_of_μ_ε`: a
  (braided) monoidal structure of a functor is determined by its comparison maps.
* `BordismB.exists_braided_of_comparison`: for a functor `Z` on the bordism category, comparison
  isomorphisms `Φ M M' : Z(M) ⊗ Z(M') ≅ Z(M ⊔ M')` and `Φ₀ : 𝟙 ≅ Z(∅)` that are natural and
  satisfy the associativity, unit and symmetry conditions are those of a symmetric monoidal
  structure of `Z`.
* `CategoryTheory.MonoidalCategory.eq_id_of_whiskerLeft_comp_leftUnitor`,
  `CategoryTheory.MonoidalCategory.eq_id_of_leftUnitor_comp`: for the constant functor at the
  unit object, the unit condition forces the comparison maps.
* `ModuleCat.negUnitIso`: the automorphism `-1` of the unit object of the rational vector
  spaces, which is not the identity.
-/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {F : C ⥤ D}

/-- A monoidal structure of a functor is determined by its unit and tensor comparison maps. -/
theorem Monoidal.ext_of_μ_ε (a b : F.Monoidal)
    (hε : a.toLaxMonoidal.ε = b.toLaxMonoidal.ε)
    (hμ : ∀ X Y : C, a.toLaxMonoidal.μ X Y = b.toLaxMonoidal.μ X Y) : a = b := by
  cases a with
  | @mk la oa h1 h2 h3 h4 =>
  cases b with
  | @mk lb ob h1' h2' h3' h4' =>
  cases la with
  | mk ε μ _ _ _ _ _ =>
  cases lb with
  | mk ε' μ' _ _ _ _ _ =>
  cases oa with
  | mk η δ _ _ _ _ _ =>
  cases ob with
  | mk η' δ' _ _ _ _ _ =>
  obtain rfl : ε = ε' := hε
  obtain rfl : μ = μ' := funext fun X => funext fun Y => hμ X Y
  have hη : η = η' :=
    calc η = η ≫ ε ≫ η' := by rw [show ε ≫ η' = 𝟙 _ from h1', Category.comp_id]
      _ = η' := by rw [← Category.assoc, show η ≫ ε = 𝟙 _ from h2, Category.id_comp]
  have hδ : δ = δ' := by
    funext X Y
    calc δ X Y = δ X Y ≫ μ X Y ≫ δ' X Y := by
          rw [show μ X Y ≫ δ' X Y = 𝟙 _ from h3' X Y, Category.comp_id]
      _ = δ' X Y := by
          rw [← Category.assoc, show δ X Y ≫ μ X Y = 𝟙 _ from h4 X Y, Category.id_comp]
  subst hη hδ
  rfl

/-- A braided monoidal structure of a functor is determined by its unit and tensor comparison
maps. -/
theorem Braided.ext_of_μ_ε [BraidedCategory C] [BraidedCategory D] (a b : F.Braided)
    (hε : a.toLaxMonoidal.ε = b.toLaxMonoidal.ε)
    (hμ : ∀ X Y : C, a.toLaxMonoidal.μ X Y = b.toLaxMonoidal.μ X Y) : a = b := by
  have h : a.toMonoidal = b.toMonoidal := Monoidal.ext_of_μ_ε _ _ hε hμ
  cases a with
  | @mk ma _ =>
  cases b with
  | @mk mb _ =>
  obtain rfl : ma = mb := h
  rfl

end CategoryTheory.Functor

namespace BordismB

open ClosedOrientedManifold

variable {n : ℕ} {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  (Z : ClosedOrientedManifold n ⥤ D)
  (Φ : ∀ M M' : ClosedOrientedManifold n, Z.obj M ⊗ Z.obj M' ≅ Z.obj (M.sum M'))
  (Φ₀ : 𝟙_ D ≅ Z.obj (empty n))

/-- Comparison isomorphisms of a functor on the bordism category that are natural and satisfy
the associativity, unit and symmetry conditions are the comparison isomorphisms of a symmetric
monoidal structure of the functor.  The unit condition on the other side, for `Z(∅) ⊗ Z(M)`,
follows from the symmetry condition. -/
theorem exists_braided_of_comparison
    (hnat : ∀ {M N M' N' : ClosedOrientedManifold n} (f : M ⟶ N) (g : M' ⟶ N'),
      (Z.map f ⊗ₘ Z.map g) ≫ (Φ N N').hom = (Φ M M').hom ≫ Z.map (f ⊗ₘ g))
    (hassoc : ∀ M N P : ClosedOrientedManifold n,
      (Φ M N).hom ▷ Z.obj P ≫ (Φ (M.sum N) P).hom ≫
          Z.map (Hom.ofDiffeo (sumAssoc M N P) (preserves_sumAssoc M N P)) =
        (α_ (Z.obj M) (Z.obj N) (Z.obj P)).hom ≫ Z.obj M ◁ (Φ N P).hom ≫ (Φ M (N.sum P)).hom)
    (hunit : ∀ M : ClosedOrientedManifold n,
      Z.obj M ◁ Φ₀.hom ≫ (Φ M (empty n)).hom ≫
          Z.map (Hom.ofDiffeo (sumEmpty M) (preserves_sumEmpty M)) =
        (ρ_ (Z.obj M)).hom)
    (hsymm : ∀ M M' : ClosedOrientedManifold n,
      (Φ M M').hom ≫ Z.map (Hom.ofDiffeo (sumComm M M') (preserves_sumComm M M')) =
        (β_ (Z.obj M) (Z.obj M')).hom ≫ (Φ M' M).hom) :
    ∃ _ : Z.Braided,
      (∀ M M' : ClosedOrientedManifold n, Functor.Monoidal.μIso Z M M' = Φ M M') ∧
        Functor.Monoidal.εIso Z = Φ₀ := by
  let core : Z.CoreMonoidal :=
    { εIso := Φ₀
      μIso := Φ
      μIso_hom_natural_left := fun {X Y} f X' => by
        have h := hnat f (𝟙 X')
        rwa [Z.map_id, tensorHom_id, tensorHom_id] at h
      μIso_hom_natural_right := fun {X Y} X' f => by
        have h := hnat (𝟙 X') f
        rwa [Z.map_id, id_tensorHom, id_tensorHom] at h
      associativity := hassoc
      left_unitality := fun X => by
        have h1 : Z.map (λ_ X).hom = Z.map (β_ (𝟙_ _) X).hom ≫ Z.map (ρ_ X).hom := by
          rw [← Z.map_comp, braiding_rightUnitor]
        have h2 := hsymm (empty n) X
        have h3 := hunit X
        calc (λ_ (Z.obj X)).hom
            = (β_ (𝟙_ D) (Z.obj X)).hom ≫ (ρ_ (Z.obj X)).hom := (braiding_rightUnitor _).symm
          _ = (β_ (𝟙_ D) (Z.obj X)).hom ≫ Z.obj X ◁ Φ₀.hom ≫ (Φ X (empty n)).hom ≫
                Z.map (ρ_ X).hom := by rw [← h3]; rfl
          _ = Φ₀.hom ▷ Z.obj X ≫ (β_ (Z.obj (empty n)) (Z.obj X)).hom ≫ (Φ X (empty n)).hom ≫
                Z.map (ρ_ X).hom := by
              rw [← Category.assoc, ← Category.assoc,
                ← BraidedCategory.braiding_naturality_left, Category.assoc, Category.assoc]
          _ = Φ₀.hom ▷ Z.obj X ≫ (Φ (empty n) X).hom ≫ Z.map (β_ (𝟙_ _) X).hom ≫
                Z.map (ρ_ X).hom := by
              rw [← Category.assoc (β_ _ _).hom, ← h2, Category.assoc]; rfl
          _ = Φ₀.hom ▷ Z.obj X ≫ (Φ (𝟙_ _) X).hom ≫ Z.map (λ_ X).hom := by rw [h1]; rfl
      right_unitality := fun X => (hunit X).symm }
  let _ : Z.Monoidal := core.toMonoidal
  exact ⟨{ braided := hsymm }, fun _ _ => rfl, rfl⟩

end BordismB

namespace CategoryTheory.MonoidalCategory

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- An endomorphism `e` of the unit object for which `𝟙 ⊗ e`, followed by the unit isomorphism
`𝟙 ⊗ 𝟙 ≅ 𝟙`, is that unit isomorphism, is the identity. -/
theorem eq_id_of_whiskerLeft_comp_leftUnitor (e : 𝟙_ D ⟶ 𝟙_ D)
    (h : 𝟙_ D ◁ e ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D) = (ρ_ (𝟙_ D)).hom) : e = 𝟙 _ := by
  rw [Category.comp_id, leftUnitor_naturality, ← unitors_equal] at h
  exact (cancel_epi (λ_ (𝟙_ D)).hom).1 (h.trans (Category.comp_id _).symm)

/-- An endomorphism `e` of the unit object for which the unit isomorphism `𝟙 ⊗ 𝟙 ≅ 𝟙` followed
by `e` is that unit isomorphism, is the identity. -/
theorem eq_id_of_leftUnitor_comp (e : 𝟙_ D ⟶ 𝟙_ D)
    (h : 𝟙_ D ◁ 𝟙 (𝟙_ D) ≫ ((λ_ (𝟙_ D)).hom ≫ e) ≫ 𝟙 (𝟙_ D) = (ρ_ (𝟙_ D)).hom) : e = 𝟙 _ := by
  rw [Category.comp_id, whiskerLeft_id, Category.id_comp, ← unitors_equal] at h
  exact (cancel_epi (λ_ (𝟙_ D)).hom).1 (h.trans (Category.comp_id _).symm)

end CategoryTheory.MonoidalCategory

namespace ModuleCat

/-- The automorphism `-1` of the unit object `ℚ` of the rational vector spaces. -/
noncomputable def negUnitIso : 𝟙_ (ModuleCat.{0} ℚ) ≅ 𝟙_ (ModuleCat.{0} ℚ) :=
  (LinearEquiv.neg ℚ).toModuleIso

/-- The morphism of the automorphism `negUnitIso` of the unit object `ℚ` of the rational vector
spaces is not the identity. -/
theorem negUnitIso_hom_ne_id : negUnitIso.hom ≠ 𝟙 _ := by
  intro h
  have h1 : negUnitIso.hom.hom (1 : ℚ) = (1 : ℚ) := by rw [h]; rfl
  have h2 : negUnitIso.hom.hom (1 : ℚ) = (-1 : ℚ) := rfl
  rw [h2] at h1
  norm_num at h1

end ModuleCat
