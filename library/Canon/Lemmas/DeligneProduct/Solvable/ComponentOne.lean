import Canon.Lemmas.DeligneProduct.Solvable.Defs
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.SubcategoryGrading

/-!
# The component of degree one of a graded Deligne product

Let `T : C × D ⥤ E` exhibit `E` as a
multiplicative Deligne product, let `γ` grade `C` and let `γE` be the grading of `E` whose
component of degree `g` consists of the direct sums of objects `T (X, Y)` with `X` of degree
`g`. The functor `(X, Y) ↦ T (X, Y)` on the component of degree `1` of `C` takes its values
in the component of degree `1` of `E`, and exhibits the latter as a multiplicative Deligne
product of the former and `D`.
-/

universe w v u₁ u₂ u₃ u₄ u₅ x

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

variable [IsAlgClosed k] [IsFusion k C] [IsFusion k D] [IsFusion k E]

omit [IsFusion k C] [IsFusion k D] in
/-- The component of degree `1` of the induced grading
is a multiplicative Deligne product of the component of degree `1` of the first factor and
the second factor. -/
theorem IsMultiplicativeDeligneProduct.exists_component_one {T : C × D ⥤ E}
    (hT : IsMultiplicativeDeligneProduct k T) {G : Type x} [Group G] (γ : Grading G C)
    (γE : Grading G E)
    (hγE : ∀ (g : G) (Z : E), γE.component g Z ↔ IsDeligneProduct.leftDegree T γ g Z) :
    ∃ T₁ : (γ.component 1).FullSubcategory × D ⥤ (γE.component 1).FullSubcategory,
      IsMultiplicativeDeligneProduct k T₁ := by
  -- the object `T (X, Y)` has degree `1` when `X` has: it is a direct sum with one term
  have hmem : ∀ p : (γ.component 1).FullSubcategory × D,
      γE.component 1 ((((γ.component 1).ι.prod (𝟭 D)) ⋙ T).obj p) := fun p =>
    (hγE 1 _).2 ⟨1, fun _ => p.1.obj, fun _ => p.2, oneSummandBicone _, fun _ => p.1.property,
      ⟨oneSummandBiconeIsBilimit _⟩, ⟨Iso.refl _⟩⟩
  let T₁ : (γ.component 1).FullSubcategory × D ⥤ (γE.component 1).FullSubcategory :=
    (γE.component 1).lift (((γ.component 1).ι.prod (𝟭 D)) ⋙ T) hmem
  have hfus : IsFusion k (γE.component 1).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (γE.component 1)
  refine ⟨T₁,
    { hasFiniteBiproducts := IsLocallyFinite.hasFiniteBiproducts k _
      exists_homEquiv := fun X X' Y Y' => ?_
      exists_biproduct := fun Z => ?_
      unit := ?_
      tensor := fun X X' Y Y' => ?_ }⟩
  · -- the morphisms of a full subcategory are those of the ambient category
    obtain ⟨e, he⟩ := hT.exists_homEquiv X.obj X'.obj Y Y'
    let e₁ : (X ⟶ X') ≃ₗ[k] (X.obj ⟶ X'.obj) := InducedCategory.homLinearEquiv
    let e₂ : (T₁.obj (X, Y) ⟶ T₁.obj (X', Y')) ≃ₗ[k]
        (T.obj (X.obj, Y) ⟶ T.obj (X'.obj, Y')) := InducedCategory.homLinearEquiv
    refine ⟨(TensorProduct.congr e₁ (LinearEquiv.refl k (Y ⟶ Y'))).trans (e.trans e₂.symm),
      fun f g => ?_⟩
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      LinearEquiv.trans_apply]
    have h₁ : e₁ f = f.hom := rfl
    rw [h₁, he, LinearEquiv.symm_apply_eq]
    rfl
  · -- an object of degree `1` is a direct sum of objects `T (X, Y)` with `X` of degree `1`
    obtain ⟨n, X, Y, b, hX, ⟨hb⟩, ⟨e⟩⟩ := (hγE 1 Z.obj).1 Z.property
    let b' : Bicone fun i => T₁.obj ((⟨X i, hX i⟩ : (γ.component 1).FullSubcategory), Y i) :=
      { pt := Z
        π := fun i => ObjectProperty.homMk (e.inv ≫ b.π i)
        ι := fun i => ObjectProperty.homMk (b.ι i ≫ e.hom)
        ι_π := fun i j => by
          apply ObjectProperty.hom_ext
          rw [ObjectProperty.FullSubcategory.comp_hom]
          change (b.ι i ≫ e.hom) ≫ e.inv ≫ b.π j = _
          rw [Category.assoc, e.hom_inv_id_assoc, b.ι_π]
          split_ifs with h
          · subst h
            rfl
          · rfl }
    refine ⟨n, fun i => ⟨X i, hX i⟩, Y, b', ⟨isBilimitOfTotal b' ?_⟩, ⟨Iso.refl _⟩⟩
    apply ObjectProperty.hom_ext
    have hsum : ∀ φ : Fin n → (Z ⟶ Z), (∑ j, φ j).hom = ∑ j, (φ j).hom := fun φ =>
      map_sum (InducedCategory.homAddEquiv (X := Z) (Y := Z)) φ Finset.univ
    rw [hsum]
    change ∑ j, (e.inv ≫ b.π j) ≫ b.ι j ≫ e.hom = 𝟙 Z.obj
    have h : ∑ j, (e.inv ≫ b.π j) ≫ b.ι j ≫ e.hom =
        e.inv ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.hom := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      simp only [Category.assoc]
    rw [h, IsBilimit.total hb, Category.id_comp, e.inv_hom_id]
  · -- the unit object of a full monoidal subcategory is that of the ambient category
    obtain ⟨e⟩ := hT.unit
    exact ⟨ObjectProperty.isoMk _ e⟩
  · -- and so is the tensor product
    obtain ⟨e⟩ := hT.tensor X.obj X'.obj Y Y'
    exact ⟨ObjectProperty.isoMk _ e⟩

end TensorCat
