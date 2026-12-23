import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.DerivedGeometry.FlatDescent.SingleModules
import Canon.Lemmas.InfinityCat.CoCartesianSectionsSlice
import Canon.Lemmas.InfinityCat.ConeRestriction
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.Segal.UnderlyingCriterion
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Restriction of coCartesian sections to the simplex category

For an augmented cosimplicial object `X` of semifree algebras, restriction of the coCartesian
sections of the family of modules over `X` to the simplex category is a symmetric monoidal
functor.  It is an equivalence as soon as every coCartesian section of single modules over the
augmented category is a limit cone and every one over the simplex category extends: over one
module it is then a trivial fibration, and tuples follow by the Segal condition.

## Main results

* `DerivedGeometry.augmentedNerveIso`: `Δ◁` is the augmented simplex category.
* `DerivedGeometry.isEquivalence_restrict_of_cones`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace DerivedGeometry

/-- The simplex category with an initial object adjoined, as a small category, to the augmented
simplex category. -/
def augmentedSimplices : WithInitial (AsSmall.{u} SimplexCategory) ⥤
    AsSmall.{u} AugmentedSimplexCategory :=
  WithInitial.map AsSmall.down ⋙ AsSmall.up

/-- The augmented simplex category as the simplex category with an initial object adjoined. -/
def augmentedSimplicesInv : AsSmall.{u} AugmentedSimplexCategory ⥤
    WithInitial (AsSmall.{u} SimplexCategory) :=
  AsSmall.down ⋙ WithInitial.map AsSmall.up

/-- The nerves of the two forms of the augmented simplex category agree. -/
def augmentedNerveIso : nerve (WithInitial (AsSmall.{u} SimplexCategory)) ≅
    nerve (AsSmall.{u} AugmentedSimplexCategory) where
  hom := nerveMap augmentedSimplices
  inv := nerveMap augmentedSimplicesInv
  hom_inv_id := by
    have h : augmentedSimplices.{u} ⋙ augmentedSimplicesInv = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun x => by cases x <;> rfl) fun x y f => by
        cases x <;> cases y <;>
          first | rfl | (exact (WithInitial.false_of_to_star f).elim) | exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg nerveMap h
  inv_hom_id := by
    have h : augmentedSimplicesInv.{u} ⋙ augmentedSimplices = 𝟭 _ := by
      refine CategoryTheory.Functor.ext (fun x => ?_) fun x y f => ?_
      · obtain ⟨x⟩ := x
        cases x <;> rfl
      · obtain ⟨x⟩ := x
        obtain ⟨y⟩ := y
        obtain ⟨f⟩ := f
        cases x <;> cases y <;>
          first | rfl | (exact (WithInitial.false_of_to_star f).elim) | exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg nerveMap h

variable {k : Type u} [CommRing k]

/-- An edge of single modules is coCartesian over algebras exactly when it is so in the family. -/
theorem isCoCartesianEdge_singleModules_iff [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFibration (moduleFamilyProj k))
    (e : (singleModules k : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (singleModulesProj k) e ↔ IsCoCartesianEdge (moduleFamilyProj k) e.1 := by
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have sq := isPullback_fibre_slice_snd (moduleFamilyToAlgebra k) (moduleFamilyToNFin k)
    (NFin.pt.{u + 1} 1)
  exact ⟨fun h => hq.isCoCartesianEdge_app_of_isPullback sq h, fun h =>
    IsCoCartesianEdge.of_isPullback sq h⟩

/-- The map given by a vertex of coCartesian sections over a point lies over the given map. -/
theorem vertexSection_comp {K Y B : SSet.{u + 1}} {q : Y ⟶ B} {f : K ⟶ B}
    {g : K ⊗ Δ[0] ⟶ B} (hg : g = fst K Δ[0] ≫ f)
    (v : (coCartesianSections q g : SSet.{u + 1}) _⦋0⦌) :
    (homVertexEquiv K Y).symm v.1.1 ≫ q = f := by
  subst hg
  let C := (coCartesianSections q (fst K Δ[0] ≫ f) : SSet.{u + 1})
  have h : (homVertexEquiv K Y).symm v.1.1 = lift (𝟙 K) (SSet.const v) ≫
      MonoidalClosed.uncurry ((coCartesianSections q (fst K Δ[0] ≫ f)).ι ≫ fst _ _) :=
    homVertexEquiv_symm_app_eq_lift_comp_uncurry
      ((coCartesianSections q (fst K Δ[0] ≫ f)).ι ≫ fst _ _) v
  have h' := uncurry_coCartesianFamilies_comp (𝟙 C)
  rw [Category.id_comp, Category.id_comp, whiskerLeft_fst_assoc] at h'
  rw [h, Category.assoc, h', lift_fst_assoc, Category.id_comp]

/-- A map over the given one with coCartesian edges is the map of a vertex. -/
theorem exists_vertexSection {K Y B : SSet.{u + 1}} {q : Y ⟶ B} {f : K ⟶ B} (c : K ⟶ Y)
    (hc : c ≫ q = f) (he : ∀ e, IsCoCartesianEdge q (c.app _ e)) :
    ∃ v : (coCartesianSections q (fst K Δ[0] ≫ f) : SSet.{u + 1}) _⦋0⦌,
      (homVertexEquiv K Y).symm v.1.1 = c := by
  obtain ⟨h, hh, -⟩ := exists_hom_coCartesianFamilies (fst K Δ[0] ≫ c) (𝟙 Δ[0])
    (by rw [Category.assoc, hc, MonoidalCategory.whiskerLeft_id, Category.id_comp])
    fun e _ => he e
  refine ⟨h.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
  exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry
    (h ≫ (coCartesianSections q (fst K Δ[0] ≫ f)).ι ≫ fst _ _) _).trans
      (by rw [hh, lift_fst_assoc, Category.id_comp])

/-- If coCartesian sections of single modules over a category with an initial object adjoined are
limit cones and those over the category extend, restriction of the coCartesian sections of the
family of modules is an equivalence. -/
theorem isEquivalence_restrict_of_isLimitCone [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {P : Type (u + 1)} [Category.{u + 1} P]
    {B : SSet.{u + 1}} (φ : nerve (WithInitial P) ≅ B) (X : B ⟶ DGAlgebra k) (ι : nerve P ⟶ B)
    (hφ : ConeCylinder.inclMap P ≫ φ.hom = ι)
    (hD : ∀ c : nerve (WithInitial P) ⟶ (singleModules k : SSet.{u + 1}),
      c ≫ singleModulesProj k = φ.hom ≫ X →
      (∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c.app _ e).1) →
        ConeCylinder.IsLimitCone (singleModulesProj k) c)
    (hE : ∀ c : nerve P ⟶ (singleModules k : SSet.{u + 1}),
      c ≫ singleModulesProj k = ConeCylinder.inclMap _ ≫ φ.hom ≫ X →
      (∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c.app _ e).1) →
        ∃ c' : nerve (WithInitial P) ⟶ (singleModules k : SSet.{u + 1}),
          ConeCylinder.inclMap _ ≫ c' = c ∧ c' ≫ singleModulesProj k = φ.hom ≫ X ∧
            ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c'.app _ e).1) :
    InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict (moduleFamilyProj k) (X ▷ NFin.{u + 1}) ι) := by
  subst hφ
  let ι := ConeCylinder.inclMap P ≫ φ.hom
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hι : ι ▷ NFin.{u + 1} ≫ X ▷ NFin.{u + 1} = (ι ≫ X) ▷ NFin.{u + 1} :=
    (comp_whiskerRight _ _ _).symm
  refine (hq.isSymMonFunctor_restrict X ι).isEquivalence_of_underlying
    (hq.isSymmetricMonoidal_sections X)
    (by rw [hι]; exact hq.isSymmetricMonoidal_sections (ι ≫ X)) ?_
  let q₁ := singleModulesProj k
  have hq₁ : IsCoCartesianFibration q₁ := IsCoCartesianFibration.of_isPullback
    (isPullback_fibre_slice_snd (moduleFamilyToAlgebra k) (moduleFamilyToNFin k) _) hq.1
  have := hq₁.1
  let g₁ : nerve (WithInitial P) ⊗ Δ[0] ⟶ DGAlgebra k := fst _ _ ≫ φ.hom ≫ X
  have hg₁ : ∀ {L : SSet.{u + 1}} (c : L ⟶ Δ[0]) (K : SSet.{u + 1}),
      K ◁ c ≫ fst K Δ[0] = fst K L := fun c K => whiskerLeft_fst K c
  obtain ⟨r, hr, -, hrlp⟩ := ConeCylinder.exists_restriction_trivialFibration (P := P) (q := q₁)
    (g := g₁)
    (fun v => by
      refine hD _ ?_ fun e =>
        (isCoCartesianEdge_singleModules_iff hq.1 _).1 ((vertex_mem_fullSubcomplex_iff _).1 v.2.2 e)
      exact vertexSection_comp rfl v)
    (fun v => by
      obtain ⟨c', h₁, h₂, h₃⟩ := hE _
        (vertexSection_comp (f := ConeCylinder.inclMap P ≫ φ.hom ≫ X)
          (whiskerRight_fst_assoc _ _ _) v)
        fun e =>
          (isCoCartesianEdge_singleModules_iff hq.1 _).1 ((vertex_mem_fullSubcomplex_iff _).1 v.2.2 e)
      obtain ⟨v', hv'⟩ := exists_vertexSection (q := q₁) c' h₂
        fun e => (isCoCartesianEdge_singleModules_iff hq.1 _).2 (h₃ e)
      exact ⟨v', by rw [hv']; exact h₁,
        stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))⟩)
  obtain ⟨E, hE₁⟩ := exists_sectionsSlice_iso hq.1 (t := NFin.pt.{u + 1} 1) (f := X) rfl
    φ (g₁ := g₁) rfl
  obtain ⟨E', hE'⟩ := exists_sectionsSlice_iso hq.1 (t := NFin.pt.{u + 1} 1) (f := ι ≫ X) hι
    (Iso.refl (nerve P)) (g₁ := ConeCylinder.inclMap P ▷ Δ[0] ≫ g₁) (by
      rw [whiskerRight_fst_assoc, Iso.refl_hom, Category.id_comp]
      rfl)
  have key := sectionsSlice_iso_comp_restrict (g := X ▷ NFin.{u + 1}) (j := ι)
    (φ := φ) (φ' := Iso.refl (nerve P)) (j₁ := ConeCylinder.inclMap P)
    (show _ = 𝟙 _ ≫ ι by rw [Category.id_comp]) hE₁ hE' hr
  rw [← Iso.eq_inv_comp] at key
  refine (show _ = E.inv ≫ r ≫ E'.hom from key) ▸ IsEquivalence.iso_comp_iso ?_ E.symm E'
  have := hq₁.isCoCartesianFibration_familiesProj (g := g₁)
  have := hq₁.isCoCartesianFibration_familiesProj (g := ConeCylinder.inclMap P ▷ Δ[0] ≫ g₁)
  have := quasicategory_coCartesianSections_point q₁ g₁
  have := quasicategory_coCartesianSections_point q₁ (ConeCylinder.inclMap P ▷ Δ[0] ≫ g₁)
  exact isEquivalence_of_trivialFibration r fun n =>
    hrlp _ (MorphismProperty.monomorphisms.infer_property _)

/-- If coCartesian sections of single modules over `Δ◁` are limit cones and those over `Δ` extend,
restriction of the coCartesian sections of the family of modules is an equivalence. -/
theorem isEquivalence_restrict_of_cones [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k)
    (hD : ∀ c : nerve (WithInitial (AsSmall.{u + 1} SimplexCategory)) ⟶
        (singleModules k : SSet.{u + 1}),
      c ≫ singleModulesProj k = augmentedNerveIso.hom ≫ X →
      (∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c.app _ e).1) →
        ConeCylinder.IsLimitCone (singleModulesProj k) c)
    (hE : ∀ c : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ (singleModules k : SSet.{u + 1}),
      c ≫ singleModulesProj k = ConeCylinder.inclMap _ ≫ augmentedNerveIso.hom ≫ X →
      (∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c.app _ e).1) →
        ∃ c' : nerve (WithInitial (AsSmall.{u + 1} SimplexCategory)) ⟶
            (singleModules k : SSet.{u + 1}),
          ConeCylinder.inclMap _ ≫ c' = c ∧ c' ≫ singleModulesProj k = augmentedNerveIso.hom ≫ X ∧
            ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c'.app _ e).1) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k) (X ▷ NFin.{u + 1})
      (nerveMap ((AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up) :
        AsSmall.{u + 1} SimplexCategory ⥤ AsSmall.{u + 1} AugmentedSimplexCategory))) :=
  isEquivalence_restrict_of_isLimitCone hq augmentedNerveIso X _ rfl hD hE

end DerivedGeometry
