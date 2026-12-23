import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexedPointsContractible

/-!
# Filtered categories of descended points

Over a reduced algebra `A`, every morphism from an algebra of finite type factors through a
subalgebra of finite type, and so does every morphism of points ending over `A`.  Hence the
points with a morphism to a point `y` over `A` form a filtered category as soon as `y` descends
to a subalgebra of finite type, two descended points map to a third, and morphisms into a point
over a subalgebra are determined by their composites with the morphism to `y`.

## Main results

* `ReducedPoints.exists_injective_factor`: descended points are those over subalgebras.
* `ReducedPoints.isFiltered_indexedOver`: the criterion.
-/

universe u

open CategoryTheory

noncomputable section

namespace ReducedPoints

variable {k : Type u} [CommRing k] (N : DerivedGeometry.ClassicalPrestack k) {y : N.obj}

omit y in
/-- A morphism over an injective map of algebras has injective map of algebras. -/
theorem injective_map_of_isHomLift {a b : N.obj} {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (φ : a ⟶ b) [N.p.IsHomLift f φ] (hf : Function.Injective f) :
    Function.Injective (N.p.map φ) := by
  subst_hom_lift N.p f φ
  exact hf

/-- A morphism to `y` from a point over an algebra of finite type factors through a point over a
subalgebra of finite type. -/
theorem exists_injective_factor {a : N.obj} (φ : a ⟶ y) [Algebra.FiniteType k (N.p.obj a)] :
    ∃ (a' : N.obj) (φ' : a' ⟶ y) (g : a ⟶ a'), Algebra.FiniteType k (N.p.obj a') ∧
      Function.Injective (N.p.map φ') ∧ g ≫ φ' = φ := by
  let f := (N.p.map φ).hom
  let q : N.p.obj a ⟶ CommAlgCat.of k f.range := CommAlgCat.ofHom f.rangeRestrict
  let v : CommAlgCat.of k f.range ⟶ N.p.obj y := CommAlgCat.ofHom f.range.val
  obtain ⟨a', g, hg⟩ := N.exists_lift a q
  have := N.isStronglyCocartesian_of_isHomLift q g
  have hf : N.p.map φ = q ≫ v := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  have : N.p.IsHomLift (N.p.map φ) φ := IsHomLift.map N.p φ
  refine ⟨a', Functor.IsStronglyCocartesian.map N.p q g hf φ, g, ?_, ?_,
    Functor.IsStronglyCocartesian.fac _ _ _ _ _⟩
  · rw [IsHomLift.codomain_eq N.p q g]
    exact Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  · exact injective_map_of_isHomLift N v _ Subtype.val_injective

/-- **The points with a morphism to `y` form a filtered category** when `y` descends to a
subalgebra of finite type, two descended points map to a third and morphisms into a point over a
subalgebra are determined by their composites with the morphism to `y`. -/
theorem isFiltered_indexedOver [IsReduced (N.p.obj y)]
    (hD : ∃ (a : N.obj) (φ : a ⟶ y),
      Algebra.FiniteType k (N.p.obj a) ∧ Function.Injective (N.p.map φ))
    (hH : ∀ {a c : N.obj} (φ : a ⟶ y) (ψ : c ⟶ y), Algebra.FiniteType k (N.p.obj a) →
      Algebra.FiniteType k (N.p.obj c) → Function.Injective (N.p.map φ) →
      Function.Injective (N.p.map ψ) → ∃ (d : N.obj) (χ : d ⟶ y) (g : a ⟶ d) (h : c ⟶ d),
        Algebra.FiniteType k (N.p.obj d) ∧ Function.Injective (N.p.map χ) ∧
          g ≫ χ = φ ∧ h ≫ χ = ψ)
    (hE : ∀ {a d : N.obj} (χ : d ⟶ y) (g g' : a ⟶ d), Function.Injective (N.p.map χ) →
      g ≫ χ = g' ≫ χ → g = g') :
    IsFiltered (IndexedOver N.p y) := by
  have hobj : ∀ {a : N.obj} (φ : a ⟶ y), Algebra.FiniteType k (N.p.obj a) →
      Function.Injective (N.p.map φ) → isIndex (N.p.obj y) ((Over.post N.p).obj (Over.mk φ)) :=
    fun {a} φ hft hinj => ⟨hft, isReduced_of_injective (N.p.map φ).hom hinj⟩
  have : IsFilteredOrEmpty (IndexedOver N.p y) := by
    refine ⟨fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ => ?_, fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ g g' => ?_⟩
    · have : Algebra.FiniteType k (N.p.obj φ.left) := hφ.1
      have : Algebra.FiniteType k (N.p.obj ψ.left) := hψ.1
      obtain ⟨a, φ', g₁, ha, ia, e₁⟩ := exists_injective_factor N φ.hom
      obtain ⟨c, ψ', g₂, hc, ic, e₂⟩ := exists_injective_factor N ψ.hom
      obtain ⟨d, χ, g, h, hd, id', eg, eh⟩ := hH φ' ψ' ha hc ia ic
      exact ⟨⟨Over.mk χ, hobj χ hd id'⟩,
        ObjectProperty.homMk (Over.homMk (g₁ ≫ g)
          ((Category.assoc g₁ g χ).trans ((congrArg (g₁ ≫ ·) eg).trans e₁))),
        ObjectProperty.homMk (Over.homMk (g₂ ≫ h)
          ((Category.assoc g₂ h χ).trans ((congrArg (g₂ ≫ ·) eh).trans e₂))), trivial⟩
    · have : Algebra.FiniteType k (N.p.obj ψ.left) := hψ.1
      obtain ⟨d, χ, q, hd, id', eq'⟩ := exists_injective_factor N ψ.hom
      refine ⟨⟨Over.mk χ, hobj χ hd id'⟩, ObjectProperty.homMk (Over.homMk q eq'),
        ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hE χ _ _ id' ?_))⟩
      exact (Category.assoc g.hom.left q χ).trans ((congrArg (g.hom.left ≫ ·) eq').trans
        (((Over.w g.hom).trans (Over.w g'.hom).symm).trans
          ((Category.assoc g'.hom.left q χ).trans (congrArg (g'.hom.left ≫ ·) eq')).symm))
  obtain ⟨a, φ, hft, hinj⟩ := hD
  exact { nonempty := ⟨⟨Over.mk φ, hobj φ hft hinj⟩⟩ }

end ReducedPoints
