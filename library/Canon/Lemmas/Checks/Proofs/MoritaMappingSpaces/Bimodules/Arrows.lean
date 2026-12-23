import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Families
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.LevelPairs
import Canon.Lemmas.InfinityCat.Proofs.MapsOverFamilies

/-!
# Algebras in the bimodules as algebras of a longer shape

An algebra of shape `I'` in the bimodules between two algebras is an algebra of shape `([1], I')`.

## Main definitions and results

* `Checks.MoritaMapping.toArrows`: the map from the algebras in the bimodules
* `Checks.MoritaMapping.toLevels`: the same for composite algebras
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C T : SSet.{u}}

/-- Maps from the objects over `I'` to the bimodules, as maps from those over `([1], I')`. -/
def toArrows (p : C ⟶ NDelta.{u} (m + 1)) (A B : NDelta.{u} (m + 1) ⟶ C)
    (k : Fin (m + 1) → SimplexCategory) :
    (ihom (NDelta.over.{u} ((initFunctor m).obj k))).obj (deltaBimodules p A B : SSet.{u}) ⟶
      (ihom (NDelta.over.{u} (levelShape ⦋1⦌ k))).obj C :=
  MonoidalClosed.curry (arrowAssoc.{u} k _ ≫ family ((ihom.ev _).app _))

variable {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}

/-- A family of maps to the bimodules, as a family of maps from the longer shape. -/
theorem uncurry_comp_toArrows {k : Fin (m + 1) → SimplexCategory}
    (g : T ⟶ (ihom (NDelta.over.{u} ((initFunctor m).obj k))).obj
      (deltaBimodules p A B : SSet.{u})) :
    MonoidalClosed.uncurry (g ≫ toArrows p A B k) =
      arrowAssoc.{u} k T ≫ family (MonoidalClosed.uncurry g) := by
  rw [toArrows, ← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_curry, arrowAssoc,
    arrowAssoc, Category.assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← family_precomp, ← MonoidalClosed.uncurry_eq, Category.assoc]

section Algebras

variable {n : ℕ} {E : SSet.{u}} {q : E ⟶ NDelta.{u} n}
  {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ E) → Prop} {I : Fin n → SimplexCategory}

/-- A family of algebras with a property lies over the base. -/
theorem uncurry_predAlg_comp (g : T ⟶ (predAlg q P I : SSet.{u})) :
    MonoidalClosed.uncurry (g ≫ (predAlg q P I).ι) ≫ q = fst _ _ ≫ NDelta.overProj.{u} I := by
  have h : MonoidalClosed.uncurry (predAlg q P I).ι ≫ q = fst _ _ ≫ NDelta.overProj.{u} I :=
    uncurry_mapsOver_ι_comp (p := NDelta.overProj.{u} I) (q := q) (A := {M | P I M})
  rw [MonoidalClosed.uncurry_natural_left, Category.assoc, h,
    whiskerLeft_fst_assoc]

/-- The members of a family of algebras with a property have this property. -/
theorem mem_predAlg (g : T ⟶ (predAlg q P I : SSet.{u})) (t : T _⦋0⦌) :
    P I (lift (𝟙 _) (SSet.const t) ≫ MonoidalClosed.uncurry (g ≫ (predAlg q P I).ι)) :=
  lift_const_comp_uncurry_mem (p := NDelta.overProj.{u} I) (q := q) (A := {M | P I M}) g t

/-- Maps of two variables over the base whose members have a property are families of algebras with
this property. -/
theorem exists_hom_predAlg (G : NDelta.over.{u} I ⊗ T ⟶ E)
    (hG : G ≫ q = fst _ T ≫ NDelta.overProj.{u} I)
    (hv : ∀ t : T _⦋0⦌, P I (lift (𝟙 _) (SSet.const t) ≫ G)) :
    ∃ g : T ⟶ (predAlg q P I : SSet.{u}), MonoidalClosed.uncurry (g ≫ (predAlg q P I).ι) = G :=
  exists_hom_sectionsWith G hG hv

/-- A composite algebra sends edges over inert edges to coCartesian edges. -/
theorem DeltaAlg.IsComposite.isCoCartesianEdge {M : NDelta.over.{u} I ⟶ E}
    (hM : DeltaAlg.IsComposite q I M) {e : (NDelta.over.{u} I) _⦋1⦌}
    (he : NDelta.IsInertEdge ((NDelta.overProj.{u} I).app _ e)) :
    IsCoCartesianEdge q (M.app _ e) := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective (C := (Over (DeltaN.of.{u} I))ᵒᵖ) e
  exact hM.2.2.1.2 _ (isCoCartesianEdge_nerveMap_over_forget_op _ f) he

end Algebras

variable (hd : ∀ (k : Fin (m + 1) → SimplexCategory)
  (M : NDelta.over.{u} ((initFunctor m).obj k) ⟶ (deltaBimodules p A B : SSet.{u})),
  M ≫ deltaBimodules.proj p A B = NDelta.overProj.{u} _ →
    (DeltaAlg.IsComposite (deltaBimodules.proj p A B) _ M ↔
      DeltaAlg.IsComposite p _ (inv (arrowPair.{u} k) ≫ family M)))

include hd in
/-- Composite algebras in the bimodules are composite algebras of a longer shape. -/
theorem range_toArrows_le (k : Fin (m + 1) → SimplexCategory) :
    Subcomplex.range ((predAlg (deltaBimodules.proj p A B)
      (DeltaAlg.IsComposite (deltaBimodules.proj p A B)) ((initFunctor m).obj k)).ι ≫
        toArrows p A B k) ≤ predAlg p (DeltaAlg.IsComposite p) (levelShape ⦋1⦌ k) := by
  let Q := predAlg (deltaBimodules.proj p A B)
    (DeltaAlg.IsComposite (deltaBimodules.proj p A B)) ((initFunctor m).obj k)
  have hQ := uncurry_predAlg_comp (𝟙 (Q : SSet.{u}))
  have hQ' := mem_predAlg (𝟙 (Q : SSet.{u}))
  rw [Category.id_comp] at hQ hQ'
  obtain ⟨g, hg⟩ := exists_hom_sectionsWith (π := p) (m := NDelta.overProj.{u} (levelShape ⦋1⦌ k))
    (P := DeltaAlg.IsComposite p _) (MonoidalClosed.uncurry (Q.ι ≫ toArrows p A B k))
    (by rw [uncurry_comp_toArrows, Category.assoc, family_comp, hQ, arrowAssoc_comp])
    (fun t => by
      rw [uncurry_comp_toArrows, ← Category.assoc, lift_comp_arrowAssoc, Category.assoc,
        ← family_precomp]
      refine (hd k _ ?_).1 (hQ' t)
      rw [Category.assoc, hQ, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp])
  rw [← MonoidalClosed.uncurry_injective hg]
  rintro d _ ⟨x, rfl⟩
  exact (g.app d x).2

/-- Composite algebras in the bimodules, as composite algebras of a longer shape. -/
def toLevels (k : Fin (m + 1) → SimplexCategory) :
    (predAlg (deltaBimodules.proj p A B) (DeltaAlg.IsComposite (deltaBimodules.proj p A B))
      ((initFunctor m).obj k) : SSet.{u}) ⟶
        (predAlg p (DeltaAlg.IsComposite p) (levelShape ⦋1⦌ k) : SSet.{u}) :=
  Subcomplex.lift _ (range_toArrows_le hd k)

/-- A family of composite algebras in the bimodules, as a family of composite algebras of the
longer shape. -/
theorem uncurry_comp_toLevels {k : Fin (m + 1) → SimplexCategory}
    (g : T ⟶ (predAlg (deltaBimodules.proj p A B)
      (DeltaAlg.IsComposite (deltaBimodules.proj p A B)) ((initFunctor m).obj k) : SSet.{u})) :
    MonoidalClosed.uncurry ((g ≫ toLevels hd k) ≫ (predAlg p (DeltaAlg.IsComposite p) _).ι) =
      arrowAssoc.{u} k T ≫ family (MonoidalClosed.uncurry (g ≫ (predAlg _ _ _).ι)) := by
  rw [← uncurry_comp_toArrows, Category.assoc, toLevels, Subcomplex.lift_ι, Category.assoc]

/-- Composite algebras in the bimodules as composite algebras of a longer shape, naturally in the
level. -/
theorem toLevels_comp_restrAlg (h : PredStable p (DeltaAlg.IsComposite p))
    (hr : PredStable (deltaBimodules.proj p A B) (DeltaAlg.IsComposite (deltaBimodules.proj p A B)))
    {k k' : Fin (m + 1) → SimplexCategory} (g : k' ⟶ k) :
    toLevels hd k ≫ restrAlg h (levelMap (𝟙 ⦋1⦌) g) =
      restrAlg hr ((initFunctor m).map g) ≫ toLevels hd k' := by
  have h₁ : restrAlg h (levelMap (𝟙 ⦋1⦌) g) ≫ (predAlg p (DeltaAlg.IsComposite p) _).ι =
      (predAlg p (DeltaAlg.IsComposite p) _).ι ≫
        (MonoidalClosed.pre (overMap.{u} (levelMap (𝟙 ⦋1⦌) g))).app C :=
    Subcomplex.lift_ι _ (range_restrAlg_le h _)
  have h₂ : restrAlg hr ((initFunctor m).map g) ≫ (predAlg _ _ _).ι = (predAlg _ _ _).ι ≫
      (MonoidalClosed.pre (overMap.{u} ((initFunctor m).map g))).app _ :=
    Subcomplex.lift_ι _ (range_restrAlg_le hr _)
  have h₃ := uncurry_comp_toLevels hd (𝟙 _ : (predAlg (deltaBimodules.proj p A B)
    (DeltaAlg.IsComposite (deltaBimodules.proj p A B)) ((initFunctor m).obj k) : SSet.{u}) ⟶ _)
  rw [Category.id_comp (toLevels hd k)] at h₃
  refine (cancel_mono (predAlg p (DeltaAlg.IsComposite p) _).ι).1
    (MonoidalClosed.uncurry_injective ?_)
  rw [uncurry_comp_toLevels, Category.assoc, h₁, h₂, ← Category.assoc,
    MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app, family_precomp, h₃,
    Category.id_comp, ← Category.assoc, overMap_comp_arrowAssoc, Category.assoc]

end Checks.MoritaMapping

end
