import Canon.CategoryTheory.InfinityTwo.Seq

/-!
# Evaluation on spaces of strict maps

The simplicial set of strict maps between two simplicial objects in simplicial sets is an end. Its
projections and the evaluation at a vertex of the source are natural in both variables, and a map
into it is given by a family of maps that is compatible with the simplicial operators.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas.TwoCategory

section

variable {J : Type} [SmallCategory J]

open Enriched.FunctorCategory in
/-- The projections of the enriched hom of two diagrams are natural in the source. -/
theorem eHomWhiskerRight_π {X X' : J ⥤ SSet.{u}} (f : X ⟶ X') (Y : J ⥤ SSet.{u}) (j : J) :
    letI := enrichedOrdinaryCategory (V := SSet.{u}) (C := SSet.{u}) (J := J)
    eHomWhiskerRight SSet.{u} f Y ≫ enrichedHomπ SSet.{u} X Y j =
      enrichedHomπ SSet.{u} X' Y j ≫ eHomWhiskerRight SSet.{u} (f.app j) (Y.obj j) := by
  let _ := enrichedOrdinaryCategory (V := SSet.{u}) (C := SSet.{u}) (J := J)
  have h : eHomEquiv SSet.{u} f ≫ enrichedHomπ SSet.{u} X X' j = eHomEquiv SSet.{u} (f.app j) :=
    homEquiv_apply_π SSet.{u} f j
  have h' : eComp SSet.{u} X X' Y ≫ enrichedHomπ SSet.{u} X Y j =
      (enrichedHomπ SSet.{u} X X' j ⊗ₘ enrichedHomπ SSet.{u} X' Y j) ≫ eComp SSet.{u} _ _ _ :=
    enrichedComp_π SSet.{u} X X' Y j
  rw [eHomWhiskerRight, eHomWhiskerRight, Category.assoc, Category.assoc, h', tensorHom_def_assoc]
  erw [← comp_whiskerRight_assoc]
  rw [h]
  erw [← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
  rfl

open Enriched.FunctorCategory in
/-- The projections of the enriched hom of two diagrams are natural in the target. -/
theorem eHomWhiskerLeft_π (X : J ⥤ SSet.{u}) {Y Y' : J ⥤ SSet.{u}} (f : Y ⟶ Y') (j : J) :
    letI := enrichedOrdinaryCategory (V := SSet.{u}) (C := SSet.{u}) (J := J)
    eHomWhiskerLeft SSet.{u} X f ≫ enrichedHomπ SSet.{u} X Y' j =
      enrichedHomπ SSet.{u} X Y j ≫ eHomWhiskerLeft SSet.{u} (X.obj j) (f.app j) := by
  let _ := enrichedOrdinaryCategory (V := SSet.{u}) (C := SSet.{u}) (J := J)
  have h : eHomEquiv SSet.{u} f ≫ enrichedHomπ SSet.{u} Y Y' j = eHomEquiv SSet.{u} (f.app j) :=
    homEquiv_apply_π SSet.{u} f j
  have h' : eComp SSet.{u} X Y Y' ≫ enrichedHomπ SSet.{u} X Y' j =
      (enrichedHomπ SSet.{u} X Y j ⊗ₘ enrichedHomπ SSet.{u} Y Y' j) ≫ eComp SSet.{u} _ _ _ :=
    enrichedComp_π SSet.{u} X Y Y' j
  rw [eHomWhiskerLeft, eHomWhiskerLeft, Category.assoc, Category.assoc, h', tensorHom_def'_assoc]
  erw [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [h]
  erw [whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]
  rfl

end

/-- Precomposition of the closed structure is precomposition of the enrichment. -/
theorem pre_app_eq_eHomWhiskerRight {K L : SSet.{u}} (g : K ⟶ L) (C : SSet.{u}) :
    (MonoidalClosed.pre g).app C = eHomWhiskerRight SSet.{u} g C := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre]
  ext c ⟨x, φ⟩
  rfl

/-- Postcomposition of the enrichment is that of the closed structure. -/
theorem eHomWhiskerLeft_eq_ihom_map (A : SSet.{u}) {B C : SSet.{u}} (g : B ⟶ C) :
    eHomWhiskerLeft SSet.{u} A g = (ihom A).map g := by
  apply MonoidalClosed.uncurry_injective
  ext c ⟨x, φ⟩
  rfl

/-- Precomposition with `g`, followed by evaluation at `k`, is evaluation at `g k`. -/
theorem eHomWhiskerRight_evalAt {K L : SSet.{u}} (g : K ⟶ L) (C : SSet.{u}) (k : K _⦋0⦌) :
    eHomWhiskerRight SSet.{u} g C ≫ SSet.evalAt C k = SSet.evalAt C (g.app _ k) := by
  refine (congrArg (· ≫ SSet.evalAt C k) (pre_app_eq_eHomWhiskerRight g C).symm).trans ?_
  have h2 := MonoidalClosed.id_tensor_pre_app_comp_ev g C
  change (MonoidalClosed.pre g).app C ≫ lift (SSet.const k) (𝟙 _) ≫ (ihom.ev K).app C =
    lift (SSet.const (g.app _ k)) (𝟙 _) ≫ (ihom.ev L).app C
  have h3 : (MonoidalClosed.pre g).app C ≫ lift (SSet.const k) (𝟙 _) =
      lift (SSet.const k) (𝟙 _) ≫ K ◁ (MonoidalClosed.pre g).app C := by
    ext1 <;> simp
  have h4 : lift (SSet.const k) (𝟙 _) ≫ g ▷ _ =
      lift (SSet.const (g.app _ k)) (𝟙 ((ihom L).obj C)) := by
    ext1 <;> simp
  rw [← Category.assoc, h3, Category.assoc, h2, ← Category.assoc, h4]

/-- Evaluation at a vertex is natural in the target. -/
theorem eHomWhiskerLeft_evalAt {A B C : SSet.{u}} (g : B ⟶ C) (a : A _⦋0⦌) :
    eHomWhiskerLeft SSet.{u} A g ≫ SSet.evalAt C a = SSet.evalAt B a ≫ g := by
  ext q φ
  rfl

/-- Evaluation of a curried map at a vertex. -/
theorem curry_evalAt {B C K : SSet.{u}} (f : B ⊗ K ⟶ C) (b : B _⦋0⦌) :
    MonoidalClosed.curry f ≫ SSet.evalAt C b = lift (SSet.const b) (𝟙 K) ≫ f := by
  change MonoidalClosed.curry f ≫ lift (SSet.const b) (𝟙 _) ≫ (ihom.ev B).app C = _
  have h : MonoidalClosed.curry f ≫ lift (SSet.const b) (𝟙 _) =
      lift (SSet.const b) (𝟙 K) ≫ B ◁ MonoidalClosed.curry f := by
    ext1 <;> simp
  rw [← Category.assoc, h, Category.assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_curry]

variable {X Y : SimplicialObject SSet.{u}} {K : SSet.{u}}

/-- Two maps into a simplicial set of strict maps are equal if they have the same values. -/
theorem strictMaps_hom_ext (f g : K ⟶ SimplicialObject.strictMaps X Y)
    (h : ∀ (p : SimplexCategoryᵒᵖ) (q : SimplexCategoryᵒᵖ) (x : (X.obj p).obj q) (k : K.obj q),
      (MonoidalClosed.uncurry (A := X.obj p) (X := Y.obj p)
        (f ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} X Y p)).app q (x, k) =
      (MonoidalClosed.uncurry (A := X.obj p) (X := Y.obj p)
        (g ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} X Y p)).app q (x, k)) : f = g := by
  refine Limits.end_.hom_ext fun p => ?_
  refine MonoidalClosed.uncurry_injective (A := X.obj p) (X := Y.obj p) ?_
  ext q ⟨x, k⟩
  exact h p q x k

end ComplementaryLemmas.TwoCategory
