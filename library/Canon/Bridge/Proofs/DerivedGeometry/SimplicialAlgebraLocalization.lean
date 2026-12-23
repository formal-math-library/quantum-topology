import Canon.Bridge.Proofs.DerivedGeometry.DiagramRectification
import Canon.Bridge.Proofs.DerivedGeometry.SiftedPointsTotal
import Canon.Bridge.Proofs.InfinityCat.Sifted.ContravariantNerve
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.DiagramElements
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.ProductDiagrams
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Simplicial algebras against product-preserving diagrams

The simplicial algebra of the elements of a product-preserving diagram of spaces is an inverse of
the diagram of tuples up to natural zigzags of pointwise homotopy equivalences: the elements are
sifted, so the pairs of an element and a map to its algebra give the tuples up to weak
equivalence, and they retract to the values.  As animated algebras are the localisation of the
product-preserving diagrams, they are that of simplicial algebras too.

See more: Lurie, *Higher topos theory*, Corollary 5.5.9.3.

## Main results

* `DerivedGeometry.isWeakEquivalence_pairsEvaluation`, `isWeakEquivalence_pairsToTuples`.
* `DerivedGeometry.isLocalizationAt_ofSimplicialAlgebraFunctor`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial
  MvPolynomial InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Polynomial algebras on variables side by side are coproducts in the small copy. -/
theorem nonempty_isColimit_smallPolynomial_sum (a b : PolynomialAlgebraCat k) :
    Nonempty (IsColimit (BinaryCofan.mk
      (AsSmall.up.map (a.inl b) : smallPolynomial a ⟶ smallPolynomial (a.sum b))
      (AsSmall.up.map (a.inr b)))) := by
  refine ⟨BinaryCofan.isColimitMk (fun s => ⟨(aeval (Fin.append
      (fun i => polyMap (AsSmall.down.map s.inl) (MvPolynomial.X i))
      (fun i => polyMap (AsSmall.down.map s.inr) (MvPolynomial.X i))) :
        (a.sum b).Ring →ₐ[k] (AsSmall.down.obj s.pt).Ring)⟩) (fun s => ?_) (fun s => ?_)
    fun s m hl hr => ?_⟩
  · refine ULift.ext _ _ (algHom_ext fun i => ?_)
    change aeval _ (rename (Fin.castAdd b.arity) (MvPolynomial.X i)) =
      polyMap (AsSmall.down.map s.inl) (MvPolynomial.X i)
    exact (congrArg (aeval _) (rename_X _ i)).trans ((aeval_X _ _).trans (Fin.append_left _ _ i))
  · refine ULift.ext _ _ (algHom_ext fun i => ?_)
    change aeval _ (rename (Fin.natAdd a.arity) (MvPolynomial.X i)) =
      polyMap (AsSmall.down.map s.inr) (MvPolynomial.X i)
    exact (congrArg (aeval _) (rename_X _ i)).trans ((aeval_X _ _).trans (Fin.append_right _ _ i))
  · refine ULift.ext _ _ (algHom_ext fun i => ?_)
    refine Eq.trans ?_ (aeval_X _ i).symm
    change polyMap (AsSmall.down.map m) (MvPolynomial.X i) = _
    induction i using Fin.addCases with
    | left j =>
      refine Eq.trans ?_ (Fin.append_left _ _ j).symm
      rw [← hl]
      exact congrArg (polyMap (AsSmall.down.map m)) (rename_X _ j).symm
    | right j =>
      refine Eq.trans ?_ (Fin.append_right _ _ j).symm
      rw [← hr]
      exact congrArg (polyMap (AsSmall.down.map m)) (rename_X _ j).symm

variable (X : ProductDiagram k)

/-- A product-preserving diagram takes a coproduct to a product up to weak equivalence. -/
theorem isWeakEquivalence_lift_inl_inr (a b : PolynomialAlgebraCat k) :
    Canon.IsWeakEquivalence
      (lift (X.obj.map (a.inl b).op).hom (X.obj.map (a.inr b).op).hom) := by
  have h := X.property.2 a b
  rw [TakesToProduct, spaceMap_spacesOfFunctor, spaceMap_spacesOfFunctor] at h
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).2 h.isWeakEquivalence

/-- The value at the base algebra has a vertex. -/
theorem nonempty_elementsShape : Nonempty ((elementsShape X.obj) _⦋0⦌) := by
  obtain ⟨g, -⟩ := X.property.1
  exact ⟨(relativeContravariantNerve.inclusion (elementsValues X.obj)
    (smallPolynomial ⟨0⟩)).app _ (g.app _ PUnit.unit)⟩

/-- The elements of a product-preserving diagram are sifted. -/
theorem isSifted_elementsShape : IsSifted (elementsShape X.obj) :=
  relativeContravariantNerve.isSifted (fun i => (X.obj.obj (AsSmall.down.op.obj i)).property)
    (fun a b => ⟨_, _, _, nonempty_isColimit_smallPolynomial_sum (AsSmall.down.obj a)
      (AsSmall.down.obj b), isWeakEquivalence_lift_inl_inr X _ _⟩)
    (nonempty_elementsShape X)

/-- **The pairs retract to the values.** -/
theorem isWeakEquivalence_pairsEvaluation
    (Y : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) (a : PolynomialAlgebraCat k) :
    Canon.IsWeakEquivalence (pairsEvaluation Y a) := by
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso (underToPairs Y a))).1 ?_
  rw [underToPairs_evaluation]
  exact relativeContravariantNerve.isWeakEquivalence_desc_underCone _ _

/-- The points of the algebra of a diagram, as tuples. -/
def algebraPointsToTuples {K : SSet.{u}} (p : K ⟶ nerve (PolynomialAlgebraCat k))
    (a : PolynomialAlgebraCat k) :
    diagramAlgebraPoints p a ⟶ (tupleSpace (diagramAlgebra p) a.arity).obj where
  app n := ↾fun (φ : a.Ring →ₐ[k] jointRing (diagramSource p (n := n))) i => φ (MvPolynomial.X i)
  naturality _ _ _ := rfl

instance isIso_algebraPointsToTuples {K : SSet.{u}} (p : K ⟶ nerve (PolynomialAlgebraCat k))
    (a : PolynomialAlgebraCat k) : IsIso (algebraPointsToTuples p a) := by
  have : ∀ n, IsIso ((algebraPointsToTuples p a).app n) := fun n =>
    (CategoryTheory.isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
      ⟨fun v => (aeval v : a.Ring →ₐ[k] jointRing (diagramSource p (n := n))),
        fun φ => (aeval_unique φ).symm, fun v => funext fun i => aeval_X v i⟩)
  exact NatIso.isIso_of_isIso_app _

/-- **The pairs give the tuples in the algebra of the elements.** -/
theorem isWeakEquivalence_pairsToTuples (a : PolynomialAlgebraCat k) :
    Canon.IsWeakEquivalence (pairsToTuples X.obj a) :=
  show Canon.IsWeakEquivalence
      (diagramPointsTotalMap (elementsDiagram X.obj) a ≫ algebraPointsToTuples _ a) from
    (isWeakEquivalence_diagramPointsTotalMap _ (isSifted_elementsShape X) a).comp
      (Canon.IsWeakEquivalence.of_isIso _)

variable (k) in
/-- The functorial Kan replacement of diagrams. -/
def replaceValues : ((PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u}) ⥤
    (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u} :=
  (Functor.whiskeringRight _ _ _).obj
    (ObjectProperty.lift _ HigherCat.kanReplacement
      fun Y => HigherCat.kanComplex_kanReplacement_obj Y)

variable (k) in
/-- A diagram of Kan complexes maps to its replacement. -/
def replaceValuesUnit : 𝟭 ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) ⟶
    (Functor.whiskeringRight _ _ _).obj (ObjectProperty.ι _) ⋙ replaceValues k where
  app Y :=
    { app := fun a => ObjectProperty.homMk (HigherCat.kanReplacementUnit.app (Y.obj a).obj)
      naturality := fun _ _ f =>
        InducedCategory.hom_ext (HigherCat.kanReplacementUnit.naturality (Y.map f).hom) }
  naturality _ _ φ := NatTrans.ext (funext fun a =>
    InducedCategory.hom_ext (HigherCat.kanReplacementUnit.naturality (φ.app a).hom))

/-- The unit is a weak equivalence at every algebra. -/
theorem isWeakEquivalence_replaceValuesUnit
    (Y : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) (a : (PolynomialAlgebraCat k)ᵒᵖ) :
    Canon.IsWeakEquivalence (((replaceValuesUnit k).app Y).app a).hom :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (HigherCat.isWeakEquivalence_kanReplacementUnit_app _)

/-- The replacement preserves weak equivalences. -/
theorem isWeakEquivalence_replaceValues_map
    {Y Y' : (PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u}} (φ : Y ⟶ Y')
    (hφ : ∀ a, Canon.IsWeakEquivalence (φ.app a)) (a : (PolynomialAlgebraCat k)ᵒᵖ) :
    Canon.IsWeakEquivalence (((replaceValues k).map φ).app a).hom := by
  have hu : ∀ S : SSet.{u}, Canon.IsWeakEquivalence (HigherCat.kanReplacementUnit.app S) :=
    fun S => (HigherCat.Bridge.isWeakEquivalence_iff _).2
      (HigherCat.isWeakEquivalence_kanReplacementUnit_app S)
  refine (Canon.IsWeakEquivalence.comp_iff_right (hu (Y.obj a))).1 ?_
  rw [show HigherCat.kanReplacementUnit.app (Y.obj a) ≫ (((replaceValues k).map φ).app a).hom =
    φ.app a ≫ HigherCat.kanReplacementUnit.app (Y'.obj a) from
      (HigherCat.kanReplacementUnit.naturality (φ.app a)).symm]
  exact (hφ a).comp (hu _)

/-- Product preservation is invariant under pointwise weak equivalence. -/
theorem isProductPreserving_iff_of_isWeakEquivalence
    {Y Y' : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}} (φ : Y ⟶ Y')
    (hφ : ∀ a, Canon.IsWeakEquivalence (φ.app a).hom) :
    IsProductPreservingAlgebra k (spacesOfFunctor Y) ↔
      IsProductPreservingAlgebra k (spacesOfFunctor Y') := by
  have hh : ∀ {A B : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B] (f : A ⟶ B),
      InfinityCat.IsHomotopyEquivalence f ↔ Canon.IsWeakEquivalence f := fun f =>
    ⟨fun h => (HigherCat.Bridge.isWeakEquivalence_iff _).2 h.isWeakEquivalence,
      fun h => isHomotopyEquivalence_of_isWeakEquivalence
        ((HigherCat.Bridge.isWeakEquivalence_iff _).1 h)⟩
  have : ∀ (Z : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) a,
      SSet.KanComplex (Z.obj a).obj := fun Z a => (Z.obj a).property
  have hK : ∀ (Z : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) a b,
      SSet.KanComplex ((Z.obj a).obj ⊗ (Z.obj b).obj) := fun Z a b =>
    HigherCat.kanComplex_tensor _ _
  have h₀ : TakesToPoint (spacesOfFunctor Y) (⟨0⟩ : PolynomialAlgebraCat k) ↔
      TakesToPoint (spacesOfFunctor Y') (⟨0⟩ : PolynomialAlgebraCat k) := by
    rw [TakesToPoint, TakesToPoint, spaceAt_spacesOfFunctor, spaceAt_spacesOfFunctor, hh, hh,
      ← Canon.IsWeakEquivalence.comp_iff_right (g := toUnit (Y'.obj (op ⟨0⟩)).obj) (hφ _)]
    rw [toUnit_unique ((φ.app (op ⟨0⟩)).hom ≫ toUnit _) (toUnit _)]
  have h₂ : ∀ R S : PolynomialAlgebraCat k,
      TakesToProduct (spacesOfFunctor Y) (R.inl S) (R.inr S) ↔
        TakesToProduct (spacesOfFunctor Y') (R.inl S) (R.inr S) := fun R S => by
    rw [TakesToProduct, TakesToProduct, spaceMap_spacesOfFunctor, spaceMap_spacesOfFunctor,
      spaceMap_spacesOfFunctor, spaceMap_spacesOfFunctor]
    refine (hh (A := (Y.obj (op (R.sum S))).obj)
      (B := (Y.obj (op R)).obj ⊗ (Y.obj (op S)).obj) _).trans (Iff.trans ?_
        (hh (A := (Y'.obj (op (R.sum S))).obj)
          (B := (Y'.obj (op R)).obj ⊗ (Y'.obj (op S)).obj) _).symm)
    refine (Canon.IsWeakEquivalence.comp_iff_left
      ((hφ (op R)).tensorHom (hφ (op S)))).symm.trans (Iff.trans (Iff.of_eq ?_)
        (Canon.IsWeakEquivalence.comp_iff_right
          (g := lift (Y'.map (R.inl S).op).hom (Y'.map (R.inr S).op).hom) (hφ (op (R.sum S)))))
    have key : ∀ {A A' B B' C C' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (l : A ⟶ B)
        (r : A ⟶ C) (l' : A' ⟶ B') (r' : A' ⟶ C'), l ≫ g = f ≫ l' → r ≫ h = f ≫ r' →
        lift l r ≫ (g ⊗ₘ h) = f ≫ lift l' r' := by
      intro A A' B B' C C' f g h l r l' r' e₁ e₂
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [e₁, e₂]
    exact congrArg Canon.IsWeakEquivalence (key _ _ _ _ _ _ _
      (congrArg (·.hom) (φ.naturality (R.inl S).op)) (congrArg (·.hom) (φ.naturality (R.inr S).op)))
  exact and_congr h₀ (forall₂_congr h₂)

/-- A product-preserving diagram maps to its replacement, which preserves products. -/
theorem isProductPreserving_replaceValues (X : ProductDiagram k) :
    IsProductPreservingAlgebra k
      (spacesOfFunctor ((replaceValues k).obj (X.obj ⋙ ObjectProperty.ι _))) :=
  (isProductPreserving_iff_of_isWeakEquivalence ((replaceValuesUnit k).app X.obj)
    (isWeakEquivalence_replaceValuesUnit X.obj)).1 X.property

/-- The replaced pairs preserve products. -/
theorem isProductPreserving_replaceValues_elementsPairs :
    IsProductPreservingAlgebra k
      (spacesOfFunctor ((replaceValues k).obj ((elementsPairs k).obj X.obj))) :=
  (isProductPreserving_iff_of_isWeakEquivalence
    ((replaceValues k).map ((elementsEvaluation k).app X.obj))
    (isWeakEquivalence_replaceValues_map _ fun a =>
      isWeakEquivalence_pairsEvaluation X.obj a.unop)).2 (isProductPreserving_replaceValues X)

namespace ProductDiagram

variable (k)

/-- The simplicial algebra of the elements of a product-preserving diagram. -/
def toSimplicialAlgebra : ProductDiagram k ⥤ SimplicialObject (CommAlgCat.{u} k) :=
  ObjectProperty.ι _ ⋙ elementsAlgebra k

/-- The replacement, on product-preserving diagrams. -/
def replace : ProductDiagram k ⥤ ProductDiagram k :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj (ObjectProperty.ι _) ⋙
      replaceValues k) isProductPreserving_replaceValues

/-- The replaced pairs, on product-preserving diagrams. -/
def replacePairs : ProductDiagram k ⥤ ProductDiagram k :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ elementsPairs k ⋙ replaceValues k)
    isProductPreserving_replaceValues_elementsPairs

variable {k}

/-- A pointwise weak equivalence of product-preserving diagrams is a weak equivalence. -/
theorem weakEquivalences_of_isWeakEquivalence {Y Y' : ProductDiagram k} (φ : Y ⟶ Y')
    (h : ∀ a, Canon.IsWeakEquivalence (φ.hom.app a).hom) : weakEquivalences k φ := fun a =>
  have := (Y.obj.obj a).property
  have := (Y'.obj.obj a).property
  isHomotopyEquivalence_of_isWeakEquivalence ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (h a))

/-- A weak equivalence of product-preserving diagrams is a pointwise weak equivalence. -/
theorem isWeakEquivalence_of_weakEquivalences {Y Y' : ProductDiagram k} {φ : Y ⟶ Y'}
    (h : weakEquivalences k φ) (a : (PolynomialAlgebraCat k)ᵒᵖ) :
    Canon.IsWeakEquivalence (φ.hom.app a).hom :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).2 (h a).isWeakEquivalence

/-- The algebra of the elements preserves weak equivalences. -/
theorem simplicialWeakEquivalences_map {Y Y' : ProductDiagram k} (φ : Y ⟶ Y')
    (h : weakEquivalences k φ) :
    simplicialWeakEquivalences k ((toSimplicialAlgebra k).map φ) := by
  refine weakEquivalences_of_isWeakEquivalence _ fun a => ?_
  have hZ : Canon.IsWeakEquivalence (((elementsPairs k).map φ.hom).app a) := by
    refine (Canon.IsWeakEquivalence.comp_iff_left
      (isWeakEquivalence_pairsEvaluation Y'.obj a.unop)).1 ?_
    refine (congrArg Canon.IsWeakEquivalence
      (congrArg (fun t => NatTrans.app t a) ((elementsEvaluation k).naturality φ.hom))).mpr ?_
    exact (isWeakEquivalence_pairsEvaluation Y.obj a.unop).comp
      (isWeakEquivalence_of_weakEquivalences h a)
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (isWeakEquivalence_pairsToTuples Y a.unop)).1 ?_
  refine (congrArg Canon.IsWeakEquivalence
    (congrArg (fun t => NatTrans.app t a) ((elementsPairsToTuples k).naturality φ.hom))).mp ?_
  exact hZ.comp (isWeakEquivalence_pairsToTuples Y' a.unop)

/-- The map back to a simplicial algebra is a weak equivalence. -/
theorem simplicialWeakEquivalences_counit (B : SimplicialObject (CommAlgCat.{u} k)) :
    simplicialWeakEquivalences k ((elementsCounit k).app B) := by
  refine weakEquivalences_of_isWeakEquivalence _ fun a => ?_
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (isWeakEquivalence_pairsToTuples ((ofSimplicialAlgebra k).obj B) a.unop)).1 ?_
  exact (pairsToTuples_counit B a.unop).symm ▸
    isWeakEquivalence_pairsEvaluation ((simplicialPoints k).obj B) a.unop

end ProductDiagram

open ProductDiagram CobordismGeneral.Localisation in
/-- **Animated algebras are the localisation of simplicial algebras** at the maps inducing weak
homotopy equivalences of tuples. -/
theorem isLocalizationAt_ofSimplicialAlgebraFunctor (k : Type u) [CommRing k] :
    SSet.IsLocalizationAt (nerveEdges (ProductDiagram.simplicialWeakEquivalences k))
      (animatedAlgebras.ofSimplicialAlgebraFunctor k) := by
  have := animatedAlgebras.quasicategory k
  have hR := isLocalizationAt_toAnimated k
  rw [← nerveMap_ofSimplicialAlgebra_comp_toAnimated]
  refine isLocalizationAt_nerveMap_comp_of_natEquiv hR (ofSimplicialAlgebra k)
    (toSimplicialAlgebra k) (fun _ _ _ h => h) (fun _ _ f h => simplicialWeakEquivalences_map f h)
    (fun L _ i hi => ?_) ?_
  · let η : ofSimplicialAlgebra k ⋙ toSimplicialAlgebra k ⟶ 𝟭 _ := elementsCounit k
    have h := natEquiv_nerveMap_comp_of_app (loc := i) hi η simplicialWeakEquivalences_counit
    exact natEquiv_symm h
  · let u₁ : 𝟭 (ProductDiagram k) ⟶ replace k :=
      { app := fun Y => ObjectProperty.homMk ((replaceValuesUnit k).app Y.obj)
        naturality := fun Y Y' φ =>
          InducedCategory.hom_ext ((replaceValuesUnit k).naturality φ.hom) }
    let u₂ : replacePairs k ⟶ replace k :=
      { app := fun Y => ObjectProperty.homMk
          ((replaceValues k).map ((elementsEvaluation k).app Y.obj))
        naturality := fun Y Y' φ => InducedCategory.hom_ext
          ((Functor.whiskerRight (elementsEvaluation k) (replaceValues k)).naturality φ.hom) }
    let u₃ : replacePairs k ⟶ toSimplicialAlgebra k ⋙ ofSimplicialAlgebra k ⋙ replace k :=
      { app := fun Y => ObjectProperty.homMk
          ((replaceValues k).map ((elementsPairsToTuples k).app Y.obj))
        naturality := fun Y Y' φ => InducedCategory.hom_ext
          ((Functor.whiskerRight (elementsPairsToTuples k) (replaceValues k)).naturality φ.hom) }
    let u₄ : toSimplicialAlgebra k ⋙ ofSimplicialAlgebra k ⟶
        toSimplicialAlgebra k ⋙ ofSimplicialAlgebra k ⋙ replace k :=
      Functor.whiskerLeft (toSimplicialAlgebra k ⋙ ofSimplicialAlgebra k) u₁
    have hu₁ : ∀ Y, ProductDiagram.weakEquivalences k (u₁.app Y) := fun Y =>
      weakEquivalences_of_isWeakEquivalence _ (isWeakEquivalence_replaceValuesUnit Y.obj)
    have e₁ := natEquiv_nerveMap_comp_of_app hR.1 u₁ hu₁
    have e₂ := natEquiv_nerveMap_comp_of_app hR.1 u₂ fun Y =>
      weakEquivalences_of_isWeakEquivalence _ (isWeakEquivalence_replaceValues_map _ fun a =>
        isWeakEquivalence_pairsEvaluation Y.obj a.unop)
    have e₃ := natEquiv_nerveMap_comp_of_app hR.1 u₃ fun Y =>
      weakEquivalences_of_isWeakEquivalence _ (isWeakEquivalence_replaceValues_map _ fun a =>
        isWeakEquivalence_pairsToTuples Y a.unop)
    have e₄ := natEquiv_nerveMap_comp_of_app hR.1 u₄ fun Y => hu₁ _
    have h := natEquiv_trans e₁ (natEquiv_trans (natEquiv_symm e₂)
      (natEquiv_trans e₃ (natEquiv_symm e₄)))
    exact h

end DerivedGeometry

end
