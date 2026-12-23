import Canon.Bridge.Proofs.InfinityCat.LeftFibrationLocalization
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ProductInvariance
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.DiagramEvaluation
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.DiagramRectification.Localization
import Canon.Lemmas.InfinityCat.LocalizationFullRestriction
import Canon.Lemmas.InfinityCat.ReplacementAdjunction

/-!
# Strict product-preserving diagrams of spaces rectify animated algebras

Animated algebras are the localisation of the strict product-preserving diagrams of Kan complexes
on polynomial algebras at the pointwise homotopy equivalences: straightening takes strict
diagrams to their left fibrations of sections, and these localise at fibrewise weak equivalences
(Lurie, *Higher topos theory*, 4.2.4.4).

## Main results

* `DerivedGeometry.isLocalizationAt_toAnimated`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityFoundations InfinityCat InfinityCat.LeftStraighten CobordismGeneral.Localisation

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- Preservation of finite products is invariant under equivalence. -/
theorem isProductPreservingAlgebra_of_invertible
    {v w : ((ihom (opIndex (PolynomialAlgebraCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}
    (e : SSet.Edge v w) (I : e.InvStruct)
    (h : IsProductPreservingAlgebra k (SSet.homOfVertex v)) :
    IsProductPreservingAlgebra k (SSet.homOfVertex w) :=
  ⟨takesToPoint_of_invertible e I h.1, fun P Q => takesToProduct_of_invertible e I (h.2 P Q)⟩

/-- A map of left fibrations that is a weak homotopy equivalence on every fibre gives an
equivalence of their vertices. -/
theorem exists_invertible_edge_of_fibrewise {S : SSet.{u}} {X Y : SSet.LFib S} (f : X ⟶ Y)
    (hf : SSet.LFib.fibrewiseWeakEquivalences S f) :
    ∃ e : SSet.Edge ((CoherentNerve.ofNerve (SSet.LFib S)).app _ (ComposableArrows.mk₀ X))
      ((CoherentNerve.ofNerve (SSet.LFib S)).app _ (ComposableArrows.mk₀ Y)),
      Nonempty e.InvStruct := by
  let T : ObjectProperty (SSet.LFib S) := ⊤
  have hT := (SSet.LFib.isLocalizationAt_ofNerve (Q := T) fun _ _ _ _ => Iff.rfl).1
    (ComposableArrows.mk₁ (ObjectProperty.homMk f : (⟨X, trivial⟩ : T.FullSubcategory) ⟶
      ⟨Y, trivial⟩)) hf
  obtain ⟨I⟩ := hT
  let E := (nerve.edgeMk f).map (CoherentNerve.ofNerve (SSet.LFib S))
  refine ⟨E, ⟨(I.map (CoherentNerve.mapOfEnriched (SSet.LFib.inclusion T))).ofEq ?_⟩⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (CoherentNerve.ofNerve_comp_mapOfEnriched (SSet.LFib.inclusion T)) (op ⦋1⦌))
    (ComposableArrows.mk₁ (ObjectProperty.homMk f : (⟨X, trivial⟩ : T.FullSubcategory) ⟶
      ⟨Y, trivial⟩))
  refine h.trans (congrArg ((CoherentNerve.ofNerve (SSet.LFib S)).app (op ⦋1⦌)) ?_)
  exact ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The vertices of a property of left fibrations that is read off their vertices. -/
theorem nerveVertices_preimage {S : SSet.{u}} (Q : Set ((SSet.LFib.nerve S) _⦋0⦌)) :
    SSet.LFib.nerveVertices (fun X : SSet.LFib S =>
      (CoherentNerve.ofNerve (SSet.LFib S)).app (op ⦋0⦌) (ComposableArrows.mk₀ X) ∈ Q) = Q := by
  refine Set.ext fun v => ?_
  change (CoherentNerve.ofNerve (SSet.LFib S)).app _ _ ∈ Q ↔ v ∈ Q
  conv_rhs => rw [CoherentNerve.eq_vertexOf_obj v]
  exact Iff.rfl

/-- **Strict product-preserving diagrams rectify animated algebras**: animated algebras are their
localisation at the pointwise homotopy equivalences. -/
theorem isLocalizationAt_toAnimated :
    SSet.IsLocalizationAt (nerveEdges (ProductDiagram.weakEquivalences k))
      (ProductDiagram.toAnimated k) := by
  obtain ⟨Φ, hΦ, hnat⟩ := exists_straightening_diagramsToSpaces (PolynomialAlgebraCat k)
  have : SSet.infinityCategoryOfSpaces.{u}.Quasicategory :=
    SSet.quasicategory_infinityCategoryOfSpaces
  have : (leftFibrationCategory (nerve (AsSmall.{u} (PolynomialAlgebraCat k)ᵒᵖ))).Quasicategory :=
    hΦ.2.1
  have : SSet.Quasicategory (SSet.LFib.nerve (nerve (AsSmall.{u} (PolynomialAlgebraCat k)ᵒᵖ))) :=
    SSet.LFib.quasicategory_nerve _
  have hnat' := areNaturallyEquivalent_of_natEquiv hnat
  obtain ⟨Q, hQc, hQiff, hloc⟩ := exists_isLocalizationAt_fullSubcomplex_of_isEquivalence
    (Y := nerve (ProductDiagram k)) hΦ
    (P := {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)})
    (isProductPreservingAlgebra_of_invertible k)
  let P : ObjectProperty (SSet.LFib (nerve (AsSmall.{u} (PolynomialAlgebraCat k)ᵒᵖ))) := fun X =>
    (CoherentNerve.ofNerve (SSet.LFib _)).app (op ⦋0⦌) (ComposableArrows.mk₀ X) ∈ Q
  have hP : ∀ ⦃X Y⦄ (f : X ⟶ Y), SSet.LFib.fibrewiseWeakEquivalences _ f → (P X ↔ P Y) :=
    fun X Y f hf => by
    obtain ⟨e, ⟨J⟩⟩ := exists_invertible_edge_of_fibrewise f hf
    exact ⟨hQc e J, hQc J.inv J.invStructInv⟩
  have hiff : ∀ G : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u},
      IsProductPreservingAlgebra k (spacesOfFunctor G) ↔
        P ((diagramsToLFib (𝟙 _)).obj ((smallDiagrams _).obj G)) := fun G => by
    obtain ⟨e, he⟩ := hnat'.exists_edge (ComposableArrows.mk₀ G)
    obtain ⟨J⟩ := he.nonempty_invStruct
    have hx : SSet.homOfVertex ((curry (diagramsToSpaces (PolynomialAlgebraCat k))).app _
        (ComposableArrows.mk₀ G)) = spacesOfFunctor G :=
      (homOfVertex_curry (diagramsToSpaces _) _).trans (diagramsToSpaces_const _ G)
    have hv : (nerveMap (smallDiagrams (PolynomialAlgebraCat k) ⋙ diagramsToLFib (𝟙 _))).app
        (op ⦋0⦌) (ComposableArrows.mk₀ G) =
          ComposableArrows.mk₀ ((diagramsToLFib (𝟙 _)).obj ((smallDiagrams _).obj G)) :=
      ComposableArrows.ext₀ rfl
    rw [← hx]
    change _ ↔ (CoherentNerve.ofNerve (SSet.LFib _)).app _ _ ∈ Q
    rw [← hv]
    exact ⟨fun h => hQc e J ((hQiff _).2 h), fun h => (hQiff _).1 (hQc J.inv J.invStructInv h)⟩
  let R : ProductDiagram k ⥤ (DiagramRectification.sectionsIn P).FullSubcategory :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ smallDiagrams _) fun G => (hiff G.obj).1 G.property
  let R' : (DiagramRectification.sectionsIn P).FullSubcategory ⥤ ProductDiagram k :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj AsSmall.up)
      fun F => (hiff (AsSmall.up ⋙ F.obj)).2 F.property
  have := SSet.LFib.quasicategory_nerve_fullSubcategory P
  have : SSet.Quasicategory (SSet.fullSubcomplex
      (SSet.LFib.nerve (nerve (AsSmall.{u} (PolynomialAlgebraCat k)ᵒᵖ)))
      (SSet.LFib.nerveVertices P) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fullSubcomplex (X := SSet.LFib.nerve _) (SSet.LFib.nerveVertices P)
  have h₁ := DiagramRectification.isLocalizationAt_nerveMap_restrictSections hP
    (isLocalizationAt_comp_of_isEquivalence
    (SSet.LFib.isLocalizationAt_ofNerve hP)
    (isEquivalence_of_isIso (SSet.LFib.toFullSubcomplex P)))
  have h₂ := isLocalizationAt_nerveMap_comp_of_zigzag
    (T := ProductDiagram.weakEquivalences k) h₁ R R'
    (fun _ _ f hf a => hf (AsSmall.down.obj a)) (fun _ _ f hf a => hf (AsSmall.up.obj a))
    (MA := 𝟭 _) (𝟙 _) (𝟙 _) (fun G a => isHomotopyEquivalence_of_isIso (𝟙 _))
    (fun G a => isHomotopyEquivalence_of_isIso (𝟙 _))
    (MB := 𝟭 _) (𝟙 _) (𝟙 _) (fun F a => isHomotopyEquivalence_of_isIso (𝟙 _))
    (fun F a => isHomotopyEquivalence_of_isIso (𝟙 _))
  have key : (nerveMap R ≫ nerveMap (DiagramRectification.restrictSections P) ≫
      CoherentNerve.ofNerve _ ≫ SSet.LFib.toFullSubcomplex P) ≫
        (SSet.fullSubcomplex (SSet.LFib.nerve _) (SSet.LFib.nerveVertices P)).ι =
        nerveMap (ObjectProperty.ι _) ≫
          nerveMap (smallDiagrams _ ⋙ diagramsToLFib (𝟙 _)) ≫
            CoherentNerve.ofNerve (SSet.LFib _) := by
    rfl
  revert h₂ key
  generalize nerveMap R ≫ nerveMap (DiagramRectification.restrictSections P) ≫
      CoherentNerve.ofNerve _ ≫ SSet.LFib.toFullSubcomplex P = h
  revert h
  rw [show SSet.LFib.nerveVertices P = Q from nerveVertices_preimage Q]
  intro h h₂ key
  refine hloc (ProductDiagram.toAnimated k) h h₂ ?_
  refine Eq.subst (motive := fun g => AreNaturallyEquivalent _ g) key.symm ?_
  have e : ProductDiagram.toAnimated k ≫ (InfinityCat.fullSubcomplex _ _).ι =
      nerveMap (ObjectProperty.ι _) ≫ curry (diagramsToSpaces (PolynomialAlgebraCat k)) :=
    SSet.Subcomplex.lift_ι _ _
  refine Eq.subst (motive := fun g => AreNaturallyEquivalent g _)
    (((congrArg (· ≫ Φ) e).trans (Category.assoc _ _ _)).symm.trans (Category.assoc _ _ _)) ?_
  exact hnat'.comp_left _

end DerivedGeometry
