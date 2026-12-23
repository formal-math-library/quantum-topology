/-
Tests of the associativity of pairings.
-/
import Canon.LanglandsSatake.PairingAssociativity
import Canon.Lemmas.LanglandsSatake.Convolution.AssociatedOfComparisons
import Canon.Lemmas.LanglandsSatake.ExternalProduct.AssociativityComparisons
import Canon.Lemmas.LanglandsSatake.Fibre.AssociatedEquation
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.ComparisonMaps
import Mathlib.Data.Rat.Defs

/-!
# Tests of the associativity of pairings

Changing the signs of the product on one side and of the map along which two pairs are associated
keeps them associated: the defining equation is linear in each of them.  Identities as
multiplications, with the comparisons of identities and the associator of external products as
classes, are associated along the identity; for non-zero functions on three points they are not
associated along zero, nor along the opposite of the identity.  The comparisons in the definition
are unique, so associated pairs meet their equation with any others, in every degree: associated
with a zero product, a class of any degree is killed by the third module.  For the external products
of D-modules on smooth schemes the comparisons are isomorphisms, and association is one equation.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace LanglandsSatake.PairingAssociativityTests

attribute [local instance] SheafOfModules.hasExt smooth_prod

variable {k : Type u} [Field k]
  (ext : ∀ X Y : Over (Spec (CommRingCat.of k)), SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤ SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))
  [∀ X Y (M : SheafOfModules.{u} (differentialOperatorSheaf X)), ((ext X Y).obj M).Additive]
  [∀ X Y (N : SheafOfModules.{u} (differentialOperatorSheaf Y)), ((ext X Y).flip.obj N).Additive]
  (pair : ∀ (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom] (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (N : SheafOfModules.{u} (differentialOperatorSheaf Y)),
    DModulePairing (prod.fst : X ⨯ Y ⟶ X) prod.snd M N (((ext X Y).obj M).obj N))
  {P Q R U V W : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom] [Smooth U.hom] [Smooth V.hom]
  [Smooth (P ⨯ Q).hom] [Smooth (Q ⨯ R).hom]
  (μPQ : P ⨯ Q ⟶ U) (μUR : U ⨯ R ⟶ W) (μQR : Q ⨯ R ⟶ V) (μPV : P ⨯ V ⟶ W)
  (hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV =
    prod.map μPQ (𝟙 R) ≫ μUR)
  {MP : SheafOfModules.{u} (differentialOperatorSheaf P)} {MQ : SheafOfModules.{u} (differentialOperatorSheaf Q)} {MR : SheafOfModules.{u} (differentialOperatorSheaf R)} {MU : SheafOfModules.{u} (differentialOperatorSheaf U)} {MV : SheafOfModules.{u} (differentialOperatorSheaf V)} {MW MW' : SheafOfModules.{u} (differentialOperatorSheaf W)}

/-- A family of classes with the opposite sign. -/
theorem gradedMap_neg {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C] {D : Type*}
    [Category* D] [Abelian D] [HasExt.{u} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {A B : C} (x : ∀ i, Abelian.Ext A B i) :
    gradedMap F (-x) = -gradedMap F x :=
  funext fun n => map_neg (F.mapExtAddHom A B n) (x n)

/-- A product with an invertible map that is equal to a product with zero vanishes. -/
theorem eq_zero_of_gradedComp_moved {C C' D D' : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    [Category* C'] [Abelian C'] [HasExt.{u} C'] [Category* D] [Abelian D] [HasExt.{u} D]
    [Category* D'] [Abelian D'] [HasExt.{u} D'] (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (F' : C' ⥤ D') [F'.Additive] [PreservesFiniteLimits F']
    [PreservesFiniteColimits F'] (T : D' ⥤ D) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] {A B : C} {A' B' : C'} {Z Y Y' : D} {Z' : D'} {y : A ⟶ B}
    {γ : Z ⟶ G.obj A} {θ : G.obj B ⟶ Y} [IsIso (γ ≫ G.map y ≫ θ)]
    {z : ∀ i, Abelian.Ext Y Y' i} {δ : Z ⟶ T.obj Z'} {w : ∀ i, Abelian.Ext Z' (F'.obj A') i}
    {a : T.obj (F'.obj B') ⟶ Y'}
    (e : gradedComp (gradedPre γ (gradedPost (gradedMap G (gradedOf y)) θ)) z =
      gradedPre δ (gradedPost (gradedMap T (gradedComp w (gradedMap F' 0))) a)) :
    z = 0 := by
  have h0 : gradedMap F' (0 : ∀ i, Abelian.Ext A' B' i) = 0 :=
    funext fun n => map_zero (F'.mapExtAddHom A' B' n)
  have hw : gradedComp w (0 : ∀ i, Abelian.Ext (F'.obj A') (F'.obj B') i) = 0 := by
    funext n
    simp [gradedComp]
  have hT : gradedMap T (0 : ∀ i, Abelian.Ext Z' (F'.obj B') i) = 0 :=
    funext fun n => map_zero (T.mapExtAddHom Z' (F'.obj B') n)
  rw [h0, hw, hT, gradedPre_gradedPost_gradedOf_moved, gradedOf_gradedComp] at e
  funext n
  have e' := congrArg (gradedPre (inv (γ ≫ G.map y ≫ θ))) e
  rw [gradedPre_gradedPre, IsIso.inv_hom_id, gradedPre_id] at e'
  rw [e']
  simp [gradedPre, gradedPost]

/-- A composite made invertible by an invertible map after it is invertible. -/
theorem isIso_comp_comp_of_isIso_comp {C : Type*} [Category* C] {A B D E H : C} (f : A ⟶ B)
    (g : B ⟶ D) (h : D ⟶ E) (p : E ⟶ H) [IsIso p] (hi : IsIso (f ≫ g ≫ h ≫ p)) :
    IsIso (f ≫ g ≫ h) := by
  have : IsIso ((f ≫ g ≫ h) ≫ p) := by simpa only [Category.assoc] using hi
  exact IsIso.of_isIso_comp_right (f ≫ g ≫ h) p

/-- Associated pairs stay associated when the second class and the map change sign. -/
theorem neg {x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((ext P Q).obj MP).obj MQ) i}
    {y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((ext U R).obj MU).obj MR) i}
    {x' : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV) (((ext Q R).obj MQ).obj MR) i}
    {y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW') (((ext P V).obj MP).obj MV) i}
    {α : MW ⟶ MW'}
    (h : IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ x y x' y' α) :
    IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ x (-y) x' y' (-α) := by
  obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, θ, θ', γ, γ', γT, a, hθ, hθ', hγ, hγ', hT, ha,
    e⟩ := h
  refine ⟨i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, θ, θ', γ, γ', γT, a, hθ, hθ', hγ, hγ', hT, ha,
    funext fun n => ?_⟩
  have e' := congrFun e n
  simp only [gradedComp, gradedPre, gradedPost, gradedMap_neg, Pi.neg_apply,
    Abelian.Ext.neg_comp, Abelian.Ext.comp_neg, Finset.sum_neg_distrib, Functor.map_neg,
    Preadditive.neg_comp, Abelian.Ext.mk₀_neg] at e' ⊢
  rw [e']

section Maps

variable {ext pair μPQ μUR μQR μPV hμ}
  [PreservesFiniteLimits ((ext (P ⨯ Q) R).flip.obj MR)]
  [PreservesFiniteColimits ((ext (P ⨯ Q) R).flip.obj MR)]
  [PreservesFiniteLimits ((ext P (Q ⨯ R)).obj MP)]
  [PreservesFiniteColimits ((ext P (Q ⨯ R)).obj MP)]
  [PreservesFiniteLimits (modulePullback (prod.map μPQ (𝟙 R)))]
  [PreservesFiniteColimits (modulePullback (prod.map μPQ (𝟙 R)))]
  [PreservesFiniteLimits (modulePullback (prod.map (𝟙 P) μQR))]
  [PreservesFiniteColimits (modulePullback (prod.map (𝟙 P) μQR))]
  [PreservesFiniteLimits (modulePullback (prod.associator P Q R).hom)]
  [PreservesFiniteColimits (modulePullback (prod.associator P Q R).hom)]
  {x : (modulePullback μPQ).obj MU ⟶ ((ext P Q).obj MP).obj MQ}
  {y : (modulePullback μUR).obj MW ⟶ ((ext U R).obj MU).obj MR}
  {x' : (modulePullback μQR).obj MV ⟶ ((ext Q R).obj MQ).obj MR}
  {y' : (modulePullback μPV).obj MW' ⟶ ((ext P V).obj MP).obj MV}
  {α : MW ⟶ MW'}
  {θ : (modulePullback (prod.map μPQ (𝟙 R))).obj (((ext U R).obj MU).obj MR) ⟶
    ((ext (P ⨯ Q) R).flip.obj MR).obj ((modulePullback μPQ).obj MU)}
  (hθ : IsPairingPullback (prod.map μPQ (𝟙 R)) (pair U R MU MR)
    (pair (P ⨯ Q) R ((modulePullback μPQ).obj MU) MR)
    (fun _ => transferUnitOn μPQ MU le_rfl)
    (fun O => restrictDSection MR (le_of_eq rfl : (𝟙 R : R ⟶ R).left ⁻¹ᵁ O ≤ O)) θ)
  {θ' : (modulePullback (prod.map (𝟙 P) μQR)).obj (((ext P V).obj MP).obj MV) ⟶
    ((ext P (Q ⨯ R)).obj MP).obj ((modulePullback μQR).obj MV)}
  (hθ' : IsPairingPullback (prod.map (𝟙 P) μQR) (pair P V MP MV)
    (pair P (Q ⨯ R) MP ((modulePullback μQR).obj MV))
    (fun O => restrictDSection MP (le_of_eq rfl : (𝟙 P : P ⟶ P).left ⁻¹ᵁ O ≤ O))
    (fun _ => transferUnitOn μQR MV le_rfl) θ')
  {γ : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW ⟶
    (modulePullback (prod.map μPQ (𝟙 R))).obj ((modulePullback μUR).obj MW)}
  (hγ : IsPullbackComposition (rfl : prod.map μPQ (𝟙 R) ≫ μUR = _) MW γ)
  {γ' : (modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW' ⟶
    (modulePullback (prod.map (𝟙 P) μQR)).obj ((modulePullback μPV).obj MW')}
  (hγ' : IsPullbackComposition (rfl : prod.map (𝟙 P) μQR ≫ μPV = _) MW' γ')
  {γT : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW' ⟶
    (modulePullback (prod.associator P Q R).hom).obj
      ((modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW')}
  (hγT : IsPullbackComposition hμ MW' γT)
  {a : (modulePullback (prod.associator P Q R).hom).obj
      (((ext P (Q ⨯ R)).obj MP).obj (((ext Q R).obj MQ).obj MR)) ⟶
    ((ext (P ⨯ Q) R).flip.obj MR).obj (((ext P Q).obj MP).obj MQ)}
  (ha : IsPairingAssociator (prod.associator P Q R).hom (pair P Q MP MQ)
    (pair (P ⨯ Q) R (((ext P Q).obj MP).obj MQ) MR) (pair Q R MQ MR)
    (pair P (Q ⨯ R) MP (((ext Q R).obj MQ).obj MR)) a)

include hθ hθ' hγ hγ' hγT ha

/-- Pairs of maps whose composites on the threefold product agree are associated. -/
theorem isAssociatedPairings_gradedOf
    (e : γ ≫ (modulePullback (prod.map μPQ (𝟙 R))).map y ≫ θ ≫
        ((ext (P ⨯ Q) R).flip.obj MR).map x =
      (modulePullback _).map α ≫ γT ≫ (modulePullback (prod.associator P Q R).hom).map
        (γ' ≫ (modulePullback (prod.map (𝟙 P) μQR)).map y' ≫ θ' ≫
          ((ext P (Q ⨯ R)).obj MP).map x') ≫ a) :
    IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ (gradedOf x) (gradedOf y) (gradedOf x')
      (gradedOf y') α := by
  refine isAssociatedPairings_of_comparisons rfl rfl rfl hθ hθ' hγ hγ' hγT ha ?_
  exact (gradedComp_gradedOf_moved _ _ y x γ θ).trans ((congrArg gradedOf e).trans
    ((congrArg (fun z => gradedPre _ (gradedPost (gradedMap _ z) a))
      (gradedComp_gradedOf_moved _ _ y' x' γ' θ')).trans
        ((gradedPre_gradedPost_gradedOf_moved _ _ _ a).trans
          (congrArg gradedOf (Category.assoc _ _ _)))).symm)

variable [CharZero k] [Smooth W.hom] [Smooth (U ⨯ R).hom] [Smooth (P ⨯ V).hom]
  [Smooth (P ⨯ (Q ⨯ R)).hom]

/-- Associated pairs of maps have agreeing composites, by any comparisons. -/
theorem eq_of_isAssociatedPairings_gradedOf
    (h : IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ (gradedOf x) (gradedOf y) (gradedOf x')
      (gradedOf y') α)
    (hUR : IsGeneratedBy (((ext U R).obj MU).obj MR)
      (pairingSections (pair U R MU MR) Set.univ Set.univ))
    (hPV : IsGeneratedBy (((ext P V).obj MP).obj MV)
      (pairingSections (pair P V MP MV) Set.univ Set.univ))
    (hQR : IsGeneratedBy (((ext Q R).obj MQ).obj MR)
      (pairingSections (pair Q R MQ MR) Set.univ Set.univ))
    (hPQR : IsGeneratedBy (((ext P (Q ⨯ R)).obj MP).obj (((ext Q R).obj MQ).obj MR))
      (pairingSections (pair P (Q ⨯ R) MP (((ext Q R).obj MQ).obj MR)) Set.univ Set.univ)) :
    γ ≫ (modulePullback (prod.map μPQ (𝟙 R))).map y ≫ θ ≫
        ((ext (P ⨯ Q) R).flip.obj MR).map x =
      (modulePullback _).map α ≫ γT ≫ (modulePullback (prod.associator P Q R).hom).map
        (γ' ≫ (modulePullback (prod.map (𝟙 P) μQR)).map y' ≫ θ' ≫
          ((ext P (Q ⨯ R)).obj MP).map x') ≫ a := by
  have e := h.equation hUR hPV hQR hPQR hθ hθ' hγ hγ' hγT ha
  exact (eq_of_gradedComp_gradedOf_moved _ _ _ _ _ e).trans (Category.assoc _ _ _)

/-- An invertible product associated with a zero one annihilates the first pair in every degree. -/
theorem gradedMap_eq_zero_of_isAssociatedPairings [IsIso (γ ≫
      (modulePullback (prod.map μPQ (𝟙 R))).map y ≫ θ)]
    {x₁ : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((ext P Q).obj MP).obj MQ) i}
    (h : IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ x₁ (gradedOf y) 0 (gradedOf y') α)
    (hUR : IsGeneratedBy (((ext U R).obj MU).obj MR)
      (pairingSections (pair U R MU MR) Set.univ Set.univ))
    (hPV : IsGeneratedBy (((ext P V).obj MP).obj MV)
      (pairingSections (pair P V MP MV) Set.univ Set.univ))
    (hQR : IsGeneratedBy (((ext Q R).obj MQ).obj MR)
      (pairingSections (pair Q R MQ MR) Set.univ Set.univ))
    (hPQR : IsGeneratedBy (((ext P (Q ⨯ R)).obj MP).obj (((ext Q R).obj MQ).obj MR))
      (pairingSections (pair P (Q ⨯ R) MP (((ext Q R).obj MQ).obj MR)) Set.univ Set.univ)) :
    gradedMap ((ext (P ⨯ Q) R).flip.obj MR) x₁ = 0 :=
  eq_zero_of_gradedComp_moved _ _ _ (h.equation hUR hPV hQR hPQR hθ hθ' hγ hγ' hγT ha)

end Maps

section Canonical

variable {k : Type u} [Field k] [CharZero k] {P Q R U V W : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom] [Smooth U.hom] [Smooth V.hom] [Smooth W.hom]
  {μPQ : P ⨯ Q ⟶ U} {μUR : U ⨯ R ⟶ W} {μQR : Q ⨯ R ⟶ V} {μPV : P ⨯ V ⟶ W}
  {hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV =
    prod.map μPQ (𝟙 R) ≫ μUR}
  {MP : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {MQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {MR : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {MU : SheafOfModules.{u} (differentialOperatorSheaf U)}
  {MV : SheafOfModules.{u} (differentialOperatorSheaf V)}
  {MW MW' : SheafOfModules.{u} (differentialOperatorSheaf W)}

/-- **The comparison maps are isomorphisms and no choice.**  For the external products of D-modules
on smooth schemes there are isomorphisms with the values of the definition, no other maps have these
values, and pairs of families are associated exactly when their composites, formed with these
isomorphisms, agree on the threefold product. -/
theorem exists_isAssociatedPairings_iff
    [PreservesFiniteLimits (modulePullback (prod.map μPQ (𝟙 R)))]
    [PreservesFiniteColimits (modulePullback (prod.map μPQ (𝟙 R)))]
    [PreservesFiniteLimits (modulePullback (prod.map (𝟙 P) μQR))]
    [PreservesFiniteColimits (modulePullback (prod.map (𝟙 P) μQR))]
    [PreservesFiniteLimits (modulePullback (prod.associator P Q R).hom)]
    [PreservesFiniteColimits (modulePullback (prod.associator P Q R).hom)] :
    ∃ (θ : (modulePullback (prod.map μPQ (𝟙 R))).obj (((externalProduct U R).obj MU).obj MR) ≅
        ((externalProduct (P ⨯ Q) R).flip.obj MR).obj ((modulePullback μPQ).obj MU))
      (θ' : (modulePullback (prod.map (𝟙 P) μQR)).obj (((externalProduct P V).obj MP).obj MV) ≅
        ((externalProduct P (Q ⨯ R)).obj MP).obj ((modulePullback μQR).obj MV))
      (γ : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW ≅
        (modulePullback (prod.map μPQ (𝟙 R))).obj ((modulePullback μUR).obj MW))
      (γ' : (modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW' ≅
        (modulePullback (prod.map (𝟙 P) μQR)).obj ((modulePullback μPV).obj MW'))
      (γT : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW' ≅
        (modulePullback (prod.associator P Q R).hom).obj
          ((modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW'))
      (a : (modulePullback (prod.associator P Q R).hom).obj
          (((externalProduct P (Q ⨯ R)).obj MP).obj (((externalProduct Q R).obj MQ).obj MR)) ≅
        ((externalProduct (P ⨯ Q) R).flip.obj MR).obj (((externalProduct P Q).obj MP).obj MQ)),
      (∀ f, IsPairingPullback (prod.map μPQ (𝟙 R)) (externalPairing U R MU MR)
        (externalPairing (P ⨯ Q) R ((modulePullback μPQ).obj MU) MR)
        (fun _ => transferUnitOn μPQ MU le_rfl)
        (fun O => restrictDSection MR (le_of_eq rfl : (𝟙 R : R ⟶ R).left ⁻¹ᵁ O ≤ O)) f ↔
          f = θ.hom) ∧
      (∀ f, IsPairingPullback (prod.map (𝟙 P) μQR) (externalPairing P V MP MV)
        (externalPairing P (Q ⨯ R) MP ((modulePullback μQR).obj MV))
        (fun O => restrictDSection MP (le_of_eq rfl : (𝟙 P : P ⟶ P).left ⁻¹ᵁ O ≤ O))
        (fun _ => transferUnitOn μQR MV le_rfl) f ↔ f = θ'.hom) ∧
      (∀ f, IsPullbackComposition (rfl : prod.map μPQ (𝟙 R) ≫ μUR = _) MW f ↔ f = γ.hom) ∧
      (∀ f, IsPullbackComposition (rfl : prod.map (𝟙 P) μQR ≫ μPV = _) MW' f ↔ f = γ'.hom) ∧
      (∀ f, IsPullbackComposition hμ MW' f ↔ f = γT.hom) ∧
      (∀ f, IsPairingAssociator (prod.associator P Q R).hom (externalPairing P Q MP MQ)
        (externalPairing (P ⨯ Q) R (((externalProduct P Q).obj MP).obj MQ) MR)
        (externalPairing Q R MQ MR)
        (externalPairing P (Q ⨯ R) MP (((externalProduct Q R).obj MQ).obj MR)) f ↔ f = a.hom) ∧
      ∀ (x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU)
          (((externalProduct P Q).obj MP).obj MQ) i)
        (y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW)
          (((externalProduct U R).obj MU).obj MR) i)
        (x' : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV)
          (((externalProduct Q R).obj MQ).obj MR) i)
        (y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW')
          (((externalProduct P V).obj MP).obj MV) i) (α : MW ⟶ MW'),
        IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
            x y x' y' α ↔
          gradedComp (gradedPre γ.hom
              (gradedPost (gradedMap (modulePullback (prod.map μPQ (𝟙 R))) y) θ.hom))
              (gradedMap ((externalProduct (P ⨯ Q) R).flip.obj MR) x) =
            gradedPre ((modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).map α ≫ γT.hom)
              (gradedPost (gradedMap (modulePullback (prod.associator P Q R).hom)
                (gradedComp (gradedPre γ'.hom (gradedPost (gradedMap
                  (modulePullback (prod.map (𝟙 P) μQR)) y') θ'.hom))
                    (gradedMap ((externalProduct P (Q ⨯ R)).obj MP) x'))) a.hom) := by
  have h1 := SatakeTheory.existsUnique_isPairingPullback_left MU MR μPQ
  have h2 := SatakeTheory.existsUnique_isPairingPullback_right MP MV μQR
  have h3 := SatakeTheory.existsUnique_isPullbackComposition
    (rfl : prod.map μPQ (𝟙 R) ≫ μUR = _) MW
  have h4 := SatakeTheory.existsUnique_isPullbackComposition
    (rfl : prod.map (𝟙 P) μQR ≫ μPV = _) MW'
  have h5 := SatakeTheory.existsUnique_isPullbackComposition hμ MW'
  have h6 := SatakeTheory.existsUnique_isPairingAssociator MP MQ MR
  have i1 := SatakeTheory.isIso_of_isPairingPullback_left (Exists.choose_spec h1).1
  have i2 := SatakeTheory.isIso_of_isPairingPullback_right (Exists.choose_spec h2).1
  have i3 := SatakeTheory.isIso_of_isPullbackComposition _ _ (Exists.choose_spec h3).1
  have i4 := SatakeTheory.isIso_of_isPullbackComposition _ _ (Exists.choose_spec h4).1
  have i5 := SatakeTheory.isIso_of_isPullbackComposition _ _ (Exists.choose_spec h5).1
  have i6 := SatakeTheory.isIso_of_isPairingAssociator (Exists.choose_spec h6).1
  exact ⟨asIso (Exists.choose h1), asIso (Exists.choose h2), asIso (Exists.choose h3),
    asIso (Exists.choose h4), asIso (Exists.choose h5), asIso (Exists.choose h6),
    fun f => ⟨(Exists.choose_spec h1).2 f, fun h => h ▸ (Exists.choose_spec h1).1⟩,
    fun f => ⟨(Exists.choose_spec h2).2 f, fun h => h ▸ (Exists.choose_spec h2).1⟩,
    fun f => ⟨(Exists.choose_spec h3).2 f, fun h => h ▸ (Exists.choose_spec h3).1⟩,
    fun f => ⟨(Exists.choose_spec h4).2 f, fun h => h ▸ (Exists.choose_spec h4).1⟩,
    fun f => ⟨(Exists.choose_spec h5).2 f, fun h => h ▸ (Exists.choose_spec h5).1⟩,
    fun f => ⟨(Exists.choose_spec h6).2 f, fun h => h ▸ (Exists.choose_spec h6).1⟩,
    fun x y x' y' α => SatakeTheory.isAssociatedPairings_iff (Exists.choose_spec h1).1
      (Exists.choose_spec h2).1 (Exists.choose_spec h3).1 (Exists.choose_spec h4).1
      (Exists.choose_spec h5).1 (Exists.choose_spec h6).1⟩

end Canonical

section Example

variable {k : Type u} [Field k] [CharZero k] (P Q R : Over (Spec (CommRingCat.of k)))
  [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom]
  (MP : SheafOfModules.{u} (differentialOperatorSheaf P))
  (MQ : SheafOfModules.{u} (differentialOperatorSheaf Q))
  (MR : SheafOfModules.{u} (differentialOperatorSheaf R))

-- the external products of the threefold product are dear to unify
set_option maxHeartbeats 800000 in
/-- On a threefold product, with identities and the associativity as multiplications, the classes
of the comparisons of identities and of the associator of external products are associated. -/
theorem isAssociatedPairings_associator :
    IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) (𝟙 (P ⨯ Q))
      (prod.associator P Q R).hom (𝟙 (Q ⨯ R)) (𝟙 (P ⨯ (Q ⨯ R))) (associator_comp_map_id P Q R)
      (MP := MP) (MQ := MQ) (MR := MR)
      (gradedOf ((transferPullbackIdIso (P ⨯ Q)).hom.app (((externalProduct P Q).obj MP).obj MQ)))
      (gradedOf (externalProductAssociator P Q R MP MQ MR).hom)
      (gradedOf ((transferPullbackIdIso (Q ⨯ R)).hom.app (((externalProduct Q R).obj MQ).obj MR)))
      (gradedOf ((transferPullbackIdIso (P ⨯ (Q ⨯ R))).hom.app
        (((externalProduct P (Q ⨯ R)).obj MP).obj (((externalProduct Q R).obj MQ).obj MR))))
      (𝟙 _) := by
  obtain ⟨θ, θ', γ, γ', γT, hθ, hθ', hγ, hγ', hγT, e, -⟩ :=
    exists_associativityComparisons P Q R MP MQ MR
  obtain ⟨_, _⟩ :=
    preservesFiniteLimitsColimits_modulePullback_of_isIso (prod.map (𝟙 (P ⨯ Q)) (𝟙 R))
  obtain ⟨_, _⟩ :=
    preservesFiniteLimitsColimits_modulePullback_of_isIso (prod.map (𝟙 P) (𝟙 (Q ⨯ R)))
  obtain ⟨_, _⟩ :=
    preservesFiniteLimitsColimits_modulePullback_of_isIso (prod.associator P Q R).hom
  refine isAssociatedPairings_gradedOf hθ hθ' hγ hγ' hγT
    (isPairingAssociator_externalProductAssociator P Q R MP MQ MR) ?_
  exact e.trans ((congrArg (fun z => z ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.id_comp _)).symm

variable {P Q R MP MQ MR}

-- the external products of the threefold product are dear to unify
set_option maxHeartbeats 800000 in
/-- When these classes are associated along `α`, an invertible map is `α` followed by itself. -/
theorem exists_isIso_eq_map_comp
    {α : (((externalProduct P (Q ⨯ R)).obj MP).obj (((externalProduct Q R).obj MQ).obj MR)) ⟶ _}
    (h : IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) (𝟙 (P ⨯ Q))
      (prod.associator P Q R).hom (𝟙 (Q ⨯ R)) (𝟙 (P ⨯ (Q ⨯ R))) (associator_comp_map_id P Q R)
      (MP := MP) (MQ := MQ) (MR := MR)
      (gradedOf ((transferPullbackIdIso (P ⨯ Q)).hom.app (((externalProduct P Q).obj MP).obj MQ)))
      (gradedOf (externalProductAssociator P Q R MP MQ MR).hom)
      (gradedOf ((transferPullbackIdIso (Q ⨯ R)).hom.app (((externalProduct Q R).obj MQ).obj MR)))
      (gradedOf ((transferPullbackIdIso (P ⨯ (Q ⨯ R))).hom.app
        (((externalProduct P (Q ⨯ R)).obj MP).obj (((externalProduct Q R).obj MQ).obj MR))))
      α) :
    ∃ f : (modulePullback (prod.map (𝟙 (P ⨯ Q)) (𝟙 R) ≫ (prod.associator P Q R).hom)).obj
          (((externalProduct P (Q ⨯ R)).obj MP).obj (((externalProduct Q R).obj MQ).obj MR)) ⟶
        ((externalProduct (P ⨯ Q) R).obj (((externalProduct P Q).obj MP).obj MQ)).obj MR,
      IsIso f ∧ f = (modulePullback _).map α ≫ f := by
  obtain ⟨θ, θ', γ, γ', γT, hθ, hθ', hγ, hγ', hγT, e, hi⟩ :=
    exists_associativityComparisons P Q R MP MQ MR
  obtain ⟨_, _⟩ :=
    preservesFiniteLimitsColimits_modulePullback_of_isIso (prod.map (𝟙 (P ⨯ Q)) (𝟙 R))
  obtain ⟨_, _⟩ :=
    preservesFiniteLimitsColimits_modulePullback_of_isIso (prod.map (𝟙 P) (𝟙 (Q ⨯ R)))
  obtain ⟨_, _⟩ :=
    preservesFiniteLimitsColimits_modulePullback_of_isIso (prod.associator P Q R).hom
  have E := eq_of_isAssociatedPairings_gradedOf (ext := externalProduct)
    (pair := fun X Y => externalPairing X Y) (MP := MP) (MQ := MQ) (MR := MR)
    (μPQ := 𝟙 (P ⨯ Q)) (μUR := (prod.associator P Q R).hom) (μQR := 𝟙 (Q ⨯ R))
    (μPV := 𝟙 (P ⨯ (Q ⨯ R))) (hμ := associator_comp_map_id P Q R)
    (MU := ((externalProduct P Q).obj MP).obj MQ) (MV := ((externalProduct Q R).obj MQ).obj MR)
    (MW := ((externalProduct P (Q ⨯ R)).obj MP).obj (((externalProduct Q R).obj MQ).obj MR))
    (MW' := ((externalProduct P (Q ⨯ R)).obj MP).obj (((externalProduct Q R).obj MQ).obj MR))
    (α := α)
    hθ hθ' hγ hγ' hγT (isPairingAssociator_externalProductAssociator P Q R MP MQ MR) h
    (isGeneratedBy_externalPairing (P ⨯ Q) R _ MR)
    (isGeneratedBy_externalPairing P (Q ⨯ R) MP _) (isGeneratedBy_externalPairing Q R MQ MR)
    (isGeneratedBy_externalPairing P (Q ⨯ R) MP _)
  exact ⟨_, hi, E.trans (congrArg ((modulePullback _).map α ≫ ·) e.symm)⟩

-- the external products of the threefold product are dear to unify
set_option maxHeartbeats 800000 in
/-- With the associator and a zero family for `Q` and `R`, associated classes of every degree for
`P` and `Q` vanish once multiplied by `M_R`. -/
theorem gradedMap_eq_zero_of_isAssociatedPairings_associator
    {x : ∀ i, Abelian.Ext ((modulePullback (𝟙 (P ⨯ Q))).obj (((externalProduct P Q).obj MP).obj MQ))
      (((externalProduct P Q).obj MP).obj MQ) i}
    {α : (((externalProduct P (Q ⨯ R)).obj MP).obj (((externalProduct Q R).obj MQ).obj MR)) ⟶ _}
    (h : IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) (𝟙 (P ⨯ Q))
      (prod.associator P Q R).hom (𝟙 (Q ⨯ R)) (𝟙 (P ⨯ (Q ⨯ R))) (associator_comp_map_id P Q R)
      (MP := MP) (MQ := MQ) (MR := MR) (MV := ((externalProduct Q R).obj MQ).obj MR)
      x (gradedOf (externalProductAssociator P Q R MP MQ MR).hom) 0
      (gradedOf ((transferPullbackIdIso (P ⨯ (Q ⨯ R))).hom.app
        (((externalProduct P (Q ⨯ R)).obj MP).obj (((externalProduct Q R).obj MQ).obj MR))))
      α) :
    gradedMap ((externalProduct (P ⨯ Q) R).flip.obj MR) x = 0 := by
  obtain ⟨θ, θ', γ, γ', γT, hθ, hθ', hγ, hγ', hγT, -, hi⟩ :=
    exists_associativityComparisons P Q R MP MQ MR
  obtain ⟨_, _⟩ :=
    preservesFiniteLimitsColimits_modulePullback_of_isIso (prod.map (𝟙 (P ⨯ Q)) (𝟙 R))
  obtain ⟨_, _⟩ :=
    preservesFiniteLimitsColimits_modulePullback_of_isIso (prod.map (𝟙 P) (𝟙 (Q ⨯ R)))
  obtain ⟨_, _⟩ :=
    preservesFiniteLimitsColimits_modulePullback_of_isIso (prod.associator P Q R).hom
  have := isIso_comp_comp_of_isIso_comp γ _ θ
    (((externalProduct (P ⨯ Q) R).flip.obj MR).map
      ((transferPullbackIdIso (P ⨯ Q)).hom.app (((externalProduct P Q).obj MP).obj MQ))) hi
  exact gradedMap_eq_zero_of_isAssociatedPairings (ext := externalProduct)
    (pair := fun X Y => externalPairing X Y) (MP := MP) (MQ := MQ) (MR := MR)
    (μPQ := 𝟙 (P ⨯ Q)) (μUR := (prod.associator P Q R).hom) (μQR := 𝟙 (Q ⨯ R))
    (μPV := 𝟙 (P ⨯ (Q ⨯ R))) (hμ := associator_comp_map_id P Q R)
    (MU := ((externalProduct P Q).obj MP).obj MQ) (MV := ((externalProduct Q R).obj MQ).obj MR)
    (MW := ((externalProduct P (Q ⨯ R)).obj MP).obj (((externalProduct Q R).obj MQ).obj MR))
    (MW' := ((externalProduct P (Q ⨯ R)).obj MP).obj (((externalProduct Q R).obj MQ).obj MR))
    hθ hθ' hγ hγ' hγT (isPairingAssociator_externalProductAssociator P Q R MP MQ MR) h
    (isGeneratedBy_externalPairing (P ⨯ Q) R _ MR)
    (isGeneratedBy_externalPairing P (Q ⨯ R) MP _) (isGeneratedBy_externalPairing Q R MQ MR)
    (isGeneratedBy_externalPairing P (Q ⨯ R) MP _)

/-- The functions of three points over `ℚ` are not associated along zero or along `-1`. -/
theorem not_isAssociatedPairings_point :
    let p : Over (Spec (CommRingCat.of ℚ)) := Over.mk (𝟙 _)
    haveI : Smooth p.hom := inferInstanceAs (Smooth (𝟙 (Spec (CommRingCat.of ℚ))))
    ∀ α : ((externalProduct p (p ⨯ p)).obj (structureModule p)).obj
        (((externalProduct p p).obj (structureModule p)).obj (structureModule p)) ⟶ _,
      α = 0 ∨ α = -𝟙 _ →
      ¬ IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) (𝟙 (p ⨯ p))
        (prod.associator p p p).hom (𝟙 (p ⨯ p)) (𝟙 (p ⨯ (p ⨯ p))) (associator_comp_map_id p p p)
        (MP := structureModule p) (MQ := structureModule p) (MR := structureModule p)
        (gradedOf ((transferPullbackIdIso (p ⨯ p)).hom.app _))
        (gradedOf (externalProductAssociator p p p _ _ _).hom)
        (gradedOf ((transferPullbackIdIso (p ⨯ p)).hom.app _))
        (gradedOf ((transferPullbackIdIso (p ⨯ (p ⨯ p))).hom.app _)) α := by
  intro p α hα h
  have : Smooth p.hom := inferInstanceAs (Smooth (𝟙 (Spec (CommRingCat.of ℚ))))
  obtain ⟨f, _, hf⟩ := exists_isIso_eq_map_comp h
  have : Nonempty ((p ⨯ p) ⨯ p).left :=
    ⟨(prod.lift (prod.lift (𝟙 p) (𝟙 p)) (𝟙 p)).left (IsLocalRing.closedPoint ℚ)⟩
  refine add_self_ne_zero_of_structureModule p p p f ?_
  rcases hα with rfl | rfl
  · rw [Functor.map_zero, zero_comp] at hf
    rw [hf, add_zero]
  · rw [Functor.map_neg, CategoryTheory.Functor.map_id, Preadditive.neg_comp,
      Category.id_comp] at hf
    exact eq_neg_iff_add_eq_zero.1 hf

end Example

end LanglandsSatake.PairingAssociativityTests

end
