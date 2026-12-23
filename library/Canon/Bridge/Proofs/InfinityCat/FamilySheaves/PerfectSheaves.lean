import Canon.Bridge.Proofs.InfinityCat.PerfectPushforward
import Canon.Bridge.Proofs.InfinityCat.PresentablyMonoidalOfColimits
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.InfinityCat.FamilySheaves.Colimits
import Canon.Lemmas.InfinityCat.InitialVertexSections
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.InfinityCat.Operators.UnitMap
import Canon.Lemmas.InfinityCat.Proofs.RightAdjointGenerators
import Canon.Lemmas.InfinityCat.Proofs.TensorColimitsOfCompatible
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree
import Canon.Lemmas.InfinityCat.Proofs.UniversalAlongTransports
import Canon.Lemmas.InfinityCat.Stable.GenerationOrthogonal
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Perfect sheaves of a family of modules

Over parameters with a strongly initial vertex the sheaves of a family of modules are its member
there, so they are compactly generated with dualisable compact objects.  Pullback out of sheaves
with this property satisfies the projection formula once a right adjoint preserves small colimits,
and it has a right adjoint as soon as the maps out of a unit of the target form small sets
(Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `InfinityCat.Operators.exists_adjunction_of_small_hom_unit`: right adjoints.
* `InfinityCat.FamilySheaves.IsModuleFamily.sheaves_perfect_of_isStronglyInitial`: the affine case.
* `InfinityCat.FamilySheaves.IsModuleFamily.satisfiesProjectionFormula_sheaves`: the formula.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

noncomputable section

namespace InfinityCat.Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u + 1}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f)

/-- An object is dualisable if its image under a symmetric monoidal functor that is an equivalence
of underlying infinity-categories is. -/
theorem isDualisable_of_isEquivalence_underlyingMap
    (h : InfinityCat.IsEquivalence (underlyingMap f hf.1))
    {x : (underlying C.proj : SSet.{u + 1}) _⦋0⦌}
    (hx : IsDualisable D.proj ((underlyingMap f hf.1).app _ x)) : IsDualisable C.proj x := by
  have := isEquivalence_colourMap hf h
  obtain ⟨y, ⟨e⟩⟩ := isDualisable_iff_exactPairing.1 hx
  let x' := (underlyingToColours C).obj (Truncated.HomotopyCategory.mk x)
  let y' := (colourMap hf).objPreimage y
  let i : (colourMap hf).obj x' ≅
      (underlyingToColours D).obj (Truncated.HomotopyCategory.mk ((underlyingMap f hf.1).app _ x)) :=
    (underlyingToColoursIso hf).app (Truncated.HomotopyCategory.mk x)
  let : ExactPairing ((colourMap hf).obj x') ((colourMap hf).obj y') :=
    @exactPairingCongrLeft _ _ _ _ _ _
      (@exactPairingCongrRight _ _ _ _ _ _ e ((colourMap hf).objObjPreimageIso y)) i
  exact isDualisable_iff_exactPairing.2 ⟨y', ⟨ExactPairing.ofFullyFaithful (colourMap hf) x' y'⟩⟩

/-- The maps out of a dualisable object form small sets if those out of a unit do. -/
theorem small_hom_of_isDualisable {z : (underlyingQCat D).obj _⦋0⦌} (hz : D.IsUnitObject z)
    (hsmall : ∀ d : (underlyingQCat D).obj _⦋0⦌, Small.{u} (hoObj z ⟶ hoObj d))
    {a : (underlyingQCat D).obj _⦋0⦌} (ha : IsDualisable D.proj a)
    (d : (underlyingQCat D).obj _⦋0⦌) : Small.{u} (hoObj a ⟶ hoObj d) := by
  let T := underlyingToColours D
  obtain ⟨i⟩ := nonempty_objColour_iso_unit hz
  obtain ⟨c, ⟨e⟩⟩ := isDualisable_iff_exactPairing.1 ha
  let V := T.objPreimage (T.obj (hoObj d) ⊗ c)
  obtain ⟨v, hv⟩ := Truncated.HomotopyCategory.mk_surjective
    (V := (truncation 2).obj (underlying D.proj : SSet.{u + 1})) V
  have := hsmall v
  have : Small.{u} (𝟙_ (Colours (isOperatorCategory_homotopyIndex D)) ⟶ T.obj (hoObj d) ⊗ c) :=
    small_map (β := hoObj z ⟶ hoObj v) ((Iso.homCongr i.symm
      ((T.objObjPreimageIso _).symm ≪≫ T.mapIso (eqToIso hv.symm))).trans
        (Functor.FullyFaithful.ofFullyFaithful T).homEquiv.symm)
  have : Small.{u} (T.obj (hoObj a) ⟶ T.obj (hoObj d)) :=
    small_map (((Iso.homCongr (λ_ _).symm (Iso.refl _)).trans
      (@tensorRightHomEquiv _ _ _ (𝟙_ _) (T.obj (hoObj a)) c (T.obj (hoObj d)) e)))
  exact small_map (Functor.FullyFaithful.ofFullyFaithful T).homEquiv

/-- A colimit-preserving symmetric monoidal functor out of a stable compactly generated
infinity-category with dualisable compact objects has a right adjoint as soon as the maps out of
a unit of the target form small sets. -/
theorem exists_adjunction_of_small_hom_unit (hCs : IsStableCategory (underlyingSSet C))
    (hDs : IsStableCategory (underlyingSSet D))
    (hCg : IsCompactlyGenerated.{u} (underlyingSSet C))
    (hCd : ∀ x : (underlying C.proj : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable C.proj x)
    (hF : SSet.PreservesSmallColimits.{u} (underlyingFunctor hf).hom)
    {z : (underlyingQCat D).obj _⦋0⦌} (hz : D.IsUnitObject z)
    (hsmall : ∀ d : (underlyingQCat D).obj _⦋0⦌, Small.{u} (hoObj z ⟶ hoObj d)) :
    ∃ G, Nonempty (Adjunction (underlyingFunctor hf) G) := by
  have : Quasicategory (underlyingSSet C) := hCg.1
  obtain ⟨S, _, hS, hdet⟩ := hCg.exists_detectsInvertible
  obtain ⟨_, _, _, _, _, φ, _, hdist⟩ :=
    InfinityFoundations.exists_isTriangulated_hoFunctor (underlyingQCat C).obj hCs
  obtain ⟨_, _, _, _, _, ψ, -, hdist'⟩ :=
    InfinityFoundations.exists_isTriangulated_hoFunctor (underlyingQCat D).obj hDs
  let s := fun i : Shrink.{u} S => ((equivShrink S).symm i).1
  refine exists_adjunction_of_generators φ hdist ψ hdist' hCs hDs hCg.2.1
    (hasSmallFillers_of_locallySmall hCg.2.2.1) _ hF s (fun i => hS _ ((equivShrink S).symm i).2)
    (fun X hX => ?_) fun i d => small_hom_of_isDualisable hz hsmall
      (isDualisable_map hf (hCd _ (hS _ ((equivShrink S).symm i).2))) d
  obtain ⟨N, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  refine isZero_of_forall_hom_eq_zero_of_detectsInvertible φ hCs hdet fun a ha n g => ?_
  obtain ⟨i, hi⟩ : ∃ i, s i = a :=
    ⟨equivShrink S ⟨a, ha⟩, congrArg Subtype.val ((equivShrink S).symm_apply_apply _)⟩
  subst hi
  exact hX i n g

end InfinityCat.Operators

namespace InfinityCat.FamilySheaves

open MarkedPair Operators

namespace IsModuleFamily

variable {M S K L : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S]
  (hp : IsModuleFamily p)

include hp

/-- Sheaves form a cocomplete infinity-category. -/
theorem isCocomplete_sheaves (v : K ⟶ S) :
    SSet.IsCocomplete.{u} (underlying (sheaves hp.family v).proj : SSet.{u + 1}) :=
  have : Quasicategory (underlying (sheaves hp.family v).proj : SSet.{u + 1}) :=
    (underlyingQCat (sheaves hp.family v)).property
  isCocomplete_of_hasColimitsOfShape fun _ hT => hp.hasColimitsOfShape_sheaves v hT

/-- Tensor products of sheaves preserve small colimits in each variable. -/
theorem preservesColimitsInEachVariable_sheaves (v : K ⟶ S) (T) :
    (sheaves hp.family v).IsTensorProduct T → PreservesColimitsInEachVariable.{u} T :=
  have : Quasicategory (underlying (sheaves hp.family v).proj : SSet.{u + 1}) :=
    (underlyingQCat (sheaves hp.family v)).property
  fun hT => (sheaves hp.family v).preservesColimitsInEachVariable_of_compatible
    (hp.isCocomplete_sheaves v) (fun _ h => hp.isCompatibleWithColimitsOfShape_sheaves v h) hT

/-- Compactly generated sheaves are presentably symmetric monoidal. -/
theorem isPresentablySymmetricMonoidal_sheaves {v : K ⟶ S}
    (hv : IsCompactlyGenerated.{u} (underlyingSSet (sheaves hp.family v))) :
    (sheaves hp.family v).IsPresentablySymmetricMonoidal.{u} :=
  have : Quasicategory (underlying (sheaves hp.family v).proj : SSet.{u + 1}) := hv.1
  (sheaves hp.family v).isPresentablySymmetricMonoidal_of_compatible hv.isPresentable
    fun _ h => hp.isCompatibleWithColimitsOfShape_sheaves v h

/-- **The projection formula** for pullback out of compactly generated sheaves with dualisable
compact objects, given that a right adjoint preserves small colimits. -/
theorem satisfiesProjectionFormula_sheaves {v : K ⟶ S} {w : L ⟶ S} (z : L ⟶ K) (h : z ≫ v = w)
    (hv : IsCompactlyGenerated.{u} (underlyingSSet (sheaves hp.family v)))
    (hd : ∀ x : (underlying (sheaves hp.family v).proj : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable (sheaves hp.family v).proj x)
    {G : underlyingQCat (sheaves hp.family w) ⟶ underlyingQCat (sheaves hp.family v)}
    (adj : InfinityCat.Adjunction (pullbackFunctor hp.family z h) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom) :
    SatisfiesProjectionFormula (isSymmetricMonoidalFunctor_pullback hp.family z h) adj := by
  intro M N
  refine ⟨Operators.exists_isProjectionMap _ adj M N, fun P Q d hd' => ?_⟩
  have : Quasicategory (underlying (sheaves hp.family v).proj : SSet.{u + 1}) := hv.1
  have : Quasicategory (underlying (sheaves hp.family w).proj : SSet.{u + 1}) :=
    (underlyingQCat (sheaves hp.family w)).property
  exact Operators.isInvertibleEdge_projectionMap_of_preservesColimits _ adj
    (hp.isPresentablySymmetricMonoidal_sheaves hv) (hp.preservesColimitsInEachVariable_sheaves w)
    hG hv (𝟙 _) ((preservesSmallColimits_iff _).2 fun _ _ _ _ hc => hc) hd M N hd'

/-- Evaluation at a strongly initial vertex is an equivalence. -/
theorem isEquivalence_evaluation [Quasicategory K] (v : K ⟶ S) {c : K _⦋0⦌}
    (hc : IsStronglyInitial c) :
    InfinityCat.IsEquivalence
      (underlyingMap (evaluation p v c) (evaluation_proj v c)) := by
  have hq := hp.isCoCartesianFibration_one
  let r : (Δ[0] : SSet.{u + 1}) ⟶ K := SSet.const c
  let o : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have := hq.1
  have := quasicategory_sectionsOver hq.1 v
  have := quasicategory_sectionsOver hq.1 (r ≫ v)
  have := isIso_sectionsOverValue hq.1 (r ≫ v)
  have := InfinityCat.quasicategory_fibre (oneProj p) ((r ≫ v).app _ o)
  have h := (isEquivalence_restriction_of_isStronglyInitial hq hc
    (show r.app _ o = c from SSet.const_app_vertex _ _) (rfl : r ≫ v = _)).comp
    (isEquivalence_of_isIso (sectionsOverValue (oneProj p) (r ≫ v) o))
  have e : restriction (oneProj p) r (rfl : r ≫ v = _) ≫
      sectionsOverValue (oneProj p) (r ≫ v) o = sectionsOverValue (oneProj p) v (r.app _ o) :=
    (cancel_mono (InfinityCat.fibre (oneProj p) _).ι).1 ((Category.assoc _ _ _).trans
      (restriction_comp_sectionsOverValue_ι r _))
  rw [e] at h
  have key : ∀ c', r.app _ o = c' →
      InfinityCat.IsEquivalence (sectionsOverValue (oneProj p) v c') := by
    rintro _ rfl
    exact h
  have := InfinityCat.quasicategory_fibre (oneProj p) (v.app _ c)
  have := (underlyingQCat (sheaves hp.family v)).property
  have := (hp.compactlyGenerated (v.app _ c)).1
  have h' := ((isEquivalence_of_isIso (sectionsIso hp.family v).inv).comp
    (key c (SSet.const_app_vertex _ _))).comp
    (isEquivalence_of_isIso (oneFibreIso p (v.app _ c)).hom)
  rw [Category.assoc, ← sectionsIso_hom_comp_evaluation hp.family v c,
    Iso.inv_hom_id_assoc] at h'
  exact h'

/-- **Sheaves over parameters with a strongly initial vertex** are compactly generated, with
dualisable compact objects. -/
theorem sheaves_perfect_of_isStronglyInitial [Quasicategory K] (v : K ⟶ S) {c : K _⦋0⦌}
    (hc : IsStronglyInitial c) :
    IsCompactlyGenerated.{u} (underlyingSSet (sheaves hp.family v)) ∧
      ∀ x : (underlying (sheaves hp.family v).proj : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable (sheaves hp.family v).proj x := by
  have hE := hp.isEquivalence_evaluation v hc
  obtain ⟨hM₀, hM⟩ := hp.compactlyGenerated (v.app _ c)
  refine ⟨⟨(underlyingQCat (sheaves hp.family v)).property,
    (hE.isPresentableRelativeTo_iff _).2 hM⟩, fun x hx => ?_⟩
  exact Operators.isDualisable_of_isEquivalence_underlyingMap
    (C := sheaves hp.family v) (D := ⟨_, familyFibreProj p (v.app _ c), hp.family.2 _⟩)
    (isSymMonFunctor_evaluation hp.family v c) hE
    (hp.dualisable _ _ ((hE.isCardinalCompact_iff ℵ₀ x).2 hx))

end IsModuleFamily

end InfinityCat.FamilySheaves

end
