import Canon.Lemmas.ComplementaryLemmas.MixedStratification.Bounded
import Canon.Lemmas.ComplementaryLemmas.MixedStratification.ClosedPart
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# The closed part of a derived category

Let `js : A ⥤ B` be an exact functor of abelian categories (the restriction to an open part) with an
exact right adjoint `jr`, and let `i : B ⥤ A` be an exact functor with `js (i V) = 0` (the extension
from a closed part). If `i V` is the kernel of an epimorphism `q V ⟶ jr V` for an exact functor `q`
with an exact left adjoint `e` that recovers `V` from `i V`, then `i` induces a fully faithful
functor on bounded derived categories, whose image consists of the complexes killed by `js`.
-/

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory Limits DerivedCategory Pretriangulated ZeroObject

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]

/-- An object of the derived category is zero if its cohomology is. -/
theorem isZero_of_homology {X : DerivedCategory A}
    (h : ∀ n, IsZero ((homologyFunctor A n).obj X)) : IsZero X := by
  have h' : IsIso (0 : X ⟶ 0) := (DerivedCategory.isIso_iff _ _).2 fun n =>
    isIso_of_source_target_iso_zero _ (h n).isoZero
      ((homologyFunctor A n).map_isZero (isZero_zero _)).isoZero
  exact (isZero_zero _).of_iso (asIso (0 : X ⟶ 0))

variable {js e : A ⥤ B} {jr i q : B ⥤ A} [js.Additive] [PreservesFiniteLimits js]
  [PreservesFiniteColimits js] [e.Additive] [PreservesFiniteLimits e] [PreservesFiniteColimits e]
  [jr.Additive] [PreservesFiniteLimits jr] [PreservesFiniteColimits jr] [i.Additive]
  [PreservesFiniteLimits i] [PreservesFiniteColimits i] [q.Additive] [PreservesFiniteLimits q]
  [PreservesFiniteColimits q]

/-- Exact functors that are jointly conservative stay so on derived categories. -/
theorem isZero_of_mapDerived (hd : ∀ X, IsZero (e.obj X) → IsZero (js.obj X) → IsZero X)
    {X : DerivedCategory A} (he : IsZero (e.mapDerivedCategory.obj X))
    (hjs : IsZero (js.mapDerivedCategory.obj X)) : IsZero X :=
  isZero_of_homology fun n => hd _
    (((homologyFunctor B n).map_isZero he).of_iso ((e.mapDerivedHomologyIso n).symm.app X))
    (((homologyFunctor B n).map_isZero hjs).of_iso ((js.mapDerivedHomologyIso n).symm.app X))

/-- An isomorphism made of a transformation and a counit stays one on derived categories. -/
theorem isIso_mapDerived_comp_counit (adj : e ⊣ q) (α : i ⟶ q)
    (hc : ∀ V, IsIso (e.map (α.app V) ≫ adj.counit.app V)) (V : DerivedCategory B) :
    IsIso (e.mapDerivedCategory.map ((NatTrans.mapDerived α).app V) ≫
      adj.mapDerived.counit.app V) := by
  let γ : i.mapDerivedCategory ⋙ e.mapDerivedCategory ⟶ 𝟭 (DerivedCategory B) :=
    Functor.whiskerRight (NatTrans.mapDerived α) e.mapDerivedCategory ≫ adj.mapDerived.counit
  refine (NatTrans.isIso_app_iff_of_iso γ (Q.objObjPreimageIso V)).1 ?_
  let K := Q.objPreimage V
  let : CatCommSq (e.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q e.mapDerivedCategory :=
    ⟨e.mapDerivedCategoryFactors.symm⟩
  let : CatCommSq (q.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q q.mapDerivedCategory :=
    ⟨q.mapDerivedCategoryFactors.symm⟩
  have h : adj.mapDerived.counit.app (Q.obj K) =
      e.mapDerivedCategory.map (q.mapDerivedCategoryFactors.hom.app K) ≫
        e.mapDerivedCategoryFactors.hom.app _ ≫ Q.map (adj.mapComplexes.counit.app K) :=
    adj.mapComplexes.localization_counit_app _ _ _ _ _ _ K
  let c := (e.mapHomologicalComplex _).map ((NatTrans.mapHomologicalComplex α _).app K) ≫
    adj.mapComplexes.counit.app K
  have hc' : IsIso c := by
    have (n : ℤ) : IsIso (c.f n) := hc (K.X n)
    exact HomologicalComplex.Hom.isIso_of_components _
  have h' : γ.app (Q.obj K) = e.mapDerivedCategory.map (i.mapDerivedCategoryFactors.hom.app K) ≫
      e.mapDerivedCategoryFactors.hom.app _ ≫ Q.map c := by
    change e.mapDerivedCategory.map _ ≫ _ = _
    rw [h, NatTrans.mapDerived_app]
    have hn := e.mapDerivedCategoryFactors.hom.naturality
      ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K)
    dsimp only [Functor.comp_map] at hn
    simp only [Functor.map_comp, Category.assoc, c]
    rw [← reassoc_of% hn]
    congr 2
    exact (e.mapDerivedCategory.mapIso (q.mapDerivedCategoryFactors.app K)).inv_hom_id_assoc _
  rw [h']
  infer_instance

variable (adjr : js ⊣ jr) (adje : e ⊣ q) (α : i ⟶ q) (β : q ⟶ jr)
  (w : ∀ V, α.app V ≫ β.app V = 0) (h : ∀ V, (ShortComplex.mk (α.app V) (β.app V) (w V)).ShortExact)
  (hc : ∀ V, IsIso (e.map (α.app V) ≫ adje.counit.app V)) (hi : ∀ V, IsZero (js.obj (i.obj V)))

include hi in
/-- If a composite of exact functors is zero, so is that on bounded derived categories. -/
theorem isZero_mapBounded (V : Bounded B) : IsZero ((mapBounded js).obj ((mapBounded i).obj V)) :=
  IsZero.of_full_of_faithful_of_isZero Bounded.ι _ (isZero_mapDerived_obj js hi V.obj)

include adjr adje h hc hi

/-- The extension from the closed part is fully faithful on bounded derived categories. -/
theorem bijective_mapBounded_map (V W : Bounded B) :
    Function.Bijective ((mapBounded i).map : (V ⟶ W) → _) := by
  have h₁ := TStructure.t.bounded.fullyFaithfulι.map_bijective
    ((mapBounded i).obj V) ((mapBounded i).obj W)
  have h₂ := TStructure.t.bounded.fullyFaithfulι.map_bijective V W
  have h₃ := bijective_map_closed adjr.mapDerived adje.mapDerived (NatTrans.mapDerived α)
    (fun V => ⟨V, _, _, derivedTriangle_distinguished α β w h V⟩)
    (isIso_mapDerived_comp_counit adje α hc) (isZero_mapDerived_obj js hi) V.obj W.obj
  exact (Function.Bijective.of_comp_iff' h₁ _).1 (h₃.comp h₂ :)

/-- The objects that vanish on the open part come from the closed part. -/
theorem essImage_mapBounded (hd : ∀ X, IsZero (e.obj X) → IsZero (js.obj X) → IsZero X)
    (X : Bounded A) (hX : IsZero ((mapBounded js).obj X)) : (mapBounded i).essImage X := by
  obtain ⟨f⟩ := nonempty_iso_closed adjr.mapDerived adje.mapDerived (NatTrans.mapDerived α)
    (fun V => ⟨V, _, _, derivedTriangle_distinguished α β w h V⟩)
    (isIso_mapDerived_comp_counit adje α hc) (isZero_mapDerived_obj js hi)
    (fun X => isZero_of_mapDerived hd) (Bounded.ι.map_isZero hX)
  exact ⟨(mapBounded e).obj X, ⟨Bounded.ι.preimageIso f⟩⟩

end ComplementaryLemmas
