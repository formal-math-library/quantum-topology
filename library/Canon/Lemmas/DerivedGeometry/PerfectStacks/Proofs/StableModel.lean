import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.DerivedGeometry.PerfectStacks.HomotopyCriterion
import Canon.Lemmas.InfinityCat.Operators.TensorExact
import Canon.Lemmas.InfinityCat.Proofs.HomotopyGenerators
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration

/-!
# Perfect stacks from the triangulated monoidal category of sheaves

When quasi-coherent sheaves form a cocomplete stable infinity-category with small mapping spaces
and a tensor product preserving colimits in each variable, their monoidal homotopy category is triangulated monoidal with coproducts.  If it is a perfect category
for the perfect sheaves and its compact objects are compact sheaves, then the sheaves are
compactly generated and the stack is perfect.

See more: Ben-Zvi–Francis–Nadler, Section 3.2.

## Main results

* `DerivedGeometry.PerfectStacks.isPerfectStack_of_stableModel`: the criterion.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
  Simplicial SSet InfinityCat InfinityCat.Operators InfinityFoundations
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

namespace DerivedGeometry.PerfectStacks

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {hY : IsSymmetricMonoidal (Prestack.qcohProj Y)}
  [HasShift (hoFunctor.obj (underlyingSSet (qcohTensorCategory Y hY))) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet (qcohTensorCategory Y hY)))]
  [Preadditive (hoFunctor.obj (underlyingSSet (qcohTensorCategory Y hY)))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohTensorCategory Y hY))) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet (qcohTensorCategory Y hY)))]
  [CategoryTheory.IsTriangulated (hoFunctor.obj (underlyingSSet (qcohTensorCategory Y hY)))]

/-- A stack with affine diagonal whose sheaves form a cocomplete, locally small, stable tensor
category with colimit preserving tensor product is perfect if their triangulated monoidal homotopy category is a perfect category for the perfect
sheaves whose compact objects are compact sheaves. -/
theorem isPerfectStack_of_stableModel (hdiag : HasAffineDiagonal Y.proj)
    (hco : SSet.IsCocomplete.{u} (underlyingSSet (qcohTensorCategory Y hY)))
    (hst : SSet.IsStableCategory (underlyingSSet (qcohTensorCategory Y hY)))
    (hloc : ∀ a b : (underlyingSSet (qcohTensorCategory Y hY)) _⦋0⦌,
      ∃ (Z : SSet.{u + 1}) (_ : ∀ n, Small.{u} (Z.obj n))
        (f : Z ⟶ SSet.homSpace (underlyingSSet (qcohTensorCategory Y hY)) a b),
        SSet.IsWeakEquivalence f)
    (hT : ∀ T, (qcohTensorCategory Y hY).IsTensorProduct T →
      PreservesColimitsInEachVariable.{u} T)
    (φ : SuspensionIso (underlyingSSet (qcohTensorCategory Y hY))
      (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohTensorCategory Y hY))) (1 : ℤ)))
    (hd : ∀ T : Triangle (hoFunctor.obj (underlyingSSet (qcohTensorCategory Y hY))),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (h : ∀ [Preadditive (HomotopyQCoh Y hY)] [HasShift (HomotopyQCoh Y hY) ℤ]
      [HasZeroObject (HomotopyQCoh Y hY)]
      [∀ n : ℤ, (shiftFunctor (HomotopyQCoh Y hY) n).Additive]
      [Pretriangulated (HomotopyQCoh Y hY)] [CategoryTheory.IsTriangulated (HomotopyQCoh Y hY)]
      [MonoidalPreadditive (HomotopyQCoh Y hY)] [HasCoproducts.{u} (HomotopyQCoh Y hY)]
      [∀ X : HomotopyQCoh Y hY, (tensorRight X).CommShift ℤ]
      [∀ X : HomotopyQCoh Y hY, (tensorRight X).IsTriangulated]
      [∀ (X : HomotopyQCoh Y hY) (J : Type u),
        PreservesColimitsOfShape (Discrete J) (tensorRight X)]
      (L : hoFunctor.obj (underlyingSSet (qcohTensorCategory Y hY)) ⥤ HomotopyQCoh Y hY)
      [L.CommShift ℤ] [L.IsTriangulated], L = underlyingToColours (qcohTensorCategory Y hY) →
      ∃ perfect : ObjectProperty (HomotopyQCoh Y hY), IsPerfectCategory.{u} perfect ∧
        (∀ x, perfect (homotopyClass hY x) ↔ Prestack.IsPerfectObject Y x) ∧
        ∀ x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌, factorsFiniteSums.{u} _ (L.obj (hoObj x)) →
          SSet.IsCardinalCompact Cardinal.aleph0.{u} x) :
    Prestack.IsPerfectStack Y := by
  have := hst.quasicategory
  obtain ⟨z, hz⟩ := hst.exists_zero
  obtain ⟨_, _, _, _, _, _, _, L, _, hL, hLt, hX, _, hJ, htri⟩ :=
    exists_triangulated_monoidal_of_cocomplete hco hT ⟨z, hz⟩ φ hd
  have := htri inferInstance
  have := hX
  have := hJ
  have := hLt
  obtain ⟨perfect, hperf, hp, hcpt⟩ := h L hL
  let C₀ : SSet.{u + 1} := underlyingSSet (qcohTensorCategory Y hY)
  have : L.IsEquivalence := hL ▸ isEquivalence_underlyingToColours (qcohTensorCategory Y hY)
  have : HasCoproducts.{u} (hoFunctor.obj C₀) := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence L
  have : L.asEquivalence.functor.Additive := inferInstanceAs L.Additive
  have : L.inv.Additive := inferInstanceAs L.asEquivalence.inverse.Additive
  have htransfer : ∀ X, factorsFiniteSums.{u} (hoFunctor.obj C₀) X ↔
      factorsFiniteSums.{u} (HomotopyQCoh Y hY) (L.obj X) := fun X =>
    ⟨fun hX => factorsFiniteSums_of_fullyFaithful (F := L.inv)
        ((factorsFiniteSums.{u} _).prop_of_iso (L.asEquivalence.unitIso.app X) hX),
      factorsFiniteSums_of_fullyFaithful (F := L)⟩
  obtain ⟨ι, G, hG, hgen⟩ := hperf.exists_generators
  let _ : HasShift ((truncation 2).obj C₀).HomotopyCategory ℤ :=
    ‹HasShift (hoFunctor.obj C₀) ℤ›
  let _ : Preadditive ((truncation 2).obj C₀).HomotopyCategory :=
    ‹Preadditive (hoFunctor.obj C₀)›
  have : HasZeroObject ((truncation 2).obj C₀).HomotopyCategory :=
    ‹HasZeroObject (hoFunctor.obj C₀)›
  have : ∀ n : ℤ, (shiftFunctor ((truncation 2).obj C₀).HomotopyCategory n).Additive :=
    ‹∀ n : ℤ, (shiftFunctor (hoFunctor.obj C₀) n).Additive›
  let _ : Pretriangulated ((truncation 2).obj C₀).HomotopyCategory :=
    ‹Pretriangulated (hoFunctor.obj C₀)›
  have hcg : InfinityCat.IsCompactlyGenerated.{u} C₀ := by
    refine isCompactlyGenerated_of_homotopy_generators (C := C₀) hco hloc
      (fun x hx => hcpt x ((htransfer (hoObj x)).1 hx)) (fun i => L.inv.obj (G i))
      (fun i => (htransfer (L.inv.obj (G i))).2
        ((factorsFiniteSums.{u} _).prop_of_iso (L.asEquivalence.counitIso.app (G i)).symm (hG i)))
      fun Z hZ => ?_
    refine IsZero.of_full_of_faithful_of_isZero L Z (hgen _ fun i n f => ?_)
    let e : L.obj ((L.inv.obj (G i))⟦n⟧) ≅ (G i)⟦n⟧ := (L.commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (L.asEquivalence.counitIso.app (G i))
    have hz := congrArg L.map (hZ i n (L.preimage (e.hom ≫ f)))
    have hz' : e.hom ≫ f = 0 := (L.map_preimage _).symm.trans (hz.trans (L.map_zero _ _))
    exact (cancel_epi e.hom).1 (hz'.trans comp_zero.symm)
  refine isPerfectStack_of_isPerfectCategory Y hY hdiag hcg hperf hp fun x => ?_
  change _ ↔ factorsFiniteSums.{u} (HomotopyQCoh Y hY)
    ((underlyingToColours (qcohTensorCategory Y hY)).obj (hoObj x))
  rw [← hL]
  exact ⟨fun hx => (htransfer _).1
    (StableGeneration.factorsFiniteSums_of_isCardinalCompact (C := C₀) hco hx), hcpt x⟩

end DerivedGeometry.PerfectStacks
