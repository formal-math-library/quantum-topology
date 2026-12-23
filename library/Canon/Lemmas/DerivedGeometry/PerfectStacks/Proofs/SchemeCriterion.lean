import Canon.InfinityCat.PrL
import Canon.Lemmas.CategoryTheory.Triangulated.FamilyCommutes
import Canon.Lemmas.DerivedGeometry.PerfectStacks.CoverInduction
import Canon.Lemmas.DerivedGeometry.PerfectStacks.UnitGenerated
import Canon.Lemmas.InfinityCat.CompactObjects.HomCommutesCompact
import Canon.Lemmas.InfinityCat.CompactObjects.StableHomotopy
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.TensorExact
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration
import Canon.InfinityCat.PresentablyStableMonoidal

/-!
# Perfect categories from finitely many affine opens

A cocomplete stable tensor category has compact generators, and its compact and dualisable
objects agree, if finitely many symmetric monoidal functors from it to such categories generated
by their compact units have fully faithful, colimit preserving right adjoints, jointly detect
zero objects and commute, and the objects of each target killed by some of the others have
compact generators.  For quasi-coherent sheaves on a quasi-compact derived scheme with affine
diagonal these are the restrictions to the members of a finite affine open cover.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.exists_isPerfectCategory_of_cover`: the criterion.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
  Simplicial SSet InfinityCat InfinityCat.Operators InfinityFoundations
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
open scoped Cardinal

namespace DerivedGeometry.PerfectStacks

variable {C : SymmetricMonoidalInfinityCategory.{u + 1}}
  [HasShift (hoFunctor.obj (underlyingSSet C)) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet C))]
  [Preadditive (hoFunctor.obj (underlyingSSet C))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet C)) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet C))]
  {ι : Type} [Finite ι] {D : ι → SymmetricMonoidalInfinityCategory.{u + 1}}
  [∀ i, HasShift (hoFunctor.obj (underlyingSSet (D i))) ℤ]
  [∀ i, HasZeroObject (hoFunctor.obj (underlyingSSet (D i)))]
  [∀ i, Preadditive (hoFunctor.obj (underlyingSSet (D i)))]
  [∀ i, ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet (D i))) n).Additive]
  [∀ i, Pretriangulated (hoFunctor.obj (underlyingSSet (D i)))]
  [∀ i, CategoryTheory.IsTriangulated (hoFunctor.obj (underlyingSSet (D i)))]

/-- The restriction to the `i`-th member of the cover, on homotopy categories. -/
noncomputable abbrev restrictHo {F : ∀ i, C.total ⟶ (D i).total}
    (hF : ∀ i, IsSymMonFunctor C.proj (D i).proj (F i)) (i : ι) :
    hoFunctor.obj (underlyingSSet C) ⥤ hoFunctor.obj (underlyingSSet (D i)) :=
  (hoFunctor.map (InfinityCat.underlyingMap (F i) (hF i).1)).toFunctor

variable (hco : SSet.IsCocomplete.{u} (underlyingSSet C))
  (hst : SSet.IsStableCategory (underlyingSSet C))
  (hT : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{u} T)
  (φ : SuspensionIso (underlyingSSet C)
    (shiftFunctor (hoFunctor.obj (underlyingSSet C)) (1 : ℤ)))
  (hd : ∀ T : Triangle (hoFunctor.obj (underlyingSSet C)),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
  (hD : ∀ i, (D i).IsPresentablyStableSymmetricMonoidal.{u})
  (φD : ∀ i, SuspensionIso (underlyingSSet (D i))
    (shiftFunctor (hoFunctor.obj (underlyingSSet (D i))) (1 : ℤ)))
  (hdD : ∀ i, ∀ T : Triangle (hoFunctor.obj (underlyingSSet (D i))),
    T ∈ distTriang _ ↔ IsCofiberTriangle (φD i) T)
  {F : ∀ i, C.total ⟶ (D i).total}
  (hF : ∀ i, IsSymMonFunctor C.proj (D i).proj (F i))
  (hFc : ∀ i, SSet.PreservesSmallColimits.{u} (InfinityCat.underlyingMap (F i) (hF i).1))
  {G : ∀ i, underlyingSSet (D i) ⟶ underlyingSSet C}
  (hGc : ∀ i, SSet.PreservesSmallColimits.{u} (G i))
  (adj : ∀ i, restrictHo hF i ⊣ (hoFunctor.map (G i)).toFunctor)
  (hfull : ∀ i, (hoFunctor.map (G i)).toFunctor.Full)
  (hfaith : ∀ i, (hoFunctor.map (G i)).toFunctor.Faithful)
  (hcover : ∀ M, (∀ i, IsZero ((restrictHo hF i).obj M)) → IsZero M)
  (hcomm : ∀ i j M, IsZero ((restrictHo hF j).obj M) →
    IsZero ((restrictHo hF j).obj
      ((hoFunctor.map (G i)).toFunctor.obj ((restrictHo hF i).obj M))))
  (hu : ∀ i z, (D i).IsUnitObject z → SSet.IsCardinalCompact.{u} ℵ₀ z)
  (hgen : ∀ i z, (D i).IsUnitObject z → ∀ b : hoFunctor.obj (underlyingSSet (D i)),
    (∀ (n : ℤ) (f : (hoObj z)⟦n⟧ ⟶ b), f = 0) → IsZero b)
  (hdual : ∀ i x, factorsFiniteSums.{u} (hoFunctor.obj (underlyingSSet (D i))) (hoObj x) →
    IsDualisable (D i).proj x)
  (hker : ∀ (i : ι) (s : Finset ι),
    ∃ (κ : Type u) (Q : κ → hoFunctor.obj (underlyingSSet (D i))),
      (∀ a, factorsFiniteSums.{u} _ (Q a)) ∧
      (∀ a, ∀ j ∈ s,
        IsZero ((restrictHo hF j).obj ((hoFunctor.map (G i)).toFunctor.obj (Q a)))) ∧
      ∀ b, (∀ j ∈ s, IsZero ((restrictHo hF j).obj ((hoFunctor.map (G i)).toFunctor.obj b))) →
        (∀ (a : κ) (n : ℤ) (f : (Q a)⟦n⟧ ⟶ b), f = 0) → IsZero b)
  [Preadditive (Colours (isOperatorCategory_homotopyIndex C))]
  [HasShift (Colours (isOperatorCategory_homotopyIndex C)) ℤ]
  [HasZeroObject (Colours (isOperatorCategory_homotopyIndex C))]
  [∀ n : ℤ, (shiftFunctor (Colours (isOperatorCategory_homotopyIndex C)) n).Additive]
  [Pretriangulated (Colours (isOperatorCategory_homotopyIndex C))]
  [CategoryTheory.IsTriangulated (Colours (isOperatorCategory_homotopyIndex C))]
  [MonoidalPreadditive (Colours (isOperatorCategory_homotopyIndex C))]
  [HasCoproducts.{u} (Colours (isOperatorCategory_homotopyIndex C))]
  [∀ X : Colours (isOperatorCategory_homotopyIndex C), (tensorRight X).CommShift ℤ]
  [∀ X : Colours (isOperatorCategory_homotopyIndex C), (tensorRight X).IsTriangulated]
  (LC : hoFunctor.obj (underlyingSSet C) ⥤ Colours (isOperatorCategory_homotopyIndex C))
  [LC.CommShift ℤ] [LC.IsTriangulated] (hLC : LC = underlyingToColours C)

include hco hst hT φ hd hD φD hdD hFc hGc adj hfull hfaith hcover hcomm hu hgen hdual hker hLC in
/-- **A finite affine cover gives a perfect category**: the objects with dualisable restrictions
are the compact and the dualisable ones, and there are compact generators. -/
theorem exists_isPerfectCategory_of_cover :
    ∃ perfect : ObjectProperty (Colours (isOperatorCategory_homotopyIndex C)),
      IsPerfectCategory.{u} perfect ∧
      (∀ x, perfect ((underlyingToColours C).obj (hoObj x)) ↔
        ∀ i, IsDualisable (D i).proj ((InfinityCat.underlyingMap (F i) (hF i).1).app _ x)) ∧
      ∀ x, factorsFiniteSums.{u} _ (LC.obj (hoObj x)) →
        SSet.IsCardinalCompact.{u} ℵ₀ x := by
  have := hfull
  have := hfaith
  have : LC.IsEquivalence := hLC ▸ isEquivalence_underlyingToColours C
  -- the triangulated monoidal homotopy categories of the members
  choose zD hzD using fun i => (hD i).2.exists_zero
  choose _ _ _ _ _ _ _ LD _ hLD hLDt hXD hcopD hJD htriD using fun i =>
    exists_triangulated_monoidal (hD i).1 ⟨zD i, hzD i⟩ (φD i) (hdD i)
  have := hXD
  have := hcopD
  have := hJD
  have := hLDt
  have := fun i => htriD i inferInstance
  have : ∀ i, (LD i).IsEquivalence := fun i => hLD i ▸ isEquivalence_underlyingToColours (D i)
  have : ∀ i, LocallySmall.{u} (hoFunctor.obj (underlyingSSet (D i))) := fun i =>
    have := (hD i).2.quasicategory
    locallySmall_hoFunctor (hD i).1.1.2.2.1
  have : ∀ i, LocallySmall.{u} (Colours (isOperatorCategory_homotopyIndex (D i))) := fun i =>
    ⟨fun a b => small_map
      (Functor.FullyFaithful.ofFullyFaithful (LD i).inv).homEquiv⟩
  -- the shift on the inverse comparisons
  let adjD : ∀ i, LD i ⊣ (LD i).inv := fun i => (LD i).asEquivalence.toAdjunction
  let uD : ∀ i, 𝟭 _ ≅ LD i ⋙ (LD i).inv := fun i => (LD i).asEquivalence.unitIso
  let cD : ∀ i, (LD i).inv ⋙ LD i ≅ 𝟭 _ := fun i => (LD i).asEquivalence.counitIso
  let adjC : LC ⊣ LC.inv := LC.asEquivalence.toAdjunction
  let adjC' : LC.inv ⊣ LC := LC.asEquivalence.symm.toAdjunction
  let uC : 𝟭 _ ≅ LC ⋙ LC.inv := LC.asEquivalence.unitIso
  let cC : LC.inv ⋙ LC ≅ 𝟭 _ := LC.asEquivalence.counitIso
  let _ : ∀ i, (LD i).inv.CommShift ℤ := fun i =>
    (adjD i).rightAdjointCommShift ℤ
  have : ∀ i, (LD i).inv.IsTriangulated := fun i => by
    have := (adjD i).commShift_of_leftAdjoint ℤ
    exact (adjD i).isTriangulated_rightAdjoint
  let _ : LC.inv.CommShift ℤ := adjC.rightAdjointCommShift ℤ
  have : LC.inv.IsTriangulated := by
    have := adjC.commShift_of_leftAdjoint ℤ
    exact adjC.isTriangulated_rightAdjoint
  -- the restrictions and their right adjoints
  have hspanC : HasColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) (underlyingSSet C) :=
    hasColimitsOfShape_of_isCocomplete hco fun _ => inferInstance
  have hzC := hst.exists_zero
  have := hst.quasicategory
  have := fun i => (hD i).2.quasicategory
  choose hsF htF using fun i =>
    exists_isTriangulated_of_preservesSmallColimits (C := underlyingSSet C)
      (D := underlyingSSet (D i)) (hFc i) ⟨zD i, hzD i⟩ φ (φD i) hzC hspanC hd
      (hdD i)
  let l := fun i => homotopyColours (hF i)
  let e : ∀ i, LC.inv ⋙ restrictHo hF i ⋙ LD i ≅ l i := fun i =>
    Functor.isoWhiskerLeft LC.inv (Functor.isoWhiskerLeft _ (eqToIso (hLD i)) ≪≫
      underlyingColoursIso (hF i) ≪≫
      Functor.isoWhiskerRight (eqToIso hLC.symm) (l i)) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight cC _ ≪≫
      Functor.leftUnitor _
  let _ : ∀ i, (l i).CommShift ℤ := fun i => Functor.CommShift.ofIso (e i) ℤ
  have : ∀ i, (l i).IsTriangulated := fun i =>
    have := Functor.CommShift.ofIso_compatibility (e i) ℤ
    Functor.isTriangulated_of_iso (e i)
  let r := fun i => ((LD i).inv ⋙ (hoFunctor.map (G i)).toFunctor) ⋙ LC
  let adj' : ∀ i, l i ⊣ r i := fun i =>
    ((adjC'.comp
      ((adj i).comp (adjD i)))).ofNatIsoLeft (e i)
  let _ : ∀ i, (r i).CommShift ℤ := fun i => (adj' i).rightAdjointCommShift ℤ
  have : ∀ i, (r i).IsTriangulated := fun i => by
    have := (adj' i).commShift_of_leftAdjoint ℤ
    exact (adj' i).isTriangulated_rightAdjoint
  have : ∀ i, ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (r i) := fun i J => by
    have hG : PreservesColimitsOfShape (Discrete J) (hoFunctor.map (G i)).toFunctor :=
      DiscreteDiagram.preservesCoproducts (G i) (hD i).1.1.2.1
        (fun S _ => (preservesSmallColimits_iff (G i)).1 (hGc i) _ fun _ => ‹Small.{u} S›) J
    exact inferInstanceAs
      (PreservesColimitsOfShape (Discrete J) (((LD i).inv ⋙ (hoFunctor.map (G i)).toFunctor) ⋙ LC))
  have : ∀ i, ∀ b : Colours (isOperatorCategory_homotopyIndex (D i)), ∀ J : Type u,
      PreservesColimitsOfShape (Discrete J) (tensorLeft b) := fun i b J =>
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight b).symm
  let _ : ∀ i, ∀ b : Colours (isOperatorCategory_homotopyIndex (D i)), (tensorLeft b).CommShift ℤ :=
    fun i b => Functor.CommShift.ofIso (BraidedCategory.tensorLeftIsoTensorRight b).symm ℤ
  have : ∀ i, ∀ b : Colours (isOperatorCategory_homotopyIndex (D i)),
      (tensorLeft b).IsTriangulated := fun i b =>
    have := Functor.CommShift.ofIso_compatibility
      (BraidedCategory.tensorLeftIsoTensorRight b).symm ℤ
    Functor.isTriangulated_of_iso (BraidedCategory.tensorLeftIsoTensorRight b).symm
  let E := fun i => ((truncation 2).obj (underlying (D i).proj : SSet.{u + 1})).HomotopyCategory
  let _ : ∀ i, HasShift (E i) ℤ :=
    fun i => ‹∀ i, HasShift (hoFunctor.obj (underlyingSSet (D i))) ℤ› i
  let _ : ∀ i, Preadditive (E i) :=
    fun i => ‹∀ i, Preadditive (hoFunctor.obj (underlyingSSet (D i)))› i
  have : ∀ i, HasZeroObject (E i) :=
    fun i => ‹∀ i, HasZeroObject (hoFunctor.obj (underlyingSSet (D i)))› i
  have : ∀ i, ∀ n : ℤ, (shiftFunctor (E i) n).Additive :=
    fun i => ‹∀ i, ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet (D i))) n).Additive› i
  let _ : ∀ i, Pretriangulated (E i) :=
    fun i => ‹∀ i, Pretriangulated (hoFunctor.obj (underlyingSSet (D i)))› i
  have : ∀ i, HasCoproducts.{u} (hoFunctor.obj (underlyingSSet (D i))) := fun i J =>
    Adjunction.hasColimitsOfShape_of_equivalence (LD i)
  -- transfer of the hypotheses
  have hzero : ∀ i M, IsZero ((l i).obj M) ↔ IsZero ((restrictHo hF i).obj (LC.inv.obj M)) :=
    fun i M => ((e i).app M).symm.isZero_iff.trans
      ⟨fun h => IsZero.of_full_of_faithful_of_isZero (LD i) _ h, (LD i).map_isZero⟩
  have hzero_r : ∀ i b j, IsZero ((l j).obj ((r i).obj b)) ↔
      IsZero ((restrictHo hF j).obj ((hoFunctor.map (G i)).toFunctor.obj ((LD i).inv.obj b))) :=
    fun i b j => (hzero j _).trans
      ((restrictHo hF j).mapIso (uC.app _).symm).isZero_iff
  have hcover' : ∀ M, (∀ i, IsZero ((l i).obj M)) → IsZero M := fun M h =>
    IsZero.of_full_of_faithful_of_isZero LC.inv M (hcover _ fun i => (hzero i M).1 (h i))
  have hcomm' : ∀ i j M, IsZero ((l j).obj M) → IsZero ((l j).obj ((r i).obj ((l i).obj M))) :=
    fun i j M h => (hzero_r i _ j).2 ((hcomm i j _ ((hzero j M).1 h)).of_iso
      ((restrictHo hF j).mapIso ((hoFunctor.map (G i)).toFunctor.mapIso
        ((LD i).inv.mapIso ((e i).app M).symm ≪≫ (uD i).symm.app _))))
  have hfin : ∀ i X, factorsFiniteSums.{u} (hoFunctor.obj (underlyingSSet (D i))) X ↔
      factorsFiniteSums.{u} _ ((LD i).obj X) := fun i X => by
    have : (LD i).inv.Additive := (adjD i).right_adjoint_additive
    exact ⟨fun h => factorsFiniteSums_of_fullyFaithful (F := (LD i).inv)
      ((factorsFiniteSums.{u} _).prop_of_iso ((uD i).app X) h),
      factorsFiniteSums_of_fullyFaithful (F := LD i)⟩
  have hker' : ∀ (i : ι) (s : Finset ι),
      ∃ (κ : Type u) (Q : κ → Colours (isOperatorCategory_homotopyIndex (D i))),
        (∀ a, factorsFiniteSums.{u} _ (Q a)) ∧
        (∀ a, ∀ j ∈ s, IsZero ((l j).obj ((r i).obj (Q a)))) ∧
        ∀ b, (∀ j ∈ s, IsZero ((l j).obj ((r i).obj b))) →
          (∀ (a : κ) (n : ℤ) (f : (Q a)⟦n⟧ ⟶ b), f = 0) → IsZero b := fun i s => by
    obtain ⟨κ, Q, hQ, hQs, hQgen⟩ := hker i s
    refine ⟨κ, fun a => (LD i).obj (Q a), fun a => (hfin i _).1 (hQ a), fun a j hj => ?_,
      fun b hb hf => ?_⟩
    · exact (hzero_r i _ j).2 ((hQs a j hj).of_iso ((restrictHo hF j).mapIso
        ((hoFunctor.map (G i)).toFunctor.mapIso ((uD i).symm.app _))))
    · refine IsZero.of_full_of_faithful_of_isZero (LD i).inv b
        (hQgen _ (fun j hj => (hzero_r i b j).1 (hb j hj)) fun a n f => ?_)
      refine ((adjD i).homEquiv _ _).symm.injective ?_
      have hz := hf a n (((LD i).commShiftIso n).inv.app (Q a) ≫
        ((adjD i).homEquiv _ _).symm f)
      rw [← cancel_epi (((LD i).commShiftIso n).inv.app (Q a))]
      exact hz.trans (by simp)
  have hunit : ∀ i, ∃ z, (D i).IsUnitObject z ∧
      Nonempty ((LD i).obj (hoObj z) ≅ 𝟙_ (Colours (isOperatorCategory_homotopyIndex (D i)))) :=
    fun i => by
      obtain ⟨z, hz⟩ := exists_unitObject (D i)
      obtain ⟨j⟩ := nonempty_objColour_iso_unit hz
      exact ⟨z, hz, ⟨eqToIso (congrArg (fun L => L.obj (hoObj z)) (hLD i)) ≪≫ j⟩⟩
  choose z hz hz' using hunit
  have hunit' : ∀ i, factorsFiniteSums.{u} _ (𝟙_ (Colours (isOperatorCategory_homotopyIndex (D i)))) :=
    fun i => (factorsFiniteSums.{u} _).prop_of_iso (hz' i).some ((hfin i _).1
      (StableGeneration.factorsFiniteSums_of_isCardinalCompact (hD i).1.1.2.1 (hu i _ (hz i))))
  have hgen' : ∀ i, ∀ b : Colours (isOperatorCategory_homotopyIndex (D i)),
      (∀ (n : ℤ) (f : (𝟙_ (Colours (isOperatorCategory_homotopyIndex (D i))))⟦n⟧ ⟶ b), f = 0) →
        IsZero b := fun i b hb => by
    refine IsZero.of_full_of_faithful_of_isZero (LD i).inv b (hgen i _ (hz i) _ fun n f => ?_)
    refine ((adjD i).homEquiv _ _).symm.injective ?_
    let j : (𝟙_ _)⟦n⟧ ≅ (LD i).obj ((hoObj (z i))⟦n⟧) :=
      (shiftFunctor _ n).mapIso (hz' i).some.symm ≪≫ (((LD i).commShiftIso n).app _).symm
    rw [← cancel_epi j.hom]
    exact (hb n _).trans (by simp)
  have hcpt : ∀ i x, IsDualisable (D i).proj x →
      SSet.IsCardinalCompact.{u} ℵ₀ x := fun i x hx =>
    isCardinalCompact_of_isDualisable (hD i).1 (hu i) hx
  -- the perfect categories of the members
  let perfectOn : ∀ i, ObjectProperty (Colours (isOperatorCategory_homotopyIndex (D i))) :=
    fun i b => ∃ b', Nonempty (ExactPairing b b')
  have hB : ∀ i, IsPerfectCategory.{u} (perfectOn i) := fun i => by
    refine ⟨⟨PUnit, fun _ => 𝟙_ _, fun _ => hunit' i, fun b hb => hgen' i b (hb ⟨⟩)⟩,
      fun b => ?_, fun b => Iff.rfl⟩
    constructor
    · intro hb
      obtain ⟨x, hx⟩ : ∃ x : (underlying (D i).proj : SSet.{u + 1}) _⦋0⦌,
          hoObj x = (LD i).inv.obj b :=
        Truncated.HomotopyCategory.mk_surjective
          (V := (truncation 2).obj (underlying (D i).proj : SSet.{u + 1})) _
      have hb' : factorsFiniteSums.{u} _ (hoObj x) := by
        rw [show hoObj x = (LD i).inv.obj b from hx, hfin i]
        exact (factorsFiniteSums.{u} _).prop_of_iso
          ((cD i).app b).symm hb
      obtain ⟨y, ⟨p⟩⟩ := isDualisable_iff_exactPairing.1 (hdual i x hb')
      have j : b ≅ (underlyingToColours (D i)).obj (hoObj x) :=
        ((cD i).app b).symm ≪≫ (LD i).mapIso (eqToIso hx.symm) ≪≫
          eqToIso (congrArg (fun L => L.obj (hoObj x)) (hLD i))
      exact ⟨y, ⟨exactPairingCongrLeft j⟩⟩
    · rintro ⟨b', ⟨p⟩⟩
      exact factorsFiniteSums_of_exactPairing (hunit' i) b b'
  let perfect : ObjectProperty (Colours (isOperatorCategory_homotopyIndex C)) := fun x => ∀ i, perfectOn i ((l i).obj x)
  have h := isPerfectCategory_of_family adj' hcover' hcomm' hunit' hgen' hker'
    (perfect := perfect) (fun _ => Iff.rfl) hB
  have hvalue : ∀ i x, IsDualisable (D i).proj ((InfinityCat.underlyingMap (F i) (hF i).1).app _ x) ↔
      perfectOn i ((l i).obj ((underlyingToColours C).obj (hoObj x))) := fun i x => isDualisable_iff_exactPairing.trans
    (exists_congr fun y =>
      have j := (underlyingColoursIso (hF i)).app (Truncated.HomotopyCategory.mk x)
      ⟨fun ⟨p⟩ => ⟨@exactPairingCongrLeft _ _ _ _ _ _ p j.symm⟩,
        fun ⟨p⟩ => ⟨@exactPairingCongrLeft _ _ _ _ _ _ p j⟩⟩)
  refine ⟨perfect, h, fun x => forall_congr' fun i => (hvalue i x).symm, fun x hx => ?_⟩
  have hx' : IsDualisable C.proj x :=
    isDualisable_iff_exactPairing.2 ((h.dual_iff _).1 ((h.compact_iff _).1 (hLC ▸ hx)))
  refine isCardinalCompact_of_isDualisable_of_preservesColimits (C := C) hT ?_ hx'
  -- maps out of the structure sheaf commute with filtered colimits
  intro o ho
  refine isCardinalCompact_aleph0_of_homCommutes φ hst hspanC fun K hKs hK c y hc n => ?_
  have := hK.1
  have := isFilteredOrEmpty_homotopyCategory hK
  have : IsFiltered ((truncation 2).obj K).HomotopyCategory :=
    { nonempty := (SSet.IsCardinalFiltered.nonempty_vertex le_rfl hK).map
        Truncated.HomotopyCategory.mk }
  choose hsG htG using fun i => exists_isTriangulated_of_preservesSmallColimits
    (C := underlyingSSet (D i)) (D := underlyingSSet C) (hGc i) hzC (φD i) φ ⟨zD i, hzD i⟩
    (hasColimitsOfShape_of_isCocomplete (hD i).1.1.2.1 fun _ => inferInstance) (hdD i) hd
  refine homCommutes_of_family (fun i => adj i) hcover hcomm (fun w i m => ?_) n
  -- the image of the structure sheaf and its shifts are compact
  have hom : ∃ x' : (underlying (D i).proj : SSet.{u + 1}) _⦋0⦌,
      hoObj x' = ((restrictHo hF i).obj (hoObj o))⟦m⟧ :=
    Truncated.HomotopyCategory.mk_surjective
      (V := (truncation 2).obj (underlying (D i).proj : SSet.{u + 1})) _
  obtain ⟨x', hx''⟩ := hom
  have hdo : IsDualisable (D i).proj ((InfinityCat.underlyingMap (F i) (hF i).1).app _ o) := by
    refine isDualisable_map (C := C) (hF i) (isDualisable_iff_exactPairing.2 ⟨𝟙_ _, ?_⟩)
    obtain ⟨j⟩ := nonempty_objColour_iso_unit ho
    exact ⟨exactPairingCongrLeft j⟩
  have hm : SSet.IsCardinalCompact.{u} ℵ₀ x' := hcpt i x' (hdual i x' (by
    rw [hx'']
    exact (factorsFiniteSums.{u} _).le_shift m _
      (StableGeneration.factorsFiniteSums_of_isCardinalCompact (hD i).1.1.2.1 (hcpt i _ hdo))))
  rw [← hx'']
  -- a composite of restrictions and extensions preserves the colimit
  have hword : ∀ w : List ι, ∃ W : underlyingSSet C ⟶ underlyingSSet C,
      SSet.PreservesSmallColimits.{u} W ∧
      localisationWord (restrictHo hF) (fun i => (hoFunctor.map (G i)).toFunctor) w =
        (hoFunctor.map W).toFunctor := by
    intro w
    induction w with
    | nil => exact ⟨𝟙 _, PresentableObj.preservesSmallColimits_id _, by
        rw [hoFunctor.map_id]; rfl⟩
    | cons j w ih =>
      obtain ⟨W, hW, e⟩ := ih
      refine ⟨(InfinityCat.underlyingMap (F j) (hF j).1 ≫ G j) ≫ W,
        PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp (hFc j) (hGc j)) hW, ?_⟩
      rw [localisationWord, e, hoFunctor.map_comp, hoFunctor.map_comp]
      rfl
  obtain ⟨W, hW, eW⟩ := hword w
  rw [eW]
  have hWf := PresentableObj.preservesSmallColimits_comp hW (hFc i)
  have hc' := (preservesSmallColimits_iff _).1 hWf K hKs c y hc
  have hcomm₁ : (hoFunctor.map W).toFunctor ⋙ restrictHo hF i =
      (hoFunctor.map (W ≫ InfinityCat.underlyingMap (F i) (hF i).1)).toFunctor := by
    rw [hoFunctor.map_comp]; rfl
  rw [hcomm₁]
  exact .of_natIso (Functor.rightUnitor _) ((homCommutes_mapHomotopyCategory_comp_iff
    (W ≫ InfinityCat.underlyingMap (F i) (hF i).1) (𝟭 _) hc.1 hc'.1).2
      (homCommutes_of_isCardinalCompact hK hc' hm))

end DerivedGeometry.PerfectStacks
