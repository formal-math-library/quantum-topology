import Canon.DerivedGeometry.CrystalComparison.DModuleFamily
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.QuasicoherentLocalization
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.TupleLocalization
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.UnitTuple
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.KFlatNerveLocalization
import Canon.Lemmas.InfinityCat.FibreLocalization
import Canon.Lemmas.InfinityCat.RelativeLocalization.ProductBase

/-!
# The fibres of the family of derived categories of D-modules

The family of derived infinity-categories of left D-modules on smooth schemes is a coCartesian
fibration.  Its fibre over a quasi-compact separated scheme is the localisation of all complexes of
quasi-coherent D-modules at the quasi-isomorphisms, and its transport is given by the inverse images
and tensor products of K-flat complexes.

## Main results

* `DerivedGeometry.IsDerivedDModuleFamily.exists_isLocalization_complexes`: the fibre is the derived
  category.
* `DerivedGeometry.IsDerivedDModuleFamily.isCoCartesianEdge_app`: derived inverse images and tensor
  products.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry
open CochainComplex HomologicalComplex InfinityCat.RelativeLocalization
open AlgebraicGeometry.Scheme (operatorBase)
open DerivedGeometry.SmoothCrystals

namespace InfinityCat.RelativeLocalization

/-- Localising a fibre at a stable class is localising a category that is equivalent to it. -/
theorem isLocalizationAt_nerveMap_comp_of_isEquivalence {A D I : Type (u + 1)} [Category.{u} A]
    [Category.{u} D] [Category.{u} I] {p : D ⥤ I} {V : MorphismProperty D}
    (hV : IsStableVertical p V) {i : I} {N : SSet.{u + 1}} [Quasicategory N]
    {l : nerve (p.Fiber i) ⟶ N}
    (hl : IsLocalizationAt (nerveEdges (V.inverseImage Functor.Fiber.fiberInclusion)) l)
    (F : A ⥤ p.Fiber i) [F.IsEquivalence] {W : MorphismProperty A}
    (hF : ∀ ⦃K M : A⦄ (φ : K ⟶ M),
      V.inverseImage Functor.Fiber.fiberInclusion (F.map φ) ↔ W φ) :
    IsLocalizationAt (nerveEdges W) (nerveMap F ≫ l) := by
  let e := F.asEquivalence
  have hiso : ∀ {a b : p.Fiber i} (f : a ⟶ b) [IsIso f],
      V.inverseImage Functor.Fiber.fiberInclusion f := fun {a b} f hf => by
    have : IsIso f.1 := inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map f))
    refine hV.iso f.1 ?_
    obtain ⟨a, ha⟩ := a
    have := f.2
    exact ha.symm ▸ this
  refine isLocalizationAt_nerveMap_comp_of_deformation hl F e.inverse
    (fun K M φ hφ => (hF φ).2 hφ) (fun a b f hf => (hF _).1 ?_) e.unit
    (fun K => (hF _).1 (hiso (F.map (e.unit.app K)))) e.counitInv fun a => hiso (e.counitInv.app a)
  rw [show F.map (e.inverse.map f) = e.counit.app a ≫ f ≫ e.counitInv.app b from
    e.fun_inv_map a b f]
  exact hV.comp _ _ (hiso (e.counit.app a)) (hV.comp f.1 _ hf (hiso (e.counitInv.app b)))

end InfinityCat.RelativeLocalization

namespace DerivedGeometry

variable {k : Type u} [Field k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

namespace DModuleTuple

variable (X : P.FullSubcategory)

/-- The quasi-isomorphisms between K-flat complexes of D-modules. -/
abbrev kFlatQuasiIso : MorphismProperty (isKFlatDModuleComplex X.obj).FullSubcategory :=
  fun _ _ φ => QuasiIso φ.hom

/-- The complexes of D-modules on `X` as tuples of length one in the fibre of all tuples. -/
def singleFiber : (isKFlatDModuleComplex X.obj).FullSubcategory ⥤
    (proj (P := P)).Fiber ((op X, FinPtd.of 1) : _ × FinPtd.{u + 1}) :=
  Functor.pi' (fun _ : Fin 1 => 𝟭 _) ⋙ tupleFunctor X 1

/-- Over smooth schemes they are all tuples in that fibre. -/
theorem isEquivalence_singleFiber [CharZero k] [hP : ∀ X : P.FullSubcategory, Smooth X.obj.hom] :
    (singleFiber X).IsEquivalence := by
  have := isEquivalence_tupleFunctor (X := X) (n := 1) fun X hX => hP ⟨X, hX⟩
  have : (Functor.pi' fun _ : Fin 1 =>
      𝟭 (isKFlatDModuleComplex X.obj).FullSubcategory).IsEquivalence :=
    { faithful := ⟨fun h => congrFun h 0⟩
      full := ⟨fun f => ⟨f 0, funext fun i => by obtain rfl := Subsingleton.elim i 0; rfl⟩⟩
      essSurj := ⟨fun Y =>
        ⟨Y 0, ⟨Pi.isoMk fun i => eqToIso (congrArg Y (Subsingleton.elim 0 i))⟩⟩⟩ }
  exact inferInstanceAs (Functor.pi' (fun _ : Fin 1 => 𝟭 _) ⋙ tupleFunctor X 1).IsEquivalence

/-- Their inclusion into all tuples. -/
theorem singleFiber_comp_fiberInclusion :
    singleFiber X ⋙ Functor.Fiber.fiberInclusion = single X :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ φ =>
    heq_of_eq (singleMap_eq_tupleMap X φ).symm

/-- A map of complexes is a quasi-isomorphism exactly when it is one as a map of tuples. -/
theorem verticalPart_tupleMap_single_iff {K M : (isKFlatDModuleComplex X.obj).FullSubcategory}
    (φ : K ⟶ M) :
    verticalPart (proj (P := P)) (quasiIso P) (tupleMap fun _ : Fin 1 => φ) ↔ QuasiIso φ.hom :=
  (verticalPart_quasiIso_tupleMap_iff fun _ : Fin 1 => φ).trans
    ((forall_const (Fin 1)).trans ((HomologicalComplex.mem_quasiIso_iff _).trans
      (HomologicalComplex.quasiIso_map_iff_of_preservesHomology φ.hom (forgetAction X.obj))))

/-- The same in the fibre. -/
theorem inverseImage_singleFiber_map_iff {K M : (isKFlatDModuleComplex X.obj).FullSubcategory}
    (φ : K ⟶ M) :
    (verticalPart (proj (P := P)) (quasiIso P)).inverseImage
      Functor.Fiber.fiberInclusion ((singleFiber X).map φ) ↔ kFlatQuasiIso X φ :=
  (iff_of_eq (congrArg (@verticalPart _ _ _ _ (proj (P := P)) (quasiIso P) ⟨X, 1, fun _ => K⟩
    ⟨X, 1, fun _ => M⟩) (rfl : ((singleFiber X).map φ).1 = tupleMap fun _ : Fin 1 => φ))).trans
      (verticalPart_tupleMap_single_iff X φ)

end DModuleTuple

namespace IsDerivedDModuleFamily

variable [CharZero k] [hP : ∀ X : P.FullSubcategory, Smooth X.obj.hom]

include hP in
/-- Localising at quasi-isomorphisms is localising at those over identities. -/
theorem isLocalizationAt_verticalPart_iff {E : SSet.{u + 1}} [Quasicategory E]
    (L : nerve (DModuleTuple P) ⟶ E) :
    IsLocalizationAt (nerveEdges (verticalPart DModuleTuple.proj (DModuleTuple.quasiIso P))) L ↔
      IsLocalizationAt (nerveEdges (DModuleTuple.quasiIso P)) L :=
  isLocalizationAt_vertical_iff.{u, u + 1} (p := DModuleTuple.proj (P := P))
    (W := DModuleTuple.quasiIso P)
    (DModuleTuple.hasCoCartesianLifts_of_smooth fun X hX => hP ⟨X, hX⟩)
    (fun _ _ f hf => Scheme.KFlatTuple.isIso_map_proj_of_quasiIso (f := f.1) hf) L

variable {E : SSet.{u + 1}} {L : nerve (DModuleTuple P) ⟶ E} {q : E ⟶ operatorBase P}

/-- A family is a localisation in the sense of homotopy categories. -/
theorem isLocalizationAt (hq : IsDerivedDModuleFamily L q) :
    IsLocalizationAt (nerveEdges (DModuleTuple.quasiIso P)) L :=
  have := hq.isLocalization.1
  isLocalizationAt_mem_of_isLocalization hq.isLocalization

/-- Every family is a coCartesian fibration. -/
theorem isCoCartesianFibration (hq : IsDerivedDModuleFamily L q) : IsCoCartesianFibration q := by
  have := hq.isLocalization.1
  exact (exists_fibre_localization
    (DModuleTuple.hasCoCartesianLifts_of_smooth fun X hX => hP ⟨X, hX⟩)
    (DModuleTuple.isStableVertical_verticalPart fun X hX => hP ⟨X, hX⟩) hq.comp_proj
    ((isLocalizationAt_verticalPart_iff L).2 hq.isLocalizationAt)).1

/-- **Derived inverse images and tensor products** are given by those of K-flat complexes. -/
theorem isCoCartesianEdge_app (hq : IsDerivedDModuleFamily L q) {A B : DModuleTuple P} (f : A ⟶ B)
    (hf : DModuleTuple.proj.{u}.IsStronglyCocartesian (DModuleTuple.proj.{u}.map f) f) :
    IsCoCartesianEdge q (L.app _ (ComposableArrows.mk₁ f)) :=
  have : Quasicategory E := hq.isLocalization.1
  isCoCartesianEdge_app_mk₁ (DModuleTuple.hasCoCartesianLifts_of_smooth fun X hX => hP ⟨X, hX⟩)
    (DModuleTuple.isStableVertical_verticalPart fun X hX => hP ⟨X, hX⟩) hq.comp_proj
    ((isLocalizationAt_verticalPart_iff L).2 hq.isLocalizationAt) f hf

variable (X : P.FullSubcategory)

/-- The part of a family over `X` and one point. -/
abbrev fibreAt (q : E ⟶ operatorBase P) (X : P.FullSubcategory) : SSet.{u + 1} :=
  (fibre q (nerveEquiv.symm ((op X, FinPtd.of 1) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})) :
    SSet.{u + 1})

/-- The K-flat complexes of D-modules on `X`, in the part of a family over `X` and one point. -/
def singles (hq : IsDerivedDModuleFamily L q) :
    nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ fibreAt q X :=
  nerveMap (DModuleTuple.singleFiber X) ≫ fibreLift hq.comp_proj _

/-- They are the tuples of length one. -/
theorem singles_ι (hq : IsDerivedDModuleFamily L q) :
    hq.singles X ≫ (fibre q _).ι = nerveMap (DModuleTuple.single X) ≫ L := by
  rw [singles, Category.assoc, fibreLift_ι, ← Category.assoc,
    ← DModuleTuple.singleFiber_comp_fiberInclusion]
  rfl

/-- The part of a family over a scheme and one point is the localisation of the K-flat complexes of
D-modules at the quasi-isomorphisms. -/
theorem isLocalizationAt_singles (hq : IsDerivedDModuleFamily L q) :
    IsLocalizationAt (nerveEdges (DModuleTuple.kFlatQuasiIso X)) (hq.singles X) := by
  have : Quasicategory E := hq.isLocalization.1
  have hW := DModuleTuple.isStableVertical_verticalPart fun X hX => hP ⟨X, hX⟩
  have : Quasicategory (fibreAt q X) :=
    @InfinityCat.quasicategory_fibre _ _ q hq.isCoCartesianFibration.1 _
  have := DModuleTuple.isEquivalence_singleFiber X
  exact isLocalizationAt_nerveMap_comp_of_isEquivalence hW (isLocalizationAt_fibreLift
    (DModuleTuple.hasCoCartesianLifts_of_smooth fun X hX => hP ⟨X, hX⟩) hW hq.comp_proj
    ((isLocalizationAt_verticalPart_iff L).2 hq.isLocalizationAt) (op X, FinPtd.of 1))
    (DModuleTuple.singleFiber X) fun _ _ φ => DModuleTuple.inverseImage_singleFiber_map_iff X φ

/-- **Over a quasi-compact separated scheme the fibre is the derived category**: the localisation of
all complexes of quasi-coherent D-modules at the quasi-isomorphisms. -/
theorem exists_isLocalization_complexes (hq : IsDerivedDModuleFamily L q) [X.obj.left.IsSeparated]
    [CompactSpace X.obj.left] :
    ∃ j : nerve (CochainComplex (DModule X.obj) ℤ) ⟶ fibreAt q X,
      InfinityCat.IsLocalization j {e | qcQuasiIso X.obj (e : ComposableArrows _ 1).hom} ∧
      AreNaturallyEquivalentOver q (nerveMap (fromKFlat X.obj) ≫ j ≫ (fibre q _).ι)
        (nerveMap (DModuleTuple.single X) ≫ L) := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory E := hq.isLocalization.1
  have : Quasicategory (fibreAt q X) := InfinityCat.quasicategory_fibre q _
  have hl := hq.isLocalizationAt_singles X
  have hW : DModuleTuple.kFlatQuasiIso X =
      (qcQuasiIso X.obj).inverseImage (fromKFlat X.obj) := by
    ext K M φ
    exact ((MorphismProperty.arrow_mk_iso_iff (HomologicalComplex.quasiIso _ _)
      (Arrow.isoMk ((fromKFlatIso X.obj).app K) ((fromKFlatIso X.obj).app M)
        ((fromKFlatIso X.obj).hom.naturality φ).symm)).trans
        (HomologicalComplex.mem_quasiIso_iff _)).symm
  rw [hW] at hl
  obtain ⟨R, S, M, r, t, τ, σ, hR, hr, ht, hτ, hσ⟩ := exists_kFlatResolution_inverse X.obj
  have hL : IsLocalizationAt (nerveEdges (qcQuasiIso X.obj)) (nerveMap R ≫ hq.singles X) :=
    isLocalizationAt_nerveMap_comp_of_zigzag hl R (fromKFlat X.obj) hR (fun _ _ _ hf ↦ hf) t r
      ht hr σ τ hσ hτ
  have h₁ := natEquiv_nerveMap_comp_of_app hl.1 τ hτ
  have h₂ := natEquiv_nerveMap_comp_of_app hl.1 σ hσ
  have heq : AreNaturallyEquivalent (nerveMap (fromKFlat X.obj ⋙ R) ≫ hq.singles X)
      (hq.singles X) :=
    CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv
      (CobordismGeneral.Localisation.natEquiv_trans h₁
        (CobordismGeneral.Localisation.natEquiv_symm h₂))
  refine ⟨nerveMap R ≫ hq.singles X, isLocalization_of_isLocalizationAt_mem hL, ?_⟩
  rw [← hq.singles_ι X]
  exact Scheme.areNaturallyEquivalentOver_fibre_ι heq

end IsDerivedDModuleFamily

end DerivedGeometry

end
