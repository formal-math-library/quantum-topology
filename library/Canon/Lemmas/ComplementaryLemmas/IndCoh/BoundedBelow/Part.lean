import Canon.AlgebraicGeometry.IndCoh.TStructure
import Canon.Lemmas.ComplementaryLemmas.DGCategory.FullActions
import Canon.Lemmas.ComplementaryLemmas.StableBridge.HomotopyTStructure
import Canon.Lemmas.ComplementaryLemmas.StableBridge.Restriction
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.Objects

/-!
# The objects bounded below

The objects bounded below for a t-structure span a stable infinity-category, which inherits the
t-structure.  An action of a monoidal infinity-category restricts to an action of its compact
objects, if these keep the objects bounded below.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 4,
Section 2.2.4.

## Main definitions and results

* `ComplementaryLemmas.plusTStructure`: the t-structure on the objects bounded below.
* `ComplementaryLemmas.compactCoefficients`: the tensor product on compact objects.
* `ComplementaryLemmas.plusOfCompactAction`: the objects bounded below with the action.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Pretriangulated
open SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {C : SSet.{u}} (t : C.TStructure)

/-- The objects bounded below are closed under isomorphism. -/
theorem plus_of_iso {x y : C _⦋0⦌} (e : hoObj x ≅ hoObj y) (hx : t.plus x) : t.plus y :=
  hx.imp fun _ h ↦ TStructure.ge_of_iso t e h

/-- **The objects bounded below** span a stable infinity-category, with exact inclusion, and are
closed under fibres. -/
theorem isStableCategory_plus :
    IsStableCategory (InfinityCat.fullSubcomplex C {x | t.plus x} : SSet.{u}) ∧
      SSet.IsRightExact (InfinityCat.fullSubcomplex C {x | t.plus x}).ι ∧
        ∀ {a b c : C _⦋0⦌}, IsFiberSequence a b c → t.plus b → t.plus c → t.plus a := by
  have hC := isStableCategory_of_isStable t.isStable
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain ⟨T, -, hT⟩ := exists_triangulated_tStructure t (suspensionShiftIso hC) fun _ ↦ Iff.rfl
  have key (x : C _⦋0⦌) : t.plus x ↔ T.plus (hoObj x) :=
    ⟨fun ⟨n, hn⟩ ↦ ⟨-n, ⟨(hT _ x).2 hn⟩⟩, fun ⟨n, hn⟩ ↦ ⟨-n, (hT _ x).1 (by simpa using hn.ge)⟩⟩
  have h := FurtherTheorems.PerfectStacks.isStableCategory_of_isTriangulated hC
    (suspensionShiftIso hC) (fun _ h ↦ h) T.plus
  rw [← show {x | t.plus x} = {x | T.plus (hoObj x)} from Set.ext key] at h
  refine ⟨h.1, h.2, fun {a b c} h hb hc ↦ ?_⟩
  obtain ⟨F, hF, rfl, rfl, rfl⟩ := (isFiberSequence_iff hC).1 h
  obtain ⟨f, g, k, hT⟩ := exists_distTriang_of_isCoexactTriangle (φ := suspensionShiftIso hC)
    (fun _ ↦ Iff.rfl) hC hF
  exact (key _).2 (T.plus.ext_of_isTriangulatedClosed₁ _ hT ((key _).1 hb) ((key _).1 hc))

/-- **The t-structure on the objects bounded below.** -/
def plusTStructure : SSet.TStructure (InfinityCat.fullSubcomplex C {x | t.plus x} : SSet.{u}) :=
  restrictedTStructure (isStableCategory_of_isStable t.isStable) (isStableCategory_plus t).1
    (isStableCategory_plus t).2.1 (plus_of_iso t) t fun {n _ _ c} _ hc h hx ↦
      have hc' : t.plus c := ⟨-(n + 1), by rwa [neg_neg]⟩
      ⟨(isStableCategory_plus t).2.2 h hx hc', hc'⟩

/-- A functor to a full subcategory is right exact if it is so as a functor to the whole. -/
theorem isRightExact_of_comp_ι {D : SSet.{u}} [Quasicategory C] [Quasicategory D] {R : Set (C _⦋0⦌)}
    {F : D ⟶ (InfinityCat.fullSubcomplex C R : SSet.{u})}
    (hF : SSet.IsRightExact (F ≫ (InfinityCat.fullSubcomplex C R).ι)) : SSet.IsRightExact F :=
  (isRightExact_iff_isColimitCocone F).2 fun K _ h x hh ↦
    isColimitCocone_of_comp_fullSubcomplex_ι (h ≫ F) (F.app _ x)
      ((isRightExact_iff_isColimitCocone _).1 hF K h x hh)

variable {V : SSet.{u}} {μ : MonoidalData V}

/-- **The tensor product on compact objects**, when these contain the unit and their tensor
products. -/
def compactCoefficients [Quasicategory V] (μ : MonoidalData V)
    (hu : SSet.IsCompactObject.{w} μ.unit) (ht : ∀ x, SSet.IsCompactObject.{w} x → ∀ y,
      SSet.IsCompactObject.{w} y → SSet.IsCompactObject.{w} (μ.tensor.app (op ⦋0⦌) (x, y))) :
    CompactCoefficients.{w} μ where
  data := restrictedMonoidalData (S := {x | SSet.IsCompactObject.{w} x}) μ hu ht
  tensor_ι := rfl
  unit_ι := rfl
  associator_ι := rfl
  leftUnitor_ι := rfl
  rightUnitor_ι := rfl

variable (hV : IsStableCategory V) (D : SSet.DGCatTCont.{w} V μ)
  (ha : ∀ v, SSet.IsCompactObject.{w} v → ∀ x, D.t.plus x →
    D.t.plus (D.action.act.app (op ⦋0⦌) (v, x)))

/-- **The objects bounded below, with the action of the compact objects.** -/
def plusOfCompactAction (hu : SSet.IsCompactObject.{w} μ.unit) (ht : ∀ x,
      SSet.IsCompactObject.{w} x → ∀ y, SSet.IsCompactObject.{w} y →
        SSet.IsCompactObject.{w} (μ.tensor.app (op ⦋0⦌) (x, y))) :
    haveI := hV.quasicategory
    D.Plus (compactCoefficients μ hu ht) :=
  haveI := hV.quasicategory
  haveI := D.isStable.1
  { obj :=
      { carrier := (InfinityCat.fullSubcomplex D.carrier {x | D.t.plus x} : SSet.{u})
        isStable := isStable_of_isStableCategory (isStableCategory_plus D.t).1
        action := restrictedAction μ hu ht D.action ha
        exact_left := fun c ↦ by
          obtain ⟨hK, hι⟩ := FurtherTheorems.PerfectStacks.isStableCategory_compactObjects.{w} hV
          have := hK.quasicategory
          have h : SSet.IsRightExact ((InfinityCat.fullSubcomplex V _).ι ≫
              lift (𝟙 V) (const c.1) ≫ D.action.act) :=
            isRightExact_comp hι fun K _ ↦ D.continuous_left c.1 K fun _ ↦ inferInstance
          exact isExact_of_isRightExact hK (isStableCategory_plus D.t).1 (isRightExact_of_comp_ι h)
        exact_right := fun v ↦ by
          obtain ⟨hK, hι, -⟩ := isStableCategory_plus D.t
          have h : SSet.IsRightExact ((InfinityCat.fullSubcomplex D.carrier _).ι ≫
              lift (const v.1) (𝟙 _) ≫ D.action.act) :=
            isRightExact_comp hι fun K _ ↦ D.continuous_right v.1 K fun _ ↦ inferInstance
          exact isExact_of_isRightExact hK hK (isRightExact_of_comp_ι h)
        t := plusTStructure D.t
        isPlus := fun x ↦ (vertex_mem_fullSubcomplex_iff _).1 x.2
        exists_colimit := fun K hK p hfil hp ↦ by
          obtain ⟨d, hd⟩ := D.isCocomplete K hK (p ≫ (InfinityCat.fullSubcomplex D.carrier _).ι)
          have hd₀ := D.compatible K hK _ d hfil hd hp
          have hi := isFullInclusion_infinityCat_fullSubcomplex {x | D.t.plus x}
          obtain ⟨c, -, -, hc⟩ := hi.exists_isColimitCocone p hd
            (x := ⟨coconeApex d, (vertex_mem_fullSubcomplex_iff _).2 ⟨0, hd₀⟩⟩) rfl
          exact ⟨c, hc⟩
        compatible := fun K hK p c hfil hc hp ↦ by
          obtain ⟨d, hd⟩ := D.isCocomplete K hK (p ≫ (InfinityCat.fullSubcomplex D.carrier _).ι)
          have hd₀ := D.compatible K hK _ d hfil hd hp
          have h := mapsToColimit_fullSubcomplex_ι hd ⟨0, hd₀⟩ hc
          have h₀ := D.compatible K hK _ _ hfil ((mapsToColimit_iff _ c).1 h) hp
          rwa [coconeApex_coconeSpaceMap] at h₀ }
    ι := (InfinityCat.fullSubcomplex D.carrier {x | D.t.plus x}).ι
    mono_ι := inferInstance
    range_ι := Subfunctor.range_ι _
    linear := rfl
    associator_ι := rfl
    unitor_ι := rfl
    le_iff _ _ := Iff.rfl
    ge_iff _ _ := Iff.rfl }

end ComplementaryLemmas
