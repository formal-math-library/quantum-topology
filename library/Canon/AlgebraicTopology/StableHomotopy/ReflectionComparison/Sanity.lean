import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.TheorySpaces.Sanity
import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive.Sanity
import Canon.Lemmas.Supplements.TheorySpaces.TargetInvariance
import Canon.Lemmas.FurtherNotions.CharacterDual.SerreFiniteness
import Canon.Lemmas.FurtherNotions.TheorySpaces.ComparisonClass
import Canon.Lemmas.FurtherNotions.TheorySpaces.ComparisonRelation
import Canon.Lemmas.FurtherNotions.TheorySpaces.MapComponents
import Canon.Lemmas.FurtherNotions.TheorySpaces.StabilizationInvariance
import Canon.Lemmas.FurtherNotions.TheorySpaces.StableClass
import Canon.Lemmas.FurtherNotions.TheorySpaces.TheoryClass
import Canon.Lemmas.FurtherProofs.ReflectionComparison.KilledClass
import Canon.Lemmas.StableHomotopy.StemCharacter
import Canon.Models.FurtherProofs.AndersonRestriction

/-!
# Tests for the stabilization sequence and the comparison with stable theories

* The target of `toStableSpan` is the stable span and both its legs are weak equivalences, as is
  the right leg of the source; the map has the stabilization maps as components, is injective on
  the bulk and on the middle and collapses no class with `|v| < 1`; on the sheet `s = 1` its
  composite to the twist is the identity smashed with the defining inclusion. The second map of
  (8.1) that it determines is unique and an isomorphism after restriction to the colimit. The
  first map is the zigzag of the splitting, invertible for `SO(m)` in dimension one. On underlying
  spectra the two maps have the values read from the stabilisers on the sheet `s = 1`.
* The map (8.18) takes a stable theory to one whose positive part is its restriction, and whose
  theory with reflection structure comes from one on `MTH^β` that is constant on the middle of the
  stable span. Each stable class has exactly one image. The positive part of the image of a class is
  its restriction, and its theory with reflection structure is the composite of the second map of
  (8.1) with the twist of the class.
* In dimension `n ≥ 3` a symmetry type has a stabilization, and the spaces and the map (8.18) do not
  depend on it. For `SO(m)` in dimension one the map (8.18) is not bijective on components.
-/

namespace SymmetryType.ReflectionComparisonSanity

open Matrix CategoryTheory StiefelThom SymmetryType.Stabilization
    SymmetryType.ReflectionPositiveSanity

noncomputable section

/-! ### The sequence -/

section Sequence

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

/-- The sequence goes from the span of dimension `n`, whose right leg is a weak equivalence, to the
stable span, both of whose legs are. -/
theorem toStableSpan_ends :
      GSpectrum.borelWeakEquivalences ℤˣ (L.span 0).proj ∧
      GSpectrum.borelWeakEquivalences ℤˣ L.stableSpan.incl ∧
      GSpectrum.borelWeakEquivalences ℤˣ L.stableSpan.proj :=
  ⟨L.borelWeakEquivalences_span_proj 0, L.borelWeakEquivalences_stableSpan_incl,
    L.borelWeakEquivalences_stableSpan_proj⟩

/-- The map from the span in dimension `n` to the stable span has the stabilization map, the map
to the colimit and the defining inclusion as components. -/
theorem toStableSpan_components :
    PositivitySpan.Hom.bulk L.stageToStableSpan = T.toEquivariantMadsenTillmann 0 ∧
    PositivitySpan.Hom.boundary L.stageToStableSpan =
      GSpectrum.colimitIncl _ (fun k => (L.spanMap k).boundary) 0 ∧
    PositivitySpan.Hom.positive L.stageToStableSpan =
      SequentialSpectrum.shiftOneMap (T.lowerToStable 0) :=
  ⟨rfl, rfl, rfl⟩

/-- The composite of the two maps of (8.1) is the twist of the defining inclusion. -/
theorem toStableSpan_composite :
    PositivitySpan.Hom.boundary L.stageToStableSpan ≫ L.stableSpan.incl =
        (L.span 0).incl ≫ T.toEquivariantMadsenTillmann 0 ∧
    PositivitySpan.Hom.boundary L.stageToStableSpan ≫ L.stableSpan.proj =
      (L.span 0).proj ≫
        GSpectrum.signLoopFunctor.map (SequentialSpectrum.shiftOneMap (T.lowerToStable 0)) :=
  ⟨rfl, rfl⟩

/-- The map to the stable span collapses no class with `|v| < 1`. -/
theorem toStableSpan_positive_mk_ne_base (q : ℕ) (x : LowerDisc T 0 (q + 1))
    (hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1) :
    SequentialSpectrum.Hom.app (PositivitySpan.Hom.positive L.stageToStableSpan) q
        (lowerMk T 0 (q + 1) x) ≠ T.madsenTillmann.shiftOne.base q :=
  lowerToStable_mk_ne_base T 0 (q + 1) x hx

/-- The map to the stable span is injective on the bulk and on the middle: the first stage is a
part of the colimit. -/
theorem toStableSpan_injective (q : ℕ) :
    Function.Injective
        (SequentialSpectrum.Hom.app (PositivitySpan.Hom.bulk L.stageToStableSpan).hom q) ∧
      Function.Injective
        (SequentialSpectrum.Hom.app (PositivitySpan.Hom.boundary L.stageToStableSpan).hom q) :=
  ⟨GSpectrum.colimitIncl_app_injective _ _ q
      (fun j => (T.isClosedEmbedding_equivariantSuspensionMap_app j q).injective) 0,
    GSpectrum.colimitIncl_app_injective _ _ q
      (fun j => (L.isClosedEmbedding_splitMap_app j q).injective) 0⟩

/-- On the sheet `s = 1` the composite of the two maps of (8.1) is the inclusion of
`Σ^{n-1} MTH_{n-1}` into `MTH`, the unit `X → Ω (X ∧ S¹)` and the circle as a new coordinate: the
identity of the twist smashed with the defining inclusion. -/
theorem toStableSpan_sheet :
    L.sheet 0 ≫ (PositivitySpan.Hom.boundary L.stageToStableSpan).hom ≫ L.stableSpan.proj.hom =
      T.lowerToStable 0 ≫ T.madsenTillmann.loopUnit ≫
        SequentialSpectrum.loopMap T.madsenTillmannShift :=
  L.sheet_stableSpan_proj 0

/-- The values of the two maps of (8.1) on underlying spectra, read from the stabilisers and not
from the zigzags: after the unit `X → Ω (X ∧ S¹)` the first is the inclusion of the sheet `s = 1`,
and on that sheet the second is the defining inclusion into `MTH` followed by the unit. -/
theorem toStableSpan_values :
    SequentialSpectrum.toHomotopyCategory.map (T.lowerSpectrum 0).loopUnit ≫
        GSpectrum.hoForget.map (ReflectionLift.toStableSpan T).1.1 =
      SequentialSpectrum.toHomotopyCategory.map (T.lowerToKernel 0 ≫ T.kernelSheet 0) ∧
    SequentialSpectrum.toHomotopyCategory.map (T.lowerToKernel 0 ≫ T.kernelSheet 0) ≫
        GSpectrum.hoForget.map (ReflectionLift.toStableSpan T).1.2 =
      SequentialSpectrum.toHomotopyCategory.map
        (T.lowerToStable 0 ≫ T.madsenTillmann.loopUnit) := by
  let L := T.reflectionLift
  let Q := GSpectrum.toBorelHomotopyCategory ℤˣ
  let F := GSpectrum.hoForget (G := ℤˣ)
  let P := SequentialSpectrum.toHomotopyCategory
  let X := T.lowerSpectrum 0
  let p := Localization.Construction.wIso (L.span 0).proj (L.borelWeakEquivalences_span_proj 0)
  have hl : X.loopUnit ≫ (ReflectionLift.lowerTwistToShift T).hom =
      L.sheet 0 ≫ (L.span 0).proj.hom :=
    Eq.trans rfl (L.sheet_proj 0).symm
  have h₁ : P.map X.loopUnit ≫ F.map (ReflectionLift.toStableSpan T).1.1 =
      P.map (T.lowerToKernel 0 ≫ T.kernelSheet 0) := by
    have e : F.map (ReflectionLift.toStableSpan T).1.1 =
        P.map (ReflectionLift.lowerTwistToShift T).hom ≫ F.map p.inv ≫
          P.map (L.span 0).incl.hom :=
      (F.map_comp _ _).trans (congrArg (_ ≫ ·) (F.map_comp _ _))
    rw [e]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((P.map_comp _ _).symm.trans ((congrArg P.map hl).trans (P.map_comp _ _)))).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (P.map (L.sheet 0) ≫ ·)
      ((F.mapIso p).hom_inv_id_assoc (P.map (L.span 0).incl.hom))).trans ?_)
    exact (P.map_comp _ _).symm.trans (congrArg P.map (L.sheet_comp_splitToBulk 0))
  refine ⟨h₁, (congrArg (· ≫ F.map (ReflectionLift.toStableSpan T).1.2) h₁.symm).trans ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (P.map X.loopUnit ≫ ·)
    ((F.map_comp _ _).symm.trans (congrArg F.map (ReflectionLift.toStableSpan T).2))).trans ?_)
  exact (P.map_comp _ _).symm.trans (congrArg P.map
    (SequentialSpectrum.loopUnit_naturality (T.lowerToStable 0)).symm)


/-- The second map of (8.1): the bulk component of `stageToStableSpan`, followed by the inverse of
the left leg of the stable span and then by its right leg, is a map from `Σⁿ MTH_n^β` to the twist
of `MTH` in the homotopy category, whose composite with the first map is the twist of the defining
inclusion. The map of `MTH^β` that does this is the only one, and it is an isomorphism. -/
theorem existsUnique_secondMap :
    ∃! e : (GSpectrum.borelWeakEquivalences ℤˣ).Q.obj L.stableSpan.bulk ⟶
        (GSpectrum.borelWeakEquivalences ℤˣ).Q.obj
          (GSpectrum.signLoopFunctor.obj L.stableSpan.positive),
      (GSpectrum.borelWeakEquivalences ℤˣ).Q.map L.stableSpan.incl ≫ e =
          (GSpectrum.borelWeakEquivalences ℤˣ).Q.map L.stableSpan.proj ∧
        IsIso e ∧
        (GSpectrum.borelWeakEquivalences ℤˣ).Q.map (L.span 0).incl ≫
            ((GSpectrum.borelWeakEquivalences ℤˣ).Q.map L.stageToStableSpan.bulk ≫ e) =
          (GSpectrum.borelWeakEquivalences ℤˣ).Q.map ((L.span 0).proj ≫
            GSpectrum.signLoopFunctor.map L.stageToStableSpan.positive) := by
  let Q := (GSpectrum.borelWeakEquivalences ℤˣ).Q
  have := Localization.inverts Q (GSpectrum.borelWeakEquivalences ℤˣ) L.stableSpan.incl
    L.borelWeakEquivalences_stableSpan_incl
  have := Localization.inverts Q (GSpectrum.borelWeakEquivalences ℤˣ) L.stableSpan.proj
    L.borelWeakEquivalences_stableSpan_proj
  refine ⟨inv (Q.map L.stableSpan.incl) ≫ Q.map L.stableSpan.proj,
    ⟨IsIso.hom_inv_id_assoc _ _, inferInstance, ?_⟩, ?_⟩
  · have h1 : Q.map (L.span 0).incl ≫ Q.map L.stageToStableSpan.bulk =
        Q.map L.stageToStableSpan.boundary ≫ Q.map L.stableSpan.incl :=
      (Q.map_comp _ _).symm.trans ((congrArg Q.map L.stageToStableSpan.incl_comm).trans
        (Q.map_comp _ _))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
    refine (Category.assoc _ _ _).trans
      ((congrArg (Q.map L.stageToStableSpan.boundary ≫ ·)
        (@IsIso.hom_inv_id_assoc _ _ _ _ (Q.map L.stableSpan.incl) (Localization.inverts Q _ _
        L.borelWeakEquivalences_stableSpan_incl) _ _)).trans ?_)
    exact (Q.map_comp _ _).symm.trans (congrArg Q.map L.stageToStableSpan.proj_comm.symm)
  · rintro e ⟨he, -, -⟩
    exact (IsIso.eq_inv_comp _).2 he

/-- The first map of (8.1) is the zigzag of the splitting: after the equivalence of the twist of
`Σ^{n-1} MTH_{n-1}` with the loops in its shift and the right leg of the span, it is the left
leg. -/
theorem toStableSpan_first :
    ∃ a : (GSpectrum.toBorelHomotopyCategory ℤˣ).obj
          ((GSpectrum.trivial ℤˣ).obj (T.lowerSpectrum 0)).gammaTwist ≅
        (GSpectrum.toBorelHomotopyCategory ℤˣ).obj
          (GSpectrum.signLoopFunctor.obj (L.span 0).positive),
      a.hom = (GSpectrum.toBorelHomotopyCategory ℤˣ).map (ReflectionLift.lowerTwistToShift T) ∧
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map (L.span 0).proj ≫ a.inv ≫
        (ReflectionLift.toStableSpan T).1.1 =
        (GSpectrum.toBorelHomotopyCategory ℤˣ).map (L.span 0).incl := by
  obtain rfl : L = T.reflectionLift := Subsingleton.elim _ _
  let L := T.reflectionLift
  have hl : GSpectrum.borelWeakEquivalences ℤˣ (ReflectionLift.lowerTwistToShift T) :=
    MorphismProperty.comp_mem _ _ _
      (borelWeakEquivalences_gammaTwistToSignLoop _)
      ((SequentialSpectrum.weakEquivalences_loopMap_iff (f := _)).2
        (weakEquivalences_suspensionToShift _))
  refine ⟨Localization.Construction.wIso (ReflectionLift.lowerTwistToShift T) hl, rfl, ?_⟩
  refine (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc
    (Localization.Construction.wIso (ReflectionLift.lowerTwistToShift T) hl) _)).trans ?_
  exact Iso.hom_inv_id_assoc
    (Localization.Construction.wIso (L.span 0).proj (L.borelWeakEquivalences_span_proj 0)) _

/-- For `SO(m)` in dimension one the first map of (8.1) is an isomorphism: the twist of
`MTH_0` is `Σ MTH_1^β`. -/
theorem isIso_toStableSpan_first_special :
    IsIso (ReflectionLift.toStableSpan (Stabilization.special (0 + 1))).1.1 := by
  let L := (Stabilization.special (0 + 1)).reflectionLift
  obtain ⟨a, -, ha⟩ := toStableSpan_first L
  have := (GSpectrum.borelWeakEquivalences ℤˣ).Q_inverts _ (L.borelWeakEquivalences_span_proj 0)
  have := (GSpectrum.borelWeakEquivalences ℤˣ).Q_inverts _
    (borelWeakEquivalences_span_incl_special L)
  have : IsIso ((GSpectrum.toBorelHomotopyCategory ℤˣ).map (L.span 0).proj ≫ a.inv ≫
      (ReflectionLift.toStableSpan (Stabilization.special (0 + 1))).1.1) := ha ▸ this
  have := IsIso.of_isIso_comp_left ((GSpectrum.toBorelHomotopyCategory ℤˣ).map (L.span 0).proj)
    (a.inv ≫ (ReflectionLift.toStableSpan (Stabilization.special (0 + 1))).1.1)
  exact IsIso.of_isIso_comp_left a.inv _

/-- The second map of (8.1) is the stabilization map to `MTH^β` followed by an isomorphism
`MTH^β ≅ MTH^γ`, that of Proposition 8.2, which carries the left leg of the stable span to the
right one. -/
theorem toStableSpan_second :
    ∃ e : (GSpectrum.toBorelHomotopyCategory ℤˣ).obj T.equivariantMadsenTillmann ≅
        (GSpectrum.toBorelHomotopyCategory ℤˣ).obj
          ((GSpectrum.trivial ℤˣ).obj T.madsenTillmann).gammaTwist,
      (ReflectionLift.toStableSpan T).1.2 =
        (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.toEquivariantMadsenTillmann 0) ≫ e.hom ∧
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map L.stableSpan.incl ≫ e.hom ≫
          (GSpectrum.toBorelHomotopyCategory ℤˣ).map (ReflectionLift.stableTwistToShift T) =
        (GSpectrum.toBorelHomotopyCategory ℤˣ).map L.stableSpan.proj := by
  obtain rfl : L = T.reflectionLift := Subsingleton.elim _ _
  let L := T.reflectionLift
  let i := Localization.Construction.wIso L.stableSpan.incl L.borelWeakEquivalences_stableSpan_incl
  let p := Localization.Construction.wIso L.stableSpan.proj L.borelWeakEquivalences_stableSpan_proj
  let s := Localization.Construction.wIso (ReflectionLift.stableTwistToShift T)
    ReflectionLift.borelWeakEquivalences_stableTwistToShift
  refine ⟨i.symm ≪≫ p ≪≫ s.symm, rfl, ?_⟩
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (i.inv ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (p.hom ≫ ·) s.inv_hom_id).trans (Category.comp_id _)))))).trans ?_
  exact i.hom_inv_id_assoc _

end Sequence

/-! ### The comparison with stable theories -/

section Comparison

open HigherCat CobordismProgram Supplements FurtherNotions.TheorySpaces
  FurtherNotions.TheorySpacesSanity
open FurtherTheory.FusionLoops.HigherCat (mapπ₀_eq_of_homotopyClass_mk_eq)

/-- The components of the space of maps are the classes of maps, and the component of the class of a
map of spectra is that of the map. -/
theorem componentOfClass_values {X Y : SequentialSpectrum.{0}} :
    Function.Bijective (componentOfClass (X := X) (Y := Y)) ∧
      ∀ f : X ⟶ Y, componentOfClass (SequentialSpectrum.toHomotopyCategory.map f) =
        componentOf f :=
  ⟨bijective_componentOfClass, componentOfClass_map⟩

/-- Under a map out of a space of maps each class has exactly one image. -/
theorem existsUnique_isImageUnder {X Y : SequentialSpectrum.{0}} {Z : SSet.{0}}
    (c : HomotopyClass (spectrumMaps X Y) Z) (u : SequentialSpectrum.HomotopyClasses X Y) :
    ∃! x, IsImageUnder c u x := by
  obtain ⟨f, hf⟩ := Quot.exists_rep c
  refine ⟨_, ⟨f, hf, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact congrFun (mapπ₀_eq_of_homotopyClass_mk_eq (hg.trans hf.symm)) _

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift) {J : SequentialSpectrum.{0}}

variable (T) in
/-- The equivalence `Σ^{n-1} MTH_{n-1} → Ω (Σ^{n-1} MTH_{n-1}[1])`. -/
def lowerToLoopShift : T.lowerSpectrum 0 ⟶ (T.lowerSpectrum 0).shiftOne.loop :=
  (T.lowerSpectrum 0).loopUnit ≫ SequentialSpectrum.loopMap (lowerShift T 0)

theorem weakEquivalences_lowerToLoopShift :
    SequentialSpectrum.weakEquivalences (lowerToLoopShift T) :=
  MorphismProperty.comp_mem _ _ _ (SequentialSpectrum.weakEquivalences_loopUnit _)
    ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2 (weakEquivalences_suspensionToShift _))

/-- The map of the positive part of the restriction of a theory is the restriction of that of the
theory. -/
theorem map_comp_positiveMap (A : SequentialSpectrum.{0})
    {X X' : PositivitySpan GSpectrum.signLoopFunctor} (f : X ⟶ X') {P P' : SequentialSpectrum.{0}}
    (g : P ⟶ X.positive.loop) (g' : P' ⟶ X'.positive.loop) (k : P ⟶ P')
    (e : g ≫ SequentialSpectrum.loopMap f.positive = k ≫ g') :
    ((spanTheories A).map f.op).left ≫ positiveTheory A X ≫ positiveMaps.toMap _ A ≫
        restriction g A =
      (positiveTheory A X' ≫ positiveMaps.toMap _ A ≫ restriction g' A) ≫ restriction k A := by
  have h : positiveMaps.restrict (SequentialSpectrum.loopMap f.positive) A ≫
      positiveMaps.toMap _ A = positiveMaps.toMap _ A ≫ restriction _ A :=
    positiveMaps.restrict_toMap _ A
  rw [← Category.assoc, map_comp_positiveTheory, Category.assoc, reassoc_of% h, ← restriction_comp,
    e, restriction_comp, Category.assoc, Category.assoc]

variable (J) in
/-- The positive part of a theory, a map out of `Σ^{n-1} MTH_{n-1}`. -/
def lowerPart : theoriesInto L J ⟶ spectrumMaps (T.lowerSpectrum 0) (theoryTarget m J) :=
  positiveTheory (theoryTarget m J) (L.span 0) ≫ positiveMaps.toMap _ _ ≫
    restriction (lowerToLoopShift T) _

theorem stablePart_eq_positiveTheory (A : SequentialSpectrum.{0}) :
    stablePart L A = positiveTheory A L.stableSpan ≫ positiveMaps.toMap _ A ≫
      restriction (toLoopShift T) A := by
  rw [positiveTheory_eq]
  exact Category.assoc _ _ _

/-- Reading the circle as a new coordinate is compatible with the inclusion of `Σ^{n-1} MTH_{n-1}`
in `MTH`: the equivalences of the two spectra with the loops in their shifts go over into each
other. -/
theorem lowerToStable_comp_toLoopShift :
    (T.lowerSpectrum 0).loopUnit ≫ SequentialSpectrum.loopMap
        (suspensionToShift (MilnorJoin (T.lowerGroup 0)) true (T.lowerRep 0).toMonoidHom ≫
          SequentialSpectrum.shiftOneMap (T.lowerToStable 0)) =
      T.lowerToStable 0 ≫ toLoopShift T :=
  SequentialSpectrum.hom_ext fun q x => Path.ext (funext fun t =>
    (congrArg (fun k : (T.lowerSpectrum 0).suspension ⟶ T.madsenTillmann.shiftOne =>
      SequentialSpectrum.Hom.app k q (Quot.mk _ (x, t)))
        (T.suspensionMap_lowerToStable_comp_shift 0)).symm)

/-- The positive part of the image of a stable theory is its restriction to `Σ^{n-1} MTH_{n-1}`. -/
theorem comparisonInto_lowerPart
    {f : spectrumMaps T.madsenTillmann (theoryTarget m J) ⟶ theoriesInto L J}
    (hf : HomotopyClass.mk f = comparisonInto L J) :
    HomotopyClass.mk (f ≫ lowerPart L J) =
      HomotopyClass.mk (restriction (T.lowerToStable 0) (theoryTarget m J)) := by
  have e : lowerToLoopShift T ≫ SequentialSpectrum.loopMap
      (SequentialSpectrum.shiftOneMap (T.lowerToStable 0)) = T.lowerToStable 0 ≫ toLoopShift T :=
    lowerToStable_comp_toLoopShift
  have h : HomotopyClass.mk (stablePart L (theoryTarget m J) ≫ f ≫ lowerPart L J) =
      HomotopyClass.mk (stablePart L (theoryTarget m J) ≫ restriction (T.lowerToStable 0) _) := by
    rw [← Category.assoc]
    exact (HomotopyClass.mk_comp_congr_left (mk_stablePart_comp L hf) (lowerPart L J)).trans
      (congrArg HomotopyClass.mk ((map_comp_positiveMap (theoryTarget m J) L.stageToStableSpan _ _ _
        e).trans (congrArg (· ≫ restriction _ _) (stablePart_eq_positiveTheory L _).symm)))
  exact (isWeakEquivalence_stablePart L (theoryTarget m J) _).1 h

/-- The theory with reflection structure that underlies the image of a stable theory `θ` is the
restriction along the second map of (8.1) of a theory on `MTH^β`, which on the middle of the stable
span is the Hermitian theory of the positive theory `θ`. -/
theorem comparisonInto_reflectionPart
    {f : spectrumMaps T.madsenTillmann (theoryTarget m J) ⟶ theoriesInto L J}
    (hf : HomotopyClass.mk f = comparisonInto L J) :
    ∃ t : spectrumMaps T.madsenTillmann (theoryTarget m J) ⟶
        equivariantMaps (deltaSpan.obj L.stableSpan).bulk (barStarTwist (theoryTarget m J)),
      HomotopyClass.mk (f ≫ reflectionPart (theoryTarget m J) (L.span 0)) =
        HomotopyClass.mk (t ≫ equivariantMaps.map
          (deltaSpan.map L.stageToStableSpan).bulk (𝟙 _)) ∧
      HomotopyClass.mk ((positiveMaps.toMap _ _ ≫ restriction (toLoopShift T) _) ≫ t ≫
          equivariantMaps.map (deltaSpan.obj L.stableSpan).incl (familyEval _)) =
        HomotopyClass.mk (positiveMaps.toFamily _ _ ≫
          equivariantMaps.map (deltaSpan.obj L.stableSpan).proj (𝟙 _)) := by
  have hw := isWeakEquivalence_stablePart L (theoryTarget m J)
  obtain ⟨c, hc⟩ := (hw _).2 (HomotopyClass.mk (reflectionPart (theoryTarget m J) L.stableSpan))
  obtain ⟨t, rfl⟩ := HomotopyClass.mk_surjective c
  replace hc : HomotopyClass.mk (stablePart L (theoryTarget m J) ≫ t) = _ := hc
  refine ⟨t, (hw _).1 ?_, ?_⟩
  · refine (HomotopyClass.mk_comp_congr_left (mk_stablePart_comp L hf)
      (reflectionPart (theoryTarget m J) (L.span 0))).trans ?_
    refine (congrArg HomotopyClass.mk (map_comp_reflectionPart (theoryTarget m J)
      L.stageToStableSpan)).trans ?_
    exact (HomotopyClass.mk_comp_congr_left hc _).symm
  · have hs := isWeakEquivalence_positivityPullback_snd (deltaSpan.obj L.stableSpan)
      ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2
        (SequentialSpectrum.weakEquivalences_suspensionMap _
          L.borelWeakEquivalences_stableSpan_incl)) (theoryTarget m J)
    refine (hs _).1 ?_
    rw [stablePart, reflectionPart_eq] at hc
    refine Eq.trans (congrArg HomotopyClass.mk ?_)
      ((HomotopyClass.mk_comp_congr_left hc _).trans (mk_hoPullback_fst_comp _ _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm)

/-- The map (8.18) takes a stable theory to one whose positive part is its restriction to `Σ^{n-1}
MTH_{n-1}`. The theory with reflection structure is the restriction along the second map of (8.1) of
a theory on `MTH^β`, which on the middle of the stable span is the Hermitian theory of the stable
theory. -/
theorem exists_comparison_eq :
    ∃ (f : stableTheories T ⟶ reflectionPositiveTheories T)
      (t : stableTheories T ⟶ equivariantMaps (deltaSpan.obj T.reflectionLift.stableSpan).bulk
        (barStarTwist (theoryTarget m andersonDual))),
      HomotopyClass.mk f = comparison T ∧
      HomotopyClass.mk (f ≫ lowerPart T.reflectionLift andersonDual) =
        HomotopyClass.mk (restriction (T.lowerToStable 0) (theoryTarget m andersonDual)) ∧
      HomotopyClass.mk (f ≫ reflectionPart (theoryTarget m andersonDual)
          (T.reflectionLift.span 0)) =
        HomotopyClass.mk (t ≫ equivariantMaps.map
          (deltaSpan.map T.reflectionLift.stageToStableSpan).bulk (𝟙 _)) ∧
      HomotopyClass.mk ((positiveMaps.toMap _ _ ≫ restriction (toLoopShift T) _) ≫ t ≫
          equivariantMaps.map (deltaSpan.obj T.reflectionLift.stableSpan).incl (familyEval _)) =
        HomotopyClass.mk (positiveMaps.toFamily _ _ ≫
          equivariantMaps.map (deltaSpan.obj T.reflectionLift.stableSpan).proj (𝟙 _)) := by
  obtain ⟨f, hf⟩ := HomotopyClass.mk_surjective (comparison T)
  obtain ⟨t, ht, ht'⟩ := comparisonInto_reflectionPart T.reflectionLift hf
  exact ⟨f, t, hf, comparisonInto_lowerPart T.reflectionLift hf, ht, ht'⟩

/-- On the theories on the stable span the map (8.18) is restriction along the map of spans from
dimension `n`. For the groups `O(m)` this map of spans is not constant. -/
theorem exists_comparison_eq_full (m q : ℕ) :
    ∃ (L : (Stabilization.full (m + 1)).ReflectionLift)
      (f : stableTheories (Stabilization.full (m + 1)) ⟶
        reflectionPositiveTheories (Stabilization.full (m + 1)))
      (z : LowerDisc (Stabilization.full (m + 1)) 0 (q + 1)),
      L = (Stabilization.full (m + 1)).reflectionLift ∧
      HomotopyClass.mk f = comparison (Stabilization.full (m + 1)) ∧
      HomotopyClass.mk (stablePart _ (theoryTarget m andersonDual) ≫ f) = HomotopyClass.mk
        ((spanTheories (theoryTarget m andersonDual)).map
          (Stabilization.full (m + 1)).reflectionLift.stageToStableSpan.op).left ∧
      SequentialSpectrum.Hom.app (PositivitySpan.Hom.positive L.stageToStableSpan) q
          (lowerMk _ 0 (q + 1) z) ≠
        (Stabilization.full (m + 1)).madsenTillmann.shiftOne.base q := by
  obtain ⟨f, hf⟩ := HomotopyClass.mk_surjective (comparison (Stabilization.full (m + 1)))
  exact ⟨_, f, standardDisc (MilnorJoin.vertex 1) (q + 1) _, rfl, hf, mk_stablePart_comp _ hf,
    toStableSpan_positive_mk_ne_base _ q _ (by simp [standardDisc])⟩

/-- The correspondence is a function: each stable class has exactly one image. It has one under
every map out of a space of maps of spectra. -/
theorem existsUnique_isComparisonClass :
    (∀ u : SequentialSpectrum.HomotopyClasses T.madsenTillmann (theoryTarget m andersonDual),
      ∃! x, ReflectionLift.IsComparisonClass u x) ∧
    ∀ {X Y : SequentialSpectrum.{0}} {Z : SSet.{0}} (c : HomotopyClass (spectrumMaps X Y) Z)
      (u : SequentialSpectrum.HomotopyClasses X Y), ∃! x, IsImageUnder c u x :=
  ⟨existsUnique_isImageUnder (comparison T), existsUnique_isImageUnder⟩

/-- The positive part of the class that corresponds to a stable class `u` is the restriction of `u`
to `Σ^{n-1} MTH_{n-1}`. -/
theorem componentOfClass_lowerPart
    {u : SequentialSpectrum.HomotopyClasses T.madsenTillmann (theoryTarget m J)}
    {x : SSet.π₀ (theoriesInto L J)} (h : IsImageUnder (comparisonInto L J) u x) :
    componentOfClass (SequentialSpectrum.toHomotopyCategory.map (T.lowerToStable 0) ≫ u) =
      SSet.mapπ₀ (lowerPart L J) x := by
  obtain ⟨f, hf, rfl⟩ := h
  exact (componentOfClass_map_comp (T.lowerToStable 0) u).trans
    ((congrFun (mapπ₀_eq_of_homotopyClass_mk_eq (comparisonInto_lowerPart L hf)) _).symm.trans
      (SSet.mapπ₀_comp_apply f (lowerPart L J) _))

/-- **The values of the correspondence**: a reflection positive class corresponds to a stable class
`u` only if its positive part is the restriction of `u` itself, with its sign, along the inclusion
`Σ^{n-1} MTH_{n-1} → MTH`. -/
theorem lowerPart_of_isComparisonClass
    {u : SequentialSpectrum.HomotopyClasses T.madsenTillmann (theoryTarget m andersonDual)}
    {x : SSet.π₀ (reflectionPositiveTheories T)} (h : ReflectionLift.IsComparisonClass u x) :
    SSet.mapπ₀ (lowerPart T.reflectionLift andersonDual) x =
      componentOfClass (SequentialSpectrum.toHomotopyCategory.map (T.lowerToStable 0) ≫ u) :=
  (componentOfClass_lowerPart T.reflectionLift h).symm

open FurtherNotions.ReflectionComparison (hoGamma hoDelta gammaTwistToSignLoop_naturality)

variable {A : SequentialSpectrum.{0}}

/-- **The theory with reflection structure of a class that corresponds to `u`** is the composite of
the second map `Σⁿ MTH_n^β → MTH^γ` of (8.1) with the twist of `u`, smashed with `S^{σ-1}`. -/
theorem reflectionPart_of_isComparisonClass
    {u : SequentialSpectrum.HomotopyClasses T.madsenTillmann (theoryTarget m andersonDual)}
    {x : SSet.π₀ (reflectionPositiveTheories T)} (h : ReflectionLift.IsComparisonClass u x) :
    SSet.mapπ₀ (reflectionPart _ (T.reflectionLift.span 0)) x = equivariantClassesEquiv _ _
      (hoDelta.map ((ReflectionLift.toStableSpan T).1.2 ≫
        hoGamma.map ((Action.trivialHomotopyFunctor ℤˣ).map u))) :=
  ReflectionLift.reflectionPart_of_isComparisonClass h

/-- **The stabilization is no datum** in dimension `n ≥ 3`: the symmetry type has one, and those of
any two give isomorphic spaces of stable and of reflection positive theories, compatibly with the
map (8.18). -/
theorem exists_iso_comparison_of_stabilizations (hm : 2 ≤ m) (S : SymmetryType (m + 1) H) :
    Nonempty S.Stabilization ∧ ∀ T T' : S.Stabilization,
      ∃ (a : stableTheories T ≅ stableTheories T')
        (b : reflectionPositiveTheories T ≅ reflectionPositiveTheories T'),
        HomotopyClass.postcomp _ b.hom (comparison T) =
          HomotopyClass.precomp a.hom _ (comparison T') :=
  ⟨FurtherNotions.nonempty_stabilization S (Nat.succ_le_succ hm), exists_iso_comparison hm⟩

/-- **The chosen spectrum `Iℤ(1)` is no datum**: for every spectrum `J` that is `Iℤ(1)` the spaces
of stable and of reflection positive theories with target `Σ^{n+1} J` are equivalent to those of the
chosen one, compatibly with the map (8.18). -/
theorem exists_isWeakEquivalence_comparison (hJ : J.IsAndersonDual 0) :
    ∃ (a : spectrumMaps T.madsenTillmann (theoryTarget m J) ⟶ stableTheories T)
      (b : theoriesInto T.reflectionLift J ⟶ reflectionPositiveTheories T),
      IsWeakEquivalence a ∧ IsWeakEquivalence b ∧
        HomotopyClass.postcomp _ b (comparisonInto T.reflectionLift J) =
          HomotopyClass.precomp a _ (comparison T) := by
  obtain ⟨-, a, b, ha, hb, -, h⟩ :=
    Supplements.TheorySpaces.exists_isWeakEquivalence_comparison (T := T) hJ
  exact ⟨a, b, ha, hb, h⟩

/-- For every spectrum `J` that is `Iℤ(1)` the correspondence of classes with target `Σ^{n+1} J` is
the one with the chosen target, after composition with an isomorphism of the targets. -/
theorem exists_isComparisonClass_iff (T : S.Stabilization) (hJ : J.IsAndersonDual 0) :
    ∃ (ψ : SequentialSpectrum.toHomotopyCategory.obj (theoryTarget m J) ≅
        SequentialSpectrum.toHomotopyCategory.obj (theoryTarget m andersonDual))
      (e : SSet.π₀ (theoriesInto T.reflectionLift J) ≃ SSet.π₀ (reflectionPositiveTheories T)),
      ∀ (u : SequentialSpectrum.HomotopyClasses T.madsenTillmann (theoryTarget m J)) (x),
        IsImageUnder (comparisonInto T.reflectionLift J) u x ↔
          ReflectionLift.IsComparisonClass (u ≫ ψ.hom) (e x) :=
  Supplements.TheorySpaces.exists_isComparisonClass_iff T hJ

/-- If the defining inclusion of `Σ^{n-1} MTH_{n-1}` is an equivalence onto the first spectrum of
(8.1), a theory is its positive part. -/
theorem isWeakEquivalence_lowerPart (h : GSpectrum.borelWeakEquivalences ℤˣ (L.span 0).incl) :
    IsWeakEquivalence (lowerPart L J) := by
  rw [lowerPart, positiveTheory_eq]
  exact (isWeakEquivalence_positivityPullback_snd (deltaSpan.obj (L.span 0))
    ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2
      (SequentialSpectrum.weakEquivalences_suspensionMap _ h)) _).comp
    ((isWeakEquivalence_toMap _ _).comp
      (isWeakEquivalence_restriction _ weakEquivalences_lowerToLoopShift _))

end Comparison

/-! ### Dimension one -/

section DimensionOne

open HigherCat CobordismProgram FurtherNotions.TheorySpaces FurtherProofs.ReflectionComparison

/-- The first homotopy group of the sphere spectrum has no homomorphisms to `ℂ` if there is an
Anderson dual. -/
theorem eq_one_of_isAndersonDual {d : ℤ} {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual d)
    (a : SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup 1 →* Multiplicative ℂ) : a = 1 := by
  obtain ⟨H, -, θ, -, -, hH, hR, -⟩ := hJ
  obtain ⟨e⟩ := SequentialSpectrum.nonempty_mulEquiv_homotopyGroup_neg_character H θ hR 1
  have := hH.2 (-((1 : ℕ) : ℤ)) (by norm_num)
  exact e.symm.injective (Subsingleton.elim _ _)

/-- The group `π_1 (Σ⁰ MTH_0)` has no homomorphisms to `ℂ` if there is an Anderson dual. -/
theorem eq_one_lowerSpectrum_special (L : (Stabilization.special (0 + 1)).ReflectionLift) {d : ℤ}
    {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual d)
    (a : ((Stabilization.special (0 + 1)).lowerSpectrum 0).homotopyGroup 1 →* Multiplicative ℂ) :
    a = 1 := by
  obtain ⟨i⟩ := FurtherNotions.TheorySpacesSanity.nonempty_iso_positive_special L
  let e := SequentialSpectrum.homotopyGroupMulEquivOfIso (Localization.Construction.wIso
    (lowerToLoopShift (Stabilization.special (0 + 1))) weakEquivalences_lowerToLoopShift ≪≫ i) 1
  refine MonoidHom.ext fun x => (congrArg a (e.symm_apply_apply x)).symm.trans ?_
  exact DFunLike.congr_fun (eq_one_of_isAndersonDual hJ (a.comp e.symm.toMonoidHom)) (e x)

/-- For the symmetry type `SO(1)` the map (8.18) is not bijective on components: the inclusion of
`Σ⁰ MTH_0`, the sphere spectrum, kills the class of the Hopf map, which theories detect. -/
theorem not_bijective_comparisonClass_special :
    ¬ ∃ c : SequentialSpectrum.HomotopyClasses (Stabilization.special (0 + 1)).madsenTillmann
          (theoryTarget 0 andersonDual) →
        SSet.π₀ (reflectionPositiveTheories (Stabilization.special (0 + 1))),
      (∀ u x, c u = x ↔ ReflectionLift.IsComparisonClass u x) ∧ Function.Bijective c := by
  rintro ⟨c, hc, hbij⟩
  let L := (Stabilization.special (0 + 1)).reflectionLift
  have hJ := isExponentialFiber_andersonDual.isAndersonDual
  obtain ⟨t, ht, ht'⟩ := exists_ne_one_lowerToStable_eq_one
  have hK : (theoryTarget 0 andersonDual).IsAndersonDual 2 := by
    simpa using! hJ.iterate_suspension (0 + 1 + 1)
  have hp := (isWeakEquivalence_lowerPart (J := andersonDual) L
    (borelWeakEquivalences_span_incl_special L)).bijective_mapπ₀
  have h := fun u => componentOfClass_lowerPart L ((hc u _).1 rfl)
  refine not_bijective_comp hK (SequentialSpectrum.toHomotopyCategory.map
    ((Stabilization.special (0 + 1)).lowerToStable 0)) (eq_one_lowerSpectrum_special L hJ) ht ht'
      ⟨fun u v huv => hbij.1 (hp.1 ?_), fun v => ?_⟩
  · exact (h u).symm.trans ((congrArg componentOfClass huv).trans (h v))
  · obtain ⟨x, hx⟩ := hp.2 (componentOfClass v)
    obtain ⟨u, rfl⟩ := hbij.2 x
    exact ⟨u, bijective_componentOfClass.1 ((h u).trans hx)⟩

/-- **The correspondence for `SO(1)`**: a reflection positive class is given by its positive part, a
map out of the sphere spectrum `Σ⁰ MTH_0`, and corresponds to the stable classes that restrict to
it. -/
theorem isComparisonClass_special_iff
    {u : SequentialSpectrum.HomotopyClasses (Stabilization.special (0 + 1)).madsenTillmann
      (theoryTarget 0 andersonDual)}
    {x : SSet.π₀ (reflectionPositiveTheories (Stabilization.special (0 + 1)))} :
    ReflectionLift.IsComparisonClass u x ↔
      SSet.mapπ₀ (lowerPart (Stabilization.special (0 + 1)).reflectionLift andersonDual) x =
        componentOfClass (SequentialSpectrum.toHomotopyCategory.map
          ((Stabilization.special (0 + 1)).lowerToStable 0) ≫ u) := by
  refine ⟨lowerPart_of_isComparisonClass, fun h => ?_⟩
  obtain ⟨y, hy, -⟩ := existsUnique_isComparisonClass.1 u
  have hp := (isWeakEquivalence_lowerPart (J := andersonDual)
    (Stabilization.special (0 + 1)).reflectionLift
      (borelWeakEquivalences_span_incl_special _)).bijective_mapπ₀
  exact hp.1 (h.trans (lowerPart_of_isComparisonClass hy).symm) ▸ hy

/-- Not every pair of classes corresponds: for `SO(1)` there are at least two reflection positive
classes, and a stable class corresponds to one only. -/
theorem exists_not_isComparisonClass_special :
    ∃ (u : SequentialSpectrum.HomotopyClasses (Stabilization.special (0 + 1)).madsenTillmann
        (theoryTarget 0 andersonDual))
      (x : SSet.π₀ (reflectionPositiveTheories (Stabilization.special (0 + 1)))),
      ¬ ReflectionLift.IsComparisonClass u x := by
  let u := SequentialSpectrum.toHomotopyCategory.map
    (0 : (Stabilization.special (0 + 1)).madsenTillmann ⟶ theoryTarget 0 andersonDual)
  obtain ⟨x, -, hx⟩ := existsUnique_isComparisonClass.1 u
  have := FurtherNotions.TheorySpacesSanity.nontrivial_special
  obtain ⟨y, hy⟩ := exists_ne x
  exact ⟨u, y, fun h => hy (hx y h)⟩

end DimensionOne

/-! ### Concrete lifts -/

/-- For the tower of the groups `SO(m)` in dimension one the map to the stable span is not
constant, and the first map of (8.1) is invertible up to Borel weak equivalence. -/
theorem exists_toStableSpan_ne_base_special (q : ℕ) :
    ∃ (L : (Stabilization.special (0 + 1)).ReflectionLift)
      (z : LowerDisc (Stabilization.special (0 + 1)) 0 (q + 1)),
      GSpectrum.borelWeakEquivalences ℤˣ (L.span 0).incl ∧
      SequentialSpectrum.Hom.app (PositivitySpan.Hom.positive L.stageToStableSpan) q
          (lowerMk _ 0 (q + 1) z) ≠
        (Stabilization.special (0 + 1)).madsenTillmann.shiftOne.base q := by
  obtain ⟨L⟩ := nonempty_reflectionLift_special
  exact ⟨L, standardDisc (MilnorJoin.vertex 1) (q + 1) _, borelWeakEquivalences_span_incl_special L,
    toStableSpan_positive_mk_ne_base L q _ (by simp [standardDisc])⟩

/-- The lift is no datum: every stabilization has exactly one, so the sequence (8.1) is determined
by the stabilization alone. -/
theorem existsUnique_toStableSpan_lift {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    {S : SymmetryType (m + 1) H} (T : S.Stabilization) :
    ∃ L : T.ReflectionLift, ∀ L' : T.ReflectionLift,
      L' = L ∧ HEq L'.stageToStableSpan L.stageToStableSpan := by
  obtain ⟨h⟩ := ReflectionLiftSanity.nonempty_unique_reflectionLift T
  refine ⟨h.default, fun L' => ?_⟩
  obtain rfl : L' = h.default := h.uniq L'
  exact ⟨rfl, HEq.rfl⟩

end

end SymmetryType.ReflectionComparisonSanity
