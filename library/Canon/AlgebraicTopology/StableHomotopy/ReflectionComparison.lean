import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.TheorySpaces
import Canon.Lemmas.FurtherNotions.TheorySpaces.ClassComponents
import Canon.Lemmas.FurtherNotions.TheorySpaces.SpaceInvariance
import Canon.Lemmas.StableHomotopy.ShiftCollapse
import Canon.Lemmas.SymmetryType.ReflectionLiftExistence
import Canon.Lemmas.SymmetryType.StableSpanInclusion

/-!
# Reflection positive invertible theories and the comparison with stable theories

The space of reflection positive theories is the homotopy pullback of the theories with reflection
structure on the bulk and the positive theories on `Σ^{n-1} MTH_{n-1}` over the Hermitian theories
(Definition 8.8 of Freed–Hopkins). The map (8.18) goes to it from the space of stable theories
`Map(MTH, Σ^{n+1} Iℤ(1))`: both legs of the stable span `MTH^β ← B → Ω^σ (MTH[1])` are Borel weak
equivalences, by Proposition 8.2, so a theory on the stable span is a stable theory, and it is
restricted to dimension `n`.

## Main definitions

* `SymmetryType.Stabilization.ReflectionLift.toStableSpan T`: the sequence (8.1) of a
  stabilization, with the law of its composite.
* `FurtherNotions.TheorySpaces.comparison T`: the map (8.18).
* `SymmetryType.Stabilization.ReflectionLift.IsComparisonClass u x`: `x` is the image of the stable
  class `u` under (8.18).
-/

open Matrix CategoryTheory Opposite StiefelThom

noncomputable section

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The map `X^γ → Ω^σ (X ∧ S¹)` that is the identity on points, the circle having the trivial
action. -/
def gammaTwistToSignLoop (X : SequentialSpectrum.{0}) :
    ((GSpectrum.trivial ℤˣ).obj X).gammaTwist ⟶ GSpectrum.signLoopFunctor.obj X.suspension :=
  GSpectrum.signLoopMap (Z := ((GSpectrum.trivial ℤˣ).obj X).suspension)
    (Z' := (GSpectrum.trivial ℤˣ).obj X.suspension) ⟨𝟙 _, fun _ _ => Quot.ind fun _ => rfl⟩

/-- `X^γ → Ω^σ (X ∧ S¹)` is a weak equivalence. -/
theorem borelWeakEquivalences_gammaTwistToSignLoop (X : SequentialSpectrum.{0}) :
    GSpectrum.borelWeakEquivalences ℤˣ (gammaTwistToSignLoop X) :=
  (SequentialSpectrum.weakEquivalences_loopMap_iff (𝟙 X.suspension)).2
    (SequentialSpectrum.weakEquivalences.id_mem _)

namespace ReflectionLift

variable {T} (L : T.ReflectionLift)

/-- The map from the span of dimension `n` to the stable span, the colimit as `n → ∞` in the proof
of Proposition 8.2: the maps to the colimits on bulk and boundary and the inclusion `Σ^{n-1}
MTH_{n-1} → MTH` on the positive objects. Restriction along it is bijective on the classes of maps
into the span of `Σ^{n+1} Iℤ(1)`, in dimension one for `ρ_1` onto `O(1)`
(`SymmetryType.Stabilization.ReflectionLift.bijective_restrict_toStableSpan`).

See more: standard textbooks -/
def stageToStableSpan : L.span 0 ⟶ L.stableSpan where
  bulk := GSpectrum.colimitIncl (fun k => (L.span k).bulk) (fun k => (L.spanMap k).bulk) 0
  boundary := GSpectrum.colimitIncl _ (fun k => (L.spanMap k).boundary) 0
  positive := SequentialSpectrum.shiftOneMap (T.lowerToStable 0)
  incl_comm := rfl
  proj_comm := rfl

variable (T) in
/-- The equivalence `(Σ^{n-1} MTH_{n-1})^γ → Ω^σ (Σ^{n-1} MTH_{n-1}[1])` that reads the circle as
a new coordinate. -/
def lowerTwistToShift :
    ((GSpectrum.trivial ℤˣ).obj (T.lowerSpectrum 0)).gammaTwist ⟶
      GSpectrum.signLoopFunctor.obj (T.lowerSpectrum 0).shiftOne :=
  gammaTwistToSignLoop _ ≫ GSpectrum.signLoopFunctor.map
    (suspensionToShift (MilnorJoin (T.lowerGroup 0)) true (T.lowerRep 0).toMonoidHom)

variable (T) in
/-- The equivalence `MTH^γ → Ω^σ (MTH[1])` that reads the circle as a new coordinate. -/
def stableTwistToShift :
    ((GSpectrum.trivial ℤˣ).obj T.madsenTillmann).gammaTwist ⟶
      GSpectrum.signLoopFunctor.obj T.madsenTillmann.shiftOne :=
  gammaTwistToSignLoop _ ≫ GSpectrum.signLoopFunctor.map T.madsenTillmannShift

/-- `MTH^γ → Ω^σ (MTH[1])` is a weak equivalence. -/
theorem borelWeakEquivalences_stableTwistToShift :
    GSpectrum.borelWeakEquivalences ℤˣ (stableTwistToShift T) :=
  MorphismProperty.comp_mem _ _ _ (borelWeakEquivalences_gammaTwistToSignLoop _)
    ((SequentialSpectrum.weakEquivalences_loopMap_iff (f := T.madsenTillmannShift)).2
      T.weakEquivalences_madsenTillmannShift)

/-- Twisting commutes with the identifications of the twists with the shifts. -/
theorem lowerTwistToShift_comp :
    lowerTwistToShift T ≫
        GSpectrum.signLoopFunctor.map (SequentialSpectrum.shiftOneMap (T.lowerToStable 0)) =
      GSpectrum.gammaTwistFunctor.map ((GSpectrum.trivial ℤˣ).map (T.lowerToStable 0)) ≫
        stableTwistToShift T := by
  refine GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q p => Path.ext (funext fun t => ?_))
  exact (congrArg (fun f : (T.lowerSpectrum 0).suspension ⟶ T.madsenTillmann.shiftOne =>
    SequentialSpectrum.Hom.app f q ((show Path _ _ from p) t))
    (suspensionMap_lowerToStable_comp_shift 0)).symm

/-- Two composable zigzags compose to the image of `Z` if the three squares between them
commute before localization. -/
theorem comp_eq_of_squares {C C' : Type*} [Category C] [Category C'] (Q : C ⥤ C')
    {a b c d e f g h : C} {A : a ⟶ b} {B : c ⟶ d} {D : d ⟶ e} {F : f ⟶ g} {E : c ⟶ f}
    {P : b ⟶ g} {Z : a ⟶ h} {p' : c ⟶ b} {i' : f ⟶ e} {s' : h ⟶ g} (p : Q.obj c ≅ Q.obj b)
    (i : Q.obj f ≅ Q.obj e) (s : Q.obj h ≅ Q.obj g) (hp : p.hom = Q.map p')
    (hi : i.hom = Q.map i') (hs : s.hom = Q.map s') (h₁ : B ≫ D = E ≫ i') (h₂ : E ≫ F = p' ≫ P)
    (h₃ : A ≫ P = Z ≫ s') :
    (Q.map A ≫ p.inv ≫ Q.map B) ≫ Q.map D ≫ i.inv ≫ Q.map F ≫ s.inv = Q.map Z := by
  have k₁ : Q.map B ≫ Q.map D = Q.map E ≫ i.hom := by
    rw [hi, ← Q.map_comp, ← Q.map_comp, h₁]
  have k₂ : Q.map E ≫ Q.map F = p.hom ≫ Q.map P := by
    rw [hp, ← Q.map_comp, ← Q.map_comp, h₂]
  have k₃ : Q.map A ≫ Q.map P = Q.map Z ≫ s.hom := by
    rw [hs, ← Q.map_comp, ← Q.map_comp, h₃]
  rw [Category.assoc, Category.assoc, reassoc_of% k₁, Iso.hom_inv_id_assoc, reassoc_of% k₂,
    Iso.inv_hom_id_assoc, reassoc_of% k₃, Iso.hom_inv_id, Category.comp_id]

/-- The equivariant stabilization sequence (8.1) `Σ^{n-1} MTH_{n-1} ∧ S^{1-σ} → Σⁿ MTH_n^β → MTH ∧
S^{1-σ}`: two composable maps of `ℤ/2`-spectra in the Borel homotopy category whose composite is the
twist of the inclusion `i : Σ^{n-1} MTH_{n-1} → MTH`. The stabilization (2.20), which the source
constructs for `n ≥ 3`, is an argument in every dimension. It determines its lift of the reflection,
hence the splitting homomorphism `H_{n-1} × {±1} → Ĥ_n` (`ReflectionLift.splitting`) and the map of
classifying spaces that it induces. The first map of the sequence is the zigzag of Thom spectra over
that map of classifying spaces, the second the map to `MTH^β` followed by the two legs of the stable
span, which are equivalences by Proposition 8.2.

See more: freed-hopkins-reflection-positivity-invertible-phases p.64
See more: freed-hopkins-reflection-positivity-invertible-phases p.63
See more: freed-hopkins-reflection-positivity-invertible-phases p.64
Convention: the lift of the reflection, the source's `ε`, is the only one, `T.reflectionLift`, the auxiliary direction the last coordinate; the stabilization is given, assumed for `n ≤ 2`; `X ∧ S^{1-σ}` is the twist `X^γ`; maps are Borel homotopy classes, where the splitting gives them; `i` is `lowerToStable`. -/
def toStableSpan (T : S.Stabilization) :
    {f : GSpectrum.BorelHomotopyClasses ((GSpectrum.trivial ℤˣ).obj (T.lowerSpectrum 0)).gammaTwist
          (T.equivariantMadsenTillmannSuspension 0) ×
        GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension 0)
          ((GSpectrum.trivial ℤˣ).obj T.madsenTillmann).gammaTwist //
      f.1 ≫ f.2 = (GSpectrum.toBorelHomotopyCategory ℤˣ).map
        (GSpectrum.gammaTwistFunctor.map ((GSpectrum.trivial ℤˣ).map (T.lowerToStable 0)))} :=
  let L := T.reflectionLift
  let Q := GSpectrum.toBorelHomotopyCategory ℤˣ
  let p := Localization.Construction.wIso (L.span 0).proj (L.borelWeakEquivalences_span_proj 0)
  let i := Localization.Construction.wIso L.stableSpan.incl L.borelWeakEquivalences_stableSpan_incl
  let s := Localization.Construction.wIso _ (borelWeakEquivalences_stableTwistToShift (T := T))
  ⟨(Q.map (lowerTwistToShift T) ≫ p.inv ≫ Q.map (L.span 0).incl,
      Q.map L.stageToStableSpan.bulk ≫ i.inv ≫ Q.map L.stableSpan.proj ≫ s.inv), by
    exact comp_eq_of_squares Q p i s rfl rfl rfl L.stageToStableSpan.incl_comm
      L.stageToStableSpan.proj_comm.symm lowerTwistToShift_comp⟩

end ReflectionLift

end SymmetryType.Stabilization

namespace FurtherNotions.TheorySpaces

open HigherCat CobordismProgram Supplements

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

instance (J : SequentialSpectrum.{0}) : SSet.KanComplex (theoriesInto L J) :=
  kanComplex_positivityPullback _ _

variable (T) in
/-- The equivalence `MTH → Ω (MTH[1])`. -/
def toLoopShift : T.madsenTillmann ⟶ T.madsenTillmann.shiftOne.loop :=
  T.madsenTillmann.loopUnit ≫ SequentialSpectrum.loopMap T.madsenTillmannShift

/-- The positive part, a map out of `MTH`, of a theory on the stable span. -/
def stablePart (A : SequentialSpectrum.{0}) :
    ((spanTheories A).obj (op L.stableSpan)).left ⟶ spectrumMaps T.madsenTillmann A :=
  ((((spanTheories A).obj (op L.stableSpan)).hom ≫ CartesianMonoidalCategory.snd _ _) ≫
    positiveMaps.toMap _ A) ≫ restriction (toLoopShift T) A

/-- A theory on the stable span is its positive part, as the leg of the stable span to `MTH^β` is an
equivalence. -/
theorem isWeakEquivalence_stablePart (A : SequentialSpectrum.{0}) :
    IsWeakEquivalence (stablePart L A) :=
  ((isWeakEquivalence_positivityPullback_snd (deltaSpan.obj L.stableSpan)
    ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2
      (SequentialSpectrum.weakEquivalences_suspensionMap _ L.borelWeakEquivalences_stableSpan_incl))
    A).comp (isWeakEquivalence_toMap _ A)).comp
      (isWeakEquivalence_restriction _ (MorphismProperty.comp_mem _ _ _
        (SequentialSpectrum.weakEquivalences_loopUnit _)
        ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2
          T.weakEquivalences_madsenTillmannShift)) A)

/-- The map (8.18) with any spectrum `J` in place of `Iℤ(1)`. -/
def comparisonInto (J : SequentialSpectrum.{0}) :
    HomotopyClass (spectrumMaps T.madsenTillmann (theoryTarget m J)) (theoriesInto L J) :=
  (Equiv.ofBijective _ (isWeakEquivalence_stablePart L (theoryTarget m J)
    (theoriesInto L J))).symm
      (HomotopyClass.mk ((spanTheories (theoryTarget m J)).map L.stageToStableSpan.op).left)

variable (T) in
/-- The space `I_n(H)^stable` of stable theories (8.7), the maps `MTH → Σ^{n+1} Iℤ(1)`. -/
def stableTheories : SSet.{0} :=
  spectrumMaps T.madsenTillmann (theoryTarget m andersonDual)

variable (T) in
/-- The map (8.18) from the space `I_n(H)^stable` of stable theories to the space of reflection
positive theories, up to homotopy. Its two parts are given by the sequence (8.1) and the map (8.19):
`Supplements.TheorySpaces.exists_comparison_parts`. For `n ≥ 3` there is a stabilization `T`, and
the map is the same for any two
(`FurtherNotions.TheorySpaces.exists_iso_comparison`).

Convention: a map of spaces is given by its homotopy class; the part in `I_n(H_n)^reflection` is the restriction along the second map of (8.1), which in the limit inverts the first (Prop. 8.2), so that a stable theory is one on the stable span; the symmetry type is given with its stabilization. 

By Proposition 8.2 both legs of the stable span `MTH^β ← B → Ω^σ (MTH[1])` are equivalences
(`SymmetryType.Stabilization.ReflectionLift.borelWeakEquivalences_stableSpan_incl`,
`SymmetryType.Stabilization.ReflectionLift.borelWeakEquivalences_stableSpan_proj`), so that a theory
on it is the same as its positive part, a stable theory. The map restricts it along the map from the
span of dimension `n` to the stable span, with the homotopy between its two Hermitian theories, and
is the only class of maps that does so (`FurtherNotions.TheorySpaces.eq_comparison_iff`). So the
positive part of the image of `MTH → Σ^{n+1} Iℤ(1)` is its composite with (8.19), which is constant
on `Bℤ/2` and on `Σ^{n-1} MTH_{n-1}` the restriction along the inclusion `Σ^{n-1} MTH_{n-1} → MTH`.
The theory with reflection structure is the restriction of its twist along the second map of (8.1),
and the homotopy between their Hermitian theories is that of the sequence (8.1).

See more: freed-hopkins-reflection-positivity-invertible-phases p.67 -/
def comparison : HomotopyClass (stableTheories T) (reflectionPositiveTheories T) :=
  comparisonInto T.reflectionLift andersonDual

/-- The component `x` is the image of that of the class `u ∈ [X, Y]` under a map, given by its
homotopy class `c`, out of the space of maps from `X` to `Y`. -/
def IsImageUnder {X Y : SequentialSpectrum.{0}} {Z : SSet.{0}}
    (c : HomotopyClass (spectrumMaps X Y) Z) (u : SequentialSpectrum.HomotopyClasses X Y)
    (x : SSet.π₀ Z) : Prop :=
  ∃ f : spectrumMaps X Y ⟶ Z, HomotopyClass.mk f = c ∧ SSet.mapπ₀ f (componentOfClass u) = x

end FurtherNotions.TheorySpaces

namespace SymmetryType.Stabilization.ReflectionLift

open HigherCat CobordismProgram FurtherNotions.TheorySpaces

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-- The correspondence of isomorphism classes (8.22), restated as (8.40), as a relation: the
reflection positive class `x` is the image of the stable class `u ∈ [MTH, Σ^{n+1} Iℤ(1)]` under the
map (8.18). Each `u` has exactly one image `x`
(`SymmetryType.Stabilization.ReflectionLift.existsUnique_isComparisonClass`), whose theory with
reflection structure is the second map of (8.1) followed by the twist of `u`
(`SymmetryType.Stabilization.ReflectionLift.reflectionPart_of_isComparisonClass`). The positive
theory of the image is the restriction of `u` to `Σ^{n-1} MTH_{n-1}`
(`SymmetryType.Stabilization.ReflectionLift.positivePart_of_isComparisonClass`). Corollary 8.21, a
theorem about this relation, is that every `x` corresponds to exactly one `u`; in dimension one it
holds for `ρ_1` onto `O(1)`, as (2.24) asks, and fails for `SO(1)`
(`Supplements.exists_bijective_isComparisonClass_iff`).

See more: freed-hopkins-reflection-positivity-invertible-phases p.70
See more: freed-hopkins-reflection-positivity-invertible-phases p.67
Convention: the symmetry type is given with its stabilization; the correspondence (8.22), (8.40), that is (8.18) on `π₀`, as its graph, a function by construction; classes of maps `MTH → Σ^{n+1} Iℤ(1)` are `π₀` of the space of stable theories; the stable span stands for `MTH` by Prop. 8.2. -/
def IsComparisonClass
    (u : SequentialSpectrum.HomotopyClasses T.madsenTillmann (theoryTarget m andersonDual))
    (x : SSet.π₀ (reflectionPositiveTheories T)) : Prop :=
  IsImageUnder (comparison T) u x

end SymmetryType.Stabilization.ReflectionLift
