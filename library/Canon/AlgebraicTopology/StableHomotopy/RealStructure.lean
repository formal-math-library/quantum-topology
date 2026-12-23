import Canon.AlgebraicTopology.StableHomotopy.DiscreteTheory
import Canon.Lemmas.StableHomotopy.EquivariantLoop
import Canon.Lemmas.StableHomotopy.EquivariantProducts
import Canon.Lemmas.StableHomotopy.LoopSuspensionAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.IsConnected
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Complex conjugations and real structures on `I_{ℤ(1)}` and `I_{ℂˣ}`

Freed–Hopkins §6.3.3 call a map `ν : Bℤ/2 → B hAut(X)`, for `X` either of the spectra `I_{ℤ(1)}`
and `I_{ℂˣ}`, a complex conjugation when it induces the prescribed involution of the coefficient
group on `π₁`. Such a map is the same as a spectrum with an action of `ℤ/2` whose underlying
spectrum is equivalent to `X`, and by the theorem of Dwyer and Kan the space of the maps is the
nerve of the category of these spectra with their equivariant weak equivalences. This file takes
that nerve for the space. The real structures form one component of it, that of the twist
`γ = 1 - σ`, and `γ` determines the real structure `ν'₀` on `I_{ℂˣ}`.

## Main definitions

* `GSpectrum.IsComplexConjugation X`, `GSpectrum.IsCharacterConjugation ε X`: the spectrum `X`
  with involution is a complex conjugation on `I_{ℤ(1)}`, respectively on `I_{ℂˣ}`.
* `GSpectrum.complexConjugationSpace`, `GSpectrum.characterConjugationSpace ε`: the spaces of
  complex conjugations.
* `GSpectrum.realStructureSpace J`: the component of `γ`.
* `GSpectrum.FixedRealStructure.unitsRealStructureSpace S`: the component of `ν'₀`.
* `GSpectrum.FixedRealStructure J`: the exponential sequence with the real structures `γ` and
  `ν'₀`.
-/

open CategoryTheory

noncomputable section

namespace GSpectrum

/-- The involution of a spectrum with involution is `-1` on its `π_0`: it inverts every class. -/
def InvertsPiZero (X : GSpectrum.{0} ℤˣ) : Prop :=
  ∀ z, SequentialSpectrum.Hom.homotopyGroupMap (X.actMap (-1)) 0 z = z⁻¹

/-- The homomorphism `χ : π_0 X → ℂˣ` carries the involution of a spectrum with involution to
complex conjugation. -/
def InducesConjugation {X : GSpectrum.{0} ℤˣ}
    (χ : X.toSequentialSpectrum.homotopyGroup 0 →* ℂˣ) : Prop :=
  ∀ z, (χ (SequentialSpectrum.Hom.homotopyGroupMap (X.actMap (-1)) 0 z) : ℂ) =
    starRingEnd ℂ (χ z : ℂ)

/-- A spectrum with involution is a complex conjugation on `I_{ℤ(1)}` when the underlying
spectrum is an `I_{ℤ(1)}` and the involution is `-1` on its `π_0`, which is `ℤ(1)`; as
`π_0 hAut(I_{ℤ(1)})` is the automorphism group of `ℤ(1)`, this is the condition on `π₁` of the
classifying map `Bℤ/2 → B hAut(I_{ℤ(1)})`. -/
def IsComplexConjugation : ObjectProperty (GSpectrum.{0} ℤˣ) := fun X =>
  X.toSequentialSpectrum.IsAndersonDual 0 ∧ InvertsPiZero X

/-- A spectrum with involution is a complex conjugation on the spectrum `I = I_{ℂˣ}`, with its
character `ε : π_0 I → ℂˣ`, when an equivalence of the underlying spectrum with `I` carries the
involution of `π_0` to complex conjugation of `ℂˣ`. -/
def IsCharacterConjugation {I : SequentialSpectrum.{0}} (ε : I.homotopyGroup 0 →* ℂˣ) :
    ObjectProperty (GSpectrum.{0} ℤˣ) := fun X =>
  I.IsBrownComenetzDual ε ∧
    ∃ e : SequentialSpectrum.toHomotopyCategory.obj X.toSequentialSpectrum ≅
        SequentialSpectrum.toHomotopyCategory.obj I,
      InducesConjugation (ε.comp (SequentialSpectrum.homotopyGroupMulEquivOfIso e 0).toMonoidHom)

/-- The morphisms between spectra with involution that satisfy `P` which are Borel weak
equivalences. -/
def moduliEquivalences (P : ObjectProperty (GSpectrum.{0} ℤˣ)) :
    MorphismProperty P.FullSubcategory :=
  (borelWeakEquivalences.{0} ℤˣ).inverseImage P.ι

instance (P : ObjectProperty (GSpectrum.{0} ℤˣ)) : (moduliEquivalences P).IsMultiplicative := by
  unfold moduliEquivalences
  infer_instance

/-- The category of the spectra with involution that satisfy `P`, with the Borel weak equivalences
between them as morphisms. -/
abbrev ModuliCategory (P : ObjectProperty (GSpectrum.{0} ℤˣ)) :=
  WideSubcategory (moduliEquivalences P)

/-- The space `T(Bℤ/2, B hAut(I_{ℤ(1)}))_c` of complex conjugations on `I_{ℤ(1)}`: the maps
`ν : Bℤ/2 → B hAut(I_{ℤ(1)})` that induce the sign representation of `ℤ/2` on `ℤ(1)` on `π₁`. It
is modelled by the nerve of the category of the spectra with an action of `ℤ/2` that are
complex conjugations on `I_{ℤ(1)}`, with their equivariant weak equivalences. Its vertices are
the conjugations `ν`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.50
See more: freed-hopkins-reflection-positivity-invertible-phases p.50
Convention: a map from `Bℤ/2` to `B hAut(X)` is a naive `ℤ/2`-spectrum with underlying spectrum equivalent to `X`, and the space of such maps is the nerve of the category of these spectra and Borel weak equivalences (Dwyer–Kan classification of actions); `ℤ/2` is `ℤˣ`. -/
def complexConjugationSpace : SSet.{1} :=
  nerve (ModuliCategory IsComplexConjugation)

/-- The space `T(Bℤ/2, B hAut(I_{ℂˣ}))_c` of complex conjugations on a spectrum `I = I_{ℂˣ}` with
character `ε : π_0 I → ℂˣ`: the maps `ν' : Bℤ/2 → B hAut(I_{ℂˣ})` whose effect on `π₁` is the
action of `ℤ/2` on `ℂˣ` by complex conjugation. It is modelled by the nerve of the category of
the spectra with an action of `ℤ/2` that are complex conjugations on `I`, with their equivariant
weak equivalences.

See more: freed-hopkins-reflection-positivity-invertible-phases p.50
See more: freed-hopkins-reflection-positivity-invertible-phases p.50
Convention: a map from `Bℤ/2` to `B hAut(X)` is a naive `ℤ/2`-spectrum with underlying spectrum equivalent to `X`, and the space of such maps is the nerve of the category of these spectra and Borel weak equivalences (Dwyer–Kan classification of actions); the maps are unbased, so the effect on `π₁` is read up to an automorphism of `I`, the chosen equivalence; when `ε` does not exhibit `I` as an `I_{ℂˣ}`, which the source does not consider, the space is empty. -/
def characterConjugationSpace {I : SequentialSpectrum.{0}} (ε : I.homotopyGroup 0 →* ℂˣ) :
    SSet.{1} :=
  nerve (ModuliCategory (IsCharacterConjugation ε))

/-- The spectra with involution in the component of `X₀`: those that a zigzag of equivariant weak
equivalences joins to it. -/
def IsJoinedTo (X₀ : GSpectrum.{0} ℤˣ) : ObjectProperty (GSpectrum.{0} ℤˣ) := fun X =>
  Zigzag (J := WideSubcategory (borelWeakEquivalences.{0} ℤˣ)) ⟨X⟩ ⟨X₀⟩

/-- A spectrum with involution is a real structure on `J = I_{ℤ(1)}` when a zigzag of equivariant
weak equivalences joins it to the twist `J^γ` by `γ = 1 - σ`. -/
def IsRealStructure (J : SequentialSpectrum.{0}) : ObjectProperty (GSpectrum.{0} ℤˣ) :=
  IsJoinedTo (gammaTwist ((trivial ℤˣ).obj J))

/-- The space of real structures on `J = I_{ℤ(1)}`: the path component of the space of complex
conjugations that contains `γ = 1 - σ`, which is its distinguished point. It is modelled by the
nerve of the category of the spectra with an action of `ℤ/2` that equivariant weak equivalences
join to `J^γ`, with those equivalences.

See more: freed-hopkins-reflection-positivity-invertible-phases p.51
See more: freed-hopkins-reflection-positivity-invertible-phases p.50
See more: freed-hopkins-reflection-positivity-invertible-phases p.51
Convention: a map from `Bℤ/2` to `B hAut(J)` is a naive `ℤ/2`-spectrum with underlying spectrum equivalent to `J`, and the space of such maps is the nerve of the category of these spectra and Borel weak equivalences; the component is that of `J^γ` in this nerve, and it lies among the complex conjugations as soon as `J` is an `I_{ℤ(1)}`. -/
def realStructureSpace (J : SequentialSpectrum.{0}) : SSet.{1} :=
  nerve (ModuliCategory (IsRealStructure J))

/-- The inclusion `ΩY → fiber f` of the loops of the target in the homotopy fibre of an
equivariant map. -/
def fiberInclusion {X Y : GSpectrum.{0} ℤˣ} (f : X ⟶ Y) : Y.loop ⟶ fiber f :=
  ⟨SequentialSpectrum.fiberIncl f.hom, fun n g _ =>
    ContinuousMap.MappingFiber.ext (X.act_base n g).symm fun _ => rfl⟩

/-- The equivariant counit `Σ Ω Y → Y`. -/
def loopCounit (Y : GSpectrum.{0} ℤˣ) : Y.loop.suspension ⟶ Y :=
  ⟨Y.toSequentialSpectrum.loopCounit, fun _ _ => Quot.ind fun _ => rfl⟩

/-- The class of the connecting map `Y → Σ (fiber f)` in the cofibration sequence
`X → Y → Σ (fiber f)` of an equivariant map `f`: the inverse of the counit `Σ Ω Y → Y` followed by
the suspension of the inclusion of the loops in the homotopy fibre. -/
def cofiberClass {X Y : GSpectrum.{0} ℤˣ} (f : X ⟶ Y) :
    BorelHomotopyClasses Y (fiber f).suspension :=
  (Localization.isoOfHom (toBorelHomotopyCategory ℤˣ) (borelWeakEquivalences ℤˣ) (loopCounit Y)
      Y.toSequentialSpectrum.weakEquivalences_loopCounit).inv ≫
    (toBorelHomotopyCategory ℤˣ).map (suspensionMap (fiberInclusion f))

/-- The class `q` is, up to isomorphism of its target, the projection to the cofibre of the
equivariant map `f`. -/
def IsCofiberMap {X Y Z : GSpectrum.{0} ℤˣ} (f : X ⟶ Y) (q : BorelHomotopyClasses Y Z) : Prop :=
  ∃ e : (toBorelHomotopyCategory ℤˣ).obj (fiber f).suspension ≅
    (toBorelHomotopyCategory ℤˣ).obj Z, q = cofiberClass f ≫ e.hom

/-- The fixed real structures `γ` on `J = I_{ℤ(1)}` and `ν'₀` on `I_{ℂˣ}`, with their sequence
`J^γ → Hℂ → I_{ℂˣ}`. The distinguished point `γ = 1 - σ` of the space `realStructureSpace J` of
real structures is the spectrum `gammaTwist ((trivial ℤˣ).obj J)`. The spectrum `complex` is `Hℂ`
with the real structure induced from `ν'₀`, which is complex conjugation, and `incl` is the
equivariant inclusion of `ℤ(1)`. The spectrum `units` is `I_{ℂˣ}` with the real structure `ν'₀`
that the equivalence of real structures assigns to `γ`: it is the cofibre of `incl`, and `exp`
is the map to it, the exponential.

See more: freed-hopkins-reflection-positivity-invertible-phases p.52
See more: freed-hopkins-reflection-positivity-invertible-phases p.51
See more: freed-hopkins-reflection-positivity-invertible-phases p.52
Convention: a real structure is the spectrum with involution that it classifies, and the space of real structures, with distinguished point `γ`, is `realStructureSpace J`; the cofibre of a map of spectra is the suspension of its homotopy fibre; `Hℂ` is given by its homotopy and involution, which determine it. -/
structure FixedRealStructure (J : SequentialSpectrum.{0}) where
  /-- The spectrum `Hℂ` with its real structure. -/
  complex : GSpectrum.{0} ℤˣ
  /-- The inclusion `I_{ℤ(1)}^γ → Hℂ`. -/
  incl : gammaTwist ((trivial ℤˣ).obj J) ⟶ complex
  /-- The spectrum `I_{ℂˣ}` with the real structure `ν'₀`. -/
  units : GSpectrum.{0} ℤˣ
  /-- The exponential map. -/
  exp : BorelHomotopyClasses complex units
  /-- The inclusion is that of `ℤ(1)` in `ℂ` with complex conjugation, and the exponential is
  its cofibre. -/
  isSequence : IsRealExponentialInclusion J 0 incl ∧ IsCofiberMap incl exp

/-- A spectrum with involution is a real structure on `I_{ℂˣ}`, for fixed real structures `S`,
when a zigzag of equivariant weak equivalences joins it to `S.units`. -/
def FixedRealStructure.IsUnitsRealStructure {J : SequentialSpectrum.{0}}
    (S : FixedRealStructure J) : ObjectProperty (GSpectrum.{0} ℤˣ) :=
  IsJoinedTo S.units

/-- The space of real structures on `I_{ℂˣ}`: the path component of the space of complex
conjugations on it that corresponds to the space of real structures on `I_{ℤ(1)}`. The cofibre
sequence `I_{ℤ(1)} → Hℂ → I_{ℂˣ}` carries the distinguished point `γ` of the latter to `ν'₀`, so
this is the component of `ν'₀`, modelled by the nerve of the category of the spectra with an
action of `ℤ/2` that equivariant weak equivalences join to it, with those equivalences.

See more: freed-hopkins-reflection-positivity-invertible-phases p.51
See more: freed-hopkins-reflection-positivity-invertible-phases p.50
See more: freed-hopkins-reflection-positivity-invertible-phases p.51
Convention: a map from `Bℤ/2` to `B hAut(I_{ℂˣ})` is a naive `ℤ/2`-spectrum with underlying spectrum equivalent to `I_{ℂˣ}`; an equivalence of spaces matches path components, so the component matching that of `γ` is that of the image `S.units` of `γ`. -/
def FixedRealStructure.unitsRealStructureSpace {J : SequentialSpectrum.{0}}
    (S : FixedRealStructure J) : SSet.{1} :=
  nerve (ModuliCategory S.IsUnitsRealStructure)

end GSpectrum

end
