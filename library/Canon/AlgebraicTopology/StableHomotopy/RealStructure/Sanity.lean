import Canon.AlgebraicTopology.StableHomotopy.RealStructure
import Canon.AlgebraicTopology.StableHomotopy.DiscreteTheory.Sanity
import Canon.AlgebraicTopology.StableHomotopy.AndersonDual.Sanity
import Canon.AlgebraicTopology.StableHomotopy.BrownComenetzDual.Sanity
import Canon.Lemmas.StableHomotopy.DeformationClassDegree
import Canon.Lemmas.StableHomotopy.EquivariantFiberInvariance
import Canon.Lemmas.StableHomotopy.FiberOfFiberProj
import Canon.Lemmas.StableHomotopy.RealInclusionUnique

/-!
# Tests for complex conjugations and real structures

The twist `γ` of an `I_{ℤ(1)}` is a complex conjugation and trivial involutions are none, of
`ℤ(1)` or of `ℂˣ`. For fixed real structures the exponential is onto on `π_0` with kernel `ℤ(1)`,
the spectrum of `ν'₀` is an `I_{ℂˣ}`, and its involution is complex conjugation of `ℂˣ` under a
character that turns the exponential into `exp : ℂ → ℂˣ`. Each space of real structures is the path
component of `γ`, respectively `ν'₀`, in the space of complex conjugations; it is not empty and does
not depend on the choices made.
-/

noncomputable section

namespace GSpectrum

open CategoryTheory

variable {J : SequentialSpectrum.{0}}

/-- An equivariant map commutes with the involutions on homotopy groups. -/
theorem homotopyGroupMap_actMap {X Y : GSpectrum.{0} ℤˣ} (f : X ⟶ Y) (k : ℤ)
    (z : X.toSequentialSpectrum.homotopyGroup k) :
    SequentialSpectrum.Hom.homotopyGroupMap f.hom k
        (SequentialSpectrum.Hom.homotopyGroupMap (X.actMap (-1)) k z) =
      SequentialSpectrum.Hom.homotopyGroupMap (Y.actMap (-1)) k
        (SequentialSpectrum.Hom.homotopyGroupMap f.hom k z) := by
  have h : X.actMap (-1) ≫ f.hom = f.hom ≫ Y.actMap (-1) :=
    SequentialSpectrum.hom_ext fun n x => f.hom_act n (-1) x
  rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp, h,
    SequentialSpectrum.Hom.homotopyGroupMap_comp]

namespace IsComplexConjugation

/-- The twist `γ = 1 - σ` of `I_{ℤ(1)}` is a complex conjugation. -/
theorem gammaTwist (hJ : J.IsAndersonDual 0) :
    IsComplexConjugation (GSpectrum.gammaTwist ((trivial ℤˣ).obj J)) := by
  have : IsIso (SequentialSpectrum.toHomotopyCategory.map
      (Y := (GSpectrum.gammaTwist ((trivial ℤˣ).obj J)).toSequentialSpectrum) J.loopUnit) :=
    SequentialSpectrum.weakEquivalences.Q_inverts _ J.weakEquivalences_loopUnit
  exact ⟨hJ.of_iso (asIso (SequentialSpectrum.toHomotopyCategory.map
      (Y := (GSpectrum.gammaTwist ((trivial ℤˣ).obj J)).toSequentialSpectrum) J.loopUnit)),
    homotopyGroupMap_actHom_gammaTwist_trivial J 0⟩

/-- The space of complex conjugations is not empty when `I_{ℤ(1)}` exists. -/
theorem nonempty_space (hJ : J.IsAndersonDual 0) :
    Nonempty (complexConjugationSpace.obj (Opposite.op (SimplexCategory.mk 0))) :=
  ⟨ComposableArrows.mk₀ ⟨⟨_, gammaTwist hJ⟩⟩⟩

/-- The trivial involution is no complex conjugation: `ℤ(1)` has no element of order two. -/
theorem not_trivial : ¬ IsComplexConjugation ((trivial ℤˣ).obj J) := fun h => by
  obtain ⟨e⟩ := h.1.nonempty_mulEquiv_int
  have hz := (h.2 (e.symm (Multiplicative.ofAdd 1))).symm.trans
    (SequentialSpectrum.Hom.homotopyGroupMap_id _ _)
  have h1 := congrArg (Multiplicative.toAdd ∘ e) hz
  simp at h1

/-- The point spectrum carries no complex conjugation. -/
theorem not_point (X : GSpectrum.{0} ℤˣ)
    (e : SequentialSpectrum.toHomotopyCategory.obj X.toSequentialSpectrum ≅
      SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.point.{0}) :
    ¬ IsComplexConjugation X := fun h =>
  SequentialSpectrum.not_isAndersonDual_point 0 (h.1.of_iso e)

/-- Being a complex conjugation is invariant under equivariant weak equivalences. -/
theorem iff_of_weakEquivalence {X Y : GSpectrum.{0} ℤˣ} (f : X ⟶ Y)
    (hf : borelWeakEquivalences ℤˣ f) : IsComplexConjugation X ↔ IsComplexConjugation Y := by
  have : IsIso (SequentialSpectrum.toHomotopyCategory.map f.hom) :=
    SequentialSpectrum.weakEquivalences.Q_inverts _ hf
  let e := asIso (SequentialSpectrum.toHomotopyCategory.map f.hom)
  refine ⟨fun h => ⟨h.1.of_iso e, fun z => ?_⟩, fun h => ⟨h.1.of_iso e.symm, fun z => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := (hf 0).2 z
    exact (homotopyGroupMap_actMap f 0 x).symm.trans ((congrArg _ (h.2 x)).trans (map_inv _ x))
  · exact (hf 0).1 ((homotopyGroupMap_actMap f 0 z).trans ((h.2 _).trans (map_inv _ z).symm))

end IsComplexConjugation

namespace IsRealStructure

/-- The twist `γ` is a real structure. -/
theorem gammaTwist : IsRealStructure J (GSpectrum.gammaTwist ((trivial ℤˣ).obj J)) :=
  Relation.ReflTransGen.refl

/-- The real structures on an `I_{ℤ(1)}` lie among the complex conjugations. -/
theorem isComplexConjugation (hJ : J.IsAndersonDual 0) {X : GSpectrum.{0} ℤˣ}
    (h : IsRealStructure J X) : IsComplexConjugation X := by
  suffices H : ∀ a b : WideSubcategory (borelWeakEquivalences.{0} ℤˣ), Zigzag a b →
      IsComplexConjugation b.obj → IsComplexConjugation a.obj from
    H _ _ h (IsComplexConjugation.gammaTwist hJ)
  intro a b hab hb
  induction hab with
  | refl => exact hb
  | tail _ hz ih =>
    rcases hz with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact ih ((IsComplexConjugation.iff_of_weakEquivalence f.1 f.2).2 hb)
    · exact ih ((IsComplexConjugation.iff_of_weakEquivalence f.1 f.2).1 hb)

/-- The trivial involution is no real structure. -/
theorem not_trivial (hJ : J.IsAndersonDual 0) : ¬ IsRealStructure J ((trivial ℤˣ).obj J) :=
  fun h => IsComplexConjugation.not_trivial (h.isComplexConjugation hJ)

/-- The space of real structures has `γ` as a point. -/
theorem nonempty_space : Nonempty ((realStructureSpace J).obj (Opposite.op (SimplexCategory.mk 0))) :=
  ⟨ComposableArrows.mk₀ ⟨⟨_, gammaTwist⟩⟩⟩

end IsRealStructure

namespace IsCharacterConjugation

/-- The defining equation of a conjugation of `ℂˣ`, on a class. -/
theorem apply_actMap {I : SequentialSpectrum.{0}} {ε : I.homotopyGroup 0 →* ℂˣ}
    {X : GSpectrum.{0} ℤˣ}
    {e : SequentialSpectrum.toHomotopyCategory.obj X.toSequentialSpectrum ≅
      SequentialSpectrum.toHomotopyCategory.obj I}
    (he : InducesConjugation
      (ε.comp (SequentialSpectrum.homotopyGroupMulEquivOfIso e 0).toMonoidHom))
    (z : X.toSequentialSpectrum.homotopyGroup 0) :
    (ε (SequentialSpectrum.homotopyGroupMulEquivOfIso e 0
        (SequentialSpectrum.Hom.homotopyGroupMap (X.actMap (-1)) 0 z)) : ℂ) =
      starRingEnd ℂ (ε (SequentialSpectrum.homotopyGroupMulEquivOfIso e 0 z) : ℂ) :=
  he z

/-- The trivial involution is no conjugation of `ℂˣ`. -/
theorem not_trivial {I : SequentialSpectrum.{0}} (ε : I.homotopyGroup 0 →* ℂˣ)
    (K : SequentialSpectrum.{0}) : ¬ IsCharacterConjugation ε ((trivial ℤˣ).obj K) := by
  rintro ⟨hI, e, he⟩
  obtain ⟨y, hy⟩ := hI.bijective_character.2 (Units.mk0 Complex.I Complex.I_ne_zero)
  obtain ⟨z, rfl⟩ := (SequentialSpectrum.homotopyGroupMulEquivOfIso e 0).surjective y
  have h := apply_actMap he z
  rw [show SequentialSpectrum.Hom.homotopyGroupMap (((trivial ℤˣ).obj K).actMap (-1)) 0 z = z from
    SequentialSpectrum.Hom.homotopyGroupMap_id _ _, hy] at h
  simp [Complex.ext_iff] at h
  norm_num at h

/-- A conjugation fixes exactly the classes with real values and is an involution of `π_0`. -/
theorem involutive {I : SequentialSpectrum.{0}} {ε : I.homotopyGroup 0 →* ℂˣ}
    {X : GSpectrum.{0} ℤˣ} (h : IsCharacterConjugation ε X)
    (z : X.toSequentialSpectrum.homotopyGroup 0) :
    SequentialSpectrum.Hom.homotopyGroupMap (X.actMap (-1)) 0
      (SequentialSpectrum.Hom.homotopyGroupMap (X.actMap (-1)) 0 z) = z := by
  obtain ⟨hI, e, he⟩ := h
  refine (SequentialSpectrum.homotopyGroupMulEquivOfIso e 0).injective
    (hI.bijective_character.1 (Units.ext ?_))
  rw [apply_actMap he, apply_actMap he, Complex.conj_conj]

/-- The point spectrum has no conjugation of `ℂˣ`. -/
theorem isEmpty_space_point (ε : SequentialSpectrum.point.{0}.homotopyGroup 0 →* ℂˣ) :
    IsEmpty ((characterConjugationSpace ε).obj (Opposite.op (SimplexCategory.mk 0))) :=
  ⟨fun F => SequentialSpectrum.not_isBrownComenetzDual_point ε (F.obj 0).obj.property.1⟩

end IsCharacterConjugation

/-- Exactness after one suspension: a class of `Σ Ω Y` dies in `Σ (fiber f)` exactly when its image
in `Y` comes from `X`. -/
theorem suspensionMap_fiberIncl_eq_one_iff {X Y : SequentialSpectrum.{0}} (f : X ⟶ Y) (n : ℤ)
    (u : Y.loop.suspension.homotopyGroup (n + 1)) :
    (SequentialSpectrum.suspensionMap (SequentialSpectrum.fiberIncl f)).homotopyGroupMap (n + 1) u =
        1 ↔
      ∃ v, f.homotopyGroupMap (n + 1) v = Y.loopCounit.homotopyGroupMap (n + 1) u := by
  obtain ⟨y, rfl⟩ := (Y.loop.suspensionHomotopyGroupEquiv n).surjective u
  have key : ∀ v, Y.loopCounit.homotopyGroupMap (n + 1) (Y.loop.suspensionHomotopyGroupEquiv n
      ((SequentialSpectrum.loopMap f).homotopyGroupMap n v)) =
      f.homotopyGroupMap (n + 1) (X.loopCounit.homotopyGroupMap (n + 1)
        (X.loop.suspensionHomotopyGroupEquiv n v)) := fun v => by
    rw [← SequentialSpectrum.Hom.homotopyGroupMap_suspensionHomotopyGroupEquiv,
      ← SequentialSpectrum.Hom.homotopyGroupMap_comp, SequentialSpectrum.loopCounit_naturality,
      SequentialSpectrum.Hom.homotopyGroupMap_comp]
  rw [SequentialSpectrum.Hom.homotopyGroupMap_suspensionHomotopyGroupEquiv,
    MulEquiv.map_eq_one_iff]
  constructor
  · intro h
    obtain ⟨v, rfl⟩ := SequentialSpectrum.exists_homotopyGroupMap_loopMap_eq f n y h
    exact ⟨_, (key v).symm⟩
  · rintro ⟨v, hv⟩
    obtain ⟨v', rfl⟩ := (X.weakEquivalences_loopCounit (n + 1)).2 v
    obtain ⟨v'', rfl⟩ := (X.loop.suspensionHomotopyGroupEquiv n).surjective v'
    rw [← (Y.loop.suspensionHomotopyGroupEquiv n).injective
      ((Y.weakEquivalences_loopCounit (n + 1)).1 ((key v'').trans hv)),
      SequentialSpectrum.homotopyGroupMap_loopMap_comp]

/-- On `π_0` the kernel of the projection to a cofibre is the image of the map. -/
theorem IsCofiberMap.eq_one_iff {X Y Z : GSpectrum.{0} ℤˣ} {f : X ⟶ Y}
    {q : BorelHomotopyClasses Y Z} (hq : IsCofiberMap f q)
    (w : Y.toSequentialSpectrum.homotopyGroup 0) :
    ((hoForget (G := ℤˣ) ⋙ SequentialSpectrum.hoHomotopyGroupCommGrp 0).map
        q).hom w = 1 ↔
      ∃ v, SequentialSpectrum.Hom.homotopyGroupMap f.hom 0 v = w := by
  obtain ⟨e, he⟩ := hq
  let F := hoForget (G := ℤˣ) ⋙ SequentialSpectrum.hoHomotopyGroupCommGrp.{0} 0
  let C := Y.toSequentialSpectrum
  let c : C.loop.suspension.homotopyGroup 0 →* C.homotopyGroup 0 :=
    C.loopCounit.homotopyGroupMap 0
  obtain ⟨u, hu⟩ : ∃ u, c u = w := (C.weakEquivalences_loopCounit 0).2 w
  have h1 : (F.map q).hom w = (F.map e.hom).hom
      ((SequentialSpectrum.suspensionMap (SequentialSpectrum.fiberIncl f.hom)).homotopyGroupMap
        0 u) := by
    rw [he, F.map_comp, cofiberClass, F.map_comp, ← hu]
    refine congrArg (F.map e.hom).hom (congrArg
      ((SequentialSpectrum.suspensionMap (SequentialSpectrum.fiberIncl f.hom)).homotopyGroupMap
        0) ?_)
    let c₀ := Localization.isoOfHom (toBorelHomotopyCategory ℤˣ) (borelWeakEquivalences ℤˣ)
      (loopCounit Y) Y.toSequentialSpectrum.weakEquivalences_loopCounit
    exact (F.mapIso c₀).commGroupIsoToMulEquiv.symm_apply_apply u
  change (F.map q).hom w = 1 ↔ _
  rw [h1]
  refine ((F.mapIso e).commGroupIsoToMulEquiv.map_eq_one_iff).trans ?_
  have h2 := suspensionMap_fiberIncl_eq_one_iff f.hom (-1)
  rw [show (-1 : ℤ) + 1 = 0 by norm_num] at h2
  rw [← hu]
  exact h2 u

namespace FixedRealStructure

/-- Fixed real structures exist on some model in every class of `I_{ℤ(1)}`. -/
theorem exists_model {J₀ : SequentialSpectrum.{0}} (hJ₀ : J₀.IsAndersonDual 0) :
    ∃ J : SequentialSpectrum.{0},
      Nonempty (SequentialSpectrum.toHomotopyCategory.obj J₀ ≅
        SequentialSpectrum.toHomotopyCategory.obj J) ∧ Nonempty (FixedRealStructure J) := by
  obtain ⟨J, hJ, C, i, hi⟩ := IsRealExponentialInclusion.exists_model hJ₀ 0
  exact ⟨J, hJ, ⟨⟨C, i, (fiber i).suspension, cofiberClass i, hi, Iso.refl _,
    (Category.comp_id _).symm⟩⟩⟩

/-- The point spectrum has no fixed real structure. -/
theorem isEmpty_point : IsEmpty (FixedRealStructure SequentialSpectrum.point.{0}) :=
  ⟨fun E => SequentialSpectrum.not_isAndersonDual_point 0 E.isSequence.1.1⟩

/-- On `π_0` the kernel of the exponential is the image of `ℤ(1)`. -/
theorem exp_eq_one_iff (E : FixedRealStructure J)
    (w : E.complex.toSequentialSpectrum.homotopyGroup 0) :
    ((GSpectrumTrivialSanity.hoForget ℤˣ ⋙ SequentialSpectrum.hoHomotopyGroupCommGrp 0).map
        E.exp).hom w = 1 ↔
      ∃ v, SequentialSpectrum.Hom.homotopyGroupMap E.incl.hom 0 v = w :=
  IsCofiberMap.eq_one_iff E.isSequence.2 w

/-- The exponential is not zero on `π_0`. -/
theorem exists_exp_ne_one (E : FixedRealStructure J) :
    ∃ w, ((GSpectrumTrivialSanity.hoForget ℤˣ ⋙ SequentialSpectrum.hoHomotopyGroupCommGrp 0).map
      E.exp).hom w ≠ 1 := by
  obtain ⟨-, -, ι, hι, -, -, hr⟩ := E.isSequence.1
  obtain ⟨w, hw⟩ := hι.2 (Multiplicative.ofAdd (Real.pi * Complex.I))
  refine ⟨w, fun h => ?_⟩
  obtain ⟨v, rfl⟩ := (exp_eq_one_iff E w).1 h
  have h1 : Complex.exp (Multiplicative.toAdd (Multiplicative.ofAdd (Real.pi * Complex.I))) = 1 :=
    (Set.ext_iff.1 hr _).1 ⟨v, hw⟩
  rw [toAdd_ofAdd, Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-- The exponential is onto on `π_0`. -/
theorem surjective_exp (E : FixedRealStructure J) :
    Function.Surjective ((GSpectrumTrivialSanity.hoForget ℤˣ ⋙
      SequentialSpectrum.hoHomotopyGroupCommGrp 0).map E.exp).hom := by
  obtain ⟨h, e, he⟩ := E.isSequence
  let F := GSpectrumTrivialSanity.hoForget ℤˣ ⋙ SequentialSpectrum.hoHomotopyGroupCommGrp.{0} 0
  rw [he, F.map_comp]
  refine (F.mapIso e).commGroupIsoToMulEquiv.surjective.comp ?_
  rw [cofiberClass, F.map_comp]
  refine fun y => ?_
  have hs : Function.Surjective
      ((SequentialSpectrum.suspensionMap (SequentialSpectrum.fiberIncl E.incl.hom)).homotopyGroupMap
        0) := ?_
  · exact hs.comp ((F.mapIso (Localization.isoOfHom (toBorelHomotopyCategory ℤˣ) (borelWeakEquivalences ℤˣ)
        (loopCounit E.complex)
        E.complex.toSequentialSpectrum.weakEquivalences_loopCounit)).commGroupIsoToMulEquiv.symm
        |>.surjective) y
  suffices hs : Function.Surjective
      ((SequentialSpectrum.suspensionMap (SequentialSpectrum.fiberIncl E.incl.hom)).homotopyGroupMap
        (-1 + 1)) by simpa using hs
  intro y
  obtain ⟨z, rfl⟩ :=
    ((fiber E.incl).toSequentialSpectrum.suspensionHomotopyGroupEquiv (-1)).surjective y
  have : Subsingleton ((gammaTwist ((trivial ℤˣ).obj J)).toSequentialSpectrum.homotopyGroup (-1)) :=
    have : Subsingleton (J.homotopyGroup (-1)) := by
      simpa using h.1.subsingleton_homotopyGroup_sub_one
    (Equiv.ofBijective _ (bijective_homotopyGroupMap_loopUnit_gammaTwist J (-1))).symm.subsingleton
  obtain ⟨w, rfl⟩ := SequentialSpectrum.exists_homotopyGroupMap_fiberIncl_eq E.incl.hom (-1) z
    (Subsingleton.elim (α := (gammaTwist ((trivial ℤˣ).obj J)).toSequentialSpectrum.homotopyGroup
      (-1)) _ _)
  exact ⟨E.complex.toSequentialSpectrum.loop.suspensionHomotopyGroupEquiv (-1) w,
    SequentialSpectrum.Hom.homotopyGroupMap_suspensionHomotopyGroupEquiv _ _ _⟩

/-- The spectrum of `ν'₀` is an `I_{ℂˣ}`: it is isomorphic to one in the homotopy category of
spectra. -/
theorem exists_iso_units (E : FixedRealStructure J) :
    ∃ (I : SequentialSpectrum.{0}) (ε : I.homotopyGroup 0 →* ℂˣ), I.IsBrownComenetzDual ε ∧
      Nonempty (SequentialSpectrum.toHomotopyCategory.obj E.units.toSequentialSpectrum ≅
        SequentialSpectrum.toHomotopyCategory.obj I) := by
  obtain ⟨⟨⟨H, I, θ, ε, f, hH, hR, hI, hf, ⟨j₀⟩⟩, hC, ι, hι, -, hinj, hr⟩, e, -⟩ := E.isSequence
  refine ⟨I, ε, hI, ?_⟩
  let P := SequentialSpectrum.fiberProj f
  have : IsIso (SequentialSpectrum.toHomotopyCategory.map
      (Y := (GSpectrum.gammaTwist ((trivial ℤˣ).obj J)).toSequentialSpectrum) J.loopUnit) :=
    SequentialSpectrum.weakEquivalences.Q_inverts _ J.weakEquivalences_loopUnit
  let a : SequentialSpectrum.toHomotopyCategory.obj
        (GSpectrum.gammaTwist ((trivial ℤˣ).obj J)).toSequentialSpectrum ≅
      SequentialSpectrum.toHomotopyCategory.obj (SequentialSpectrum.fiber f) :=
    (asIso (SequentialSpectrum.toHomotopyCategory.map
      (Y := (GSpectrum.gammaTwist ((trivial ℤˣ).obj J)).toSequentialSpectrum) J.loopUnit)).symm ≪≫
        j₀
  let α := SequentialSpectrum.homotopyGroupMulEquivOfIso a 0
  let χ₁ : (GSpectrum.gammaTwist ((trivial ℤˣ).obj J)).toSequentialSpectrum.homotopyGroup 0 →*
      Multiplicative ℂ :=
    (θ.comp (P.homotopyGroupMap 0)).comp α.toMonoidHom
  let χ₂ := ι.comp (SequentialSpectrum.Hom.homotopyGroupMap E.incl.hom 0)
  have hr₁ : Set.range χ₁ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1} :=
    Set.ext fun ζ => ⟨fun ⟨z, hz⟩ => hz ▸ SequentialSpectrum.exp_comp_fiberProj f hf _,
      fun hζ => by
        obtain ⟨z, hz⟩ := SequentialSpectrum.exists_comp_fiberProj_eq f hH hI hf _ hζ
        exact ⟨α.symm z, (congrArg (fun y => θ (P.homotopyGroupMap 0 y))
          (α.apply_symm_apply z)).trans hz⟩⟩
  obtain ⟨m, hm, hχ⟩ := Complex.exists_eq_zpow_of_range_eq (χ := χ₂) (hι.1.comp hinj) hr hr₁
  have hpow : Function.Bijective fun ζ : Multiplicative ℂ => ζ ^ m := by
    rcases hm with rfl | rfl
    · simpa using! Function.bijective_id
    · simpa using (Equiv.inv (Multiplicative ℂ)).bijective
  obtain ⟨b, hb, -⟩ := (FurtherNotions.CharacterDual.representsCharacters_of_isEilenbergMacLane
    (fun _ hj => FurtherNotions.CharacterDual.isMulTorsion_of_isAndersonDual E.isSequence.1.1 hj)
    (θ := (zpowGroupHom m).comp ι) ⟨hpow.comp hι, hC⟩).existsUnique_iso hR
  obtain ⟨c⟩ := SequentialSpectrum.nonempty_iso_fiber_of_iso E.incl.hom P a b
    ((hR _).1 (MonoidHom.ext fun z => by
      change θ (((SequentialSpectrum.hoHomotopyGroupCommGrp 0).map
        (SequentialSpectrum.toHomotopyCategory.map E.incl.hom ≫ b.hom)).hom z) =
          θ (((SequentialSpectrum.hoHomotopyGroupCommGrp 0).map
            (a.hom ≫ SequentialSpectrum.toHomotopyCategory.map P)).hom z)
      rw [Functor.map_comp, Functor.map_comp]
      exact (DFunLike.congr_fun hb _).trans (hχ z).symm))
  have : IsIso (SequentialSpectrum.toHomotopyCategory.map
      (SequentialSpectrum.fiberFiberProjToLoop f)) :=
    SequentialSpectrum.weakEquivalences.Q_inverts _
      (SequentialSpectrum.weakEquivalences_fiberFiberProjToLoop f)
  exact ⟨((GSpectrum.hoForget (G := ℤˣ)).mapIso e).symm ≪≫
    SequentialSpectrum.hoSuspension.mapIso
      (c ≪≫ asIso (SequentialSpectrum.toHomotopyCategory.map
        (SequentialSpectrum.fiberFiberProjToLoop f))) ≪≫ SequentialSpectrum.loopCounitIso I⟩

/-- The spectrum of `ν'₀` is a complex conjugation on the `I_{ℂˣ}` that is its underlying
spectrum, with a character that carries the exponential on `π_0` to `exp : ℂ → ℂˣ`. -/
theorem exists_isCharacterConjugation (E : FixedRealStructure J) :
    ∃ (ι : E.complex.toSequentialSpectrum.homotopyGroup 0 →* Multiplicative ℂ)
      (ε : E.units.toSequentialSpectrum.homotopyGroup 0 →* ℂˣ),
      Function.Bijective ι ∧ IsCharacterConjugation ε E.units ∧
        ∀ w, (ε (((GSpectrumTrivialSanity.hoForget ℤˣ ⋙
            SequentialSpectrum.hoHomotopyGroupCommGrp 0).map E.exp).hom w) : ℂ) =
          Complex.exp (Multiplicative.toAdd (ι w)) := by
  obtain ⟨I, εI, hI, ⟨Φ⟩⟩ := exists_iso_units E
  obtain ⟨ι, hι, hconj, -, hr⟩ := E.isSequence.1.2.2
  let expι : E.complex.toSequentialSpectrum.homotopyGroup 0 →* ℂˣ := MonoidHom.mk'
    (fun w => Units.mk0 (Complex.exp (Multiplicative.toAdd (ι w))) (Complex.exp_ne_zero _))
    fun w w' => Units.ext (by simp [Complex.exp_add])
  let q := ((GSpectrumTrivialSanity.hoForget ℤˣ ⋙
    SequentialSpectrum.hoHomotopyGroupCommGrp 0).map E.exp).hom
  have hker : ∀ w, q w = 1 ↔ expι w = 1 := fun w => by
    refine (exp_eq_one_iff E w).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨v, rfl⟩
      exact Units.ext ((Set.ext_iff.1 hr _).1 ⟨v, rfl⟩)
    · obtain ⟨v, hv⟩ := (Set.ext_iff.1 hr (ι w)).2 (congrArg Units.val h)
      exact ⟨v, hι.1 hv⟩
  let ε : E.units.toSequentialSpectrum.homotopyGroup 0 →* ℂˣ :=
    q.liftOfSurjective (surjective_exp E) ⟨expι, fun w hw => (hker w).1 hw⟩
  have hε : ∀ w, ε (q w) = expι w := fun w =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ w
  have hεb : Function.Bijective ε := by
    refine ⟨(injective_iff_map_eq_one _).2 fun z hz => ?_, fun u => ?_⟩
    · obtain ⟨w, rfl⟩ := surjective_exp E z
      exact (hker w).2 ((hε w).symm.trans hz)
    · obtain ⟨w, hw⟩ := hι.2 (Multiplicative.ofAdd (Complex.log u))
      exact ⟨q w, (hε w).trans (Units.ext (by simp [expι, hw, Complex.exp_log]))⟩
  have h₀ := hI.of_iso Φ.symm
  let σ : ℂˣ ≃* ℂˣ := (MulEquiv.ofBijective _ h₀.bijective_character).symm.trans
    (MulEquiv.ofBijective ε hεb)
  have hσ : ∀ z, σ (SequentialSpectrum.pullbackCharacter εI Φ.hom z) = ε z := fun z =>
    congrArg ε ((MulEquiv.ofBijective _ h₀.bijective_character).symm_apply_apply z)
  refine ⟨ι, ε, hι, ⟨?_, Iso.refl _, fun z => ?_⟩, fun w => congrArg Units.val (hε w)⟩
  · rw [SequentialSpectrum.isBrownComenetzDual_iff_bijective]
    intro B
    have key : SequentialSpectrum.pullbackCharacter (B := B) ε = fun g =>
        σ.toMonoidHom.comp (SequentialSpectrum.pullbackCharacter
          (SequentialSpectrum.pullbackCharacter εI Φ.hom) g) :=
      funext fun g => MonoidHom.ext fun z => (hσ _).symm
    rw [key]
    refine Function.Bijective.comp
      (g := fun u : B.homotopyGroup 0 →* ℂˣ => σ.toMonoidHom.comp u) ⟨fun u v huv => MonoidHom.ext fun z =>
      σ.injective (DFunLike.congr_fun huv z), fun u => ⟨σ.symm.toMonoidHom.comp u,
        MonoidHom.ext fun z => by exact σ.apply_symm_apply (u z)⟩⟩ (h₀ B).1
  · obtain ⟨w, rfl⟩ := surjective_exp E z
    have hnat : SequentialSpectrum.Hom.homotopyGroupMap (E.units.actMap (-1)) 0 (q w) =
        q (SequentialSpectrum.Hom.homotopyGroupMap (E.complex.actMap (-1)) 0 w) :=
      (hoForget_map_actMap E.exp (-1) 0 w).symm
    have hrefl : ∀ y, SequentialSpectrum.homotopyGroupMulEquivOfIso
        (Iso.refl (SequentialSpectrum.toHomotopyCategory.obj E.units.toSequentialSpectrum)) 0 y =
          y := fun y => congrArg (fun φ : (SequentialSpectrum.hoHomotopyGroupCommGrp 0).obj
        (SequentialSpectrum.toHomotopyCategory.obj E.units.toSequentialSpectrum) ⟶ _ => φ.hom y)
      ((SequentialSpectrum.hoHomotopyGroupCommGrp 0).map_id _)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [hrefl]
    erw [hrefl]
    change (ε (SequentialSpectrum.Hom.homotopyGroupMap (E.units.actMap (-1)) 0 (q w)) : ℂ) =
      starRingEnd ℂ (ε (q w) : ℂ)
    rw [hnat, hε]
    erw [hε]
    show Complex.exp _ = starRingEnd ℂ (Complex.exp _)
    rw [← Complex.exp_conj]
    exact congrArg Complex.exp (hconj w)

/-- The space of real structures on `I_{ℂˣ}` has `ν'₀` as a point. -/
theorem nonempty_unitsRealStructureSpace (E : FixedRealStructure J) :
    Nonempty (E.unitsRealStructureSpace.obj (Opposite.op (SimplexCategory.mk 0))) :=
  ⟨ComposableArrows.mk₀ ⟨⟨E.units, Relation.ReflTransGen.refl⟩⟩⟩

end FixedRealStructure

/-! ### The spaces -/

open Opposite Simplicial

/-- A vertex of the space of complex conjugations on `I_{ℤ(1)}` is an `I_{ℤ(1)}` whose involution
inverts `π_0 = ℤ(1)`, and its trivial involution is none: the effect on `π₁` is the sign. -/
theorem complexConjugationSpace_vertex_ne_trivial
    (F : complexConjugationSpace.obj (op ⦋0⦌)) (K : SequentialSpectrum.{0}) :
    (F.obj 0).obj.obj ≠ (trivial ℤˣ).obj K := fun h =>
  IsComplexConjugation.not_trivial (h ▸ (F.obj 0).obj.property)

/-- The twist `γ = 1 - σ` of each `I_{ℤ(1)}` is a vertex of the space of complex conjugations. -/
theorem complexConjugationSpace_exists_gamma (hJ : J.IsAndersonDual 0) :
    ∃ F : complexConjugationSpace.obj (op ⦋0⦌),
      (F.obj 0).obj.obj = GSpectrum.gammaTwist ((trivial ℤˣ).obj J) :=
  ⟨ComposableArrows.mk₀ ⟨⟨_, IsComplexConjugation.gammaTwist hJ⟩⟩, rfl⟩

/-- An edge of the space of complex conjugations is an equivariant weak equivalence. -/
theorem complexConjugationSpace_edge (F : complexConjugationSpace.obj (op ⦋1⦌)) :
    borelWeakEquivalences ℤˣ F.hom.hom.hom :=
  F.hom.property

/-- The trivial involution is no vertex of a space of complex conjugations on `I_{ℂˣ}`. -/
theorem characterConjugationSpace_vertex_ne_trivial {I : SequentialSpectrum.{0}}
    (ε : I.homotopyGroup 0 →* ℂˣ) (F : (characterConjugationSpace ε).obj (op ⦋0⦌))
    (K : SequentialSpectrum.{0}) : (F.obj 0).obj.obj ≠ (trivial ℤˣ).obj K := fun h =>
  IsCharacterConjugation.not_trivial ε K (h ▸ (F.obj 0).obj.property)

/-- The cofibre of `I_{ℤ(1)}^γ → Hℂ` is a vertex of the space of complex conjugations on its
underlying spectrum, which is an `I_{ℂˣ}`; so this space is not empty for some `I_{ℂˣ}`. -/
theorem characterConjugationSpace_exists_units {J₀ : SequentialSpectrum.{0}}
    (hJ₀ : J₀.IsAndersonDual 0) :
    ∃ (J : SequentialSpectrum.{0}) (E : FixedRealStructure J)
      (ε : E.units.toSequentialSpectrum.homotopyGroup 0 →* ℂˣ)
      (F : (characterConjugationSpace ε).obj (op ⦋0⦌)),
      E.units.toSequentialSpectrum.IsBrownComenetzDual ε ∧ (F.obj 0).obj.obj = E.units := by
  obtain ⟨J, -, ⟨E⟩⟩ := FixedRealStructure.exists_model hJ₀
  obtain ⟨-, ε, -, hε, -⟩ := E.exists_isCharacterConjugation
  exact ⟨J, E, ε, ComposableArrows.mk₀ ⟨⟨_, hε⟩⟩, hε.1, rfl⟩

/-- Being a complex conjugation of `I_{ℂˣ}` passes along equivariant weak equivalences. -/
theorem IsCharacterConjugation.iff_of_weakEquivalence {I : SequentialSpectrum.{0}}
    {ε : I.homotopyGroup 0 →* ℂˣ} {X Y : GSpectrum.{0} ℤˣ} (f : X ⟶ Y)
    (hf : borelWeakEquivalences ℤˣ f) :
    IsCharacterConjugation ε X ↔ IsCharacterConjugation ε Y := by
  have : IsIso (SequentialSpectrum.toHomotopyCategory.map f.hom) :=
    SequentialSpectrum.weakEquivalences.Q_inverts _ hf
  let u := asIso (SequentialSpectrum.toHomotopyCategory.map f.hom)
  have hu : ∀ (e : SequentialSpectrum.toHomotopyCategory.obj Y.toSequentialSpectrum ≅
      SequentialSpectrum.toHomotopyCategory.obj I) z,
      SequentialSpectrum.homotopyGroupMulEquivOfIso (u ≪≫ e) 0 z =
        SequentialSpectrum.homotopyGroupMulEquivOfIso e 0
          (SequentialSpectrum.Hom.homotopyGroupMap f.hom 0 z) := fun e z =>
    congrArg (fun φ : (SequentialSpectrum.hoHomotopyGroupCommGrp 0).obj
        (SequentialSpectrum.toHomotopyCategory.obj X.toSequentialSpectrum) ⟶ _ => φ.hom z)
      ((SequentialSpectrum.hoHomotopyGroupCommGrp 0).map_comp u.hom e.hom)
  constructor
  · rintro ⟨hI, e, he⟩
    refine ⟨hI, u.symm ≪≫ e, fun z => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, SequentialSpectrum.Hom.homotopyGroupMap f.hom 0 x = z := (hf 0).2 z
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [← homotopyGroupMap_actMap f 0 x, ← hu, ← hu, ← Iso.trans_assoc, Iso.self_symm_id,
      Iso.refl_trans]
    exact he x
  · rintro ⟨hI, e, he⟩
    refine ⟨hI, u ≪≫ e, fun z => ?_⟩
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [hu, hu, homotopyGroupMap_actMap f 0 z]
    exact he _

/-- The twist `γ` inverts `π_0`, for any spectrum. -/
theorem invertsPiZero_gammaTwist (J : SequentialSpectrum.{0}) :
    InvertsPiZero (GSpectrum.gammaTwist ((trivial ℤˣ).obj J)) :=
  homotopyGroupMap_actHom_gammaTwist_trivial J 0

/-- A homomorphism with a value that is not real does not turn the trivial involution into complex
conjugation. -/
theorem not_inducesConjugation_trivial (K : SequentialSpectrum.{0})
    (χ : ((trivial ℤˣ).obj K).toSequentialSpectrum.homotopyGroup 0 →* ℂˣ)
    (z : ((trivial ℤˣ).obj K).toSequentialSpectrum.homotopyGroup 0)
    (hz : (χ z : ℂ) = Complex.I) : ¬ InducesConjugation χ := fun h => by
  have h1 := h z
  rw [show SequentialSpectrum.Hom.homotopyGroupMap (((trivial ℤˣ).obj K).actMap (-1)) 0 z = z from
    SequentialSpectrum.Hom.homotopyGroupMap_id _ _, hz] at h1
  simp [Complex.ext_iff] at h1
  norm_num at h1

/-- The involution of a vertex of the space of real structures inverts `π_0`, for any spectrum
`J`: on `π₁` every point of the component of `γ` induces the sign. -/
theorem realStructureSpace_vertex_actMap (J : SequentialSpectrum.{0})
    (F : (realStructureSpace J).obj (op ⦋0⦌))
    (z : (F.obj 0).obj.obj.toSequentialSpectrum.homotopyGroup 0) :
    SequentialSpectrum.Hom.homotopyGroupMap ((F.obj 0).obj.obj.actMap (-1)) 0 z = z⁻¹ := by
  suffices H : ∀ a b : WideSubcategory (borelWeakEquivalences.{0} ℤˣ), Zigzag a b →
      InvertsPiZero b.obj → InvertsPiZero a.obj from
    H _ _ (F.obj 0).obj.property (invertsPiZero_gammaTwist J) z
  have step : ∀ {X Y : GSpectrum.{0} ℤˣ} (f : X ⟶ Y), borelWeakEquivalences ℤˣ f →
      (InvertsPiZero X ↔ InvertsPiZero Y) := fun f hf =>
    ⟨fun h y => by
      obtain ⟨x, rfl⟩ := (hf 0).2 y
      exact (homotopyGroupMap_actMap f 0 x).symm.trans ((congrArg _ (h x)).trans (map_inv _ x)),
    fun h x => (hf 0).1 ((homotopyGroupMap_actMap f 0 x).trans
      ((h _).trans (map_inv _ x).symm))⟩
  intro a b hab hb
  induction hab with
  | refl => exact hb
  | tail _ hz ih =>
    rcases hz with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact ih ((step f.1 f.2).2 hb)
    · exact ih ((step f.1 f.2).1 hb)

/-- An edge of the space of real structures induces isomorphisms of all homotopy groups. -/
theorem realStructureSpace_edge_bijective (J : SequentialSpectrum.{0})
    (F : (realStructureSpace J).obj (op ⦋1⦌)) (k : ℤ) :
    Function.Bijective (SequentialSpectrum.Hom.homotopyGroupMap F.hom.hom.hom.hom k) :=
  F.hom.property k

/-- The trivial involution is no vertex of the space of real structures on an `I_{ℤ(1)}`. -/
theorem realStructureSpace_vertex_ne_trivial (hJ : J.IsAndersonDual 0)
    (F : (realStructureSpace J).obj (op ⦋0⦌)) : (F.obj 0).obj.obj ≠ (trivial ℤˣ).obj J := fun h =>
  IsRealStructure.not_trivial hJ (h ▸ (F.obj 0).obj.property)

/-- The space of real structures on `J = I_{ℤ(1)}` is the path component of `γ` in the space of
complex conjugations: a spectrum with involution is a vertex of it exactly when it is a complex
conjugation that a path of equivalences of complex conjugations joins to `γ`. -/
theorem realStructureSpace_eq_component (hJ : J.IsAndersonDual 0) (X : GSpectrum.{0} ℤˣ) :
    (∃ F : (realStructureSpace J).obj (op ⦋0⦌), (F.obj 0).obj.obj = X) ↔
      ∃ h : IsComplexConjugation X, Zigzag (J := ModuliCategory IsComplexConjugation) ⟨⟨X, h⟩⟩
        ⟨⟨GSpectrum.gammaTwist ((trivial ℤˣ).obj J), IsComplexConjugation.gammaTwist hJ⟩⟩ := by
  constructor
  · rintro ⟨F, rfl⟩
    suffices H : ∀ a b : WideSubcategory (borelWeakEquivalences.{0} ℤˣ), Zigzag a b →
        ∀ hb : IsComplexConjugation b.obj, ∃ ha : IsComplexConjugation a.obj,
          Zigzag (J := ModuliCategory IsComplexConjugation) ⟨⟨a.obj, ha⟩⟩ ⟨⟨b.obj, hb⟩⟩ from
      H _ _ (F.obj 0).obj.property _
    intro a b hab
    induction hab with
    | refl => exact fun hb => ⟨hb, Relation.ReflTransGen.refl⟩
    | tail _ hz ih =>
      intro hb
      rcases hz with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · have hm := (IsComplexConjugation.iff_of_weakEquivalence f.1 f.2).2 hb
        exact (ih hm).imp fun _ h => h.tail (Or.inl ⟨⟨⟨f.1⟩, f.2⟩⟩)
      · have hm := (IsComplexConjugation.iff_of_weakEquivalence f.1 f.2).1 hb
        exact (ih hm).imp fun _ h => h.tail (Or.inr ⟨⟨⟨f.1⟩, f.2⟩⟩)
  · rintro ⟨h, hz⟩
    exact ⟨ComposableArrows.mk₀ ⟨⟨X, zigzag_obj_of_zigzag
      (F := ({ obj := fun Z => ⟨Z.obj.obj⟩, map := fun f => ⟨f.hom.hom, f.property⟩ } :
        ModuliCategory IsComplexConjugation ⥤ WideSubcategory (borelWeakEquivalences.{0} ℤˣ)))
      hz⟩⟩, rfl⟩

/-- The space of real structures on `I_{ℂˣ}` is the path component of `ν'₀` in the space of
complex conjugations on it. -/
theorem unitsRealStructureSpace_eq_component (E : FixedRealStructure J)
    {ε : E.units.toSequentialSpectrum.homotopyGroup 0 →* ℂˣ}
    (hE : IsCharacterConjugation ε E.units) (X : GSpectrum.{0} ℤˣ) :
    (∃ F : E.unitsRealStructureSpace.obj (op ⦋0⦌), (F.obj 0).obj.obj = X) ↔
      ∃ h : IsCharacterConjugation ε X,
        Zigzag (J := ModuliCategory (IsCharacterConjugation ε)) ⟨⟨X, h⟩⟩ ⟨⟨E.units, hE⟩⟩ := by
  constructor
  · rintro ⟨F, rfl⟩
    suffices H : ∀ a b : WideSubcategory (borelWeakEquivalences.{0} ℤˣ), Zigzag a b →
        ∀ hb : IsCharacterConjugation ε b.obj, ∃ ha : IsCharacterConjugation ε a.obj,
          Zigzag (J := ModuliCategory (IsCharacterConjugation ε)) ⟨⟨a.obj, ha⟩⟩ ⟨⟨b.obj, hb⟩⟩ from
      H _ _ (F.obj 0).obj.property _
    intro a b hab
    induction hab with
    | refl => exact fun hb => ⟨hb, Relation.ReflTransGen.refl⟩
    | tail _ hz ih =>
      intro hb
      rcases hz with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · have hm := (IsCharacterConjugation.iff_of_weakEquivalence f.1 f.2).2 hb
        exact (ih hm).imp fun _ h => h.tail (Or.inl ⟨⟨⟨f.1⟩, f.2⟩⟩)
      · have hm := (IsCharacterConjugation.iff_of_weakEquivalence f.1 f.2).1 hb
        exact (ih hm).imp fun _ h => h.tail (Or.inr ⟨⟨⟨f.1⟩, f.2⟩⟩)
  · rintro ⟨h, hz⟩
    exact ⟨ComposableArrows.mk₀ ⟨⟨X, zigzag_obj_of_zigzag
      (F := ({ obj := fun Z => ⟨Z.obj.obj⟩, map := fun f => ⟨f.hom.hom, f.property⟩ } :
        ModuliCategory (IsCharacterConjugation ε) ⥤
          WideSubcategory (borelWeakEquivalences.{0} ℤˣ)))
      hz⟩⟩, rfl⟩

/-- The spectrum `Hℂ` with conjugation is no vertex of the space of real structures on `I_{ℂˣ}`:
its `π_0 = ℂ` has no element of order two. -/
theorem unitsRealStructureSpace_vertex_ne_complex (E : FixedRealStructure J)
    (F : E.unitsRealStructureSpace.obj (op ⦋0⦌)) : (F.obj 0).obj.obj ≠ E.complex := by
  intro hF
  obtain ⟨ι, ε, hι, hE, -⟩ := E.exists_isCharacterConjugation
  obtain ⟨⟨hI, e, -⟩, -⟩ := (unitsRealStructureSpace_eq_component E hE E.complex).1 ⟨F, hF⟩
  obtain ⟨y, hy⟩ := hI.bijective_character.2 (-1)
  obtain ⟨z, rfl⟩ := (SequentialSpectrum.homotopyGroupMulEquivOfIso e 0).surjective y
  have h2 : z * z = 1 := (SequentialSpectrum.homotopyGroupMulEquivOfIso e 0).injective
    (hI.bijective_character.1 (by rw [map_mul, map_mul, hy, map_one, map_one]; simp))
  have h3 : z = 1 := hι.1 (by
    have h4 := congrArg (Multiplicative.toAdd ∘ ι) h2
    simp only [Function.comp_apply, map_mul, map_one, toAdd_mul, toAdd_one] at h4
    exact Multiplicative.toAdd.injective (by simpa using h4))
  subst h3
  rw [map_one, map_one] at hy
  exact one_ne_zero (add_self_eq_zero.1 (eq_neg_iff_add_eq_zero.1 (congrArg Units.val hy)))

/-- The inclusions of two choices of fixed real structures are isomorphic in the homotopy category;
in particular `Hℂ` with its real structure is determined by its homotopy. -/
theorem FixedRealStructure.exists_iso_incl {J' : SequentialSpectrum.{0}}
    (E : FixedRealStructure J) (E' : FixedRealStructure J') :
    ∃ (a : (toBorelHomotopyCategory ℤˣ).obj (GSpectrum.gammaTwist ((trivial ℤˣ).obj J)) ≅
        (toBorelHomotopyCategory ℤˣ).obj (GSpectrum.gammaTwist ((trivial ℤˣ).obj J')))
      (b : (toBorelHomotopyCategory ℤˣ).obj E.complex ≅
        (toBorelHomotopyCategory ℤˣ).obj E'.complex),
      (toBorelHomotopyCategory ℤˣ).map E.incl ≫ b.hom =
        a.hom ≫ (toBorelHomotopyCategory ℤˣ).map E'.incl :=
  E.isSequence.1.exists_iso E'.isSequence.1
    (E.isSequence.1.1.nonempty_iso E'.isSequence.1.1).some

/-- Two choices of fixed real structures give isomorphic spectra `ν'₀` with involution. -/
theorem FixedRealStructure.nonempty_iso_units {J' : SequentialSpectrum.{0}}
    (E : FixedRealStructure J) (E' : FixedRealStructure J') :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj E.units ≅
      (toBorelHomotopyCategory ℤˣ).obj E'.units) := by
  obtain ⟨u, -⟩ := E.isSequence.2
  obtain ⟨u', -⟩ := E'.isSequence.2
  obtain ⟨a, b, h⟩ := E.exists_iso_incl E'
  obtain ⟨c⟩ := nonempty_iso_fiber_of_iso E.incl E'.incl a b h
  exact (nonempty_iso_suspension c).map fun s => u.symm ≪≫ s ≪≫ u'

/-- Two spectra with involution are joined by a zigzag of equivariant weak equivalences exactly
when they are isomorphic in the homotopy category: a component of these nerves is an isomorphism
class of Borel spectra. -/
theorem isJoinedTo_iff_nonempty_iso (X₀ X : GSpectrum.{0} ℤˣ) :
    IsJoinedTo X₀ X ↔ Nonempty ((toBorelHomotopyCategory ℤˣ).obj X ≅
      (toBorelHomotopyCategory ℤˣ).obj X₀) := by
  constructor
  · intro h
    suffices H : ∀ a b : WideSubcategory (borelWeakEquivalences.{0} ℤˣ), Zigzag a b →
        Nonempty ((toBorelHomotopyCategory ℤˣ).obj a.obj ≅
          (toBorelHomotopyCategory ℤˣ).obj b.obj) from H _ _ h
    intro a b hab
    induction hab with
    | refl => exact ⟨Iso.refl _⟩
    | tail _ hz ih =>
      rcases hz with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact ih.map fun e => e ≪≫
          Localization.isoOfHom (toBorelHomotopyCategory ℤˣ) (borelWeakEquivalences ℤˣ) f.1 f.2
      · exact ih.map fun e => e ≪≫ (Localization.isoOfHom (toBorelHomotopyCategory ℤˣ)
          (borelWeakEquivalences ℤˣ) f.1 f.2).symm
  · rintro ⟨e⟩
    obtain ⟨ρ, hρ⟩ := Roof.exists_toHom_eq e.hom
    have hback : IsIso ((toBorelHomotopyCategory ℤˣ).map ρ.back) :=
      (borelWeakEquivalences ℤˣ).Q_inverts _ ρ.back_mem
    have hfwd : IsIso ((toBorelHomotopyCategory ℤˣ).map ρ.fwd) := by
      rw [← ρ.map_back_comp_toHom, hρ]
      infer_instance
    have hf : borelWeakEquivalences ℤˣ ρ.fwd := by
      have h' : IsIso ((GSpectrumTrivialSanity.hoForget ℤˣ).map
          ((toBorelHomotopyCategory ℤˣ).map ρ.fwd)) := inferInstance
      exact (SequentialSpectrum.weakEquivalences_iff_isIso _).2 h'
    let a : WideSubcategory (borelWeakEquivalences.{0} ℤˣ) := ⟨ρ.apex⟩
    let x : WideSubcategory (borelWeakEquivalences.{0} ℤˣ) := ⟨X⟩
    let x₀ : WideSubcategory (borelWeakEquivalences.{0} ℤˣ) := ⟨X₀⟩
    let b : a ⟶ x := ⟨ρ.back, ρ.back_mem⟩
    let f : a ⟶ x₀ := ⟨ρ.fwd, hf⟩
    exact (Zigzag.of_inv b).trans (Zigzag.of_hom f)

/-- The space of real structures on `I_{ℤ(1)}` has as vertices the spectra with involution that
are isomorphic to `γ` in the homotopy category. -/
theorem realStructureSpace_vertex_iff_iso (J : SequentialSpectrum.{0}) (X : GSpectrum.{0} ℤˣ) :
    (∃ F : (realStructureSpace J).obj (op ⦋0⦌), (F.obj 0).obj.obj = X) ↔
      Nonempty ((toBorelHomotopyCategory ℤˣ).obj X ≅
        (toBorelHomotopyCategory ℤˣ).obj (gammaTwist ((trivial ℤˣ).obj J))) := by
  refine ⟨?_, fun h => ⟨ComposableArrows.mk₀ ⟨⟨X, (isJoinedTo_iff_nonempty_iso _ X).2 h⟩⟩, rfl⟩⟩
  rintro ⟨F, rfl⟩
  exact (isJoinedTo_iff_nonempty_iso _ _).1 (F.obj 0).obj.property

/-- The link of the two components: the space of real structures on `I_{ℂˣ}` has as vertices the
spectra with involution isomorphic to the cofibre of the inclusion of `γ` in `Hℂ`, so it depends
on the fixed structures only through that inclusion. -/
theorem unitsRealStructureSpace_vertex_iff_iso (E : FixedRealStructure J)
    (X : GSpectrum.{0} ℤˣ) :
    (∃ F : E.unitsRealStructureSpace.obj (op ⦋0⦌), (F.obj 0).obj.obj = X) ↔
      Nonempty ((toBorelHomotopyCategory ℤˣ).obj X ≅
        (toBorelHomotopyCategory ℤˣ).obj (fiber E.incl).suspension) := by
  obtain ⟨u, -⟩ := E.isSequence.2
  constructor
  · rintro ⟨F, rfl⟩
    exact ((isJoinedTo_iff_nonempty_iso E.units _).1 (F.obj 0).obj.property).map
      fun e => e ≪≫ u.symm
  · intro h
    exact ⟨ComposableArrows.mk₀
      ⟨⟨X, (isJoinedTo_iff_nonempty_iso E.units X).2 (h.map fun e => e ≪≫ u)⟩⟩, rfl⟩

/-- Isomorphic spectra with involution lie in one component. -/
theorem isJoinedTo_eq_of_iso {X₀ X₁ : GSpectrum.{0} ℤˣ}
    (e : (toBorelHomotopyCategory ℤˣ).obj X₀ ≅ (toBorelHomotopyCategory ℤˣ).obj X₁) :
    IsJoinedTo X₀ = IsJoinedTo X₁ :=
  funext fun X => propext <| (isJoinedTo_iff_nonempty_iso X₀ X).trans <|
    Iff.trans ⟨fun h => h.map fun i => i ≪≫ e, fun h => h.map fun i => i ≪≫ e.symm⟩
      (isJoinedTo_iff_nonempty_iso X₁ X).symm

/-- The space of real structures on `I_{ℤ(1)}` does not depend on the model of this spectrum. -/
theorem realStructureSpace_eq {J' : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual 0)
    (hJ' : J'.IsAndersonDual 0) : realStructureSpace J = realStructureSpace J' := by
  obtain ⟨e⟩ := hJ.nonempty_iso hJ'
  obtain ⟨a⟩ := nonempty_iso_gammaTwist_trivial e
  exact congrArg (fun P => nerve (ModuliCategory P)) (isJoinedTo_eq_of_iso a)

/-- The space of real structures on `I_{ℂˣ}` does not depend on the choice of the fixed real
structures, nor on the model of `I_{ℤ(1)}`. -/
theorem unitsRealStructureSpace_eq {J' : SequentialSpectrum.{0}} (E : FixedRealStructure J)
    (E' : FixedRealStructure J') : E.unitsRealStructureSpace = E'.unitsRealStructureSpace := by
  obtain ⟨e⟩ := E.nonempty_iso_units E'
  exact congrArg (fun P => nerve (ModuliCategory P)) (isJoinedTo_eq_of_iso e)

end GSpectrum

end
