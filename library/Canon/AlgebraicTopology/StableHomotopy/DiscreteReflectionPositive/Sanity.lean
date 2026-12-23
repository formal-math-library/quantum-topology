import Canon.AlgebraicTopology.StableHomotopy.AndersonDual.Sanity
import Canon.AlgebraicTopology.StableHomotopy.DiscreteReflectionPositive
import Canon.AlgebraicTopology.StableHomotopy.DiscreteTheory.Sanity
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.TheorySpaces.Sanity
import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive.Sanity
import Canon.Lemmas.FurtherNotions.CircleSymmetry.ChernNumber
import Canon.Lemmas.FurtherNotions.RotationSymmetry.Span
import Canon.Lemmas.FurtherNotions.TheorySpaces.TheoryClass
import Canon.Lemmas.StableHomotopy.ConcentratedDetection
import Canon.Lemmas.StableHomotopy.DeformationClassDegree
import Canon.Lemmas.StableHomotopy.DiscreteTorsion
import Canon.Lemmas.StableHomotopy.SwapAveraging
import Canon.Models.FurtherNotions.CircleSymmetry

/-!
# Tests for deformation classes of discrete reflection positive theories

* The deformation classes are the same for every exponential sequence. Every theory lifts along an
  identity of the coefficients, but not every one lifts along zero.
* A theory is the deformation class of a discrete one exactly when it has no integer invariants,
  that is, when it is trivial on `π_{n+1}` of the bulk. The tautological theory on the target does
  not lift along the exponential sequence.
* The image of a stable class of finite order is the deformation class of a discrete theory.
* For `SO(m)` in dimension one, where the source needs `ρ₁` onto `O(1)` and the formula is kept,
  every theory is the deformation class of a discrete one. There is one for each character of the
  first stable stem: these are the two gradings of a line in Example 5.3.
* For `SO(m) × U(1)` in dimension one the first Chern number is an integer invariant, and not every
  theory is the deformation class of a discrete one.
-/

namespace FurtherNotions.DiscreteTheoriesSanity

open CategoryTheory FurtherNotions.TheorySpaces SymmetryType SymmetryType.Stabilization

noncomputable section

/-! ### Lifts of the coefficients -/

section Lifts

variable {A : SequentialSpectrum.{0}} (D : PositivitySpan GSpectrum.signLoopFunctor)

/-- Every theory lifts along the identity. -/
theorem liftableClasses_id :
    liftableClasses (𝟙 ((GSpectrum.trivial ℤˣ).obj A).gammaTwist) D = Set.univ :=
  Set.eq_univ_of_forall fun x => (mem_liftableClasses_iff _ D x).2
    ⟨PositivitySpan.toBulk (theoryClass D A x), (congrArg (_ ≫ ·)
      (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)⟩

/-- The tautological theory on the span of `A` lifts along `δ` exactly when `δ` has a section. -/
theorem tautological_mem_liftableClasses_iff (A : SequentialSpectrum.{0}) {Z : GSpectrum.{0} ℤˣ}
    (δ : Z ⟶ ((GSpectrum.trivial ℤˣ).obj A).gammaTwist) :
    (theoryClass (targetSpan A) A).symm (𝟙 _) ∈ liftableClasses δ (targetSpan A) ↔
      ∃ F, F ≫ (GSpectrum.toBorelHomotopyCategory ℤˣ).map δ = 𝟙 _ := by
  refine (mem_liftableClasses_iff _ _ _).trans (exists_congr fun F => ?_)
  rw [Equiv.apply_symm_apply]
  exact Eq.congr_right (CategoryTheory.Functor.map_id (Localization.Construction.lift _ _) _)

/-- Not every theory lifts along zero: the tautological theory with values in the sphere spectrum
does not. -/
theorem exists_notMem_liftableClasses_zero :
    ∃ (A : SequentialSpectrum.{0}) (D : PositivitySpan GSpectrum.signLoopFunctor)
      (Z : GSpectrum.{0} ℤˣ) (x : SSet.π₀ ((spanTheories A).obj (Opposite.op D)).left),
      x ∉ liftableClasses (0 : Z ⟶ ((GSpectrum.trivial ℤˣ).obj A).gammaTwist) D := by
  let A := SequentialSpectrum.sphereSpectrum.{0}
  refine ⟨A, targetSpan A, (GSpectrum.trivial ℤˣ).obj A,
    (theoryClass (targetSpan A) A).symm (𝟙 _), fun h => ?_⟩
  obtain ⟨F, hF⟩ := (tautological_mem_liftableClasses_iff A _).1 h
  obtain ⟨z, hz⟩ := exists_ne (1 : A.homotopyGroup 0)
  let Φ := GSpectrum.hoForget (G := ℤˣ) ⋙ SequentialSpectrum.hoHomotopyGroup 0
  have h0 : 𝟙 _ = (GSpectrum.toBorelHomotopyCategory ℤˣ).map
      (0 : ((GSpectrum.trivial ℤˣ).obj A).gammaTwist ⟶ _) :=
    hF.symm.trans ((congrArg (F ≫ ·) (Functor.map_zero _ _ _)).trans
      (Limits.comp_zero.trans (Functor.map_zero _ _ _).symm))
  refine hz ((GSpectrum.bijective_homotopyGroupMap_loopUnit_gammaTwist A 0).1
    (Eq.trans ?_ (map_one _).symm))
  exact (ConcreteCategory.congr_hom ((Φ.map_id _).symm.trans (congrArg Φ.map h0)) _).trans
    (SequentialSpectrum.homotopyGroupMap_zero_apply 0 _)

end Lifts

/-! ### Integer invariants -/

section Invariants

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (E : GSpectrum.RealExponentialSequence andersonDual (m + 1 + 1))

/-- The class of the theory with reflection structure of a class of reflection positive theories. -/
abbrev bulkClass (x : SSet.π₀ (reflectionPositiveTheories T)) :
    GSpectrum.BorelHomotopyClasses (T.reflectionLift.span 0).bulk
      ((GSpectrum.trivial ℤˣ).obj (theoryTarget m andersonDual)).gammaTwist :=
  PositivitySpan.toBulk (theoryClass (T.reflectionLift.span 0) (theoryTarget m andersonDual) x)

/-- The effect of a theory on `π_{n+1}` of the bulk, whose values are integers. -/
abbrev invariant (x : SSet.π₀ (reflectionPositiveTheories T))
    (z : (T.reflectionLift.span 0).bulk.toSequentialSpectrum.homotopyGroup ((m + 1 + 1 : ℕ) : ℤ)) :
    ((GSpectrum.trivial ℤˣ).obj
      (theoryTarget m andersonDual)).gammaTwist.toSequentialSpectrum.homotopyGroup
        ((m + 1 + 1 : ℕ) : ℤ) :=
  ((SequentialSpectrum.hoHomotopyGroupCommGrp ((m + 1 + 1 : ℕ) : ℤ)).map
    (GSpectrum.hoForget.map (bulkClass x))).hom z

/-- A theory lifts along the map of an exponential sequence exactly when it becomes trivial with
coefficients in `Σ^{n+1} Hℂ`. -/
theorem mem_liftableClasses_iff_comp_eq_zero (x : SSet.π₀ (reflectionPositiveTheories T)) :
    x ∈ liftableClasses (GSpectrum.fiberProjection E.inclusion) (T.reflectionLift.span 0) ↔
      bulkClass x ≫ (GSpectrum.toBorelHomotopyCategory ℤˣ).map E.inclusion = 0 :=
  (mem_liftableClasses_iff _ _ x).trans
    (GSpectrum.exists_comp_fiberProjection_eq_iff E.inclusion (bulkClass x))

/-- **Discrete theories have no integer invariants**: a class of theories is the deformation class
of a discrete one exactly when it is trivial on `π_{n+1}` of the bulk. -/
theorem mem_liftableClasses_iff_invariant (x : SSet.π₀ (reflectionPositiveTheories T)) :
    x ∈ liftableClasses (GSpectrum.fiberProjection E.inclusion) (T.reflectionLift.span 0) ↔
      ∀ z, invariant x z = 1 := by
  have hE := E.isRealExponentialInclusion
  have key (z) : ((SequentialSpectrum.hoHomotopyGroupCommGrp ((m + 1 + 1 : ℕ) : ℤ)).map
      (GSpectrum.hoForget.map (bulkClass x ≫
        (GSpectrum.toBorelHomotopyCategory ℤˣ).map E.inclusion))).hom z =
      SequentialSpectrum.Hom.homotopyGroupMap E.inclusion.hom _ (invariant x z) :=
    GSpectrum.hoForget_map_comp_apply _ _ _ z
  refine (mem_liftableClasses_iff_comp_eq_zero E x).trans ⟨fun h z => hE.injective ?_, fun h => ?_⟩
  · refine (key z).symm.trans (Eq.trans ?_ (map_one _).symm)
    rw [h, Functor.map_zero]
    exact SequentialSpectrum.hoHomotopyGroupCommGrp_map_zero (GSpectrum.hoForget.obj
      ((GSpectrum.toBorelHomotopyCategory ℤˣ).obj (T.reflectionLift.span 0).bulk)) _ _ z
  · obtain ⟨ι, hι, -⟩ := hE.2.2
    refine GSpectrum.eq_zero_of_hoForget_map_eq_zero (hE.bijective_pow 2 two_pos)
      (SequentialSpectrum.eq_zero_of_homotopyGroupMap_eq_one hE.1 _ hE.2.1 ι hι _ fun z => ?_)
    exact (key z).trans ((congrArg _ (h z)).trans (map_one _))

/-- The tautological theory on the span of `Σ^{n+1} Iℤ(1)` does not lift along the map of an
exponential sequence. -/
theorem tautological_notMem_liftableClasses :
    (theoryClass (targetSpan (theoryTarget m andersonDual)) _).symm (𝟙 _) ∉
      liftableClasses (GSpectrum.fiberProjection E.inclusion)
        (targetSpan (theoryTarget m andersonDual)) := by
  rw [tautological_mem_liftableClasses_iff]
  rintro ⟨F, hF⟩
  obtain ⟨e, he⟩ := E.exists_iso_fiber
  refine E.id_notMem_range ⟨F ≫ e.inv, (congrArg ((F ≫ e.inv) ≫ ·) he).trans ?_⟩
  exact ((Category.assoc _ _ _).trans (congrArg (F ≫ ·) (Iso.inv_hom_id_assoc _ _))).trans hF

/-- A class of theories is the deformation class of a discrete one exactly when it has no integer
invariants. -/
theorem mem_deformationClasses_iff (x : SSet.π₀ (reflectionPositiveTheories T)) :
    x ∈ ReflectionLift.DeformationClasses T ↔ ∀ z, invariant x z = 1 :=
  mem_liftableClasses_iff_invariant _ x

variable (T) in
/-- The deformation classes are the theories that lift along the map of any exponential sequence. In
general the theories that lift depend on the map: along an identity every theory lifts, and along
zero not every one does. -/
theorem deformationClasses_eq :
    (∀ E : GSpectrum.RealExponentialSequence andersonDual (m + 1 + 1),
      ReflectionLift.DeformationClasses T =
        liftableClasses (GSpectrum.fiberProjection E.inclusion) (T.reflectionLift.span 0)) ∧
    (∀ {A : SequentialSpectrum.{0}} (D : PositivitySpan GSpectrum.signLoopFunctor),
      liftableClasses (𝟙 ((GSpectrum.trivial ℤˣ).obj A).gammaTwist) D = Set.univ) ∧
    ∃ (A : SequentialSpectrum.{0}) (D : PositivitySpan GSpectrum.signLoopFunctor)
      (Z : GSpectrum.{0} ℤˣ) (x : SSet.π₀ ((spanTheories A).obj (Opposite.op D)).left),
      x ∉ liftableClasses (0 : Z ⟶ ((GSpectrum.trivial ℤˣ).obj A).gammaTwist) D :=
  ⟨fun E => Set.ext fun x => (mem_deformationClasses_iff x).trans
    (mem_liftableClasses_iff_invariant E x).symm, liftableClasses_id,
    exists_notMem_liftableClasses_zero⟩

variable (T) in
/-- The deformation classes are the theories that lift along the map of the exponential sequence. On
other spans not every theory lifts: the tautological theory on the span of `Σ^{n+1} Iℤ(1)` does
not. -/
theorem exists_span_notMem :
    ReflectionLift.DeformationClasses T = liftableClasses
      (GSpectrum.fiberProjection (exponentialSequence (m + 1 + 1)).inclusion)
        (T.reflectionLift.span 0) ∧
    ∃ (D : PositivitySpan GSpectrum.signLoopFunctor)
      (x : SSet.π₀ ((spanTheories (theoryTarget m andersonDual)).obj (Opposite.op D)).left),
      x ∉ liftableClasses
        (GSpectrum.fiberProjection (exponentialSequence (m + 1 + 1)).inclusion) D :=
  ⟨rfl, _, _, tautological_notMem_liftableClasses _⟩

/-- The image of a stable class of finite order is the deformation class of a discrete theory. -/
theorem existsUnique_mem_of_isOfFinAddOrder
    (u : SequentialSpectrum.HomotopyClasses T.madsenTillmann (theoryTarget m andersonDual))
    (hu : IsOfFinAddOrder u) :
    ∃! x, ReflectionLift.IsComparisonClass u x ∧ x ∈ ReflectionLift.DeformationClasses T := by
  let L := T.reflectionLift
  have h := isComparisonClass_iff_of (c := L.comparisonMap) (fun _ _ => Iff.rfl) u
  refine ⟨_, ⟨(h _).2 rfl, (mem_liftableClasses_iff_mem_spanDeformationClasses L _ _).2 ?_⟩,
    fun y hy => ((h y).1 hy.1).symm⟩
  rw [Equiv.apply_symm_apply]
  exact L.mem_spanDeformationClasses_of_isOfFinAddOrder L.borelWeakEquivalences_stableSpan_incl
    T.weakEquivalences_madsenTillmannShift rfl hu _

end Invariants

/-! ### The theory with reflection structure -/

section Bulk

variable {A : SequentialSpectrum.{0}} {D : PositivitySpan GSpectrum.signLoopFunctor}

/-- The bulk part and the positive part of a class of maps to the span of a target agree on the
boundary. -/
theorem proj_comp_toPositive (v : PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
    SequentialSpectrum.weakEquivalences D (targetSpan A)) :
    (GSpectrum.toBorelHomotopyCategory ℤˣ).map D.proj ≫
        GSpectrum.hoSignLoop.map (PositivitySpan.toPositive v) =
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map D.incl ≫ PositivitySpan.toBulk v ≫
        (GSpectrum.toBorelHomotopyCategory ℤˣ).map (gammaTwistToSignLoop A) := by
  obtain ⟨b, h₁, h₂⟩ := ReflectionPositiveSanity.toBulk_toPositive_compatible v
  refine h₂.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  exact ((congrArg (b ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.comp_id b)).symm.trans h₁.symm

/-- A theory is determined by its theory with reflection structure if both legs of the span are
equivalences. -/
theorem injective_bulkPart (hi : GSpectrum.borelWeakEquivalences ℤˣ D.incl)
    (hp : GSpectrum.borelWeakEquivalences ℤˣ D.proj) :
    Function.Injective (SSet.mapπ₀ (bulkPart A D)) := by
  intro x y h
  have := (GSpectrum.borelWeakEquivalences ℤˣ).Q_inverts _ hp
  have hb := ReflectionComparison.hoDelta.map_injective ((equivariantClassesEquiv _ _).injective
    ((mapπ₀_bulkPart D x).symm.trans (h.trans (mapπ₀_bulkPart D y))))
  have e := (cancel_epi _).1 ((proj_comp_toPositive (theoryClass D A x)).trans
    ((congrArg (fun w => _ ≫ w ≫ _) hb).trans (proj_comp_toPositive (theoryClass D A y)).symm))
  have key (f : SequentialSpectrum.HomotopyClasses D.positive A.suspension) :
      GSpectrum.hoForget.map (GSpectrum.hoSignLoop.map f) = SequentialSpectrum.hoLoop.map f :=
    (Functor.congr_hom (Localization.Construction.uniq (GSpectrum.hoSignLoop ⋙ GSpectrum.hoForget)
      SequentialSpectrum.hoLoop rfl) f).trans ((Category.id_comp _).trans (Category.comp_id _))
  exact (theoryClass D A).injective ((bijective_toPositive_targetSpan hi A).1
    (SequentialSpectrum.hoLoop.map_injective ((key _).symm.trans
      ((congrArg GSpectrum.hoForget.map e).trans (key _)))))

end Bulk

/-! ### The groups `SO(m)` in dimension one -/

/-- For `SO(m)` in dimension one every theory lifts along the map of an exponential sequence, as the
bulk is the sphere spectrum, and `Σ² Hℂ` has no homotopy in degree zero. -/
theorem liftableClasses_special
    (E : GSpectrum.RealExponentialSequence andersonDual (0 + 1 + 1)) :
    liftableClasses (GSpectrum.fiberProjection E.inclusion)
      ((Stabilization.special (0 + 1)).reflectionLift.span 0) = Set.univ := by
  let L := (Stabilization.special (0 + 1)).reflectionLift
  obtain ⟨i⟩ := TheorySpacesSanity.nonempty_iso_positive_special L
  let W := SequentialSpectrum.weakEquivalences.{0}
  have e₁ : W.Q.obj (L.span 0).boundary.toSequentialSpectrum ≅
      W.Q.obj (L.span 0).bulk.toSequentialSpectrum :=
    Localization.Construction.wIso (L.span 0).incl.hom
      (ReflectionPositiveSanity.borelWeakEquivalences_span_incl_special L)
  have e₂ : W.Q.obj (L.span 0).boundary.toSequentialSpectrum ≅
      W.Q.obj (deltaSpan.obj (L.span 0)).positive :=
    Localization.Construction.wIso (L.span 0).proj.hom (L.borelWeakEquivalences_span_proj 0)
  have hE := E.isRealExponentialInclusion
  have := hE.2.1 0 (by norm_num)
  have hs (C : SequentialSpectrum.{0}) [Subsingleton (C.homotopyGroup 0)] :
      Subsingleton (W.Q.obj (L.span 0).bulk.toSequentialSpectrum ⟶ W.Q.obj C) :=
    (((e₁.symm ≪≫ e₂ ≪≫ i).homCongr (Iso.refl _)).trans
      (SequentialSpectrum.sphereHomotopyClassesEquiv C)).subsingleton
  refine Set.eq_univ_of_forall fun x =>
    (mem_liftableClasses_iff_comp_eq_zero E x).2 ?_
  exact GSpectrum.eq_zero_of_hoForget_map_eq_zero (hE.bijective_pow 2 two_pos)
    ((hs E.realComplex.toSequentialSpectrum).elim _ _)

/-- For `SO(m)` in dimension one there are theories with different theories with reflection
structure, and each of them is the deformation class of a discrete theory. -/
theorem deformationClasses_special :
    ReflectionLift.DeformationClasses (Stabilization.special (0 + 1)) = Set.univ ∧
      ∃ x y : SSet.π₀ (reflectionPositiveTheories (Stabilization.special (0 + 1))),
        SSet.mapπ₀ (bulkPart _ ((Stabilization.special (0 + 1)).reflectionLift.span 0)) x ≠
          SSet.mapπ₀ (bulkPart _ ((Stabilization.special (0 + 1)).reflectionLift.span 0)) y := by
  obtain ⟨x, y, hxy⟩ := TheorySpacesSanity.nontrivial_special
  let L := (Stabilization.special (0 + 1)).reflectionLift
  exact ⟨liftableClasses_special _, x, y, (injective_bulkPart
    (ReflectionPositiveSanity.borelWeakEquivalences_span_incl_special L)
      (L.borelWeakEquivalences_span_proj 0)).ne hxy⟩

/-- The two gradings of a line in Example 5.3: for `SO(m)` in dimension one there is one deformation
class of discrete theories for each character of the first stable stem. -/
theorem nonempty_equiv_deformationClasses_special :
    Nonempty (ReflectionLift.DeformationClasses (Stabilization.special (0 + 1)) ≃
      (SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup 1 →* ℂˣ)) := by
  obtain ⟨⟨e⟩, -⟩ := TheorySpacesSanity.nonempty_equiv_character_special
  exact ⟨((Equiv.setCongr deformationClasses_special.1).trans (Equiv.Set.univ _)).trans e⟩

/-! ### The groups `SO(m) × U(1)` in dimension one -/

/-- For rotations in dimension one an integer character of the second stable homotopy group of the
lower spectrum gives a theory that is not the deformation class of a discrete one. -/
theorem exists_notMem_of_character {H : Type} [Group H] [TopologicalSpace H]
    {S : SymmetryType (0 + 1) H} (T : S.Stabilization)
    (hS : ∀ h, (S.ρ h : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ).det = 1)
    {c : (T.lowerSpectrum 0).homotopyGroup 2 →* Multiplicative ℤ} (hc : c ≠ 1) :
    ∃ x, x ∉ ReflectionLift.DeformationClasses T := by
  revert c
  rw [show (2 : ℤ) = ((0 + 1 + 1 : ℕ) : ℤ) by norm_num]
  intro c hc
  let L := T.reflectionLift
  let Y := theoryTarget 0 andersonDual
  have hK : Y.IsAndersonDual ((0 + 1 + 1 : ℕ) : ℤ) := (zero_add ((0 + 1 + 1 : ℕ) : ℤ)) ▸
    (exponentialSequence (0 + 1 + 1)).isRealExponentialInclusion.1.iterate_suspension (0 + 1 + 1)
  obtain ⟨κ, -, -, honto⟩ := hK.exists_homotopyClasses_eq
  obtain ⟨g, hg⟩ := honto _ ((AddMonoidHom.toMultiplicative
    (zmultiplesHom ℂ (2 * Real.pi * Complex.I))).comp c) fun b =>
      Complex.exp_eq_one_iff.2 ⟨(c b).toAdd, zsmul_eq_mul _ _⟩
  let e := Localization.Construction.wIso (ReflectionPositiveSanity.lowerShift T 0)
    (StiefelThom.weakEquivalences_suspensionToShift _)
  obtain ⟨v, hv⟩ := (bijective_toPositive_targetSpan
    (RotationSymmetry.borelWeakEquivalences_span_incl L hS) Y).2
      (e.inv ≫ SequentialSpectrum.hoSuspension.map g)
  refine ⟨(theoryClass _ _).symm v, fun h => hc (MonoidHom.ext fun z => ?_)⟩
  have h₁ := (mem_deformationClasses_iff _).1 h
  unfold invariant bulkClass at h₁
  rw [Equiv.apply_symm_apply] at h₁
  have h₂ := GSpectrum.homotopyGroupMap_eq_one_of_square (L.span 0).incl (L.span 0).proj _
    (L.borelWeakEquivalences_span_proj 0 _).2 (PositivitySpan.toBulk v) (gammaTwistToSignLoop Y) _
      (proj_comp_toPositive v) h₁
  have h₃ := GSpectrum.homotopyGroupMap_eq_one_of_suspension _ (PositivitySpan.toPositive v) g
    ((congrArg (e.hom ≫ ·) hv).trans (e.hom_inv_id_assoc _)) _ h₂ z
  have h₄ : (c z).toAdd • (2 * Real.pi * Complex.I) = 0 :=
    (DFunLike.congr_fun hg z).symm.trans ((congrArg κ h₃).trans (map_one κ))
  exact (smul_eq_zero.1 h₄).resolve_right Complex.two_pi_I_ne_zero

/-- Not every theory is the deformation class of a discrete one: for `SO(m) × U(1)` in dimension one
the first Chern number is an integer invariant, which is trivial for some theories and not for
others. -/
theorem exists_mem_notMem_circle :
    ∃ (S : SymmetryType (0 + 1) (Matrix.specialOrthogonalGroup (Fin (0 + 1)) ℝ × Circle))
      (T : S.Stabilization),
      (∃ x, x ∈ ReflectionLift.DeformationClasses T) ∧
        ∃ x, x ∉ ReflectionLift.DeformationClasses T := by
  obtain ⟨S, hS⟩ := CircleSymmetry.exists_symmetryType
  let T := CircleSymmetry.stabilization hS
  obtain ⟨c, hc⟩ := CircleSymmetry.exists_character rfl (T.lowerRep 0)
    (exponentialSequence (0 + 1 + 1)).isRealExponentialInclusion.1
    (CircleSymmetry.lowerToCircle hS) (CircleSymmetry.continuous_lowerToCircle hS)
    (CircleSymmetry.circleToLower hS) (CircleSymmetry.continuous_circleToLower hS) fun _ => rfl
  obtain ⟨x, hx, -⟩ := existsUnique_mem_of_isOfFinAddOrder (T := T) 0 IsOfFinAddOrder.zero
  refine ⟨S, T, ⟨x, hx.2⟩, exists_notMem_of_character T (fun h => ?_) hc⟩
  rw [hS]
  exact h.1.2.2

end

end FurtherNotions.DiscreteTheoriesSanity
