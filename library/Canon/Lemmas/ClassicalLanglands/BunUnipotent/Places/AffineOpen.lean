/-
Affine opens of a smooth projective curve are affine sets of places.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Places.AffineSet
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places

/-!
# Affine opens and places

For a non-empty affine open `U` of a smooth projective connected curve the places of the closed
points of `U` form an affine set, and the sections over `U` are the elements of the function field
regular at all of them.

## Main results

* `ClassicalLanglands.CurveBridge.range_germToFunctionField_eq_regularOn`,
  `ClassicalLanglands.CurveBridge.isAffineSet_placesOn`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite IsLocalRing AlgebraicSet CurveField

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsIntegral X] [IsSmoothProjectiveCurve f]

/-- The places of the closed points of an open subset. -/
def placesOn (U : X.Opens) :
    letI := functionFieldAlgebra f
    Set (Place k X.functionField) :=
  {x | ∃ y : closedPoints X, (y : X) ∈ U ∧ toPlace f y = x}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve f] in
/-- The germ of a section in the function field passes through every stalk. -/
theorem algebraMap_stalk_germ {U : X.Opens} [Nonempty U] {y : X} (hy : y ∈ U) (a : Γ(X, U)) :
    algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy a) =
      X.germToFunctionField U a :=
  ConcreteCategory.congr_hom
    (X.presheaf.germ_stalkSpecializes hy (genericPoint_specializes y)) a

variable {U : X.Opens} [Nonempty U]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve f] in
/-- The elements of the local ring at a point of an affine open are fractions of its sections. -/
theorem exists_fraction (hU : IsAffineOpen U) {y : X} (hy : y ∈ U) {z : X.functionField}
    (hz : z ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range) :
    ∃ a s : Γ(X, U), s ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal ∧
      z * X.germToFunctionField U s = X.germToFunctionField U a := by
  obtain ⟨w, rfl⟩ := hz
  let _ := X.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := hU.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl w
  refine ⟨a, s, s.2, ?_⟩
  rw [← algebraMap_stalk_germ hy, ← algebraMap_stalk_germ hy, ← map_mul]
  exact congrArg _ (IsLocalization.mk'_spec (X.presheaf.stalk y) a s)

include f in
/-- A point of an affine open whose prime is not zero is closed. -/
theorem isClosed_of_primeIdealOf_ne_bot (hU : IsAffineOpen U) (y : U)
    (h : (hU.primeIdealOf y).asIdeal ≠ ⊥) : IsClosed ({(y : X)} : Set X) := by
  refine (eq_genericPoint_or_isClosed f (y : X)).resolve_left fun he => h ?_
  have hg := hU.primeIdealOf_genericPoint
  rw [genericPoint_eq_bot_of_affine] at hg
  have he' : y = ⟨genericPoint X, ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
      (by simpa using ‹Nonempty U›)⟩ := Subtype.ext he
  rw [he']
  exact congrArg PrimeSpectrum.asIdeal hg

/-- The sections over an affine open are the elements regular at all its places. -/
theorem range_germToFunctionField_eq_regularOn (hU : IsAffineOpen U) (z : X.functionField) :
    letI := functionFieldAlgebra f
    z ∈ Set.range (X.germToFunctionField U) ↔ z ∈ regularOn (placesOn f U) := by
  let _ := functionFieldAlgebra f
  constructor
  · rintro ⟨a, rfl⟩ x ⟨y, hy, rfl⟩
    exact (mem_toPlace_ring_iff f y _).2 ⟨_, algebraMap_stalk_germ hy a⟩
  · intro hz
    have := functionField_isFractionRing_of_isAffineOpen X U hU
    let I : Ideal Γ(X, U) :=
      (Submodule.span Γ(X, U) {(1 : X.functionField)}).comap
        (LinearMap.toSpanSingleton Γ(X, U) X.functionField z)
    by_cases hI : I = ⊤
    · have h1 : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
      refine ⟨a, ?_⟩
      simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using ha
    · exfalso
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
      obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) z
      have hs0 : algebraMap Γ(X, U) X.functionField s ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero hs)
      have hsI : s ∈ I := Submodule.mem_span_singleton.2 ⟨a, by
        rw [LinearMap.toSpanSingleton_apply, Algebra.smul_def, Algebra.smul_def, mul_one,
          mul_div_cancel₀ _ hs0]⟩
      let p : PrimeSpectrum Γ(X, U) := ⟨m, hm.isPrime⟩
      have hpU : hU.fromSpec p ∈ U := by
        rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact ⟨p, rfl⟩
      have hp : hU.primeIdealOf ⟨hU.fromSpec p, hpU⟩ = p :=
        hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)
      have hne : (hU.primeIdealOf ⟨hU.fromSpec p, hpU⟩).asIdeal ≠ ⊥ := fun h => by
        rw [hp] at h
        have hsm : s ∈ m := hIm hsI
        rw [show m = ⊥ from h, Ideal.mem_bot] at hsm
        exact nonZeroDivisors.ne_zero hs hsm
      have hcl := isClosed_of_primeIdealOf_ne_bot f hU _ hne
      obtain ⟨a', s', hs', he⟩ := exists_fraction hU hpU
        ((mem_toPlace_ring_iff f ⟨_, hcl⟩ _).1 (hz _ ⟨⟨_, hcl⟩, hpU, rfl⟩))
      rw [hp] at hs'
      refine hs' (hIm (Submodule.mem_span_singleton.2 ⟨a', ?_⟩))
      rw [LinearMap.toSpanSingleton_apply, Algebra.smul_def, Algebra.smul_def, mul_one,
        mul_comm]
      exact he.symm

/-- The places of a non-empty affine open form an affine set. -/
theorem isAffineSet_placesOn (hU : IsAffineOpen U) :
    letI := functionFieldAlgebra f
    IsAffineSet (placesOn f U) := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  have hne : (U : Set X).Nonempty := by simpa [Set.nonempty_coe_sort] using ‹Nonempty U›
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · have hsub : (placesOn f U)ᶜ ⊆ toPlace f '' {y : closedPoints X | (y : X) ∉ U} := fun x hx => by
      obtain ⟨y, rfl⟩ := toPlace_surjective f x
      exact ⟨y, fun hy => hx ⟨y, hy, rfl⟩, rfl⟩
    refine Set.Finite.subset (Set.Finite.image _ ?_) hsub
    exact ((finite_compl_of_nonempty f U hne).preimage Subtype.val_injective.injOn).subset
      fun y hy => ⟨Set.mem_univ _, hy⟩
  · by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    have := functionField_isFractionRing_of_isAffineOpen X U hU
    obtain ⟨x, hx⟩ := exists_isClosed_singleton f
    have := isDiscreteValuationRing_stalk f hx
    refine CurveField.ring_ne_top (Place.ofStalk f x) (top_unique fun z _ => ?_)
    obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) z
    have hconst (b : Γ(X, U)) :
        ∃ c : k, X.germToFunctionField U b = algebraMap k X.functionField c :=
      exists_eq_algebraMap_of_forall_mem fun P =>
        (range_germToFunctionField_eq_regularOn f hU _).1 ⟨b, rfl⟩ P (hempty ▸ Set.mem_univ P)
    obtain ⟨c, hc⟩ := hconst a
    obtain ⟨d, hd⟩ := hconst s
    rw [RingHom.algebraMap_toAlgebra]
    show X.germToFunctionField U a / X.germToFunctionField U s ∈ _
    rw [hc, hd, ← map_div₀]
    exact (Place.ofStalk f x).algebraMap_mem _
  · by_contra hall
    push Not at hall
    obtain ⟨y₀, rfl⟩ := toPlace_surjective f x
    have hmem (b : Γ(X, U)) : X.germToFunctionField U b ∈ (toPlace f y₀).ring :=
      hall _ ((range_germToFunctionField_eq_regularOn f hU _).1 ⟨b, rfl⟩)
    let φ : Γ(X, U) →+* (toPlace f y₀).ring :=
      (X.germToFunctionField U).hom.codRestrict (toPlace f y₀).ring.toSubring hmem
    let p : PrimeSpectrum Γ(X, U) := ⟨(maximalIdeal (toPlace f y₀).ring).comap φ, inferInstance⟩
    have hpU : hU.fromSpec p ∈ U := by
      rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact ⟨p, rfl⟩
    have hp : hU.primeIdealOf ⟨hU.fromSpec p, hpU⟩ = p :=
      hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)
    have hle : ∀ z ∈ (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField).range,
        z ∈ (toPlace f y₀).ring := by
      intro z hz
      obtain ⟨a, s, hs, he⟩ := exists_fraction hU hpU hz
      rw [hp] at hs
      have hu : IsUnit (φ s) := by
        by_contra hn
        exact hs ((mem_maximalIdeal _).2 hn)
      have h1 : X.germToFunctionField U s * ((hu.unit⁻¹ : (toPlace f y₀).ringˣ) :
          (toPlace f y₀).ring) = 1 :=
        congrArg Subtype.val hu.mul_val_inv
      have : z = X.germToFunctionField U a * ((hu.unit⁻¹ : (toPlace f y₀).ringˣ) :
          (toPlace f y₀).ring) := by
        rw [← he, mul_assoc, h1, mul_one]
      rw [this]
      exact mul_mem (hmem a) (SetLike.coe_mem _)
    have hclosed : IsClosed ({hU.fromSpec p} : Set X) := by
      refine (eq_genericPoint_or_isClosed f _).resolve_left fun he => ?_
      refine CurveField.ring_ne_top (toPlace f y₀) (top_unique fun z _ => hle z ?_)
      have : Function.Surjective
          (X.presheaf.stalkSpecializes (genericPoint_specializes (hU.fromSpec p))) :=
        have : IsIso (X.presheaf.stalkSpecializes (genericPoint_specializes (hU.fromSpec p))) :=
          (X.presheaf.stalkCongr (.of_eq he)).isIso_hom
        (ConcreteCategory.bijective_of_isIso _).2
      exact this z
    refine hx ⟨⟨_, hclosed⟩, hpU, place_ext (le_antisymm hle fun z hz => ?_)⟩
    rcases (toPlace f ⟨_, hclosed⟩).ring.mem_or_inv_mem z with hz' | hz'
    · exact hz'
    by_contra hnot
    obtain ⟨a, s, hs, he⟩ := exists_fraction hU hpU ((mem_toPlace_ring_iff f ⟨_, hclosed⟩ _).1 hz')
    rw [hp] at hs
    have hz0 : z ≠ 0 := fun h => hnot (h ▸ zero_mem _)
    have hnu : a ∈ p.asIdeal := by
      by_contra ha
      refine hnot ((mem_toPlace_ring_iff f ⟨_, hclosed⟩ _).2 ?_)
      let _ := X.presheaf.algebra_section_stalk ⟨hU.fromSpec p, hpU⟩
      have := hU.isLocalization_stalk ⟨hU.fromSpec p, hpU⟩
      refine ⟨IsLocalization.mk' _ s (⟨a, by rw [hp]; exact ha⟩ :
        (hU.primeIdealOf ⟨hU.fromSpec p, hpU⟩).asIdeal.primeCompl), ?_⟩
      have ha0 : X.germToFunctionField U a ≠ 0 := by
        refine (map_ne_zero_iff _ (Scheme.germToFunctionField_injective X U)).2 fun h => ha ?_
        rw [h]; exact zero_mem _
      refine mul_right_cancel₀ ha0 ?_
      rw [← algebraMap_stalk_germ hpU a, ← map_mul]
      refine (congrArg _ (IsLocalization.mk'_spec _ _ _)).trans ?_
      refine (algebraMap_stalk_germ hpU s).trans ?_
      rw [algebraMap_stalk_germ hpU a, ← he, mul_inv_cancel_left₀ hz0]
    have hsu : IsUnit (φ s) := by
      by_contra hn
      exact hs ((mem_maximalIdeal _).2 hn)
    refine (mem_maximalIdeal _).1 hnu ?_
    refine isUnit_of_mul_isUnit_right (x := (⟨z, hz⟩ : (toPlace f y₀).ring)) ?_
    convert hsu using 1
    refine Subtype.ext ?_
    show z * X.germToFunctionField U a = X.germToFunctionField U s
    rw [← he, mul_inv_cancel_left₀ hz0]

/-- The sections over an affine open, as the algebra of elements regular on its places. -/
def sectionsEquivRegularOn (hU : IsAffineOpen U) :
    letI := functionFieldAlgebra f
    letI := (constants f U).toAlgebra
    Γ(X, U) ≃ₐ[k] regularOn (placesOn f U) :=
  letI := functionFieldAlgebra f
  letI := (constants f U).toAlgebra
  AlgEquiv.ofBijective
    (({ toRingHom := (X.germToFunctionField U).hom
        commutes' := germToFunctionField_constants f U } :
          Γ(X, U) →ₐ[k] X.functionField).codRestrict (regularOn (placesOn f U)) fun a =>
      (range_germToFunctionField_eq_regularOn f hU _).1 ⟨a, rfl⟩)
    ⟨fun _ _ h => Scheme.germToFunctionField_injective X U (congrArg Subtype.val h), fun z =>
      let ⟨a, ha⟩ := (range_germToFunctionField_eq_regularOn f hU _).2 z.2
      ⟨a, Subtype.ext ha⟩⟩

/-- The equivalence is the germ at the generic point. -/
theorem coe_sectionsEquivRegularOn (hU : IsAffineOpen U) (a : Γ(X, U)) :
    letI := functionFieldAlgebra f
    letI := (constants f U).toAlgebra
    (sectionsEquivRegularOn f hU a : X.functionField) = X.germToFunctionField U a :=
  rfl

end ClassicalLanglands.CurveBridge
