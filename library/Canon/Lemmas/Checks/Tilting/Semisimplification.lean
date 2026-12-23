/-
The universal property of the category of a quantum group, and tilting modules that do not split.
-/
import Canon.Lemmas.RootSystem.AlcoveFinite
import Canon.Lemmas.Tilting.General.Existence
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Lemmas.Tilting.Spine.Criterion

/-!
# From the tilting modules to the category of a quantum group

* `Checks.TiltingQuotient.existsUnique_functor_comp_eq`: for a Cartan datum of finite type, every
  functor on the tilting modules that identifies `f` and `g` whenever `f ≫ h` and `g ≫ h` have the
  same quantum trace for all `h` factors through the category of the quantum group, in exactly one
  way.
* `Checks.TiltingQuotient.exists_not_isSplitMono`: at a complex root of unity the tilting modules of
  a simple Lie algebra do not form a semisimple category: some nonzero homomorphism from the trivial
  module to a tilting module does not split.

The homomorphism is the coevaluation of an indecomposable tilting module `T` whose highest weight
lies outside the Weyl alcove.  The identity of `T` is negligible, so a left inverse of the
coevaluation would make the identity of the trivial module negligible.
-/

open CategoryTheory MonoidalCategory QuantumGroup Tilting

namespace Checks.TiltingQuotient

variable {I : Type*} [Fintype I] (C : CartanDatum I) (ζ : ℂˣ)

/-- **The universal property of the category of a quantum group.**  For a Cartan datum of finite
type let `F` be a functor on the tilting modules with `F f = F g` for all `f, g : X ⟶ Y` such that
`f ≫ h` and `g ≫ h` have the same quantum trace for every `h : Y ⟶ X`.  Then `F` is the composite of
the functor to the category of the quantum group and of exactly one functor on that category. -/
theorem existsUnique_functor_comp_eq (hC : C.IsFiniteType) {D : Type*} [Category D]
    (F : (quantumGroupCategory.tilting C ζ).FullSubcategory ⥤ D)
    (hF : ∀ (X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory) (f g : X ⟶ Y),
      (∀ h : Y ⟶ X, quantumGroupCategory.trace C ζ X (f ≫ h) =
        quantumGroupCategory.trace C ζ X (g ≫ h)) → F.map f = F.map g) :
    ∃! G : quantumGroupCategory C ζ ⥤ D, quantumGroupCategory.functor C ζ ⋙ G = F := by
  have H (X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory) (f g : X ⟶ Y)
      (h : (quantumGroupCategory.negligible C ζ).homRel f g) : F.map f = F.map g := by
    refine hF X Y f g fun h' => ?_
    have := (quantumGroupCategory.mem_negligible_iff_forall_trace_comp_eq_zero C ζ hC _).1 h h'
    rwa [Preadditive.sub_comp, map_sub, sub_eq_zero] at this
  exact ⟨CategoryTheory.Quotient.lift _ F H, CategoryTheory.Quotient.lift_spec _ F H,
    fun G hG => CategoryTheory.Quotient.lift_unique _ F H G hG⟩

/-- If a tensor ideal contains the identity of `X` but not that of the unit object, then the
coevaluation of `X` with a dual does not split. -/
theorem not_isSplitMono_coevaluation {k D : Type*} [Field k] [Category D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (J : TensorIdeal k D) (hJ : 𝟙 (𝟙_ D) ∉ J.hom _ _) {X Y : D} [ExactPairing X Y]
    (hX : 𝟙 X ∈ J.hom X X) : ¬ IsSplitMono (η_ X Y) := by
  rintro ⟨⟨r, hr⟩⟩
  have h := J.comp_mem_right (J.comp_mem_left (η_ X Y) (J.whiskerRight_mem hX Y)) r
  rw [id_whiskerRight, Category.comp_id, hr] at h
  exact hJ h

/-- The coevaluation of a nonzero object with a dual is not zero. -/
theorem coevaluation_ne_zero {D : Type*} [Category D] [Preadditive D] [MonoidalCategory D]
    [MonoidalPreadditive D] {X Y : D} [ExactPairing X Y] (hX : 𝟙 X ≠ 0) : η_ X Y ≠ 0 := by
  intro h
  have h1 := ExactPairing.evaluation_coevaluation X Y
  rw [h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at h1
  refine hX ?_
  calc 𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
    _ = 0 := by rw [← h1, Limits.zero_comp, Limits.comp_zero]

/-- At a complex root of unity `ζ` the category of the tilting modules of a simple Lie algebra is
not semisimple: some nonzero homomorphism from the trivial module to a tilting module has no left
inverse.  The order of `ζ ^ 2` is so large that the Weyl alcove contains the weight `0`. -/
theorem exists_not_isSplitMono (hC : C.IsSimple)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf (ζ ^ 2))) :
    ∃ X : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ ζ), isTilting C ζ X ∧
      ∃ f : 𝟙_ _ ⟶ X, f ≠ 0 ∧ ¬ IsSplitMono f := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  have := isMonoidal_isTilting_of_isFiniteType C ζ hC.1
  have : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ) :=
    ⟨fun _ h => isTilting_rightDual C ζ hC.1 h⟩
  have := isSpherical_isTilting C ζ
  have := isAdditiveSpherical_isTilting C ζ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (fun _ => n : I → ℤ) ∉ C.alcove (orderOf (ζ ^ 2)) := by
    by_contra! h
    obtain ⟨⟨⟨i⟩, -⟩, -⟩ := hC.2
    exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (fun _ => n : I → ℤ))
      (fun m n hmn => Nat.cast_injective (congrFun hmn i)) h (C.finite_alcove _)
  obtain ⟨T, hT⟩ := exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C ζ hC.1
    (x := fun _ => (n : ℤ)) fun _ => Int.natCast_nonneg n
  let T' : (isTilting C ζ).FullSubcategory := ⟨T, hT.1⟩
  have hid := ((dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove C hC ζ h0
    (fun _ => Int.natCast_nonneg n) T' hT).2 hn).1
  refine ⟨_, (T' ⊗ T'ᘁ).property, (η_ T' T'ᘁ).hom, fun h => ?_, fun ⟨⟨r, hr⟩⟩ => ?_⟩
  · refine coevaluation_ne_zero (X := T') (Y := T'ᘁ) (fun h' => ?_) (ObjectProperty.hom_ext _ h)
    have := hT.2.1.1
    obtain ⟨v, hv⟩ := exists_ne (0 : T.V)
    exact hv (congrArg (fun f : T' ⟶ T' => f.hom.1 v) h')
  · exact not_isSplitMono_coevaluation (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory)
      (fun h => IsAdditiveSpherical.id_tensorUnit_ne_zero ℂ (isTilting C ζ).FullSubcategory
        (IsAdditiveSpherical.eq_zero_of_mem_negligible_tensorUnit ℂ _ h)) hid
      ⟨⟨ObjectProperty.homMk r, ObjectProperty.hom_ext _ hr⟩⟩

end Checks.TiltingQuotient
