import Canon.AlgebraicGeometry.Morphisms.FlatEtale
import Canon.AlgebraicGeometry.Variety.Nonsingular
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing

/-- Degenerate case: a map to the zero ring is finite.
Catalogue: nt-def-finite-ring-homomorphism. -/
theorem RingHom.finite_of_subsingleton {A B : Type*} [CommRing A] [CommRing B] [Subsingleton B]
    (f : A →+* B) : f.Finite :=
  RingHom.Finite.of_surjective f fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

/-- Non-instance: `ℤ → ℤ[X]` is not finite (`ℤ[X]` is not a finitely generated `ℤ`-module).
Catalogue: nt-def-finite-ring-homomorphism. -/
theorem RingHom.not_finite_algebraMap_int_polynomial :
    ¬ (algebraMap ℤ (Polynomial ℤ)).Finite := by
  rw [RingHom.finite_algebraMap]
  exact Polynomial.not_finite

/-- A localization map `A → S⁻¹A` is a flat ring homomorphism.
Catalogue: nt-def-flat-ring-homomorphism. -/
theorem RingHom.flat_algebraMap_localization (A : Type*) [CommRing A] (M : Submonoid A) :
    (algebraMap A (Localization M)).Flat :=
  RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (Localization M) M)

/-- Non-instance: `ℤ → 𝔽₂` is not flat: `2` is a nonzerodivisor of `ℤ` acting by zero on `𝔽₂`.
Catalogue: nt-def-flat-ring-homomorphism. -/
theorem RingHom.not_flat_algebraMap_int_zmod_two : ¬ (algebraMap ℤ (ZMod 2)).Flat := by
  rw [RingHom.flat_algebraMap_iff]
  intro h2
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (R := ℤ) (M := ZMod 2)
    (mem_nonZeroDivisors_of_ne_zero (two_ne_zero : (2 : ℤ) ≠ 0))
  have h3 : (1 : ZMod 2) = 0 := hreg (by simp [zsmul_eq_mul]; decide)
  exact absurd h3 (by decide)

/-- A surjective local homomorphism of local rings is unramified. -/
private theorem isUnramifiedLocalHom_of_surjective' (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    (h : Function.Surjective (algebraMap R S)) : Algebra.IsUnramifiedLocalHom R S := by
  have : Algebra.FiniteType R S := Algebra.FiniteType.of_surjective (Algebra.ofId R S) h
  have : Algebra.FormallyUnramified R S :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId R S) h
  exact ⟨Algebra.FormallyUnramified.map_maximalIdeal, inferInstance, inferInstance⟩

namespace AlgebraicGeometry

/-- The closed immersion `Spec 𝔽₂ → Spec ℤ`. -/
private noncomputable abbrev specZModTwoToInt :
    Spec (CommRingCat.of (ZMod 2)) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))

/-- `Spec 𝔽₂ → Spec ℤ` is not flat: `2` is a nonzerodivisor of `ℤ` acting by zero on `𝔽₂`. -/
private theorem not_flat_specZModTwoToInt : ¬ Flat specZModTwoToInt := by
  intro h
  rw [HasRingHomProperty.Spec_iff (P := @Flat)] at h
  exact RingHom.not_flat_algebraMap_int_zmod_two (by rwa [algebraMap_int_eq])

private instance : IsClosedImmersion specZModTwoToInt :=
  IsClosedImmersion.spec_of_surjective _ (ZMod.intCast_surjective (n := 2))

set_option backward.isDefEq.respectTransparency.types false in
/-- Over a field, a Zariski-locally trivial bundle `f : E → B` of `k`-schemes
with fibre `F` (over each `Uᵢ`, `f⁻¹Uᵢ ≅ Uᵢ ×_k F` over `Uᵢ`) is flat at every point.
Catalogue: nt-def-flat-morphism. -/
theorem Scheme.Hom.flatAt_of_isLocallyTrivial {k : Type u} [Field k] {E B F : Scheme.{u}}
    (f : E ⟶ B) (b : B ⟶ Spec (.of k)) (p : F ⟶ Spec (.of k)) {ι : Type*} (U : ι → B.Opens)
    (hU : iSup U = ⊤) (e : ∀ i, (f ⁻¹ᵁ U i).toScheme ≅ pullback ((U i).ι ≫ b) p)
    (he : ∀ i, (e i).hom ≫ pullback.fst _ _ = f ∣_ U i) (x : E) : f.FlatAt x := by
  have : Flat f := IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Flat) U hU fun i ↦ by
    rw [← he i]; infer_instance
  exact (Flat.iff_flat_stalkMap f).mp this x

/-- Agreement with Mathlib: a morphism is flat iff it is flat at every point.
Catalogue: nt-def-flat-morphism. -/
theorem Scheme.Hom.flat_iff_forall_flatAt {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Flat f ↔ ∀ x, f.FlatAt x :=
  Flat.iff_flat_stalkMap f

/-- Non-instance: `Spec 𝔽₂ → Spec ℤ` is not flat at its point.
Catalogue: nt-def-flat-morphism. -/
theorem exists_not_flatAt_specZModTwoToInt : ∃ x, ¬ specZModTwoToInt.FlatAt x := by
  by_contra h
  refine not_flat_specZModTwoToInt ((Flat.iff_flat_stalkMap _).mpr fun x ↦ ?_)
  by_contra hx
  exact h ⟨x, hx⟩

/-- Degenerate case: an open immersion (e.g. the identity) is smooth; its fibres are points or
empty.
Catalogue: nt-def-smooth-morphism. -/
theorem smooth_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    Smooth f :=
  inferInstance

/-- Non-instance: `Spec 𝔽₂ → Spec ℤ` is not smooth, since it is not flat (Milne's condition (a)).
Catalogue: nt-def-smooth-morphism. -/
theorem not_smooth_specZModTwoToInt : ¬ Smooth specZModTwoToInt :=
  fun _ ↦ not_flat_specZModTwoToInt inferInstance

/-- Finite type, quasi-compact morphisms with surjective stalk maps are unramified of finite type.
Catalogue: nt-def-unramified-morphism. -/
theorem unramifiedOfFiniteType_of_surjectiveOnStalks {X Y : Scheme.{u}} (f : X ⟶ Y)
    [SurjectiveOnStalks f] [LocallyOfFiniteType f] [QuasiCompact f] :
    UnramifiedOfFiniteType f where
  toUnramified := ⟨fun x ↦ by
    refine ⟨⟨⊤, trivial, inferInstance⟩, ?_⟩
    let := (f.stalkMap x).hom.toAlgebra
    have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
    exact isUnramifiedLocalHom_of_surjective' _ _ (f.stalkMap_surjective x)⟩

/-- A quasi-compact open immersion is unramified of finite type.
Catalogue: nt-def-unramified-morphism. -/
theorem unramifiedOfFiniteType_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] [QuasiCompact f] : UnramifiedOfFiniteType f :=
  unramifiedOfFiniteType_of_surjectiveOnStalks f

/-- A closed immersion is unramified of finite type; e.g. `Spec 𝔽₂ → Spec ℤ`, which is not flat.
Catalogue: nt-def-unramified-morphism. -/
theorem unramifiedOfFiniteType_specZModTwoToInt : UnramifiedOfFiniteType specZModTwoToInt :=
  unramifiedOfFiniteType_of_surjectiveOnStalks _

/-- A (quasi-compact) open immersion is étale. Under Milne's noetherian
standing assumption every open immersion is quasi-compact.
Catalogue: nt-def-tale-morphism-3. -/
theorem etaleOfFiniteType_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    [QuasiCompact f] : EtaleOfFiniteType f :=
  { toFlat := inferInstance
    toUnramifiedOfFiniteType := unramifiedOfFiniteType_of_isOpenImmersion f }

/-- Non-instance: the closed immersion `Spec 𝔽₂ → Spec ℤ` is unramified but not étale.
Catalogue: nt-def-tale-morphism-3. -/
theorem not_etaleOfFiniteType_specZModTwoToInt : ¬ EtaleOfFiniteType specZModTwoToInt :=
  fun h ↦ not_flat_specZModTwoToInt h.toFlat

/-- Inhabitant: the open immersion `Spec ℤ[1/2] ⟶ Spec ℤ` of the basic open `D(2)`, a
quasi-compact open immersion of affine schemes, is étale in Milne's sense.
Catalogue: nt-def-tale-morphism-3. -/
example : EtaleOfFiniteType (Spec.map (CommRingCat.ofHom
    (algebraMap (CommRingCat.of ℤ) (Localization.Away (2 : CommRingCat.of ℤ))))) :=
  etaleOfFiniteType_of_isOpenImmersion _

/-- A morphism `g` to `𝔸^0` is `g` followed by the inverse of `𝔸^0_S ≅ S`, so it is étale when
`g` is. -/
private theorem etale_homOfVector_fin_zero {Z Y : Scheme.{u}} (g : Z ⟶ Y) [Etale g]
    (v : ULift.{u} (Fin 0) → Γ(Z, ⊤)) : Etale (AffineSpace.homOfVector g v) := by
  have : AffineSpace.homOfVector g v = g ≫ inv (𝔸(ULift.{u} (Fin 0); Y) ↘ Y) := by
    rw [IsIso.eq_comp_inv, AffineSpace.homOfVector_over]
  rw [this]
  infer_instance

/-- Degenerate case `r = 0`: for an étale morphism (smooth of relative dimension `0`) the empty
tuple is a system of local coordinates at every point. It fails if `U → 𝔸^r_S` is required to be
an open immersion (a chart), since étale maps need not be injective.
Catalogue: nt-def-local-coordinates. -/
theorem Scheme.Hom.isLocalCoordinateSystemAt_elim0 {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    (x : X) : f.IsLocalCoordinateSystemAt x (r := 0) Fin.elim0 :=
  ⟨⟨⊤, trivial, inferInstance⟩, ⊤, trivial, Fin.elim0, fun i ↦ i.elim0,
    etale_homOfVector_fin_zero _ _⟩

/-- Existence of local coordinates (Poonen, Prop. 3.5.48, last clause) for `r = 0`: the empty
tuple is a system of local coordinates at `x` exactly when `f` is smooth of relative dimension `0`
(étale) on a neighbourhood of `x`.
Catalogue: nt-def-local-coordinates. -/
theorem Scheme.Hom.isLocalCoordinateSystemAt_elim0_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    f.IsLocalCoordinateSystemAt x (r := 0) Fin.elim0 ↔ f.SmoothOfRelativeDimensionAt 0 x := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  obtain ⟨U, hx, hU⟩ := h
  have : Etale (U.ι ≫ f) := (Etale.iff_smoothOfRelativeDimension_zero (f := U.ι ≫ f)).mpr hU
  exact ⟨U, hx, Fin.elim0, fun i ↦ i.elim0, etale_homOfVector_fin_zero _ _⟩

/-- A variety over a finite field, regarded over `ℤ`, is of finite type over `ℤ`.
Catalogue: nt-con-regarding-a-variety-over-fq-as-a-scheme-of-finite-type-over. -/
theorem Scheme.Hom.finiteType_overSpecInt {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsPrevariety f] :
    LocallyOfFiniteType f.overSpecInt.hom ∧ QuasiCompact f.overSpecInt.hom := by
  have hφ : ((Int.castRingHom k).comp (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom).Finite := by
    refine RingHom.Finite.comp ?_
      (RingHom.Finite.of_surjective _ (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).surjective)
    rw [← algebraMap_int_eq, RingHom.finite_algebraMap]
    infer_instance
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      ((Int.castRingHom k).comp (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom))) :=
    HasRingHomProperty.Spec_iff.mpr hφ.finiteType
  dsimp only [Scheme.Hom.overSpecInt, Over.mk_hom]
  exact ⟨inferInstance, inferInstance⟩

/-- Degenerate case: the empty variety gives the empty scheme over `ℤ`.
Catalogue: nt-con-regarding-a-variety-over-fq-as-a-scheme-of-finite-type-over. -/
theorem Scheme.Hom.isEmpty_overSpecInt_left {k : Type u} [Field k]
    (f : (∅ : Scheme.{u}) ⟶ Spec (.of k)) : IsEmpty f.overSpecInt.left :=
  inferInstanceAs (IsEmpty (∅ : Scheme.{u}))

end AlgebraicGeometry
