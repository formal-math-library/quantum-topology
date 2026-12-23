import Canon.AlgebraicGeometry.Perverse.Lisse
import Canon.Lemmas.RefinedNotions.StratifiedComplexes.ExtensionByZero

/-!
# Tests for complexes of étale sheaves with constructible cohomology

The complexes for a stratification and sheaves on its strata are determined by their cohomology
sheaves. Examples are complexes on the spectrum of a separably closed field and on the affine line.
-/

noncomputable section

namespace StratifiedComplexesSanity

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open RefinedNotions.StratifiedComplexes
open scoped ZeroObject

/-- For the element `0` of the ring every sheaf is an adic sheaf, with the same sheaf in all
levels. -/
theorem exists_zeroAdic {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Type u}
    [CommRing R] (F : Sheaf J (ModuleCat.{u} R)) :
    ∃ A : AdicSheaf J R 0, ∀ n, Nonempty (A.level n ≅ F) := by
  have h (n : ℕ) : (ObjectProperty.homMk ((0 : R) ^ (n + 1) • 𝟙 F.obj) : F ⟶ F) = 0 := by
    rw [zero_pow n.succ_ne_zero, zero_smul]
    rfl
  exact ⟨⟨fun _ ↦ F, fun _ ↦ 𝟙 F, fun n ↦ by rw [h, zero_comp],
    fun n ↦ CokernelCofork.IsColimit.ofId _ (h n)⟩, fun _ ↦ ⟨Iso.refl F⟩⟩

/-- In a finite decomposition an infinite scheme has an infinite part. -/
theorem exists_infinite_stratum {X : Scheme.{u}} [Infinite X] (T : EtaleStratification X) :
    ∃ t, Infinite (T.stratum t) := by
  by_contra! h
  have := T.finite
  have : (Set.univ : Set X).Finite := T.iUnion_eq ▸ Set.finite_iUnion fun t ↦ Set.finite_range _
  exact Set.infinite_univ this

section General

variable {R : Type u} [CommRing R] {X S : Scheme.{u}} {s : X ⟶ S}
  {T : EtaleConstructibilityPair R s}

/-- A scheme with only one stratum is connected. -/
theorem connectedSpace_of_unique [Unique T.ι] : ConnectedSpace X := by
  have := T.connected default
  refine Function.Surjective.connectedSpace (f := T.incl default) (fun x ↦ ?_)
    (T.incl default).continuous
  obtain ⟨t, y, hy⟩ := Set.mem_iUnion.1 (T.iUnion_eq.ge (Set.mem_univ x))
  obtain rfl := Unique.eq_default t
  exact ⟨y, hy⟩

/-- The sheaves that are named on the strata are not zero. -/
theorem not_isZero_sheaf (t : T.ι) (l : T.L t) : ¬ IsZero (T.sheaf t l) := fun h ↦
  (Simple.mono_isIso_iff_nonzero (self := T.simple t l) (𝟙 _)).1 inferInstance
    (ObjectProperty.hom_ext _ (h.eq_of_src _ _))

variable [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))]

/-- The cohomology sheaves of a constructible complex vanish outside a finite range. -/
theorem exists_isZero_homology
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))}
    (hK : stratifiedConstructibleComplexes T K) : ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj K) := by
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, -⟩ := hK
  exact ⟨a, b, fun i hi ↦ hi.elim (fun h ↦ DerivedCategory.isZero_of_isGE _ a i h (hX := ha))
    fun h ↦ DerivedCategory.isZero_of_isLE _ b i h (hX := hb)⟩

/-- A sheaf in a single degree is a constructible complex exactly when it is a constructible
sheaf. -/
theorem singleFunctor_iff (n : ℤ) (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    stratifiedConstructibleComplexes T ((DerivedCategory.singleFunctor _ n).obj F) ↔
      T.IsConstructible F :=
  stratifiedConstructibleComplexes_singleFunctor_iff n F

/-- Over a noetherian ring the constructible complexes form a triangulated subcategory. -/
theorem isTriangulated [IsNoetherianRing R] : (stratifiedConstructibleComplexes T).IsTriangulated :=
  inferInstance

end General

/-- The complex with the same object in every degree and zero differential. -/
def allDegrees {C : Type*} [Category* C] [Abelian C] (A : C) : CochainComplex C ℤ where
  X _ := A
  d _ _ := 0

/-- The cohomology of the complex with the same object in every degree. -/
def homologyAllDegrees {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C] (A : C)
    (i : ℤ) :
    (DerivedCategory.homologyFunctor C i).obj (DerivedCategory.Q.obj (allDegrees A)) ≅ A :=
  (DerivedCategory.homologyFunctorFactors C i).app _ ≪≫
    (ShortComplex.HomologyData.ofZeros ((allDegrees A).sc i) rfl rfl).left.homologyIso

section Point

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω] {k : Type u} [Field k]
  [HasDerivedCategory.{w} (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} k))]

/-- On the spectrum of a separably closed field the constructible complexes are the bounded ones
whose cohomology sheaves are constant sheaves of finite-dimensional spaces. -/
theorem point_iff
    {K : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} k))} :
    stratifiedConstructibleComplexes (pointDatum Ω k) K ↔ DerivedCategory.TStructure.t.bounded K ∧
      ∀ i, ∃ M : ModuleCat.{u} k, Module.Finite k M ∧
        Nonempty ((DerivedCategory.homologyFunctor _ i).obj K ≅ (const Ω k).obj M) :=
  and_congr_right fun _ ↦ forall_congr' fun _ ↦ isConstructible_pointDatum_iff Ω

/-- The constant sheaf of an infinite-dimensional space is no constructible complex. -/
theorem point_singleFunctor_iff (n : ℤ) (M : ModuleCat.{u} k) :
    stratifiedConstructibleComplexes (pointDatum Ω k)
      ((DerivedCategory.singleFunctor _ n).obj ((const Ω k).obj M)) ↔ Module.Finite k M :=
  (singleFunctor_iff n _).trans (isConstructible_pointDatum_const_iff Ω)

/-- A complex with the constant sheaf of the field as every cohomology sheaf is not bounded, so it
is no constructible complex. -/
theorem not_point_allDegrees : ¬ stratifiedConstructibleComplexes (pointDatum Ω k)
    (DerivedCategory.Q.obj (allDegrees ((const Ω k).obj (.of k k)))) := fun h ↦ by
  obtain ⟨a, b, ha⟩ := exists_isZero_homology h
  have h₁ := (ha (a - 1) (.inl (by lia))).of_iso
    (homologyAllDegrees ((const Ω k).obj (.of k k)) _).symm
  have := ModuleCat.subsingleton_of_isZero ((IsZero.iff_id_eq_zero (ModuleCat.of k k)).2
    ((const Ω k).map_injective (h₁.eq_of_src _ _)))
  exact one_ne_zero (α := k) (Subsingleton.elim _ _)

end Point

/-- On the affine line with the origin and its complement as strata, the constant sheaf of a
finite-dimensional space is a constructible complex in every degree. -/
theorem line_constantSheaf (κ : Type u) [Field κ] {k : Type u} [Field k]
    [HasDerivedCategory.{w} (Sheaf (line κ).smallEtaleTopology (ModuleCat.{u} k))] (n : ℤ)
    (M : ModuleCat.{u} k) [Module.Finite k M] :
    stratifiedConstructibleComplexes (lineDatum κ k)
      ((DerivedCategory.singleFunctor _ n).obj ((constantSheaf _ _).obj M)) :=
  (singleFunctor_iff n _).2 (isConstructible_lineDatum_constantSheaf κ M)

/-- On the affine line with the origin and its complement as strata, the sections of the constant
sheaf that vanish at a point are a constructible complex exactly if the point is the origin. -/
theorem line_vanishing_iff {κ : Type u} [Field κ] (k : Type u) [Field k]
    [HasDerivedCategory.{w} (Sheaf (line κ).smallEtaleTopology (ModuleCat.{u} k))] (n : ℤ) (a : κ) :
    stratifiedConstructibleComplexes (lineDatum κ k)
      ((DerivedCategory.singleFunctor _ n).obj (vanishing k (point κ a))) ↔ a = 0 :=
  (singleFunctor_iff n _).trans (isConstructible_lineDatum_vanishing_iff k a)

/-- More complexes are constructible for a finer stratification, provided that the sheaves on its
strata include the constituents of the sheaves on the coarser strata. -/
theorem stratifiedConstructibleComplexes_le {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X S : Scheme.{u}} {s : X ⟶ S}
    [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))]
    {T' T : EtaleConstructibilityDatum R s} (h : Refines T' T) :
    stratifiedConstructibleComplexes T.toEtaleConstructibilityPair ≤
      stratifiedConstructibleComplexes T'.toEtaleConstructibilityPair :=
  h.stratifiedConstructibleComplexes_le

section NoSheaves

variable {R : Type u} [CommRing R] {X S : Scheme.{u}} {s : X ⟶ S} [Smooth s] [ConnectedSpace X]
  [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))]

/-- If no sheaf is named on the only stratum, the constructible complexes are zero, although other
complexes may have locally constant cohomology sheaves. -/
theorem noSheaves_iff {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))} :
    stratifiedConstructibleComplexes (oneStratum (R := R) s (ι := Empty) Empty.elim
      (fun l ↦ l.elim) fun l ↦ l.elim) K ↔ IsZero K := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h₀ {A : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}
        (hA : ObjectProperty.IsIteratedExtension (fun G ↦ ∃ l : Empty, Nonempty (G ≅ l.elim)) A) :
        IsZero A := by
      cases hA with
      | zero hA => exact hA
      | extension S hS h₁ h₃ => exact h₃.choose.elim
    have : IsIso (0 : K ⟶ 0) := (DerivedCategory.isIso_iff _ _).2 fun i ↦
      isIso_of_source_target_iso_zero _ (h₀ (isConstructible_oneStratum_iff.1 (h.2 i)).2).isoZero
        ((DerivedCategory.homologyFunctor _ i).map_isZero (isZero_zero _)).isoZero
    exact (isZero_zero _).of_iso (asIso (0 : K ⟶ 0))
  · have h₀ := (DerivedCategory.singleFunctor
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) 0).map_isZero (isZero_zero _)
    exact ObjectProperty.prop_of_iso _ (h₀.iso h)
      ((singleFunctor_iff 0 _).2 (isConstructible_of_isZero _ (isZero_zero _)))

end NoSheaves

/-- The constant sheaf of a field is locally constant, but it is no constructible complex if its
constituents are not among the named sheaves. -/
theorem exists_not_constantSheaf {X S : Scheme.{u}} (s : X ⟶ S) [Smooth s] [ConnectedSpace X]
    (k : Type u) [Field k]
    [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} k))] :
    ∃ T : EtaleConstructibilityDatum k s,
      ¬ stratifiedConstructibleComplexes T.toEtaleConstructibilityPair
      ((DerivedCategory.singleFunctor _ 0).obj ((constantSheaf _ _).obj (.of k k))) :=
  ⟨⟨oneStratum (R := k) s (ι := Empty) Empty.elim (fun l ↦ l.elim) fun l ↦ l.elim,
    fun _ l ↦ Empty.elim l⟩, fun h ↦ not_isZero_constField (k := k) (X := X)
    (((DerivedCategory.homologyFunctor _ 0).map_isZero (noSheaves_iff.1 h)).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm)⟩

end StratifiedComplexesSanity

end
