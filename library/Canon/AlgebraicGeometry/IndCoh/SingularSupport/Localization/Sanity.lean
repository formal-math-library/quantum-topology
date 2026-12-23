import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Localization
import Canon.AlgebraicGeometry.Perverse.SingularSupport
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe w v u v' u'

open CategoryTheory Limits Opposite Pretriangulated

namespace CategoryTheory

namespace ObjectProperty

section General

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Characterisation (`⊥(T')` is the kernel of the left adjoint): for a left adjoint `L` of the
inclusion of `P`, `L` kills every object of the left orthogonal `⊥P`.
Catalogue: rt-def-admissible-subcategory-semiorthogonal-decomposition. -/
theorem isZero_ι_obj_of_leftOrthogonal (P : ObjectProperty C) {L : C ⥤ P.FullSubcategory}
    (adj : L ⊣ P.ι) {X : C} (hX : P.leftOrthogonal X) : IsZero (P.ι.obj (L.obj X)) := by
  have hη : adj.unit.app X = 0 := hX _ (L.obj X).property
  have hinj : ∀ g₁ g₂ : P.ι.obj (L.obj X) ⟶ P.ι.obj (L.obj X),
      adj.unit.app X ≫ g₁ = adj.unit.app X ≫ g₂ → g₁ = g₂ := by
    intro g₁ g₂ hg
    have e := (adj.homEquiv X _).injective (a₁ := P.fullyFaithfulι.preimage g₁)
      (a₂ := P.fullyFaithfulι.preimage g₂) (by
        rw [adj.homEquiv_unit, adj.homEquiv_unit, Functor.FullyFaithful.map_preimage,
          Functor.FullyFaithful.map_preimage]
        exact hg)
    simpa using congrArg P.ι.map e
  exact (IsZero.iff_id_eq_zero _).2 (hinj _ _ (by rw [hη, zero_comp, zero_comp]))

/-- Helper (dual): a right adjoint `R` of the inclusion of `P` kills the right orthogonal `P⊥`. -/
theorem isZero_ι_obj_of_rightOrthogonal (P : ObjectProperty C) {R : C ⥤ P.FullSubcategory}
    (adj : P.ι ⊣ R) {X : C} (hX : P.rightOrthogonal X) : IsZero (P.ι.obj (R.obj X)) := by
  have hε : adj.counit.app X = 0 := hX _ (R.obj X).property
  have hinj : ∀ g₁ g₂ : P.ι.obj (R.obj X) ⟶ P.ι.obj (R.obj X),
      g₁ ≫ adj.counit.app X = g₂ ≫ adj.counit.app X → g₁ = g₂ := by
    intro g₁ g₂ hg
    have e := (adj.homEquiv _ X).symm.injective (a₁ := P.fullyFaithfulι.preimage g₁)
      (a₂ := P.fullyFaithfulι.preimage g₂) (by
        rw [adj.homEquiv_counit, adj.homEquiv_counit, Functor.FullyFaithful.map_preimage,
          Functor.FullyFaithful.map_preimage]
        exact hg)
    simpa using congrArg P.ι.map e
  exact (IsZero.iff_id_eq_zero _).2 (hinj _ _ (by rw [hε, comp_zero, comp_zero]))

/-- Characterisation (AG §3.1.4: `⊥(T')` is automatically closed under direct sums): a left
orthogonal is closed under colimits of any shape.
Catalogue: rt-def-admissible-subcategory-semiorthogonal-decomposition. -/
theorem leftOrthogonal_isClosedUnderColimitsOfShape (P : ObjectProperty C) (J : Type u')
    [Category.{v'} J] : P.leftOrthogonal.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨h⟩ Y f hY
    exact h.isColimit.hom_ext fun j => by
      rw [comp_zero]
      exact h.prop_diag_obj j _ hY

end General

section Thick

open ZeroObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The zero objects form a thick subcategory. -/
instance isThick_isZero_ssLocalization : IsThick (fun X : C => IsZero X) where
  exists_zero := ⟨0, isZero_zero C, isZero_zero C⟩
  isStableUnderShiftBy n := ⟨fun X hX => (shiftFunctor C n).map_isZero hX⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ (Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃)
  of_iso e hX := hX.of_iso e.symm
  of_retract {X Y} r hY := (IsZero.iff_id_eq_zero X).2 (by
    rw [← r.retract, hY.eq_of_src r.r 0, comp_zero])

/-- Characterisation: `⟨F⟩` is stable under the shift: `F[n] ∈ ⟨F⟩`.
Catalogue: rt-not-thick-subcategory-generated-object. -/
theorem triangEnvelope_singleton_shift (F : C) (n : ℤ) :
    (ObjectProperty.singleton F).triangEnvelope (F⟦n⟧) :=
  (ObjectProperty.singleton F).triangEnvelope.le_shift n F
    ((ObjectProperty.singleton F).le_triangEnvelope F (ofObj_apply _ ()))

/-- Characterisation: `⟨F⟩` is closed under direct summands: `X ∈ ⟨X ⊕ Y⟩`.
Catalogue: rt-not-thick-subcategory-generated-object. -/
theorem triangEnvelope_singleton_biprod_left (X Y : C) [HasBinaryBiproduct X Y] :
    (ObjectProperty.singleton (X ⊞ Y)).triangEnvelope X :=
  prop_of_retract _ ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
    ((ObjectProperty.singleton (X ⊞ Y)).le_triangEnvelope _ (ofObj_apply _ ()))

/-- Degenerate case: `⟨0⟩` is the subcategory of zero objects.
Catalogue: rt-not-thick-subcategory-generated-object. -/
theorem triangEnvelope_singleton_zero_iff (X : C) :
    (ObjectProperty.singleton (0 : C)).triangEnvelope X ↔ IsZero X := by
  refine ⟨fun h => ?_, fun hX => ?_⟩
  · have hle : ObjectProperty.singleton (0 : C) ≤ fun X : C => IsZero X := by
      rintro _ ⟨⟩
      exact isZero_zero C
    exact ((ObjectProperty.singleton (0 : C)).triangEnvelope_le_iff.2 hle) X h
  · exact prop_of_retract _ ⟨0, 0, hX.eq_of_src _ _⟩
      ((ObjectProperty.singleton (0 : C)).le_triangEnvelope _ (ofObj_apply _ ()))

/-- Agreement: in a triangulated `C`, the envelope of a nonempty `P` is thick in the sense of
Canon's `IsThick`.
Catalogue: rt-not-thick-subcategory-generated-object. -/
instance isThick_triangEnvelope [IsTriangulated C] (P : ObjectProperty C) [P.Nonempty] :
    P.triangEnvelope.IsThick where

/-- Agreement: in a triangulated `C`, `P.triangEnvelope` is the intersection of the thick
subcategories containing `P` (Bezrukavnikov–Mirković's `⟨F⟩` for `P = {F}`).
Catalogue: rt-not-thick-subcategory-generated-object. -/
theorem prop_triangEnvelope_iff_forall_isThick [IsTriangulated C] (P : ObjectProperty C)
    [P.Nonempty] (X : C) :
    P.triangEnvelope X ↔ ∀ Q : ObjectProperty C, Q.IsThick → P ≤ Q → Q X :=
  ⟨fun h _ _ hPQ => (P.triangEnvelope_le_iff.2 hPQ) X h,
    fun h => h _ (isThick_triangEnvelope P) P.le_triangEnvelope⟩

/-- Characterisation: a left admissible `P` is reflective: every `X` has a map `η : X ⟶ Y` to
an object of `P` through which every map from `X` to an object of `P` factors uniquely.
Catalogue: rt-def-admissible-subcategory-semiorthogonal-decomposition. -/
theorem IsLeftAdmissible.exists_reflection {P : ObjectProperty C} (h : P.IsLeftAdmissible)
    (X : C) : ∃ (Y : C) (_ : P Y) (η : X ⟶ Y),
      ∀ ⦃Z : C⦄, P Z → ∀ f : X ⟶ Z, ∃! g : Y ⟶ Z, η ≫ g = f := by
  have := h.isRightAdjoint
  let adj := Adjunction.ofIsRightAdjoint P.ι
  refine ⟨_, (P.ι.leftAdjoint.obj X).property, adj.unit.app X, fun Z hZ f => ?_⟩
  refine ⟨P.ι.map ((adj.homEquiv X ⟨Z, hZ⟩).symm f), ?_, fun g hg => ?_⟩
  · dsimp only
    rw [← adj.homEquiv_unit, Equiv.apply_symm_apply]
  rw [← P.fullyFaithfulι.map_preimage (X := P.ι.leftAdjoint.obj X) (Y := ⟨Z, hZ⟩) g]
  congr 1
  rw [Equiv.eq_symm_apply, adj.homEquiv_unit, Functor.FullyFaithful.map_preimage]
  exact hg

/-- Characterisation: in a short exact sequence `⊥P ⇄ T ⇄ P`, `P` contains the direct sum of any
family of its objects.
Catalogue: rt-def-admissible-subcategory-semiorthogonal-decomposition. -/
theorem IsLeftAdmissibleShortExact.prop_sigma {P : ObjectProperty C}
    (h : P.IsLeftAdmissibleShortExact) {J : Type v} (X : J → C) [HasCoproduct X]
    (hX : ∀ j, P (X j)) : P (∐ X) := by
  have := h.isClosedUnderCoproducts J
  exact P.prop_colimit _ fun j => hX j.as

/-- Characterisation: in a short exact sequence `⊥P ⇄ T ⇄ P`, the reflection onto `P` fixes
direct sums of objects of `P`: for any left adjoint `L ⊣ ι` the unit `∐ X → L(∐ X)` is an
isomorphism when every `X j` lies in `P`.
Catalogue: rt-def-admissible-subcategory-semiorthogonal-decomposition. -/
theorem IsLeftAdmissibleShortExact.isIso_unit_sigma {P : ObjectProperty C}
    (h : P.IsLeftAdmissibleShortExact) {L : C ⥤ P.FullSubcategory} (adj : L ⊣ P.ι)
    {J : Type v} (X : J → C) [HasCoproduct X] (hX : ∀ j, P (X j)) :
    IsIso (adj.unit.app (∐ X)) :=
  have := h.isClosedUnderCoproducts J
  adj.isIso_unit_app_of_iso (X := ⟨∐ X, P.prop_colimit _ fun j => hX j.as⟩) (Iso.refl _)

/-- The whole category is a thick subcategory. -/
instance isThick_top_ssLocalization : (⊤ : ObjectProperty C).IsThick where
  exists_zero := ⟨0, isZero_zero C, trivial⟩
  isStableUnderShiftBy _ := ⟨fun _ _ => trivial⟩
  ext₂' _ _ _ _ := ObjectProperty.le_isoClosure _ _ trivial
  of_iso _ _ := trivial
  of_retract _ _ := trivial

/-- Degenerate case `T' = T`: the whole category is left admissible and gives a short exact
sequence, the inclusion being an equivalence.
Catalogue: rt-def-admissible-subcategory-semiorthogonal-decomposition. -/
theorem top_isLeftAdmissibleShortExact : (⊤ : ObjectProperty C).IsLeftAdmissibleShortExact where
  isThick := isThick_top_ssLocalization
  isRightAdjoint := ⟨_, ⟨(ObjectProperty.topEquivalence C).symm.toAdjunction⟩⟩
  isClosedUnderCoproducts _ := ⟨fun _ _ => trivial⟩

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Degenerate case `T' = T`: the left orthogonal `⊥T` consists of the zero objects.
Catalogue: rt-def-admissible-subcategory-semiorthogonal-decomposition. -/
theorem leftOrthogonal_top_iff (X : C) : (⊤ : ObjectProperty C).leftOrthogonal X ↔ IsZero X :=
  ⟨fun h => (IsZero.iff_id_eq_zero X).2 (h (𝟙 X) trivial), fun hX _ _ _ => hX.eq_of_src _ _⟩

end Thick

end ObjectProperty

namespace EvenCentralAction

section General

variable {A : Type w} [CommRing A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜]

/-- `∅ = V(1) ⊆ Spec A` is conical Zariski-closed. -/
def emptyConicalClosed : {Y : Set (PrimeSpectrum A) // PrimeSpectrum.IsConicalClosed 𝒜 Y} :=
  ⟨∅, {1}, fun a ha => ⟨0, by rw [Set.mem_singleton_iff.1 ha]; exact SetLike.GradedOne.one_mem⟩,
    PrimeSpectrum.zeroLocus_singleton_one.symm⟩

variable {𝒜} {E : Type u} [Category.{v} E] [Preadditive E] [HasShift E ℤ]
  (φ : EvenCentralAction 𝒜 E)

/-- Degenerate case: the unit `1 ∈ A` (degree `0`, `Y_1 = ∅`) acts invertibly on every object,
so `T_{Spec(A) - Y_1}` is all of `T`.
Catalogue: rt-def-subcategory-supported-away-ya. -/
theorem supportedAway_one (t : E) :
    φ.supportedAway (⟨1, SetLike.GradedOne.one_mem⟩ : 𝒜 0) t := by
  change IsIso _
  rw [φ.act_one]
  infer_instance

/-- Degenerate case: `a = 0` (`Y_0 = Spec A`) acts invertibly only on zero objects.
Catalogue: rt-def-subcategory-supported-away-ya. -/
theorem isZero_of_supportedAway_zero {i : ℕ} {t : E}
    (h : φ.supportedAway (0 : 𝒜 i) t) : IsZero t := by
  have h' : IsIso ((φ.act i 0).app t) := h
  rw [map_zero, NatTrans.app_zero] at h'
  have h0 := IsIso.hom_inv_id (0 : (𝟭 E).obj t ⟶ (shiftFunctor E (2 * (i : ℤ))).obj t)
  rw [zero_comp] at h0
  exact (IsZero.iff_id_eq_zero t).2 h0.symm

/-- Characterisation: an object on which `a` acts by zero is supported on `Y_a`.
Catalogue: rt-con-subcategory-t-ya-functor-co-loc. -/
theorem supportedOnZeroLocus_of_act_eq_zero {i : ℕ} (a : 𝒜 i) {t : E}
    (h : (φ.act i a).app t = 0) : φ.supportedOnZeroLocus a t := by
  intro s f hs
  have hs' : IsIso ((φ.act i a).app s) := hs
  have nat := (φ.act i a).naturality f
  simp only [Functor.id_map, h, zero_comp] at nat
  rw [← cancel_mono ((φ.act i a).app s), zero_comp]
  exact nat

/-- Characterisation (AG §3.3.1): `T_Y` is the intersection of the `T_{Y_a}` over the
homogeneous `a` vanishing on `Y`.
Catalogue: rt-def-subcategory-t-y-associated-conical-closed-subset. -/
theorem supportedOn_iff (Y : {Y : Set (PrimeSpectrum A) // PrimeSpectrum.IsConicalClosed 𝒜 Y})
    (t : E) : φ.supportedOn Y t ↔ ∀ (i : ℕ) (a : 𝒜 i), Y.1 ⊆ PrimeSpectrum.zeroLocus {(a : A)} →
      φ.supportedOnZeroLocus a t :=
  ⟨fun h i a hY _ f hs => h i a hY _ hs f, fun h i a hY _ hs f => h i a hY f hs⟩

/-- Degenerate case: `T_∅` consists of the zero objects.
Catalogue: rt-def-subcategory-t-y-associated-conical-closed-subset. -/
theorem supportedOn_empty_iff (t : E) : φ.supportedOn (emptyConicalClosed 𝒜) t ↔ IsZero t := by
  refine ⟨fun h => ?_, fun h i a _ _ _ f => h.eq_of_src _ _⟩
  exact (IsZero.iff_id_eq_zero t).2
    (h 0 ⟨1, SetLike.GradedOne.one_mem⟩ (Set.empty_subset _) t (φ.supportedAway_one t) (𝟙 t))

/-- Characterisation: `a` acts invertibly on `Loc_a(t)`.
Catalogue: rt-con-localization-functor-loc. -/
theorem supportedAway_loc_obj {i : ℕ} (a : 𝒜 i) [(φ.supportedAway a).ι.IsRightAdjoint]
    (t : E) : φ.supportedAway a ((φ.loc a).obj t) :=
  ((φ.supportedAway a).ι.leftAdjoint.obj t).property

/-- Characterisation: `Loc_a` kills the objects on which `a` acts by zero.
Catalogue: rt-con-localization-functor-loc. -/
theorem isZero_loc_obj_of_act_eq_zero {i : ℕ} (a : 𝒜 i) [(φ.supportedAway a).ι.IsRightAdjoint]
    {t : E} (h : (φ.act i a).app t = 0) : IsZero ((φ.loc a).obj t) :=
  ObjectProperty.isZero_ι_obj_of_leftOrthogonal _ (Adjunction.ofIsRightAdjoint _)
    (φ.supportedOnZeroLocus_of_act_eq_zero a h)

/-- Characterisation: the unit `t → Loc_a(t)` is an isomorphism for `t ∈ T_{Spec(A) - Y_a}`,
so `Loc_a(t) ≅ t` there.
Catalogue: rt-con-localization-functor-loc. -/
theorem isIso_locUnit_app {i : ℕ} (a : 𝒜 i) [(φ.supportedAway a).ι.IsRightAdjoint] {t : E}
    (ht : φ.supportedAway a t) : IsIso ((φ.locUnit a).app t) :=
  (Adjunction.ofIsRightAdjoint (φ.supportedAway a).ι).isIso_unit_app_of_iso
    (X := ⟨t, ht⟩) (Iso.refl _)

/-- For `a = 1`, the inclusion of `T_{Spec(A) - Y_1} = T` is an equivalence. -/
instance isEquivalence_supportedAway_one_ι :
    (φ.supportedAway (⟨1, SetLike.GradedOne.one_mem⟩ : 𝒜 0)).ι.IsEquivalence where
  essSurj := ⟨fun t => ⟨⟨t, φ.supportedAway_one t⟩, ⟨Iso.refl _⟩⟩⟩

/-- Degenerate case `a = 1` (`Y_1 = ∅`): the inclusion has a left adjoint (the instance is
satisfiable) and the unit `𝟭 ⟶ Loc_1` is an isomorphism, `Loc_1 ≅ 𝟭`.
Catalogue: rt-con-localization-functor-loc. -/
theorem isIso_locUnit_one : IsIso (φ.locUnit (⟨1, SetLike.GradedOne.one_mem⟩ : 𝒜 0)) :=
  have := fun t => φ.isIso_locUnit_app _ (φ.supportedAway_one t)
  NatIso.isIso_of_isIso_app _

/-- Characterisation: `co-Loc_a(t)` lies in `T_{Y_a}`.
Catalogue: rt-con-subcategory-t-ya-functor-co-loc. -/
theorem supportedOnZeroLocus_coLoc_obj {i : ℕ} (a : 𝒜 i)
    [(φ.supportedOnZeroLocus a).ι.IsLeftAdjoint] (t : E) :
    φ.supportedOnZeroLocus a ((φ.coLoc a).obj t) :=
  ((φ.supportedOnZeroLocus a).ι.rightAdjoint.obj t).property

/-- Characterisation: `co-Loc_a` kills `T_{Spec(A) - Y_a}`.
Catalogue: rt-con-subcategory-t-ya-functor-co-loc. -/
theorem isZero_coLoc_obj_of_supportedAway {i : ℕ} (a : 𝒜 i)
    [(φ.supportedOnZeroLocus a).ι.IsLeftAdjoint] {t : E} (ht : φ.supportedAway a t) :
    IsZero ((φ.coLoc a).obj t) :=
  ObjectProperty.isZero_ι_obj_of_rightOrthogonal _ (Adjunction.ofIsLeftAdjoint _)
    fun _ f hs => hs f ht

/-- Characterisation: the counit `co-Loc_a(t) → t` is an isomorphism for `t ∈ T_{Y_a}`, so
`co-Loc_a(t) ≅ t` there.
Catalogue: rt-con-subcategory-t-ya-functor-co-loc. -/
theorem isIso_coLocCounit_app {i : ℕ} (a : 𝒜 i) [(φ.supportedOnZeroLocus a).ι.IsLeftAdjoint]
    {t : E} (ht : φ.supportedOnZeroLocus a t) : IsIso ((φ.coLocCounit a).app t) :=
  (Adjunction.ofIsLeftAdjoint (φ.supportedOnZeroLocus a).ι).isIso_counit_app_of_iso
    (Y := ⟨t, ht⟩) (Iso.refl _)

/-- Degenerate case `a = 0` (`Y_0 = Spec A`): every object lies in `T_{Y_0}`.
Catalogue: rt-con-subcategory-t-ya-functor-co-loc. -/
theorem supportedOnZeroLocus_zero {i : ℕ} (t : E) : φ.supportedOnZeroLocus (0 : 𝒜 i) t :=
  fun _ _ hs => (φ.isZero_of_supportedAway_zero hs).eq_of_tgt _ _

/-- For `a = 0`, the inclusion of `T_{Y_0} = T` is an equivalence. -/
instance isEquivalence_supportedOnZeroLocus_zero_ι {i : ℕ} :
    (φ.supportedOnZeroLocus (0 : 𝒜 i)).ι.IsEquivalence where
  essSurj := ⟨fun t => ⟨⟨t, φ.supportedOnZeroLocus_zero t⟩, ⟨Iso.refl _⟩⟩⟩

/-- Degenerate case `a = 0`: the inclusion of `T_{Y_0}` has a right adjoint (the instance is
satisfiable) and the counit `co-Loc_0 ⟶ 𝟭` is an isomorphism, `co-Loc_0 ≅ 𝟭`.
Catalogue: rt-con-subcategory-t-ya-functor-co-loc. -/
theorem isIso_coLocCounit_zero {i : ℕ} : IsIso (φ.coLocCounit (0 : 𝒜 i)) :=
  have := fun t => φ.isIso_coLocCounit_app _ (φ.supportedOnZeroLocus_zero (i := i) t)
  NatIso.isIso_of_isIso_app _

end General

section Model

noncomputable section

/-- `ℚ[v]`. -/
abbrev PolyRing : Type := MvPolynomial Unit ℚ

/-- `ℚ[v]`-modules with every shift the identity. -/
def PolyMod : Type 1 := ModuleCat.{0} PolyRing

instance : Category PolyMod := inferInstanceAs (Category (ModuleCat.{0} PolyRing))

instance : Preadditive PolyMod := inferInstanceAs (Preadditive (ModuleCat.{0} PolyRing))

instance : Linear PolyRing PolyMod := inferInstanceAs (Linear PolyRing (ModuleCat.{0} PolyRing))

instance : HasShift PolyMod ℤ :=
  hasShiftMk PolyMod ℤ
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => Iso.refl _ }

/-- `ℚ[v]` graded by degree (`v` in degree `1`, cohomological degree `2`). -/
abbrev polyGrading (i : ℕ) : AddSubgroup PolyRing :=
  (MvPolynomial.homogeneousSubmodule Unit ℚ i).toAddSubgroup

instance : GradedRing polyGrading :=
  let h := MvPolynomial.gradedAlgebra (σ := Unit) (R := ℚ)
  { one_mem := h.one_mem
    mul_mem := h.mul_mem
    decompose' := h.decompose'
    left_inv := h.left_inv
    right_inv := h.right_inv }

/-- The shift functors of `PolyMod` act on objects as the identity. -/
@[simp] theorem polyMod_shift_obj (n : ℤ) (X : PolyMod) : (shiftFunctor PolyMod n).obj X = X :=
  rfl

/-- The shift functors of `PolyMod` act on maps as the identity. -/
theorem polyMod_shift_map (n : ℤ) {X Y : PolyMod} (f : X ⟶ Y) :
    (shiftFunctor PolyMod n).map f = f := rfl

/-- `a ∈ ℚ[v]` acts by multiplication by `a`. -/
def polyAct (i : ℕ) : polyGrading i →+ (𝟭 PolyMod ⟶ shiftFunctor PolyMod (2 * (i : ℤ))) :=
  AddMonoidHom.mk' (fun a => (a : PolyRing) • (𝟙 (𝟭 PolyMod) : 𝟭 PolyMod ⟶ 𝟭 PolyMod))
    (fun a b => by simp only [AddSubgroup.coe_add, add_smul])

/-- A homogeneous `a` acts by `a • 1`. -/
theorem polyAct_app (i : ℕ) (a : polyGrading i) (X : PolyMod) :
    (polyAct i a).app X = (a : PolyRing) • 𝟙 X := rfl

/-- The action of `ℚ[v]` on its modules by multiplication, the shift being trivial. -/
def polyAction : EvenCentralAction polyGrading PolyMod where
  act := polyAct
  act_one X := by
    rw [polyAct_app]
    simp only [Functor.id_obj, Int.cast_ofNat_Int, Int.reduceMul, polyMod_shift_obj, one_smul,
      shiftFunctorZero', eqToIso_refl, ShiftMkCore.shiftFunctorZero_eq, Iso.refl_trans,
      Iso.refl_inv, NatTrans.id_app]
  act_mul i j a b X := by
    rw [polyAct_app, polyAct_app, polyAct_app]
    simp only [Functor.id_obj, Int.natCast_add, polyMod_shift_obj, shiftFunctorAdd', eqToIso_refl,
      ShiftMkCore.shiftFunctorAdd_eq, Iso.refl_trans, Iso.refl_inv, NatTrans.id_app,
      Category.comp_id, Linear.comp_smul, smul_smul, mul_comm]
  act_shift i a m X := by
    rw [polyAct_app, polyAct_app]
    simp only [polyMod_shift_obj, Functor.id_obj, Functor.comp_obj, polyMod_shift_map,
      shiftFunctorComm, ShiftMkCore.shiftFunctorAdd_eq, shiftFunctorAdd', eqToIso_refl,
      Iso.refl_trans, Iso.symm_self_id, Iso.refl_hom, NatTrans.id_app, Category.comp_id]

/-- `v ∈ ℚ[v]`, in degree `1`. -/
def polyV : polyGrading 1 :=
  ⟨MvPolynomial.X (), (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
    (MvPolynomial.isHomogeneous_X ℚ ())⟩

/-- The ideal `(v - 1)`. -/
abbrev polyIdeal : Ideal PolyRing := Ideal.span {MvPolynomial.X () - 1}

/-- The free module `ℚ[v]`. -/
def freeMod : PolyMod := ModuleCat.of PolyRing PolyRing

/-- `ℚ[v]/(v - 1)`, on which `v` acts by `1`. -/
def quotMod : PolyMod := ModuleCat.of PolyRing (PolyRing ⧸ polyIdeal)

/-- The projection `ℚ[v] → ℚ[v]/(v - 1)`. -/
def quotMap : freeMod ⟶ quotMod := ModuleCat.ofHom (Submodule.mkQ polyIdeal)

/-- `v` acts on `ℚ[v]/(v - 1)` as the identity. -/
theorem polyAction_act_v_quotMod : (polyAction.act 1 polyV).app quotMod = 𝟙 quotMod := by
  change (MvPolynomial.X () : PolyRing) • 𝟙 (ModuleCat.of PolyRing (PolyRing ⧸ polyIdeal)) = _
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk ((MvPolynomial.X () : PolyRing) • y) = Submodule.Quotient.mk y
  rw [Submodule.Quotient.eq]
  exact Ideal.mem_span_singleton'.2 ⟨y, by rw [smul_eq_mul]; ring⟩

/-- In the model, `v` acts invertibly on `ℚ[v]/(v - 1)`: it lies in `T_{Spec(A) - Y_v}`.
Catalogue: rt-def-subcategory-supported-away-ya. -/
theorem polyAction_supportedAway_quotMod : polyAction.supportedAway polyV quotMod := by
  change IsIso _
  rw [polyAction_act_v_quotMod]
  exact IsIso.id quotMod

/-- Non-instance: the free module `ℚ[v]` is not in `T_{Y_v}` (the left orthogonal), since it maps
nontrivially onto `ℚ[v]/(v - 1)`, although no `v`-invertible module maps to it nontrivially.
Catalogue: rt-con-subcategory-t-ya-functor-co-loc. -/
theorem polyAction_not_supportedOnZeroLocus_freeMod :
    ¬ polyAction.supportedOnZeroLocus polyV freeMod := by
  intro h
  have h0 : quotMap = 0 := h quotMap polyAction_supportedAway_quotMod
  have h1 := congrArg (fun f : ModuleCat.of PolyRing PolyRing ⟶
    ModuleCat.of PolyRing (PolyRing ⧸ polyIdeal) => f.hom (1 : PolyRing)) h0
  change Submodule.Quotient.mk (1 : PolyRing) = 0 at h1
  rw [Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
  have := congrArg (MvPolynomial.eval fun _ => (1 : ℚ)) hc
  simp only [map_mul, map_sub, MvPolynomial.eval_X, map_one, sub_self, mul_zero,
    zero_ne_one] at this

/-- Non-instance: the free module `ℚ[v]` is not in `T_{V(v)}`.
Catalogue: rt-def-subcategory-t-y-associated-conical-closed-subset. -/
theorem polyAction_not_supportedOn_freeMod :
    ¬ polyAction.supportedOn ⟨PrimeSpectrum.zeroLocus {(polyV : PolyRing)},
      {(polyV : PolyRing)}, fun _ hb => ⟨1, by rw [Set.mem_singleton_iff.1 hb]; exact polyV.2⟩,
      rfl⟩ freeMod :=
  fun h => polyAction_not_supportedOnZeroLocus_freeMod fun s f hs => h 1 polyV subset_rfl s hs f

end

end Model

end EvenCentralAction

namespace Functor

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D] {ι : C ⥤ D}

/-- The hom bijections of an adjunction `F ⊣ ι`, as an isomorphism
`Hom(F d, -) ≅ Hom(d, ι -)` of functors `C ⥤ Type v`. -/
def coyonedaIsoOfAdjunction {F : D ⥤ C} (adj : F ⊣ ι) (d : D) :
    coyoneda.obj (op (F.obj d)) ≅ ι ⋙ coyoneda.obj (op d) :=
  NatIso.ofComponents (fun c => (adj.homEquiv d c).toIso) fun g => by
    ext x
    exact adj.homEquiv_naturality_right x g

/-- Agreement: a functor with an ordinary left adjoint `F ⊣ ι` has a pro-left adjoint.
Catalogue: rt-con-pro-left-adjoint-iota-l-nilpotent-support-embedding. -/
theorem hasProLeftAdjoint_of_adjunction {F : D ⥤ C} (adj : F ⊣ ι) : ι.HasProLeftAdjoint :=
  fun d => IsIndObject.map (Functor.whiskerLeft (unopUnop C) (coyonedaIsoOfAdjunction adj d).hom)
    (Pro.yoneda.obj (F.obj d)).unop.property

/-- Agreement: with an ordinary left adjoint `F ⊣ ι`, the pro-left adjoint takes representable
values, `ι^L d ≅ ⸢F d⸣`.
Catalogue: rt-con-pro-left-adjoint-iota-l-nilpotent-support-embedding. -/
theorem nonempty_proLeftAdjoint_obj_iso {F : D ⥤ C} (adj : F ⊣ ι) (d : D) :
    Nonempty ((ι.proLeftAdjoint (hasProLeftAdjoint_of_adjunction adj)).obj d ≅
      Pro.yoneda.obj (F.obj d)) :=
  ⟨((IsProRepresentable (C := C)).fullyFaithfulι.preimageIso
    (X := (Pro.yoneda.obj (F.obj d)).unop)
    (Y := ((ι.proLeftAdjoint (hasProLeftAdjoint_of_adjunction adj)).obj d).unop)
    (coyonedaIsoOfAdjunction adj d)).op⟩

/-- Degenerate case: the identity functor has a pro-left adjoint.
Catalogue: rt-con-pro-left-adjoint-iota-l-nilpotent-support-embedding. -/
theorem hasProLeftAdjoint_id : (𝟭 C).HasProLeftAdjoint :=
  hasProLeftAdjoint_of_adjunction Adjunction.id

/-- Characterisation: a pro-left adjoint with representable values `ι^L ≅ F ⋙ ⸢·⸣` is an
ordinary left adjoint, `F ⊣ ι`.
Catalogue: rt-con-pro-left-adjoint-iota-l-nilpotent-support-embedding. -/
theorem nonempty_adjunction_of_proLeftAdjoint_iso (h : ι.HasProLeftAdjoint) (F : D ⥤ C)
    (e : ι.proLeftAdjoint h ≅ F ⋙ Pro.yoneda) : Nonempty (F ⊣ ι) := by
  let α : F.op ⋙ coyoneda ≅ coyoneda ⋙ (Functor.whiskeringLeft C D (Type v)).obj ι :=
    Functor.isoWhiskerRight
      { hom := NatTrans.leftOp e.hom
        inv := NatTrans.leftOp e.inv
        hom_inv_id := by rw [← NatTrans.leftOp_comp, e.inv_hom_id, NatTrans.leftOp_id]
        inv_hom_id := by rw [← NatTrans.leftOp_comp, e.hom_inv_id, NatTrans.leftOp_id] }
      (IsProRepresentable (C := C)).ι
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun d c => ((α.app (op d)).app c).toEquiv
      homEquiv_naturality_left_symm := fun {d' d c} f g => ?_
      homEquiv_naturality_right := fun {d c c'} f g => ?_ }⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.inv.naturality f.op) c) g
  · exact (ConcreteCategory.congr_hom ((α.hom.app (op d)).naturality g) f)

end Functor

end CategoryTheory

