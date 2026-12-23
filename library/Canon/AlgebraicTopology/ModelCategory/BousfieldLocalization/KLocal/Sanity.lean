import Canon.AlgebraicTopology.ModelCategory.BousfieldLocalization.KLocal
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

universe w w' v₁ u₁ v u

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [M : ModelCategory C]

/-- Precomposition with an isomorphism is a bijection of hom-sets. -/
private theorem bijective_precomp_of_isIso {D : Type w} [Category.{w'} D] {A B : D} (Z : D)
    (u : A ⟶ B) [IsIso u] : Function.Bijective (fun g : B ⟶ Z ↦ u ≫ g) :=
  ⟨fun _ _ e ↦ (cancel_epi u).1 e, fun g ↦ ⟨inv u ≫ g, by simp⟩⟩

section Ordinary

variable (K : MorphismProperty C) {D : Type w} [Category.{w'} D] (γ : C ⥤ D)
  [γ.IsLocalization (weakEquivalences C)]

/-- For `K = ∅` the `K`-local objects are exactly the fibrant objects.
Catalogue: ht-def-k-local-object. -/
theorem isLocalObject_bot_iff (Z : C) :
    IsLocalObject (⊥ : MorphismProperty C) γ Z ↔ IsFibrant Z :=
  ⟨And.left, fun h ↦ ⟨h, fun _ _ _ hξ ↦ (show False from hξ).elim⟩⟩

/-- For `K = W` the weak equivalences, the `K`-local objects are exactly the fibrant
objects, since `ξ^*` is already a bijection in `HoM`.
Catalogue: ht-def-k-local-object. -/
theorem isLocalObject_weakEquivalences_iff (Z : C) :
    IsLocalObject (weakEquivalences C) γ Z ↔ IsFibrant Z :=
  ⟨And.left, fun h ↦ ⟨h, fun _ _ ξ hξ ↦
    have := Localization.inverts γ (weakEquivalences C) ξ hξ
    bijective_precomp_of_isIso (γ.obj Z) (γ.map ξ)⟩⟩

/-- Every map of `K` is a `K`-equivalence: `K ⊆ L_K`.
Catalogue: ht-def-k-equivalence. -/
theorem le_localEquivalences : K ≤ localEquivalences K γ :=
  fun _ _ f hf _ hZ ↦ hZ.2 f hf

/-- Every weak equivalence is a `K`-equivalence.
Catalogue: ht-def-k-equivalence. -/
theorem weakEquivalences_le_localEquivalences : weakEquivalences C ≤ localEquivalences K γ :=
  fun _ _ ξ hξ Z _ ↦
    have := Localization.inverts γ (weakEquivalences C) ξ hξ
    bijective_precomp_of_isIso (γ.obj Z) (γ.map ξ)

/-- A `K`-equivalence between `K`-local objects is an isomorphism in `HoM` (Yoneda).
Catalogue: ht-def-k-equivalence. -/
theorem isIso_map_of_localEquivalences {Z Z' : C} (ξ : Z ⟶ Z')
    (hξ : localEquivalences K γ ξ) (hZ : IsLocalObject K γ Z) (hZ' : IsLocalObject K γ Z') :
    IsIso (γ.map ξ) := by
  obtain ⟨r, hr⟩ := (hξ Z hZ).2 (𝟙 _)
  have hr' : γ.map ξ ≫ r = 𝟙 _ := hr
  refine ⟨r, hr', (hξ Z' hZ').1 ?_⟩
  change γ.map ξ ≫ r ≫ γ.map ξ = γ.map ξ ≫ 𝟙 _
  rw [reassoc_of% hr', Category.comp_id]

/-- Agreement with Mathlib's left Bousfield class: `ξ` is a `K`-equivalence exactly when `γ ξ`
is `ObjectProperty.isLocal` for the images in `HoM` of the `K`-local objects.
Catalogue: ht-def-k-equivalence. -/
theorem localEquivalences_iff_isLocal {X Y : C} (ξ : X ⟶ Y) :
    localEquivalences K γ ξ ↔
      ObjectProperty.isLocal (fun T : D ↦ ∃ Z, IsLocalObject K γ Z ∧ T = γ.obj Z) (γ.map ξ) :=
  ⟨fun h _ ⟨Z, hZ, e⟩ ↦ by subst e; exact h Z hZ, fun h Z hZ ↦ h _ ⟨Z, hZ, rfl⟩⟩

/-- For a single map `f`, an object is `f`-local exactly when it is fibrant and
`f^* : [B, Z] ⟶ [A, Z]` is a bijection.
Catalogue: ht-not-typeface-convention-k-vs-k-and-f-local-f-equivalence-f-local. -/
theorem isLocalObject_ofHoms_iff {A B : C} (f : A ⟶ B) (Z : C) :
    IsLocalObject (MorphismProperty.ofHoms fun _ : Unit ↦ f) γ Z ↔
      IsFibrant Z ∧ Function.Bijective (fun g : γ.obj B ⟶ γ.obj Z ↦ γ.map f ≫ g) :=
  ⟨fun h ↦ ⟨h.1, h.2 f (MorphismProperty.ofHoms.mk ())⟩,
    fun h ↦ ⟨h.1, fun _ _ _ hξ ↦ by cases hξ; exact h.2⟩⟩

/-- A single map `f` is an `f`-equivalence: `f^* : [B, Z] ⟶ [A, Z]` is a bijection for every
`f`-local `Z`.
Catalogue: ht-not-typeface-convention-k-vs-k-and-f-local-f-equivalence-f-local. -/
theorem localEquivalences_ofHoms_self {A B : C} (f : A ⟶ B) :
    localEquivalences (MorphismProperty.ofHoms fun _ : Unit ↦ f) γ f :=
  fun _ hZ ↦ hZ.2 f (MorphismProperty.ofHoms.mk ())

/-- The identity of a `K`-local object is a localization of it at `K`.
Catalogue: ht-def-bousfield-localization-of-an-object. -/
theorem isLocalizationAt_id {Z : C} (hZ : IsLocalObject K γ Z) :
    IsLocalizationAt K γ (𝟙 Z) :=
  ⟨fun W _ ↦ by
    rw [CategoryTheory.Functor.map_id]
    exact bijective_precomp_of_isIso (γ.obj W) (𝟙 (γ.obj Z)), hZ⟩

/-- Two localizations of `X` at `K` have isomorphic targets in `HoM` (Yoneda).
Catalogue: ht-def-bousfield-localization-of-an-object. -/
theorem IsLocalizationAt.nonempty_iso {X A B : C} {φ : X ⟶ A} {ψ : X ⟶ B}
    (hφ : IsLocalizationAt K γ φ) (hψ : IsLocalizationAt K γ ψ) :
    Nonempty (γ.obj A ≅ γ.obj B) := by
  obtain ⟨u, hu⟩ := (hφ.1 B hψ.2).2 (γ.map ψ)
  obtain ⟨v, hv⟩ := (hψ.1 A hφ.2).2 (γ.map φ)
  have hu' : γ.map φ ≫ u = γ.map ψ := hu
  have hv' : γ.map ψ ≫ v = γ.map φ := hv
  refine ⟨⟨u, v, (hφ.1 A hφ.2).1 ?_, (hψ.1 B hψ.2).1 ?_⟩⟩
  · change γ.map φ ≫ u ≫ v = γ.map φ ≫ 𝟙 _
    rw [reassoc_of% hu', hv', Category.comp_id]
  · change γ.map ψ ≫ v ≫ u = γ.map ψ ≫ 𝟙 _
    rw [reassoc_of% hv', hu', Category.comp_id]

end Ordinary

section Enriched

variable (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V] [ModelCategory V]
  [EnrichedOrdinaryCategory V C] (K : MorphismProperty C)

/-- The empty class consists of cofibrations between cofibrant objects. -/
instance _root_.ComplementaryLemmas.isLocalizingClass_bot :
    ComplementaryLemmas.IsLocalizingClass (⊥ : MorphismProperty C) :=
  ⟨fun _ _ _ h ↦ (show False from h).elim, fun _ _ _ h ↦ (show False from h).elim⟩

/-- For `K = ∅` the enriched `K`-local objects are exactly the fibrant objects.
Catalogue: ht-def-k-local-object-2. -/
theorem isEnrichedLocalObject_bot_iff (Z : C) :
    IsEnrichedLocalObject V (⊥ : MorphismProperty C) Z ↔ IsFibrant Z :=
  ⟨And.left, fun h ↦ ⟨h, fun _ _ _ hf ↦ (show False from hf).elim⟩⟩

/-- For a class `K` of isomorphisms between cofibrant objects the enriched `K`-local objects are
exactly the fibrant objects: `f^*` of an isomorphism `f` is an isomorphism of `V`, hence a weak
equivalence.
Catalogue: ht-def-k-local-object-2. -/
theorem isEnrichedLocalObject_isomorphisms_iff [ComplementaryLemmas.IsLocalizingClass K]
    (hK : K ≤ MorphismProperty.isomorphisms C) (Z : C) :
    IsEnrichedLocalObject V K Z ↔ IsFibrant Z := by
  refine ⟨And.left, fun h ↦ ⟨h, fun X Y f hf ↦ ?_⟩⟩
  have : IsIso f := hK f hf
  have : IsIso (eHomWhiskerRight V f Z) :=
    ⟨⟨eHomWhiskerRight V (inv f) Z, by simp [← eHomWhiskerRight_comp],
      by simp [← eHomWhiskerRight_comp]⟩⟩
  exact mem_weakEquivalences _

/-- Every map of `K` is an enriched `K`-equivalence: `K ⊆ L_K`. This needs the assumption that `K`
consists of cofibrations between cofibrant objects.
Catalogue: ht-def-k-equivalence-2. -/
theorem le_enrichedLocalEquivalences [hK : ComplementaryLemmas.IsLocalizingClass K] :
    K ≤ enrichedLocalEquivalences V K := fun X Y f hf ↦
  ⟨X, Y, f, 𝟙 X, 𝟙 Y, by simp, hK.isCofibrant f hf, hK.cofibration f hf, inferInstance,
    inferInstance, fun _ hZ ↦ hZ.2 f hf⟩

/-- The identity of a cofibrant object is an enriched `K`-equivalence.
Catalogue: ht-def-k-equivalence-2. -/
theorem enrichedLocalEquivalences_id [ComplementaryLemmas.IsLocalizingClass K] {X : C}
    (hX : IsCofibrant X) : enrichedLocalEquivalences V K (𝟙 X) :=
  ⟨X, X, 𝟙 X, 𝟙 X, 𝟙 X, rfl, hX, inferInstance, inferInstance, inferInstance,
    fun _ _ ↦ by rw [eHomWhiskerRight_id]; exact (weakEquivalences V).id_mem _⟩

/-- The identity of a cofibrant enriched `K`-local object is a localization of it at `K`.
Catalogue: ht-def-bousfield-localization-of-an-object-2. -/
theorem isEnrichedLocalizationAt_id [ComplementaryLemmas.IsLocalizingClass K] {Z : C}
    (hc : IsCofibrant Z) (hZ : IsEnrichedLocalObject V K Z) :
    IsEnrichedLocalizationAt V K (𝟙 Z) :=
  ⟨enrichedLocalEquivalences_id V K hc, hZ⟩

/-- For `K = ∅` the identity of a cofibrant object `Z` is a localization at `K` exactly when
`Z` is fibrant.
Catalogue: ht-def-bousfield-localization-of-an-object-2. -/
theorem isEnrichedLocalizationAt_bot_id_iff {Z : C} (hc : IsCofibrant Z) :
    IsEnrichedLocalizationAt V (⊥ : MorphismProperty C) (𝟙 Z) ↔ IsFibrant Z :=
  ⟨fun h ↦ h.2.1, fun h ↦
    ⟨enrichedLocalEquivalences_id V ⊥ hc, (isEnrichedLocalObject_bot_iff V Z).2 h⟩⟩

/-- The fibration clause is forced: any model structure with weak equivalences `L_K` and the
given cofibrations is an `L_K`-localization model structure.
Catalogue: ht-not-the-classes-l-k-and-f-k-in-the-enriched-setting-and-existenc. -/
theorem nonempty_enrichedLocalizationModelStructure [hK : ComplementaryLemmas.IsLocalizingClass K]
    (S : ModelCategory C)
    (hW : @weakEquivalences C _ S.categoryWithWeakEquivalences =
      @enrichedLocalEquivalences C _ M V _ _ _ _ K hK)
    (hC : @cofibrations C _ S.categoryWithCofibrations =
      @cofibrations C _ M.categoryWithCofibrations) :
    Nonempty (@EnrichedLocalizationModelStructure C _ M V _ _ _ _ K hK) := by
  refine ⟨@EnrichedLocalizationModelStructure.mk C _ M V _ _ _ _ K hK S hW hC ?_⟩
  have h : @MorphismProperty.IsWeakFactorizationSystem C _
      (@trivialCofibrations C _ S.categoryWithCofibrations S.categoryWithWeakEquivalences)
      (@fibrations C _ S.categoryWithFibrations) := inferInstance
  rw [← MorphismProperty.rlp_eq_of_wfs
    (@trivialCofibrations C _ S.categoryWithCofibrations S.categoryWithWeakEquivalences)
    (@fibrations C _ S.categoryWithFibrations)]
  unfold localFibrations trivialCofibrations
  rw [hW, hC, inf_comm]

/-- The weak equivalences of an `L_K`-localization model structure contain `K`.
Catalogue: ht-not-the-classes-l-k-and-f-k-in-the-enriched-setting-and-existenc. -/
theorem EnrichedLocalizationModelStructure.le_weakEquivalences
    [ComplementaryLemmas.IsLocalizingClass K] (S : EnrichedLocalizationModelStructure V K) :
    K ≤ @weakEquivalences C _ S.modelCategory.categoryWithWeakEquivalences := by
  rw [S.weakEquivalences_eq]
  exact le_enrichedLocalEquivalences V K

end Enriched

end HomotopicalAlgebra

namespace ComplementaryLemmas

open HomotopicalAlgebra

section MappingObjects

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V] [ModelCategory V]
  [EnrichedOrdinaryCategory V C]
  (hV : ∀ ⦃A B : C⦄ (i : A ⟶ B) (Z : C), IsCofibrant A → Cofibration i → WeakEquivalence i →
    IsFibrant Z → weakEquivalences V (eHomWhiskerRight V i Z))

include hV

/-- In a `V`-model category (of which only the effect of acyclic cofibrations on mapping objects is
used, as the hypothesis `hV`) a weak equivalence `w` between cofibrant objects induces a weak
equivalence `w^*` of mapping objects into a fibrant object (K. Brown's lemma). -/
theorem weakEquivalences_eHomWhiskerRight_of_weakEquivalence {X Y : C} (w : X ⟶ Y)
    [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence w] {Z : C} (hZ : IsFibrant Z) :
    weakEquivalences V (eHomWhiskerRight V w Z) := by
  obtain ⟨h⟩ : Nonempty (CofibrantBrownFactorization w) := inferInstance
  have hs := hV h.s Z inferInstance inferInstance inferInstance hZ
  have hi := hV h.i Z inferInstance inferInstance inferInstance hZ
  have hp : weakEquivalences V (eHomWhiskerRight V h.p Z) := by
    refine (weakEquivalences V).of_postcomp _ _ hs ?_
    rw [← eHomWhiskerRight_comp, h.s_p, eHomWhiskerRight_id]
    exact (weakEquivalences V).id_mem _
  rw [← h.fac, eHomWhiskerRight_comp]
  exact (weakEquivalences V).comp_mem _ _ hp hi

/-- In a `V`-model category, of two weakly equivalent maps between cofibrant objects one induces a
weak equivalence of mapping objects into a fibrant object if and only if the other does. -/
theorem weakEquivalences_eHomWhiskerRight_iff_of_sq {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {qX : X' ⟶ X} {qY : Y' ⟶ Y} (sq : f' ≫ qY = qX ≫ f) [IsCofibrant X] [IsCofibrant Y]
    [IsCofibrant X'] [IsCofibrant Y'] [WeakEquivalence qX] [WeakEquivalence qY] {Z : C}
    (hZ : IsFibrant Z) :
    weakEquivalences V (eHomWhiskerRight V f' Z) ↔ weakEquivalences V (eHomWhiskerRight V f Z) := by
  have hX := weakEquivalences_eHomWhiskerRight_of_weakEquivalence V hV qX hZ
  have hY := weakEquivalences_eHomWhiskerRight_of_weakEquivalence V hV qY hZ
  have e : eHomWhiskerRight V qY Z ≫ eHomWhiskerRight V f' Z =
      eHomWhiskerRight V f Z ≫ eHomWhiskerRight V qX Z := by
    rw [← eHomWhiskerRight_comp, sq, eHomWhiskerRight_comp]
  constructor
  · intro h
    exact (weakEquivalences V).of_postcomp _ _ hX (e ▸ (weakEquivalences V).comp_mem _ _ hY h)
  · intro h
    exact (weakEquivalences V).of_precomp _ _ hY (e ▸ (weakEquivalences V).comp_mem _ _ h hX)

/-- Replacing the map at which one localizes a `V`-model category by a weakly equivalent cofibration
between cofibrant objects does not change the local objects. -/
theorem isEnrichedLocalObject_ofHoms_iff {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {qX : X' ⟶ X} {qY : Y' ⟶ Y} (sq : f' ≫ qY = qX ≫ f) [WeakEquivalence qX] [WeakEquivalence qY]
    [hf : IsLocalizingClass (MorphismProperty.ofHoms fun _ : Unit ↦ f)]
    [hf' : IsLocalizingClass (MorphismProperty.ofHoms fun _ : Unit ↦ f')] (Z : C) :
    IsEnrichedLocalObject V (MorphismProperty.ofHoms fun _ : Unit ↦ f') Z ↔
      IsEnrichedLocalObject V (MorphismProperty.ofHoms fun _ : Unit ↦ f) Z := by
  have := hf.isCofibrant f (.mk ())
  have := hf.cofibration f (.mk ())
  have := hf'.isCofibrant f' (.mk ())
  have := hf'.cofibration f' (.mk ())
  have := isCofibrant_of_cofibration f
  have := isCofibrant_of_cofibration f'
  constructor
  · rintro ⟨hZ, h⟩
    refine ⟨hZ, ?_⟩
    rintro _ _ _ ⟨⟩
    exact (weakEquivalences_eHomWhiskerRight_iff_of_sq V hV sq hZ).1 (h f' (.mk ()))
  · rintro ⟨hZ, h⟩
    refine ⟨hZ, ?_⟩
    rintro _ _ _ ⟨⟩
    exact (weakEquivalences_eHomWhiskerRight_iff_of_sq V hV sq hZ).2 (h f (.mk ()))

/-- In a `V`-model category the condition on a `K`-equivalence `ξ` holds for every cofibrant
approximation of `ξ` as soon as it holds for some. -/
theorem weakEquivalences_eHomWhiskerRight_of_enrichedLocalEquivalences (K : MorphismProperty C)
    [IsLocalizingClass K] {X Y X' Y' : C} {ξ : X ⟶ Y} (hξ : enrichedLocalEquivalences V K ξ)
    {ξ' : X' ⟶ Y'} {qX : X' ⟶ X} {qY : Y' ⟶ Y} (sq : ξ' ≫ qY = qX ≫ ξ) [IsCofibrant X']
    [Cofibration ξ'] [WeakEquivalence qX] [WeakEquivalence qY] {Z : C}
    (hZ : IsEnrichedLocalObject V K Z) : weakEquivalences V (eHomWhiskerRight V ξ' Z) := by
  -- a cofibrant approximation `j` whose comparison maps `p` and `r` are trivial fibrations
  let F := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) (initial.to X)
  let G := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) (F.p ≫ ξ)
  have : IsCofibrant F.Z := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to F.Z) F.i]
    infer_instance
  have : IsCofibrant G.Z := isCofibrant_of_cofibration G.i
  -- every cofibrant approximation maps to it
  have key : ∀ {X₁ Y₁ : C} (ξ₁ : X₁ ⟶ Y₁) (q₁ : X₁ ⟶ X) (q₂ : Y₁ ⟶ Y), ξ₁ ≫ q₂ = q₁ ≫ ξ →
      IsCofibrant X₁ → Cofibration ξ₁ → WeakEquivalence q₁ → WeakEquivalence q₂ →
      (weakEquivalences V (eHomWhiskerRight V ξ₁ Z) ↔
        weakEquivalences V (eHomWhiskerRight V G.i Z)) := by
    intro X₁ Y₁ ξ₁ q₁ q₂ e _ _ _ _
    have : IsCofibrant Y₁ := isCofibrant_of_cofibration ξ₁
    have s₁ : CommSq (initial.to F.Z) (initial.to X₁) F.p q₁ := ⟨by simp⟩
    have s₂ : CommSq (s₁.lift ≫ G.i) ξ₁ G.p q₂ := ⟨by
      rw [Category.assoc, G.fac, s₁.fac_right_assoc, e]⟩
    have : WeakEquivalence s₁.lift := weakEquivalence_of_postcomp_of_fac s₁.fac_right
    have : WeakEquivalence s₂.lift := weakEquivalence_of_postcomp_of_fac s₂.fac_right
    exact weakEquivalences_eHomWhiskerRight_iff_of_sq V hV s₂.fac_left hZ.1
  obtain ⟨X₁, Y₁, ξ₁, q₁, q₂, e, h₁, h₂, h₃, h₄, h⟩ := hξ
  exact (key ξ' qX qY sq inferInstance inferInstance inferInstance inferInstance).2
    ((key ξ₁ q₁ q₂ e h₁ h₂ h₃ h₄).1 (h Z hZ))

end MappingObjects

end ComplementaryLemmas

namespace HomotopicalAlgebra

section AliasAgreement

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  (K : MorphismProperty C) {D : Type w} [Category.{w'} D] (γ : C ⥤ D)
  [γ.IsLocalization (weakEquivalences C)]

/-- Agreement of `IsLocalObject` (declared in `BousfieldLocalization.Basic` for an arbitrary
class of maps) with May–Ponto Definition 19.4.1(i): `Z` is `K`-local exactly when `Z` is fibrant
and, for every `f : X ⟶ Y` in `K`, `f^* : [Y, Z] ⟶ [X, Z]` is a bijection, where
`[A, B] = γ.obj A ⟶ γ.obj B` in `HoM`.
Catalogue: ht-def-k-local-object. -/
theorem isLocalObject_mathlib_agreement (Z : C) :
    IsLocalObject K γ Z ↔ IsFibrant Z ∧ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), K f →
      Function.Bijective (fun g : γ.obj Y ⟶ γ.obj Z ↦ γ.map f ≫ g) :=
  Iff.rfl

end AliasAgreement

end HomotopicalAlgebra

noncomputable section

namespace HomotopicalAlgebra

namespace KLocalPrep

open MorphismProperty MonoidalClosed

/-- The `(−1)`-truncation equivalences: the maps `f : X ⟶ Y` with `X` nonempty iff `Y` is. -/
def truncEquivalences : MorphismProperty Type := fun X Y _ ↦ (Nonempty X ↔ Nonempty Y)

/-- The `(−1)`-truncation equivalences satisfy two-out-of-three. -/
instance truncEquivalences_twoOutOfThree : truncEquivalences.HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := Iff.trans hf hg
  of_postcomp _ _ hg hfg := Iff.trans hfg (Iff.symm hg)
  of_precomp _ _ hf hfg := Iff.trans (Iff.symm hf) hfg

/-- The `(−1)`-truncation equivalences contain the identities. -/
instance truncEquivalences_containsIdentities : truncEquivalences.ContainsIdentities :=
  ⟨fun _ ↦ Iff.rfl⟩

/-- The `(−1)`-truncation equivalences are stable under retracts. -/
instance truncEquivalences_retracts : truncEquivalences.IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} h hg =>
    ⟨fun hX ↦ hX.elim fun a ↦ (hg.1 ⟨h.i.left a⟩).elim fun b ↦ ⟨h.r.right b⟩,
      fun hY ↦ hY.elim fun c ↦ (hg.2 ⟨h.i.right c⟩).elim fun d ↦ ⟨h.r.left d⟩⟩⟩

/-- A map out of the empty set has the right lifting property against `L_K`. -/
theorem rlp_fromEmpty (Y : Type) : truncEquivalences.rlp (TypeCat.ofHom Empty.elim : Empty ⟶ Y) :=
  fun A B j hj ↦ ⟨fun {u _} _ ↦
    have hB : B → False := fun b ↦ (u (hj.2 ⟨b⟩).some).elim
    ⟨⟨{ l := TypeCat.ofHom fun b ↦ (hB b).elim
        fac_left := by ext a; exact (u a).elim
        fac_right := by ext b; exact (hB b).elim }⟩⟩⟩

/-- A map with the right lifting property against `L_K` that lies in `L_K` is an
isomorphism (it lifts against itself). -/
theorem isIso_of_rlp {E B : Type} (p : E ⟶ B) (hp : truncEquivalences.rlp p)
    (hW : truncEquivalences p) : IsIso p := by
  have := hp p hW
  have sq : CommSq (𝟙 E) p p (𝟙 B) := ⟨by simp⟩
  exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

section Localized

/-- The weak equivalences of `truncModelCategory`, the `(−1)`-truncation equivalences. -/
abbrev truncWeakEquivalences : CategoryWithWeakEquivalences Type := ⟨truncEquivalences⟩

/-- The fibrations of `truncModelCategory`, the right lifting class of `L_K`. -/
abbrev truncFibrations : CategoryWithFibrations Type := ⟨truncEquivalences.rlp⟩

/-- The cofibrations of `truncModelCategory`, all maps. -/
abbrev truncCofibrations : CategoryWithCofibrations Type := ⟨⊤⟩

attribute [local instance] truncCofibrations truncFibrations truncWeakEquivalences

/-- The `(−1)`-truncation model structure on `Type`: weak equivalences the maps `f : X ⟶ Y` with
`X` nonempty iff `Y` is, cofibrations all maps, fibrations the right lifting class of the weak
equivalences (the bijections and the maps out of `∅`). -/
abbrev truncModelCategory : ModelCategory Type := {
  categoryWithFibrations := truncFibrations
  categoryWithCofibrations := truncCofibrations
  categoryWithWeakEquivalences := truncWeakEquivalences
  cm2 := inferInstanceAs truncEquivalences.HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs truncEquivalences.IsStableUnderRetracts
  cm3b := inferInstanceAs truncEquivalences.rlp.IsStableUnderRetracts
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a i _ _ _ _ := (mem_fibrations (C := Type) _) i (mem_weakEquivalences (C := Type) i)
  cm4b _ p _ _ _ := by
    have : IsIso p := isIso_of_rlp p (mem_fibrations (C := Type) p)
      (mem_weakEquivalences (C := Type) p)
    infer_instance
  cm5a := ⟨fun {X Y} f ↦ by
    by_cases h : Nonempty X
    · exact ⟨⟨Y, f, 𝟙 Y, Category.comp_id f,
        ⟨trivial, fun _ ↦ ⟨f h.some⟩, fun _ ↦ h⟩, fun _ _ _ _ ↦ inferInstance⟩⟩
    · exact ⟨⟨Empty, TypeCat.ofHom fun x ↦ (h ⟨x⟩).elim, TypeCat.ofHom Empty.elim,
        by ext x; exact (h ⟨x⟩).elim,
        ⟨trivial, fun hx ↦ (h hx).elim, fun ⟨e⟩ ↦ e.elim⟩, rlp_fromEmpty Y⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, Category.comp_id f, trivial,
    ⟨fun _ _ _ _ ↦ inferInstance, Iff.rfl⟩⟩⟩⟩
}

end Localized

section Minimal

/-- The weak equivalences of `isoModelCategory`, the isomorphisms. -/
abbrev isoWeakEquivalences : CategoryWithWeakEquivalences Type := ⟨isomorphisms Type⟩

/-- The fibrations of `isoModelCategory`, all maps. -/
abbrev topFibrations : CategoryWithFibrations Type := ⟨⊤⟩

/-- The cofibrations of `isoModelCategory`, all maps. -/
abbrev topCofibrations : CategoryWithCofibrations Type := ⟨⊤⟩

attribute [local instance] isoWeakEquivalences topFibrations topCofibrations

/-- The minimal model structure on `Type`: weak equivalences the isomorphisms (bijections),
fibrations and cofibrations all maps. -/
abbrev isoModelCategory : ModelCategory Type where
  categoryWithFibrations := topFibrations
  categoryWithCofibrations := topCofibrations
  categoryWithWeakEquivalences := isoWeakEquivalences
  cm2 := inferInstanceAs (isomorphisms Type).HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs (isomorphisms Type).IsStableUnderRetracts
  cm3b := ⟨fun _ _ ↦ trivial⟩
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a i _ _ _ _ := by
    have : IsIso i := mem_weakEquivalences i
    infer_instance
  cm4b _ p _ _ _ := by
    have : IsIso p := mem_weakEquivalences p
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp f,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, Category.comp_id f, trivial,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩⟩⟩⟩

end Minimal

section Fold

attribute [local instance] isoModelCategory MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The class `K = {Bool ⟶ Unit}`: the fold map `∗ ⊔ ∗ ⟶ ∗`. -/
def foldClass : MorphismProperty Type :=
  MorphismProperty.ofHoms fun _ : Unit ↦ (TypeCat.ofHom fun _ : Bool ↦ () : Bool ⟶ Unit)

/-- In the minimal model structure every map is a cofibration between cofibrant objects. -/
instance _root_.ComplementaryLemmas.isLocalizingClass_foldClass :
    ComplementaryLemmas.IsLocalizingClass foldClass :=
  ⟨fun _ _ _ _ ↦ ⟨trivial⟩, fun _ _ _ _ ↦ ⟨trivial⟩⟩

/-- `f^*` is a weak equivalence of `V = Type` (minimal model structure) exactly when
precomposition with `f` is a bijection. -/
theorem weakEquivalences_eHomWhiskerRight_iff {X Y : Type} (f : X ⟶ Y) (Z : Type) :
    weakEquivalences Type (eHomWhiskerRight Type f Z) ↔
      Function.Bijective (fun g : Y ⟶ Z ↦ f ≫ g) := by
  change IsIso _ ↔ _
  rw [isIso_iff_bijective, enrichedOrdinaryCategorySelf_eHomWhiskerRight]
  exact Iff.rfl

/-- Every object of `isoModelCategory` is fibrant. -/
theorem isFibrant_type (Z : Type) : IsFibrant Z := ⟨trivial⟩

/-- Every object of `isoModelCategory` is cofibrant. -/
theorem isCofibrant_type (Z : Type) : IsCofibrant Z := ⟨trivial⟩

/-- Maps into a subsingleton are equal. -/
theorem hom_ext_of_subsingleton {X Z : Type} [Subsingleton Z] (g g' : X ⟶ Z) : g = g' := by
  ext x; exact Subsingleton.elim _ _

/-- The enriched `K`-local objects for `K = {Bool ⟶ Unit}` are exactly the subsingletons. -/
theorem isEnrichedLocalObject_foldClass_iff (Z : Type) :
    IsEnrichedLocalObject Type foldClass Z ↔ Subsingleton Z := by
  constructor
  · rintro ⟨-, h⟩
    have hb := (weakEquivalences_eHomWhiskerRight_iff _ Z).1 (h _ (MorphismProperty.ofHoms.mk ()))
    refine ⟨fun z₁ z₂ ↦ ?_⟩
    obtain ⟨g, hg⟩ := hb.2 (TypeCat.ofHom fun b : Bool ↦ cond b z₁ z₂)
    have h₁ := congrArg (fun k : Bool ⟶ Z ↦ k true) hg
    have h₂ := congrArg (fun k : Bool ⟶ Z ↦ k false) hg
    exact h₁.symm.trans h₂
  · intro hZ
    refine ⟨isFibrant_type Z, fun _ _ f hf ↦ ?_⟩
    cases hf
    rw [weakEquivalences_eHomWhiskerRight_iff]
    refine ⟨fun g g' _ ↦ hom_ext_of_subsingleton g g', fun k ↦ ⟨TypeCat.ofHom fun _ ↦ k true, ?_⟩⟩
    exact hom_ext_of_subsingleton _ _

/-- The enriched `K`-equivalences for `K = {Bool ⟶ Unit}` are exactly the `(−1)`-truncation
equivalences. -/
theorem enrichedLocalEquivalences_foldClass :
    enrichedLocalEquivalences Type foldClass = truncEquivalences := by
  ext X Y ξ
  constructor
  · rintro ⟨X', Y', ξ', qX, qY, hsq, -, -, hX, hY, h⟩
    have hqX : IsIso qX := mem_weakEquivalences qX
    have hqY : IsIso qY := mem_weakEquivalences qY
    have hE := (weakEquivalences_eHomWhiskerRight_iff _ _).1
      (h Empty ((isEnrichedLocalObject_foldClass_iff Empty).2 inferInstance))
    have h' : Nonempty X' ↔ Nonempty Y' := by
      refine ⟨fun ⟨x⟩ ↦ ⟨ξ' x⟩, fun hy ↦ ?_⟩
      by_contra hx
      obtain ⟨g, -⟩ := hE.2 (TypeCat.ofHom fun x ↦ (hx ⟨x⟩).elim)
      exact (g hy.some).elim
    exact ⟨fun ⟨x⟩ ↦ ⟨qY ((h'.1 ⟨inv qX x⟩).some)⟩, fun ⟨y⟩ ↦ ⟨qX ((h'.2 ⟨inv qY y⟩).some)⟩⟩
  · intro hξ
    refine ⟨X, Y, ξ, 𝟙 X, 𝟙 Y, by simp, isCofibrant_type X, ⟨trivial⟩, inferInstance,
      inferInstance, fun Z hZ ↦ ?_⟩
    have := (isEnrichedLocalObject_foldClass_iff Z).1 hZ
    rw [weakEquivalences_eHomWhiskerRight_iff]
    refine ⟨fun g g' _ ↦ hom_ext_of_subsingleton g g', fun k ↦ ?_⟩
    by_cases hY : Nonempty Y
    · obtain ⟨x⟩ := hξ.2 hY
      exact ⟨TypeCat.ofHom fun _ ↦ k x, hom_ext_of_subsingleton _ _⟩
    · refine ⟨TypeCat.ofHom fun y ↦ (hY ⟨y⟩).elim, ?_⟩
      ext x; exact (hY (hξ.1 ⟨x⟩)).elim

/-- Non-degeneracy: `Bool ⟶ Unit` is an enriched `K`-equivalence but not a weak equivalence of
the minimal model structure, so `L_K` is not the class of isomorphisms. -/
theorem foldClass_mem_not_weakEquivalence :
    enrichedLocalEquivalences Type foldClass (TypeCat.ofHom fun _ : Bool ↦ ()) ∧
      ¬ weakEquivalences Type (TypeCat.ofHom fun _ : Bool ↦ () : Bool ⟶ Unit) := by
  rw [enrichedLocalEquivalences_foldClass]
  change _ ∧ ¬ IsIso _
  rw [isIso_iff_bijective]
  exact ⟨⟨fun _ ↦ ⟨()⟩, fun _ ↦ ⟨true⟩⟩,
    fun h ↦ Bool.noConfusion (h.1 (a₁ := true) (a₂ := false) rfl)⟩

/-- Non-degeneracy: `Empty ⟶ Unit` is not an enriched `K`-equivalence, so `L_K` is not the
class of all maps. -/
theorem not_enrichedLocalEquivalences_emptyToUnit :
    ¬ enrichedLocalEquivalences Type foldClass (TypeCat.ofHom Empty.elim : Empty ⟶ Unit) := by
  rw [enrichedLocalEquivalences_foldClass]
  exact fun h ↦ (h.2 ⟨()⟩).elim fun e ↦ e.elim

end Fold

end KLocalPrep

section Fold

open KLocalPrep

attribute [local instance] isoModelCategory MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The `L_K`-localization model structure on `Type` (minimal model structure, enriched over
itself) at `K = {Bool ⟶ Unit}`: the `(−1)`-truncation model structure, with weak equivalences
the maps `X ⟶ Y` with `X` nonempty iff `Y` is, cofibrations all maps, and fibrations `F_K`.
Non-degenerate: `L_K` contains `Bool ⟶ Unit`, which is not a bijection, and omits
`Empty ⟶ Unit` (`foldClass_mem_not_weakEquivalence`, `not_enrichedLocalEquivalences_emptyToUnit`).
Catalogue: ht-not-the-classes-l-k-and-f-k-in-the-enriched-setting-and-existenc. -/
def fold_prepWitness : EnrichedLocalizationModelStructure Type foldClass where
  modelCategory := truncModelCategory
  weakEquivalences_eq := enrichedLocalEquivalences_foldClass.symm
  cofibrations_eq := rfl
  fibrations_eq := by
    change truncEquivalences.rlp = localFibrations (enrichedLocalEquivalences Type foldClass)
    rw [localFibrations, enrichedLocalEquivalences_foldClass]
    exact congrArg MorphismProperty.rlp (inf_top_eq _).symm

end Fold

end HomotopicalAlgebra

end
