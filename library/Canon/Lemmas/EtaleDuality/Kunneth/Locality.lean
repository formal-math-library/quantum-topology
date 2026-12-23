import Canon.Lemmas.EtaleDuality.Affine.FiniteHom
import Canon.Lemmas.EtaleDuality.EtaleSummand
import Canon.Lemmas.EtaleDuality.Kunneth.OpenImage
import Canon.Lemmas.EtaleDuality.Kunneth.Tensor
import Canon.Lemmas.EtaleDuality.ProjectionLine
import Canon.Lemmas.EtaleDuality.SmoothChart

/-!
# Exterior products with direct images from open subschemes

Let `κ` be a finite field of characteristic `ℓ`, and `F` an algebraically closed field in which `ℓ`
is invertible. Let `X₁` and `X` be smooth noetherian schemes over `F`, and let the complex `C` of
étale sheaves on `X₁` be a direct image from an open subscheme `U₁`. We show that the exterior
product of `C` with a constructible complex `B` on `X` is a direct image from the preimage of `U₁`
in the product. This can be checked locally on `X` in the étale topology. So we reduce to affine
spaces, and argue there by induction on the dimension.

## Main definitions

* `EtaleDuality.EtaleComplex.externalLocal`: the complexes `B` for which the claim holds.

## Main results

* `EtaleDuality.EtaleComplex.isConstructible_le_externalLocal`
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Pretriangulated
open DerivedCategory ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality.EtaleComplex

attribute [local instance] hasDerivedCategory Sheaf.monoidalCategory Sheaf.symmetricCategory
  derivedMonoidal

variable {κ : Type u} [Field κ] {F : Type u} [Field F] {X₁ U₁ : Scheme.{u}}

/-- The complexes `B` on `X` such that the tensor product of the inverse images of `B` and `C` on
`W` is a direct image along `j`. -/
def tensorImage {V W X : Scheme.{u}} (j : V ⟶ W) (p₁ : W ⟶ X₁) (p₂ : W ⟶ X)
    (C : EtaleComplex κ X₁) : ObjectProperty (EtaleComplex κ X) :=
  (push κ j).essImage.inverseImage (pull κ p₂ ⋙ tensorRight ((pull κ p₁).obj C))

instance {V W X : Scheme.{u}} (j : V ⟶ W) (p₁ : W ⟶ X₁) (p₂ : W ⟶ X) (C : EtaleComplex κ X₁) :
    (tensorImage j p₁ p₂ C).IsClosedUnderIsomorphisms :=
  inferInstanceAs (ObjectProperty.inverseImage _ _).IsClosedUnderIsomorphisms

instance {V W X : Scheme.{u}} (j : V ⟶ W) [IsOpenImmersion j] (p₁ : W ⟶ X₁) (p₂ : W ⟶ X)
    (C : EtaleComplex κ X₁) : (tensorImage j p₁ p₂ C).IsTriangulated :=
  Functor.IsTriangleExact.isTriangulated_inverseImage _ _

instance {V W X : Scheme.{u}} (j : V ⟶ W) [IsOpenImmersion j] (p₁ : W ⟶ X₁) (p₂ : W ⟶ X)
    (C : EtaleComplex κ X₁) : (tensorImage j p₁ p₂ C).IsStableUnderRetracts where
  of_retract r h := (push κ j).essImage.prop_of_retract (r.map _) h

variable (s₁ : X₁ ⟶ Spec (.of F)) (j₁ : U₁ ⟶ X₁) (C : EtaleComplex κ X₁) {X : Scheme.{u}}
  (s : X ⟶ Spec (.of F))

/-- The complexes `B` on a scheme `X` over a field such that the exterior product of `B` and `C` is
a direct image from the preimage of the open subscheme `U₁` of `X₁`. -/
def externalLocal : ObjectProperty (EtaleComplex κ X) :=
  fun B ↦ ∀ ⦃W V : Scheme.{u}⦄ ⦃p₁ : W ⟶ X₁⦄ ⦃p₂ : W ⟶ X⦄ ⦃q : V ⟶ U₁⦄ ⦃j : V ⟶ W⦄,
    IsPullback p₁ p₂ s₁ s → IsPullback q j j₁ p₁ → tensorImage j p₁ p₂ C B

instance : (externalLocal s₁ j₁ C s).IsClosedUnderIsomorphisms where
  of_iso e h _ _ _ _ _ _ sq sq' := ObjectProperty.prop_of_iso _ e (h sq sq')

instance [IsOpenImmersion j₁] : (externalLocal s₁ j₁ C s).IsStableUnderRetracts where
  of_retract r h _ _ _ _ _ j sq sq' :=
    have : IsOpenImmersion j := MorphismProperty.of_isPullback sq' ‹_›
    (tensorImage j _ _ C).prop_of_retract r (h sq sq')

instance [IsOpenImmersion j₁] : (externalLocal s₁ j₁ C s).IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, fun _ _ _ _ _ j _ h ↦
    have : IsOpenImmersion j := MorphismProperty.of_isPullback h ‹_›
    ObjectProperty.prop_of_isZero _ (isZero_zero _)⟩
  isStableUnderShiftBy n := ⟨fun B hB _ _ _ _ _ j sq h ↦
    have : IsOpenImmersion j := MorphismProperty.of_isPullback h ‹_›
    (tensorImage j _ _ C).le_shift n _ (hB sq h)⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun _ _ _ _ _ j sq h ↦
    have : IsOpenImmersion j := MorphismProperty.of_isPullback h ‹_›
    ObjectProperty.ext_of_isTriangulatedClosed₂ _ T hT (h₁ sq h) (h₃ sq h)

/-- The inverse image of the tensor product of two inverse images. -/
def pullTensorSquareIso {X' W W' : Scheme.{u}} {p₁ : W ⟶ X₁} {p₂ : W ⟶ X} {g : X' ⟶ X} {w : W' ⟶ W}
    {q₁ : W' ⟶ X₁} {q₂ : W' ⟶ X'} (h₁ : w ≫ p₁ = q₁) (h₂ : w ≫ p₂ = q₂ ≫ g)
    (B : EtaleComplex κ X) (C : EtaleComplex κ X₁) :
    (pull κ w).obj ((pull κ p₂).obj B ⊗ (pull κ p₁).obj C) ≅
      (pull κ q₂).obj ((pull κ g).obj B) ⊗ (pull κ q₁).obj C :=
  pullTensorIso w _ _ ≪≫
    (((pullComp h₂).symm ≪≫ pullComp rfl).app B ⊗ᵢ (pullComp h₁).symm.app C)

variable {s₁ j₁ C s}

/-- A product of `X₁` with a scheme over `X` is a base change of the product of `X₁` with `X`. -/
theorem exists_isPullback_comp {X' W' V' : Scheme.{u}} {g : X' ⟶ X} {q₁ : W' ⟶ X₁} {q₂ : W' ⟶ X'}
    {q' : V' ⟶ U₁} {j' : V' ⟶ W'} (sq : IsPullback q₁ q₂ s₁ (g ≫ s))
    (sq' : IsPullback q' j' j₁ q₁) :
    ∃ (W V : Scheme.{u}) (p₁ : W ⟶ X₁) (p₂ : W ⟶ X) (q : V ⟶ U₁) (j : V ⟶ W) (w : W' ⟶ W)
      (v : V' ⟶ V), IsPullback p₁ p₂ s₁ s ∧ IsPullback q j j₁ p₁ ∧ w ≫ p₁ = q₁ ∧
        IsPullback w q₂ p₂ g ∧ IsPullback v j' j w := by
  obtain ⟨w, h₁, h₂⟩ := pullback.lift' q₁ (q₂ ≫ g) (sq.w.trans (Category.assoc _ _ _).symm)
  subst h₁
  obtain ⟨v, h₃, h₄⟩ := pullback.lift' q' (j' ≫ w) (sq'.w.trans (Category.assoc _ _ _).symm)
  subst h₃
  exact ⟨_, _, _, _, _, _, w, v, .of_hasPullback s₁ s, .of_hasPullback _ _, rfl,
    .of_right sq h₂ (.of_hasPullback _ _), .of_right sq' h₄ (.of_hasPullback _ _)⟩

/-- The property passes to inverse images under étale morphisms. -/
theorem externalLocal_pull {X' : Scheme.{u}} (g : X' ⟶ X) [Etale g] {B : EtaleComplex κ X}
    (hB : externalLocal s₁ j₁ C s B) : externalLocal s₁ j₁ C (g ≫ s) ((pull κ g).obj B) :=
  fun W' V' q₁ q₂ q' j' sq sq' ↦ by
    obtain ⟨W, V, p₁, p₂, q, j, w, v, h₁, h₂, rfl, h₄, h₅⟩ := exists_isPullback_comp sq sq'
    have : Etale w := MorphismProperty.of_isPullback h₄.flip ‹_›
    exact (push κ j').essImage.prop_of_iso (pullTensorSquareIso rfl h₄.w B C)
      (essImage_push_pull h₅ (hB h₁ h₂))

/-- If the property holds after inverse image under `X' ⟶ X`, then the exterior product becomes a
direct image on the product of `X₁` and `X'`. -/
theorem essImage_pull_of_externalLocal {X' : Scheme.{u}} {g : X' ⟶ X} {B : EtaleComplex κ X}
    (hB : externalLocal s₁ j₁ C (g ≫ s) ((pull κ g).obj B)) {W V W' V' : Scheme.{u}} {p₁ : W ⟶ X₁}
    {p₂ : W ⟶ X} {q : V ⟶ U₁} {j : V ⟶ W} {w : W' ⟶ W} {q₂ : W' ⟶ X'} {v : V' ⟶ V} {j' : V' ⟶ W'}
    (sq : IsPullback p₁ p₂ s₁ s) (sq' : IsPullback q j j₁ p₁) (h : IsPullback w q₂ p₂ g)
    (h' : IsPullback v j' j w) :
    (push κ j').essImage ((pull κ w).obj ((pull κ p₂).obj B ⊗ (pull κ p₁).obj C)) :=
  (push κ j').essImage.prop_of_iso (pullTensorSquareIso rfl h.w B C).symm
    (hB (h.paste_horiz sq) (h'.paste_horiz sq'))

/-- The property can be checked after an étale covering. -/
theorem externalLocal_of_pull [IsOpenImmersion j₁] {I : Type*} {X' : I → Scheme.{u}}
    (g : ∀ i, X' i ⟶ X) [∀ i, Etale (g i)] (hg : ∀ x, ∃ i, x ∈ Set.range (g i))
    {B : EtaleComplex κ X} (hB : ∀ i, externalLocal s₁ j₁ C (g i ≫ s) ((pull κ (g i)).obj B)) :
    externalLocal s₁ j₁ C s B := fun _ _ _ p₂ _ j sq sq' ↦ by
  have : IsOpenImmersion j := MorphismProperty.of_isPullback sq' ‹_›
  refine essImage_push_of_etale (g := fun i ↦ pullback.fst p₂ (g i)) (fun x ↦ ?_)
    (fun i ↦ .of_hasPullback j (pullback.fst p₂ (g i))) fun i ↦
      essImage_pull_of_externalLocal (hB i) sq sq' (.of_hasPullback p₂ (g i)) (.of_hasPullback _ _)
  obtain ⟨i, hi⟩ := hg (p₂ x)
  exact ⟨i, (Scheme.Pullback.range_fst p₂ (g i)).ge hi⟩

variable [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : F) ≠ 0) [Finite κ] [Algebra (ZMod ℓ) κ]
  [IsNoetherian X₁] [IsOpenImmersion j₁] (hC : (push κ j₁).essImage C)

include hℓ hC

attribute [local instance 2000] CommRing.toRing in
/-- The property holds for constant sheaves, by smooth base change. -/
theorem externalLocal_constantSheaf [IsNoetherian X] [Smooth s] (M : ModuleCat.{u} κ) [Finite M] :
    externalLocal s₁ j₁ C s
      ((Plus.singleFunctor _ 0).obj ((constantSheaf X.smallEtaleTopology _).obj M)) := by
  have : (constantSheaf X.smallEtaleTopology (ModuleCat.{u} κ)).Additive :=
    inferInstanceAs (Functor.const _ ⋙ presheafToSheaf X.smallEtaleTopology _).Additive
  refine prop_obj_moduleCat _ (constantSheaf X.smallEtaleTopology (ModuleCat.{u} κ) ⋙
    Plus.singleFunctor (EtaleSheaf κ X) 0) (ObjectProperty.prop_of_iso _
      (nonempty_single_iso_unit κ X).some.symm fun W V p₁ p₂ q j sq sq' ↦ ?_) M
  have : Smooth p₁ := MorphismProperty.of_isPullback sq.flip ‹_›
  have : QuasiCompact p₁ := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsNoetherian W := isNoetherian_of_finiteType p₁
  have : IsNoetherian U₁ := isNoetherian_of_finiteType j₁
  obtain ⟨A, ⟨e⟩⟩ := hC
  have := isIso_baseChange_smooth hℓ s₁ sq' A
  exact ⟨_, ⟨(asIso ((baseChange sq'.w).app A)).symm ≪≫ (pull κ p₁).mapIso e ≪≫ (λ_ _).symm ≪≫
    ((pullUnitIso p₂).symm ⊗ᵢ Iso.refl _)⟩⟩

omit hC in
/-- Let `T` be a projective line over `Y`, and `Z` a closed subscheme of `T` that is finite over
`Y`. If the property holds for constructible complexes on `Y`, then it can be checked for those on
`T` after restriction to the complement of `Z`. -/
theorem externalLocal_of_projectiveLine [Smooth s₁] {Z U T Y : Scheme.{u}}
    [IsNoetherian Y] (s : Y ⟶ Spec (.of F)) {f : T ⟶ Y} (L : ProjectiveLine f) (i : Z ⟶ T)
    [IsClosedImmersion i] [IsFinite (i ≫ f)] (u : U ⟶ T) [IsOpenImmersion u]
    (h : IsCompl (Set.range i) (Set.range u)) (hY : IsConstructible ≤ externalLocal s₁ j₁ C s)
    (B : EtaleComplex κ T) (hB : IsConstructible B)
    (hU : externalLocal s₁ j₁ C (u ≫ f ≫ s) ((pull κ u).obj B)) :
    externalLocal s₁ j₁ C (f ≫ s) B := fun W V p₁ p₂ q j sq sq' ↦ by
  have : IsOpenImmersion j := MorphismProperty.of_isPullback sq' ‹_›
  obtain ⟨W', V', p₁', p₂', q', j', g, v, h₁, h₂, rfl, h₄, h₅⟩ := exists_isPullback_comp sq sq'
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback h₂ ‹_›
  have : IsFinite (pullback.snd i p₂ ≫ g) := MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback i p₂).paste_vert h₄.flip) ‹_›
  refine essImage_push_of_isFinite (f := g) h₅ (i := pullback.snd i p₂) (w := pullback.snd u p₂) ?_
    (.of_hasPullback j (pullback.snd u p₂)) ?_ (essImage_pull_of_externalLocal hU sq sq'
      (IsPullback.of_hasPullback u p₂).flip (.of_hasPullback _ _))
  · rw [Scheme.Pullback.range_snd, Scheme.Pullback.range_snd, ← h.compl_eq]
    exact isCompl_compl
  have : Smooth p₂' := MorphismProperty.of_isPullback h₁ ‹_›
  have : QuasiCompact p₂' := MorphismProperty.of_isPullback h₁ inferInstance
  have : IsNoetherian W' := isNoetherian_of_finiteType p₂'
  have := L.isNoetherian
  have := (L.baseChange h₄.flip).isNoetherian
  have := isIso_baseChange_smooth hℓ s h₄.flip B
  obtain ⟨e⟩ := nonempty_push_tensor_iso hℓ (p₁' ≫ s₁) (L.baseChange h₄.flip)
    (A := (pull κ p₁').obj C) (hB.pull p₂).1 (T := (pull κ p₂).obj B ⊗ (pull κ (g ≫ p₁')).obj C)
      (β_ _ _ ≪≫ (Plus.ι.mapIso ((pullComp rfl).app C) ⊗ᵢ Iso.refl _))
  exact (push κ j').essImage.prop_of_iso (ObjectProperty.isoMk _ (β_ _ _ ≪≫ (Iso.refl _ ⊗ᵢ
    Plus.ι.mapIso (asIso ((baseChange h₄.flip.w).app B))) ≪≫ e.symm))
      (hY _ (isConstructible_push_projectiveLine hℓ s L hB) h₁ h₂)

/-- The property holds for constructible complexes on affine spaces. -/
theorem isConstructible_le_externalLocal_affineSpace [Smooth s₁] (d : ℕ) :
    IsConstructible ≤ externalLocal s₁ j₁ C
      (Spec.map (CommRingCat.ofHom (algebraMap F (MvPolynomial (Fin d) F)))) := by
  have : Infinite F := IsAlgClosed.instInfinite
  refine isConstructible_le_of_projectiveLine (P := externalLocal s₁ j₁ C)
    (fun s u _ K ↦ externalLocal_pull u)
    (fun s u _ _ K _ hK ↦ externalLocal_of_pull (fun _ : Unit ↦ u) (fun x ↦ ⟨⟨⟩, u.surjective x⟩)
      fun _ ↦ hK) (fun {X} _ d x _ M _ ↦ ?_)
    (fun s f L i _ _ u _ h hY K hK ↦ externalLocal_of_projectiveLine hℓ s L i u h hY K hK) d
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap F (MvPolynomial (Fin d) F)))) :=
    HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 {})
  exact externalLocal_constantSheaf hℓ hC M

/-- Let `X₁` and `X` be smooth noetherian schemes over an algebraically closed field, and let `C` be
a direct image from an open subscheme `U₁` of `X₁`. The exterior product of `C` with a constructible
complex on `X` is a direct image from the preimage of `U₁`. -/
theorem isConstructible_le_externalLocal [Smooth s₁] [IsNoetherian X] [Smooth s] :
    IsConstructible ≤ externalLocal s₁ j₁ C s := fun K hK ↦ by
  choose V d h hx hV _ hs using exists_etale_affineSpace s
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ (V x : Set X))
    fun x ↦ (V x).2.mem_nhds (hx x)
  refine externalLocal_of_pull (fun i : t ↦ (V i).ι) (fun x ↦ ?_) fun i ↦ ?_
  · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, (Scheme.Opens.range_ι _).ge hxi⟩
  · have := isNoetherian_of_isOpenImmersion (V i).ι
    have : IsAffine (V i).toScheme := hV i
    let L := (EtaleComplex.pull κ (V i).ι).obj K
    have hL : L.IsConstructible := hK.pull _
    obtain ⟨r, hr⟩ := EtaleComplex.exists_unit_comp_eq_id (h i) L
    rw [← hs]
    exact (externalLocal s₁ j₁ C _).prop_of_retract ⟨_, r, hr⟩ (externalLocal_pull (h i)
      (isConstructible_le_externalLocal_affineSpace hℓ hC (d i) _ (hL.shriek (h i))))

end EtaleDuality.EtaleComplex
