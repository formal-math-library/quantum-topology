import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Existence
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Properties of quotients by finite groups

The quotient of a scheme by a finite group is integral and surjective, its fibres are the orbits,
it is an epimorphism, and every invariant morphism factors through it uniquely. It is finite when
the scheme is locally of finite type over a base on which the group acts trivially.

## Main results

* `AlgebraicGeometry.Scheme.IsInvariantQuotient.apply_eq_iff`: the fibres are the orbits.
* `AlgebraicGeometry.Scheme.IsInvariantQuotient.existsUnique_comp_eq`: the universal property.
* `AlgebraicGeometry.Scheme.IsInvariantQuotient.isFinite`: finiteness.
-/

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{u}}

/-- A surjective morphism that is injective on sections is an epimorphism. -/
theorem epi_of_surjective_of_injective_app (f : X ⟶ Y) (hf : Function.Surjective f)
    (hinj : ∀ W : Y.Opens, Function.Injective (f.app W)) : Epi f := by
  refine ⟨fun {Z} a b hab => Scheme.hom_ext_of_forall a b fun y => ?_⟩
  have hpt (y : Y) : a y = b y := by
    obtain ⟨x, rfl⟩ := hf y
    exact congrArg (fun φ : X ⟶ Z => φ x) hab
  obtain ⟨A, hA, hyA, -⟩ := exists_isAffineOpen_mem_and_subset (x := a y) (U := ⊤) trivial
  let W := a ⁻¹ᵁ A
  have hWb : W ≤ b ⁻¹ᵁ A := fun z hz => show b z ∈ A from hpt z ▸ hz
  refine ⟨W, hyA, ?_⟩
  have key : a.appLE A W le_rfl = b.appLE A W hWb := by
    refine CommRingCat.hom_ext (RingHom.ext fun s => hinj W ?_)
    change (a.appLE A W le_rfl ≫ f.app W) s = (b.appLE A W hWb ≫ f.app W) s
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [hab]
  have hfac (c : Y ⟶ Z) (e : W ≤ c ⁻¹ᵁ A) :
      W.ι ≫ c = W.toSpecΓ ≫ Spec.map (c.appLE A W e) ≫ hA.fromSpec := by
    rw [Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, hA.toSpecΓ_fromSpec, Scheme.Hom.resLE_comp_ι]
  rw [hfac a le_rfl, hfac b hWb, key]

namespace IsInvariantQuotient

variable {G : Type*} [Group G] {σ : G →* Aut X} {q : X ⟶ Y} (hq : IsInvariantQuotient σ q)

include hq

/-- The preimage of an open is stable. -/
theorem isStableOpen (W : Y.Opens) : IsStableOpen σ (q ⁻¹ᵁ W) :=
  isStableOpen_preimage σ hq.comp_eq W

/-- Pulled back sections are invariant. -/
theorem app_mem_invariantSections (W : Y.Opens) (t : Γ(Y, W)) :
    q.app W t ∈ (hq.isStableOpen W).invariantSections :=
  IsStableOpen.mem_invariantSections.2 fun g => by
    rw [IsStableOpen.translate, ← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE,
      Scheme.Hom.appLE_comp_appLE]
    simp only [hq.comp_eq g]

/-- The sections on an open are the invariant sections on its preimage. -/
noncomputable def sectionsEquiv (W : Y.Opens) :
    Γ(Y, W) ≃+* (hq.isStableOpen W).invariantSections :=
  RingEquiv.ofBijective ((q.app W).hom.codRestrict _ (hq.app_mem_invariantSections W))
    ⟨fun _ _ h => hq.injective_app W (congrArg Subtype.val h),
      fun s => (hq.exists_app_eq W s.1 s.2).imp fun _ ht => Subtype.ext ht⟩

theorem isAffineOpen_preimage {W : Y.Opens} (hW : IsAffineOpen W) : IsAffineOpen (q ⁻¹ᵁ W) :=
  have := hq.isAffineHom
  hW.preimage q

/-- On the preimage of an affine open the quotient is given by invariant sections. -/
theorem comap_toInvariantSpec {W : Y.Opens} (hW : IsAffineOpen W) (x : (q ⁻¹ᵁ W : X.Opens)) :
    PrimeSpectrum.comap (hq.sectionsEquiv W).toRingHom
      ((hq.isStableOpen W).toInvariantSpec x) = hW.primeIdealOf ⟨q x.1, x.2⟩ := by
  rw [IsStableOpen.toInvariantSpec_apply _ (hq.isAffineOpen_preimage hW),
    ← IsAffineOpen.comap_primeIdealOf_appLE (f := q) W hW (q ⁻¹ᵁ W) (hq.isAffineOpen_preimage hW)
      le_rfl x.2, ← Scheme.Hom.app_eq_appLE]
  rfl

variable [Finite G]

theorem surjective : Function.Surjective q := fun y => by
  obtain ⟨W, hW, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  obtain ⟨x, hx⟩ := (hq.isStableOpen W).toInvariantSpec_surjective (hq.isAffineOpen_preimage hW)
    (PrimeSpectrum.comap (hq.sectionsEquiv W).symm.toRingHom (hW.primeIdealOf ⟨y, hyW⟩))
  refine ⟨x.1, ?_⟩
  have h := hq.comap_toInvariantSpec hW x
  rw [hx, ← PrimeSpectrum.comap_comp_apply, RingEquiv.symm_toRingHom_comp_toRingHom,
    PrimeSpectrum.comap_id] at h
  exact (hW.fromSpec_primeIdealOf ⟨q x.1, x.2⟩).symm.trans
    ((congrArg hW.fromSpec h).symm.trans (hW.fromSpec_primeIdealOf ⟨y, hyW⟩))

/-- The fibres of the quotient are the orbits. -/
theorem apply_eq_iff (x y : X) : q x = q y ↔ ∃ g : G, (σ g).hom x = y := by
  constructor
  · intro h
    obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := q x) (U := ⊤) trivial
    have hyW : q y ∈ W := h ▸ hxW
    refine ((hq.isStableOpen W).toInvariantSpec_eq_iff (hq.isAffineOpen_preimage hW)
      ⟨x, hxW⟩ ⟨y, hyW⟩).1 (PrimeSpectrum.comap_injective_of_surjective
        (hq.sectionsEquiv W).toRingHom (hq.sectionsEquiv W).surjective ?_)
    rw [hq.comap_toInvariantSpec hW, hq.comap_toInvariantSpec hW]
    exact congrArg _ (Subtype.ext h)
  · rintro ⟨g, rfl⟩
    rw [← Scheme.Hom.comp_apply, hq.comp_eq g]

theorem isIntegralHom : IsIntegralHom q := by
  have := hq.isAffineHom
  refine ⟨fun W hW => ?_⟩
  let := (hq.isStableOpen W).sectionsAction
  have := (hq.isStableOpen W).isInvariant_invariantSections
  have := (hq.isStableOpen W).smulCommClass_invariantSections
  have := Algebra.IsInvariant.isIntegral (hq.isStableOpen W).invariantSections Γ(X, q ⁻¹ᵁ W) G
  rw [show (q.app W).hom = (hq.isStableOpen W).invariantSections.subtype.comp
      (hq.sectionsEquiv W).toRingHom from rfl]
  exact (RingHom.isIntegral_of_surjective _ (hq.sectionsEquiv W).surjective).trans _ _
    (algebraMap_isIntegral_iff.2 this)

/-- The quotient is an epimorphism. -/
theorem epi : Epi q :=
  epi_of_surjective_of_injective_app q hq.surjective hq.injective_app

/-- The restriction of the quotient over an open is an epimorphism. -/
theorem epi_morphismRestrict (W : Y.Opens) : Epi (q ∣_ W) :=
  epi_of_surjective_of_injective_app _ (fun y => by
    obtain ⟨x, hx⟩ := hq.surjective y.1
    exact ⟨⟨x, show q x ∈ W from hx ▸ y.2⟩,
      Subtype.ext ((morphismRestrict_base_coe q W _).trans hx)⟩) fun V => by
    rw [morphismRestrict_app]
    intro a b hab
    exact hq.injective_app _ ((ConcreteCategory.bijective_of_isIso
      (X.presheaf.map (eqToHom (image_morphismRestrict_preimage q W V)).op)).1 hab)

/-- An invariant morphism factors uniquely through the quotient. -/
theorem existsUnique_comp_eq {h : X ⟶ Z} (hh : ∀ g : G, (σ g).hom ≫ h = h) :
    ∃! d : Y ⟶ Z, q ≫ d = h := by
  have := hq.epi
  have := hq.isIntegralHom
  suffices ∃ d : Y ⟶ Z, q ≫ d = h from
    this.elim fun d hd => ⟨d, hd, fun d' hd' => (cancel_epi q).1 (hd'.trans hd.symm)⟩
  -- a neighbourhood of each point over which the morphism lands in an affine open
  have hloc (y : Y) : ∃ (W : Y.Opens) (d : W.toScheme ⟶ Z), y ∈ W ∧
      (q ∣_ W) ≫ d = (q ⁻¹ᵁ W).ι ≫ h := by
    obtain ⟨x, rfl⟩ := hq.surjective y
    obtain ⟨A, hA, hxA, -⟩ := exists_isAffineOpen_mem_and_subset (x := h x) (U := ⊤) trivial
    let V : Y.Opens :=
      ⟨(q '' (h ⁻¹ᵁ A : X.Opens)ᶜ)ᶜ, (q.isClosedMap _ (h ⁻¹ᵁ A).2.isClosed_compl).isOpen_compl⟩
    have hxV : q x ∈ V := by
      rintro ⟨z, hz, hzx⟩
      obtain ⟨g, hg⟩ := (hq.apply_eq_iff x z).1 hzx.symm
      refine hz (show h z ∈ A from ?_)
      rw [← hg, ← Scheme.Hom.comp_apply, hh g]
      exact hxA
    obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hxV
    have hWA : q ⁻¹ᵁ W ≤ h ⁻¹ᵁ A := fun z hz => not_not.1 fun hzA => hWV hz ⟨z, hzA, rfl⟩
    have hmem (s : Γ(Z, A)) :
        h.appLE A (q ⁻¹ᵁ W) hWA s ∈ (hq.isStableOpen W).invariantSections :=
      IsStableOpen.mem_invariantSections.2 fun g => by
        rw [IsStableOpen.translate, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
        simp only [hh g]
    let φ : Γ(Z, A) ⟶ Γ(Y, W) := CommRingCat.ofHom
      ((hq.sectionsEquiv W).symm.toRingHom.comp
        ((h.appLE A (q ⁻¹ᵁ W) hWA).hom.codRestrict _ hmem))
    have hφ : φ ≫ q.app W = h.appLE A (q ⁻¹ᵁ W) hWA := by
      ext s
      exact congrArg Subtype.val ((hq.sectionsEquiv W).apply_symm_apply ⟨_, hmem s⟩)
    refine ⟨W, W.toSpecΓ ≫ Spec.map φ ≫ hA.fromSpec, hxW, ?_⟩
    rw [← Scheme.Opens.toSpecΓ_naturality_assoc, ← Spec.map_comp_assoc, hφ,
      Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, hA.toSpecΓ_fromSpec, Scheme.Hom.resLE_comp_ι]
  choose W d hy hd using hloc
  have hcov : IsOpenCover W := eq_top_iff.2 fun y _ => Opens.mem_iSup.2 ⟨y, hy y⟩
  let 𝒰 := Y.openCoverOfIsOpenCover _ hcov
  have hres (y : Y) (V : Y.Opens) (hV : V ≤ W y) :
      (q ∣_ V) ≫ Y.homOfLE hV ≫ d y = (q ⁻¹ᵁ V).ι ≫ h := by
    have : (q ∣_ V) ≫ Y.homOfLE hV = X.homOfLE (q.preimage_mono hV) ≫ (q ∣_ W y) := by
      simp [← cancel_mono (W y).ι]
    rw [reassoc_of% this, hd, Scheme.homOfLE_ι_assoc]
  have hcomp (y z : Y) :
      pullback.fst (W y).ι (W z).ι ≫ d y = pullback.snd (W y).ι (W z).ι ≫ d z := by
    have := hq.epi_morphismRestrict (W y ⊓ W z)
    have h₁ : Y.homOfLE inf_le_left ≫ d y = Y.homOfLE (inf_le_right : W y ⊓ W z ≤ W z) ≫ d z :=
      (cancel_epi (q ∣_ (W y ⊓ W z))).1 ((hres y _ inf_le_left).trans (hres z _ inf_le_right).symm)
    let r := pullback.fst (W y).ι (W z).ι ≫ (W y).ι
    have hr : Set.range r ⊆ (W y ⊓ W z : Y.Opens) := by
      rintro _ ⟨p, rfl⟩
      refine ⟨(pullback.fst (W y).ι (W z).ι p).2, ?_⟩
      rw [show r = pullback.snd (W y).ι (W z).ι ≫ (W z).ι from pullback.condition]
      exact (pullback.snd (W y).ι (W z).ι p).2
    let l := IsOpenImmersion.lift (W y ⊓ W z).ι r (by simpa using hr)
    have e₁ : pullback.fst (W y).ι (W z).ι = l ≫ Y.homOfLE inf_le_left := by
      simp [← cancel_mono (W y).ι, l, r]
    have e₂ : pullback.snd (W y).ι (W z).ι = l ≫ Y.homOfLE inf_le_right := by
      simp [← cancel_mono (W z).ι, l, r, pullback.condition]
    rw [e₁, e₂, Category.assoc, Category.assoc, h₁]
  have key (y : Y) :
      (q ⁻¹ᵁ W y).ι ≫ q ≫ 𝒰.glueMorphisms d hcomp = (q ⁻¹ᵁ W y).ι ≫ h := by
    rw [← morphismRestrict_ι_assoc, ← hd]
    exact congrArg _ (Scheme.Cover.ι_glueMorphisms 𝒰 d hcomp y)
  exact ⟨𝒰.glueMorphisms d hcomp,
    (X.openCoverOfIsOpenCover _ (hcov.comap ⟨q, q.continuous⟩)).hom_ext _ _ key⟩

/-- The quotient is finite if the scheme is locally of finite type over a base on which the group
acts trivially. -/
theorem isFinite (p : X ⟶ Z) [LocallyOfFiniteType p] (hp : ∀ g : G, (σ g).hom ≫ p = p) :
    IsFinite q := by
  obtain ⟨d, rfl, -⟩ := hq.existsUnique_comp_eq hp
  have := hq.isIntegralHom
  have := locallyOfFiniteType_of_comp q d
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType q).2 ⟨inferInstance, inferInstance⟩

end IsInvariantQuotient

end AlgebraicGeometry.Scheme
