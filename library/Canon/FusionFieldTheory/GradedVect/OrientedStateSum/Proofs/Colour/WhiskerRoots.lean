/-
The automorphisms at a witness of the fibre functor: whiskering and roots.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.WhiskerRegular
import Canon.Lemmas.FusionFieldTheory.UniqueRootsKernel
import Mathlib.CategoryTheory.Conj

/-!
# Whiskering and roots of scalars

Over an algebraically closed field the automorphisms of the identities of the regular boundary and
of the regular bimodule category of vector spaces are the units of the field. Whiskering by a
fibre functor is an injective endomorphism of them, so it permutes the roots of unity and its
cokernel has unique roots.

* `FusionFieldTheory.Colour.nonempty_aut_mulEquiv_units`: automorphisms of identities as units.
* `FusionFieldTheory.Colour.exists_witness_roots`: **the roots at a witness.**
-/

universe w

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  TensorCat.FinBimodCat
open TensorCat.FinTensorCat (vect)

namespace FusionFieldTheory.Colour

/-- When the endomorphisms of an object are the multiples of its nonzero identity, its
automorphisms are the units. -/
theorem nonempty_aut_mulEquiv_of_scalar {k : Type*} [Field k] {C : Type*} [Category C]
    [Preadditive C] [Linear k C] {o : C} (hs : ∀ x : o ⟶ o, ∃ c : k, x = c • 𝟙 o)
    (hne : 𝟙 o ≠ 0) : Nonempty (Aut o ≃* kˣ) := by
  let f : kˣ →* Aut o := MonoidHom.mk'
    (fun u => ⟨(u : k) • 𝟙 o, ((u⁻¹ : kˣ) : k) • 𝟙 o, by simp [smul_smul], by simp [smul_smul]⟩)
    (fun u v => Iso.ext (by
      change ((u * v : kˣ) : k) • 𝟙 o = ((v : k) • 𝟙 o) ≫ ((u : k) • 𝟙 o)
      simp [smul_smul]))
  refine ⟨(MulEquiv.ofBijective f ⟨fun u v h => Units.ext ?_, fun a => ?_⟩).symm⟩
  · exact smul_left_injective k hne (congrArg Iso.hom h)
  · obtain ⟨c, hc⟩ := hs a.hom
    obtain ⟨d, hd⟩ := hs a.inv
    have h1 := a.hom_inv_id
    rw [hc, hd] at h1
    have hcd : c ≠ 0 := fun h => hne (by simpa [h] using h1.symm)
    exact ⟨Units.mk0 c hcd, Iso.ext hc.symm⟩

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A)

/-- The automorphisms of the identity of a 1-morphism equivalent to a labelled one with scalar
endomorphisms of the identity are the units. -/
theorem nonempty_aut_mulEquiv_units {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D}
    (hs : ∀ x : 𝟙 M ⟶ 𝟙 M, ∃ c : k, x = c • 𝟙 (𝟙 M)) (hne : 𝟙 (𝟙 M) ≠ 0)
    {x : (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).Obj}
    (hx : IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) x (P.one M)) :
    Nonempty (Aut (hoCat.mk ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).idHom x) :
      hoCat ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).homSpace x x)) ≃* kˣ) := by
  obtain ⟨e, he⟩ := Core.exists_equivalence_hoCat_homSpace (isCompleteNFoldSegal_oneHom P C D)
    (a := fun _ : Unit => x) (b := fun _ : Unit => P.one M) fun _ => hx
  obtain ⟨i⟩ := he ()
  obtain ⟨j⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj (P.two_id M)
  obtain ⟨u⟩ := nonempty_aut_mulEquiv_of_scalar hs hne
  have := isEquivalence_threeFunctor P M M
  exact ⟨((e () ()).fullyFaithfulFunctor.autMulEquivOfFullyFaithful _).trans
    ((Aut.autMulEquivOfIso (i ≪≫ j.symm)).trans
      (((Functor.FullyFaithful.ofFullyFaithful (threeFunctor P M M)).autMulEquivOfFullyFaithful
        (𝟙 M)).symm.trans u))⟩

omit [PerfectField k] in
/-- The endomorphisms of the identity of the regular bimodule category of vector spaces are
scalars. -/
theorem exists_eq_smul_id_regular_vect
    (x : 𝟙 (FinBimodCat.regular (vect k)) ⟶ 𝟙 (FinBimodCat.regular (vect k))) :
    ∃ c : k, x = c • 𝟙 (𝟙 (FinBimodCat.regular (vect k))) := by
  have := isEquivalence_evalUnit_vect (k := k) (FinBimodCat.regular (vect k))
  let U := evalUnit (FinBimodCat.regular (vect k))
  let f : k →ₗ[k] k := (show 𝟙_ (FGModuleCat k) ⟶ 𝟙_ (FGModuleCat k) from U.map x).hom.hom
  refine ⟨f 1, U.map_injective ?_⟩
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change f 1 = f 1 • (1 : k)
  rw [smul_eq_mul, mul_one]

omit [PerfectField k] in
/-- The identity of the regular bimodule category of vector spaces is nonzero. -/
theorem id_regular_vect_ne_zero : 𝟙 (𝟙 (FinBimodCat.regular (vect k))) ≠ 0 := fun h => by
  let U := evalUnit (FinBimodCat.regular (vect k))
  have h2 : (LinearMap.id : k →ₗ[k] k) = 0 := congrArg
    (fun η : 𝟙 (FinBimodCat.regular (vect k)) ⟶ 𝟙 (FinBimodCat.regular (vect k)) =>
      (show 𝟙_ (FGModuleCat k) ⟶ 𝟙_ (FGModuleCat k) from U.map η).hom.hom) h
  exact one_ne_zero (LinearMap.congr_fun h2 1)

/-- When the first two sides are an equivalence and the second and long sides detect the
automorphisms of `v`, those of the long side coming from automorphisms with trivial second side
are the image of an injective endomorphism. -/
theorem exists_whisker_hom {V W₁ W₂ W₃ : Type*} [Category V] [Category W₁] [Category W₂]
    [Category W₃] (φ₁ : V ⥤ W₁) (φ₂ : V ⥤ W₂) (φ₃ : V ⥤ W₃) [(φ₁.prod' φ₂).IsEquivalence] {v : V}
    {U : Type*} [Group U] (e₁ : Aut (φ₁.obj v) ≃* U) (e₃ : Aut (φ₃.obj v) ≃* U)
    (hdet : ∀ γ : v ≅ v, φ₂.map γ.hom = 𝟙 _ → φ₃.map γ.hom = 𝟙 _ → γ.hom = 𝟙 v) :
    ∃ χ : U →* U, Function.Injective χ ∧ ∀ a : Aut (φ₃.obj v),
      e₃ a ∈ χ.range ↔ ∃ γ : v ≅ v, φ₂.map γ.hom = 𝟙 _ ∧ φ₃.mapIso γ = a := by
  let E := (Functor.FullyFaithful.ofFullyFaithful (φ₁.prod' φ₂)).autMulEquivOfFullyFaithful v
  let incl : Aut (φ₁.obj v) →* Aut ((φ₁.prod' φ₂).obj v) :=
    MonoidHom.mk' (fun a => Iso.prod a (Iso.refl (φ₂.obj v))) fun a b =>
      Iso.ext (Prod.ext rfl (Category.id_comp _).symm)
  let L : Aut (φ₁.obj v) →* Aut v := E.symm.toMonoidHom.comp incl
  have hL : ∀ a, (φ₁.prod' φ₂).mapIso (L a) = Iso.prod a (Iso.refl (φ₂.obj v)) := fun a =>
    E.apply_symm_apply (incl a)
  have hL₂ : ∀ a, φ₂.map (L a).hom = 𝟙 _ := fun a =>
    congrArg (fun i : Aut ((φ₁.prod' φ₂).obj v) => i.hom.2) (hL a)
  have hL₁ : ∀ a, φ₁.map (L a).hom = a.hom := fun a =>
    congrArg (fun i : Aut ((φ₁.prod' φ₂).obj v) => i.hom.1) (hL a)
  let χ : U →* U :=
    (e₃.toMonoidHom.comp ((φ₃.mapAut v).comp L)).comp e₁.symm.toMonoidHom
  refine ⟨χ, (injective_iff_map_eq_one χ).2 fun u hu => ?_, fun a => ⟨?_, ?_⟩⟩
  · have h3 : φ₃.map (L (e₁.symm u)).hom = 𝟙 _ :=
      congrArg Iso.hom (e₃.injective (hu.trans (map_one e₃).symm))
    have h := hdet _ (hL₂ _) h3
    refine e₁.symm.injective ((Iso.ext ?_).trans (map_one e₁.symm).symm)
    exact ((hL₁ _).symm.trans (congrArg φ₁.map h)).trans (φ₁.map_id v)
  · rintro ⟨u, hu⟩
    exact ⟨L (e₁.symm u), hL₂ _, e₃.injective hu⟩
  · rintro ⟨γ, h2, rfl⟩
    refine ⟨e₁ (φ₁.mapIso γ), congrArg e₃ (congrArg φ₃.mapIso
      ((congrArg L (e₁.symm_apply_apply _)).trans ?_))⟩
    exact E.injective ((hL _).trans (Iso.ext (Prod.ext rfl h2.symm)))

omit [PerfectField k] in
/-- The identity of the regular boundary of a finite tensor category with scalar endomorphisms of
a simple unit has scalar endomorphisms, and is nonzero. -/
theorem exists_eq_smul_id_vectRegular {E : FinTensorCat.{w, w, w + 1} k}
    (hE : Simple (𝟙_ E.carrier))
    (hs : ∀ x : 𝟙_ E.carrier ⟶ 𝟙_ E.carrier, ∃ c : k, x = c • 𝟙 (𝟙_ E.carrier)) :
    (∀ x : 𝟙 (vectRegular E) ⟶ 𝟙 (vectRegular E), ∃ c : k, x = c • 𝟙 (𝟙 (vectRegular E))) ∧
      𝟙 (𝟙 (vectRegular E)) ≠ 0 := by
  refine ⟨fun x => ?_, fun h => id_nonzero (𝟙_ E.carrier) ?_⟩
  · obtain ⟨c, hc⟩ := hs (x.1.app (𝟙_ E.carrier))
    exact ⟨c, (Boundary.existsUnique_hom_of_obj_unit _).unique hc rfl⟩
  · exact congrArg (fun η : 𝟙 (vectRegular E) ⟶ 𝟙 (vectRegular E) => η.1.app (𝟙_ E.carrier)) h

/-- **The roots at a witness.** For a composite presenting the regular bimodule category of
vector spaces as the regular boundary of `E` followed by a fibre functor, some witness `t` has:
the automorphisms of the identity of its long side commute and have all roots, and one of which a
positive power is the long side of an automorphism of the identity of `t` with trivial second side
is itself one. -/
theorem exists_witness_roots [IsAlgClosed k] {E : FinTensorCat.{w, w, w + 1} k}
    (hE : Simple (𝟙_ E.carrier))
    (hs : ∀ x : 𝟙 (vectRegular E) ⟶ 𝟙 (vectRegular E), ∃ c : k, x = c • 𝟙 (𝟙 (vectRegular E)))
    (hne : 𝟙 (𝟙 (vectRegular E)) ≠ 0) {N : FinBimodCat k E (vect k)}
    (c : FinBimodCat.Composite (vectRegular E) N (FinBimodCat.regular (vect k))) :
    ∃ t : ((A.obj (1 : ℕ)).compSpace (P.obj (vect k)) (P.obj E) (P.obj (vect k))).Obj,
      IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj E))
        (objMap ((A.obj (1 : ℕ)).compFirst _ _ _) t) (P.one (vectRegular E)) ∧
      IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj E) (P.obj (vect k)))
        (objMap ((A.obj (1 : ℕ)).compSecond _ _ _) t) (P.one N) ∧
      IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)))
        (objMap ((A.obj (1 : ℕ)).compComposite _ _ _) t)
        (P.one (FinBimodCat.regular (vect k))) ∧
      let W := (A.obj (1 : ℕ)).compSpace (P.obj (vect k)) (P.obj E) (P.obj (vect k))
      let v : hoCat (W.homSpace t t) := hoCat.mk (W.idHom t)
      let φ₂ := hoCat.map (homSpaceMap
        ((A.obj (1 : ℕ)).compSecond (P.obj (vect k)) (P.obj E) (P.obj (vect k))) t t)
      let φ₃ := hoCat.map (homSpaceMap
        ((A.obj (1 : ℕ)).compComposite (P.obj (vect k)) (P.obj E) (P.obj (vect k))) t t)
      (∀ γ : v ≅ v, φ₂.map γ.hom = 𝟙 _ → φ₃.map γ.hom = 𝟙 _ → γ.hom = 𝟙 v) ∧
      (∀ a b : Aut (φ₃.obj v), a * b = b * a) ∧
      ∀ n : ℕ, n ≠ 0 → (∀ a : Aut (φ₃.obj v), ∃ x, x ^ n = a) ∧
        ∀ a : Aut (φ₃.obj v), (∃ γ : v ≅ v, φ₂.map γ.hom = 𝟙 _ ∧ φ₃.mapIso γ = a ^ n) →
          ∃ γ : v ≅ v, φ₂.map γ.hom = 𝟙 _ ∧ φ₃.mapIso γ = a := by
  obtain ⟨t, h₁, h₂, h₃, hdet⟩ := exists_witness_detects_vectRegular P hE c
  refine ⟨t, h₁, h₂, h₃, ?_⟩
  intro W v φ₂ φ₃
  let φ₁ := hoCat.map (homSpaceMap
    ((A.obj (1 : ℕ)).compFirst (P.obj (vect k)) (P.obj E) (P.obj (vect k))) t t)
  obtain ⟨u₁⟩ := nonempty_aut_mulEquiv_units P hs hne h₁
  obtain ⟨u₃⟩ := nonempty_aut_mulEquiv_units P exists_eq_smul_id_regular_vect
    id_regular_vect_ne_zero h₃
  let e₁ : Aut (φ₁.obj v) ≃* kˣ := (Aut.autMulEquivOfIso
    (eqToIso (congrArg hoCat.mk (objMap_homSpaceMap_idHom _ t)))).trans u₁
  let e₃ : Aut (φ₃.obj v) ≃* kˣ := (Aut.autMulEquivOfIso
    (eqToIso (congrArg hoCat.mk (objMap_homSpaceMap_idHom _ t)))).trans u₃
  have : (φ₁.prod' φ₂).IsEquivalence := isEquivalence_witnessHomPair P.complete _ _ _ t t
  obtain ⟨χ, hχ, hrange⟩ := exists_whisker_hom φ₁ φ₂ φ₃ e₁ e₃ hdet
  refine ⟨hdet, fun a b => e₃.injective (by rw [map_mul, map_mul, mul_comm]),
    fun n hn => ⟨fun a => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((e₃ a : kˣ) : k) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := fun h => (e₃ a).ne_zero (by rw [← hz, h, zero_pow hn])
    refine ⟨e₃.symm (Units.mk0 z hz0), e₃.injective ?_⟩
    rw [map_pow, e₃.apply_symm_apply]
    exact Units.ext hz
  · have h := (hrange _).2 ha
    rw [map_pow] at h
    refine (hrange a).1 ?_
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow] at h
    exact (QuotientGroup.eq_one_iff _).1
      ((MonoidHom.bijective_pow_quotient_range hχ hn).1 (h.trans (one_pow n).symm))

end FusionFieldTheory.Colour
